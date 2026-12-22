//! Public API paths the other test files leave out: batch verification of
//! final signatures, `aggregated_seckey`, `encrypt`, `sign_for_aggregator`,
//! the error paths of the two rounds, and serde.

use musig2::errors::{
    ContributionFaultReason, InvalidSecretKeysError, RoundFinalizeError, RoundSetupError,
    SigningError, VerifyError,
};
use musig2::secp::{MaybePoint, MaybeScalar, Point, Scalar};
use musig2::{
    verify_batch, AdaptorSignature, AggNonce, BatchVerificationRow, FirstRound, KeyAggContext,
    LiftedSignature, PartialSignature, PubNonce, SecNonceSpices, SecondRound,
};

fn key(i: u8) -> Scalar {
    let mut bytes = [0u8; musig2::widths::SCALAR];
    bytes[musig2::widths::SCALAR - 1] = i;
    Scalar::try_from(bytes).unwrap()
}

fn seed(i: u8) -> [u8; musig2::widths::NONCE_SEED] {
    [i; musig2::widths::NONCE_SEED]
}

fn roster() -> (Vec<Scalar>, KeyAggContext) {
    let seckeys = vec![key(11), key(12), key(13)];
    let ctx = KeyAggContext::new(seckeys.iter().map(|sk| sk.base_point_mul())).unwrap();
    (seckeys, ctx)
}

fn first_rounds(seckeys: &[Scalar], ctx: &KeyAggContext, adaptor: MaybePoint) -> Vec<FirstRound> {
    (0..seckeys.len())
        .map(|i| {
            FirstRound::new_adaptor(
                ctx.clone(),
                seed(i as u8 + 1),
                i,
                adaptor,
                SecNonceSpices::new().with_seckey(seckeys[i]),
            )
            .unwrap()
        })
        .collect()
}

fn exchange_nonces(rounds: &mut [FirstRound]) -> Vec<PubNonce> {
    let pubnonces: Vec<PubNonce> = rounds.iter().map(|r| r.our_public_nonce()).collect();
    for round in rounds.iter_mut() {
        for (j, nonce) in pubnonces.iter().enumerate() {
            round.receive_nonce(j, nonce.clone()).unwrap();
        }
        assert!(round.is_complete());
    }
    pubnonces
}

#[test]
fn verify_batch_accepts_valid_rows_and_rejects_a_bad_one() {
    let adaptor_secret = key(77);
    let adaptor_point = MaybePoint::Valid(adaptor_secret.base_point_mul());

    let mut rows = Vec::new();
    for i in 1u8..=5 {
        let seckey = key(i);
        let message = [i; 9];
        let sig: LiftedSignature = musig2::sign_solo(seckey, message, seed(i));
        rows.push(BatchVerificationRow::from_signature(
            seckey.base_point_mul(),
            message,
            sig,
        ));
    }
    for i in 6u8..=8 {
        let seckey = key(i);
        let message = [i; 9];
        let pre = musig2::adaptor::sign_solo(seckey, message, seed(i), adaptor_point);
        rows.push(BatchVerificationRow::from_adaptor_signature(
            seckey.base_point_mul(),
            message,
            pre,
            adaptor_point,
        ));
    }
    assert_eq!(verify_batch(&rows), Ok(()));
    assert_eq!(verify_batch(&rows[..1]), Ok(()));

    let sig: LiftedSignature = musig2::sign_solo(key(1), [1u8; 9], seed(1));
    let pubkey = key(1).base_point_mul();
    let bad_rows = [
        BatchVerificationRow::from_signature(pubkey, [2u8; 9], sig),
        BatchVerificationRow::from_signature(key(2).base_point_mul(), [1u8; 9], sig),
        BatchVerificationRow::from_signature(pubkey, [1u8; 9], {
            let (nonce, s): (Point, MaybeScalar) = sig.unzip();
            LiftedSignature::new(nonce, s + MaybeScalar::one())
        }),
    ];
    for bad in bad_rows {
        for position in [0, 3, rows.len()] {
            let mut with_bad = rows.clone();
            with_bad.insert(position, bad.clone());
            assert_eq!(verify_batch(&with_bad), Err(VerifyError::BadSignature));
        }
    }
}

#[test]
fn aggregated_seckey_signs_for_the_aggregated_pubkey() {
    let (seckeys, plain) = roster();
    let tweaked = plain.clone().with_plain_tweak(key(9)).unwrap();
    let message = b"aggregated secret key";

    for ctx in [&plain, &tweaked] {
        let group: Scalar = ctx.aggregated_seckey(seckeys.iter().copied()).unwrap();
        let pubkey: Point = ctx.aggregated_pubkey();
        assert_eq!(group.base_point_mul(), pubkey);

        let sig: LiftedSignature = musig2::sign_solo(group, message, seed(1));
        musig2::verify_single(pubkey, sig, message).unwrap();

        let swapped = [seckeys[1], seckeys[0], seckeys[2]];
        let wrong = [seckeys[0], seckeys[1], key(99)];
        let too_many = [seckeys[0], seckeys[1], seckeys[2], key(99)];
        for bad in [&swapped[..], &wrong[..], &seckeys[..2], &too_many[..]] {
            assert_eq!(
                ctx.aggregated_seckey::<Scalar>(bad.iter().copied()),
                Err(InvalidSecretKeysError)
            );
        }
    }
}

#[test]
fn encrypt_turns_a_signature_into_a_valid_pre_signature() {
    let seckey = key(21);
    let pubkey = seckey.base_point_mul();
    let message = b"encrypt";
    let sig: LiftedSignature = musig2::sign_solo(seckey, message, seed(3));

    let t1 = key(31);
    let t2 = key(32);
    let once = sig.encrypt(t1);
    musig2::adaptor::verify_single(pubkey, &once, message, t1.base_point_mul()).unwrap();
    assert_eq!(once.adapt::<LiftedSignature>(t1), Some(sig));
    assert_eq!(
        once.reveal_secret::<MaybeScalar>(&sig),
        Some(MaybeScalar::Valid(t1))
    );
    assert!(musig2::adaptor::verify_single(pubkey, &once, message, t2.base_point_mul()).is_err());

    let twice = once.encrypt(t2);
    let both = (t1 + t2).unwrap();
    musig2::adaptor::verify_single(pubkey, &twice, message, both.base_point_mul()).unwrap();
    assert_eq!(twice.adapt::<LiftedSignature>(both), Some(sig));
    assert_eq!(twice, sig.encrypt(both));
}

#[test]
fn sign_for_aggregator_matches_the_full_round() {
    let (seckeys, ctx) = roster();
    let message: &[u8] = b"aggregator";
    let pubkey: Point = ctx.aggregated_pubkey();

    let mut full = first_rounds(&seckeys, &ctx, MaybePoint::Infinity);
    let pubnonces = exchange_nonces(&mut full);
    let aggnonce = AggNonce::sum(&pubnonces);

    let from_rounds: Vec<PartialSignature> = full
        .into_iter()
        .enumerate()
        .map(|(i, round)| {
            let second: SecondRound<&[u8]> = round.finalize(seckeys[i], message).unwrap();
            assert_eq!(second.aggregated_nonce(), &aggnonce);
            second.our_signature()
        })
        .collect();

    let from_aggregator: Vec<PartialSignature> = first_rounds(&seckeys, &ctx, MaybePoint::Infinity)
        .into_iter()
        .enumerate()
        .map(|(i, round)| {
            assert_eq!(round.our_public_nonce(), pubnonces[i]);
            round
                .sign_for_aggregator(seckeys[i], message, &aggnonce)
                .unwrap()
        })
        .collect();
    assert_eq!(from_aggregator, from_rounds);

    for (i, partial) in from_aggregator.iter().enumerate() {
        musig2::verify_partial(
            &ctx,
            *partial,
            &aggnonce,
            seckeys[i].base_point_mul(),
            &pubnonces[i],
            message,
        )
        .unwrap();
    }
    let sig: LiftedSignature =
        musig2::aggregate_partial_signatures(&ctx, &aggnonce, from_aggregator, message).unwrap();
    musig2::verify_single(pubkey, sig, message).unwrap();
}

#[test]
fn sign_for_aggregator_checks_the_message_and_the_key() {
    let (seckeys, ctx) = roster();
    let bound = b"bound message".to_vec();
    let make = || {
        FirstRound::new(
            ctx.clone(),
            seed(1),
            0,
            SecNonceSpices::new()
                .with_seckey(seckeys[0])
                .with_message(&bound),
        )
        .unwrap()
    };
    let others = first_rounds(&seckeys, &ctx, MaybePoint::Infinity);
    let aggnonce = AggNonce::sum([
        make().our_public_nonce(),
        others[1].our_public_nonce(),
        others[2].our_public_nonce(),
    ]);

    assert_eq!(
        make().sign_for_aggregator::<PartialSignature>(seckeys[0], b"another message", &aggnonce),
        Err(SigningError::MessageMismatch)
    );
    assert_eq!(
        make().sign_for_aggregator::<PartialSignature>(seckeys[1], &bound, &aggnonce),
        Err(SigningError::SecNoncePubkeyMismatch)
    );
    assert_eq!(
        make().sign_for_aggregator::<PartialSignature>(key(99), &bound, &aggnonce),
        Err(SigningError::UnknownKey)
    );
    make()
        .sign_for_aggregator::<PartialSignature>(seckeys[0], &bound, &aggnonce)
        .unwrap();

    let second = make().finalize(seckeys[0], b"another message".to_vec());
    assert!(matches!(
        second,
        Err(RoundFinalizeError::SigningError(
            SigningError::MessageMismatch
        ))
    ));
}

#[test]
fn first_round_setup_errors() {
    let (seckeys, ctx) = roster();
    let new = |index: usize, spices: SecNonceSpices<'_>| {
        FirstRound::new(ctx.clone(), seed(1), index, spices).map(|_| ())
    };

    assert!(matches!(
        new(3, SecNonceSpices::new().with_seckey(seckeys[0])),
        Err(RoundSetupError::InvalidSignerIndex { .. })
    ));
    assert_eq!(
        new(0, SecNonceSpices::new().with_seckey(seckeys[1])),
        Err(RoundSetupError::MismatchingSecretKey)
    );
    assert_eq!(
        new(0, SecNonceSpices::new()),
        Err(RoundSetupError::MissingSecretKey)
    );
    assert_eq!(
        new(0, SecNonceSpices::new().with_seckey(seckeys[0])),
        Ok(())
    );
}

#[test]
fn first_round_contribution_errors() {
    let (seckeys, ctx) = roster();
    let mut rounds = first_rounds(&seckeys, &ctx, MaybePoint::Infinity);
    let pubnonces: Vec<PubNonce> = rounds.iter().map(|r| r.our_public_nonce()).collect();
    let round = &mut rounds[0];
    assert_eq!(round.holdouts(), &[1, 2]);

    assert_eq!(
        round
            .receive_nonce(3, pubnonces[1].clone())
            .unwrap_err()
            .reason,
        ContributionFaultReason::OutOfRange(3)
    );
    let duplicate = round.receive_nonce(1, pubnonces[0].clone()).unwrap_err();
    assert_eq!(duplicate.index, 1);
    assert_eq!(duplicate.reason, ContributionFaultReason::DuplicateNonce);

    round.receive_nonce(1, pubnonces[1].clone()).unwrap();
    round.receive_nonce(1, pubnonces[1].clone()).unwrap();
    assert_eq!(round.holdouts(), &[2]);

    let other = PubNonce::new(key(41).base_point_mul(), key(42).base_point_mul());
    let inconsistent = round.receive_nonce(1, other).unwrap_err();
    assert_eq!(inconsistent.index, 1);
    assert_eq!(
        inconsistent.reason,
        ContributionFaultReason::InconsistentContribution
    );
    assert_eq!(
        round
            .receive_nonce(0, pubnonces[2].clone())
            .unwrap_err()
            .reason,
        ContributionFaultReason::InconsistentContribution
    );

    assert!(!round.is_complete());
    let incomplete = rounds.remove(0).finalize(seckeys[0], b"message".to_vec());
    assert!(matches!(incomplete, Err(RoundFinalizeError::Incomplete)));
}

#[test]
fn second_round_contribution_errors() {
    let (seckeys, ctx) = roster();
    let message: &[u8] = b"second round";
    let mut rounds = first_rounds(&seckeys, &ctx, MaybePoint::Infinity);
    exchange_nonces(&mut rounds);

    let mut seconds: Vec<SecondRound<&[u8]>> = rounds
        .into_iter()
        .enumerate()
        .map(|(i, round)| round.finalize(seckeys[i], message).unwrap())
        .collect();
    let partials: Vec<PartialSignature> = seconds.iter().map(|r| r.our_signature()).collect();
    let mut round = seconds.remove(0);
    assert_eq!(round.holdouts(), &[1, 2]);

    assert_eq!(
        round.receive_signature(3, partials[1]).unwrap_err().reason,
        ContributionFaultReason::OutOfRange(3)
    );
    for bad in [
        partials[2],
        partials[1] + MaybeScalar::one(),
        MaybeScalar::Zero,
    ] {
        let invalid = round.receive_signature(1, bad).unwrap_err();
        assert_eq!(invalid.index, 1);
        assert_eq!(invalid.reason, ContributionFaultReason::InvalidSignature);
    }
    assert_eq!(round.holdouts(), &[1, 2]);

    round.receive_signature(1, partials[1]).unwrap();
    round.receive_signature(1, partials[1]).unwrap();
    round.receive_signature(0, partials[0]).unwrap();
    assert_eq!(round.holdouts(), &[2]);
    assert!(!round.is_complete());

    let incomplete = seconds.remove(0).finalize::<LiftedSignature>();
    assert_eq!(incomplete, Err(RoundFinalizeError::Incomplete));

    round.receive_signature(2, partials[2]).unwrap();
    assert!(round.is_complete());
    let sig: LiftedSignature = round.finalize().unwrap();
    musig2::verify_single(ctx.aggregated_pubkey::<Point>(), sig, message).unwrap();
}

#[cfg(feature = "serde")]
#[test]
fn serde_round_trips_as_hex_in_json() {
    use musig2::BinaryEncoding;

    fn check<T>(value: &T, hex: String)
    where
        T: serde::Serialize + serde::de::DeserializeOwned + PartialEq + std::fmt::Debug,
    {
        let json = serde_json::to_string(value).unwrap();
        assert_eq!(json, format!("\"{hex}\""));
        assert_eq!(&serde_json::from_str::<T>(&json).unwrap(), value);

        let truncated = format!("\"{}\"", &hex[..hex.len() - 2]);
        assert!(serde_json::from_str::<T>(&truncated).is_err());
        assert!(serde_json::from_str::<T>("\"zz\"").is_err());
    }

    let hex = |bytes: &[u8]| bytes.iter().map(|b| format!("{b:02x}")).collect::<String>();

    let (seckeys, plain) = roster();
    let tweaked = plain.clone().with_plain_tweak(key(9)).unwrap();
    check(&plain, hex(&plain.to_bytes()));
    check(&tweaked, hex(&tweaked.to_bytes()));

    let mut rounds = first_rounds(&seckeys, &plain, MaybePoint::Infinity);
    let pubnonces = exchange_nonces(&mut rounds);
    check(&pubnonces[0], hex(&pubnonces[0].to_bytes()));
    let aggnonce = AggNonce::sum(&pubnonces);
    check(&aggnonce, hex(&aggnonce.to_bytes()));

    let message = b"serde";
    let sig: LiftedSignature = musig2::sign_solo(seckeys[0], message, seed(5));
    check(&sig, hex(&sig.to_bytes()));
    check(&sig.compact(), hex(&sig.compact().to_bytes()));
    let pre: AdaptorSignature = sig.encrypt(key(31));
    check(&pre, hex(&pre.to_bytes()));

    let from_json: LiftedSignature =
        serde_json::from_str(&serde_json::to_string(&sig).unwrap()).unwrap();
    musig2::verify_single(seckeys[0].base_point_mul(), from_json, message).unwrap();
}
