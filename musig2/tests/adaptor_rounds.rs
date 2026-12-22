//! The state-machine API fixes the adaptor point when a session starts
//! (ADVERSARIAL.md, defect 16). Runs on every backend.

use musig2::errors::{RoundFinalizeError, VerifyError};
use musig2::secp::{MaybeScalar, Point, Scalar};
use musig2::{
    AdaptorSignature, FirstRound, KeyAggContext, LiftedSignature, PartialSignature, SecNonceSpices,
    SecondRound,
};

fn session(n: usize, adaptor_point: Point, message: &'static [u8]) -> (Point, AdaptorSignature) {
    let seckeys: Vec<Scalar> = (0..n)
        .map(|_| Scalar::random(&mut rand::rngs::OsRng))
        .collect();
    let key_agg_ctx = KeyAggContext::new(seckeys.iter().map(|sk| sk.base_point_mul())).unwrap();

    let mut first_rounds: Vec<FirstRound> = (0..n)
        .map(|i| {
            FirstRound::new_adaptor(
                key_agg_ctx.clone(),
                &mut rand::rngs::OsRng,
                i,
                adaptor_point,
                SecNonceSpices::new().with_seckey(seckeys[i]),
            )
            .unwrap()
        })
        .collect();
    for round in &first_rounds {
        assert_eq!(round.adaptor_point(), adaptor_point.into());
    }

    let pubnonces: Vec<_> = first_rounds.iter().map(|r| r.our_public_nonce()).collect();
    for round in first_rounds.iter_mut() {
        for (j, nonce) in pubnonces.iter().enumerate() {
            if !round.is_complete() {
                let _ = round.receive_nonce(j, nonce.clone());
            }
        }
    }

    let mut second_rounds: Vec<SecondRound<&[u8]>> = first_rounds
        .into_iter()
        .enumerate()
        .map(|(i, r)| r.finalize(seckeys[i], message).unwrap())
        .collect();
    let psigs: Vec<PartialSignature> = second_rounds.iter().map(|r| r.our_signature()).collect();
    for round in second_rounds.iter_mut() {
        for (j, psig) in psigs.iter().enumerate() {
            if !round.is_complete() {
                let _ = round.receive_signature(j, *psig);
            }
        }
    }

    let mut second_rounds = second_rounds.into_iter();
    let sig = second_rounds
        .next()
        .unwrap()
        .finalize_adaptor::<AdaptorSignature>()
        .unwrap();

    // `finalize` has no adaptor secret, so it must not return a signature
    // for an adaptor session.
    let plain: Result<LiftedSignature, _> = second_rounds.next().unwrap().finalize();
    assert_eq!(
        plain,
        Err(RoundFinalizeError::InvalidAggregatedSignature(
            VerifyError::BadSignature
        ))
    );

    (key_agg_ctx.aggregated_pubkey(), sig)
}

#[test]
fn adaptor_point_fixed_at_first_round() {
    let adaptor_secret = Scalar::random(&mut rand::rngs::OsRng);
    let adaptor_point = adaptor_secret.base_point_mul();
    let message: &[u8] = b"adaptor point bound at session start";

    let (pubkey, adaptor_sig) = session(3, adaptor_point, message);
    musig2::adaptor::verify_single(pubkey, &adaptor_sig, message, adaptor_point)
        .expect("adaptor signature should verify");

    let sig: LiftedSignature = adaptor_sig.adapt(adaptor_secret).unwrap();
    musig2::verify_single(pubkey, sig, message).expect("adapted signature should verify");

    let revealed: MaybeScalar = adaptor_sig.reveal_secret(&sig).unwrap();
    assert_eq!(revealed, MaybeScalar::Valid(adaptor_secret));
}

#[test]
fn adaptor_signature_does_not_verify_under_another_point() {
    let adaptor_point = Scalar::random(&mut rand::rngs::OsRng).base_point_mul();
    let other_point = Scalar::random(&mut rand::rngs::OsRng).base_point_mul();
    let message: &[u8] = b"wrong adaptor point";

    let (pubkey, adaptor_sig) = session(2, adaptor_point, message);
    assert!(musig2::adaptor::verify_single(pubkey, &adaptor_sig, message, other_point).is_err());
}

#[test]
fn plain_first_round_has_no_adaptor_point() {
    let sk = Scalar::random(&mut rand::rngs::OsRng);
    let other = Scalar::random(&mut rand::rngs::OsRng);
    let ctx = KeyAggContext::new([sk.base_point_mul(), other.base_point_mul()]).unwrap();
    let spices = SecNonceSpices::new().with_seckey(sk);
    let round = FirstRound::new(ctx, &mut rand::rngs::OsRng, 0, spices).unwrap();
    assert_eq!(round.adaptor_point(), musig2::secp::MaybePoint::Infinity);
}
