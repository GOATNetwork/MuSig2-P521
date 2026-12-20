//! `SessionVerificationContext` must accept and reject exactly what
//! `verify_partial` does, on every backend.

use musig2::errors::VerifyError;
use musig2::secp::{MaybePoint, MaybeScalar, Point, Scalar, G};
use musig2::{
    adaptor, verify_partial, AggNonce, KeyAggContext, Keypair, PartialSignature, PubNonce,
    SecNonce, SessionVerificationContext,
};

struct Session {
    keyagg: KeyAggContext,
    pubkeys: Vec<Point>,
    pubnonces: Vec<PubNonce>,
    aggnonce: AggNonce,
    psigs: Vec<PartialSignature>,
}

const MESSAGE: &[u8] = b"shared session verification";

fn session(signers: usize, adaptor_point: MaybePoint) -> Session {
    let mut rng = rand::thread_rng();
    let keypairs: Vec<Keypair> = (0..signers)
        .map(|_| Keypair::new(Scalar::random(&mut rng)))
        .collect();
    let pubkeys: Vec<Point> = keypairs.iter().map(|kp| kp.pubkey()).collect();
    let keyagg = KeyAggContext::new(pubkeys.clone()).unwrap();
    let secnonces: Vec<SecNonce> = keypairs
        .iter()
        .map(|kp| {
            SecNonce::build_with_seckey(&mut rng, *kp)
                .with_message(&MESSAGE)
                .build()
        })
        .collect();
    let pubnonces: Vec<PubNonce> = secnonces.iter().map(|sn| sn.public_nonce()).collect();
    let aggnonce = AggNonce::sum(pubnonces.iter());
    let psigs = keypairs
        .iter()
        .zip(secnonces)
        .map(|(kp, sn)| {
            adaptor::sign_partial(&keyagg, *kp, sn, &aggnonce, adaptor_point, MESSAGE).unwrap()
        })
        .collect();
    Session {
        keyagg,
        pubkeys,
        pubnonces,
        aggnonce,
        psigs,
    }
}

#[test]
fn shared_context_accepts_every_valid_partial() {
    let s = session(7, MaybePoint::Infinity);
    let ctx =
        SessionVerificationContext::new(&s.keyagg, &s.aggnonce, MaybePoint::Infinity, MESSAGE)
            .unwrap();
    for i in 0..s.pubkeys.len() {
        verify_partial(
            &s.keyagg,
            s.psigs[i],
            &s.aggnonce,
            s.pubkeys[i],
            &s.pubnonces[i],
            MESSAGE,
        )
        .unwrap();
        ctx.verify(s.psigs[i], s.pubkeys[i], &s.pubnonces[i])
            .unwrap();
    }
}

#[test]
fn shared_context_rejects_what_verify_partial_rejects() {
    let s = session(5, MaybePoint::Infinity);
    let ctx =
        SessionVerificationContext::new(&s.keyagg, &s.aggnonce, MaybePoint::Infinity, MESSAGE)
            .unwrap();

    // A tampered share.
    let bad = MaybeScalar::from(s.psigs[0]) + MaybeScalar::one();
    assert_eq!(
        ctx.verify(bad, s.pubkeys[0], &s.pubnonces[0]),
        Err(VerifyError::BadSignature)
    );
    assert_eq!(
        verify_partial(
            &s.keyagg,
            bad,
            &s.aggnonce,
            s.pubkeys[0],
            &s.pubnonces[0],
            MESSAGE
        ),
        Err(VerifyError::BadSignature)
    );

    // Someone else's share, key or nonce.
    assert_eq!(
        ctx.verify(s.psigs[1], s.pubkeys[0], &s.pubnonces[0]),
        Err(VerifyError::BadSignature)
    );
    assert_eq!(
        ctx.verify(s.psigs[0], s.pubkeys[1], &s.pubnonces[0]),
        Err(VerifyError::BadSignature)
    );
    assert_eq!(
        ctx.verify(s.psigs[0], s.pubkeys[0], &s.pubnonces[1]),
        Err(VerifyError::BadSignature)
    );

    // A key outside the group.
    let stranger = Scalar::random(&mut rand::thread_rng()) * G;
    assert_eq!(
        ctx.verify(s.psigs[0], stranger, &s.pubnonces[0]),
        Err(VerifyError::UnknownKey)
    );

    // A context for another message rejects every share.
    let other =
        SessionVerificationContext::new(&s.keyagg, &s.aggnonce, MaybePoint::Infinity, b"other")
            .unwrap();
    for i in 0..s.pubkeys.len() {
        assert_eq!(
            other.verify(s.psigs[i], s.pubkeys[i], &s.pubnonces[i]),
            Err(VerifyError::BadSignature)
        );
    }
}

#[test]
fn shared_context_with_an_adaptor_point() {
    let adaptor_point = MaybePoint::from(Scalar::random(&mut rand::thread_rng()) * G);
    let s = session(4, adaptor_point);
    let ctx =
        SessionVerificationContext::new(&s.keyagg, &s.aggnonce, adaptor_point, MESSAGE).unwrap();
    let plain =
        SessionVerificationContext::new(&s.keyagg, &s.aggnonce, MaybePoint::Infinity, MESSAGE)
            .unwrap();
    for i in 0..s.pubkeys.len() {
        ctx.verify(s.psigs[i], s.pubkeys[i], &s.pubnonces[i])
            .unwrap();
        adaptor::verify_partial(
            &s.keyagg,
            s.psigs[i],
            &s.aggnonce,
            adaptor_point,
            s.pubkeys[i],
            &s.pubnonces[i],
            MESSAGE,
        )
        .unwrap();
        assert!(plain
            .verify(s.psigs[i], s.pubkeys[i], &s.pubnonces[i])
            .is_err());
    }
}

mod batch {
    use super::*;
    use musig2::errors::BatchVerifyError;

    fn ctx(s: &Session) -> SessionVerificationContext<'_> {
        SessionVerificationContext::new(&s.keyagg, &s.aggnonce, MaybePoint::Infinity, MESSAGE)
            .unwrap()
    }

    #[test]
    fn complete_committee_accepts_the_whole_session_in_any_order() {
        let s = session(6, MaybePoint::Infinity);
        let mut rng = rand::thread_rng();
        ctx(&s)
            .verify_complete_committee(&mut rng, &s.psigs, &s.pubkeys, &s.pubnonces)
            .unwrap();
        let order = [3, 0, 5, 1, 4, 2];
        let psigs: Vec<_> = order.iter().map(|&i| s.psigs[i]).collect();
        let pubkeys: Vec<_> = order.iter().map(|&i| s.pubkeys[i]).collect();
        let pubnonces: Vec<_> = order.iter().map(|&i| s.pubnonces[i].clone()).collect();
        ctx(&s)
            .verify_complete_committee(&mut rng, &psigs, &pubkeys, &pubnonces)
            .unwrap();
    }

    #[test]
    fn complete_committee_rejects_a_partial_committee() {
        let s = session(5, MaybePoint::Infinity);
        let mut rng = rand::thread_rng();
        let c = ctx(&s);

        // Every share given is valid, so verify_batch accepts the subset.
        c.verify_batch(&mut rng, &s.psigs[..4], &s.pubkeys[..4], &s.pubnonces[..4])
            .unwrap();
        assert_eq!(
            c.verify_complete_committee(
                &mut rng,
                &s.psigs[..4],
                &s.pubkeys[..4],
                &s.pubnonces[..4]
            ),
            Err(BatchVerifyError::NotCommittee)
        );

        // One signer twice in place of another.
        let mut psigs = s.psigs.clone();
        let mut pubkeys = s.pubkeys.clone();
        let mut pubnonces = s.pubnonces.clone();
        psigs[4] = psigs[0];
        pubkeys[4] = pubkeys[0];
        pubnonces[4] = pubnonces[0].clone();
        assert_eq!(
            c.verify_complete_committee(&mut rng, &psigs, &pubkeys, &pubnonces),
            Err(BatchVerifyError::NotCommittee)
        );

        // A key outside the group.
        let mut pubkeys = s.pubkeys.clone();
        pubkeys[2] = Scalar::random(&mut rng) * G;
        assert_eq!(
            c.verify_complete_committee(&mut rng, &s.psigs, &pubkeys, &s.pubnonces),
            Err(BatchVerifyError::NotCommittee)
        );

        assert_eq!(
            c.verify_complete_committee(&mut rng, &s.psigs[..4], &s.pubkeys, &s.pubnonces),
            Err(BatchVerifyError::LengthMismatch)
        );
    }

    #[test]
    fn complete_committee_rejects_nonces_from_another_session() {
        let s = session(4, MaybePoint::Infinity);
        let other = session(4, MaybePoint::Infinity);
        let mut rng = rand::thread_rng();
        let mut pubnonces = s.pubnonces.clone();
        pubnonces[1] = other.pubnonces[1].clone();
        assert_eq!(
            ctx(&s).verify_complete_committee(&mut rng, &s.psigs, &s.pubkeys, &pubnonces),
            Err(BatchVerifyError::NonceMismatch)
        );
    }

    #[test]
    fn complete_committee_still_finds_bad_shares() {
        let s = session(6, MaybePoint::Infinity);
        let mut psigs = s.psigs.clone();
        psigs[3] = MaybeScalar::from(psigs[3]) + MaybeScalar::one();
        assert_eq!(
            ctx(&s).verify_complete_committee(
                &mut rand::thread_rng(),
                &psigs,
                &s.pubkeys,
                &s.pubnonces
            ),
            Err(BatchVerifyError::Invalid(vec![3]))
        );
    }

    // libp521 rejects a repeated key at key aggregation.

    #[test]
    fn accepts_a_valid_session() {
        let s = session(9, MaybePoint::Infinity);
        let mut rng = rand::thread_rng();
        for _ in 0..4 {
            ctx(&s)
                .verify_batch(&mut rng, &s.psigs, &s.pubkeys, &s.pubnonces)
                .unwrap();
        }
    }

    #[test]
    fn identifies_each_bad_share() {
        let s = session(8, MaybePoint::Infinity);
        let mut rng = rand::thread_rng();
        let mut psigs = s.psigs.clone();
        for bad in [0, 5] {
            psigs[bad] = MaybeScalar::from(psigs[bad]) + MaybeScalar::one();
        }
        assert_eq!(
            ctx(&s).verify_batch(&mut rng, &psigs, &s.pubkeys, &s.pubnonces),
            Err(BatchVerifyError::Invalid(vec![0, 5]))
        );

        // Two shares swapped: each fails on its own, though their sum is right.
        let mut swapped = s.psigs.clone();
        swapped.swap(2, 3);
        assert_eq!(
            ctx(&s).verify_batch(&mut rng, &swapped, &s.pubkeys, &s.pubnonces),
            Err(BatchVerifyError::Invalid(vec![2, 3]))
        );

        // Shifting value from one share to another keeps the unweighted sum.
        let mut shifted = s.psigs.clone();
        shifted[1] = MaybeScalar::from(shifted[1]) + MaybeScalar::one();
        shifted[4] = MaybeScalar::from(shifted[4]) - MaybeScalar::one();
        assert_eq!(
            ctx(&s).verify_batch(&mut rng, &shifted, &s.pubkeys, &s.pubnonces),
            Err(BatchVerifyError::Invalid(vec![1, 4]))
        );
    }

    #[test]
    fn rejects_a_key_outside_the_group() {
        let s = session(4, MaybePoint::Infinity);
        let mut pubkeys = s.pubkeys.clone();
        pubkeys[2] = Scalar::random(&mut rand::thread_rng()) * G;
        assert_eq!(
            ctx(&s).verify_batch(&mut rand::thread_rng(), &s.psigs, &pubkeys, &s.pubnonces),
            Err(BatchVerifyError::Invalid(vec![2]))
        );
    }

    #[test]
    fn checks_its_inputs() {
        let s = session(3, MaybePoint::Infinity);
        let mut rng = rand::thread_rng();
        let c = ctx(&s);
        assert_eq!(
            c.verify_batch(&mut rng, &s.psigs[..2], &s.pubkeys, &s.pubnonces),
            Err(BatchVerifyError::LengthMismatch)
        );
        assert_eq!(
            c.verify_batch(&mut rng, &[], &[], &[]),
            Err(BatchVerifyError::Empty)
        );
        c.verify_batch(
            &mut rng,
            &s.psigs[1..2],
            &s.pubkeys[1..2],
            &s.pubnonces[1..2],
        )
        .unwrap();
        assert_eq!(
            c.verify_batch(
                &mut rng,
                &s.psigs[1..2],
                &s.pubkeys[2..3],
                &s.pubnonces[1..2]
            ),
            Err(BatchVerifyError::Invalid(vec![0]))
        );
    }

    #[test]
    fn works_with_an_adaptor_point() {
        let adaptor_point = MaybePoint::from(Scalar::random(&mut rand::thread_rng()) * G);
        let s = session(5, adaptor_point);
        SessionVerificationContext::new(&s.keyagg, &s.aggnonce, adaptor_point, MESSAGE)
            .unwrap()
            .verify_batch(&mut rand::thread_rng(), &s.psigs, &s.pubkeys, &s.pubnonces)
            .unwrap();
        assert!(ctx(&s)
            .verify_batch(&mut rand::thread_rng(), &s.psigs, &s.pubkeys, &s.pubnonces)
            .is_err());
    }
}

mod cross_session {
    use super::*;
    use musig2::errors::CrossSessionVerifyError;
    use musig2::{
        verify_batch_across_sessions, verify_complete_committees_across_sessions, SessionBatch,
    };

    struct Group {
        keypairs: Vec<Keypair>,
        pubkeys: Vec<Point>,
    }

    struct Signed {
        keyagg: KeyAggContext,
        pubnonces: Vec<PubNonce>,
        aggnonce: AggNonce,
        psigs: Vec<PartialSignature>,
        message: Vec<u8>,
    }

    fn group(n: usize) -> Group {
        let keypairs: Vec<Keypair> = (0..n)
            .map(|_| Keypair::new(Scalar::random(&mut rand::thread_rng())))
            .collect();
        let pubkeys = keypairs.iter().map(|kp| kp.pubkey()).collect();
        Group { keypairs, pubkeys }
    }

    fn sign(g: &Group, keyagg: KeyAggContext, message: Vec<u8>) -> Signed {
        let mut rng = rand::thread_rng();
        let secnonces: Vec<SecNonce> = g
            .keypairs
            .iter()
            .map(|kp| {
                SecNonce::build_with_seckey(&mut rng, *kp)
                    .with_message(&message)
                    .build()
            })
            .collect();
        let pubnonces: Vec<PubNonce> = secnonces.iter().map(|sn| sn.public_nonce()).collect();
        let aggnonce = AggNonce::sum(pubnonces.iter());
        let psigs = g
            .keypairs
            .iter()
            .zip(secnonces)
            .map(|(kp, sn)| musig2::sign_partial(&keyagg, *kp, sn, &aggnonce, &message).unwrap())
            .collect();
        Signed {
            keyagg,
            pubnonces,
            aggnonce,
            psigs,
            message,
        }
    }

    fn sessions(g: &Group, m: usize) -> Vec<Signed> {
        let keyagg = KeyAggContext::new(g.pubkeys.clone()).unwrap();
        let mut out: Vec<Signed> = (0..m)
            .map(|j| sign(g, keyagg.clone(), format!("session {j}").into_bytes()))
            .collect();
        // A tweaked session: same effective keys, another aggregated key.
        let tweaked = keyagg
            .clone()
            .with_plain_tweak(Scalar::random(&mut rand::thread_rng()))
            .unwrap();
        out.push(sign(g, tweaked, b"tweaked session".to_vec()));
        out
    }

    fn check(
        g: &Group,
        signed: &[Signed],
        psigs: &[Vec<PartialSignature>],
    ) -> Result<(), CrossSessionVerifyError> {
        let contexts: Vec<SessionVerificationContext> = signed
            .iter()
            .map(|s| {
                SessionVerificationContext::new(
                    &s.keyagg,
                    &s.aggnonce,
                    MaybePoint::Infinity,
                    &s.message,
                )
                .unwrap()
            })
            .collect();
        let batches: Vec<SessionBatch> = contexts
            .iter()
            .zip(signed)
            .zip(psigs)
            .map(|((context, s), p)| SessionBatch {
                context,
                partial_signatures: p,
                pubkeys: &g.pubkeys,
                pubnonces: &s.pubnonces,
            })
            .collect();
        verify_batch_across_sessions(&mut rand::thread_rng(), &batches)
    }

    fn honest(signed: &[Signed]) -> Vec<Vec<PartialSignature>> {
        signed.iter().map(|s| s.psigs.clone()).collect()
    }

    #[test]
    fn accepts_honest_sessions_including_a_tweaked_one() {
        let g = group(6);
        let signed = sessions(&g, 4);
        for _ in 0..3 {
            check(&g, &signed, &honest(&signed)).unwrap();
        }
    }

    #[test]
    fn names_bad_shares_by_session_and_position() {
        let g = group(5);
        let signed = sessions(&g, 3);
        let mut psigs = honest(&signed);
        psigs[1][2] = MaybeScalar::from(psigs[1][2]) + MaybeScalar::one();
        psigs[3][0] = MaybeScalar::from(psigs[3][0]) + MaybeScalar::one();
        assert_eq!(
            check(&g, &signed, &psigs),
            Err(CrossSessionVerifyError::Invalid(vec![(1, 2), (3, 0)]))
        );
    }

    #[test]
    fn catches_a_share_moved_between_sessions() {
        // The same signer's shares in two sessions are swapped. The sum of
        // that signer's key terms is unchanged without per-share weights.
        let g = group(4);
        let signed = sessions(&g, 2);
        let mut psigs = honest(&signed);
        let (a, b) = (psigs[0][1], psigs[1][1]);
        psigs[0][1] = b;
        psigs[1][1] = a;
        assert_eq!(
            check(&g, &signed, &psigs),
            Err(CrossSessionVerifyError::Invalid(vec![(0, 1), (1, 1)]))
        );
    }

    /// `verify_complete_committees_across_sessions` with per-session keys,
    /// nonces and shares, each list given in full.
    fn check_committees(
        signed: &[Signed],
        psigs: &[Vec<PartialSignature>],
        keys: &[Vec<Point>],
        nonces: &[Vec<PubNonce>],
    ) -> Result<(), CrossSessionVerifyError> {
        let contexts: Vec<SessionVerificationContext> = signed
            .iter()
            .map(|s| {
                SessionVerificationContext::new(
                    &s.keyagg,
                    &s.aggnonce,
                    MaybePoint::Infinity,
                    &s.message,
                )
                .unwrap()
            })
            .collect();
        let batches: Vec<SessionBatch> = (0..signed.len())
            .map(|j| SessionBatch {
                context: &contexts[j],
                partial_signatures: &psigs[j],
                pubkeys: &keys[j],
                pubnonces: &nonces[j],
            })
            .collect();
        verify_complete_committees_across_sessions(&mut rand::thread_rng(), &batches)
    }

    #[test]
    fn complete_committees_across_sessions() {
        let g = group(5);
        let signed = sessions(&g, 3);
        let psigs = honest(&signed);
        let keys: Vec<Vec<Point>> = signed.iter().map(|_| g.pubkeys.clone()).collect();
        let nonces: Vec<Vec<PubNonce>> = signed.iter().map(|s| s.pubnonces.clone()).collect();
        check_committees(&signed, &psigs, &keys, &nonces).unwrap();

        // Session 1 without its last signer: every share given is valid, so
        // the plain cross-session batch accepts it.
        let mut short_psigs = psigs.clone();
        let mut short_keys = keys.clone();
        let mut short_nonces = nonces.clone();
        short_psigs[1].pop();
        short_keys[1].pop();
        short_nonces[1].pop();
        assert_eq!(
            check_committees(&signed, &short_psigs, &short_keys, &short_nonces),
            Err(CrossSessionVerifyError::NotCommittee(1))
        );

        // Session 2 lists signer 0 twice in place of signer 4.
        let mut dup_keys = keys.clone();
        dup_keys[2][4] = dup_keys[2][0];
        assert_eq!(
            check_committees(&signed, &psigs, &dup_keys, &nonces),
            Err(CrossSessionVerifyError::NotCommittee(2))
        );

        // Session 3 (the tweaked one) carries a nonce from session 0.
        let mut mixed_nonces = nonces.clone();
        mixed_nonces[3][2] = nonces[0][2].clone();
        assert_eq!(
            check_committees(&signed, &psigs, &keys, &mixed_nonces),
            Err(CrossSessionVerifyError::NonceMismatch(3))
        );

        // A complete committee with a bad share still names it.
        let mut bad = psigs.clone();
        bad[2][3] = MaybeScalar::from(bad[2][3]) + MaybeScalar::one();
        assert_eq!(
            check_committees(&signed, &bad, &keys, &nonces),
            Err(CrossSessionVerifyError::Invalid(vec![(2, 3)]))
        );

        let mut uneven = psigs.clone();
        uneven[0].pop();
        assert_eq!(
            check_committees(&signed, &uneven, &keys, &nonces),
            Err(CrossSessionVerifyError::LengthMismatch(0))
        );
        assert_eq!(
            verify_complete_committees_across_sessions(&mut rand::thread_rng(), &[]),
            Err(CrossSessionVerifyError::Empty)
        );
    }

    #[test]
    fn rejects_mixed_groups_and_bad_input() {
        let g = group(3);
        let mut signed = sessions(&g, 2);
        let other = group(3);
        signed.push(sign(
            &other,
            KeyAggContext::new(other.pubkeys.clone()).unwrap(),
            b"x".to_vec(),
        ));
        assert_eq!(
            check(&g, &signed, &honest(&signed)),
            Err(CrossSessionVerifyError::DifferentGroup(3))
        );
        assert_eq!(
            verify_batch_across_sessions(&mut rand::thread_rng(), &[]),
            Err(CrossSessionVerifyError::Empty)
        );

        let signed = sessions(&g, 1);
        let mut psigs = honest(&signed);
        psigs[0].pop();
        assert_eq!(
            check(&g, &signed, &psigs),
            Err(CrossSessionVerifyError::LengthMismatch(0))
        );
    }
}

mod bisection {
    use super::*;
    use musig2::errors::BatchVerifyError;
    use rand::seq::SliceRandom;

    #[test]
    fn finds_every_fault_pattern() {
        let s = session(33, MaybePoint::Infinity);
        let ctx =
            SessionVerificationContext::new(&s.keyagg, &s.aggnonce, MaybePoint::Infinity, MESSAGE)
                .unwrap();
        let mut rng = rand::thread_rng();

        let mut patterns: Vec<Vec<usize>> = vec![
            vec![],
            vec![0],
            vec![32],
            vec![0, 32],
            (0..33).collect(),
            (10..20).collect(),
            vec![16, 17],
        ];
        for k in [1, 3, 7] {
            let mut all: Vec<usize> = (0..33).collect();
            all.shuffle(&mut rng);
            let mut bad = all[..k].to_vec();
            bad.sort();
            patterns.push(bad);
        }

        for bad in patterns {
            let mut psigs = s.psigs.clone();
            for &i in &bad {
                psigs[i] = MaybeScalar::from(psigs[i]) + MaybeScalar::one();
            }
            let result = ctx.verify_batch(&mut rng, &psigs, &s.pubkeys, &s.pubnonces);
            if bad.is_empty() {
                assert_eq!(result, Ok(()));
            } else {
                assert_eq!(result, Err(BatchVerifyError::Invalid(bad)));
            }
        }
    }
}
