//! `SessionVerificationContext` must accept and reject exactly what
//! `verify_partial` does, on every backend.

use musig2::errors::VerifyError;
use musig2::secp::{MaybePoint, MaybeScalar, Point, Scalar, G};
use musig2::{
    adaptor, verify_partial, AggNonce, KeyAggContext, Keypair, PartialSignature,
    PubNonce, SecNonce, SessionVerificationContext,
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
    let keypairs: Vec<Keypair> = (0..signers).map(|_| Keypair::new(Scalar::random(&mut rng))).collect();
    let pubkeys: Vec<Point> = keypairs.iter().map(|kp| kp.pubkey()).collect();
    let keyagg = KeyAggContext::new(pubkeys.clone()).unwrap();
    let secnonces: Vec<SecNonce> = keypairs
        .iter()
        .map(|kp| SecNonce::build_with_seckey(&mut rng, *kp).with_message(&MESSAGE).build())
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
    Session { keyagg, pubkeys, pubnonces, aggnonce, psigs }
}

#[test]
fn shared_context_accepts_every_valid_partial() {
    let s = session(7, MaybePoint::Infinity);
    let ctx = SessionVerificationContext::new(&s.keyagg, &s.aggnonce, MaybePoint::Infinity, MESSAGE).unwrap();
    for i in 0..s.pubkeys.len() {
        verify_partial(&s.keyagg, s.psigs[i], &s.aggnonce, s.pubkeys[i], &s.pubnonces[i], MESSAGE).unwrap();
        ctx.verify(s.psigs[i], s.pubkeys[i], &s.pubnonces[i]).unwrap();
    }
}

#[test]
fn shared_context_rejects_what_verify_partial_rejects() {
    let s = session(5, MaybePoint::Infinity);
    let ctx = SessionVerificationContext::new(&s.keyagg, &s.aggnonce, MaybePoint::Infinity, MESSAGE).unwrap();

    // A tampered share.
    let bad = MaybeScalar::from(s.psigs[0]) + MaybeScalar::one();
    assert_eq!(ctx.verify(bad, s.pubkeys[0], &s.pubnonces[0]), Err(VerifyError::BadSignature));
    assert_eq!(
        verify_partial(&s.keyagg, bad, &s.aggnonce, s.pubkeys[0], &s.pubnonces[0], MESSAGE),
        Err(VerifyError::BadSignature)
    );

    // Someone else's share, key or nonce.
    assert_eq!(ctx.verify(s.psigs[1], s.pubkeys[0], &s.pubnonces[0]), Err(VerifyError::BadSignature));
    assert_eq!(ctx.verify(s.psigs[0], s.pubkeys[1], &s.pubnonces[0]), Err(VerifyError::BadSignature));
    assert_eq!(ctx.verify(s.psigs[0], s.pubkeys[0], &s.pubnonces[1]), Err(VerifyError::BadSignature));

    // A key outside the group.
    let stranger = Scalar::random(&mut rand::thread_rng()) * G;
    assert_eq!(ctx.verify(s.psigs[0], stranger, &s.pubnonces[0]), Err(VerifyError::UnknownKey));

    // A context for another message rejects every share.
    let other = SessionVerificationContext::new(&s.keyagg, &s.aggnonce, MaybePoint::Infinity, b"other").unwrap();
    for i in 0..s.pubkeys.len() {
        assert_eq!(other.verify(s.psigs[i], s.pubkeys[i], &s.pubnonces[i]), Err(VerifyError::BadSignature));
    }
}

#[test]
fn shared_context_with_an_adaptor_point() {
    let adaptor_point = MaybePoint::from(Scalar::random(&mut rand::thread_rng()) * G);
    let s = session(4, adaptor_point);
    let ctx = SessionVerificationContext::new(&s.keyagg, &s.aggnonce, adaptor_point, MESSAGE).unwrap();
    let plain = SessionVerificationContext::new(&s.keyagg, &s.aggnonce, MaybePoint::Infinity, MESSAGE).unwrap();
    for i in 0..s.pubkeys.len() {
        ctx.verify(s.psigs[i], s.pubkeys[i], &s.pubnonces[i]).unwrap();
        adaptor::verify_partial(&s.keyagg, s.psigs[i], &s.aggnonce, adaptor_point, s.pubkeys[i], &s.pubnonces[i], MESSAGE)
            .unwrap();
        assert!(plain.verify(s.psigs[i], s.pubkeys[i], &s.pubnonces[i]).is_err());
    }
}


mod batch {
    use super::*;
    use musig2::errors::BatchVerifyError;

    fn ctx(s: &Session) -> SessionVerificationContext<'_> {
        SessionVerificationContext::new(&s.keyagg, &s.aggnonce, MaybePoint::Infinity, MESSAGE).unwrap()
    }

    #[test]
    fn accepts_a_valid_session() {
        let s = session(9, MaybePoint::Infinity);
        let mut rng = rand::thread_rng();
        for _ in 0..4 {
            ctx(&s).verify_batch(&mut rng, &s.psigs, &s.pubkeys, &s.pubnonces).unwrap();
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
        assert_eq!(c.verify_batch(&mut rng, &[], &[], &[]), Err(BatchVerifyError::Empty));
        c.verify_batch(&mut rng, &s.psigs[1..2], &s.pubkeys[1..2], &s.pubnonces[1..2]).unwrap();
        assert_eq!(
            c.verify_batch(&mut rng, &s.psigs[1..2], &s.pubkeys[2..3], &s.pubnonces[1..2]),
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
        assert!(ctx(&s).verify_batch(&mut rand::thread_rng(), &s.psigs, &s.pubkeys, &s.pubnonces).is_err());
    }
}
