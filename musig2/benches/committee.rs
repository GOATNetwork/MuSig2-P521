//! A 100-signer session, the committee size of a BitVM-style pre-signing
//! workload. The session (keys, nonces, partial signatures) is built once;
//! each stage is then timed on its own:
//!
//! - `key_agg`: `KeyAggContext::new` over 100 keys.
//! - `verify_all_partials`: `verify_partial` for every signer, as a
//!   coordinator does before aggregating.
//! - `verify_all_partials_shared`: the same checks through one
//!   `SessionVerificationContext`, built inside the timed loop, so the
//!   session's `b`, final nonce and challenge are computed once.
//! - `verify_all_partials_batch`: one `verify_batch` call on that context, a
//!   single random linear combination with 256-bit weights.
//! - `aggregate_and_verify`: `aggregate_partial_signatures`, which checks the
//!   final signature, plus a separate `verify_single`.
//!
//! Run with:
//!   cargo bench --no-default-features --features p521,rand --bench committee

use std::hint::black_box;
use std::time::Duration;

use criterion::{criterion_group, criterion_main, Criterion};
use musig2::secp::{MaybePoint, Point, Scalar};
use musig2::{
    aggregate_partial_signatures, sign_partial, verify_partial, AggNonce, CompactSignature,
    KeyAggContext, Keypair, LiftedSignature, PartialSignature, PubNonce, SecNonce,
    SessionVerificationContext,
};

const SIGNERS: usize = 100;

fn bench_committee(c: &mut Criterion) {
    let keypairs: Vec<Keypair> = (0..SIGNERS)
        .map(|_| Keypair::new(Scalar::random(&mut rand::rngs::OsRng)))
        .collect();
    let pubkeys: Vec<Point> = keypairs.iter().map(|kp| kp.pubkey()).collect();
    let message = b"benchmark message for a 100-signer musig2 session";
    let keyagg = KeyAggContext::new(pubkeys.clone()).expect("key aggregation");

    let secnonces: Vec<SecNonce> = keypairs
        .iter()
        .map(|kp| {
            SecNonce::build_with_seckey(&mut rand::rngs::OsRng, *kp)
                .with_message(message)
                .build()
        })
        .collect();
    let pubnonces: Vec<PubNonce> = secnonces.iter().map(|sn| sn.public_nonce()).collect();
    let aggnonce = AggNonce::sum(pubnonces.iter());
    let psigs: Vec<PartialSignature> = keypairs
        .iter()
        .zip(secnonces)
        .map(|(kp, sn)| sign_partial(&keyagg, *kp, sn, &aggnonce, message).expect("sign"))
        .collect();

    let mut group = c.benchmark_group("committee_100");
    group.sample_size(10);
    group.measurement_time(Duration::from_secs(20));

    group.bench_function("key_agg", |b| {
        b.iter(|| black_box(KeyAggContext::new(pubkeys.clone()).expect("key aggregation")))
    });

    group.bench_function("verify_all_partials", |b| {
        b.iter(|| {
            for i in 0..SIGNERS {
                verify_partial(&keyagg, psigs[i], &aggnonce, pubkeys[i], &pubnonces[i], message)
                    .expect("verify partial");
            }
        })
    });

    group.bench_function("verify_all_partials_shared", |b| {
        b.iter(|| {
            let ctx = SessionVerificationContext::new(&keyagg, &aggnonce, MaybePoint::Infinity, message)
                .expect("session");
            for i in 0..SIGNERS {
                ctx.verify(psigs[i], pubkeys[i], &pubnonces[i]).expect("verify partial");
            }
        })
    });

    group.bench_function("verify_all_partials_batch", |b| {
        let mut rng = rand::thread_rng();
        b.iter(|| {
            SessionVerificationContext::new(&keyagg, &aggnonce, MaybePoint::Infinity, message)
                .expect("session")
                .verify_batch(&mut rng, &psigs, &pubkeys, &pubnonces)
                .expect("verify batch");
        })
    });

    group.bench_function("aggregate_and_verify", |b| {
        b.iter(|| {
            let sig: LiftedSignature =
                aggregate_partial_signatures(&keyagg, &aggnonce, psigs.iter().copied(), message)
                    .expect("aggregate");
            musig2::verify_single(keyagg.aggregated_pubkey::<Point>(), CompactSignature::from(sig), message)
                .expect("verify");
            black_box(sig)
        })
    });
    group.finish();
}

criterion_group!(benches, bench_committee);
criterion_main!(benches);
