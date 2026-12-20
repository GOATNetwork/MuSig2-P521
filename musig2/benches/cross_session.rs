//! Many sessions by one 100-signer committee, the shape of a BitVM-style
//! pre-signing workload: `M` sessions, each with its own message and nonces,
//! all under the same key aggregation.
//!
//! - `per_session_batch`: `verify_batch` once per session.
//! - `cross_session_batch`: one `verify_batch_across_sessions` call, which
//!   merges each signer's key terms across the sessions.
//!
//! Both build the session contexts inside the timed loop.
//!
//! Run with:
//!   cargo bench --no-default-features --features p521,rand --bench cross_session

use std::time::Duration;

use criterion::{criterion_group, criterion_main, BenchmarkId, Criterion};
use musig2::secp::{MaybePoint, Point, Scalar};
use musig2::{
    sign_partial, verify_batch_across_sessions, AggNonce, KeyAggContext, Keypair, PartialSignature,
    PubNonce, SecNonce, SessionBatch, SessionVerificationContext,
};

const SIGNERS: usize = 100;

struct Signed {
    message: Vec<u8>,
    pubnonces: Vec<PubNonce>,
    aggnonce: AggNonce,
    psigs: Vec<PartialSignature>,
}

fn bench_cross_session(c: &mut Criterion) {
    let mut rng = rand::thread_rng();
    let keypairs: Vec<Keypair> = (0..SIGNERS)
        .map(|_| Keypair::new(Scalar::random(&mut rng)))
        .collect();
    let pubkeys: Vec<Point> = keypairs.iter().map(|kp| kp.pubkey()).collect();
    let keyagg = KeyAggContext::new(pubkeys.clone()).expect("key aggregation");

    let mut group = c.benchmark_group("committee_100_sessions");
    group.sample_size(10);
    group.measurement_time(Duration::from_secs(20));

    for sessions in [1usize, 10] {
        let signed: Vec<Signed> = (0..sessions)
            .map(|j| {
                let message = format!("pre-signed transaction {j}").into_bytes();
                let secnonces: Vec<SecNonce> = keypairs
                    .iter()
                    .map(|kp| {
                        SecNonce::build_with_seckey(&mut rng, *kp)
                            .with_message(&message)
                            .build()
                    })
                    .collect();
                let pubnonces: Vec<PubNonce> =
                    secnonces.iter().map(|sn| sn.public_nonce()).collect();
                let aggnonce = AggNonce::sum(pubnonces.iter());
                let psigs = keypairs
                    .iter()
                    .zip(secnonces)
                    .map(|(kp, sn)| {
                        sign_partial(&keyagg, *kp, sn, &aggnonce, &message).expect("sign")
                    })
                    .collect();
                Signed {
                    message,
                    pubnonces,
                    aggnonce,
                    psigs,
                }
            })
            .collect();

        group.bench_with_input(
            BenchmarkId::new("per_session_batch", sessions),
            &signed,
            |b, signed| {
                let mut rng = rand::thread_rng();
                b.iter(|| {
                    for s in signed {
                        SessionVerificationContext::new(
                            &keyagg,
                            &s.aggnonce,
                            MaybePoint::Infinity,
                            &s.message,
                        )
                        .expect("session")
                        .verify_batch(&mut rng, &s.psigs, &pubkeys, &s.pubnonces)
                        .expect("verify batch");
                    }
                })
            },
        );

        group.bench_with_input(
            BenchmarkId::new("cross_session_batch", sessions),
            &signed,
            |b, signed| {
                let mut rng = rand::thread_rng();
                b.iter(|| {
                    let contexts: Vec<SessionVerificationContext> = signed
                        .iter()
                        .map(|s| {
                            SessionVerificationContext::new(
                                &keyagg,
                                &s.aggnonce,
                                MaybePoint::Infinity,
                                &s.message,
                            )
                            .expect("session")
                        })
                        .collect();
                    let batches: Vec<SessionBatch> = contexts
                        .iter()
                        .zip(signed)
                        .map(|(context, s)| SessionBatch {
                            context,
                            partial_signatures: &s.psigs,
                            pubkeys: &pubkeys,
                            pubnonces: &s.pubnonces,
                        })
                        .collect();
                    verify_batch_across_sessions(&mut rng, &batches).expect("verify batch");
                })
            },
        );
    }
    group.finish();
}

criterion_group!(benches, bench_cross_session);
criterion_main!(benches);
