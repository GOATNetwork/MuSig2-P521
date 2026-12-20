//! The state-machine API with a 100-signer committee: one signer's
//! `SecondRound` receiving the other 99 partial signatures, each checked as
//! it arrives. Receiving a partial signature already on file verifies it
//! again and then changes nothing, so the same round is reused every
//! iteration.
//!
//! Run with:
//!   cargo bench --no-default-features --features p521,rand --bench rounds

use std::time::Duration;

use criterion::{criterion_group, criterion_main, Criterion};
use musig2::secp::{Point, Scalar};
use musig2::{FirstRound, KeyAggContext, PartialSignature, PubNonce, SecNonceSpices, SecondRound};

const SIGNERS: usize = 100;

fn bench_rounds(c: &mut Criterion) {
    let mut rng = rand::thread_rng();
    let seckeys: Vec<Scalar> = (0..SIGNERS).map(|_| Scalar::random(&mut rng)).collect();
    let pubkeys: Vec<Point> = seckeys.iter().map(|sk| sk.base_point_mul()).collect();
    let key_agg_ctx = KeyAggContext::new(pubkeys).expect("key aggregation");
    let message = b"benchmark message for a 100-signer musig2 session";

    let mut first_rounds: Vec<FirstRound> = seckeys
        .iter()
        .enumerate()
        .map(|(i, &sk)| {
            FirstRound::new(
                key_agg_ctx.clone(),
                &mut rng,
                i,
                SecNonceSpices::new().with_seckey(sk).with_message(message),
            )
            .expect("first round")
        })
        .collect();
    let pubnonces: Vec<PubNonce> = first_rounds.iter().map(|r| r.our_public_nonce()).collect();
    for round in first_rounds.iter_mut() {
        for (i, nonce) in pubnonces.iter().enumerate() {
            round.receive_nonce(i, nonce.clone()).expect("nonce");
        }
    }
    let mut second_rounds: Vec<SecondRound<&[u8]>> = first_rounds
        .into_iter()
        .zip(&seckeys)
        .map(|(round, &sk)| round.finalize(sk, &message[..]).expect("finalize"))
        .collect();
    let signatures: Vec<PartialSignature> =
        second_rounds.iter().map(|r| r.our_signature()).collect();
    let round = &mut second_rounds[0];

    let mut group = c.benchmark_group("rounds_100");
    group.sample_size(10);
    group.measurement_time(Duration::from_secs(20));
    group.bench_function("second_round_receive_99", |b| {
        b.iter(|| {
            for (i, &sig) in signatures.iter().enumerate().skip(1) {
                round
                    .receive_signature(i, sig)
                    .expect("valid partial signature");
            }
        })
    });
    group.finish();
}

criterion_group!(benches, bench_rounds);
criterion_main!(benches);
