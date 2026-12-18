//! The libp521 draft 4 module: Schnorr and a two-signer MuSig2 session.
//!
//! Run with:
//!   cargo bench --no-default-features --features p521,rand --bench libp521

use std::hint::black_box;

use criterion::{criterion_group, criterion_main, Criterion};
use musig2::libp521::*;

fn secret(v: u8) -> [u8; 66] {
    let mut b = [0u8; 66];
    b[65] = v;
    b
}

fn bench(c: &mut Criterion) {
    let (a, b) = (secret(3), secret(5));
    let msg = [1u8; 32];
    let pk = public_key(&a).unwrap();
    let sig = sign(&a, &msg, &[0; 32]).unwrap();

    c.bench_function("libp521_sign", |bn| bn.iter(|| sign(black_box(&a), &msg, &[0; 32]).unwrap()));
    c.bench_function("libp521_verify", |bn| bn.iter(|| black_box(verify(&pk, &msg, &sig))));

    let keys = vec![public_key(&a).unwrap(), public_key(&b).unwrap()];
    c.bench_function("libp521_key_agg_2", |bn| {
        bn.iter(|| KeyAggContext::new(black_box(keys.clone())).unwrap())
    });

    let ctx = KeyAggContext::new(keys).unwrap();
    c.bench_function("libp521_session_2of2", |bn| {
        bn.iter(|| {
            let na = SecNonce::generate(&ctx, 0, &a, &[7; 32], Some(&msg)).unwrap();
            let nb = SecNonce::generate(&ctx, 1, &b, &[8; 32], Some(&msg)).unwrap();
            let nonces = [na.public_nonce(), nb.public_nonce()];
            let za = sign_partial(&ctx, 0, &a, na, &nonces, &msg).unwrap();
            let zb = sign_partial(&ctx, 1, &b, nb, &nonces, &msg).unwrap();
            black_box(aggregate(&ctx, &nonces, &[za, zb], &msg).unwrap())
        })
    });
}

criterion_group!(benches, bench);
criterion_main!(benches);
