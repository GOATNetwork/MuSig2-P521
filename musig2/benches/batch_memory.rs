//! Peak heap memory of one `verify_batch_across_sessions` call, for a
//! 100-signer committee and a growing number of sessions.
//!
//! A combination of `k` partial signatures over `N` signers has `2k + N`
//! terms. Batches whose combination exceeds `MAX_BATCH_TERMS` are checked in
//! chunks, and the `(session, position)` items are generated one chunk at a
//! time, so the peak should grow with the batch only until the first chunk
//! is full, and then stay flat.
//!
//! Not a Criterion bench: it counts allocations with a wrapping global
//! allocator and prints one line per batch size.
//!
//! Run with:
//!   cargo bench --no-default-features --features p521,rand --bench batch_memory

use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::time::Instant;

use musig2::secp::{MaybePoint, Point, Scalar};
use musig2::{
    sign_partial, verify_batch_across_sessions, AggNonce, KeyAggContext, Keypair, PartialSignature,
    PubNonce, SecNonce, SessionBatch, SessionVerificationContext, MAX_BATCH_TERMS,
};

struct Counting;

static CURRENT: AtomicUsize = AtomicUsize::new(0);
static PEAK: AtomicUsize = AtomicUsize::new(0);

unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let p = System.alloc(layout);
        if !p.is_null() {
            let now = CURRENT.fetch_add(layout.size(), Relaxed) + layout.size();
            PEAK.fetch_max(now, Relaxed);
        }
        p
    }
    unsafe fn dealloc(&self, p: *mut u8, layout: Layout) {
        CURRENT.fetch_sub(layout.size(), Relaxed);
        System.dealloc(p, layout)
    }
}

#[global_allocator]
static ALLOC: Counting = Counting;

const SIGNERS: usize = 100;

struct Signed {
    message: Vec<u8>,
    pubnonces: Vec<PubNonce>,
    aggnonce: AggNonce,
    psigs: Vec<PartialSignature>,
}

fn main() {
    // `cargo bench` passes `--bench`; nothing else to parse.
    let mut rng = rand::thread_rng();
    let keypairs: Vec<Keypair> = (0..SIGNERS)
        .map(|_| Keypair::new(Scalar::random(&mut rng)))
        .collect();
    let pubkeys: Vec<Point> = keypairs.iter().map(|kp| kp.pubkey()).collect();
    let keyagg = KeyAggContext::new(pubkeys.clone()).expect("key aggregation");

    println!("MAX_BATCH_TERMS = {MAX_BATCH_TERMS}, {SIGNERS} signers");
    println!(
        "{:>9} {:>10} {:>12} {:>14} {:>10}",
        "sessions", "partials", "terms", "peak heap", "time"
    );

    let mut signed: Vec<Signed> = Vec::new();
    for sessions in [1usize, 10, 50, 100, 160, 200, 320, 400] {
        while signed.len() < sessions {
            let message = format!("pre-signed transaction {}", signed.len()).into_bytes();
            let secnonces: Vec<SecNonce> = keypairs
                .iter()
                .map(|kp| {
                    SecNonce::build_with_seckey(&mut rng, *kp)
                        .with_message(&message)
                        .build()
                })
                .collect();
            let pubnonces: Vec<PubNonce> = secnonces.iter().map(|sn| sn.public_nonce()).collect();
            let aggnonce = AggNonce::sum(pubnonces.iter());
            let psigs = keypairs
                .iter()
                .zip(secnonces)
                .map(|(kp, sn)| sign_partial(&keyagg, *kp, sn, &aggnonce, &message).expect("sign"))
                .collect();
            signed.push(Signed {
                message,
                pubnonces,
                aggnonce,
                psigs,
            });
        }
        let contexts: Vec<SessionVerificationContext<'_>> = signed[..sessions]
            .iter()
            .map(|s| {
                SessionVerificationContext::new(
                    &keyagg,
                    &s.aggnonce,
                    MaybePoint::Infinity,
                    &s.message,
                )
            })
            .collect::<Result<_, _>>()
            .expect("context");
        let batches: Vec<SessionBatch<'_>> = signed[..sessions]
            .iter()
            .zip(&contexts)
            .map(|(s, context)| SessionBatch {
                context,
                partial_signatures: &s.psigs,
                pubkeys: &pubkeys,
                pubnonces: &s.pubnonces,
            })
            .collect();

        let base = CURRENT.load(Relaxed);
        PEAK.store(base, Relaxed);
        let start = Instant::now();
        verify_batch_across_sessions(&mut rng, &batches).expect("valid batch");
        let elapsed = start.elapsed();
        let peak = PEAK.load(Relaxed) - base;

        let partials = sessions * SIGNERS;
        println!(
            "{:>9} {:>10} {:>12} {:>11.1} KiB {:>8.0} ms",
            sessions,
            partials,
            2 * partials + SIGNERS,
            peak as f64 / 1024.0,
            elapsed.as_secs_f64() * 1e3
        );
    }
}
