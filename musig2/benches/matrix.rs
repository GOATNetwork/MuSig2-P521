//! Every verification path, across committee sizes, with median time and
//! peak heap per operation. Run it once per backend to compare, for example,
//! libp521 Draft 4 and Draft 5:
//!
//!   cargo bench --no-default-features --features p521,rand --bench matrix
//!   cargo bench --no-default-features --features p521-short-challenge,rand --bench matrix
//!
//! Operations, for one committee of `N` signers and one message:
//!
//! - `single`: `verify_single` of the aggregated signature.
//! - `individual`: `verify_partial` for each of the `N` shares.
//! - `shared`: one `SessionVerificationContext`, then `verify` for each share.
//! - `batch`: one context, then `verify_batch` (factored form from 8 shares).
//! - `committee`: one context, then `verify_complete_committee`.
//! - `per_session_x10`: 10 sessions, one context and `verify_batch` each.
//! - `cross_session_x10`: the same 10 sessions in one
//!   `verify_batch_across_sessions` call (merged key terms).
//! - `fault_bisect`: `verify_batch` with one tampered share, which bisects.
//!
//! Contexts are built inside the timed operation. Not a Criterion bench: it
//! counts allocations with a wrapping global allocator and prints CSV.

use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::time::Instant;

use musig2::secp::{MaybePoint, MaybeScalar, Point, Scalar};
use musig2::{
    aggregate_partial_signatures, sign_partial, verify_batch_across_sessions, verify_partial,
    verify_single, AggNonce, CompactSignature, KeyAggContext, Keypair, PartialSignature, PubNonce,
    SecNonce, SessionBatch, SessionVerificationContext,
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

const SIZES: [usize; 4] = [10, 32, 100, 256];
const SESSIONS: usize = 10;

struct Session {
    message: Vec<u8>,
    pubnonces: Vec<PubNonce>,
    aggnonce: AggNonce,
    psigs: Vec<PartialSignature>,
    signature: CompactSignature,
}

fn session(keypairs: &[Keypair], keyagg: &KeyAggContext, j: usize) -> Session {
    let mut rng = rand::thread_rng();
    let message = format!("pre-signed transaction {j}").into_bytes();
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
    let psigs: Vec<PartialSignature> = keypairs
        .iter()
        .zip(secnonces)
        .map(|(kp, sn)| sign_partial(keyagg, *kp, sn, &aggnonce, &message).expect("sign"))
        .collect();
    let signature =
        aggregate_partial_signatures(keyagg, &aggnonce, psigs.iter().copied(), &message)
            .expect("aggregate");
    Session {
        message,
        pubnonces,
        aggnonce,
        psigs,
        signature,
    }
}

/// Median wall time over enough runs to fill about a second (at least 3),
/// and the peak heap growth of one run.
fn measure(f: &mut dyn FnMut()) -> (f64, usize) {
    let base = CURRENT.load(Relaxed);
    PEAK.store(base, Relaxed);
    let start = Instant::now();
    f();
    let first = start.elapsed().as_secs_f64();
    let peak = PEAK.load(Relaxed).saturating_sub(base);
    let runs = ((1.0 / first.max(1e-6)) as usize).clamp(3, 200);
    let mut times: Vec<f64> = (0..runs)
        .map(|_| {
            let start = Instant::now();
            f();
            start.elapsed().as_secs_f64()
        })
        .collect();
    times.sort_by(|a, b| a.partial_cmp(b).unwrap());
    (times[runs / 2] * 1e3, peak)
}

fn main() {
    let mut rng = rand::thread_rng();
    println!("suite,signers,operation,median_ms,peak_kib");
    for n in SIZES {
        let keypairs: Vec<Keypair> = (0..n)
            .map(|_| Keypair::new(Scalar::random(&mut rng)))
            .collect();
        let pubkeys: Vec<Point> = keypairs.iter().map(|kp| kp.pubkey()).collect();
        let keyagg = KeyAggContext::new(pubkeys.clone()).expect("key aggregation");
        let q: Point = keyagg.aggregated_pubkey();
        let sessions: Vec<Session> = (0..SESSIONS)
            .map(|j| session(&keypairs, &keyagg, j))
            .collect();
        let s = &sessions[0];
        let ctx = || {
            SessionVerificationContext::new(&keyagg, &s.aggnonce, MaybePoint::Infinity, &s.message)
                .unwrap()
        };
        let mut tampered = s.psigs.clone();
        tampered[n / 3] = MaybeScalar::from(tampered[n / 3]) + MaybeScalar::one();

        let mut ops: Vec<(&str, Box<dyn FnMut() + '_>)> = vec![
            (
                "single",
                Box::new(|| verify_single(q, s.signature, &s.message).unwrap()),
            ),
            (
                "individual",
                Box::new(|| {
                    for i in 0..n {
                        verify_partial(
                            &keyagg,
                            s.psigs[i],
                            &s.aggnonce,
                            pubkeys[i],
                            &s.pubnonces[i],
                            &s.message,
                        )
                        .unwrap();
                    }
                }),
            ),
            (
                "shared",
                Box::new(|| {
                    let c = ctx();
                    for i in 0..n {
                        c.verify(s.psigs[i], pubkeys[i], &s.pubnonces[i]).unwrap();
                    }
                }),
            ),
            (
                "batch",
                Box::new(|| {
                    ctx()
                        .verify_batch(&mut rand::thread_rng(), &s.psigs, &pubkeys, &s.pubnonces)
                        .unwrap()
                }),
            ),
            (
                "committee",
                Box::new(|| {
                    ctx()
                        .verify_complete_committee(
                            &mut rand::thread_rng(),
                            &s.psigs,
                            &pubkeys,
                            &s.pubnonces,
                        )
                        .unwrap()
                }),
            ),
            (
                "per_session_x10",
                Box::new(|| {
                    for s in &sessions {
                        SessionVerificationContext::new(
                            &keyagg,
                            &s.aggnonce,
                            MaybePoint::Infinity,
                            &s.message,
                        )
                        .unwrap()
                        .verify_batch(&mut rand::thread_rng(), &s.psigs, &pubkeys, &s.pubnonces)
                        .unwrap();
                    }
                }),
            ),
            (
                "cross_session_x10",
                Box::new(|| {
                    let contexts: Vec<SessionVerificationContext<'_>> = sessions
                        .iter()
                        .map(|s| {
                            SessionVerificationContext::new(
                                &keyagg,
                                &s.aggnonce,
                                MaybePoint::Infinity,
                                &s.message,
                            )
                            .unwrap()
                        })
                        .collect();
                    let batches: Vec<SessionBatch<'_>> = sessions
                        .iter()
                        .zip(&contexts)
                        .map(|(s, context)| SessionBatch {
                            context,
                            partial_signatures: &s.psigs,
                            pubkeys: &pubkeys,
                            pubnonces: &s.pubnonces,
                        })
                        .collect();
                    verify_batch_across_sessions(&mut rand::thread_rng(), &batches).unwrap();
                }),
            ),
            (
                "fault_bisect",
                Box::new(|| {
                    assert!(ctx()
                        .verify_batch(&mut rand::thread_rng(), &tampered, &pubkeys, &s.pubnonces)
                        .is_err())
                }),
            ),
        ];
        for (name, op) in ops.iter_mut() {
            let (ms, peak) = measure(op.as_mut());
            println!(
                "{},{n},{name},{ms:.3},{:.1}",
                musig2::ciphersuite::ID,
                peak as f64 / 1024.0
            );
        }
    }
}
