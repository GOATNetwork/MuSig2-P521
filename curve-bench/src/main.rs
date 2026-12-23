use sha3::digest::{ExtendableOutput, Update, XofReader};
use std::hint::black_box;
use std::rc::Rc;
use std::time::{Duration, Instant};

fn frame(x: &mut sha3::Shake256, d: &[u8]) {
    x.update(&(d.len() as u64).to_be_bytes());
    x.update(d);
}

pub fn draw(id: &str, tag: &str, fields: &[&[u8]], len: usize) -> Vec<u8> {
    let mut x = sha3::Shake256::default();
    frame(&mut x, id.as_bytes());
    frame(&mut x, b"SHAKE256");
    frame(&mut x, tag.as_bytes());
    x.update(&(len as u64).to_be_bytes());
    for f in fields {
        frame(&mut x, f);
    }
    let mut out = vec![0u8; len];
    x.finalize_xof().read(&mut out);
    out
}

macro_rules! suite {
    ($m:ident, $c:ident, $curve:ident, $id:expr, $sb:expr, $wide:ident, $wl:expr, $dl:expr, $short:expr) => {
        pub mod $m {
            use super::draw;
            use std::sync::LazyLock;
            use $c::elliptic_curve::bigint::{$wide, NonZero};
            use $c::elliptic_curve::ff::PrimeField;
            use $c::elliptic_curve::group::{Group, GroupEncoding};
            use $c::elliptic_curve::ops::{LinearCombination, MulByGeneratorVartime};
            pub use $c::{ProjectivePoint, Scalar};

            pub const ID: &str = $id;

            static N: LazyLock<NonZero<$wide>> = LazyLock::new(|| {
                let nb = <$c::$curve as $c::elliptic_curve::Curve>::ORDER
                    .as_ref()
                    .to_be_bytes();
                let nb: &[u8] = nb.as_ref();
                let mut w = [0u8; $wl];
                w[$wl - nb.len()..].copy_from_slice(nb);
                NonZero::new($wide::from_be_slice(&w)).unwrap()
            });

            fn reduce(bytes: &[u8]) -> Scalar {
                let mut w = [0u8; $wl];
                w[$wl - bytes.len()..].copy_from_slice(bytes);
                let r = $wide::from_be_slice(&w).rem(&*N);
                let rb = r.to_be_bytes();
                let rb: &[u8] = rb.as_ref();
                let mut repr = <Scalar as PrimeField>::Repr::default();
                repr.copy_from_slice(&rb[$wl - $sb..]);
                Scalar::from_repr(repr).unwrap()
            }

            fn hash_scalar(tag: &str, fields: &[&[u8]]) -> Scalar {
                reduce(&draw(ID, tag, fields, $dl))
            }

            pub fn challenge(r: &[u8], p: &[u8], m: &[u8]) -> Scalar {
                if $short {
                    let d = draw(ID, "schnorr/challenge", &[r, p, m], 32);
                    let mut repr = <Scalar as PrimeField>::Repr::default();
                    let l = repr.len();
                    repr[l - 32..].copy_from_slice(&d);
                    Scalar::from_repr(repr).unwrap()
                } else {
                    hash_scalar("schnorr/challenge", &[r, p, m])
                }
            }

            pub struct Key {
                pub d: Scalar,
                pub p: ProjectivePoint,
                pub pb: Vec<u8>,
            }

            pub fn keygen(i: u32) -> Key {
                let d = hash_scalar("bench/key", &[&i.to_be_bytes()]);
                let p = ProjectivePoint::mul_by_generator(&d);
                let pb = p.to_affine().to_bytes().to_vec();
                Key { d, p, pb }
            }

            pub fn sign(k: &Key, m: &[u8], aux: &[u8]) -> (Vec<u8>, Scalar) {
                let db = k.d.to_repr();
                let mask = draw(ID, "schnorr/aux", &[aux], $sb);
                let t: Vec<u8> = db.iter().zip(mask.iter()).map(|(a, b)| a ^ b).collect();
                let nonce = hash_scalar("schnorr/nonce", &[&t, &k.pb, m]);
                let r = ProjectivePoint::mul_by_generator(&nonce);
                let rb = r.to_affine().to_bytes().to_vec();
                let e = challenge(&rb, &k.pb, m);
                (rb, nonce + e * k.d)
            }

            pub fn verify(p: &ProjectivePoint, pb: &[u8], rb: &[u8], s: &Scalar, m: &[u8]) -> bool {
                let e = challenge(rb, pb, m);
                let v = ProjectivePoint::mul_by_generator_vartime(s)
                    + ProjectivePoint::lincomb_vartime(&[(-*p, e)]);
                v.to_affine().to_bytes().as_slice() == rb
            }

            #[derive(Clone, Copy)]
            pub struct Partial {
                pub r1: ProjectivePoint,
                pub r2: ProjectivePoint,
                pub a: ProjectivePoint,
                pub b: Scalar,
                pub e: Scalar,
                pub s: Scalar,
            }

            pub fn make_partial(i: u32) -> Partial {
                let ib = i.to_be_bytes();
                let k1 = hash_scalar("bench/k1", &[&ib]);
                let k2 = hash_scalar("bench/k2", &[&ib]);
                let d = hash_scalar("bench/key", &[&ib]);
                let coef = hash_scalar("musig/weight", &[&ib]);
                let b = hash_scalar("musig/binding", &[&ib]);
                let r1 = ProjectivePoint::mul_by_generator(&k1);
                let r2 = ProjectivePoint::mul_by_generator(&k2);
                let a = ProjectivePoint::mul_by_generator(&(coef * d));
                let rb = (r1 + r2 * b).to_affine().to_bytes().to_vec();
                let e = challenge(&rb, &a.to_affine().to_bytes(), &ib);
                let s = k1 + b * k2 + e * coef * d;
                Partial { r1, r2, a, b, e, s }
            }

            pub fn verify_partial(p: &Partial) -> bool {
                ProjectivePoint::mul_by_generator_vartime(&p.s)
                    == p.r1 + ProjectivePoint::lincomb_vartime(&[(p.r2, p.b), (p.a, p.e)])
            }

            pub fn bump(s: &Scalar) -> Scalar {
                *s + Scalar::ONE
            }
        }
    };
}

suite!(p256s, p256, NistP256, "bench/p256", 32, U384, 48, 48, false);
suite!(p521f, p521, NistP521, "libp521/v4", 66, U576, 72, 66, false);
suite!(p521s, p521, NistP521, "libp521/v5", 66, U576, 72, 66, true);

const N: usize = 32;
type Task = (String, Box<dyn FnMut()>);

fn message(i: usize) -> [u8; 32] {
    let mut m = [0u8; 32];
    m[..4].copy_from_slice(&(i as u32).to_be_bytes());
    m
}

macro_rules! tasks_for {
    ($m:ident, $label:expr, $tasks:ident) => {{
        let keys: Vec<_> = (0..N as u32).map($m::keygen).collect();
        let msgs: Vec<[u8; 32]> = (0..N).map(message).collect();
        let sigs: Vec<_> = keys
            .iter()
            .zip(&msgs)
            .map(|(k, m)| $m::sign(k, m, &[7u8; 32]))
            .collect();
        let parts: Vec<_> = (0..N as u32).map($m::make_partial).collect();
        for ((k, m), (rb, s)) in keys.iter().zip(&msgs).zip(&sigs) {
            assert!($m::verify(&k.p, &k.pb, rb, s, m), "{} verify", $label);
            assert!(
                !$m::verify(&k.p, &k.pb, rb, &$m::bump(s), m),
                "{} tamper",
                $label
            );
        }
        for p in &parts {
            assert!($m::verify_partial(p), "{} partial", $label);
            let bad = $m::Partial {
                s: $m::bump(&p.s),
                ..*p
            };
            assert!(!$m::verify_partial(&bad), "{} partial tamper", $label);
        }
        let data = Rc::new((keys, msgs, sigs, parts));
        {
            let d = data.clone();
            let mut i = 0usize;
            $tasks.push((
                format!("{} | sign", $label),
                Box::new(move || {
                    let (keys, msgs, _, _) = &*d;
                    let j = i % N;
                    i += 1;
                    black_box($m::sign(&keys[j], &msgs[j], &[7u8; 32]));
                }),
            ));
        }
        {
            let d = data.clone();
            let mut i = 0usize;
            $tasks.push((
                format!("{} | verify", $label),
                Box::new(move || {
                    let (keys, msgs, sigs, _) = &*d;
                    let j = i % N;
                    i += 1;
                    let (rb, s) = &sigs[j];
                    assert!(black_box($m::verify(
                        &keys[j].p,
                        &keys[j].pb,
                        rb,
                        s,
                        &msgs[j]
                    )));
                }),
            ));
        }
        {
            let d = data.clone();
            let mut i = 0usize;
            $tasks.push((
                format!("{} | partial verify", $label),
                Box::new(move || {
                    let (_, _, _, parts) = &*d;
                    let j = i % N;
                    i += 1;
                    assert!(black_box($m::verify_partial(&parts[j])));
                }),
            ));
        }
    }};
}

fn quantile(v: &mut [f64], q: f64) -> f64 {
    v.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let pos = q * (v.len() - 1) as f64;
    let (lo, hi) = (pos.floor() as usize, pos.ceil() as usize);
    v[lo] + (v[hi] - v[lo]) * (pos - lo as f64)
}

fn main() {
    let rounds: usize = std::env::args()
        .nth(1)
        .and_then(|s| s.parse().ok())
        .unwrap_or(41);
    let mut tasks: Vec<Task> = Vec::new();
    tasks_for!(p256s, "P-256", tasks);
    tasks_for!(p521f, "P-521 full", tasks);
    tasks_for!(p521s, "P-521 short", tasks);
    println!("correctness: all signatures and shares verify, tampered ones fail");

    let mut iters = Vec::new();
    for (_, f) in tasks.iter_mut() {
        let t0 = Instant::now();
        let mut c = 0usize;
        while t0.elapsed() < Duration::from_millis(150) {
            f();
            c += 1;
        }
        let per = t0.elapsed().as_secs_f64() / c as f64;
        iters.push(((0.04 / per).ceil() as usize).max(3));
    }

    let mut samples: Vec<Vec<f64>> = vec![Vec::new(); tasks.len()];
    let mut order: Vec<usize> = (0..tasks.len()).collect();
    let mut seed = 0x9e37_79b9_7f4a_7c15u64;
    for _ in 0..rounds {
        for i in (1..order.len()).rev() {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            order.swap(i, (seed % (i as u64 + 1)) as usize);
        }
        for &t in &order {
            let f = &mut tasks[t].1;
            let t0 = Instant::now();
            for _ in 0..iters[t] {
                f();
            }
            samples[t].push(t0.elapsed().as_secs_f64() / iters[t] as f64);
        }
    }

    println!("rounds={rounds}  (median and IQR of per-round means, µs)");
    let mut med = Vec::new();
    for (t, (name, _)) in tasks.iter().enumerate() {
        let s = &mut samples[t];
        let (q1, q2, q3) = (quantile(s, 0.25), quantile(s, 0.5), quantile(s, 0.75));
        med.push(q2);
        println!(
            "{name:28} {:9.1}  [{:8.1} – {:8.1}]  iters/round={}",
            q2 * 1e6,
            q1 * 1e6,
            q3 * 1e6,
            iters[t]
        );
    }
    for (o, op) in ["sign", "verify", "partial verify"].iter().enumerate() {
        println!(
            "ratio {op:15} P-521 full / P-256 = {:.2}x   P-521 short / P-256 = {:.2}x   full / short = {:.2}x",
            med[3 + o] / med[o],
            med[6 + o] / med[o],
            med[3 + o] / med[6 + o]
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    macro_rules! roundtrip {
        ($name:ident, $m:ident) => {
            #[test]
            fn $name() {
                for i in 0..4u32 {
                    let k = $m::keygen(i);
                    let m = message(i as usize);
                    let (rb, s) = $m::sign(&k, &m, &[7u8; 32]);
                    assert!($m::verify(&k.p, &k.pb, &rb, &s, &m));
                    assert!(!$m::verify(&k.p, &k.pb, &rb, &$m::bump(&s), &m));
                    assert!(!$m::verify(&k.p, &k.pb, &rb, &s, &message(i as usize + 1)));
                    let p = $m::make_partial(i);
                    assert!($m::verify_partial(&p));
                    let bad = $m::Partial {
                        s: $m::bump(&p.s),
                        ..p
                    };
                    assert!(!$m::verify_partial(&bad));
                }
            }
        };
    }

    roundtrip!(p256_roundtrip, p256s);
    roundtrip!(p521_full_roundtrip, p521f);
    roundtrip!(p521_short_roundtrip, p521s);

    #[test]
    fn short_challenge_fits_256_bits() {
        use p521::elliptic_curve::ff::PrimeField;
        let k = p521s::keygen(0);
        let e = p521s::challenge(&k.pb, &k.pb, b"m");
        assert!(e.to_repr()[..34].iter().all(|&b| b == 0));
    }
}
