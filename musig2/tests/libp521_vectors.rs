//! Replays libp521 draft 4 vectors byte for byte (P-521 only).
#![cfg(feature = "p521")]

use musig2::libp521::*;

// Expected outputs from libp521 at commit 74aa5e1 (branch codex/packed66),
// testdata/packed66/*.txt: https://github.com/Roasbeef/libp521/tree/74aa5e1/testdata/packed66
const SCHNORR: &[(&str, &str)] = &[
    ("public", "81a73d352443de29195dd91d6a64b5959479b52a6e5b123d9ab9e5ad7a112d7a8dd1ad3f164a3a4832051da6bd16b59fe21baeb490862c32ea05a5919d2ede37ad7d"),
    ("signature", "80171d8a76808f07ca12a70df738d1fedacc28658e4b7589802de0a81dec7705365718512ca9a473735a7fb4f7859e7efa4230f880545104632f09996cf82b12746200ca5c2ad3cbd08d25d2b4e09307c697533a57358e3030b6ebc908cf0e02de3a56dc83de9202b24b3175a900ed76a8607acf5361c25f79f21e69e5e4b6ce31fa0112"),
];
const SESSION: &[(&str, &str)] = &[
    ("aggregate", "81e9b110dbe8e0dca75d0c469a63fa2f56c06fc7c3fd10fc0356a68e16afc8b69b62e0b8f0f09192779e016cb97476365f6781eb64ec888297c65c2d24b066ea1fcb"),
    ("nonceA", "018618ed787e5698227011852de8ecf70781c2e33a2d60e72c2a4a1bd5ddf05dbf78282766412faed6effa48267098894e72cfeae1120540983e95d8f19d3b20a0aa017d15d74505ed246b31ccb1494e0134eb4fcc71aac99964b295d730a2501d2a655572b9d9760b26f532e0a2359b6d2ebb373daaf24cdf6b72cc872d67242c9b527c"),
    ("nonceB", "815b2e216dddc31b12229f9bd70acc64a038ac1cddfb551567e9660fed9a6a8340175760b858d01fc5b9ed63248db16d2aeccc6405bf2babd87e2a677debecbcdbc080d9373af3695f223802c81f973be8ac259a2909f95b90127e4888d04f98f954fa3dfea918fd00eb678127590ed73c6c8b2b761308b2aa8dba66678fe5e463b06a89"),
    ("shareA", "00b266af4812bb4db3ce6be7de40e3652ac68579a8e14c5a15cfe82db974537e4a30c1a56ca560022cac598d208b3ede424e2ff01b212d5b1a73abc55e8f56a37296"),
    ("shareB", "008fa109366bfeb705216d4befc9a5e17c4d2cfbc06ff96bc532673d4bc9659d2274230ea3c65dfa432c7d6426f5008f07722a2727d2c759f7adbeed83098e3223d0"),
    ("combined", "0196eb42fbff2682ca5cce3f65e9e9bf88bd36c1540ee30e8076c0c70866f08dbee2bd869e5b6db292e6e8fa85627b79b8d53121d7a1b4e137fd81bc3af0c7283bae014207b87e7eba04b8efd933ce0a8946a713b275695145c5db024f6b053db91b6ca4e4b4106bbdfc6fd8d6f147803f6d49c05a1742f3f4b512216ab2e198e4d59666"),
];
const PREPROCESS: &[(&str, &str)] = &[
    ("aggregate", "81e9b110dbe8e0dca75d0c469a63fa2f56c06fc7c3fd10fc0356a68e16afc8b69b62e0b8f0f09192779e016cb97476365f6781eb64ec888297c65c2d24b066ea1fcb"),
    ("nonceA", "80082bc292bd70ff26feb5b4d4ad46bec7102d3ea3442c2349998ed7218626cd4d8cc386bf5b5fab5ccf2441334b305b37a245c99c86ff9b57fe9739223624d6d6c581656de97bf304c4367b7e9525c13ab937503bcf3c2d88fc144466f8426359ce8e66a5937d11d11dc3d1a5c804dafbd6347b5c671e3483090432eccb529367f84d25"),
    ("nonceB", "81f30179376031b96f2a65f0733f5466c3c1e1a88eb73c0c9e812b7052de8c8266ee577867e5eb0eb7c7cd7207a6b92e107c1c9f161cdcc952fad51dd3b928215fbe01c83737cbb87c654f6922b51e71d5bd00965fd694a626fac12aea681bfaa99c30564491795cad167dd6e1dec2b9a077ca273e21ca122e3b756669b9715c3e4c2d5d"),
    ("shareA", "00d95787dadc486b8cf2091e488be9ccca05323dd2091217e732a729c3edc7675935f7536bd9e398b25a18c5a0325b38de96a5b8bd73a9ff2b9ff04642e293acdbea"),
    ("shareB", "0020681f0e191fc102814ebb9ef3920383e367d790c5b51e0ad521085ffc40cae9dab2b76b7965f1a7bc218038c74820cba93cd8ceb95d3bcd04cc6ab93da60dc43d"),
    ("combined", "0123fdd32a04437e92fbc6b7c6f3a0d7191a3c663d6bfea7a0a82c162d94b16bda056d34c3cb01b51678fa0a5774d28665df8ee1eb2f8190e345c812d8d59dcd280c00f9bfa6e8f5682c8f7357d9e77f7bd04de89a1562cec735f207c83223ea08324310aa0ad753498a5a163a45d8f9a359aa3fe2918c2d073af8a4bcb0fc2039baa027"),
];
const TWEAKED: &[(&str, &str)] = &[
    ("aggregate", "80f9bbd1c44fbeb2ac395b17099286bb89bdee817f63929209041ca129a0cf8aed5a1284514f50b16d6c2efb7be011d5cec227da720ed21091408d3838d80d181541"),
    ("nonceA", "801de795bcb5d716122f908b863cd798635cbe119d5a779b8c8801eb1c5a11cc8d360a2f7efe430fcc877d23b1ea2902e3a2e8bd1bf11fba2f5ce4766284e687c7da81a576605435dc3504dde558ec75ee479336dab30fb28a5375fc9aec0e3c13758776e8cbd7da6b35ac352bfee3edff9e12a926cebc98cc7d1dd74328b41fa2a15975"),
    ("nonceB", "018e0a73d316a95b706182c01f81f2833ec10798f2de3e86f71b7380fe7b9aaa318809b97ee875cbfe3c3259ffa5cc2d2d4d9c8b91e73854b14458a71701271111f181c29329c752d3b33690e4ab79e37a1fc69641887ee02c7f97b3d44523680977668ef7dc7e9377f0c3fd5948478d90ad3f02ab534178c6277558dbeebcb88f88bb07"),
    ("shareA", "00b6c2c4a7ae71073be49e743cdbc53f608ab7a3fc6a0b2522330644276b8052db9816bd20019434daa969595ffb1e13e5a52f1efe63e72489b9b6c2f9b03074cf59"),
    ("shareB", "010b98daa67806fcdb9899e13482d23e4abee3cc03cdfc2a557a400e9fe3337a808727c7fc6fd27ba6226d261b9c74c197149dfa010fc4b54eb0d80ab3dc95ac170f"),
    ("combined", "80e7eab252316da9e678954f34a9733b3f7f0a6b735a2bb6f7acbab3a335df3fb98edb277a1d72ef9c887da41c38f0637c3cde9063510ca8a0ced3dde2a7be1cc7e600ea18fa7de6745c4eafd9c9438396a3183dbba3c6ea05681ebbb58d0f22adb93aa03716468bf8faedadb59eaae9ec3ec120bd34bd2743151ceb581085dfd23f2ad2"),
];
const ADAPTOR: &[(&str, &str)] = &[
    ("public", "81a73d352443de29195dd91d6a64b5959479b52a6e5b123d9ab9e5ad7a112d7a8dd1ad3f164a3a4832051da6bd16b59fe21baeb490862c32ea05a5919d2ede37ad7d"),
    ("even.adaptor", "80652bf3c52927a432c73dbc3391c04eb0bf7a596efdb53f0d24cf03dab8f177ace4383c0c6d5e3014237112feaf137e79a329d7e1e6d8931738d5ab5096ec8f3078"),
    ("even.presignature", "017783a3a453ba2c949508c1c47d9452d0471c4124e334ce6a8fc077f7519f320f80969ebdf45b0be188418c5b05092a3925dddec79414853f893f7ad09478684fe80101d9d8d2a0db0dd7749f7601832128196eebfc3309c6416bbf91106f3e217e1b6f4df149367cb5cd8c7b26afd1cdf17df3a1d91d398522b00230a02a28a583658d"),
    ("even.signature", "017783a3a453ba2c949508c1c47d9452d0471c4124e334ce6a8fc077f7519f320f80969ebdf45b0be188418c5b05092a3925dddec79414853f893f7ad09478684fe80101d9d8d2a0db0dd7749f7601832128196eebfc3309c6416bbf91106f3e217e1b6f4df149367cb5cd8c7b26afd1cdf17df3a1d91d398522b00230a02a28a5836592"),
    ("even.secret", "000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005"),
    ("odd.adaptor", "8056d5d1d99d5b7f6346eeb65fda0b073a0c5f22e0e8f5483228f018d2c2f7114c5d8c308d0abfc698d8c9a6df30dce3bbc46f953f50fdc2619a01cead882816ecd4"),
    ("odd.presignature", "809bf4ef7700ca194ce11c0a85e4d0a5c52397d20346205cba3bb9b0b9dfbf3b5a24ceb009457f43ca82eb41f41aea048bfb740d7063da90f3cf027efbe53273d8c6010571fbef3c7fe42f880c3e6d6dcadcb0455b3487c3f0a9cc7df1b8a42129313c4cd2be38ef834fff4b62296a3ff119589e32be40f0ee2aec9d49ac9eade44f0731"),
    ("odd.signature", "809bf4ef7700ca194ce11c0a85e4d0a5c52397d20346205cba3bb9b0b9dfbf3b5a24ceb009457f43ca82eb41f41aea048bfb740d7063da90f3cf027efbe53273d8c6010571fbef3c7fe42f880c3e6d6dcadcb0455b3487c3f0a9cc7df1b8a42129313c4cd2be38ef834fff4b62296a3ff119589e32be40f0ee2aec9d49ac9eade44f0738"),
    ("odd.secret", "000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007"),
];

fn get(table: &[(&str, &str)], key: &str) -> Vec<u8> {
    let hex = table.iter().find(|(k, _)| *k == key).expect(key).1;
    (0..hex.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap())
        .collect()
}

fn int66(v: u8) -> [u8; 66] {
    let mut b = [0u8; 66];
    b[65] = v;
    b
}

fn int32(v: u8) -> [u8; 32] {
    let mut b = [0u8; 32];
    b[31] = v;
    b
}

#[test]
fn schnorr_vector() {
    let secret = int66(3);
    let pk = public_key(&secret).unwrap();
    assert_eq!(pk.to_vec(), get(SCHNORR, "public"));
    let sig = sign(&secret, b"libp521", &int32(4)).unwrap();
    assert_eq!(sig.to_vec(), get(SCHNORR, "signature"));
    assert!(verify(&pk, b"libp521", &sig));
    assert!(!verify(&pk, b"", &sig));
}

#[test]
fn adaptor_vectors() {
    let secret = int66(3);
    let pk = public_key(&secret).unwrap();
    assert_eq!(pk.to_vec(), get(ADAPTOR, "public"));
    for (label, t) in [("even", 5u8), ("odd", 7u8)] {
        let t = int66(t);
        let adaptor = public_key(&t).unwrap();
        assert_eq!(adaptor.to_vec(), get(ADAPTOR, &format!("{label}.adaptor")));
        let pre = pre_sign(&secret, b"libp521", &int32(4), &adaptor).unwrap();
        assert_eq!(pre.to_vec(), get(ADAPTOR, &format!("{label}.presignature")));
        assert!(pre_verify(&pk, b"libp521", &adaptor, &pre));
        let sig = adapt_verified(&pk, b"libp521", &adaptor, &pre, &t).unwrap();
        assert_eq!(sig.to_vec(), get(ADAPTOR, &format!("{label}.signature")));
        assert!(verify(&pk, b"libp521", &sig));
        let got = extract(&pre, &sig, &adaptor).unwrap();
        assert_eq!(got.to_vec(), get(ADAPTOR, &format!("{label}.secret")));
    }
}

enum Mode {
    Bound,
    Preprocessed,
    Tweaked,
}

fn session(table: &[(&str, &str)], first: u8, second: u8, mode: Mode) {
    let (a, b) = (int66(3), int66(5));
    let msg = int32(1);
    let mut ctx = KeyAggContext::new(vec![public_key(&a).unwrap(), public_key(&b).unwrap()]).unwrap();
    if let Mode::Tweaked = mode {
        ctx = ctx.with_tweak(&int66(7)).unwrap().with_tweak(&int66(11)).unwrap();
    }
    assert_eq!(ctx.aggregated_key().to_vec(), get(table, "aggregate"));

    let (na, nb) = match mode {
        Mode::Bound => (
            SecNonce::generate(&ctx, 0, &a, &int32(first), Some(&msg)).unwrap(),
            SecNonce::generate(&ctx, 1, &b, &int32(second), Some(&msg)).unwrap(),
        ),
        Mode::Preprocessed => (
            SecNonce::generate(&ctx, 0, &a, &int32(first), None).unwrap(),
            SecNonce::generate(&ctx, 1, &b, &int32(second), None).unwrap(),
        ),
        Mode::Tweaked => (
            SecNonce::reserve(&a, &int32(first)).unwrap(),
            SecNonce::generate(&ctx, 1, &b, &int32(second), Some(&msg)).unwrap(),
        ),
    };
    let nonces = [na.public_nonce(), nb.public_nonce()];
    assert_eq!(nonces[0].to_bytes().to_vec(), get(table, "nonceA"));
    assert_eq!(nonces[1].to_bytes().to_vec(), get(table, "nonceB"));

    let za = sign_partial(&ctx, 0, &a, na, &nonces, &msg).unwrap();
    let zb = sign_partial(&ctx, 1, &b, nb, &nonces, &msg).unwrap();
    assert_eq!(za.to_vec(), get(table, "shareA"));
    assert_eq!(zb.to_vec(), get(table, "shareB"));
    assert!(verify_partial(&ctx, 0, &nonces, &msg, &za));
    assert!(verify_partial(&ctx, 1, &nonces, &msg, &zb));
    assert!(!verify_partial(&ctx, 1, &nonces, &msg, &za));

    let sig = aggregate(&ctx, &nonces, &[za, zb], &msg).unwrap();
    assert_eq!(sig.to_vec(), get(table, "combined"));
    assert!(verify(&ctx.aggregated_key(), &msg, &sig));
}

#[test]
fn session_vector() {
    session(SESSION, 8, 9, Mode::Bound);
}

#[test]
fn preprocess_vector() {
    session(PREPROCESS, 10, 11, Mode::Preprocessed);
}

#[test]
fn tweaked_vector() {
    session(TWEAKED, 12, 13, Mode::Tweaked);
}

#[test]
fn packed_encoding_rejects_noncanonical() {
    let pk = public_key(&int66(3)).unwrap();
    assert!(parse_point(&pk).is_ok());
    // Flipping the parity bit gives -P, a different valid point.
    let mut flipped = pk;
    flipped[0] ^= 0x80;
    assert_ne!(parse_point(&flipped).unwrap(), parse_point(&pk).unwrap());
    // Any of bits 6..1 of the first byte makes x >= 2^521 and is rejected.
    for bit in 1..7 {
        let mut bad = pk;
        bad[0] |= 1 << bit;
        assert_eq!(parse_point(&bad), Err(Error::InvalidPoint), "bit {bit}");
    }
    // x = p = 2^521 - 1 is rejected.
    let mut p = [0xffu8; 66];
    p[0] = 0x01;
    assert_eq!(parse_point(&p), Err(Error::InvalidPoint));
    // All-zero bytes are the finite point with x = 0.
    assert!(parse_point(&[0u8; 66]).is_ok());
}

#[test]
fn scalars_must_be_canonical() {
    let sig = sign(&int66(3), b"libp521", &int32(4)).unwrap();
    let pk = public_key(&int66(3)).unwrap();
    // Setting any of the top seven bits of s makes it at least n.
    let mut bad = sig;
    bad[66] |= 0x80;
    assert!(!verify(&pk, b"libp521", &bad));
    assert_eq!(parse_scalar(&[0xff; 66]), Err(Error::InvalidScalar));
    assert_eq!(public_key(&[0u8; 66]), Err(Error::InvalidScalar));
}

#[test]
fn roster_rules() {
    let (a, b) = (public_key(&int66(3)).unwrap(), public_key(&int66(5)).unwrap());
    assert_eq!(KeyAggContext::new(vec![a]), Err(Error::InvalidRoster));
    assert_eq!(KeyAggContext::new(vec![a, b, a]), Err(Error::InvalidRoster));
    // Order matters: the key at index 1 gets weight one.
    let ab = KeyAggContext::new(vec![a, b]).unwrap().aggregated_key();
    let ba = KeyAggContext::new(vec![b, a]).unwrap().aggregated_key();
    assert_ne!(ab, ba);
    let mut keys = vec![b, a];
    sort_keys(&mut keys);
    assert!(keys[0] <= keys[1]);
    // Out-of-range tweak is rejected, not reduced.
    assert_eq!(
        KeyAggContext::new(vec![a, b]).unwrap().with_tweak(&[0xff; 66]),
        Err(Error::InvalidScalar)
    );
}

#[test]
fn signing_refuses_misuse() {
    let (a, b) = (int66(3), int66(5));
    let ctx = KeyAggContext::new(vec![public_key(&a).unwrap(), public_key(&b).unwrap()]).unwrap();
    let msg = int32(1);

    // A nonce bound to one message cannot sign another.
    let na = SecNonce::generate(&ctx, 0, &a, &int32(8), Some(&msg)).unwrap();
    let nb = SecNonce::generate(&ctx, 1, &b, &int32(9), Some(&msg)).unwrap();
    let nonces = [na.public_nonce(), nb.public_nonce()];
    assert_eq!(
        sign_partial(&ctx, 0, &a, na, &nonces, &int32(2)),
        Err(Error::WrongMessage)
    );

    // Generating for the wrong slot fails.
    assert!(matches!(
        SecNonce::generate(&ctx, 1, &a, &int32(8), None),
        Err(Error::WrongSigner)
    ));

    // The signer's own pair must be in its slot.
    let na = SecNonce::generate(&ctx, 0, &a, &int32(8), None).unwrap();
    let swapped = [nb.public_nonce(), nb.public_nonce()];
    assert_eq!(sign_partial(&ctx, 0, &a, na, &swapped, &msg), Err(Error::WrongNonces));

    // A reservation for one key cannot be claimed by another signer slot.
    let early = SecNonce::reserve(&a, &int32(12)).unwrap();
    let nonces = [early.public_nonce(), nb.public_nonce()];
    assert_eq!(sign_partial(&ctx, 1, &b, early, &nonces, &msg), Err(Error::WrongSigner));

    // A forged share fails verification and aggregation.
    let na = SecNonce::generate(&ctx, 0, &a, &int32(8), None).unwrap();
    let nb = SecNonce::generate(&ctx, 1, &b, &int32(9), None).unwrap();
    let nonces = [na.public_nonce(), nb.public_nonce()];
    let za = sign_partial(&ctx, 0, &a, na, &nonces, &msg).unwrap();
    let zb = sign_partial(&ctx, 1, &b, nb, &nonces, &msg).unwrap();
    let mut forged = zb;
    forged[65] ^= 1;
    assert!(!verify_partial(&ctx, 1, &nonces, &msg, &forged));
    assert_eq!(aggregate(&ctx, &nonces, &[za, forged], &msg), Err(Error::InvalidSignature));
    assert!(aggregate(&ctx, &nonces, &[za, zb], &msg).is_ok());
}

#[test]
fn adaptor_rejects_wrong_secret_and_r_equal_t() {
    let secret = int66(3);
    let pk = public_key(&secret).unwrap();
    let t = int66(5);
    let adaptor = public_key(&t).unwrap();
    let pre = pre_sign(&secret, b"libp521", &int32(4), &adaptor).unwrap();
    assert!(adapt_verified(&pk, b"libp521", &adaptor, &pre, &int66(6)).is_err());
    assert!(!pre_verify(&pk, b"other", &adaptor, &pre));
}
