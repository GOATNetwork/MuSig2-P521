# API

The API follows upstream MuSig2: aggregate public keys with
[`KeyAggContext`], exchange [`PubNonce`] values, sign and verify partial
signatures, then aggregate the result. [`FirstRound`] and [`SecondRound`]
provide the stateful alternative to the functions below.

## Two-signer session

This example uses fixed keys and nonce seeds for reproducibility. Applications
must generate secret keys and fresh nonce seeds with a CSPRNG. Each secret
nonce is consumed by one signing operation.

```rust
use musig2::{
    aggregate_partial_signatures, sign_partial, verify_partial, verify_single,
    AggNonce, KeyAggContext, LiftedSignature, PartialSignature, SecNonce,
};
use musig2::secp::{Point, Scalar};

let keys = [Scalar::one(), Scalar::two()];
let pubkeys = keys.map(|key| key.base_point_mul());
let context = KeyAggContext::new(pubkeys).unwrap();
let message = b"P-521 MuSig2 example";
let nonces = [0usize, 1].map(|i| {
    SecNonce::build_with_seckey([i as u8 + 1; 32], keys[i])
        .with_key_agg_ctx(&context)
        .with_message(message)
        .build()
});
let pubnonces = nonces.each_ref().map(|nonce| nonce.public_nonce());
let aggnonce = AggNonce::sum(&pubnonces);
let partials: Vec<PartialSignature> = nonces.into_iter().enumerate()
    .map(|(i, nonce)| sign_partial(&context, keys[i], nonce, &aggnonce, message).unwrap())
    .collect();
for i in 0..keys.len() {
    verify_partial(&context, partials[i], &aggnonce, pubkeys[i], &pubnonces[i], message)
        .unwrap();
}
let signature: LiftedSignature =
    aggregate_partial_signatures(&context, &aggnonce, partials, message).unwrap();
let pubkey: Point = context.aggregated_pubkey();
verify_single(pubkey, signature, message).unwrap();
```

## Verification and encoding

[`SessionVerificationContext`] reuses session values when verifying multiple
partial signatures. With `rand`, it also supports batch verification;
[`verify_batch_across_sessions`] combines multiple sessions.

[`BinaryEncoding`] provides byte serialization. Public keys and scalars
occupy 66 bytes, public nonces 132 bytes, and final signatures 132 bytes.
P-521 keys include parity; they are not Bitcoin x-only keys. Existing
`XONLY_PUBKEY` naming is retained for API compatibility.

[`adaptor`] exposes adaptor signing and verification. See each type's API
documentation for key tweaks, round transitions, and signature adaptation.
