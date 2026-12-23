#![doc = include_str!("../README.md")]
#![doc = include_str!("../doc/API.md")]
#![allow(non_snake_case)]
#![warn(missing_docs)]

/// Wire widths for the libp521 protocol.
pub mod widths {
    /// Byte width of a serialized scalar.
    pub const SCALAR: usize = secp::SCALAR_BYTES;
    /// Byte width of a packed point, including Y parity.
    pub const POINT: usize = secp::COMPRESSED_POINT_BYTES;
    /// Two secret nonce scalars and the signer's public key.
    pub const SEC_NONCE: usize = 2 * SCALAR + POINT;
    /// Two public nonce points.
    pub const PUB_NONCE: usize = 2 * POINT;
    /// Fresh nonce seed or solo-signing auxiliary randomness.
    pub const NONCE_SEED: usize = 32;
    /// One partial-signature scalar.
    pub const PARTIAL_SIG: usize = SCALAR;
    /// Packed nonce point and signature scalar.
    pub const SIGNATURE: usize = POINT + SCALAR;
    /// Packed public key width; the name is retained for API compatibility.
    pub const XONLY_PUBKEY: usize = POINT;
    /// Default protocol hash output width (individual draws may differ).
    pub const HASH: usize = SCALAR;
    /// Bit length of the P-521 group order.
    pub const fn order_bits() -> usize {
        521
    }
}

#[macro_use]
mod binary_encoding;

mod bip340;
mod curve;
mod key_agg;
mod keypair;
mod nonces;
mod rounds;
mod sig_agg;
mod signature;
mod signing;
mod verification;

#[doc = include_str!("../doc/adaptor_signatures.md")]
pub mod adaptor {
    pub use crate::bip340::sign_solo_adaptor as sign_solo;
    pub use crate::bip340::verify_single_adaptor as verify_single;
    pub use crate::bip340::verify_single_adaptor_prepared as verify_single_prepared;
    pub use crate::sig_agg::aggregate_partial_adaptor_signatures as aggregate_partial_signatures;
    pub use crate::signature::AdaptorSignature;
    pub use crate::signing::sign_partial_adaptor as sign_partial;
    pub use crate::verification::verify_partial_adaptor as verify_partial;
}

pub mod ciphersuite;

pub mod errors;
pub mod hash;

pub use binary_encoding::*;
pub use bip340::{sign_solo, verify_single, verify_single_prepared, PreparedPubkey};
pub use key_agg::*;
pub use keypair::Keypair;
pub use nonces::*;
pub use rounds::*;
pub use sig_agg::aggregate_partial_signatures;
pub use signature::*;
pub use signing::{
    compute_challenge_hash_tweak, sign_partial, PartialSignature, PARTIAL_SIGNATURE_SIZE,
};
#[cfg(feature = "rand")]
pub use verification::{
    verify_batch_across_sessions, verify_complete_committees_across_sessions, SessionBatch,
};
pub use verification::{verify_partial, SessionVerificationContext, MAX_BATCH_TERMS};

/// Re-export of the inner types used to represent curve points and scalars.
pub use secp;

#[cfg(any(test, feature = "rand"))]
pub use bip340::{verify_batch, BatchVerificationRow};
