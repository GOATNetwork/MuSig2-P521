#![doc = include_str!("../README.md")]
#![doc = include_str!("../doc/API.md")]

/// The P-521 curve type.
pub type CurveBackend = p521::NistP521;

/// The RustCrypto P-521 backend.
pub use p521;

mod arithmetic;
mod backend;
mod comb;
#[cfg(test)]
mod comb_tests;
pub mod errors;
mod points;
mod scalars;
mod serde;
pub mod vartime;

pub use points::*;
pub use scalars::*;

#[cfg(test)]
mod width_tests;

#[cfg(test)]
mod p521_tests;
