//! Protocol tag names, mapped to libp521 tags by [`crate::ciphersuite`].

/// Tag identifiers used by the protocol.
pub mod tags {
    /// Keyagg list.
    pub const KEYAGG_LIST: &[u8] = b"KeyAgg list";
    /// Keyagg coeff.
    pub const KEYAGG_COEFF: &[u8] = b"KeyAgg coefficient";
    /// Musig aux.
    pub const MUSIG_AUX: &[u8] = b"MuSig/aux";
    /// Musig nonce.
    pub const MUSIG_NONCE: &[u8] = b"MuSig/nonce";
    /// Musig noncecoef.
    pub const MUSIG_NONCECOEF: &[u8] = b"MuSig/noncecoef";
    /// Bip0340 aux.
    pub const BIP0340_AUX: &[u8] = b"BIP0340/aux";
    /// Bip0340 nonce.
    pub const BIP0340_NONCE: &[u8] = b"BIP0340/nonce";
    /// Bip0340 challenge.
    pub const BIP0340_CHALLENGE: &[u8] = b"BIP0340/challenge";
    /// Bip0340 batch.
    pub const BIP0340_BATCH: &[u8] = b"BIP0340/batch";
    /// Taproot tweak.
    pub const TAPROOT_TWEAK: &[u8] = b"TapTweak";
}
