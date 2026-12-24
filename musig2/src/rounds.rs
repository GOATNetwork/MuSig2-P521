use crate::errors::{RoundContributionError, RoundFinalizeError, RoundSetupError, SigningError};
use crate::{
    AdaptorSignature, AggNonce, KeyAggContext, Keypair, LiftedSignature, NonceSeed,
    PartialSignature, PubNonce, SecNonce, SecNonceSpices,
};

use secp::{MaybePoint, MaybeScalar, Point};

/// A simple state-machine which receives values of a given type `T` and
/// stores them in a vector at given indices. Returns an error if attempting
/// to fill a slot which is already taken by a different (not-equal) value.
struct Slots<T: Clone + Eq> {
    slots: Vec<Option<T>>,
    open_slots: Vec<usize>,
}

impl<T: Clone + Eq> Slots<T> {
    /// Create a new set of slots.
    fn new(expected_size: usize) -> Slots<T> {
        let mut slots = Vec::new();
        slots.resize(expected_size, None);
        let open_slots = Vec::from_iter(0..expected_size);
        Slots { slots, open_slots }
    }

    /// Add an item to a specific slot, returning an error if the
    /// slot is already taken by a different item. Idempotent.
    fn place(&mut self, value: T, index: usize) -> Result<(), RoundContributionError> {
        if index >= self.slots.len() {
            return Err(RoundContributionError::out_of_range(
                index,
                self.slots.len(),
            ));
        }

        // Support idempotence. Callers can place the same value into the same
        // slot index, which should be a no-op.
        if let Some(ref existing) = self.slots[index] {
            if &value == existing {
                return Ok(());
            } else {
                return Err(RoundContributionError::inconsistent_contribution(index));
            }
        }

        self.slots[index] = Some(value);
        self.open_slots
            .remove(self.open_slots.binary_search(&index).unwrap());
        Ok(())
    }

    /// Returns a slice listing all remaining open slots.
    fn remaining(&self) -> &[usize] {
        self.open_slots.as_ref()
    }

    /// Returns the full array of slot values in order.
    /// Returns `None` if any slot is not yet filled.
    fn finalize(self) -> Result<Vec<T>, RoundFinalizeError> {
        self.slots
            .into_iter()
            .map(|opt| opt.ok_or(RoundFinalizeError::Incomplete))
            .collect()
    }
}

/// A state machine which manages the first round of a MuSig2 signing session.
///
/// Its task is to collect [`PubNonce`]s one by one until all signers have provided
/// one, at which point a partial signature can be created on a message using an
/// internally cached [`SecNonce`].
///
/// By preventing cloning or copying, and by consuming itself after creating a
/// partial signature, `FirstRound`'s API is written to encourage that a
/// [`SecNonce`] should **never be reused.** Take care not to shoot yourself in
/// the foot by attempting to work around this restriction.
pub struct FirstRound {
    key_agg_ctx: KeyAggContext,
    signer_index: usize,       // Our key's index in `key_agg_ctx`
    secnonce: SecNonce,        // Our secret nonce.
    adaptor_point: MaybePoint, // Fixed before our public nonce exists.
    pubnonce: PubNonce,        // Our public nonce, computed once.
    pubnonce_slots: Slots<PubNonce>,
    // The message given in the spices. libp521 requires it at signing.
    bound_message: Option<Vec<u8>>,
}

impl FirstRound {
    /// Start the first round of a MuSig2 signing session.
    ///
    /// Generates the nonce using the given random seed value, which can
    /// be any type that converts to `NonceSeed`. Usually this would
    /// either be a `[u8; 32]` or any type that implements [`rand::RngCore`]
    /// and [`rand::CryptoRng`], such as [`rand::rngs::OsRng`].
    /// If a static byte array is used as the seed, it should be generated
    /// using a cryptographically secure RNG and discarded after the `FirstRound`
    /// is created. Prefer using a [`rand::CryptoRng`] if possible, so that
    /// there is no possibility of reusing the same nonce seed in a new signing
    /// session.
    ///
    /// Returns [`RoundSetupError::InvalidSignerIndex`] if the given `signer_index` is
    /// out of range, or [`RoundSetupError::MismatchingSecretKey`] if a secret key given
    /// in `spices` does not match the public key for the signer index passed to [`FirstRound::new`].
    /// On P-521, returns [`RoundSetupError::MissingSecretKey`] if `spices` carries no secret key.
    ///
    /// The session signs without an adaptor point. To make adaptor
    /// signatures, use [`FirstRound::new_adaptor`].
    pub fn new(
        key_agg_ctx: KeyAggContext,
        nonce_seed: impl Into<NonceSeed>,
        signer_index: usize,
        spices: SecNonceSpices<'_>,
    ) -> Result<FirstRound, RoundSetupError> {
        Self::new_adaptor(
            key_agg_ctx,
            nonce_seed,
            signer_index,
            MaybePoint::Infinity,
            spices,
        )
    }

    /// Start the first round of a MuSig2 signing session which produces
    /// adaptor signatures encrypted under `adaptor_point`.
    ///
    /// The adaptor point is fixed here, before this signer's public nonce
    /// exists, and cannot be changed later. Every signer must pass the same
    /// point. This rules out choosing the adaptor point after the nonce
    /// exchange, which this crate's nonce coefficient does not bind and which
    /// would allow a Wagner-style forgery across concurrent sessions (see
    /// ADVERSARIAL.md, defect 16).
    ///
    /// Passing [`MaybePoint::Infinity`] is the same as [`FirstRound::new`].
    /// Errors are as for [`FirstRound::new`].
    pub fn new_adaptor(
        key_agg_ctx: KeyAggContext,
        nonce_seed: impl Into<NonceSeed>,
        signer_index: usize,
        adaptor_point: impl Into<MaybePoint>,
        spices: SecNonceSpices<'_>,
    ) -> Result<FirstRound, RoundSetupError> {
        let adaptor_point: MaybePoint = adaptor_point.into();
        let signer_pubkey: Point = key_agg_ctx.get_pubkey(signer_index).ok_or_else(|| {
            RoundSetupError::signer_index(signer_index, key_agg_ctx.pubkeys().len())
        })?;

        if let Some(ref keypair) = spices.seckey {
            if keypair.pubkey() != signer_pubkey {
                return Err(RoundSetupError::MismatchingSecretKey);
            }
        }

        // libp521 derives nonces from the secret key.

        let Some(keypair) = spices.seckey else {
            return Err(RoundSetupError::MissingSecretKey);
        };

        let bound_message = spices.message.map(|m| m.as_ref().to_vec());

        let secnonce = SecNonce::build_with_seckey(nonce_seed, keypair)
            .with_key_agg_ctx(&key_agg_ctx)
            .with_extra_input(&(signer_index as u32).to_be_bytes())
            .with_spices(spices)
            .build();

        let pubnonce = secnonce.public_nonce();

        let mut pubnonce_slots = Slots::new(key_agg_ctx.pubkeys().len());
        pubnonce_slots
            .place(pubnonce.clone(), signer_index)
            .unwrap(); // never fails

        Ok(FirstRound {
            key_agg_ctx,
            secnonce,
            pubnonce,
            signer_index,
            adaptor_point,
            pubnonce_slots,

            bound_message,
        })
    }

    /// On P-521, a message given in the spices must be the one signed.
    fn check_message(&self, _message: &[u8]) -> Result<(), SigningError> {
        if let Some(ref bound) = self.bound_message {
            if bound.as_slice() != _message {
                return Err(SigningError::MessageMismatch);
            }
        }
        Ok(())
    }

    /// Returns the public nonce which should be shared with other signers.
    pub fn our_public_nonce(&self) -> PubNonce {
        self.pubnonce.clone()
    }

    /// Returns the adaptor point fixed when this session was created, or
    /// [`MaybePoint::Infinity`] for a session without one.
    pub fn adaptor_point(&self) -> MaybePoint {
        self.adaptor_point
    }

    /// Returns a slice of all signer indexes who we have yet to receive a
    /// [`PubNonce`] from. Note that since our nonce is generated and cached
    /// internally, this slice will never contain the signer index provided to
    /// [`FirstRound::new`]
    pub fn holdouts(&self) -> &[usize] {
        self.pubnonce_slots.remaining()
    }

    /// Adds a [`PubNonce`] to the internal state, registering it to a specific
    /// signer at a given index. Returns an error if the signer index is out
    /// of range, or if we already have a different nonce on-file for that signer.
    pub fn receive_nonce(
        &mut self,
        signer_index: usize,
        pubnonce: PubNonce,
    ) -> Result<(), RoundContributionError> {
        // libp521 rejects a pair another occupied slot already holds; the
        // same pair again in the same slot stays a no-op.

        {
            let duplicate = self
                .pubnonce_slots
                .slots
                .iter()
                .enumerate()
                .any(|(i, slot)| i != signer_index && slot.as_ref() == Some(&pubnonce));
            if duplicate {
                return Err(RoundContributionError {
                    index: signer_index,
                    reason: crate::errors::ContributionFaultReason::DuplicateNonce,
                });
            }
        }
        self.pubnonce_slots.place(pubnonce, signer_index)
    }

    /// Returns true once all public nonces have been received from every signer.
    pub fn is_complete(&self) -> bool {
        self.holdouts().is_empty()
    }

    /// Finishes the first round once all nonces are received, combining nonces
    /// into an aggregated nonce, and creating a partial signature using `seckey`
    /// on a given `message`, both of which are stored in the returned `SecondRound`.
    ///
    /// See [`SecondRound::aggregated_nonce`] to access the aggregated nonce,
    /// and [`SecondRound::our_signature`] to access the partial signature.
    ///
    /// This method intentionally consumes the `FirstRound`, to avoid accidentally
    /// reusing a secret-nonce.
    ///
    /// This method should only be invoked once [`is_complete`][Self::is_complete]
    /// returns true, otherwise it will fail. Can also return an error if partial
    /// signing fails, probably because the wrong secret key was given.
    ///
    /// For all partial signatures to be valid, everyone must naturally be signing the
    /// same message.
    ///
    /// If the session was created with [`FirstRound::new_adaptor`], the partial
    /// signature is an adaptor signature under that session's adaptor point,
    /// and the second round must be finished with
    /// [`SecondRound::finalize_adaptor`].
    pub fn finalize<M>(
        self,
        seckey: impl Into<Keypair>,
        message: M,
    ) -> Result<SecondRound<M>, RoundFinalizeError>
    where
        M: AsRef<[u8]>,
    {
        self.check_message(message.as_ref())?;
        let adaptor_point = self.adaptor_point;
        let pubnonces: Vec<PubNonce> = self.pubnonce_slots.finalize()?;
        let aggnonce = pubnonces.iter().sum();

        let partial_signature = crate::signing::sign_partial_with_pubnonce(
            &self.key_agg_ctx,
            seckey,
            self.secnonce,
            &self.pubnonce,
            &aggnonce,
            adaptor_point,
            &message,
        )?;

        let mut partial_signature_slots = Slots::new(pubnonces.len());
        partial_signature_slots
            .place(partial_signature, self.signer_index)
            .unwrap(); // never fails

        // sign_partial has accepted the aggregated nonce, so this cannot fail.
        let session = crate::verification::SessionValues::new(
            &self.key_agg_ctx,
            &aggnonce,
            adaptor_point,
            &message,
        )
        .map_err(|_| {
            RoundFinalizeError::SigningError(crate::errors::SigningError::InvalidAggregatedNonce)
        })?;

        let second_round = SecondRound {
            key_agg_ctx: self.key_agg_ctx,
            signer_index: self.signer_index,
            pubnonces,
            aggnonce,
            adaptor_point,
            message,
            session,
            partial_signature_slots,
        };

        Ok(second_round)
    }

    /// As an alternative to collecting nonces and partial signatures one-by-one from
    /// everyone in the group, signers can opt instead to nominate an _aggregator node_
    /// whose duty is to collect nonces and signatures from all other signers, and
    /// then broadcast the aggregated signature once they receive all partial signatures.
    /// Doing this dramatically decreases the number of network round-trips required
    /// for large groups of signers, and doesn't require any trust in the aggregator node
    /// beyond the possibility that they may refuse to reveal the final signature.
    ///
    /// To use this API with a single aggregator node:
    ///
    /// - Instantiate the `FirstRound`.
    /// - Send the output of [`FirstRound::our_public_nonce`] to the aggregator.
    /// - The aggregator node should reply with an [`AggNonce`].
    /// - Once you receive the aggregated nonce, use [`FirstRound::sign_for_aggregator`]
    ///   instead of [`finalize`][Self::finalize] to consume the `FirstRound` and return a partial signature.
    /// - Send this partial signature to the aggregator.
    /// - The aggregator (if they are honest) will reply with the aggregated Schnorr signature, which
    ///   can be verified with [`verify_single`][crate::verify_single]
    ///
    /// [See the top-level crate documentation for an example](.#single-aggregator).
    ///
    /// If the session was created with [`FirstRound::new_adaptor`], the result
    /// is a partial adaptor signature under that session's adaptor point,
    /// verifiable with [`adaptor::verify_partial`][crate::adaptor::verify_partial].
    pub fn sign_for_aggregator<T>(
        self,
        seckey: impl Into<Keypair>,
        message: impl AsRef<[u8]>,
        aggregated_nonce: &AggNonce,
    ) -> Result<T, SigningError>
    where
        T: From<PartialSignature>,
    {
        self.check_message(message.as_ref())?;
        crate::signing::sign_partial_with_pubnonce(
            &self.key_agg_ctx,
            seckey,
            self.secnonce,
            &self.pubnonce,
            aggregated_nonce,
            self.adaptor_point,
            &message,
        )
    }
}

/// A state machine to manage second round of a MuSig2 signing session.
///
/// This round handles collecting partial signatures one by one. Once
/// all signers have provided a signature, it can be finalized into
/// an aggregated Schnorr signature valid for the group's aggregated key.
pub struct SecondRound<M: AsRef<[u8]>> {
    key_agg_ctx: KeyAggContext,
    signer_index: usize,
    pubnonces: Vec<PubNonce>,
    aggnonce: AggNonce,
    adaptor_point: MaybePoint,
    message: M,
    /// `b`, `e` and the parities, computed once in `finalize` so that each
    /// received partial signature costs only its own check.
    session: crate::verification::SessionValues,
    partial_signature_slots: Slots<PartialSignature>,
}

impl<M: AsRef<[u8]>> SecondRound<M> {
    /// Returns the aggregated nonce built from the nonces provided in the first round.
    /// Signers who find themselves in an aggregator role can distribute this aggregated
    /// nonce to other signers to that they can produce an aggregated signature without
    /// 1:1 communication between every pair of signers.
    pub fn aggregated_nonce(&self) -> &AggNonce {
        &self.aggnonce
    }

    /// Returns the partial signature created during finalization of the first round.
    pub fn our_signature<T: From<PartialSignature>>(&self) -> T {
        self.partial_signature_slots.slots[self.signer_index]
            .map(T::from)
            .unwrap() // never fails
    }

    /// Returns a slice of all signer indexes from whom we have yet to receive a
    /// [`PartialSignature`]. Note that since our signature was constructed
    /// at the end of the first round, this slice will never contain the signer
    /// index provided to [`FirstRound::new`].
    pub fn holdouts(&self) -> &[usize] {
        self.partial_signature_slots.remaining()
    }

    /// Adds a [`PartialSignature`] to the internal state, registering it to a specific
    /// signer at a given index. Returns an error if the signature is not valid, or if
    /// the given signer index is out of range, or if we already have a different partial
    /// signature on-file for that signer.
    pub fn receive_signature(
        &mut self,
        signer_index: usize,
        partial_signature: impl Into<PartialSignature>,
    ) -> Result<(), RoundContributionError> {
        let partial_signature: PartialSignature = partial_signature.into();
        let signer_pubkey: Point = self.key_agg_ctx.get_pubkey(signer_index).ok_or_else(|| {
            RoundContributionError::out_of_range(signer_index, self.key_agg_ctx.pubkeys().len())
        })?;

        self.session
            .verify(
                &self.key_agg_ctx,
                partial_signature,
                signer_pubkey,
                &self.pubnonces[signer_index],
            )
            .map_err(|_| RoundContributionError::invalid_signature(signer_index))?;

        self.partial_signature_slots
            .place(partial_signature, signer_index)?;

        Ok(())
    }

    /// Returns true once we have all partial signatures from the group.
    pub fn is_complete(&self) -> bool {
        self.holdouts().is_empty()
    }

    /// Finishes the second round once all partial signatures are received,
    /// combining signatures into an aggregated signature on the `message`
    /// given to [`FirstRound::finalize`].
    ///
    /// This method should only be invoked once [`is_complete`][Self::is_complete]
    /// returns true, otherwise it will fail. Can also return an error if partial
    /// signature aggregation fails, but if [`receive_signature`][Self::receive_signature]
    /// didn't complain, then finalizing will succeed with overwhelming probability.
    ///
    /// If the [`FirstRound`] was created with [`FirstRound::new_adaptor`], then
    /// the second round must be finalized with [`SecondRound::finalize_adaptor`],
    /// otherwise this method will return [`RoundFinalizeError::InvalidAggregatedSignature`].
    pub fn finalize<T>(self) -> Result<T, RoundFinalizeError>
    where
        T: From<LiftedSignature>,
    {
        let adaptor_point = self.adaptor_point;
        let adaptor_signature = self.finalize_adaptor::<AdaptorSignature>()?;

        // Without the adaptor secret, an adaptor session's aggregate is not
        // a valid signature. Adapting it with zero would return one that
        // does not verify.
        if !adaptor_point.is_infinity() {
            return Err(RoundFinalizeError::InvalidAggregatedSignature(
                crate::errors::VerifyError::BadSignature,
            ));
        }

        let sig = adaptor_signature
            .adapt(MaybeScalar::Zero)
            .expect("finalizing with empty adaptor should never result in an adaptor failure");

        Ok(T::from(sig))
    }

    /// Finishes the second round once all partial adaptor signatures are received,
    /// combining signatures into an aggregated adaptor signature on the `message`
    /// given to [`FirstRound::finalize`].
    ///
    /// To make this signature valid, it must then be adapted with the discrete log
    /// of the adaptor point given to [`FirstRound::new_adaptor`].
    ///
    /// This method should only be invoked once [`is_complete`][Self::is_complete]
    /// returns true, otherwise it will fail. Can also return an error if partial
    /// signature aggregation fails, but if [`receive_signature`][Self::receive_signature]
    /// didn't complain, then finalizing will succeed with overwhelming probability.
    ///
    /// If this signing session did not use adaptor signatures, the signature returned by
    /// this method will be a valid signature which can be adapted with `MaybeScalar::Zero`.
    pub fn finalize_adaptor<T>(self) -> Result<AdaptorSignature, RoundFinalizeError> {
        let partial_signatures: Vec<PartialSignature> = self.partial_signature_slots.finalize()?;
        let final_signature = crate::adaptor::aggregate_partial_signatures(
            &self.key_agg_ctx,
            &self.aggnonce,
            self.adaptor_point,
            partial_signatures,
            &self.message,
        )?;
        Ok(final_signature)
    }
}
