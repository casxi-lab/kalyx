//! Internal SHA-256 (FIPS 180-4) content digest wrapper.
//!
//! This module is the sole non-test caller of the pinned `sha2` crate in the
//! library; the `guard` step of `cargo xtask check` rejects any non-test
//! reference to `sha2` outside `src/digest.rs`. Repository builds select the
//! pure-software backend via `.cargo/config.toml` (`--cfg sha2_backend="soft"`),
//! and the `kalyx-symbols` step checks that compiled `kalyx` and `sha2` library
//! artifacts contain zero runtime CPU-probing or hardware SHA-256 backend
//! symbols.
#![cfg_attr(
    not(test),
    allow(
        dead_code,
        reason = "the incremental hasher has no caller yet; remove this attribute with the first one"
    )
)]

use sha2::{Digest, Sha256};

/// Computes the 32-byte FIPS 180-4 SHA-256 digest of `bytes`.
pub(crate) fn sha256(bytes: &[u8]) -> [u8; 32] {
    #[cfg(test)]
    let () = call_counter::record_sha256();

    Sha256::digest(bytes).into()
}

/// Counts the calls of [`sha256`] on the current thread, so that a unit test
/// can show that a computation goes through this wrapper.
#[cfg(test)]
pub(crate) mod call_counter {
    use std::cell::Cell;

    thread_local! {
        static SHA256_CALLS: Cell<u64> = const { Cell::new(0) };
    }

    pub(super) fn record_sha256() {
        SHA256_CALLS.with(|calls| calls.set(calls.get() + 1));
    }

    /// The calls of `sha256` on this thread so far.
    pub(crate) fn sha256_calls() -> u64 {
        SHA256_CALLS.with(Cell::get)
    }
}

/// Incremental FIPS 180-4 SHA-256 hasher over streamed byte slices.
#[derive(Clone, Debug)]
pub(crate) struct Sha256Hasher {
    inner: Sha256,
}

impl Sha256Hasher {
    /// Creates a new hasher initialized with the FIPS 180-4 SHA-256 initial
    /// hash value.
    pub(crate) fn new() -> Self {
        Self {
            inner: Sha256::new(),
        }
    }

    /// Absorbs `bytes` into the running SHA-256 state.
    pub(crate) fn update(&mut self, bytes: &[u8]) {
        self.inner.update(bytes);
    }

    /// Finalizes the message padding and returns the 32-byte SHA-256 digest.
    pub(crate) fn finalize(self) -> [u8; 32] {
        self.inner.finalize().into()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn decode_hex_32(hex: &str) -> [u8; 32] {
        assert_eq!(hex.len(), 64, "SHA-256 digest hex must be 64 characters");
        let bytes = hex.as_bytes();
        let mut out = [0u8; 32];
        for (i, slot) in out.iter_mut().enumerate() {
            let hi = (bytes[2 * i] as char)
                .to_digit(16)
                .expect("valid hex digit");
            let lo = (bytes[2 * i + 1] as char)
                .to_digit(16)
                .expect("valid hex digit");
            *slot = u8::try_from((hi << 4) | lo).expect("fits in u8");
        }
        out
    }

    // Provenance: NIST CAVP SHA-256 ShortMsg (Len = 0) and FIPS 180-4.
    #[test]
    fn nist_cavp_sha256_empty() {
        let expected =
            decode_hex_32("e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
        assert_eq!(sha256(b""), expected);
    }

    // Provenance: FIPS 180-4 / NIST CAVP SHA-256 ShortMsg (Len = 24, "abc").
    #[test]
    fn nist_cavp_sha256_abc() {
        let expected =
            decode_hex_32("ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
        assert_eq!(sha256(b"abc"), expected);
    }

    // Provenance: FIPS 180-4 / NIST CAVP SHA-256 448-bit (56-byte) two-block
    // padding boundary test vector.
    #[test]
    fn nist_cavp_sha256_448_bit() {
        let msg = b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq";
        assert_eq!(msg.len(), 56);
        let expected =
            decode_hex_32("248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1");
        assert_eq!(sha256(msg), expected);
    }

    // Provenance: FIPS 180-4 / NIST CAVP SHA-256 896-bit (112-byte) multi-block
    // test vector.
    #[test]
    fn nist_cavp_sha256_896_bit() {
        let msg = b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmno\
                    ijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu";
        assert_eq!(msg.len(), 112);
        let expected =
            decode_hex_32("cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1");
        assert_eq!(sha256(msg), expected);
    }

    // Provenance: FIPS 180-4 / NIST CAVP SHA-256 long-message test vector:
    // one million repetitions of ASCII 'a' (0x61).
    #[test]
    fn nist_cavp_sha256_one_million_a() {
        let chunk = [b'a'; 1_000];
        let mut hasher = Sha256Hasher::new();
        for _ in 0..1_000 {
            hasher.update(&chunk);
        }
        let expected =
            decode_hex_32("cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0");
        assert_eq!(hasher.finalize(), expected);
    }

    #[test]
    fn incremental_streaming_matches_one_shot_across_chunk_boundaries() {
        let long_msg: Vec<u8> = (0u8..=255).cycle().take(200).collect();
        let messages: [&[u8]; 5] = [
            b"",
            b"abc",
            b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
            b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmno\
              ijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu",
            &long_msg,
        ];

        for msg in messages {
            let expected = sha256(msg);

            // Empty updates before, between, and after should not alter the digest.
            let mut empty_padded = Sha256Hasher::new();
            empty_padded.update(b"");
            empty_padded.update(msg);
            empty_padded.update(b"");
            assert_eq!(empty_padded.finalize(), expected);

            for chunk_size in [1usize, 2, 7, 31, 63, 64, 65, 128] {
                let mut hasher = Sha256Hasher::new();
                for chunk in msg.chunks(chunk_size) {
                    hasher.update(chunk);
                }
                assert_eq!(
                    hasher.finalize(),
                    expected,
                    "chunk_size={chunk_size}, msg_len={}",
                    msg.len()
                );
            }
        }
    }
}
