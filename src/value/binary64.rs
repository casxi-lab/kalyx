//! Finite IEEE 754 binary64 scalar value wrapper (`Binary64Value`, wire tag
//! `0x4C`) and pure-integer canonical display.
//!
//! A [`Binary64Value`] stores a validated finite 64-bit IEEE 754 binary64 bit
//! pattern in a private `u64` field. Non-finite patterns (exponent field
//! `0x7FF`: NaN, positive infinity, and negative infinity) are never
//! constructible and fail with [`FaultKind::InvalidEncoding`]. Equality is
//! exact bit-pattern identity, so `+0.0` (`0x0000000000000000`) and `-0.0`
//! (`0x8000000000000000`) are distinct values.
//!
//! Canonical text display renders `binary64(0x<16-hex>)` (strictly 28 ASCII
//! bytes, 16 lowercase hexadecimal digits) using pure integer shifts and
//! masking, with zero floating-point instructions and zero floating-point
//! formatting libraries. Output bytes are charged against [`Context`] before
//! any bytes are emitted, so exceeding `max_output_bytes` fails with
//! `ResourceLimit` and produces zero partial output.
//!
//! The module follows the provable Rust subset: explicit `while` index loops
//! with at most one loop per helper, no closures or iterator combinators, no
//! interior mutability, no `static mut`, and no `cfg` attributes outside test
//! modules.

use crate::binary64::Binary64;
use crate::context::{Storage, StorageCost};
use crate::{Context, Error, FaultKind, LimitScope, Result};

/// Mask covering the 11-bit IEEE 754 binary64 exponent field (bits 52..=62).
const EXPONENT_MASK: u64 = 0x7FF0_0000_0000_0000;

/// Work units charged to construct or compare a [`Binary64Value`].
const BINARY64_CHARGE: u64 = 1;

/// Exact logical storage cost of a [`Binary64Value`]: 1 node and 8 logical
/// bytes (matching the fixed 8-byte wire payload).
pub const BINARY64_STORAGE: Storage = Storage::new(1, 8);

/// Exact ASCII byte length of canonical `binary64(0x<16-hex>)` display output.
pub const BINARY64_DISPLAY_BYTES: usize = 28;

/// Whether `bits` encodes a finite IEEE 754 binary64 datum (exponent field
/// strictly less than `0x7FF`, rejecting NaN and both infinities).
#[must_use]
pub const fn is_finite_bits(bits: u64) -> bool {
    (bits & EXPONENT_MASK) != EXPONENT_MASK
}

/// Converts the low 4-bit nibble of `nibble` into its lowercase ASCII
/// hexadecimal byte (`b'0'..=b'9'` or `b'a'..=b'f'`).
const fn lower_hex_byte(nibble: u8) -> u8 {
    let digit = nibble & 0x0F;
    if digit < 10 {
        b'0' + digit
    } else {
        b'a' + (digit - 10)
    }
}

/// Appends an ASCII byte slice to `out` one scalar at a time.
fn push_ascii_bytes(out: &mut String, bytes: &[u8]) {
    let mut index = 0_usize;
    while index < bytes.len() {
        out.push(bytes[index] as char);
        index += 1;
    }
}

/// Converts a validated ASCII byte slice into an owned `String`.
fn owned_ascii_text(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len());
    push_ascii_bytes(&mut out, bytes);
    out
}

/// A finite IEEE 754 binary64 scalar value stored as its exact 64-bit pattern.
///
/// Non-finite patterns (NaN, positive infinity, negative infinity) are
/// rejected at construction with [`FaultKind::InvalidEncoding`]. Equality is
/// bit-pattern equality, so `+0.0` (`0x0000000000000000`) and `-0.0`
/// (`0x8000000000000000`) are distinct.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Binary64Value {
    bits: u64,
}

impl Binary64Value {
    /// Constructs a finite `Binary64Value` from an IEEE 754 binary64 bit
    /// pattern, checking storage and work limits on `context`.
    ///
    /// # Errors
    ///
    /// Returns `Fault(InvalidEncoding)` if `bits` is NaN, positive infinity,
    /// or negative infinity; `ResourceLimit` when `max_nodes`,
    /// `max_storage_bytes`, or `max_work` is exceeded; and `Cancelled` or
    /// `DeadlineExceeded` on interruption.
    pub fn from_bits(bits: u64, context: &mut Context) -> Result<Self> {
        if !is_finite_bits(bits) {
            return Err(Error::new(
                FaultKind::InvalidEncoding,
                None,
                "non-finite binary64 bit pattern (NaN or infinity) is not constructible",
            ));
        }
        context.check_storage(BINARY64_STORAGE, LimitScope::Value)?;
        context.charge(BINARY64_CHARGE)?;
        Ok(Self { bits })
    }

    /// Constructs a finite `Binary64Value` from a [`Binary64`] scalar datum.
    ///
    /// # Errors
    ///
    /// As [`from_bits`](Self::from_bits).
    pub fn from_scalar(datum: Binary64, context: &mut Context) -> Result<Self> {
        Self::from_bits(datum.to_bits(), context)
    }

    /// The exact 64-bit IEEE 754 binary64 bit pattern of this finite value.
    #[must_use]
    pub const fn to_bits(self) -> u64 {
        self.bits
    }

    /// Converts this finite value back into a [`Binary64`] scalar datum.
    #[must_use]
    pub fn to_scalar(self) -> Binary64 {
        Binary64::from_bits(self.bits)
    }

    /// Charged bit-pattern equality between two finite binary64 values
    /// (`+0.0 != -0.0`).
    ///
    /// # Errors
    ///
    /// Returns any request failure or work limit error observed on `context`.
    pub fn equals(&self, other: &Self, context: &mut Context) -> Result<bool> {
        context.charge(BINARY64_CHARGE)?;
        Ok(self.bits == other.bits)
    }

    /// Computes the fixed 28-byte ASCII canonical display
    /// `binary64(0x<16-hex>)` using pure integer shifts and masking.
    #[must_use]
    pub fn display_bytes(self) -> [u8; BINARY64_DISPLAY_BYTES] {
        let mut out = *b"binary64(0x0000000000000000)";
        let mut index = 0_usize;
        while index < 16 {
            let shift = 4_u32 * (15_u32 - (index as u32));
            let nibble = ((self.bits >> shift) & 0x0F) as u8;
            out[11 + index] = lower_hex_byte(nibble);
            index += 1;
        }
        out
    }

    /// Renders the canonical 28-byte ASCII display `binary64(0x<16-hex>)`,
    /// charging 28 output bytes against `context` before emitting any text.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit` naming `max_output_bytes` or `max_work` when
    /// limits are exceeded (leaving zero partial output), and `Cancelled` or
    /// `DeadlineExceeded` on interruption.
    pub fn display(&self, context: &mut Context) -> Result<String> {
        context.charge_output(BINARY64_DISPLAY_BYTES as u64)?;
        let bytes = self.display_bytes();
        Ok(owned_ascii_text(&bytes))
    }

    /// Appends the canonical 28-byte ASCII display `binary64(0x<16-hex>)` to
    /// `out` only after charging all 28 output bytes against `context`.
    ///
    /// If charging fails, `out` is left completely untouched (zero partial
    /// output).
    ///
    /// # Errors
    ///
    /// As [`display`](Self::display).
    pub fn write_display(&self, out: &mut String, context: &mut Context) -> Result<()> {
        context.charge_output(BINARY64_DISPLAY_BYTES as u64)?;
        let bytes = self.display_bytes();
        push_ascii_bytes(out, &bytes);
        Ok(())
    }
}

impl StorageCost for Binary64Value {
    /// Returns [`BINARY64_STORAGE`] (`(1, 8)`) in $O(1)$ time.
    fn storage(&self) -> Storage {
        BINARY64_STORAGE
    }
}
