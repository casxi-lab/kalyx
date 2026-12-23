//! Positive finite binary64 normalization into a unit mantissa and signed
//! binary exponent.
//!
//! Separated from the elementary functions to provide a self-contained integer
//! proof target with no floating-point primitives or coefficient tables.

use super::Binary64;

const FRACTION: u64 = 0x000f_ffff_ffff_ffff;
const ONE: Binary64 = Binary64 {
    bits: 0x3ff0_0000_0000_0000,
};

/// Decomposes any positive finite datum as m * 2^e, with 1 <= m < 2.
/// The subnormal loop performs at most 52 integer shifts.
pub(crate) fn normalize_positive(value: Binary64) -> (Binary64, i32) {
    let field = value.bits >> 52;
    let fraction = value.bits & FRACTION;
    if field != 0 {
        return (
            Binary64::from_bits(ONE.bits | fraction),
            field as i32 - 1023,
        );
    }
    let mut significand = fraction;
    let mut exponent = -1022;
    while significand < (1_u64 << 53) {
        significand <<= 1;
        exponent -= 1;
    }
    (
        Binary64::from_bits(ONE.bits | (significand & FRACTION)),
        exponent,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_support::Sequence;
    use crate::test_support::binary64::{Datum, decode, power_of_two};

    const MIN_SUBNORMAL: u64 = 0x0000_0000_0000_0001;
    const MAX_SUBNORMAL: u64 = 0x000f_ffff_ffff_ffff;
    const MIN_NORMAL: u64 = 0x0010_0000_0000_0000;
    const MAX_FINITE: u64 = 0x7fef_ffff_ffff_ffff;

    fn assert_normalized(bits: u64) {
        let (mantissa, exponent) = normalize_positive(Binary64::from_bits(bits));
        let m_bits = mantissa.to_bits();
        assert_eq!(m_bits >> 52, 1023, "mantissa not in [1, 2): {m_bits:016x}");
        assert!(
            (-1074..=1023).contains(&exponent),
            "exponent out of range: {exponent}"
        );
        let Datum::Finite(expected) = decode(bits) else {
            panic!("expected positive finite datum: {bits:016x}");
        };
        let Datum::Finite(m_val) = decode(m_bits) else {
            panic!("expected finite mantissa: {m_bits:016x}");
        };
        assert_eq!(
            m_val * power_of_two(i64::from(exponent)),
            expected,
            "reconstruction failed for {bits:016x}"
        );
    }

    #[test]
    fn normal_values_decompose_with_unit_mantissa_and_exact_reconstruction() {
        let cases = [
            (ONE.bits, ONE.bits, 0),
            (0x3ff8_0000_0000_0000, 0x3ff8_0000_0000_0000, 0), // 1.5
            (0x3fb9_9999_9999_999a, 0x3ff9_9999_9999_999a, -4), // 0.1
            (0x4008_0000_0000_0000, 0x3ff8_0000_0000_0000, 1), // 3.0
            (0x4340_0000_0000_0001, 0x3ff0_0000_0000_0001, 53), // 2^53 + 2
        ];
        for (input, expected_m, expected_e) in cases {
            let (m, e) = normalize_positive(Binary64::from_bits(input));
            assert_eq!((m.to_bits(), e), (expected_m, expected_e));
            assert_normalized(input);
        }
    }

    #[test]
    fn subnormal_values_normalize_within_52_shifts_and_reconstruct_exactly() {
        let cases = [
            (MIN_SUBNORMAL, ONE.bits, -1074),
            (0x0000_0000_0000_0002, ONE.bits, -1073),
            (0x0000_0000_0000_0003, 0x3ff8_0000_0000_0000, -1073),
            (0x0008_0000_0000_0000, ONE.bits, -1023),
            (MAX_SUBNORMAL, 0x3fff_ffff_ffff_fffe, -1023),
        ];
        for (input, expected_m, expected_e) in cases {
            let (m, e) = normalize_positive(Binary64::from_bits(input));
            assert_eq!((m.to_bits(), e), (expected_m, expected_e));
            assert_normalized(input);
        }
    }

    #[test]
    fn min_and_max_positive_finite_boundaries_reconstruct_exactly() {
        let cases = [
            (MIN_SUBNORMAL, ONE.bits, -1074),
            (MAX_SUBNORMAL, 0x3fff_ffff_ffff_fffe, -1023),
            (MIN_NORMAL, ONE.bits, -1022),
            (MAX_FINITE, 0x3fff_ffff_ffff_ffff, 1023),
        ];
        for (input, expected_m, expected_e) in cases {
            let (m, e) = normalize_positive(Binary64::from_bits(input));
            assert_eq!((m.to_bits(), e), (expected_m, expected_e));
            assert_normalized(input);
        }
    }

    #[test]
    fn all_representable_positive_powers_of_two_have_mantissa_one() {
        for exponent in -1074_i32..=1023 {
            let bits = if exponent >= -1022 {
                u64::try_from(exponent + 1023).unwrap() << 52
            } else {
                1_u64 << u32::try_from(exponent + 1074).unwrap()
            };
            let (m, e) = normalize_positive(Binary64::from_bits(bits));
            assert_eq!((m.to_bits(), e), (ONE.bits, exponent));
            assert_normalized(bits);
        }
    }

    #[test]
    fn generated_positive_finite_patterns_reconstruct_exactly() {
        let mut sequence = Sequence::new(0xb64_0501);
        for _ in 0..4096 {
            let bits = if sequence.next_in(0, 1) == 0 {
                // Subnormal: exponent field 0, nonzero 52-bit fraction.
                let hi = u64::try_from(sequence.next_in(0, (1 << 26) - 1)).unwrap();
                let lo = u64::try_from(sequence.next_in(0, (1 << 26) - 1)).unwrap();
                let frac = (hi << 26) | lo;
                if frac == 0 { 1 } else { frac }
            } else {
                // Normal: exponent field 1..=2046, any 52-bit fraction.
                let field = u64::try_from(sequence.next_in(1, 2046)).unwrap();
                let hi = u64::try_from(sequence.next_in(0, (1 << 26) - 1)).unwrap();
                let lo = u64::try_from(sequence.next_in(0, (1 << 26) - 1)).unwrap();
                (field << 52) | (hi << 26) | lo
            };
            assert_normalized(bits);
        }
    }
}
