//! Tests of the binary64 bit patterns, primitives and error-free
//! transformations.
//!
//! The oracle is `crate::test_support::binary64`: the datum of a pattern
//! decoded from its fields, the exact IEEE 754 result of each operation and
//! the reference rounding, all in exact arithmetic. Generated patterns are
//! drawn through `Sequence` with fixed seeds, and every input passes through
//! `black_box`, so that release builds run the instructions instead of
//! folding constants. The faulty copies of the negative tests are built from
//! the oracle.

use super::error_free::{two_product, two_sum};
use super::{
    Binary64, Binary64Class, abs, classify, equal, identical, is_finite, is_infinite, is_nan,
    is_zero, less, less_or_equal, negate, next_down, next_up, primitive, sign_bit,
};
use crate::test_support::binary64::{
    Datum, Exact, Mode, NAN, decode, exact_add, exact_div, exact_fma, exact_mul, exact_sqrt,
    exact_sub, is_nan_pattern, power_of_two, round, rounded, same,
};
use crate::test_support::{Sequence, case};
use num_rational::BigRational as Rational;
use num_traits::{Signed, Zero};
use std::cmp::Ordering;
use std::hint::black_box;

const SIGN: u64 = 0x8000_0000_0000_0000;
const FRACTION: u64 = 0x000f_ffff_ffff_ffff;
const NEGATIVE_ZERO: u64 = 0x8000_0000_0000_0000;
const MIN_SUBNORMAL: u64 = 0x0000_0000_0000_0001;
const MAX_SUBNORMAL: u64 = 0x000f_ffff_ffff_ffff;
const MIN_NORMAL: u64 = 0x0010_0000_0000_0000;
const ONE: u64 = 0x3ff0_0000_0000_0000;
const MAX_FINITE: u64 = 0x7fef_ffff_ffff_ffff;
const INFINITY: u64 = 0x7ff0_0000_0000_0000;
const NEGATIVE_INFINITY: u64 = 0xfff0_0000_0000_0000;
/// 2^970, half an ulp of the largest finite value.
const HALF_ULP_OF_MAX: u64 = 0x7c90_0000_0000_0000;
/// The implicit leading bit of a normal significand, 2^52.
const HIDDEN: u64 = 0x0010_0000_0000_0000;

/// Cases of each generated property in the default run, chosen from the
/// measured cost: the default run of this module takes a few seconds in a
/// debug build.
const CASES: usize = 4096;

/// Special and boundary magnitudes; generated patterns give them either sign.
const SPECIAL: [u64; 20] = [
    0x0000_0000_0000_0000, // zero
    0x0000_0000_0000_0001, // the smallest subnormal value, 2^-1074
    0x0000_0000_0000_0002,
    0x0008_0000_0000_0000, // 2^-1023
    0x000f_ffff_ffff_ffff, // the largest subnormal value
    0x0010_0000_0000_0000, // the smallest normal value, 2^-1022
    0x0010_0000_0000_0001,
    0x3ca0_0000_0000_0000, // 2^-53, half an ulp of 1
    0x3fef_ffff_ffff_ffff, // 1 - 2^-53
    0x3ff0_0000_0000_0000, // 1
    0x3ff0_0000_0000_0001, // 1 + 2^-52
    0x4340_0000_0000_0000, // 2^53
    0x7c90_0000_0000_0000, // 2^970, half an ulp of the largest finite value
    0x7fe0_0000_0000_0000, // 2^1023
    0x7fef_ffff_ffff_fffe,
    0x7fef_ffff_ffff_ffff, // the largest finite value
    0x7ff0_0000_0000_0000, // infinity
    0x7ff0_0000_0000_0001, // a signalling NaN pattern
    0x7ff8_0000_0000_0000, // the quiet NaN pattern
    0x7fff_ffff_ffff_ffff, // a NaN with every fraction bit set
];

/// An operation of the primitive module.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Operation {
    Add,
    Sub,
    Mul,
    Div,
    Sqrt,
    Fma,
}

/// Fixed cases: an operation, its operands and the pattern of its result, all
/// derived by hand. A NaN result is written `NAN` and compared by class only.
#[rustfmt::skip]
const FIXTURES: &[(Operation, &[u64], u64)] = &[
    // 1 + 2^-53 lies half-way between 1 and 1 + 2^-52 and goes to the even 1.
    (Operation::Add, &[ONE, 0x3ca0_0000_0000_0000], ONE),
    // (1 + 2^-52) + 2^-53 lies half-way and goes to the even 1 + 2^-51.
    (Operation::Add, &[0x3ff0_0000_0000_0001, 0x3ca0_0000_0000_0000], 0x3ff0_0000_0000_0002),
    // 1 + 3 * 2^-54 lies above the half-way point and rounds up.
    (Operation::Add, &[ONE, 0x3ca8_0000_0000_0000], 0x3ff0_0000_0000_0001),
    // The largest finite value plus 2^970 is the overflow threshold: a tie
    // whose even neighbour is 2^1024, hence +inf.
    (Operation::Add, &[MAX_FINITE, 0x7c90_0000_0000_0000], INFINITY),
    // Plus 2^969 it stays below the threshold.
    (Operation::Add, &[MAX_FINITE, 0x7c80_0000_0000_0000], MAX_FINITE),
    // Two zeros of opposite signs sum to +0, two of the same sign keep it.
    (Operation::Add, &[0, NEGATIVE_ZERO], 0),
    (Operation::Add, &[NEGATIVE_ZERO, 0], 0),
    (Operation::Add, &[NEGATIVE_ZERO, NEGATIVE_ZERO], NEGATIVE_ZERO),
    // x + (-x) is +0.
    (Operation::Add, &[ONE, 0xbff0_0000_0000_0000], 0),
    // Subnormal values add exactly; their sum may be normal.
    (Operation::Add, &[MIN_SUBNORMAL, MIN_SUBNORMAL], 0x0000_0000_0000_0002),
    (Operation::Add, &[MAX_SUBNORMAL, MIN_SUBNORMAL], MIN_NORMAL),
    // Cancellation: (1 + 2^-52) - 1 = 2^-52 exactly.
    (Operation::Add, &[0x3ff0_0000_0000_0001, 0xbff0_0000_0000_0000], 0x3cb0_0000_0000_0000),
    // A gap of 1074 binades: 2^-1074 vanishes next to 1.
    (Operation::Add, &[ONE, MIN_SUBNORMAL], ONE),
    // 2^53 + 1 is a tie between 2^53 and 2^53 + 2 and goes to the even 2^53.
    (Operation::Add, &[0x4340_0000_0000_0000, ONE], 0x4340_0000_0000_0000),
    // (2^53 + 2) + 1 is a tie that goes up to the even 2^53 + 4.
    (Operation::Add, &[0x4340_0000_0000_0001, ONE], 0x4340_0000_0000_0002),
    // Infinities absorb finite values; opposite infinities give NaN.
    (Operation::Add, &[NEGATIVE_INFINITY, MAX_FINITE], NEGATIVE_INFINITY),
    (Operation::Add, &[INFINITY, INFINITY], INFINITY),
    (Operation::Add, &[INFINITY, NEGATIVE_INFINITY], NAN),
    // NaN propagates, from any NaN pattern.
    (Operation::Add, &[NAN, ONE], NAN),
    (Operation::Add, &[ONE, 0x7ff0_0000_0000_0001], NAN),
    // x - x is +0; (-0) - (+0) is (-0) + (-0) = -0.
    (Operation::Sub, &[ONE, ONE], 0),
    (Operation::Sub, &[0, 0], 0),
    (Operation::Sub, &[NEGATIVE_ZERO, 0], NEGATIVE_ZERO),
    (Operation::Sub, &[INFINITY, INFINITY], NAN),
    // 1 - 2^-54 is a tie between 1 - 2^-53 and 1 across the binade boundary,
    // and goes to the even 1.
    (Operation::Sub, &[ONE, 0x3c90_0000_0000_0000], ONE),
    // 1 - 2^-53 is representable.
    (Operation::Sub, &[ONE, 0x3ca0_0000_0000_0000], 0x3fef_ffff_ffff_ffff),
    // Gradual underflow: 2^-1022 - 2^-1074 is the largest subnormal value.
    (Operation::Sub, &[MIN_NORMAL, MIN_SUBNORMAL], MAX_SUBNORMAL),
    // inf * 0 is NaN in either order.
    (Operation::Mul, &[INFINITY, 0], NAN),
    (Operation::Mul, &[0, NEGATIVE_INFINITY], NAN),
    // 2^-537 * 2^-538 = 2^-1075 is a tie between +0 and 2^-1074 and goes to
    // the even +0; with a negative factor to -0.
    (Operation::Mul, &[0x1e60_0000_0000_0000, 0x1e50_0000_0000_0000], 0),
    (Operation::Mul, &[0x9e60_0000_0000_0000, 0x1e50_0000_0000_0000], NEGATIVE_ZERO),
    // 2^-537 * 1.5 * 2^-538 = 0.75 * 2^-1074 rounds up to 2^-1074.
    (Operation::Mul, &[0x1e60_0000_0000_0000, 0x1e58_0000_0000_0000], MIN_SUBNORMAL),
    // A zero product has the sign of the product rule.
    (Operation::Mul, &[0xbff0_0000_0000_0000, 0], NEGATIVE_ZERO),
    // The largest finite value times 2 overflows.
    (Operation::Mul, &[MAX_FINITE, 0x4000_0000_0000_0000], INFINITY),
    // (1 + 2^-52)^2 = 1 + 2^-51 + 2^-104 rounds to 1 + 2^-51.
    (Operation::Mul, &[0x3ff0_0000_0000_0001, 0x3ff0_0000_0000_0001], 0x3ff0_0000_0000_0002),
    // 3 * (1 + 2^-52) = 3 + 1.5 ulp is a tie that goes to the even 3 + 2^-50.
    (Operation::Mul, &[0x4008_0000_0000_0000, 0x3ff0_0000_0000_0001], 0x4008_0000_0000_0002),
    (Operation::Mul, &[NAN, 0], NAN),
    // x / 0 is an infinity with the sign of the product rule.
    (Operation::Div, &[ONE, 0], INFINITY),
    (Operation::Div, &[ONE, NEGATIVE_ZERO], NEGATIVE_INFINITY),
    (Operation::Div, &[INFINITY, 0], INFINITY),
    // A finite value divided by an infinity is a zero with that sign.
    (Operation::Div, &[ONE, NEGATIVE_INFINITY], NEGATIVE_ZERO),
    (Operation::Div, &[NEGATIVE_ZERO, 0x4014_0000_0000_0000], NEGATIVE_ZERO),
    // 0 / 0 and inf / inf are NaN.
    (Operation::Div, &[0, 0], NAN),
    (Operation::Div, &[INFINITY, INFINITY], NAN),
    // 1/3 = 0.0101...b rounds down; 2/3 has the same significand.
    (Operation::Div, &[ONE, 0x4008_0000_0000_0000], 0x3fd5_5555_5555_5555),
    (Operation::Div, &[0x4000_0000_0000_0000, 0x4008_0000_0000_0000], 0x3fe5_5555_5555_5555),
    // The largest finite value divided by 1/2 overflows.
    (Operation::Div, &[MAX_FINITE, 0x3fe0_0000_0000_0000], INFINITY),
    // 2^-1074 / 2 = 2^-1075 is a tie that goes to the even +0;
    // 3 * 2^-1074 / 2 is a tie that goes to the even 2 * 2^-1074.
    (Operation::Div, &[MIN_SUBNORMAL, 0x4000_0000_0000_0000], 0),
    (Operation::Div, &[0x0000_0000_0000_0003, 0x4000_0000_0000_0000], 0x0000_0000_0000_0002),
    // sqrt(2) rounds up to 0x3ff6a09e667f3bcd.
    (Operation::Sqrt, &[0x4000_0000_0000_0000], 0x3ff6_a09e_667f_3bcd),
    (Operation::Sqrt, &[0x4010_0000_0000_0000], 0x4000_0000_0000_0000),
    // The square root of 2^-1074 is 2^-537.
    (Operation::Sqrt, &[MIN_SUBNORMAL], 0x1e60_0000_0000_0000),
    // The square roots of the zeros keep their signs.
    (Operation::Sqrt, &[0], 0),
    (Operation::Sqrt, &[NEGATIVE_ZERO], NEGATIVE_ZERO),
    (Operation::Sqrt, &[INFINITY], INFINITY),
    // A negative operand or -inf gives NaN.
    (Operation::Sqrt, &[0xbff0_0000_0000_0000], NAN),
    (Operation::Sqrt, &[NEGATIVE_INFINITY], NAN),
    (Operation::Sqrt, &[NAN], NAN),
    // fma(1 + 2^-52, 1 + 2^-52, -(1 + 2^-51)) = 2^-104 exactly; a product
    // rounded first would give +0.
    (Operation::Fma, &[0x3ff0_0000_0000_0001, 0x3ff0_0000_0000_0001, 0xbff0_0000_0000_0002], 0x3970_0000_0000_0000),
    // fma(maxFinite, 2, -maxFinite) = maxFinite: the product does not overflow.
    (Operation::Fma, &[MAX_FINITE, 0x4000_0000_0000_0000, 0xffef_ffff_ffff_ffff], MAX_FINITE),
    // A residual that rounds to -0: (1 - 2^-53) * 2^-1074 - 2^-1074 = -2^-1127.
    (Operation::Fma, &[0x3fef_ffff_ffff_ffff, MIN_SUBNORMAL, 0x8000_0000_0000_0001], NEGATIVE_ZERO),
    // The exact product 2^-1075 is nonzero and rounds to +0 whatever the sign
    // of a zero addend.
    (Operation::Fma, &[0x1e60_0000_0000_0000, 0x1e50_0000_0000_0000, NEGATIVE_ZERO], 0),
    // A zero product and a zero addend follow the zero rules of the sum.
    (Operation::Fma, &[NEGATIVE_ZERO, ONE, NEGATIVE_ZERO], NEGATIVE_ZERO),
    (Operation::Fma, &[NEGATIVE_ZERO, ONE, 0], 0),
    (Operation::Fma, &[ONE, ONE, 0xbff0_0000_0000_0000], 0),
    // 0 * inf is NaN whatever the addend; inf - inf is NaN.
    (Operation::Fma, &[0, INFINITY, ONE], NAN),
    (Operation::Fma, &[INFINITY, 0, NAN], NAN),
    (Operation::Fma, &[INFINITY, ONE, NEGATIVE_INFINITY], NAN),
];

/// The datum of `bits`, hidden from constant folding.
fn datum(bits: u64) -> Binary64 {
    Binary64::from_bits(black_box(bits))
}

/// Patterns as a parenthesized list of 16-digit hexadecimal numbers.
fn show(operands: &[u64]) -> String {
    let shown: Vec<String> = operands.iter().map(|bits| format!("{bits:016x}")).collect();
    format!("({})", shown.join(", "))
}

/// The number of operands of `operation`.
fn arity(operation: Operation) -> usize {
    match operation {
        Operation::Sqrt => 1,
        Operation::Fma => 3,
        _ => 2,
    }
}

/// The exact result of `operation` on the patterns `operands`.
fn exact(operation: Operation, operands: &[u64]) -> Exact {
    match operation {
        Operation::Add => exact_add(operands[0], operands[1]),
        Operation::Sub => exact_sub(operands[0], operands[1]),
        Operation::Mul => exact_mul(operands[0], operands[1]),
        Operation::Div => exact_div(operands[0], operands[1]),
        Operation::Sqrt => exact_sqrt(operands[0]),
        Operation::Fma => exact_fma(operands[0], operands[1], operands[2]),
    }
}

/// `operation` of the primitive module.
fn apply(operation: Operation, operands: &[Binary64]) -> Binary64 {
    match operation {
        Operation::Add => primitive::add(operands[0], operands[1]),
        Operation::Sub => primitive::sub(operands[0], operands[1]),
        Operation::Mul => primitive::mul(operands[0], operands[1]),
        Operation::Div => primitive::div(operands[0], operands[1]),
        Operation::Sqrt => primitive::sqrt(operands[0]),
        Operation::Fma => primitive::fma(operands[0], operands[1], operands[2]),
    }
}

/// A draw in `low..=high`.
fn draw(sequence: &mut Sequence, low: u64, high: u64) -> u64 {
    let low = i64::try_from(low).expect("a small bound");
    let high = i64::try_from(high).expect("a small bound");
    u64::try_from(sequence.next_in(low, high)).expect("a nonnegative draw")
}

/// A sign bit, set with probability one half.
fn sign(sequence: &mut Sequence) -> u64 {
    if sequence.next_in(0, 1) == 0 { 0 } else { SIGN }
}

/// A fraction field: dense, from two 26-bit draws, or sparse.
fn fraction(sequence: &mut Sequence) -> u64 {
    if sequence.next_in(0, 1) == 0 {
        draw(sequence, 0, (1 << 26) - 1) << 26 | draw(sequence, 0, (1 << 26) - 1)
    } else {
        match sequence.next_in(0, 3) {
            0 => 0,
            1 => 1 << draw(sequence, 0, 51),
            2 => draw(sequence, 1, 7),
            _ => FRACTION ^ draw(sequence, 0, 7),
        }
    }
}

/// A generated pattern: a special or boundary pattern in a quarter of the
/// cases, otherwise a sign, an exponent field that is uniform, near that of 1
/// or extreme, and a fraction.
fn pattern(sequence: &mut Sequence) -> u64 {
    let sign = sign(sequence);
    if sequence.next_in(0, 3) == 0 {
        return sign | *sequence.pick(&SPECIAL);
    }
    let exponent = match sequence.next_in(0, 3) {
        0 | 1 => draw(sequence, 0, 2047),
        2 => draw(sequence, 1019, 1027),
        _ if sequence.next_in(0, 1) == 0 => draw(sequence, 0, 3),
        _ => draw(sequence, 2043, 2046),
    };
    sign | exponent << 52 | fraction(sequence)
}

/// Two operands whose exact sum lies half-way between two neighbouring data,
/// and the neighbour with the even significand. The second operand is half an
/// ulp of the first, with the sign of the first or, for a first operand that
/// is not a power of two, the opposite sign.
fn tie(sequence: &mut Sequence) -> (u64, u64, u64) {
    let field = draw(sequence, 54, 2046);
    let a = sign(sequence) | field << 52 | fraction(sequence);
    let toward_zero = a & FRACTION != 0 && sequence.next_in(0, 1) == 0;
    let half = (field - 53) << 52;
    let b = if toward_zero {
        half | (!a & SIGN)
    } else {
        half | (a & SIGN)
    };
    let even = a & 1 == 0;
    let expected = if even {
        a
    } else if toward_zero {
        a - 1
    } else {
        a + 1
    };
    (a, b, expected)
}

/// Two operands whose exact product lies half-way between two
/// neighbouring data, and the neighbour with the even significand: `3 *
/// 2^i` and `m * 2^(j - 52)` with an odd `m` from 2^52 below 1.25 * 2^52,
/// so that `3m` has 54 bits and is odd.
fn product_tie(sequence: &mut Sequence) -> (u64, u64, u64) {
    let i = sequence.next_in(-500, 500);
    let j = sequence.next_in(-500, 500);
    let m = HIDDEN | (fraction(sequence) & ((1 << 50) - 1)) | 1;
    let (sign_a, sign_b) = (sign(sequence), sign(sequence));
    let a = sign_a | u64::try_from(i + 1024).expect("a normal exponent") << 52 | 1 << 51;
    let b = sign_b | u64::try_from(j + 1023).expect("a normal exponent") << 52 | (m - HIDDEN);
    let low = 3 * m / 2;
    let even = if low.is_multiple_of(2) { low } else { low + 1 };
    let field = u64::try_from(i + j + 1 + 1023).expect("a normal exponent");
    (a, b, (sign_a ^ sign_b) | field << 52 | (even - HIDDEN))
}

/// A normal pattern with the unbiased exponent `exponent`.
fn normal(sequence: &mut Sequence, exponent: i64, negative: bool) -> u64 {
    let field = u64::try_from(exponent + 1023).expect("a normal exponent");
    assert!((1..=2046).contains(&field), "exponent {exponent}");
    (if negative { SIGN } else { 0 }) | field << 52 | fraction(sequence)
}

/// A pattern with an exponent field of at most `field`.
fn small(sequence: &mut Sequence, field: u64) -> u64 {
    sign(sequence) | draw(sequence, 0, field) << 52 | fraction(sequence)
}

/// `bits` with its magnitude moved by up to three patterns, within
/// the finite range; a pattern that is not finite stays.
fn nearby(sequence: &mut Sequence, bits: u64) -> u64 {
    let magnitude = bits & !SIGN;
    if magnitude > MAX_FINITE {
        return bits;
    }
    let moved = (magnitude + draw(sequence, 0, 6))
        .saturating_sub(3)
        .min(MAX_FINITE);
    (bits & SIGN) | moved
}

/// A pattern 50 to 60 binades below `bits`, of either sign.
fn smaller(sequence: &mut Sequence, bits: u64) -> u64 {
    let field = ((bits >> 52) & 0x7ff).min(2046);
    let gap = draw(sequence, 50, 60);
    sign(sequence) | field.saturating_sub(gap) << 52 | fraction(sequence)
}

/// The operands of one case of `operation`: independent patterns, or
/// operands built to cancel, to differ widely in magnitude, to round a
/// tie, to underflow, or to approach the overflow threshold.
fn operands(sequence: &mut Sequence, operation: Operation) -> [u64; 3] {
    let mut x = [pattern(sequence), pattern(sequence), pattern(sequence)];
    if operation == Operation::Sqrt && sequence.next_in(0, 3) != 0 {
        // Mostly nonnegative operands, so that few square roots are NaN.
        x[0] &= !SIGN;
    }
    let negative = sequence.next_in(0, 1) == 1;
    match (sequence.next_in(0, 5), operation) {
        (1, Operation::Add) => x[1] = nearby(sequence, x[0] ^ SIGN),
        (1, Operation::Sub | Operation::Div) => x[1] = nearby(sequence, x[0]),
        (1, Operation::Fma) => {
            let product = rounded(&exact_mul(x[0], x[1]), Mode::Nearest);
            x[2] = nearby(sequence, product ^ SIGN);
        }
        (2, Operation::Add | Operation::Sub | Operation::Mul | Operation::Div) => {
            x[1] = smaller(sequence, x[0]);
        }
        (2, Operation::Fma) => {
            let product = rounded(&exact_mul(x[0], x[1]), Mode::Nearest);
            x[2] = smaller(sequence, product);
        }
        (3, Operation::Add) => (x[0], x[1], _) = tie(sequence),
        (3, Operation::Sub) => {
            let (a, b, _) = tie(sequence);
            x = [a, b ^ SIGN, 0];
        }
        (3, Operation::Mul) => (x[0], x[1], _) = product_tie(sequence),
        (3, Operation::Fma) => {
            let (a, b, _) = tie(sequence);
            x = [a, ONE, b];
        }
        (4, Operation::Mul | Operation::Fma) => {
            // An exact product below 2^-969.
            let exponent = sequence.next_in(-700, -270);
            let target = sequence.next_in(-1100, -969);
            let other = sequence.next_in(0, 1) == 1;
            x[0] = normal(sequence, exponent, negative);
            x[1] = normal(sequence, target - exponent, other);
            x[2] = small(sequence, 60);
        }
        (4, Operation::Add | Operation::Sub) => {
            x[0] = small(sequence, 2);
            x[1] = small(sequence, 2);
        }
        (4, Operation::Div) => {
            let exponent = sequence.next_in(960, 1023);
            x[0] = small(sequence, 60);
            x[1] = normal(sequence, exponent, negative);
        }
        (4, Operation::Sqrt) => x[0] = fraction(sequence),
        (5, Operation::Add | Operation::Sub) => {
            // Same signs for a sum, opposite signs for a difference.
            let other = if operation == Operation::Add {
                negative
            } else {
                !negative
            };
            let (first, second) = (sequence.next_in(1021, 1023), sequence.next_in(1021, 1023));
            x[0] = normal(sequence, first, negative);
            x[1] = normal(sequence, second, other);
        }
        (5, Operation::Mul | Operation::Fma) => {
            let exponent = sequence.next_in(400, 623);
            let target = sequence.next_in(1022, 1024);
            x[0] = normal(sequence, exponent, negative);
            x[1] = normal(sequence, target - exponent, false);
        }
        (5, Operation::Div) => {
            let exponent = sequence.next_in(2, 1023);
            let target = sequence.next_in(1022, 1024);
            x[0] = normal(sequence, exponent, negative);
            x[1] = normal(sequence, exponent - target, false);
        }
        (5, Operation::Sqrt) => x[0] = draw(sequence, 2040, 2046) << 52 | fraction(sequence),
        _ => {}
    }
    x
}

/// Checks `function`, an implementation of `operation`, against the
/// fixtures.
fn check_fixtures(
    operation: Operation,
    function: impl Fn(&[Binary64]) -> Binary64,
) -> Result<(), String> {
    for &(row, operands, expected) in FIXTURES {
        if row != operation {
            continue;
        }
        let inputs: Vec<Binary64> = operands.iter().map(|&bits| datum(bits)).collect();
        let actual = function(&inputs).to_bits();
        if !same(expected, actual) {
            return Err(format!(
                "{operation:?}{} = {actual:016x}, expected {expected:016x}",
                show(operands)
            ));
        }
    }
    Ok(())
}

/// Checks `add` on generated ties, which go to the even neighbour.
fn check_ties(
    add: impl Fn(Binary64, Binary64) -> Binary64,
    seed: u64,
    count: usize,
) -> Result<(), String> {
    let mut sequence = Sequence::new(seed);
    for _ in 0..count {
        let (a, b, expected) = tie(&mut sequence);
        let actual = add(datum(a), datum(b)).to_bits();
        if actual != expected {
            return Err(format!(
                "Add{} = {actual:016x}, expected {expected:016x}",
                show(&[a, b])
            ));
        }
    }
    Ok(())
}

/// Checks `add` on exact zero sums: two zeros of the same sign keep it, and
/// every other exact zero sum, `x + (-x)` included, is +0.
fn check_zero_sums(
    add: impl Fn(Binary64, Binary64) -> Binary64,
    seed: u64,
    count: usize,
) -> Result<(), String> {
    let mut cases = vec![
        (0, 0, 0),
        (0, NEGATIVE_ZERO, 0),
        (NEGATIVE_ZERO, 0, 0),
        (NEGATIVE_ZERO, NEGATIVE_ZERO, NEGATIVE_ZERO),
    ];
    let mut sequence = Sequence::new(seed);
    for _ in 0..count {
        let a = pattern(&mut sequence);
        if a & !SIGN < INFINITY {
            cases.push((a, a ^ SIGN, 0));
        }
    }
    for (a, b, expected) in cases {
        let actual = add(datum(a), datum(b)).to_bits();
        if actual != expected {
            return Err(format!(
                "Add{} = {actual:016x}, expected {expected:016x}",
                show(&[a, b])
            ));
        }
    }
    Ok(())
}

/// The special patterns with both signs; every second one for `reduced`.
fn signed_special(reduced: bool) -> Vec<u64> {
    let step = if reduced { 2 } else { 1 };
    SPECIAL
        .iter()
        .step_by(step)
        .flat_map(|&bits| [bits, bits | SIGN])
        .collect()
}

/// Checks `function`, an implementation of `operation`, against the oracle on
/// every combination of signed special patterns.
fn check_special(
    operation: Operation,
    function: impl Fn(&[Binary64]) -> Binary64,
) -> Result<(), String> {
    let full = signed_special(false);
    let reduced = signed_special(true);
    let mut cases: Vec<Vec<u64>> = Vec::new();
    match arity(operation) {
        1 => cases.extend(full.iter().map(|&a| vec![a])),
        2 => {
            for &a in &full {
                cases.extend(full.iter().map(|&b| vec![a, b]));
            }
        }
        _ => {
            for &a in &reduced {
                for &b in &reduced {
                    cases.extend(reduced.iter().map(|&c| vec![a, b, c]));
                }
            }
        }
    }
    for operands in cases {
        let expected = rounded(&exact(operation, &operands), Mode::Nearest);
        let inputs: Vec<Binary64> = operands.iter().map(|&bits| datum(bits)).collect();
        let actual = function(&inputs).to_bits();
        if !same(expected, actual) {
            return Err(format!(
                "{operation:?}{} = {actual:016x}, expected {expected:016x}",
                show(&operands)
            ));
        }
    }
    Ok(())
}

/// The operation `add` with ties rounded to odd, built from the oracle.
fn add_ties_to_odd(a: Binary64, b: Binary64) -> Binary64 {
    let exact = exact_add(a.to_bits(), b.to_bits());
    Binary64::from_bits(rounded(&exact, Mode::NearestTiesToOdd))
}

/// The operation `add` with a sum of two zeros that is -0 unless both are
/// +0, built from the oracle.
fn add_with_negative_zero_sums(a: Binary64, b: Binary64) -> Binary64 {
    if is_zero(a) && is_zero(b) {
        let negative = sign_bit(a) || sign_bit(b);
        return Binary64::from_bits(if negative { NEGATIVE_ZERO } else { 0 });
    }
    Binary64::from_bits(rounded(&exact_add(a.to_bits(), b.to_bits()), Mode::Nearest))
}

/// The operation `mul` with `inf * 0` giving an infinity, built from the
/// oracle.
fn mul_with_infinite_zero_products(a: Binary64, b: Binary64) -> Binary64 {
    if (is_infinite(a) && is_zero(b)) || (is_zero(a) && is_infinite(b)) {
        let negative = sign_bit(a) != sign_bit(b);
        return Binary64::from_bits(if negative {
            NEGATIVE_INFINITY
        } else {
            INFINITY
        });
    }
    Binary64::from_bits(rounded(&exact_mul(a.to_bits(), b.to_bits()), Mode::Nearest))
}

/// The numerical order of two patterns in the extended reals, none when
/// either is NaN; the zeros are equal.
fn order(a: u64, b: u64) -> Option<Ordering> {
    let rank = |bits: u64| match decode(bits) {
        Datum::Nan => None,
        Datum::Infinite { negative } => Some((if negative { -1 } else { 1 }, Rational::zero())),
        Datum::Zero { .. } => Some((0, Rational::zero())),
        Datum::Finite(value) => Some((0, value)),
    };
    Some(rank(a)?.cmp(&rank(b)?))
}

/// A pair of patterns for comparisons: independent, equal, negated, or one
/// pattern apart.
fn comparison_pair(sequence: &mut Sequence) -> (u64, u64) {
    let a = pattern(sequence);
    let b = match sequence.next_in(0, 4) {
        0 => a,
        1 => a ^ SIGN,
        2 => a.wrapping_add(1),
        3 => a.wrapping_sub(1),
        _ => pattern(sequence),
    };
    (a, b)
}

/// An error-free transformation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Transformation {
    TwoSum,
    TwoProduct,
}

/// Fixed cases of the error-free transformations: the transformation, its
/// operands and the patterns of the pair it returns, all derived by hand. A
/// NaN component is written `NAN` and compared by class only.
#[rustfmt::skip]
const PAIR_FIXTURES: &[(Transformation, [u64; 2], [u64; 2])] = &[
    // 1 + 2^-53 is a tie that goes to the even 1; the error is the addend.
    (Transformation::TwoSum, [ONE, 0x3ca0_0000_0000_0000], [ONE, 0x3ca0_0000_0000_0000]),
    // (1 + 2^-52) + 2^-53 is a tie that goes up to 1 + 2^-51; the error is
    // -2^-53.
    (Transformation::TwoSum, [0x3ff0_0000_0000_0001, 0x3ca0_0000_0000_0000], [0x3ff0_0000_0000_0002, 0xbca0_0000_0000_0000]),
    // 1 + 3 * 2^-54 rounds up to 1 + 2^-52, with the error -2^-54.
    (Transformation::TwoSum, [ONE, 0x3ca8_0000_0000_0000], [0x3ff0_0000_0000_0001, 0xbc90_0000_0000_0000]),
    // 0.1 + 0.2 rounds up to 0x3fd3333333333334, with the error -2^-55.
    (Transformation::TwoSum, [0x3fb9_9999_9999_999a, 0x3fc9_9999_9999_999a], [0x3fd3_3333_3333_3334, 0xbc80_0000_0000_0000]),
    // 2^53 + 1 is a tie that goes to the even 2^53, with the error 1;
    // (2^53 + 2) + 1 one that goes up to 2^53 + 4, with the error -1.
    (Transformation::TwoSum, [0x4340_0000_0000_0000, ONE], [0x4340_0000_0000_0000, ONE]),
    (Transformation::TwoSum, [0x4340_0000_0000_0001, ONE], [0x4340_0000_0000_0002, 0xbff0_0000_0000_0000]),
    // A gap of 1074 binades: the error is the whole subnormal addend, in
    // either order of the operands.
    (Transformation::TwoSum, [ONE, MIN_SUBNORMAL], [ONE, MIN_SUBNORMAL]),
    (Transformation::TwoSum, [MIN_SUBNORMAL, 0xbff0_0000_0000_0000], [0xbff0_0000_0000_0000, MIN_SUBNORMAL]),
    // Representable sums have the error +0: two zeros of either sign,
    // x + (-x), subnormal sums and a difference across the normal boundary.
    (Transformation::TwoSum, [NEGATIVE_ZERO, NEGATIVE_ZERO], [NEGATIVE_ZERO, 0]),
    (Transformation::TwoSum, [0, NEGATIVE_ZERO], [0, 0]),
    (Transformation::TwoSum, [ONE, 0xbff0_0000_0000_0000], [0, 0]),
    (Transformation::TwoSum, [MAX_FINITE, 0xffef_ffff_ffff_ffff], [0, 0]),
    (Transformation::TwoSum, [MIN_SUBNORMAL, MIN_SUBNORMAL], [0x0000_0000_0000_0002, 0]),
    (Transformation::TwoSum, [MIN_NORMAL, 0x8000_0000_0000_0001], [MAX_SUBNORMAL, 0]),
    // Just below the overflow threshold the sum is the largest finite value
    // and the error is exact.
    (Transformation::TwoSum, [MAX_FINITE, 0x7c80_0000_0000_0000], [MAX_FINITE, 0x7c80_0000_0000_0000]),
    // At the threshold the sum overflows: s - a is an infinity, s - b' is
    // inf - inf, and the error is NaN.
    (Transformation::TwoSum, [MAX_FINITE, HALF_ULP_OF_MAX], [INFINITY, NAN]),
    // (-3 * 2^970) + maxFinite is a tie that goes to the even
    // maxFinite - 2^971, so s is finite, but s - a = maxFinite + 2^970 is the
    // threshold and rounds to +inf, and the error is NaN. The order that the
    // contract excludes, a' = s - b first, would give the exact -2^970.
    (Transformation::TwoSum, [0xfca8_0000_0000_0000, MAX_FINITE], [0x7fef_ffff_ffff_fffe, NAN]),
    (Transformation::TwoSum, [0xffef_ffff_ffff_ffff, 0xfc90_0000_0000_0000], [NEGATIVE_INFINITY, NAN]),
    // An infinite operand gives the error NaN, opposite infinities and NaN
    // give NaN for both components.
    (Transformation::TwoSum, [INFINITY, ONE], [INFINITY, NAN]),
    (Transformation::TwoSum, [INFINITY, NEGATIVE_INFINITY], [NAN, NAN]),
    (Transformation::TwoSum, [ONE, NAN], [NAN, NAN]),
    // (1 + 2^-52)^2 = 1 + 2^-51 + 2^-104: the error is 2^-104.
    (Transformation::TwoProduct, [0x3ff0_0000_0000_0001, 0x3ff0_0000_0000_0001], [0x3ff0_0000_0000_0002, 0x3970_0000_0000_0000]),
    // 3 * (1 + 2^-52) = 3 + 1.5 ulp is a tie that goes to the even 3 + 2^-50,
    // with the error -2^-52; with a negative factor both signs flip.
    (Transformation::TwoProduct, [0x4008_0000_0000_0000, 0x3ff0_0000_0000_0001], [0x4008_0000_0000_0002, 0xbcb0_0000_0000_0000]),
    (Transformation::TwoProduct, [0xc008_0000_0000_0000, 0x3ff0_0000_0000_0001], [0xc008_0000_0000_0002, 0x3cb0_0000_0000_0000]),
    // 0.1 * 0.1 rounds up to 0x3f847ae147ae147c.
    (Transformation::TwoProduct, [0x3fb9_9999_9999_999a, 0x3fb9_9999_9999_999a], [0x3f84_7ae1_47ae_147c, 0xbc2e_b851_eb85_1eb8]),
    // The largest finite value times 1 - 2^-53 is (2^53 - 2 + 2^-53) * 2^971,
    // which rounds to 2^1024 - 2^972 with the error 2^918.
    (Transformation::TwoProduct, [MAX_FINITE, 0x3fef_ffff_ffff_ffff], [0x7fef_ffff_ffff_fffe, 0x7950_0000_0000_0000]),
    // Representable products have a zero error, +0 here, also for a zero
    // product of either sign.
    (Transformation::TwoProduct, [ONE, ONE], [ONE, 0]),
    (Transformation::TwoProduct, [NEGATIVE_ZERO, ONE], [NEGATIVE_ZERO, 0]),
    (Transformation::TwoProduct, [ONE, NEGATIVE_ZERO], [NEGATIVE_ZERO, 0]),
    // Below 2^-969 the error may not be representable: (2^-500 (1 + 2^-52))^2
    // = 2^-1000 (1 + 2^-51 + 2^-104) has the error 2^-1104, which rounds to
    // +0.
    (Transformation::TwoProduct, [0x20b0_0000_0000_0001, 0x20b0_0000_0000_0001], [0x0170_0000_0000_0002, 0]),
    // (1 - 2^-53) * 2^-1074 rounds to 2^-1074; its error -2^-1127 rounds to
    // -0.
    (Transformation::TwoProduct, [0x3fef_ffff_ffff_ffff, MIN_SUBNORMAL], [MIN_SUBNORMAL, NEGATIVE_ZERO]),
    // 2^-537 * 1.5 * 2^-538 = 0.75 * 2^-1074 rounds up to 2^-1074; its error
    // -2^-1076 rounds to -0.
    (Transformation::TwoProduct, [0x1e60_0000_0000_0000, 0x1e58_0000_0000_0000], [MIN_SUBNORMAL, NEGATIVE_ZERO]),
    // 2^-537 * 2^-538 = 2^-1075 is a tie that goes to +0, and the error is
    // the same tie.
    (Transformation::TwoProduct, [0x1e60_0000_0000_0000, 0x1e50_0000_0000_0000], [0, 0]),
    // An overflowing product of finite operands has the error of the opposite
    // infinity.
    (Transformation::TwoProduct, [MAX_FINITE, 0x4000_0000_0000_0000], [INFINITY, NEGATIVE_INFINITY]),
    // An infinite operand gives the error NaN, inf * 0 and NaN give NaN for
    // both components.
    (Transformation::TwoProduct, [0xbff0_0000_0000_0000, INFINITY], [NEGATIVE_INFINITY, NAN]),
    (Transformation::TwoProduct, [INFINITY, 0], [NAN, NAN]),
    (Transformation::TwoProduct, [NAN, ONE], [NAN, NAN]),
];

/// The rounding to nearest of `exact`.
fn nearest(exact: &Exact) -> u64 {
    rounded(exact, Mode::Nearest)
}

/// The value of a finite datum, zero for both zeros; none for an infinity or
/// NaN.
fn value(bits: u64) -> Option<Rational> {
    match decode(bits) {
        Datum::Zero { .. } => Some(Rational::zero()),
        Datum::Finite(value) => Some(value),
        Datum::Nan | Datum::Infinite { .. } => None,
    }
}

/// Whether two pairs of patterns are the same data, a NaN being compared by
/// class only.
fn same_pair(expected: (u64, u64), actual: (u64, u64)) -> bool {
    same(expected.0, actual.0) && same(expected.1, actual.1)
}

/// The patterns of a pair of data.
fn bits_of(pair: (Binary64, Binary64)) -> (u64, u64) {
    (pair.0.to_bits(), pair.1.to_bits())
}

/// The error term of TwoSum composed from the oracle, RN(RN(a - a') + RN(b -
/// b')).
fn composed_error(a: u64, b: u64, a_virtual: u64, b_virtual: u64) -> u64 {
    let a_part = nearest(&exact_sub(a, a_virtual));
    let b_part = nearest(&exact_sub(b, b_virtual));
    nearest(&exact_add(a_part, b_part))
}

/// TwoSum composed from the oracle: the six roundings to nearest of the
/// contract, in its order, each on the patterns of the previous ones. A NaN
/// intermediate is the oracle's NaN pattern, which every exact model treats
/// as NaN whatever its bits, so non-finite intermediates are compared by
/// class.
fn composed_two_sum(a: u64, b: u64) -> (u64, u64) {
    let sum = nearest(&exact_add(a, b));
    let b_virtual = nearest(&exact_sub(sum, a));
    let a_virtual = nearest(&exact_sub(sum, b_virtual));
    (sum, composed_error(a, b, a_virtual, b_virtual))
}

/// TwoProduct composed from the oracle: the rounded product and the rounding
/// of the exact fused multiply-add with its negation.
fn composed_two_product(a: u64, b: u64) -> (u64, u64) {
    let product = nearest(&exact_mul(a, b));
    (product, nearest(&exact_fma(a, b, product ^ SIGN)))
}

/// The pair of `transformation` on `a` and `b`, composed from the oracle.
fn composed(transformation: Transformation, a: u64, b: u64) -> (u64, u64) {
    match transformation {
        Transformation::TwoSum => composed_two_sum(a, b),
        Transformation::TwoProduct => composed_two_product(a, b),
    }
}

/// `transformation` of the binary64 path.
fn transform(transformation: Transformation, a: Binary64, b: Binary64) -> (Binary64, Binary64) {
    match transformation {
        Transformation::TwoSum => two_sum(a, b),
        Transformation::TwoProduct => two_product(a, b),
    }
}

/// Checks `function`, an implementation of `transformation`, against the pair
/// fixtures.
fn check_pair_fixtures(
    transformation: Transformation,
    function: impl Fn(Binary64, Binary64) -> (Binary64, Binary64),
) -> Result<(), String> {
    for &(row, [a, b], [s, e]) in PAIR_FIXTURES {
        if row != transformation {
            continue;
        }
        let actual = bits_of(function(datum(a), datum(b)));
        if !same_pair((s, e), actual) {
            return Err(format!(
                "{transformation:?}{} = {}, expected {}",
                show(&[a, b]),
                show(&[actual.0, actual.1]),
                show(&[s, e])
            ));
        }
    }
    Ok(())
}

/// Checks `two_sum`, an implementation of TwoSum, on `count` generated pairs:
/// the first component is the rounded sum; when both components are finite,
/// they add up to the exact sum; and when the exact sum is representable, the
/// second component is +0, also for two zeros.
fn check_two_sum(
    two_sum: impl Fn(Binary64, Binary64) -> (Binary64, Binary64),
    seed: u64,
    count: usize,
) -> Result<(), String> {
    let mut sequence = Sequence::new(seed);
    for _ in 0..count {
        let [a, b, _] = operands(&mut sequence, Operation::Add);
        let (sum, error) = bits_of(two_sum(datum(a), datum(b)));
        let failure = |what: String| {
            Err(format!(
                "TwoSum{} = {}: {what}",
                show(&[a, b]),
                show(&[sum, error])
            ))
        };
        let rounded_sum = nearest(&exact_add(a, b));
        if !same(rounded_sum, sum) {
            return failure(format!("the rounded sum is {rounded_sum:016x}"));
        }
        if let (Some(x), Some(y), Some(s), Some(e)) = (value(a), value(b), value(sum), value(error))
        {
            let exact = x + y;
            if s.clone() + e != exact {
                return failure("the components do not add up to the exact sum".into());
            }
            if s == exact && error != 0 {
                return failure("the sum is representable and the error is not +0".into());
            }
        }
    }
    Ok(())
}

/// Checks `two_product`, an implementation of TwoProduct, on `count`
/// generated pairs: the first component is the rounded product; when it is
/// finite, the second is a zero if the product is representable and otherwise
/// the rounding to nearest of the exact error `a * b - s`, with its sign; and
/// when the product has a magnitude of at least 2^-969, that error is exact.
fn check_two_product(
    two_product: impl Fn(Binary64, Binary64) -> (Binary64, Binary64),
    seed: u64,
    count: usize,
) -> Result<(), String> {
    let mut sequence = Sequence::new(seed);
    for _ in 0..count {
        let [a, b, _] = operands(&mut sequence, Operation::Mul);
        let (product, error) = bits_of(two_product(datum(a), datum(b)));
        let failure = |what: String| {
            Err(format!(
                "TwoProduct{} = {}: {what}",
                show(&[a, b]),
                show(&[product, error])
            ))
        };
        let rounded_product = nearest(&exact_mul(a, b));
        if !same(rounded_product, product) {
            return failure(format!("the rounded product is {rounded_product:016x}"));
        }
        if let (Some(x), Some(y), Some(s)) = (value(a), value(b), value(product)) {
            let exact = x * y;
            let residual = exact.clone() - s;
            if residual.is_zero() {
                if error & !SIGN != 0 {
                    return failure(
                        "the product is representable and the error is not a zero".into(),
                    );
                }
            } else {
                let expected = round(&residual, Mode::Nearest);
                if error != expected {
                    return failure(format!("the rounded error is {expected:016x}"));
                }
                if exact.abs() >= power_of_two(-969) && value(error) != Some(residual) {
                    return failure(
                        "the product is at least 2^-969 and the error is not exact".into(),
                    );
                }
            }
        }
    }
    Ok(())
}

/// TwoSum with b' formed from s - b instead of s - a, built from the oracle.
fn two_sum_with_the_wrong_operand(a: Binary64, b: Binary64) -> (Binary64, Binary64) {
    let (a, b) = (a.to_bits(), b.to_bits());
    let sum = nearest(&exact_add(a, b));
    let b_virtual = nearest(&exact_sub(sum, b));
    let a_virtual = nearest(&exact_sub(sum, b_virtual));
    let error = composed_error(a, b, a_virtual, b_virtual);
    (Binary64::from_bits(sum), Binary64::from_bits(error))
}

/// TwoProduct with the fused multiply-add replaced by a product and a sum,
/// RN(RN(a * b) - s), built from the oracle.
fn two_product_with_a_split_fma(a: Binary64, b: Binary64) -> (Binary64, Binary64) {
    let product = nearest(&exact_mul(a.to_bits(), b.to_bits()));
    let error = nearest(&exact_add(product, product ^ SIGN));
    (Binary64::from_bits(product), Binary64::from_bits(error))
}

/// TwoProduct with the product added instead of its negation, fma(a, b, s),
/// built from the oracle.
fn two_product_with_an_unnegated_product(a: Binary64, b: Binary64) -> (Binary64, Binary64) {
    let product = nearest(&exact_mul(a.to_bits(), b.to_bits()));
    let error = nearest(&exact_fma(a.to_bits(), b.to_bits(), product));
    (Binary64::from_bits(product), Binary64::from_bits(error))
}

mod examples {
    use super::*;

    #[test]
    fn ex1_two_sum_of_one_and_half_ulp() {
        let pair = two_sum(datum(ONE), datum(0x3ca0_0000_0000_0000));
        assert_eq!(bits_of(pair), (ONE, 0x3ca0_0000_0000_0000));
    }

    #[test]
    fn ex2_two_sum_of_negative_zeros() {
        let pair = two_sum(datum(NEGATIVE_ZERO), datum(NEGATIVE_ZERO));
        assert_eq!(bits_of(pair), (NEGATIVE_ZERO, 0));
    }

    #[test]
    fn ex3_two_product_of_one_plus_ulp() {
        let a = datum(0x3ff0_0000_0000_0001);
        let pair = two_product(a, a);
        assert_eq!(
            bits_of(pair),
            (0x3ff0_0000_0000_0002, 0x3970_0000_0000_0000)
        );
    }

    #[test]
    fn ex4_two_product_below_threshold() {
        let (a, b) = (0x3fef_ffff_ffff_ffff, MIN_SUBNORMAL);
        let (product, error) = bits_of(two_product(datum(a), datum(b)));
        assert_eq!((product, error), (MIN_SUBNORMAL, NEGATIVE_ZERO));
        let exact = value(a).zip(value(b)).map(|(x, y)| x * y);
        let recovered = value(product).zip(value(error)).map(|(s, e)| s + e);
        assert_ne!(recovered, exact, "the pair is not exact below 2^-969");
    }

    #[test]
    fn ex5_neighbours() {
        assert_eq!(next_up(datum(ONE)).to_bits(), 0x3ff0_0000_0000_0001);
        assert_eq!(
            next_up(datum(0x8000_0000_0000_0001)).to_bits(),
            NEGATIVE_ZERO
        );
        assert_eq!(next_up(datum(MAX_FINITE)).to_bits(), INFINITY);
        assert_eq!(next_up(datum(0)).to_bits(), MIN_SUBNORMAL);
        assert_eq!(next_up(datum(NEGATIVE_ZERO)).to_bits(), MIN_SUBNORMAL);
        assert_eq!(next_down(datum(0)).to_bits(), 0x8000_0000_0000_0001);
        assert_eq!(
            next_down(datum(NEGATIVE_INFINITY)).to_bits(),
            NEGATIVE_INFINITY
        );
        assert!(is_nan(next_up(datum(NAN))));
    }

    #[test]
    fn ex6_comparisons() {
        let (plus_zero, minus_zero) = (datum(0), datum(NEGATIVE_ZERO));
        assert!(equal(minus_zero, plus_zero));
        assert!(!less(minus_zero, plus_zero));
        assert!(less_or_equal(plus_zero, minus_zero));
        assert!(!identical(minus_zero, plus_zero));
        let (minus_two, minus_one) = (datum(0xc000_0000_0000_0000), datum(0xbff0_0000_0000_0000));
        assert!(less(minus_two, minus_one));
        let (nan, one) = (datum(NAN), datum(ONE));
        assert!(!less(nan, one) && !less(one, nan));
        assert!(!less_or_equal(nan, nan) && !equal(nan, nan));
        assert!(identical(nan, datum(0xfff8_0000_0000_0001)));
    }
}

mod boundaries {
    use super::*;

    #[test]
    fn fixtures_agree_with_the_oracle() {
        for &(operation, operands, expected) in FIXTURES {
            let oracle = rounded(&exact(operation, operands), Mode::Nearest);
            assert!(
                same(expected, oracle),
                "{operation:?}{}: fixture {expected:016x}, oracle {oracle:016x}",
                show(operands)
            );
        }
    }

    #[test]
    fn fixtures_agree_with_the_primitives() {
        for operation in [
            Operation::Add,
            Operation::Sub,
            Operation::Mul,
            Operation::Div,
            Operation::Sqrt,
            Operation::Fma,
        ] {
            assert_eq!(
                check_fixtures(operation, |operands| apply(operation, operands)),
                Ok(())
            );
        }
    }

    #[test]
    fn special_values_agree_with_the_oracle() {
        for operation in [
            Operation::Add,
            Operation::Sub,
            Operation::Mul,
            Operation::Div,
            Operation::Sqrt,
            Operation::Fma,
        ] {
            assert_eq!(
                check_special(operation, |operands| apply(operation, operands)),
                Ok(())
            );
        }
    }

    #[test]
    fn fixtures_cover_the_contract_list() {
        let field = |bits: u64| (bits >> 52) & 0x7ff;
        let finite = |bits: u64| bits & !SIGN < INFINITY;
        let nonzero_finite = |bits: u64| finite(bits) && bits & !SIGN != 0;
        let is_tie = |operation: Operation, operands: &[u64]| {
            let exact = exact(operation, operands);
            rounded(&exact, Mode::Nearest) != rounded(&exact, Mode::NearestTiesToOdd)
        };
        let below_threshold = |operation: Operation, operands: &[u64]| {
            let product = match operation {
                Operation::Mul | Operation::Fma => exact_mul(operands[0], operands[1]),
                _ => return false,
            };
            match product {
                Exact::Value(value) => value.abs() < power_of_two(-969),
                _ => false,
            }
        };
        type Row<'a> = (Operation, &'a [u64], u64);
        type Covers<'a> = &'a dyn Fn(Row<'_>) -> bool;
        let items: [(&str, Covers<'_>); 16] = [
            ("+0", &|(_, x, _)| x.contains(&0)),
            ("-0", &|(_, x, _)| x.contains(&NEGATIVE_ZERO)),
            ("smallest subnormal", &|(_, x, _)| {
                x.contains(&MIN_SUBNORMAL)
            }),
            ("largest subnormal", &|(_, x, r)| {
                x.contains(&MAX_SUBNORMAL) || r == MAX_SUBNORMAL
            }),
            ("subnormal/normal boundary", &|(_, x, r)| {
                x.contains(&MIN_NORMAL) || r == MIN_NORMAL
            }),
            ("largest finite", &|(_, x, _)| x.contains(&MAX_FINITE)),
            ("overflow threshold", &|(_, x, r)| {
                x.contains(&MAX_FINITE) && x.contains(&0x7c90_0000_0000_0000) && r == INFINITY
            }),
            ("below the threshold", &|(_, x, r)| {
                x.contains(&MAX_FINITE) && r == MAX_FINITE
            }),
            ("tie to even", &|(o, x, _)| is_tie(o, x)),
            ("cancellation", &|(o, x, r)| {
                matches!(o, Operation::Add | Operation::Sub)
                    && x.iter().all(|&bits| nonzero_finite(bits))
                    && nonzero_finite(r)
                    && x.iter().all(|&bits| field(r) + 50 < field(bits))
            }),
            ("magnitude gap", &|(o, x, _)| {
                matches!(o, Operation::Add | Operation::Sub)
                    && field(x[0]).abs_diff(field(x[1])) > 53
            }),
            ("product below 2^-969", &|(o, x, _)| below_threshold(o, x)),
            ("residual rounding to -0", &|(o, x, r)| {
                o == Operation::Fma
                    && r == NEGATIVE_ZERO
                    && x.iter().all(|&bits| nonzero_finite(bits))
            }),
            ("NaN propagation", &|(_, x, r)| {
                x.iter().any(|&bits| is_nan_pattern(bits)) && r == NAN
            }),
            ("invalid operation", &|(_, x, r)| {
                x.iter().all(|&bits| !is_nan_pattern(bits)) && r == NAN
            }),
            ("infinity propagation", &|(_, x, r)| {
                x.iter().any(|&bits| bits & !SIGN == INFINITY) && r & !SIGN == INFINITY
            }),
        ];
        for (item, covers) in items {
            assert!(
                FIXTURES.iter().any(|&row| covers(row)),
                "no fixture covers {item}"
            );
        }
    }

    #[test]
    fn the_oracle_decodes_hand_values() {
        let value = |bits| match decode(bits) {
            Datum::Finite(value) => value,
            other => panic!("{bits:016x} decodes to {other:?}"),
        };
        assert_eq!(value(ONE), Rational::from_integer(1.into()));
        assert_eq!(value(MIN_SUBNORMAL), power_of_two(-1074));
        assert_eq!(value(MIN_NORMAL), power_of_two(-1022));
        assert_eq!(
            value(MAX_FINITE),
            (power_of_two(53) - power_of_two(0)) * power_of_two(971)
        );
        assert_eq!(value(0xbff0_0000_0000_0000), -power_of_two(0));
        assert_eq!(
            value(0x3fb9_9999_9999_999a),
            Rational::new(
                3_602_879_701_896_397_u64.into(),
                power_of_two(55).to_integer()
            )
        );
        assert_eq!(decode(NEGATIVE_ZERO), Datum::Zero { negative: true });
        assert_eq!(
            decode(NEGATIVE_INFINITY),
            Datum::Infinite { negative: true }
        );
        assert_eq!(decode(0xfff8_0000_0000_0001), Datum::Nan);
    }

    #[test]
    fn the_oracle_rounds_hand_values() {
        let tenth = Rational::new(1.into(), 10.into());
        let threshold = (power_of_two(53) - power_of_two(-1)) * power_of_two(971);
        let one = power_of_two(0);
        let cases = [
            // value, nearest, down, up, nearest with ties to odd
            (
                one.clone() + power_of_two(-53),
                ONE,
                ONE,
                0x3ff0_0000_0000_0001,
                0x3ff0_0000_0000_0001,
            ),
            (
                power_of_two(53) + one.clone(),
                0x4340_0000_0000_0000,
                0x4340_0000_0000_0000,
                0x4340_0000_0000_0001,
                0x4340_0000_0000_0001,
            ),
            (
                tenth.clone(),
                0x3fb9_9999_9999_999a,
                0x3fb9_9999_9999_9999,
                0x3fb9_9999_9999_999a,
                0x3fb9_9999_9999_999a,
            ),
            (
                -tenth,
                0xbfb9_9999_9999_999a,
                0xbfb9_9999_9999_999a,
                0xbfb9_9999_9999_9999,
                0xbfb9_9999_9999_999a,
            ),
            (power_of_two(1024), INFINITY, MAX_FINITE, INFINITY, INFINITY),
            (
                -power_of_two(1024),
                NEGATIVE_INFINITY,
                NEGATIVE_INFINITY,
                MAX_FINITE | SIGN,
                NEGATIVE_INFINITY,
            ),
            (
                threshold.clone(),
                INFINITY,
                MAX_FINITE,
                INFINITY,
                MAX_FINITE,
            ),
            (
                threshold - power_of_two(900),
                MAX_FINITE,
                MAX_FINITE,
                INFINITY,
                MAX_FINITE,
            ),
            (power_of_two(-1075), 0, 0, MIN_SUBNORMAL, MIN_SUBNORMAL),
            (
                -power_of_two(-1075),
                NEGATIVE_ZERO,
                MIN_SUBNORMAL | SIGN,
                NEGATIVE_ZERO,
                MIN_SUBNORMAL | SIGN,
            ),
            (
                power_of_two(-1074) + power_of_two(-1075),
                0x0000_0000_0000_0002,
                MIN_SUBNORMAL,
                0x0000_0000_0000_0002,
                MIN_SUBNORMAL,
            ),
            (
                power_of_two(-1022) - power_of_two(-1075),
                MIN_NORMAL,
                MAX_SUBNORMAL,
                MIN_NORMAL,
                MAX_SUBNORMAL,
            ),
        ];
        for (value, nearest, down, up, odd) in cases {
            for (mode, expected) in [
                (Mode::Nearest, nearest),
                (Mode::Down, down),
                (Mode::Up, up),
                (Mode::NearestTiesToOdd, odd),
            ] {
                let actual = round(&value, mode);
                assert_eq!(
                    actual, expected,
                    "{value} in {mode:?}: {actual:016x}, expected {expected:016x}"
                );
            }
        }
        let root = exact_sqrt(0x4000_0000_0000_0000);
        assert_eq!(rounded(&root, Mode::Nearest), 0x3ff6_a09e_667f_3bcd);
        assert_eq!(rounded(&root, Mode::Down), 0x3ff6_a09e_667f_3bcc);
        assert_eq!(rounded(&root, Mode::Up), 0x3ff6_a09e_667f_3bcd);
        assert!(
            matches!(exact_sqrt(0x4010_0000_0000_0000), Exact::Value(value) if value == power_of_two(1))
        );
    }

    #[test]
    fn the_debug_form_shows_sixteen_hex_digits() {
        assert_eq!(format!("{:?}", Binary64::from_bits(1)), "0000000000000001");
        assert_eq!(
            format!("{:?}", datum(NEGATIVE_INFINITY)),
            "fff0000000000000"
        );
    }

    #[test]
    fn a_product_and_a_sum_are_not_contracted() {
        let (a, c) = (datum(0x3ff0_0000_0000_0001), datum(0xbff0_0000_0000_0002));
        let separate = primitive::add(primitive::mul(a, a), c).to_bits();
        let product = rounded(&exact_mul(a.to_bits(), a.to_bits()), Mode::Nearest);
        let expected = rounded(&exact_add(product, c.to_bits()), Mode::Nearest);
        assert_eq!(expected, 0);
        assert_eq!(separate, expected);
        assert_eq!(primitive::fma(a, a, c).to_bits(), 0x3970_0000_0000_0000);
    }

    #[test]
    fn ties_rounded_to_odd_fail_the_tie_checks() {
        assert!(check_fixtures(Operation::Add, |x| add_ties_to_odd(x[0], x[1])).is_err());
        assert!(check_ties(add_ties_to_odd, 0xb64_0101, CASES).is_err());
        assert_eq!(
            check_fixtures(Operation::Add, |x| primitive::add(x[0], x[1])),
            Ok(())
        );
        assert_eq!(check_ties(primitive::add, 0xb64_0101, CASES), Ok(()));
    }

    #[test]
    fn negative_zero_sums_fail_the_zero_sign_checks() {
        let faulty = add_with_negative_zero_sums;
        assert!(check_fixtures(Operation::Add, |x| faulty(x[0], x[1])).is_err());
        assert!(check_zero_sums(faulty, 0xb64_0102, CASES).is_err());
        assert_eq!(check_zero_sums(primitive::add, 0xb64_0102, CASES), Ok(()));
    }

    #[test]
    fn infinite_zero_products_fail_the_special_value_checks() {
        let faulty = mul_with_infinite_zero_products;
        assert!(check_fixtures(Operation::Mul, |x| faulty(x[0], x[1])).is_err());
        assert!(check_special(Operation::Mul, |x| faulty(x[0], x[1])).is_err());
        assert_eq!(
            check_special(Operation::Mul, |x| primitive::mul(x[0], x[1])),
            Ok(())
        );
    }

    #[test]
    fn pair_fixtures_agree_with_the_oracle() {
        for &(transformation, [a, b], [s, e]) in PAIR_FIXTURES {
            let oracle = composed(transformation, a, b);
            assert!(
                same_pair((s, e), oracle),
                "{transformation:?}{}: fixture {}, oracle {}",
                show(&[a, b]),
                show(&[s, e]),
                show(&[oracle.0, oracle.1])
            );
        }
    }

    #[test]
    fn pair_fixtures_agree_with_the_transformations() {
        for transformation in [Transformation::TwoSum, Transformation::TwoProduct] {
            assert_eq!(
                check_pair_fixtures(transformation, |a, b| transform(transformation, a, b)),
                Ok(())
            );
        }
    }

    #[test]
    fn a_wrong_operand_fails_the_two_sum_checks() {
        let faulty = two_sum_with_the_wrong_operand;
        assert!(check_pair_fixtures(Transformation::TwoSum, faulty).is_err());
        assert!(check_two_sum(faulty, 0xb64_0103, CASES).is_err());
        assert_eq!(check_pair_fixtures(Transformation::TwoSum, two_sum), Ok(()));
        assert_eq!(check_two_sum(two_sum, 0xb64_0103, CASES), Ok(()));
    }

    #[test]
    fn a_split_fused_multiply_add_fails_the_two_product_checks() {
        let faulty = two_product_with_a_split_fma;
        assert!(check_pair_fixtures(Transformation::TwoProduct, faulty).is_err());
        assert!(check_two_product(faulty, 0xb64_0104, CASES).is_err());
        assert_eq!(
            check_pair_fixtures(Transformation::TwoProduct, two_product),
            Ok(())
        );
        assert_eq!(check_two_product(two_product, 0xb64_0104, CASES), Ok(()));
    }

    #[test]
    fn an_unnegated_product_fails_the_two_product_checks() {
        let faulty = two_product_with_an_unnegated_product;
        assert!(check_pair_fixtures(Transformation::TwoProduct, faulty).is_err());
        assert!(check_two_product(faulty, 0xb64_0105, CASES).is_err());
        assert_eq!(check_two_product(two_product, 0xb64_0105, CASES), Ok(()));
    }
}

mod properties {
    use super::*;
    use std::num::FpCategory;

    #[test]
    fn classification_agrees_with_the_fields_and_the_standard_library() {
        let mut sequence = Sequence::new(0xb64_0201);
        let generated: Vec<u64> = (0..CASES).map(|_| pattern(&mut sequence)).collect();
        for bits in signed_special(false).into_iter().chain(generated) {
            let a = datum(bits);
            let expected = match decode(bits) {
                Datum::Nan => Binary64Class::Nan,
                Datum::Infinite { .. } => Binary64Class::Infinite,
                Datum::Zero { .. } => Binary64Class::Zero,
                Datum::Finite(_) if bits & 0x7ff0_0000_0000_0000 == 0 => Binary64Class::Subnormal,
                Datum::Finite(_) => Binary64Class::Normal,
            };
            let standard = match f64::from_bits(bits).classify() {
                FpCategory::Nan => Binary64Class::Nan,
                FpCategory::Infinite => Binary64Class::Infinite,
                FpCategory::Zero => Binary64Class::Zero,
                FpCategory::Subnormal => Binary64Class::Subnormal,
                FpCategory::Normal => Binary64Class::Normal,
            };
            assert_eq!(classify(a), expected, "{bits:016x}");
            assert_eq!(standard, expected, "{bits:016x}");
            assert_eq!(is_nan(a), expected == Binary64Class::Nan, "{bits:016x}");
            assert_eq!(
                is_infinite(a),
                expected == Binary64Class::Infinite,
                "{bits:016x}"
            );
            assert_eq!(is_zero(a), expected == Binary64Class::Zero, "{bits:016x}");
            assert_eq!(
                is_finite(a),
                !matches!(expected, Binary64Class::Nan | Binary64Class::Infinite),
                "{bits:016x}"
            );
        }
    }

    #[test]
    fn sign_negation_and_absolute_value_act_on_bit_63() {
        let mut sequence = Sequence::new(0xb64_0202);
        for _ in 0..CASES {
            let bits = pattern(&mut sequence);
            let a = datum(bits);
            assert_eq!(sign_bit(a), bits >> 63 == 1, "{bits:016x}");
            assert_eq!(negate(a).to_bits(), bits ^ SIGN, "{bits:016x}");
            assert_eq!(abs(a).to_bits(), bits & !SIGN, "{bits:016x}");
            let negated = match decode(bits) {
                Datum::Nan => Datum::Nan,
                Datum::Infinite { negative } => Datum::Infinite {
                    negative: !negative,
                },
                Datum::Zero { negative } => Datum::Zero {
                    negative: !negative,
                },
                Datum::Finite(value) => Datum::Finite(-value),
            };
            assert_eq!(decode(negate(a).to_bits()), negated, "{bits:016x}");
            let absolute = match decode(bits) {
                Datum::Nan => Datum::Nan,
                Datum::Infinite { .. } => Datum::Infinite { negative: false },
                Datum::Zero { .. } => Datum::Zero { negative: false },
                Datum::Finite(value) => Datum::Finite(value.abs()),
            };
            assert_eq!(decode(abs(a).to_bits()), absolute, "{bits:016x}");
        }
    }

    /// Checks the neighbours of `bits`: for a finite datum `x` the successor
    /// is the rounding up of `x + 2^-1075` and the predecessor the rounding
    /// down of `x - 2^-1075`, since every datum is a multiple of 2^-1074.
    fn check_neighbours(bits: u64) {
        let a = datum(bits);
        let (up, down) = (next_up(a).to_bits(), next_down(a).to_bits());
        let half = power_of_two(-1075);
        let (expected_up, expected_down) = match decode(bits) {
            Datum::Nan => {
                assert!(is_nan_pattern(up) && is_nan_pattern(down), "{bits:016x}");
                return;
            }
            Datum::Infinite { negative: false } => (INFINITY, MAX_FINITE),
            Datum::Infinite { negative: true } => (MAX_FINITE | SIGN, NEGATIVE_INFINITY),
            Datum::Zero { .. } => (round(&half, Mode::Up), round(&-half, Mode::Down)),
            Datum::Finite(x) => (
                round(&(x.clone() + half.clone()), Mode::Up),
                round(&(x - half), Mode::Down),
            ),
        };
        assert_eq!(up, expected_up, "successor of {bits:016x}");
        assert_eq!(down, expected_down, "predecessor of {bits:016x}");
    }

    #[test]
    fn neighbours_round_the_adjacent_midpoints_outward() {
        for bits in signed_special(false) {
            check_neighbours(bits);
        }
        let mut sequence = Sequence::new(0xb64_0203);
        for _ in 0..CASES {
            check_neighbours(pattern(&mut sequence));
        }
    }

    #[test]
    fn comparisons_follow_the_order_of_the_extended_reals() {
        let mut sequence = Sequence::new(0xb64_0204);
        for _ in 0..CASES {
            let (a, b) = comparison_pair(&mut sequence);
            let order = order(a, b);
            let (x, y) = (datum(a), datum(b));
            let shown = show(&[a, b]);
            assert_eq!(less(x, y), order == Some(Ordering::Less), "less{shown}");
            assert_eq!(
                less_or_equal(x, y),
                matches!(order, Some(Ordering::Less | Ordering::Equal)),
                "less_or_equal{shown}"
            );
            assert_eq!(equal(x, y), order == Some(Ordering::Equal), "equal{shown}");
        }
    }

    #[test]
    fn identical_data_decode_equally() {
        let mut sequence = Sequence::new(0xb64_0205);
        for _ in 0..CASES {
            let (a, b) = comparison_pair(&mut sequence);
            assert_eq!(
                identical(datum(a), datum(b)),
                decode(a) == decode(b),
                "identical{}",
                show(&[a, b])
            );
        }
    }

    #[test]
    fn conversions_keep_the_bit_pattern() {
        let mut sequence = Sequence::new(0xb64_0206);
        for _ in 0..CASES {
            let bits = pattern(&mut sequence);
            case(format!("{bits:016x}"), || {
                let from = primitive::from_f64(black_box(f64::from_bits(bits))).to_bits();
                assert!(same(bits, from), "from_f64: {from:016x}");
                let to = primitive::to_f64(datum(bits)).to_bits();
                assert!(same(bits, to), "to_f64: {to:016x}");
            });
        }
    }

    mod arithmetic {
        use super::super::*;

        /// Cases of each generated property in the slow run: about 10 to 25
        /// seconds per operation in a debug build.
        const SLOW_CASES: usize = 131_072;

        /// Checks `count` generated cases of `operation` against the
        /// rounding to nearest of its exact result, and each difference
        /// that is not NaN against the sum with the negated operand.
        fn check_operation(operation: Operation, seed: u64, count: usize) {
            let mut sequence = Sequence::new(seed);
            for _ in 0..count {
                let operands = operands(&mut sequence, operation);
                let operands = &operands[..arity(operation)];
                let expected = rounded(&exact(operation, operands), Mode::Nearest);
                let inputs: Vec<Binary64> = operands.iter().map(|&bits| datum(bits)).collect();
                let actual = apply(operation, &inputs).to_bits();
                assert!(
                    same(expected, actual),
                    "{operation:?}{} = {actual:016x}, expected {expected:016x}",
                    show(operands)
                );
                if operation == Operation::Sub && !is_nan_pattern(actual) {
                    let sum = primitive::add(inputs[0], negate(inputs[1])).to_bits();
                    assert_eq!(sum, actual, "Add with the negation of {}", show(operands));
                }
            }
        }

        #[test]
        fn sums_round_to_nearest() {
            check_operation(Operation::Add, 0xb64_0301, CASES);
        }

        #[test]
        fn differences_round_to_nearest_and_add_the_negation() {
            check_operation(Operation::Sub, 0xb64_0302, CASES);
        }

        #[test]
        fn products_round_to_nearest() {
            check_operation(Operation::Mul, 0xb64_0303, CASES);
        }

        #[test]
        fn quotients_round_to_nearest() {
            check_operation(Operation::Div, 0xb64_0304, CASES);
        }

        #[test]
        fn square_roots_round_to_nearest() {
            check_operation(Operation::Sqrt, 0xb64_0305, CASES);
        }

        #[test]
        fn fused_multiply_adds_round_once_to_nearest() {
            check_operation(Operation::Fma, 0xb64_0306, CASES);
        }

        #[test]
        #[ignore = "slow: 131072 generated sums"]
        fn many_sums_round_to_nearest() {
            check_operation(Operation::Add, 0xb64_0311, SLOW_CASES);
        }

        #[test]
        #[ignore = "slow: 131072 generated differences"]
        fn many_differences_round_to_nearest_and_add_the_negation() {
            check_operation(Operation::Sub, 0xb64_0312, SLOW_CASES);
        }

        #[test]
        #[ignore = "slow: 131072 generated products"]
        fn many_products_round_to_nearest() {
            check_operation(Operation::Mul, 0xb64_0313, SLOW_CASES);
        }

        #[test]
        #[ignore = "slow: 131072 generated quotients"]
        fn many_quotients_round_to_nearest() {
            check_operation(Operation::Div, 0xb64_0314, SLOW_CASES);
        }

        #[test]
        #[ignore = "slow: 131072 generated square roots"]
        fn many_square_roots_round_to_nearest() {
            check_operation(Operation::Sqrt, 0xb64_0315, SLOW_CASES);
        }

        #[test]
        #[ignore = "slow: 131072 generated fused multiply-adds"]
        fn many_fused_multiply_adds_round_once_to_nearest() {
            check_operation(Operation::Fma, 0xb64_0316, SLOW_CASES);
        }

        /// Checks `count` generated pairs of `transformation` against its
        /// composition from the oracle, component by component, a NaN
        /// compared by class: the six roundings of TwoSum in the order of the
        /// contract, or the rounded product and the fused multiply-add with
        /// its negation.
        fn check_composition(transformation: Transformation, seed: u64, count: usize) {
            let operation = match transformation {
                Transformation::TwoSum => Operation::Add,
                Transformation::TwoProduct => Operation::Mul,
            };
            let mut sequence = Sequence::new(seed);
            for _ in 0..count {
                let [a, b, _] = operands(&mut sequence, operation);
                let expected = composed(transformation, a, b);
                let actual = bits_of(transform(transformation, datum(a), datum(b)));
                assert!(
                    same_pair(expected, actual),
                    "{transformation:?}{} = {}, expected {}",
                    show(&[a, b]),
                    show(&[actual.0, actual.1]),
                    show(&[expected.0, expected.1])
                );
            }
        }

        #[test]
        fn two_sums_round_the_sum_and_recover_its_error_exactly() {
            assert_eq!(check_two_sum(two_sum, 0xb64_0307, CASES), Ok(()));
        }

        #[test]
        fn two_sums_follow_the_six_roundings_in_order() {
            check_composition(Transformation::TwoSum, 0xb64_0308, CASES);
        }

        #[test]
        fn two_products_round_the_product_and_recover_its_error() {
            assert_eq!(check_two_product(two_product, 0xb64_0309, CASES), Ok(()));
        }

        #[test]
        fn two_products_follow_the_product_and_the_fused_residual() {
            check_composition(Transformation::TwoProduct, 0xb64_030a, CASES);
        }

        #[test]
        #[ignore = "slow: 131072 generated pairs of TwoSum for each check"]
        fn many_two_sums_are_exact_and_follow_the_six_roundings() {
            assert_eq!(check_two_sum(two_sum, 0xb64_0317, SLOW_CASES), Ok(()));
            check_composition(Transformation::TwoSum, 0xb64_0318, SLOW_CASES);
        }

        #[test]
        #[ignore = "slow: 131072 generated pairs of TwoProduct for each check"]
        fn many_two_products_recover_their_errors_and_follow_the_fused_residual() {
            assert_eq!(
                check_two_product(two_product, 0xb64_0319, SLOW_CASES),
                Ok(())
            );
            check_composition(Transformation::TwoProduct, 0xb64_031a, SLOW_CASES);
        }
    }
}

mod constructions {
    use super::*;

    /// The pattern of `2^exponent`, which must be representable.
    fn power(exponent: i64) -> u64 {
        if exponent >= -1022 {
            u64::try_from(exponent + 1023).expect("a normal exponent") << 52
        } else {
            1 << u64::try_from(exponent + 1074).expect("a subnormal exponent")
        }
    }

    /// The expected pattern of `2^exponent`, rounded to nearest: an infinity
    /// from 2^1024, +0 at and below the tie 2^-1075.
    fn rounded_power(exponent: i64) -> u64 {
        if exponent >= 1024 {
            INFINITY
        } else if exponent >= -1074 {
            power(exponent)
        } else {
            0
        }
    }

    /// The normal pattern of `significand * 2^exponent` for a nonzero
    /// significand below 2^53.
    fn normalized(significand: u64, exponent: i64) -> u64 {
        let width = i64::from(64 - significand.leading_zeros());
        let shifted = significand << (53 - width);
        let field = u64::try_from(exponent + width - 1 + 1023).expect("a normal exponent");
        field << 52 | (shifted - HIDDEN)
    }

    #[test]
    fn sum_ties_go_to_the_even_neighbour() {
        assert_eq!(check_ties(primitive::add, 0xb64_0401, CASES), Ok(()));
        assert_eq!(
            check_ties(|a, b| primitive::sub(a, negate(b)), 0xb64_0401, CASES),
            Ok(())
        );
    }

    #[test]
    fn product_ties_go_to_the_even_neighbour() {
        let mut sequence = Sequence::new(0xb64_0402);
        for _ in 0..CASES {
            let (a, b, expected) = product_tie(&mut sequence);
            let actual = primitive::mul(datum(a), datum(b)).to_bits();
            assert_eq!(actual, expected, "Mul{}", show(&[a, b]));
        }
    }

    #[test]
    fn differences_of_close_values_are_exact() {
        let mut sequence = Sequence::new(0xb64_0403);
        for _ in 0..CASES {
            let a =
                sign(&mut sequence) | draw(&mut sequence, 1, 2046) << 52 | fraction(&mut sequence);
            let magnitude = (a & !SIGN) + draw(&mut sequence, 0, 16);
            let b = (a & SIGN) | magnitude.saturating_sub(8).min(MAX_FINITE);
            let actual = primitive::sub(datum(a), datum(b)).to_bits();
            let expected = match (decode(a), decode(b)) {
                (Datum::Finite(x), Datum::Finite(y)) => x - y,
                other => panic!("{other:?}"),
            };
            if expected.is_zero() {
                assert_eq!(actual, 0, "Sub{}", show(&[a, b]));
            } else {
                assert_eq!(
                    decode(actual),
                    Datum::Finite(expected),
                    "Sub{}",
                    show(&[a, b])
                );
            }
            let sum = primitive::add(datum(a), datum(b ^ SIGN)).to_bits();
            assert_eq!(sum, actual, "Add{}", show(&[a, b ^ SIGN]));
        }
    }

    #[test]
    fn addends_below_a_quarter_ulp_are_absorbed() {
        let mut sequence = Sequence::new(0xb64_0404);
        for _ in 0..CASES {
            let field = draw(&mut sequence, 56, 2046);
            let a = sign(&mut sequence) | field << 52 | fraction(&mut sequence);
            let b = sign(&mut sequence)
                | draw(&mut sequence, 0, field - 55) << 52
                | fraction(&mut sequence);
            assert_eq!(
                primitive::add(datum(a), datum(b)).to_bits(),
                a,
                "Add{}",
                show(&[a, b])
            );
            assert_eq!(
                primitive::sub(datum(a), datum(b)).to_bits(),
                a,
                "Sub{}",
                show(&[a, b])
            );
        }
    }

    #[test]
    fn powers_of_two_multiply_and_divide_exactly_or_round_at_the_ends() {
        let mut sequence = Sequence::new(0xb64_0405);
        for _ in 0..CASES {
            let (i, j) = (sequence.next_in(-1074, 1023), sequence.next_in(-1074, 1023));
            let (sign_a, sign_b) = (sign(&mut sequence), sign(&mut sequence));
            let (a, b) = (sign_a | power(i), sign_b | power(j));
            let sign = sign_a ^ sign_b;
            let product = primitive::mul(datum(a), datum(b)).to_bits();
            assert_eq!(product, sign | rounded_power(i + j), "Mul{}", show(&[a, b]));
            let quotient = primitive::div(datum(a), datum(b)).to_bits();
            assert_eq!(
                quotient,
                sign | rounded_power(i - j),
                "Div{}",
                show(&[a, b])
            );
        }
    }

    #[test]
    fn square_roots_of_squares_are_exact() {
        let mut sequence = Sequence::new(0xb64_0406);
        for _ in 0..CASES {
            let m = draw(&mut sequence, 1, (1 << 26) - 1);
            let k = sequence.next_in(-480, 480);
            let square = normalized(m * m, 2 * k);
            let root = primitive::sqrt(datum(square)).to_bits();
            assert_eq!(root, normalized(m, k), "Sqrt{}", show(&[square]));
        }
    }

    /// TwoSum in the order that the contract excludes, which forms a' from
    /// s - b first, composed from the oracle.
    fn composed_two_sum_in_the_excluded_order(a: u64, b: u64) -> (u64, u64) {
        let sum = nearest(&exact_add(a, b));
        let a_virtual = nearest(&exact_sub(sum, b));
        let b_virtual = nearest(&exact_sub(sum, a_virtual));
        (sum, composed_error(a, b, a_virtual, b_virtual))
    }

    /// The normal pattern of `(2^52 + fraction) * 2^(exponent - 52)`.
    fn normal_with(exponent: i64, fraction: u64) -> u64 {
        u64::try_from(exponent + 1023).expect("a normal exponent") << 52 | fraction
    }

    /// A tie of the sum is rounded by half an ulp: the error is the second
    /// operand when the sum keeps the first, and its negation when the sum
    /// moves to the neighbour. A tie that overflows has the error NaN.
    #[test]
    fn two_sum_errors_of_ties_are_half_an_ulp() {
        let mut sequence = Sequence::new(0xb64_0407);
        for _ in 0..CASES {
            let (a, b, expected) = tie(&mut sequence);
            let (sum, error) = bits_of(two_sum(datum(a), datum(b)));
            let shown = format!("TwoSum{} = {}", show(&[a, b]), show(&[sum, error]));
            assert_eq!(sum, expected, "{shown}");
            if expected & !SIGN == INFINITY {
                assert!(is_nan_pattern(error), "{shown}");
            } else {
                assert_eq!(error, if expected == a { b } else { b ^ SIGN }, "{shown}");
            }
        }
    }

    /// An addend below a quarter ulp of the other operand is absorbed by the
    /// sum and returned whole as the error, in either order of the operands;
    /// a zero addend leaves the error +0.
    #[test]
    fn two_sums_of_absorbed_addends_return_them_as_errors() {
        let mut sequence = Sequence::new(0xb64_0408);
        for _ in 0..CASES {
            let field = draw(&mut sequence, 56, 2046);
            let a = sign(&mut sequence) | field << 52 | fraction(&mut sequence);
            let b = sign(&mut sequence)
                | draw(&mut sequence, 0, field - 55) << 52
                | fraction(&mut sequence);
            let error = if b & !SIGN == 0 { 0 } else { b };
            for (x, y) in [(a, b), (b, a)] {
                assert_eq!(
                    bits_of(two_sum(datum(x), datum(y))),
                    (a, error),
                    "TwoSum{}",
                    show(&[x, y])
                );
            }
        }
    }

    /// Two values within a factor of two of each other and of opposite signs
    /// have an exact sum (Sterbenz's lemma), +0 for x + (-x), so the error is
    /// +0.
    #[test]
    fn two_sums_of_close_values_of_opposite_signs_are_exact() {
        let mut sequence = Sequence::new(0xb64_0409);
        for _ in 0..CASES {
            let a =
                sign(&mut sequence) | draw(&mut sequence, 1, 2046) << 52 | fraction(&mut sequence);
            let magnitude = ((a & !SIGN) + draw(&mut sequence, 0, 16))
                .saturating_sub(8)
                .min(MAX_FINITE);
            let b = (!a & SIGN) | magnitude;
            let exact = value(a).zip(value(b)).map(|(x, y)| x + y);
            let (sum, error) = bits_of(two_sum(datum(a), datum(b)));
            let shown = format!("TwoSum{} = {}", show(&[a, b]), show(&[sum, error]));
            if exact.as_ref().is_some_and(Zero::is_zero) {
                assert_eq!(sum, 0, "{shown}");
            } else {
                assert_eq!(value(sum), exact, "{shown}");
            }
            assert_eq!(error, 0, "{shown}");
        }
    }

    /// Near the overflow threshold the pairs follow the six roundings of the
    /// contract, whether the sum stays finite or overflows. There the
    /// difference s - a can overflow although s is finite: when b is the
    /// largest finite value in magnitude and a + b a tie that goes to the even
    /// neighbour away from zero, s - a = b + 2^970 in magnitude is the
    /// threshold, and the error is NaN. The order that the contract excludes,
    /// which forms a' from s - b first, gives the exact error for such ties,
    /// so the search records cases where the two orders differ and the
    /// composition check tells them apart.
    #[test]
    fn two_sums_near_overflow_follow_the_six_roundings() {
        let mut sequence = Sequence::new(0xb64_040a);
        let (mut overflowing, mut undefined_errors, mut differing) = (0, 0, 0);
        for _ in 0..CASES {
            let negative = sign(&mut sequence);
            let (a, b) = match sequence.next_in(0, 2) {
                0 => {
                    // A sum next to the threshold.
                    let a = negative | nearby(&mut sequence, MAX_FINITE);
                    (a, negative | nearby(&mut sequence, HALF_ULP_OF_MAX))
                }
                1 => {
                    // An odd multiple of 2^970 and an operand next to the
                    // largest finite value of the opposite sign.
                    let large = (negative ^ SIGN) | nearby(&mut sequence, MAX_FINITE);
                    let odd = 2 * draw(&mut sequence, 0, 31) + 1;
                    let multiple = negative | normalized(odd, 970);
                    if sequence.next_in(0, 1) == 0 {
                        (multiple, large)
                    } else {
                        (large, multiple)
                    }
                }
                _ => {
                    let a =
                        negative | draw(&mut sequence, 2044, 2046) << 52 | fraction(&mut sequence);
                    let b = sign(&mut sequence)
                        | draw(&mut sequence, 1986, 2046) << 52
                        | fraction(&mut sequence);
                    (a, b)
                }
            };
            let actual = bits_of(two_sum(datum(a), datum(b)));
            let expected = composed_two_sum(a, b);
            assert!(
                same_pair(expected, actual),
                "TwoSum{} = {}, expected {}",
                show(&[a, b]),
                show(&[actual.0, actual.1]),
                show(&[expected.0, expected.1])
            );
            if actual.0 & !SIGN >= INFINITY {
                overflowing += 1;
            } else if is_nan_pattern(actual.1) {
                undefined_errors += 1;
            }
            if !same_pair(expected, composed_two_sum_in_the_excluded_order(a, b)) {
                differing += 1;
            }
        }
        assert!(
            overflowing > 0 && undefined_errors > 0 && differing > 0,
            "{overflowing} overflowing sums, {undefined_errors} NaN errors of finite sums, \
             {differing} cases where the excluded order differs"
        );
        let (a, b) = (0xfca8_0000_0000_0000, MAX_FINITE);
        assert_eq!(
            composed_two_sum_in_the_excluded_order(a, b),
            (0x7fef_ffff_ffff_fffe, 0xfc90_0000_0000_0000)
        );
        assert!(is_nan_pattern(bits_of(two_sum(datum(a), datum(b))).1));
    }

    /// a = (2^52 + u) 2^(i - 52) and b = (2^52 + v) 2^(j - 52) with u, v below
    /// 2^25 have the exact product (2^104 + (u + v) 2^52 + uv) 2^(i + j - 104).
    /// Since uv < 2^51 it rounds toward zero to s = (2^52 + u + v)
    /// 2^(i + j - 52), and the error is uv 2^(i + j - 104) with the sign of
    /// the product: exact from i + j = -969 on, which is a product of at
    /// least 2^-969, and below that rounded to nearest, possibly to a zero of
    /// its sign.
    #[test]
    fn two_product_errors_are_known_from_the_significands() {
        let mut sequence = Sequence::new(0xb64_040b);
        let mut inexact = 0;
        for _ in 0..CASES {
            let t = if sequence.next_in(0, 1) == 0 {
                sequence.next_in(-1022, -969)
            } else {
                sequence.next_in(-1022, 1023)
            };
            let i = sequence.next_in((t - 1023).max(-1022), (t + 1022).min(1023));
            let (u, v) = (
                draw(&mut sequence, 0, (1 << 25) - 1),
                draw(&mut sequence, 0, (1 << 25) - 1),
            );
            let (sign_a, sign_b) = (sign(&mut sequence), sign(&mut sequence));
            let (a, b) = (sign_a | normal_with(i, u), sign_b | normal_with(t - i, v));
            let product = (sign_a ^ sign_b) | normal_with(t, u + v);
            let magnitude = Rational::from_integer((u * v).into()) * power_of_two(t - 104);
            let error = if sign_a == sign_b {
                magnitude
            } else {
                -magnitude
            };
            let expected = if u * v == 0 {
                0
            } else {
                round(&error, Mode::Nearest)
            };
            let actual = bits_of(two_product(datum(a), datum(b)));
            assert_eq!(actual, (product, expected), "TwoProduct{}", show(&[a, b]));
            if t >= -969 {
                assert_eq!(value(actual.1), Some(error), "TwoProduct{}", show(&[a, b]));
            } else if value(actual.1) != Some(error) {
                inexact += 1;
            }
        }
        assert!(inexact > 0, "no inexact error below 2^-969");
    }
}
