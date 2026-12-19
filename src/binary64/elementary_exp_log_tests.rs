//! Independent acceptance tests for the raw exponential and logarithm.
//! Expected real values come from the rational RealBall kernels, never from
//! host libm or the binary64 reduction/polynomial under test.

use num_rational::BigRational as BigRat;
use num_traits::{Signed, Zero};

use super::{Binary64, elementary::evaluate};
use crate::context::CancelFlag;
use crate::numerical::RealBall;
use crate::test_support::Sequence;
use crate::test_support::binary64::{
    Datum, Mode, decode, from_big, is_nan_pattern, power_of_two, round, to_big,
};
use crate::{Context, Limits};

const SIGN: u64 = 1 << 63;
const INFINITY: u64 = 0x7ff0_0000_0000_0000;
const MAX_FINITE: u64 = 0x7fef_ffff_ffff_ffff;
const MIN_NORMAL: u64 = 0x0010_0000_0000_0000;
const ONE: u64 = 0x3ff0_0000_0000_0000;
const PRECISION: u32 = 192;
const SERIES_LIMIT: usize = 512;
const LAST_FINITE_EXP_INPUT: u64 = 0x4086_2e42_fefa_39ef;
const FIRST_ZERO_EXP_INPUT: u64 = 0xc087_4910_d52d_3052;
const FIRST_NORMAL_EXP_INPUT: u64 = 0xc086_232b_dd7a_bcd2;

fn integer(value: i64) -> BigRat {
    BigRat::from_integer(value.into())
}

fn rational(bits: u64) -> BigRat {
    match decode(bits) {
        Datum::Finite(value) => value,
        Datum::Zero { .. } => BigRat::zero(),
        _ => panic!("expected finite bits {bits:016x}"),
    }
}

fn context() -> Context {
    Context::new(
        Limits::new()
            .with_max_integer_bits(32_768)
            .with_max_work(100_000_000),
        CancelFlag::new(),
    )
}

fn result(name: &[u8], input: u64) -> u64 {
    let estimate = evaluate(name, Binary64::from_bits(input)).expect("registered exp/log kernel");
    assert_eq!(estimate.relative_error_units(), 16);
    estimate.value().to_bits()
}

fn reference(name: &[u8], value: &BigRat, bits: u32) -> RealBall {
    let ctx = &mut context();
    let kalyx_val = from_big(value);
    let argument = RealBall::from_rational(&kalyx_val, bits, ctx).unwrap();
    // Start the oracle at the exact supplied rational, not an enclosure of a
    // neighbouring value. This also applies to the three class thresholds.
    assert_eq!(argument.lower(), &kalyx_val);
    assert_eq!(argument.upper(), &kalyx_val);
    let settled = match name {
        b"exp" => argument.enclose_exp(bits, SERIES_LIMIT, ctx),
        b"log" => argument.enclose_log(bits, SERIES_LIMIT, ctx),
        _ => panic!("unknown reference function"),
    }
    .expect("reference must not hide resource or domain failures");
    settled
        .into_value()
        .expect("reference must finish its independent series")
}

fn normal_boundary() -> BigRat {
    power_of_two(-1022) - power_of_two(-1075)
}

fn overflow_boundary() -> BigRat {
    power_of_two(1024) - power_of_two(970)
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ExpClass {
    Zero,
    Subnormal,
    Normal,
    Infinite,
}

/// These logarithms classify even huge finite exp inputs without attempting
/// to construct an astronomically large rational exponential.
struct ExpBoundaries {
    zero: RealBall,
    normal: RealBall,
    overflow: RealBall,
}

impl ExpBoundaries {
    fn new(bits: u32) -> Self {
        Self {
            zero: reference(b"log", &power_of_two(-1075), bits),
            normal: reference(b"log", &normal_boundary(), bits),
            overflow: reference(b"log", &overflow_boundary(), bits),
        }
    }

    fn classify(&self, input: &BigRat) -> Option<ExpClass> {
        if *input <= to_big(self.zero.lower()) {
            return Some(ExpClass::Zero);
        }
        if *input <= to_big(self.zero.upper()) {
            return None;
        }
        if *input < to_big(self.normal.lower()) {
            return Some(ExpClass::Subnormal);
        }
        if *input < to_big(self.normal.upper()) {
            return None;
        }
        if *input < to_big(self.overflow.lower()) {
            return Some(ExpClass::Normal);
        }
        if *input < to_big(self.overflow.upper()) {
            return None;
        }
        Some(ExpClass::Infinite)
    }

    fn class(&self, input: u64) -> ExpClass {
        let value = rational(input);
        if let Some(class) = self.classify(&value) {
            return class;
        }
        // Never accept an interval that crosses a required class boundary.
        for bits in [384, 768] {
            if let Some(class) = Self::new(bits).classify(&value) {
                return class;
            }
        }
        panic!("reference cannot resolve exp class at {input:016x}");
    }
}

fn assert_whole_interval_bound(
    name: &[u8],
    input: u64,
    output: u64,
    reference: &RealBall,
    absolute_allowance: &BigRat,
) {
    let actual = rational(output);
    assert!(
        !reference.contains_zero(),
        "exact zero is tested separately, not by relative error"
    );
    // The reference has one sign. On such an interval,
    // |actual - x| - 16*u*|x| is convex; checking BOTH endpoints proves the
    // allowance for every point in the enclosure, not merely intersection.
    for endpoint in [to_big(reference.lower()), to_big(reference.upper())] {
        let error = (&actual - &endpoint).abs();
        let allowance = endpoint.abs() * power_of_two(-49) + absolute_allowance;
        assert!(
            error <= allowance,
            "{}({input:016x}) = {output:016x} exceeds the whole-interval 16u bound",
            std::str::from_utf8(name).unwrap()
        );
    }
}

fn check_exp(input: u64, boundaries: &ExpBoundaries) -> u64 {
    let class = boundaries.class(input);
    let output = result(b"exp", input);
    match class {
        ExpClass::Zero => assert_eq!(output, 0, "exp({input:016x}) must round to +0"),
        ExpClass::Infinite => assert_eq!(output, INFINITY, "exp({input:016x}) must overflow"),
        ExpClass::Subnormal | ExpClass::Normal => {
            if class == ExpClass::Subnormal {
                assert!(
                    (1..MIN_NORMAL).contains(&output),
                    "exp({input:016x}) must be positive subnormal: {output:016x}"
                );
            } else {
                assert!(
                    (MIN_NORMAL..INFINITY).contains(&output),
                    "exp({input:016x}) must be positive normal: {output:016x}"
                );
            }
            let argument = rational(input);
            let mut enclosure = reference(b"exp", &argument, PRECISION);
            let inside_class = |enclosure: &RealBall| {
                if class == ExpClass::Subnormal {
                    to_big(enclosure.lower()) > power_of_two(-1075)
                        && to_big(enclosure.upper()) < normal_boundary()
                } else {
                    to_big(enclosure.lower()) >= normal_boundary()
                        && to_big(enclosure.upper()) < overflow_boundary()
                }
            };
            for bits in [384, 768] {
                if inside_class(&enclosure) {
                    break;
                }
                enclosure = reference(b"exp", &argument, bits);
            }
            assert!(
                inside_class(&enclosure),
                "exp oracle crosses a class boundary"
            );
            let absolute = if class == ExpClass::Subnormal {
                power_of_two(-1075)
            } else {
                BigRat::zero()
            };
            assert_whole_interval_bound(b"exp", input, output, &enclosure, &absolute);
        }
    }
    output
}

fn check_log(input: u64) -> u64 {
    assert!((1..INFINITY).contains(&input));
    let output = result(b"log", input);
    if input == ONE {
        assert_eq!(output, 0, "log(1) is exactly +0");
        return output;
    }
    let magnitude = output & !SIGN;
    assert!(
        (MIN_NORMAL..INFINITY).contains(&magnitude),
        "log({input:016x}) must be normal finite and nonzero: {output:016x}"
    );
    assert_eq!(output & SIGN != 0, input < ONE);
    let enclosure = reference(b"log", &rational(input), PRECISION);
    assert_whole_interval_bound(b"log", input, output, &enclosure, &BigRat::zero());
    output
}

#[test]
fn exp_log_raw_special_values_and_negative_log_domain() {
    for sign in [0, SIGN] {
        assert_eq!(result(b"exp", sign), ONE);
        assert_eq!(result(b"log", sign), SIGN | INFINITY);
        for payload in [
            1,
            0x0007_ffff_ffff_ffff,
            0x0008_0000_0000_0000,
            0x000f_ffff_ffff_ffff,
        ] {
            let input = sign | INFINITY | payload;
            assert!(is_nan_pattern(result(b"exp", input)));
            assert!(is_nan_pattern(result(b"log", input)));
        }
    }
    assert_eq!(result(b"exp", INFINITY), INFINITY);
    assert_eq!(result(b"exp", SIGN | INFINITY), 0);
    assert_eq!(result(b"log", INFINITY), INFINITY);
    assert!(is_nan_pattern(result(b"log", SIGN | INFINITY)));
    for magnitude in [
        1,
        MIN_NORMAL - 1,
        MIN_NORMAL,
        ONE - 1,
        ONE,
        ONE + 1,
        MAX_FINITE,
    ] {
        assert!(is_nan_pattern(result(b"log", SIGN | magnitude)));
    }
    assert_eq!(check_log(ONE), 0);
}

#[test]
fn exp_log_fixed_operation_sequences_match_all_reproducibility_bits() {
    // These are fixed operation-sequence outputs for cross-configuration
    // reproducibility. The independent RealBall tests above and below check
    // the mathematical contract; a bit fixture alone cannot establish it.
    let fixtures = include_str!("../../tests/fixtures/binary64-exp-log.tsv");
    let mut seen = std::collections::BTreeSet::new();
    let mut counts = [0_usize; 2];
    let bits = |field: &str| {
        assert_eq!(field.len(), 16, "expected a complete binary64 word");
        u64::from_str_radix(field, 16).expect("hexadecimal binary64 word")
    };
    for line in fixtures.lines().filter(|line| !line.starts_with('#')) {
        let mut fields = line.split('\t');
        let name = fields.next().expect("fixture function");
        let index = match name {
            "exp" => 0,
            "log" => 1,
            _ => panic!("unexpected exp/log fixture function: {name:?}"),
        };
        let input = bits(fields.next().expect("fixture input"));
        let expected = bits(fields.next().expect("fixture output"));
        assert!(fields.next().is_none(), "unexpected fixture column");
        assert!(
            seen.insert((name, input)),
            "duplicate {name}({input:016x}) fixture"
        );
        assert!(!is_nan_pattern(expected), "NaN outputs are tested by class");
        assert_eq!(
            result(name.as_bytes(), input),
            expected,
            "{name}({input:016x})"
        );
        counts[index] += 1;
    }
    assert_eq!(
        counts,
        [161, 209],
        "complete exp and log fixture inventories"
    );
}

#[test]
fn exp_adjacent_class_boundaries_have_independent_log_certificates() {
    let boundaries = ExpBoundaries::new(PRECISION);
    // Negative bit patterns run in the reverse numerical order. These strict
    // inequalities independently establish each named adjacent pair.
    for (lower_bits, upper_bits, enclosure) in [
        (
            FIRST_ZERO_EXP_INPUT,
            FIRST_ZERO_EXP_INPUT - 1,
            &boundaries.zero,
        ),
        (
            FIRST_NORMAL_EXP_INPUT + 1,
            FIRST_NORMAL_EXP_INPUT,
            &boundaries.normal,
        ),
        (
            LAST_FINITE_EXP_INPUT,
            LAST_FINITE_EXP_INPUT + 1,
            &boundaries.overflow,
        ),
    ] {
        assert!(rational(lower_bits) < to_big(enclosure.lower()));
        assert!(to_big(enclosure.upper()) < rational(upper_bits));
        assert_eq!(lower_bits.abs_diff(upper_bits), 1);
    }
    for (center, classes) in [
        (
            FIRST_ZERO_EXP_INPUT,
            [ExpClass::Subnormal, ExpClass::Zero, ExpClass::Zero],
        ),
        (
            FIRST_NORMAL_EXP_INPUT,
            [ExpClass::Normal, ExpClass::Normal, ExpClass::Subnormal],
        ),
        (
            LAST_FINITE_EXP_INPUT,
            [ExpClass::Normal, ExpClass::Normal, ExpClass::Infinite],
        ),
    ] {
        for (input, expected) in [center - 1, center, center + 1].into_iter().zip(classes) {
            assert_eq!(boundaries.class(input), expected);
            check_exp(input, &boundaries);
        }
    }
}

#[test]
fn exp_covers_signed_tiny_inputs_ordinary_strata_and_finite_extremes() {
    let boundaries = ExpBoundaries::new(PRECISION);
    let mut inputs = vec![1, 2, MIN_NORMAL - 1, MIN_NORMAL, MIN_NORMAL + 1, MAX_FINITE];
    let mut sequence = Sequence::new(0xd503_6c8e_217a_90b4);
    for exponent in [
        1, 2, 256, 512, 970, 1022, 1023, 1024, 1025, 1028, 1031, 1032, 1500, 2046,
    ] {
        let high = sequence.next_in(0, (1 << 26) - 1) as u64;
        let low = sequence.next_in(0, (1 << 26) - 1) as u64;
        inputs.push((exponent << 52) | (high << 26) | low);
    }
    for value in [1, 64, 700, 709, 710, 740, 745, 746, 1024] {
        inputs.push(round(&integer(value), Mode::Nearest));
    }
    for positive in inputs {
        for input in [positive, SIGN | positive] {
            check_exp(input, &boundaries);
        }
    }
}

#[test]
fn log_covers_all_52_subnormal_powers_and_both_neighbours_of_one() {
    for bit in 0..52 {
        let input = 1_u64 << bit;
        assert_eq!(rational(input), power_of_two(i64::from(bit) - 1074));
        check_log(input);
    }
    for input in [
        MIN_NORMAL - 1,
        MIN_NORMAL,
        MIN_NORMAL + 1,
        ONE - 2,
        ONE - 1,
        ONE,
        ONE + 1,
        ONE + 2,
    ] {
        check_log(input);
    }
}

#[test]
fn log_covers_binade_neighbours_and_seeded_exponent_strata() {
    let mut sequence = Sequence::new(0x8f49_a72d_613e_c005);
    for exponent in [
        1, 2, 64, 256, 512, 768, 1000, 1022, 1023, 1024, 1040, 1280, 1536, 1792, 2046,
    ] {
        let power = exponent << 52;
        for input in [power - 1, power, power + 1] {
            check_log(input);
        }
        let high = sequence.next_in(0, (1 << 26) - 1) as u64;
        let low = sequence.next_in(0, (1 << 26) - 1) as u64;
        check_log(power | (high << 26) | low);
    }
    check_log(MAX_FINITE);
}

#[test]
fn exp_half_log_two_neighbours_and_log_sqrt_two_neighbours() {
    let boundaries = ExpBoundaries::new(PRECISION);
    let log_two = reference(b"log", &integer(2), PRECISION);
    // Mathematical half-integer multiples of log(2), independently derived.
    // These inputs stress exponent reduction without copying its constants.
    for k in [-1075, -1023, -1022, -64, -2, -1, 0, 1, 2, 64, 1022, 1023] {
        let factor = BigRat::new((2 * k + 1).into(), 2.into());
        let first = round(&(to_big(log_two.lower()) * &factor), Mode::Nearest);
        let second = round(&(to_big(log_two.upper()) * &factor), Mode::Nearest);
        assert_eq!(
            first, second,
            "reference must identify one rounded reduction input"
        );
        for input in [first - 1, first, first + 1] {
            check_exp(input, &boundaries);
        }
    }
    let ctx = &mut context();
    let sqrt_two = RealBall::from_rational(&from_big(&integer(2)), PRECISION, ctx)
        .unwrap()
        .root(2, PRECISION, ctx)
        .unwrap()
        .into_value()
        .unwrap();
    for exponent in [-1022, -64, -1, 0, 1, 64, 1023] {
        let scale = power_of_two(exponent);
        let first = round(&(to_big(sqrt_two.lower()) * &scale), Mode::Nearest);
        let second = round(&(to_big(sqrt_two.upper()) * &scale), Mode::Nearest);
        assert_eq!(
            first, second,
            "reference must identify one rounded reduction input"
        );
        for input in [first - 1, first, first + 1] {
            check_log(input);
        }
    }
}
