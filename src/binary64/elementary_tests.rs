//! Acceptance tests for abs, sqrt, and atan scalar kernels against fixed
//! fixtures and independent rational RealBall enclosures.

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
const HALF_PI: u64 = 0x3ff9_21fb_5444_2d18;
const PRECISION: u32 = 128;
const SERIES_LIMIT: usize = 256;
const FIXTURES: &str = include_str!("../../tests/fixtures/binary64-elementary.tsv");

fn fixtures() -> impl Iterator<Item = [u64; 5]> {
    FIXTURES
        .lines()
        .filter(|line| !line.starts_with('#'))
        .map(|line| {
            let mut columns = line
                .split('\t')
                .map(|field| u64::from_str_radix(field, 16).unwrap());
            let row = std::array::from_fn(|_| columns.next().expect("missing fixture column"));
            assert!(columns.next().is_none(), "extra fixture column");
            row
        })
}

fn result(name: &[u8], input: u64, expected_units: u8) -> u64 {
    let result = evaluate(name, Binary64::from_bits(input)).expect("registered elementary kernel");
    assert_eq!(result.relative_error_units(), expected_units);
    result.value().to_bits()
}

fn rational(bits: u64) -> BigRat {
    match decode(bits) {
        Datum::Finite(q) => q,
        Datum::Zero { .. } => BigRat::zero(),
        _ => panic!("expected finite binary64 pattern {bits:016x}"),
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

fn assert_bound(input: u64, output: u64, reference: &RealBall, units: u8) {
    let output_value = rational(output);
    let lower = to_big(reference.lower());
    let upper = to_big(reference.upper());
    // The maximum distance to a point in the interval is at an endpoint.
    // Scale the allowance by the smallest magnitude on the entire interval.
    let error = (&output_value - &lower)
        .abs()
        .max((&output_value - &upper).abs());
    let least_magnitude = if reference.contains_zero() {
        BigRat::zero()
    } else {
        lower.abs().min(upper.abs())
    };
    let allowance = least_magnitude * power_of_two(-53) * BigRat::from_integer(units.into());
    assert!(
        error <= allowance,
        "input {input:016x}, output {output:016x}, {units} relative-error units"
    );
}

fn check_references(input: u64, abs: u64, atan: u64, sqrt: Option<u64>) -> RealBall {
    let ctx = &mut context();
    let q = rational(input);
    // The series stops at an absolute tolerance. Tiny arguments need more
    // precision to resolve the requested relative error against every endpoint.
    let scale = q.denom().bits().saturating_sub(q.numer().bits());
    let atan_precision = PRECISION + u32::try_from(scale).expect("binary64 exponent");
    let argument = RealBall::from_rational(&from_big(&q), PRECISION, ctx).unwrap();
    assert_bound(input, abs, &argument.abs(PRECISION, ctx).unwrap(), 0);
    let reference = argument
        .enclose_atan(atan_precision, SERIES_LIMIT, ctx)
        .unwrap()
        .into_value()
        .unwrap();
    assert_bound(input, atan, &reference, 12);
    if let Some(root) = sqrt {
        let root_ref = argument
            .root(2, PRECISION, ctx)
            .unwrap()
            .into_value()
            .unwrap();
        assert_bound(input, root, &root_ref, 1);
    }
    reference
}

#[test]
fn bit_fixtures_cover_reduction_boundaries_and_both_signs() {
    let inputs: Vec<_> = fixtures().map(|row| row[0]).collect();
    for power in [-27, -1, 0, 1, 54] {
        let center = (u64::try_from(power + 1023).unwrap()) << 52;
        for bits in [center - 1, center, center + 1] {
            assert!(
                inputs.contains(&bits),
                "missing reduction boundary {bits:016x}"
            );
        }
    }
    for [input, abs, sqrt, _, atan] in fixtures() {
        assert_eq!(result(b"abs", input, 0), abs, "abs({input:016x})");
        assert_eq!(result(b"abs", SIGN | input, 0), abs, "abs(-{input:016x})");
        assert_eq!(result(b"sqrt", input, 1), sqrt, "sqrt({input:016x})");
        assert!(is_nan_pattern(result(b"sqrt", SIGN | input, 1)));
        assert_eq!(result(b"atan", input, 12), atan, "atan({input:016x})");
        assert_eq!(
            result(b"atan", SIGN | input, 12),
            SIGN | atan,
            "atan(-{input:016x})"
        );
    }
}

#[test]
fn fixed_and_seeded_results_satisfy_the_whole_reference_interval() {
    let mut inputs: Vec<_> = fixtures().map(|row| (row[0], Some(row[3]))).collect();
    let mut sequence = Sequence::new(0x66e4_8a02_fd91_d37b);
    for exponent in [
        1, 128, 768, 994, 996, 1019, 1022, 1023, 1024, 1028, 1076, 1500, 2046,
    ] {
        let high = sequence.next_in(0, (1 << 26) - 1) as u64;
        let low = sequence.next_in(0, (1 << 26) - 1) as u64;
        inputs.push(((exponent << 52) | (high << 26) | low, None));
    }
    for (input, nearest_atan) in inputs {
        let negative = SIGN | input;
        let abs = result(b"abs", input, 0);
        let sqrt = result(b"sqrt", input, 1);
        let atan = result(b"atan", input, 12);
        let reference = check_references(input, abs, atan, Some(sqrt));
        if let Some(nearest) = nearest_atan {
            assert_eq!(round(&to_big(reference.lower()), Mode::Nearest), nearest);
            assert_eq!(round(&to_big(reference.upper()), Mode::Nearest), nearest);
        }
        let neg_atan = result(b"atan", negative, 12);
        assert_eq!(neg_atan, SIGN | atan, "atan oddness at {input:016x}");
        check_references(negative, result(b"abs", negative, 0), neg_atan, None);
    }
}

#[test]
fn zero_infinity_nan_and_missing_kernels() {
    for sign in [0, SIGN] {
        assert_eq!(result(b"abs", sign, 0), 0);
        assert_eq!(result(b"sqrt", sign, 1), sign);
        assert_eq!(result(b"atan", sign, 12), sign);
        assert_eq!(result(b"abs", sign | INFINITY, 0), INFINITY);
        assert_eq!(result(b"atan", sign | INFINITY, 12), sign | HALF_PI);
        for payload in [1, 0x0008_0000_0000_0001, 0x000f_ffff_ffff_ffff] {
            let nan = sign | INFINITY | payload;
            assert!(is_nan_pattern(result(b"abs", nan, 0)));
            assert!(is_nan_pattern(result(b"sqrt", nan, 1)));
            assert!(is_nan_pattern(result(b"atan", nan, 12)));
        }
    }
    assert_eq!(result(b"sqrt", INFINITY, 1), INFINITY);
    assert!(is_nan_pattern(result(b"sqrt", SIGN | INFINITY, 1)));
    for name in [b"unknown".as_slice(), b"rootn"] {
        assert!(evaluate(name, Binary64::from_bits(0)).is_none());
    }
}
