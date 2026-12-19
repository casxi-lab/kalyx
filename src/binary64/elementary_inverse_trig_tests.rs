//! Independent acceptance tests for principal arcsine and arccosine scalar
//! kernels.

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
const MIN_NORMAL: u64 = 0x0010_0000_0000_0000;
const TINY: u64 = 0x3e40_0000_0000_0000; // 2^-27
const HALF: u64 = 0x3fe0_0000_0000_0000;
const ONE: u64 = 0x3ff0_0000_0000_0000;
const HALF_PI: u64 = 0x3ff9_21fb_5444_2d18;
const PI: u64 = 0x4009_21fb_5444_2d18;
const PRECISION: u32 = 160;
const SERIES_LIMIT: usize = 512;

fn error_units(name: &[u8]) -> u8 {
    match name {
        b"asin" => 16,
        b"acos" => 18,
        _ => panic!("unexpected inverse function"),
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
    let estimate = evaluate(name, Binary64::from_bits(input)).expect("registered scalar kernel");
    assert_eq!(estimate.relative_error_units(), error_units(name));
    estimate.value().to_bits()
}

fn finite(bits: u64) -> BigRat {
    match decode(bits) {
        Datum::Finite(value) => value,
        Datum::Zero { .. } => BigRat::zero(),
        _ => panic!("expected finite datum {bits:016x}"),
    }
}

fn check_reference(name: &[u8], input: u64, output: u64) {
    let value = finite(input);
    let bits = if name == b"asin" && !value.is_zero() {
        // The interval series stops on absolute error. For asin(x) near zero,
        // resolve the exponent of x as well as its significant bits.
        let scale = value.denom().bits().saturating_sub(value.numer().bits());
        PRECISION + u32::try_from(scale).expect("binary64 exponent")
    } else {
        PRECISION
    };
    let ctx = &mut context();
    let kalyx_val = from_big(&value);
    let point = RealBall::from_rational(&kalyx_val, bits, ctx).unwrap();
    assert_eq!(point.lower(), &kalyx_val);
    assert_eq!(point.upper(), &kalyx_val);
    let enclosure = match name {
        b"asin" => point.enclose_asin(bits, SERIES_LIMIT, ctx),
        b"acos" => point.enclose_acos(bits, SERIES_LIMIT, ctx),
        _ => panic!("unexpected inverse function"),
    }
    .expect("independent RealBall reference failed")
    .into_value()
    .expect("independent RealBall reference reached its iteration limit");
    assert!(!enclosure.contains_zero(), "exact zeros are tested by bits");
    let actual = finite(output);
    let units = error_units(name);
    let tolerance = power_of_two(-53) * BigRat::from_integer(units.into());
    // On this interval |x| has fixed sign slope. The maximum of
    // |actual - x| - tolerance * |x| occurs at an endpoint by convexity.
    for endpoint in [to_big(enclosure.lower()), to_big(enclosure.upper())] {
        let error = (&actual - &endpoint).abs();
        assert!(
            error <= endpoint.abs() * &tolerance,
            "{}({input:016x}) = {output:016x} exceeds {units}u",
            std::str::from_utf8(name).unwrap()
        );
    }
}

fn check_nonzero_input(input: u64) {
    let magnitude = input & !SIGN;
    assert!((1..=ONE).contains(&magnitude));
    let asin = result(b"asin", input);
    if magnitude <= TINY {
        assert_eq!(asin, input, "asin({input:016x}) must preserve its datum");
    }
    assert_eq!(asin & SIGN, input & SIGN);
    check_reference(b"asin", input, asin);
    let acos = result(b"acos", input);
    if magnitude < MIN_NORMAL {
        assert_eq!(acos, HALF_PI, "acos({input:016x}) at a subnormal datum");
    }
    if input == ONE {
        assert_eq!(acos, 0);
    } else {
        assert!((MIN_NORMAL..INFINITY).contains(&acos));
        check_reference(b"acos", input, acos);
    }
}

#[test]
fn inverse_trig_special_points_and_outside_domain() {
    let pi = RealBall::pi(PRECISION, SERIES_LIMIT, &mut context())
        .unwrap()
        .into_value()
        .expect("independent pi reference reached its iteration limit");
    for endpoint in [to_big(pi.lower()), to_big(pi.upper())] {
        assert_eq!(round(&endpoint, Mode::Nearest), PI);
        assert_eq!(
            round(&(endpoint * power_of_two(-1)), Mode::Nearest),
            HALF_PI
        );
    }
    for sign in [0, SIGN] {
        assert_eq!(result(b"asin", sign), sign);
        assert_eq!(result(b"asin", sign | ONE), sign | HALF_PI);
        assert_eq!(result(b"acos", sign), HALF_PI);
        check_reference(b"acos", sign, HALF_PI);
        for magnitude in [
            ONE + 1,
            ONE + 2,
            0x4000_0000_0000_0000,
            INFINITY - 1,
            INFINITY,
        ] {
            for name in [b"asin", b"acos"] {
                assert!(is_nan_pattern(result(name, sign | magnitude)));
            }
        }
        for payload in [
            1,
            0x0007_ffff_ffff_ffff,
            0x0008_0000_0000_0000,
            0x000f_ffff_ffff_ffff,
        ] {
            for name in [b"asin", b"acos"] {
                assert!(is_nan_pattern(result(name, sign | INFINITY | payload)));
            }
        }
    }
    assert_eq!(result(b"acos", ONE), 0);
    assert_eq!(result(b"acos", SIGN | ONE), PI);
}

#[test]
fn inverse_trig_tiny_boundary_half_and_interior_endpoint_neighbours() {
    for positive in [
        TINY - 1,
        TINY,
        TINY + 1,
        HALF - 1,
        HALF,
        HALF + 1,
        ONE - 8,
        ONE - 2,
        ONE - 1,
        ONE,
    ] {
        check_nonzero_input(positive);
        check_nonzero_input(SIGN | positive);
    }
}

#[test]
fn inverse_trig_subnormal_and_normal_strata_satisfy_whole_enclosures() {
    // Cover every possible leading-bit position of a subnormal significand,
    // using its first and last value. The interval samples below also check
    // the mathematical bound using both inverse functions.
    for highest in 0..52 {
        let first = 1_u64 << highest;
        for magnitude in [first, (first << 1) - 1] {
            for sign in [0, SIGN] {
                let input = sign | magnitude;
                assert_eq!(result(b"asin", input), input);
                assert_eq!(result(b"acos", input), HALF_PI);
            }
        }
    }
    let mut sequence = Sequence::new(0xb1f2_0403_e960_756d);
    let mut inputs = vec![
        1,
        2,
        3,
        1 << 25,
        1 << 51,
        MIN_NORMAL - 1,
        MIN_NORMAL,
        MIN_NORMAL + 1,
    ];
    for exponent in [1, 128, 512, 768, 969, 995, 996, 997, 1015, 1019, 1021, 1022] {
        let high = sequence.next_in(0, (1 << 26) - 1) as u64;
        let low = sequence.next_in(0, (1 << 26) - 1) as u64;
        inputs.push((exponent << 52) | (high << 26) | low);
    }
    for positive in inputs {
        check_nonzero_input(positive);
        check_nonzero_input(SIGN | positive);
    }
}

#[test]
fn inverse_trig_fixed_operation_sequences_match_reproducibility_bits() {
    // Fixed operation sequences can differ from nearest-even rounding of the
    // mathematical value. The separate interval tests establish the bound.
    let fixture = include_str!("../../tests/fixtures/binary64-inverse-trig.tsv");
    let mut inputs = [
        std::collections::BTreeSet::new(),
        std::collections::BTreeSet::new(),
    ];
    for row in fixture.lines().filter(|row| !row.starts_with('#')) {
        let mut fields = row.split('\t');
        let name = fields.next().expect("fixture name");
        let index = match name {
            "asin" => 0,
            "acos" => 1,
            _ => panic!("unexpected fixture name {name:?}"),
        };
        let word = |field: &str| {
            assert_eq!(field.len(), 16);
            u64::from_str_radix(field, 16).expect("hexadecimal binary64 word")
        };
        let input = word(fields.next().expect("fixture input"));
        let expected = word(fields.next().expect("fixture output"));
        assert!(fields.next().is_none(), "extra fixture column");
        assert!(
            inputs[index].insert(input),
            "duplicate {name}({input:016x})"
        );
        assert!(
            !is_nan_pattern(expected),
            "NaN results are compared by class"
        );
        assert_eq!(
            result(name.as_bytes(), input),
            expected,
            "{name}({input:016x})"
        );
    }
    assert_eq!(
        inputs[0], inputs[1],
        "both functions need the same fixture inputs"
    );
    assert_eq!(inputs[0].len(), 92, "complete fixed case inventory");
    for sign in [0, SIGN] {
        for magnitude in [
            0,
            1,
            MIN_NORMAL - 1,
            MIN_NORMAL,
            TINY - 1,
            TINY,
            TINY + 1,
            HALF - 1,
            HALF,
            HALF + 1,
            ONE - 1,
            ONE,
        ] {
            let expected = sign | magnitude;
            assert!(
                inputs[0].contains(&expected),
                "missing fixture {expected:016x}"
            );
        }
    }
}
