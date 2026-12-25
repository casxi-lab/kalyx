//! Unit tests of the encodings of the numerical values: the byte examples of
//! the formal specification, every code of their fields, the fixed widths, and
//! the values that the constructors of the library do not give.

use super::term_tests::{check_round_trip, hex, ordered, value_of};
use super::tests::{
    assert_rejected, context_with, decoded, default_context, encoded, exceeded_field, fault,
    rational,
};
use super::*;
use crate::command::{ComplexBallAnswer, RealBallAnswer};
use crate::context::Storage;
use crate::numerical::{
    ComplexBall, NumericMethod, Precision, RealBall, RoundedReal, Rounding, round_rational,
};
use crate::test_support::Sequence;
use crate::{Guarantee, Limits};

use std::cmp::Ordering;

pub(super) const ROUNDINGS: [Rounding; 5] = [
    Rounding::NearestEven,
    Rounding::Up,
    Rounding::Down,
    Rounding::TowardZero,
    Rounding::AwayFromZero,
];

/// Every numerical method in the order of its codes.
pub(super) const METHODS: [NumericMethod; 19] = [
    NumericMethod::Ball,
    NumericMethod::Interval,
    NumericMethod::Evaluation,
    NumericMethod::IntegerRoot,
    NumericMethod::MachinSeries,
    NumericMethod::ExpSeries,
    NumericMethod::LogSeries,
    NumericMethod::AtanSeries,
    NumericMethod::AsinAtan,
    NumericMethod::AcosAtan,
    NumericMethod::TrigSeries,
    NumericMethod::TanQuotient,
    NumericMethod::ComplexExp,
    NumericMethod::ComplexArg,
    NumericMethod::ComplexLog,
    NumericMethod::ComplexRoot,
    NumericMethod::ComplexTrig,
    NumericMethod::ComplexTan,
    NumericMethod::ComplexPower,
];

/// The rational of a numerator and a denominator, which may have a common
/// factor.
fn fraction((numerator, denominator): (i64, i64)) -> Rational {
    rational(numerator.into(), denominator.into())
}

/// The enclosure of `lower` and `upper` rounded outward to `bits`.
fn ball(lower: (i64, i64), upper: (i64, i64), bits: u32) -> RealBall {
    let (lower, upper) = (fraction(lower), fraction(upper));
    RealBall::from_bounds(&lower, &upper, bits, &mut default_context()).unwrap()
}

fn real_value(ball: RealBall, method: NumericMethod) -> Value {
    let answer = RealBallAnswer::new(ball, Guarantee::Certified, 53, 64, method);
    value_of("real-ball", answer)
}

fn complex_value(real: &RealBall, imaginary: &RealBall, method: NumericMethod) -> Value {
    let ball = ComplexBall::new(real, imaginary, &mut default_context()).unwrap();
    let answer = ComplexBallAnswer::new(ball, Guarantee::Estimated, 53, 64, method);
    value_of("complex-ball", answer)
}

fn rounded(value: (i64, i64), bits: u32, rounding: Rounding) -> RoundedReal {
    round_rational(&fraction(value), bits, rounding, &mut default_context()).unwrap()
}

/// The settings with 40 bits, the tolerances 0 and 1/2, the guards 8 and 16
/// and at most 100 iterations, whose options are set in one of two orders.
fn settings(rounding: Rounding, reversed: bool) -> Precision {
    let options: [fn(&Precision, &mut Context) -> Result<Precision>; 3] = [
        |precision, context| {
            precision.with_tolerances(&fraction((0, 1)), &fraction((1, 2)), context)
        },
        |precision, context| precision.with_guard_bits(8, 16, context),
        |precision, context| precision.with_max_iterations(100, context),
    ];
    let context = &mut default_context();
    let mut precision = Precision::new(40, rounding, context).unwrap();
    for option in ordered(&options, reversed) {
        precision = option(&precision, context).unwrap();
    }
    precision
}

/// A numerical value of the kind `name`: settings whose options are set in one
/// of two orders, and a value whose rational parts have a common factor when
/// `reversed` says so.
pub(super) fn built(name: &str, reversed: bool) -> Value {
    let scale = if reversed { 6 } else { 1 };
    let scaled = |numerator: i64, denominator: i64| (numerator * scale, denominator * scale);
    match name {
        "precision" => value_of(name, settings(Rounding::Down, reversed)),
        "real-ball" => {
            let ball = ball(scaled(1, 3), scaled(5, 4), 60);
            real_value(ball, NumericMethod::Evaluation)
        }
        "complex-ball" => {
            let real = ball(scaled(-7, 2), scaled(1, 3), 60);
            let imaginary = ball(scaled(0, 1), scaled(9, 8), 24);
            complex_value(&real, &imaginary, NumericMethod::ComplexExp)
        }
        "rounded-real" => value_of(name, rounded(scaled(-10, 3), 8, Rounding::Up)),
        _ => panic!("no numerical value of the kind {name}"),
    }
}

/// A random value of the kind `name`.
pub(super) fn random_value(name: &str, random: &mut Sequence) -> Value {
    let mut part = |least: i64| (random.next_in(least, 300), random.next_in(1, 40));
    let (left, right, up, down) = (part(-300), part(0), part(-300), part(0));
    let bits = random.next_in(1, 64) as u32;
    let rounding = *random.pick(&ROUNDINGS);
    let method = *random.pick(&METHODS);
    // From `lower` to a number that is not below it.
    let ball = |lower: (i64, i64), width: (i64, i64)| {
        let context = &mut default_context();
        let upper = fraction(lower).add(&fraction(width), context).unwrap();
        RealBall::from_bounds(&fraction(lower), &upper, bits, context).unwrap()
    };
    match name {
        "precision" => {
            let context = &mut default_context();
            let precision = Precision::new(bits, rounding, context).unwrap();
            let (absolute, relative) = (fraction(right), fraction((down.0 + 1, down.1)));
            let precision = precision.with_tolerances(&absolute, &relative, context);
            let guard = random.next_in(0, 500) as u32;
            let precision = precision
                .unwrap()
                .with_guard_bits(guard / 2, guard, context);
            value_of(name, precision.unwrap())
        }
        "real-ball" => real_value(ball(left, right), method),
        "complex-ball" => complex_value(&ball(left, right), &ball(up, down), method),
        "rounded-real" => value_of(name, rounded(left, bits, rounding)),
        _ => panic!("no numerical value of the kind {name}"),
    }
}

/// The settings of the examples of the specification.
const SETTINGS: &str = "01 40 28 FF 00 00 FF 01 FF 00 01 FF 02 FF 08 FF 10 FF 64 FF";

/// The fields of the real enclosure of the examples before its method.
const REAL: &str = "01 41 00 FF 01 FF 00 01 FF 01 FF 41 35 FF 40 FF 40 FF";

/// The fields of the complex enclosure of the examples before its method.
const COMPLEX: &str = "01 42 00 FF 01 FF 00 01 FF 01 FF 01 02 FF 01 FF 00 FF 01 FF 42 35 FF 40 \
                       FF 40 FF 3C FF";

#[test]
fn numerical_values_have_the_bytes_and_the_costs_of_the_specification() {
    let unit = ball((0, 1), (1, 1), 64);
    let left = ball((-2, 1), (0, 1), 60);
    let half =
        RoundedReal::from_fields(fraction((1, 2)), 53, Rounding::NearestEven, Ordering::Less);
    for (value, bytes, cost) in [
        (
            value_of("precision", settings(Rounding::NearestEven, false)),
            String::from(SETTINGS),
            (3, 11),
        ),
        (
            real_value(unit.clone(), NumericMethod::Ball),
            format!("{REAL} 00"),
            (4, 11),
        ),
        (
            complex_value(&unit, &left, NumericMethod::Ball),
            format!("{COMPLEX} 00"),
            (7, 22),
        ),
        (
            value_of("rounded-real", half),
            String::from("01 43 00 01 FF 02 FF 00 35 FF 00"),
            (2, 7),
        ),
    ] {
        assert_eq!(encoded(&value), hex(&bytes), "{value:?}");
        assert_eq!(value.storage(), Storage::new(cost.0, cost.1), "{value:?}");
        check_round_trip(&value);
    }
}

#[test]
fn every_code_of_a_numerical_field_round_trips() {
    for rounding in ROUNDINGS {
        check_round_trip(&value_of("precision", settings(rounding, false)));
        for value in [(1, 3), (-1, 3), (2, 3), (-2, 3), (1, 2), (0, 1)] {
            check_round_trip(&value_of("rounded-real", rounded(value, 2, rounding)));
        }
    }
    for method in METHODS {
        let (real, imaginary) = (ball((0, 1), (1, 1), 64), ball((-2, 1), (0, 1), 60));
        check_round_trip(&real_value(real.clone(), method));
        check_round_trip(&complex_value(&real, &imaginary, method));
    }
    for bytes in [
        format!("{REAL} 13"),
        format!("{COMPLEX} 13"),
        String::from("01 43 00 01 FF 02 FF 00 35 FF 03"),
        String::from("01 43 00 01 FF 02 FF 05 35 FF 00"),
        SETTINGS.replacen("28 FF 00", "28 FF 05", 1),
        // The guarantee of the real enclosure.
        format!("{REAL} 00").replacen("FF 41 35", "FF 44 35", 1),
    ] {
        assert_rejected(&hex(&bytes), FaultKind::InvalidEncoding);
    }
}

#[test]
fn values_whose_bits_are_the_integer_limit_round_trip_under_it() {
    // Rounding an endpoint or the value again would need an integer of more
    // than 64 bits.
    let ball = ball((1, 2), (1, 1), 64);
    for value in [
        real_value(ball.clone(), NumericMethod::Ball),
        complex_value(&ball, &ball, NumericMethod::Ball),
        value_of("rounded-real", rounded((1, 2), 64, Rounding::NearestEven)),
    ] {
        for (bits, fits) in [(64, true), (63, false)] {
            let context = &mut context_with(Limits::new().with_max_integer_bits(bits));
            let encoding = encode_value(&value, context);
            let decoding = decode_value(&encoded(&value), context);
            if fits {
                assert_eq!(encoding.unwrap(), encoded(&value));
                assert!(decoding.unwrap().stored_eq(&value, context).unwrap());
            } else {
                assert_eq!(exceeded_field(encoding), LimitField::IntegerBits);
                assert_eq!(exceeded_field(decoding), LimitField::IntegerBits);
            }
        }
    }
}

#[test]
fn settings_need_no_more_storage_than_they_cost() {
    // The constructor begins with the tolerances $2^{-39}$, which cost more.
    let value = value_of("precision", settings(Rounding::NearestEven, false));
    assert_eq!(value.storage(), Storage::new(3, 11));
    let limited = |bytes| context_with(Limits::new().with_max_storage_bytes(bytes));
    let precision = Precision::new(40, Rounding::NearestEven, &mut limited(20));
    assert_eq!(exceeded_field(precision), LimitField::StorageBytes);
    for bytes in [20, 11] {
        let context = &mut limited(bytes);
        assert_eq!(encode_value(&value, context).unwrap(), hex(SETTINGS));
        let copy = decode_value(&hex(SETTINGS), context).unwrap();
        assert!(copy.stored_eq(&value, context).unwrap());
    }
    let result = decode_value(&hex(SETTINGS), &mut limited(10));
    assert_eq!(exceeded_field(result), LimitField::StorageBytes);
}

/// Checks that each input is rejected, and only after its storage cost: with
/// no node it exceeds `max_nodes`.
fn assert_rejected_last(inputs: &[(&str, &str)]) {
    for (reason, bytes) in inputs {
        let bytes = hex(bytes);
        let result = decode_value(&bytes, &mut default_context());
        assert_eq!(fault(result), FaultKind::InvalidEncoding, "{reason}");
        let context = &mut context_with(Limits::new().with_max_nodes(1));
        let result = decode_value(&bytes, context);
        assert_eq!(exceeded_field(result), LimitField::Nodes, "{reason}");
    }
}

#[test]
fn settings_that_no_constructor_gives_are_rejected_last() {
    assert_rejected_last(&[
        (
            "an initial guard above the maximum",
            "01 40 28 FF 00 00 FF 01 FF 00 01 FF 02 FF 11 FF 10 FF 64 FF",
        ),
        (
            "two tolerances of 0",
            "01 40 28 FF 00 00 FF 01 FF 00 FF 01 FF 08 FF 10 FF 64 FF",
        ),
        (
            "a negative absolute tolerance",
            "01 40 28 FF 00 01 01 FF 02 FF 00 01 FF 02 FF 08 FF 10 FF 64 FF",
        ),
        (
            "a negative relative tolerance",
            "01 40 28 FF 00 00 01 FF 02 FF 01 01 FF 02 FF 08 FF 10 FF 64 FF",
        ),
    ]);
}

#[test]
fn enclosures_that_no_constructor_gives_are_rejected_last() {
    assert_rejected_last(&[
        (
            "the lower endpoint 1/3",
            "01 41 00 01 FF 03 FF 00 01 FF 01 FF 41 35 FF 40 FF 40 FF 00",
        ),
        (
            "the upper endpoint 3 in 1 bit",
            "01 41 00 FF 01 FF 00 03 FF 01 FF 41 35 FF 40 FF 01 FF 00",
        ),
        (
            "a ball of 0 bits",
            "01 41 00 FF 01 FF 00 FF 01 FF 41 35 FF 40 FF FF 00",
        ),
        (
            "the real endpoint 1/3",
            "01 42 00 01 FF 03 FF 00 01 FF 01 FF 00 FF 01 FF 00 FF 01 FF 41 35 FF 40 FF 40 FF \
             40 FF 00",
        ),
        (
            "the imaginary endpoint 3 in 1 bit",
            "01 42 00 FF 01 FF 00 FF 01 FF 00 FF 01 FF 00 03 FF 01 FF 41 35 FF 40 FF 40 FF 01 \
             FF 00",
        ),
        (
            "an imaginary ball of 0 bits",
            "01 42 00 FF 01 FF 00 FF 01 FF 00 FF 01 FF 00 FF 01 FF 41 35 FF 40 FF 40 FF FF 00",
        ),
    ]);
}

#[test]
fn rounded_values_that_rounding_does_not_give_are_rejected_last() {
    assert_rejected_last(&[
        (
            "1/3 is no binary fraction",
            "01 43 00 01 FF 03 FF 00 35 FF 00",
        ),
        ("5 in 2 bits", "01 43 00 05 FF 01 FF 00 02 FF 01"),
        ("a zero below its value", "01 43 00 FF 01 FF 02 35 FF 00"),
        ("a zero above its value", "01 43 00 FF 01 FF 00 35 FF 02"),
        (
            "1/2 rounded down to above",
            "01 43 00 01 FF 02 FF 02 35 FF 02",
        ),
        (
            "1/2 rounded up to below",
            "01 43 00 01 FF 02 FF 01 35 FF 00",
        ),
        (
            "1/2 rounded to 0 to above",
            "01 43 00 01 FF 02 FF 03 35 FF 02",
        ),
        (
            "-1/2 rounded to 0 to below",
            "01 43 01 01 FF 02 FF 03 35 FF 00",
        ),
        (
            "1/2 rounded away to below",
            "01 43 00 01 FF 02 FF 04 35 FF 00",
        ),
        (
            "-1/2 rounded away to above",
            "01 43 01 01 FF 02 FF 04 35 FF 02",
        ),
    ]);
    // 6 = 3 * 2 has 2 bits without the zero bit at its end, and 1/4 has 1.
    for bytes in [
        "01 43 00 06 FF 01 FF 00 02 FF 01",
        "01 43 00 01 FF 04 FF 02 01 FF 00",
        "01 43 01 01 FF 02 FF 04 35 FF 00",
        "01 43 01 01 FF 02 FF 03 35 FF 02",
    ] {
        check_round_trip(&decoded(&hex(bytes)));
    }
}

#[test]
fn conditions_that_show_in_the_fields_come_before_the_limits_of_later_fields() {
    let limits = Limits::new().with_max_integer_bits(64).with_max_nodes(0);
    for (reason, bytes) in [
        ("settings of 0 bits", "01 40 FF"),
        ("a rounded value of 0 bits", "01 43 00 01 FF 02 FF 00 FF"),
        (
            "endpoints out of order, and 100 working bits",
            "01 41 00 01 FF 01 FF 00 FF 01 FF 41 35 FF 64 FF 40 FF 00",
        ),
        (
            "requested bits of 0",
            "01 41 00 FF 01 FF 00 01 FF 01 FF 41 FF 64 FF 40 FF 00",
        ),
        (
            "working bits below the requested bits, and a ball of 100 bits",
            "01 41 00 FF 01 FF 00 01 FF 01 FF 41 35 FF 34 FF 64 FF 00",
        ),
        (
            "imaginary endpoints out of order",
            "01 42 00 FF 01 FF 00 01 FF 01 FF 00 01 FF 01 FF 00 FF 01 FF 41 35 FF 64 FF",
        ),
    ] {
        let result = decode_value(&hex(bytes), &mut context_with(limits));
        assert_eq!(fault(result), FaultKind::InvalidEncoding, "{reason}");
    }
}

#[test]
fn all_four_endpoints_are_read_before_their_order_is_checked() {
    // The real endpoints 1 and 0 are out of order, and the numerator 4 of the
    // lower imaginary endpoint has 3 bits.
    let bytes = hex("01 42 00 01 FF 01 FF 00 FF 01 FF 00 04 FF 01 FF");
    let context = &mut context_with(Limits::new().with_max_integer_bits(2));
    let result = decode_value(&bytes, context);
    assert_eq!(exceeded_field(result), LimitField::IntegerBits);
    let bytes = hex("01 42 00 01 FF 01 FF 00 FF 01 FF 00 FF 01 FF 00 FF 01 FF");
    assert_rejected(&bytes, FaultKind::InvalidEncoding);
}

#[test]
fn comparing_the_endpoints_needs_no_wider_integers_than_they_have() {
    // $2/3 \le 3/2$ compares 4 with 9, which has 4 bits; 3 is no binary
    // denominator, so the value is rejected, and not for a limit.
    let bytes = hex("01 41 00 02 FF 03 FF 00 03 FF 02 FF 41 01 FF 01 FF 01 FF 00");
    let context = &mut context_with(Limits::new().with_max_integer_bits(2));
    let result = decode_value(&bytes, context);
    assert_eq!(fault(result), FaultKind::InvalidEncoding);
}

#[test]
fn the_fixed_widths_of_numerical_fields_hold_under_every_limit() {
    // $2^{32}$ and $2^{64}$ in base 255.
    let wide = "01 04 06 04 01 FF";
    let widest = "01 08 1C 38 46 38 1C 08 01 FF";
    let generous = Limits::new().with_max_integer_bits(1 << 40);
    let precision = |bits: &str, initial: &str, maximum: &str, iterations: &str| {
        format!("01 40 {bits} 00 00 FF 01 FF 00 01 FF 02 FF {initial} {maximum} {iterations}")
    };
    for bytes in [
        precision(wide, "FF", "FF", "64 FF"),
        precision("28 FF", wide, "10 FF", "64 FF"),
        precision("28 FF", "08 FF", wide, "64 FF"),
        precision("28 FF", "08 FF", "10 FF", widest),
        format!("01 43 00 01 FF 02 FF 00 {wide} 00"),
        format!("01 41 00 FF 01 FF 00 FF 01 FF 41 35 FF {wide}"),
        format!("01 41 00 FF 01 FF 00 FF 01 FF 41 35 FF 40 FF {wide}"),
    ] {
        let result = decode_value(&hex(&bytes), &mut context_with(generous));
        assert_eq!(exceeded_field(result), LimitField::IntegerBits, "{bytes}");
    }
    // The bits 1 and the maximum guard $2^{32} - 2$ together are the width, and
    // the initial guard has no other limit than its own width.
    let guard = "00 04 06 04 01 FF";
    let bytes = precision("01 FF", guard, "FE 03 06 04 01 FF", "FF");
    let result = decode_value(&hex(&bytes), &mut context_with(generous));
    assert_eq!(fault(result), FaultKind::InvalidEncoding);
    let bytes = precision("01 FF", "FF", "FE 03 06 04 01 FF", "FF");
    let context = &mut context_with(generous);
    let copy = decode_value(&hex(&bytes), context).unwrap();
    let precision = copy.downcast_atom::<Precision>().unwrap();
    assert_eq!(precision.max_guard_bits(), u32::MAX - 1);
    assert_eq!(encode_value(&copy, context).unwrap(), hex(&bytes));
    let narrow = &mut context_with(Limits::new().with_max_integer_bits(56));
    decode_value(&hex(SETTINGS), narrow).unwrap();
    let narrow = &mut context_with(Limits::new().with_max_integer_bits(55));
    let result = decode_value(&hex(SETTINGS), narrow);
    assert_eq!(exceeded_field(result), LimitField::IntegerBits);
}
