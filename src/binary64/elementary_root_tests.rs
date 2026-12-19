//! Acceptance tests for the principal root scalar kernel.

use num_rational::BigRational as BigRat;
use num_traits::Signed;

use super::elementary::{evaluate, evaluate_root};
use super::{Binary64, is_nan};
use crate::context::CancelFlag;
use crate::numerical::RealBall;
use crate::test_support::binary64::{Datum, decode, from_big, power_of_two, to_big};
use crate::{Context, Limits};

const SIGN: u64 = 1 << 63;
const INF: u64 = 0x7ff0_0000_0000_0000;
const ONE: u64 = 0x3ff0_0000_0000_0000;

fn value(input: u64, degree: u32) -> u64 {
    let estimate = evaluate_root(b"rootn", Binary64::from_bits(input), degree).unwrap();
    let expected_units = match degree {
        1 => 0,
        2 => 1,
        _ => 32,
    };
    assert_eq!(estimate.relative_error_units(), expected_units);
    estimate.value().to_bits()
}

fn finite(raw: u64) -> BigRat {
    match decode(raw) {
        Datum::Finite(x) => x,
        _ => panic!("expected a nonzero finite bit pattern {raw:016x}"),
    }
}

fn within_bound(y: &BigRat, target: &BigRat) {
    assert!((y - target).abs() <= power_of_two(-48) * target.abs());
}

#[test]
fn principal_root_uses_the_registered_arity_and_degree() {
    let input = Binary64::from_bits(ONE);
    assert!(evaluate(b"rootn", input).is_none());
    assert!(evaluate_root(b"rootn", input, 0).is_none());
    for name in [b"sqrt".as_slice(), b"atan", b"unknown"] {
        assert!(evaluate_root(name, input, 3).is_none());
    }
    for raw in [0, SIGN, ONE, SIGN | ONE, 1, INF, SIGN | INF, INF | 3] {
        assert_eq!(value(raw, 1), raw);
        let actual = Binary64::from_bits(value(raw, 2));
        let expected = evaluate(b"sqrt", Binary64::from_bits(raw)).unwrap();
        assert!(
            actual.to_bits() == expected.value().to_bits()
                || (is_nan(actual) && is_nan(expected.value()))
        );
    }
}

#[test]
fn principal_root_preserves_real_branch_and_special_values() {
    for degree in [3, 4, 31, 32, u32::MAX - 1, u32::MAX] {
        assert_eq!(value(0, degree), 0);
        assert_eq!(value(SIGN, degree), if degree % 2 == 1 { SIGN } else { 0 });
        assert_eq!(value(ONE, degree), ONE);
        assert_eq!(value(INF, degree), INF);
        for raw in [SIGN | 1, SIGN | ONE, SIGN | INF, INF | 1, SIGN | INF | 5] {
            assert!(is_nan(Binary64::from_bits(value(raw, degree))));
        }
    }
}

#[test]
fn principal_root_fixture_checks_fixed_bits_and_both_directed_bounds() {
    for line in include_str!("../../tests/fixtures/binary64-principal-root.tsv").lines() {
        if line.starts_with('#') {
            continue;
        }
        let mut fields = line.split('\t');
        let hex = |s: &str| u64::from_str_radix(s, 16).unwrap();
        let input = hex(fields.next().unwrap());
        let degree = fields.next().unwrap().parse().unwrap();
        let expected = hex(fields.next().unwrap());
        let lower = hex(fields.next().unwrap());
        let upper = hex(fields.next().unwrap());
        assert!(fields.next().is_none());
        let y = value(input, degree);
        assert_eq!(y, expected, "{input:016x} degree {degree}");
        assert!((0x0010_0000_0000_0000..INF).contains(&y));
        assert!((lower..=lower + 1).contains(&upper));
        let y = finite(y);
        within_bound(&y, &finite(lower));
        within_bound(&y, &finite(upper));
    }
}

#[test]
fn principal_root_matches_the_independent_rational_root_enclosure() {
    let mut ctx = Context::new(
        Limits::new()
            .with_max_integer_bits(32_768)
            .with_max_work(100_000_000),
        CancelFlag::new(),
    );
    for raw in [
        ONE - 1,
        ONE + 1,
        ONE,
        0x4000_0000_0000_0000,
        0x4020_0000_0000_0000,
    ] {
        let x = finite(raw);
        let kalyx_x = from_big(&x);
        let point = RealBall::from_rational(&kalyx_x, 192, &mut ctx).unwrap();
        assert_eq!(point.lower(), &kalyx_x);
        assert_eq!(point.upper(), &kalyx_x);
        for degree in [3, 4, 7, 17] {
            let reference = point
                .root(degree, 192, &mut ctx)
                .unwrap()
                .into_value()
                .unwrap();
            let y = finite(value(raw, degree));
            within_bound(&y, &to_big(reference.lower()));
            within_bound(&y, &to_big(reference.upper()));
        }
    }
}
