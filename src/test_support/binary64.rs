//! The exact oracle of the binary64 path.
//!
//! A bit pattern is decoded into its datum from the sign, exponent and
//! fraction fields, independently of `BigRational::from_float` and of the code
//! under test. The exact models of the operations give the IEEE 754 result
//! before rounding, with the special values and zero signs of the binary64
//! contract (`docs/components/binary64/contract.md`), and the reference
//! rounding rounds a nonzero rational to a pattern in exact integer arithmetic
//! over the whole exponent range, subnormal values and overflow included.
//! Nothing here computes with `f64`.

use num_bigint::BigInt;
use num_rational::BigRational as Rational;
use num_traits::{One, Signed, Zero};
use std::cmp::Ordering;

const SIGN: u64 = 0x8000_0000_0000_0000;
const INFINITY: u64 = 0x7ff0_0000_0000_0000;
const MAX_FINITE: u64 = 0x7fef_ffff_ffff_ffff;
const FRACTION: u64 = 0x000f_ffff_ffff_ffff;
const HIDDEN: u64 = 0x0010_0000_0000_0000;

/// The pattern the oracle gives for a NaN result. NaN results are compared by
/// class only, so any NaN pattern would do.
pub(crate) const NAN: u64 = 0x7ff8_0000_0000_0000;

/// Exponent of the scale at which `exact_sqrt` takes the integer square root.
/// Every square root of a finite positive datum is at least 2^-537, so its
/// rounding boundaries are multiples of 2^-590, a multiple of 2^-600.
const SQRT_SCALE: u64 = 600;

/// The datum that a bit pattern encodes. Every NaN decodes to the same datum,
/// so two patterns decode equally exactly when they are identical data.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Datum {
    Nan,
    Infinite {
        negative: bool,
    },
    Zero {
        negative: bool,
    },
    /// A finite nonzero value.
    Finite(Rational),
}

/// The exact result of an operation before rounding, as IEEE 754 defines it.
/// A zero carries the sign that rounding to nearest gives it.
#[derive(Clone, Debug)]
pub(crate) enum Exact {
    Nan,
    Infinite {
        negative: bool,
    },
    Zero {
        negative: bool,
    },
    /// A nonzero real.
    Value(Rational),
}

/// A rounding direction of the reference rounding.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Mode {
    /// To nearest, ties to even.
    Nearest,
    /// Toward negative infinity.
    Down,
    /// Toward positive infinity.
    Up,
    /// To nearest, ties to odd: not a rounding of the path, only the fault of
    /// the negative tests.
    NearestTiesToOdd,
}

/// `2^exponent`.
pub(crate) fn power_of_two(exponent: i64) -> Rational {
    let magnitude = BigInt::one() << exponent.unsigned_abs();
    if exponent < 0 {
        Rational::new(BigInt::one(), magnitude)
    } else {
        Rational::from_integer(magnitude)
    }
}

/// The datum of the pattern `bits`. The value of a finite nonzero datum is
/// `f * 2^-1074` for the exponent field 0 and `(2^52 + f) * 2^(e - 1075)` for
/// the exponent field `e` from 1 to 2046, with the fraction field `f`.
pub(crate) fn decode(bits: u64) -> Datum {
    let negative = bits & SIGN != 0;
    let exponent = (bits >> 52) & 0x7ff;
    let fraction = bits & FRACTION;
    if exponent == 0x7ff {
        return if fraction == 0 {
            Datum::Infinite { negative }
        } else {
            Datum::Nan
        };
    }
    if exponent == 0 && fraction == 0 {
        return Datum::Zero { negative };
    }
    let (significand, power) = if exponent == 0 {
        (fraction, -1074)
    } else {
        let field = i64::try_from(exponent).expect("an 11-bit field");
        (fraction | HIDDEN, field - 1075)
    };
    let magnitude = Rational::from_integer(BigInt::from(significand)) * power_of_two(power);
    Datum::Finite(if negative { -magnitude } else { magnitude })
}

/// Whether `bits` is a NaN pattern.
pub(crate) fn is_nan_pattern(bits: u64) -> bool {
    bits & !SIGN > INFINITY
}

/// Whether two patterns are the same datum, a NaN being compared by class
/// only.
pub(crate) fn same(expected: u64, actual: u64) -> bool {
    (is_nan_pattern(expected) && is_nan_pattern(actual)) || expected == actual
}

/// `numerator / denominator` compared with `2^exponent`, for positive
/// integers.
fn compare_with_power(numerator: &BigInt, denominator: &BigInt, exponent: i64) -> Ordering {
    if exponent >= 0 {
        numerator.cmp(&(denominator << exponent.unsigned_abs()))
    } else {
        (numerator << exponent.unsigned_abs()).cmp(denominator)
    }
}

/// The pattern of `value`, which must not be zero, rounded in `mode`.
///
/// The binade `2^e <= |value| < 2^(e + 1)` is found by exact comparison, the
/// quantum exponent is `max(e - 52, -1074)`, and one division with remainder
/// gives the significand and the side of the half-way point. A carry to
/// `2^53` moves to the next binade; an exponent beyond the format overflows to
/// the infinity or to the largest finite value, by direction, and a value that
/// rounds to zero gives the zero of its own sign.
pub(crate) fn round(value: &Rational, mode: Mode) -> u64 {
    assert!(
        !value.is_zero(),
        "the reference rounding takes a nonzero value"
    );
    let negative = value.is_negative();
    let sign = if negative { SIGN } else { 0 };
    let numerator = value.numer().abs();
    let denominator = value.denom().abs();
    let width = |integer: &BigInt| i64::try_from(integer.bits()).expect("a bit count");
    let mut binade = width(&numerator) - width(&denominator);
    if compare_with_power(&numerator, &denominator, binade) == Ordering::Less {
        binade -= 1;
    }
    let mut quantum = (binade - 52).max(-1074);
    let (scaled, divisor) = if quantum >= 0 {
        (numerator, denominator << quantum.unsigned_abs())
    } else {
        (numerator << quantum.unsigned_abs(), denominator)
    };
    let mut significand = &scaled / &divisor;
    let remainder = &scaled % &divisor;
    let half = (&remainder * BigInt::from(2)).cmp(&divisor);
    let odd = (&significand % BigInt::from(2)).is_one();
    let increment = match mode {
        Mode::Nearest => half == Ordering::Greater || (half == Ordering::Equal && odd),
        Mode::NearestTiesToOdd => half == Ordering::Greater || (half == Ordering::Equal && !odd),
        Mode::Down => !remainder.is_zero() && negative,
        Mode::Up => !remainder.is_zero() && !negative,
    };
    if increment {
        significand += 1;
    }
    if significand == BigInt::from(2 * HIDDEN) {
        significand = BigInt::from(HIDDEN);
        quantum += 1;
    }
    if quantum > 971 {
        let away = match mode {
            Mode::Nearest | Mode::NearestTiesToOdd => true,
            Mode::Down => negative,
            Mode::Up => !negative,
        };
        return sign | if away { INFINITY } else { MAX_FINITE };
    }
    let significand = u64::try_from(&significand).expect("at most 53 bits");
    if significand < HIDDEN {
        assert_eq!(quantum, -1074, "only the lowest binade is subnormal");
        return sign | significand;
    }
    let field = u64::try_from(quantum + 1075).expect("a normal exponent field");
    sign | field << 52 | (significand - HIDDEN)
}

/// The pattern of `exact` rounded in `mode`; `NAN` for a NaN.
pub(crate) fn rounded(exact: &Exact, mode: Mode) -> u64 {
    match exact {
        Exact::Nan => NAN,
        Exact::Infinite { negative } => sign_of(*negative) | INFINITY,
        Exact::Zero { negative } => sign_of(*negative),
        Exact::Value(value) => round(value, mode),
    }
}

fn sign_of(negative: bool) -> u64 {
    if negative { SIGN } else { 0 }
}

/// Whether a datum that is not NaN is negative, by its sign.
fn is_negative(datum: &Datum) -> bool {
    match datum {
        Datum::Nan => false,
        Datum::Infinite { negative } | Datum::Zero { negative } => *negative,
        Datum::Finite(value) => value.is_negative(),
    }
}

/// A sum of two nonzero reals; an exact zero of terms of opposite signs is
/// +0 under rounding to nearest.
fn nonzero_sum(sum: Rational) -> Exact {
    if sum.is_zero() {
        Exact::Zero { negative: false }
    } else {
        Exact::Value(sum)
    }
}

/// The exact sum of `x`, an exact product or a decoded datum, and the datum `y`.
fn sum(x: Exact, y: Datum) -> Exact {
    match (x, y) {
        (Exact::Nan, _) | (_, Datum::Nan) => Exact::Nan,
        (Exact::Infinite { negative: p }, Datum::Infinite { negative: q }) => {
            if p == q {
                Exact::Infinite { negative: p }
            } else {
                Exact::Nan
            }
        }
        (Exact::Infinite { negative }, _) | (_, Datum::Infinite { negative }) => {
            Exact::Infinite { negative }
        }
        (Exact::Zero { negative: p }, Datum::Zero { negative: q }) => {
            Exact::Zero { negative: p && q }
        }
        (Exact::Zero { .. }, Datum::Finite(y)) => Exact::Value(y),
        (Exact::Value(x), Datum::Zero { .. }) => Exact::Value(x),
        (Exact::Value(x), Datum::Finite(y)) => nonzero_sum(x + y),
    }
}

/// The datum `x` as an exact result.
fn exact_datum(x: Datum) -> Exact {
    match x {
        Datum::Nan => Exact::Nan,
        Datum::Infinite { negative } => Exact::Infinite { negative },
        Datum::Zero { negative } => Exact::Zero { negative },
        Datum::Finite(value) => Exact::Value(value),
    }
}

/// The exact result of `a + b`. A sum of two zeros of the same sign has that
/// sign, and every other exact zero is +0.
pub(crate) fn exact_add(a: u64, b: u64) -> Exact {
    sum(exact_datum(decode(a)), decode(b))
}

/// The exact result of `a - b`, the sum of `a` and the negation of `b`.
pub(crate) fn exact_sub(a: u64, b: u64) -> Exact {
    exact_add(a, b ^ SIGN)
}

/// The exact result of `a * b`, with the sign of the product rule also for a
/// zero or an infinity; `inf * 0` is NaN.
pub(crate) fn exact_mul(a: u64, b: u64) -> Exact {
    let (x, y) = (decode(a), decode(b));
    let negative = is_negative(&x) != is_negative(&y);
    match (x, y) {
        (Datum::Nan, _) | (_, Datum::Nan) => Exact::Nan,
        (Datum::Infinite { .. }, Datum::Zero { .. })
        | (Datum::Zero { .. }, Datum::Infinite { .. }) => Exact::Nan,
        (Datum::Infinite { .. }, _) | (_, Datum::Infinite { .. }) => Exact::Infinite { negative },
        (Datum::Zero { .. }, _) | (_, Datum::Zero { .. }) => Exact::Zero { negative },
        (Datum::Finite(x), Datum::Finite(y)) => Exact::Value(x * y),
    }
}

/// The exact result of `a / b`, with the sign of the product rule; `0 / 0` and
/// `inf / inf` are NaN, a nonzero value divided by a zero is an infinity, and
/// a finite value divided by an infinity is a zero.
pub(crate) fn exact_div(a: u64, b: u64) -> Exact {
    let (x, y) = (decode(a), decode(b));
    let negative = is_negative(&x) != is_negative(&y);
    match (x, y) {
        (Datum::Nan, _) | (_, Datum::Nan) => Exact::Nan,
        (Datum::Infinite { .. }, Datum::Infinite { .. })
        | (Datum::Zero { .. }, Datum::Zero { .. }) => Exact::Nan,
        (Datum::Infinite { .. }, _) | (_, Datum::Zero { .. }) => Exact::Infinite { negative },
        (_, Datum::Infinite { .. }) | (Datum::Zero { .. }, _) => Exact::Zero { negative },
        (Datum::Finite(x), Datum::Finite(y)) => Exact::Value(x / y),
    }
}

/// The exact result of `a * b + c` with one rounding: the exact product, then
/// the exact sum with `c`. A zero product keeps the sign of the product rule,
/// so the zero rules of the sum apply to it.
pub(crate) fn exact_fma(a: u64, b: u64, c: u64) -> Exact {
    sum(exact_mul(a, b), decode(c))
}

/// The square root of `a`: NaN for a negative value and for -inf, the zero of
/// the operand's sign for a zero, and for a finite positive value a rational
/// that every rounding direction maps to the same datum as the square root.
///
/// That rational is `r / 2^600` when `r = isqrt(value * 2^1200)` is exact, and
/// `(2r + 1) / 2^601` otherwise: it lies strictly between the same multiples
/// of 2^-600 as the square root, and no rounding boundary lies between them.
pub(crate) fn exact_sqrt(a: u64) -> Exact {
    match decode(a) {
        Datum::Nan | Datum::Infinite { negative: true } => Exact::Nan,
        Datum::Infinite { negative: false } => Exact::Infinite { negative: false },
        Datum::Zero { negative } => Exact::Zero { negative },
        Datum::Finite(value) if value.is_negative() => Exact::Nan,
        Datum::Finite(value) => {
            let shifted = value.numer() << (2 * SQRT_SCALE);
            assert!(
                (&shifted % value.denom()).is_zero(),
                "the denominator of a datum divides 2^1074"
            );
            let scaled = shifted / value.denom();
            let root = scaled.sqrt();
            let unit = BigInt::one() << SQRT_SCALE;
            Exact::Value(if &root * &root == scaled {
                Rational::new(root, unit)
            } else {
                Rational::new(root * 2 + 1, unit * 2)
            })
        }
    }
}

/// Converts a `num_rational::BigRational` to a kalyx `Rational` under an ample
/// test context.
pub(crate) fn from_big(value: &Rational) -> crate::number::Rational {
    let mut ctx = crate::Context::new(
        crate::Limits::new()
            .with_max_integer_bits(32_768)
            .with_max_work(500_000_000),
        crate::context::CancelFlag::new(),
    );
    let parse_int = |s: &str, ctx: &mut crate::Context| -> crate::number::Rational {
        if let Some(rest) = s.strip_prefix('-') {
            crate::number::Rational::parse_decimal(rest, ctx)
                .unwrap()
                .negate(ctx)
                .unwrap()
        } else {
            crate::number::Rational::parse_decimal(s, ctx).unwrap()
        }
    };
    let n = parse_int(&value.numer().to_string(), &mut ctx);
    let d = parse_int(&value.denom().to_string(), &mut ctx);
    n.divide(&d, &mut ctx).unwrap()
}

/// Converts a kalyx `Rational` to a `num_rational::BigRational`.
pub(crate) fn to_big(value: &crate::number::Rational) -> Rational {
    let n: BigInt = value.numerator().to_string().parse().unwrap();
    let d: BigInt = value.denominator().to_string().parse().unwrap();
    Rational::new(n, d)
}

/// Fixed test clock for deterministic deadline checks.
#[derive(Clone, Copy, Debug)]
pub(crate) struct FixedClock(pub(crate) u64);

impl crate::context::Clock for FixedClock {
    fn now(&mut self) -> u64 {
        self.0
    }

    fn fork(&self) -> Box<dyn crate::context::Clock> {
        Box::new(*self)
    }
}

/// Cancellation probe that trips after `cancel_after` observations.
#[derive(Clone, Debug)]
pub(crate) struct CountingProbe {
    polls: std::sync::Arc<std::sync::atomic::AtomicU64>,
    cancel_after: u64,
}

impl CountingProbe {
    pub(crate) fn after(cancel_after: u64) -> Self {
        Self {
            polls: std::sync::Arc::new(std::sync::atomic::AtomicU64::new(0)),
            cancel_after,
        }
    }

    pub(crate) fn polls(&self) -> u64 {
        self.polls.load(std::sync::atomic::Ordering::SeqCst)
    }
}

impl crate::context::CancelProbe for CountingProbe {
    fn is_cancelled(&mut self) -> bool {
        let poll = self.polls.fetch_add(1, std::sync::atomic::Ordering::SeqCst) + 1;
        poll > self.cancel_after
    }

    fn fork(&self) -> Box<dyn crate::context::CancelProbe> {
        Box::new(self.clone())
    }
}
