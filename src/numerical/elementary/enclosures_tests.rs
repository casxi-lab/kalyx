//! All 20 elementary enclosure tests ported from the frozen integration suite.
//!
//! Placed as a crate-internal test module because `numerical` remains
//! `pub(crate)` until the public numerical evaluation entry lands in a later
//! change of release 0.3. The independent `reference` oracle computes fixed-
//! point rational brackets without floating point or library kernels.

use super::*;
use crate::context::CancelFlag;
use crate::{ErrorKind, LimitId, Limits};

fn context() -> Context {
    Context::new(Limits::new().with_max_work(500_000_000), CancelFlag::new())
}

fn q(numerator: i64, denominator: i64) -> Rational {
    Rational::new(
        Integer::from(numerator),
        Integer::from(denominator),
        &mut context(),
    )
    .unwrap()
}

/// Converts a `num_rational::BigRational` to a kalyx `Rational`.
fn from_big(value: &num_rational::BigRational) -> Rational {
    let num = value.numer().to_string();
    let den = value.denom().to_string();
    let c = &mut context();
    let parse_int = |s: &str, ctx: &mut Context| -> Rational {
        if let Some(rest) = s.strip_prefix('-') {
            Rational::parse_decimal(rest, ctx)
                .unwrap()
                .negate(ctx)
                .unwrap()
        } else {
            Rational::parse_decimal(s, ctx).unwrap()
        }
    };
    let n = parse_int(&num, c);
    let d = parse_int(&den, c);
    n.divide(&d, c).unwrap()
}

/// Converts a kalyx `Rational` to a `num_rational::BigRational`.
fn to_big(value: &Rational) -> num_rational::BigRational {
    let n: num_bigint::BigInt = value.numerator().to_string().parse().unwrap();
    let d: num_bigint::BigInt = value.denominator().to_string().parse().unwrap();
    num_rational::BigRational::new(n, d)
}

/// A rational with the given decimal digits and power-of-ten scale.
fn decimal(digits: &str, scale: u32) -> Rational {
    let big = num_rational::BigRational::new(
        digits.parse().unwrap(),
        num_bigint::BigInt::from(10_u32).pow(scale),
    );
    from_big(&big)
}

fn ball(lower: Rational, upper: Rational) -> RealBall {
    RealBall::from_bounds(&lower, &upper, 64, &mut context()).unwrap()
}

/// The complex point `re + im*i` as a rectangle.
fn complex(re: i64, im: i64) -> ComplexBall {
    let c = &mut context();
    let part =
        |value: i64, ctx: &mut Context| RealBall::from_rational(&q(value, 1), 64, ctx).unwrap();
    ComplexBall::new(&part(re, c), &part(im, c), c).unwrap()
}

/// The value of a settled computation that must complete within its bound.
fn complete<T>(result: Result<Settled<T>>) -> T {
    result
        .unwrap()
        .into_value()
        .expect("the computation settled to a state instead of a value")
}

/// Whether `ball` meets the open interval `(below, above)`: necessary for it
/// to contain a value known to lie strictly inside that interval.
fn brackets(ball: &RealBall, below: &Rational, above: &Rational) -> bool {
    to_big(ball.lower()) < to_big(above) && to_big(ball.upper()) > to_big(below)
}

/// Adaptive working-precision harness mirroring the precision driver's guard
/// bits (`16, 32, 64, 128, 256` extra bits) until the enclosure width meets
/// `2^(1 - bits) * (1 + |mid|)`, so direct kernel tests verify both inclusion
/// and tight accuracy without looser tolerances.
fn eval_real_tight(
    bits: u32,
    kernel: impl Fn(u32, &mut Context) -> Result<Settled<RealBall>>,
) -> RealBall {
    let mut guard = 16_u32;
    loop {
        let work_bits = bits + guard;
        let c = &mut context();
        let value = complete(kernel(work_bits, c));
        let lo = to_big(value.lower());
        let hi = to_big(value.upper());
        let width = &hi - &lo;
        let mag = if !value.contains_zero() {
            num_traits::Signed::abs(&lo).min(num_traits::Signed::abs(&hi))
        } else {
            num_rational::BigRational::from_integer(0.into())
        };
        let unit =
            num_rational::BigRational::new(1.into(), num_bigint::BigInt::from(1_u32) << (bits - 1));
        let one = num_rational::BigRational::from_integer(1.into());
        if width <= &unit * (&mag + &one) || guard >= 256 {
            assert!(
                width <= unit * (mag + one),
                "enclosure width {width} exceeded target tolerance at {bits} bits (guard {guard}): {value}"
            );
            return value;
        }
        guard *= 2;
    }
}

fn eval_complex_tight(
    bits: u32,
    kernel: impl Fn(u32, &mut Context) -> Result<Settled<ComplexBall>>,
) -> ComplexBall {
    let mut guard = 16_u32;
    loop {
        let work_bits = bits + guard;
        let c = &mut context();
        let value = complete(kernel(work_bits, c));
        let r_lo = to_big(value.real().lower());
        let r_hi = to_big(value.real().upper());
        let i_lo = to_big(value.imaginary().lower());
        let i_hi = to_big(value.imaginary().upper());
        let width = (&r_hi - &r_lo).max(&i_hi - &i_lo);
        let r_mag = if value.real().contains_zero() {
            num_rational::BigRational::from_integer(0.into())
        } else {
            num_traits::Signed::abs(&r_lo).min(num_traits::Signed::abs(&r_hi))
        };
        let i_mag = if value.imaginary().contains_zero() {
            num_rational::BigRational::from_integer(0.into())
        } else {
            num_traits::Signed::abs(&i_lo).min(num_traits::Signed::abs(&i_hi))
        };
        let mag = r_mag.max(i_mag);
        let unit =
            num_rational::BigRational::new(1.into(), num_bigint::BigInt::from(1_u32) << (bits - 1));
        let one = num_rational::BigRational::from_integer(1.into());
        if width <= &unit * (&mag + &one) || guard >= 256 {
            assert!(
                width <= unit * (mag + one),
                "complex enclosure width {width} exceeded target tolerance at {bits} bits (guard {guard}): {value}"
            );
            return value;
        }
        guard *= 2;
    }
}

fn eval_real_function(
    function: &str,
    x: &Rational,
    work_bits: u32,
    c: &mut Context,
) -> Result<Settled<RealBall>> {
    let input = RealBall::from_rational(x, work_bits, c)?;
    match function {
        "sin" => input.enclose_sin(work_bits, 4_096, c),
        "cos" => input.enclose_cos(work_bits, 4_096, c),
        "tan" => input.enclose_tan(work_bits, 4_096, c),
        "exp" => input.enclose_exp(work_bits, 4_096, c),
        "atan" => input.enclose_atan(work_bits, 4_096, c),
        "asin" => input.enclose_asin(work_bits, 4_096, c),
        "acos" => input.enclose_acos(work_bits, 4_096, c),
        "log" => input.enclose_log(work_bits, 4_096, c),
        "sqrt" => input.root(2, work_bits, c),
        _ => panic!("unknown real function {function}"),
    }
}

fn eval_complex_function(
    function: &str,
    input: &ComplexBall,
    work_bits: u32,
    c: &mut Context,
) -> Result<Settled<ComplexBall>> {
    match function {
        "sin" => input.enclose_sin(work_bits, 4_096, c),
        "cos" => input.enclose_cos(work_bits, 4_096, c),
        "tan" => input.enclose_tan(work_bits, 4_096, c),
        "exp" => input.enclose_exp(work_bits, 4_096, c),
        "log" => input.enclose_log(work_bits, 4_096, c),
        "sqrt" => input.root(2, work_bits, 4_096, c),
        "rootn" => input.root(3, work_bits, 4_096, c),
        _ => panic!("unknown complex function {function}"),
    }
}

/// Independent fixed-point rational brackets of elementary function values,
/// ported verbatim from the frozen oracle without using floating point or
/// library kernels.
mod reference {
    use num_bigint::BigInt;
    use num_rational::BigRational;
    use num_traits::{One, Pow, Signed, Zero};

    pub type BigQ = BigRational;

    pub fn bq(numerator: i64, denominator: i64) -> BigQ {
        BigQ::new(numerator.into(), denominator.into())
    }

    #[derive(Clone, Debug)]
    pub struct Interval {
        pub lower: BigQ,
        pub upper: BigQ,
    }

    impl Interval {
        pub fn new(lower: BigQ, upper: BigQ) -> Self {
            assert!(lower <= upper, "reversed interval [{lower}, {upper}]");
            Self { lower, upper }
        }

        pub fn point(value: BigQ) -> Self {
            Self::new(value.clone(), value)
        }

        fn midpoint(&self) -> BigQ {
            (&self.lower + &self.upper) / bq(2, 1)
        }

        fn widen(&self, radius: &BigQ) -> Self {
            Self::new(&self.lower - radius, &self.upper + radius)
        }

        pub fn add(&self, other: &Self) -> Self {
            Self::new(&self.lower + &other.lower, &self.upper + &other.upper)
        }

        pub fn subtract(&self, other: &Self) -> Self {
            Self::new(&self.lower - &other.upper, &self.upper - &other.lower)
        }

        pub fn negate(&self) -> Self {
            Self::new(-&self.upper, -&self.lower)
        }

        pub fn multiply(&self, other: &Self) -> Self {
            let products = [
                &self.lower * &other.lower,
                &self.lower * &other.upper,
                &self.upper * &other.lower,
                &self.upper * &other.upper,
            ];
            let lower = products.iter().min().unwrap().clone();
            let upper = products.iter().max().unwrap().clone();
            Self::new(lower, upper)
        }

        pub fn divide(&self, other: &Self) -> Self {
            assert!(
                other.lower.is_positive() || other.upper.is_negative(),
                "divisor [{}, {}] contains zero",
                other.lower,
                other.upper
            );
            let reciprocal = Self::new(bq(1, 1) / &other.upper, bq(1, 1) / &other.lower);
            self.multiply(&reciprocal)
        }

        pub fn scale(&self, factor: &BigQ) -> Self {
            self.multiply(&Self::point(factor.clone()))
        }

        pub fn inside(&self, lower: &BigQ, upper: &BigQ) -> bool {
            lower <= &self.lower && &self.upper <= upper
        }
    }

    fn series(first: &BigQ, ratio: impl Fn(u32) -> (BigInt, BigInt), precision: u32) -> Interval {
        let mut term = (first.numer() << precision) / first.denom();
        let mut error = BigInt::from(u8::from(!first.denom().is_one()));
        let mut sum = term.clone();
        let mut total = error.clone();
        for k in 1.. {
            let (numerator, denominator) = ratio(k);
            term = &term * &numerator / &denominator;
            let factor = (numerator.abs() + &denominator - 1u8) / &denominator;
            error = &error * factor + 1u8;
            if term.is_zero() && numerator.abs() * 2u8 <= denominator {
                total += &error * 2u8;
                break;
            }
            sum += &term;
            total += &error;
        }
        let unit = BigQ::from_integer(BigInt::one() << precision);
        Interval::new(
            BigQ::from_integer(&sum - &total) / &unit,
            BigQ::from_integer(&sum + &total) / &unit,
        )
    }

    fn parts(t: &BigQ) -> (BigInt, BigInt) {
        assert!(t.abs() <= bq(16, 1), "argument {t} beyond the series range");
        (t.numer().clone(), t.denom().clone())
    }

    pub fn exp(t: &BigQ, bits: u32) -> Interval {
        if t.is_zero() {
            return Interval::point(bq(1, 1));
        }
        let (numerator, denominator) = parts(t);
        series(
            &bq(1, 1),
            |k| (numerator.clone(), &denominator * k),
            bits + 64,
        )
    }

    pub fn sin(t: &BigQ, bits: u32) -> Interval {
        if t.is_zero() {
            return Interval::point(bq(0, 1));
        }
        let (numerator, denominator) = parts(t);
        let (square, scale) = (-(&numerator * &numerator), &denominator * &denominator);
        series(
            t,
            |k| (square.clone(), &scale * (2 * k) * (2 * k + 1)),
            bits + 64,
        )
    }

    pub fn cos(t: &BigQ, bits: u32) -> Interval {
        if t.is_zero() {
            return Interval::point(bq(1, 1));
        }
        let (numerator, denominator) = parts(t);
        let (square, scale) = (-(&numerator * &numerator), &denominator * &denominator);
        series(
            &bq(1, 1),
            |k| (square.clone(), &scale * (2 * k - 1) * (2 * k)),
            bits + 64,
        )
    }

    pub fn tan(t: &BigQ, bits: u32) -> Interval {
        sin(t, bits + 8).divide(&cos(t, bits + 8))
    }

    fn atan_series(t: &BigQ, bits: u32) -> Interval {
        assert!(t.abs() <= bq(1, 2));
        let (numerator, denominator) = (t.numer(), t.denom());
        let (square, scale) = (-(numerator * numerator), denominator * denominator);
        series(
            t,
            |k| (&square * (2 * k - 1), &scale * (2 * k + 1)),
            bits + 64,
        )
    }

    pub fn pi(bits: u32) -> Interval {
        static PI: std::sync::OnceLock<Interval> = std::sync::OnceLock::new();
        assert!(bits <= 480);
        PI.get_or_init(|| {
            let a = atan_series(&bq(1, 5), 512).scale(&bq(16, 1));
            a.subtract(&atan_series(&bq(1, 239), 512).scale(&bq(4, 1)))
        })
        .clone()
    }

    pub fn atan(t: &BigQ, bits: u32) -> Interval {
        if t.is_negative() {
            atan(&-t, bits).negate()
        } else if t <= &bq(1, 2) {
            atan_series(t, bits)
        } else if t <= &bq(2, 1) {
            let reduced = (t - bq(1, 1)) / (t + bq(1, 1));
            pi(bits + 4)
                .scale(&bq(1, 4))
                .add(&atan_series(&reduced, bits + 4))
        } else {
            let inverse = atan_series(&(bq(1, 1) / t), bits + 4);
            pi(bits + 4).scale(&bq(1, 2)).subtract(&inverse)
        }
    }

    pub fn argument(x: &BigQ, y: &BigQ, bits: u32) -> Interval {
        assert!(!(x.is_zero() && y.is_zero()), "argument of zero");
        if x.is_zero() {
            let half = pi(bits).scale(&bq(1, 2));
            return if y.is_positive() { half } else { half.negate() };
        }
        let base = atan(&(y / x), bits);
        if x.is_positive() {
            base
        } else if y.is_negative() {
            base.subtract(&pi(bits))
        } else {
            base.add(&pi(bits))
        }
    }

    pub fn root(t: &BigQ, n: u32, bits: u32) -> Interval {
        assert!(!t.is_negative());
        let scaled = t * BigQ::from_integer(BigInt::one() << (n * bits));
        let low = scaled.floor().to_integer().nth_root(n);
        let ceiling = scaled.ceil().to_integer();
        let mut high = ceiling.nth_root(n);
        if Pow::pow(&high, n) < ceiling {
            high += 1u8;
        }
        let unit = BigQ::from_integer(BigInt::one() << bits);
        Interval::new(
            BigQ::from_integer(low) / &unit,
            BigQ::from_integer(high) / &unit,
        )
    }

    fn sqrt_over(interval: &Interval, bits: u32) -> Interval {
        let lower = interval.lower.clone().max(bq(0, 1));
        Interval::new(
            root(&lower, 2, bits).lower,
            root(&interval.upper, 2, bits).upper,
        )
    }

    fn lipschitz(interval: &Interval, f: fn(&BigQ, u32) -> Interval, bits: u32) -> Interval {
        let radius = (&interval.upper - &interval.lower) / bq(2, 1);
        f(&interval.midpoint(), bits).widen(&radius)
    }

    fn reduced(t: &BigQ, bits: u32) -> Interval {
        let magnitude = t.numer().bits().saturating_sub(t.denom().bits()) as u32;
        let two_pi = pi(bits + magnitude + 8).scale(&bq(2, 1));
        let k = (t / two_pi.midpoint()).round();
        Interval::point(t.clone()).subtract(&two_pi.scale(&k))
    }

    pub fn sin_reduced(t: &BigQ, bits: u32) -> Interval {
        lipschitz(&reduced(t, bits), sin, bits)
    }

    pub fn cos_reduced(t: &BigQ, bits: u32) -> Interval {
        lipschitz(&reduced(t, bits), cos, bits)
    }

    pub type Complex = (Interval, Interval);

    fn hyperbolic(y: &BigQ, bits: u32) -> (Interval, Interval) {
        let (up, down) = (exp(y, bits + 8), exp(&-y, bits + 8));
        let half = bq(1, 2);
        (up.add(&down).scale(&half), up.subtract(&down).scale(&half))
    }

    pub fn complex_exp(x: &BigQ, y: &BigQ, bits: u32) -> Complex {
        let modulus = exp(x, bits + 8);
        (
            modulus.multiply(&cos(y, bits + 8)),
            modulus.multiply(&sin(y, bits + 8)),
        )
    }

    pub fn complex_sin(x: &BigQ, y: &BigQ, bits: u32) -> Complex {
        let (cosh, sinh) = hyperbolic(y, bits);
        (
            sin(x, bits + 8).multiply(&cosh),
            cos(x, bits + 8).multiply(&sinh),
        )
    }

    pub fn complex_cos(x: &BigQ, y: &BigQ, bits: u32) -> Complex {
        let (cosh, sinh) = hyperbolic(y, bits);
        (
            cos(x, bits + 8).multiply(&cosh),
            sin(x, bits + 8).multiply(&sinh).negate(),
        )
    }

    pub fn complex_tan(x: &BigQ, y: &BigQ, bits: u32) -> Complex {
        let (double_x, double_y) = (x * bq(2, 1), y * bq(2, 1));
        let (cosh, sinh) = hyperbolic(&double_y, bits + 8);
        let denominator = cos(&double_x, bits + 8).add(&cosh);
        (
            sin(&double_x, bits + 8).divide(&denominator),
            sinh.divide(&denominator),
        )
    }

    pub fn complex_sqrt(x: &BigQ, y: &BigQ, bits: u32) -> Complex {
        let modulus = root(&(x * x + y * y), 2, bits + 8);
        let (half, point) = (bq(1, 2), Interval::point(x.clone()));
        let real = sqrt_over(&modulus.add(&point).scale(&half), bits + 8);
        let imaginary = sqrt_over(&modulus.subtract(&point).scale(&half), bits + 8);
        let imaginary = if y.is_negative() {
            imaginary.negate()
        } else {
            imaginary
        };
        (real, imaginary)
    }

    pub fn complex_cube_root(x: &BigQ, y: &BigQ, bits: u32) -> Complex {
        let modulus = root(&(x * x + y * y), 6, bits + 8);
        let third = argument(x, y, bits + 8).scale(&bq(1, 3));
        (
            modulus.multiply(&lipschitz(&third, cos, bits + 8)),
            modulus.multiply(&lipschitz(&third, sin, bits + 8)),
        )
    }
}

/// Deterministic SplitMix64 generator for seeded tests.
struct Sequence(u64);

impl Sequence {
    fn new(seed: u64) -> Self {
        Self(seed)
    }

    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn next_in(&mut self, low: i64, high: i64) -> i64 {
        let span = (high - low) as u64 + 1;
        low + (self.next() % span) as i64
    }
}

mod examples {
    use super::*;

    #[test]
    fn ex1_interval_arithmetic_encloses_every_pointwise_result() {
        let c = &mut context();
        let x = RealBall::from_bounds(&q(-3, 2), &q(5, 4), 24, c).unwrap();
        let y = RealBall::from_bounds(&q(1, 4), &q(5, 2), 24, c).unwrap();
        let bounds = |b: RealBall| (b.lower().clone(), b.upper().clone());
        assert_eq!(bounds(x.add(&y, 24, c).unwrap()), (q(-5, 4), q(15, 4)));
        assert_eq!(bounds(x.subtract(&y, 24, c).unwrap()), (q(-4, 1), q(1, 1)));
        assert_eq!(
            bounds(x.multiply(&y, 24, c).unwrap()),
            (q(-15, 4), q(25, 8))
        );
        assert_eq!(bounds(complete(x.divide(&y, 24, c))), (q(-6, 1), q(5, 1)));
        assert_eq!(bounds(x.square(24, c).unwrap()), (q(0, 1), q(9, 4)));
        assert_eq!(
            bounds(x.subtract(&x, 24, c).unwrap()),
            (q(-11, 4), q(11, 4))
        );
        let product = x.multiply(&y, 24, c).unwrap();
        for i in 0..=8 {
            for j in 0..=8 {
                let a = q(-3, 2)
                    .add(&q(11, 4).multiply(&q(i, 8), c).unwrap(), c)
                    .unwrap();
                let b = q(1, 4)
                    .add(&q(9, 4).multiply(&q(j, 8), c).unwrap(), c)
                    .unwrap();
                let ab = a.multiply(&b, c).unwrap();
                assert!(product.contains(&ab, c).unwrap());
            }
        }
        assert_eq!(
            x.reciprocal(24, c).unwrap(),
            Settled::State(MathState::Undecided)
        );
        let zero = RealBall::from_rational(&q(0, 1), 24, c).unwrap();
        assert_eq!(
            zero.reciprocal(24, c).unwrap_err().kind(),
            ErrorKind::Fault(FaultKind::DivisionByZero)
        );
    }

    #[test]
    fn ex2_square_roots_bracket_on_a_binary_grid() {
        let c = &mut context();
        let two = RealBall::from_rational(&q(2, 1), 8, c).unwrap();
        let root = complete(two.root(2, 8, c));
        assert_eq!((root.lower(), root.upper()), (&q(181, 128), &q(91, 64)));
        let lo_sq = root.lower().multiply(root.lower(), c).unwrap();
        let hi_sq = root.upper().multiply(root.upper(), c).unwrap();
        assert!(!matches!(
            compare(&lo_sq, &q(2, 1), c).unwrap(),
            Ordering::Greater
        ));
        assert_eq!(compare(&hi_sq, &q(2, 1), c).unwrap(), Ordering::Greater);
        let square = RealBall::from_rational(&q(9, 4), 8, c).unwrap();
        let exact = complete(square.root(2, 8, c));
        assert!(exact.is_singleton());
        assert_eq!(exact.lower(), &q(3, 2));
        assert_eq!(
            ball(q(-2, 1), q(-1, 1)).root(2, 8, c).unwrap_err().kind(),
            ErrorKind::Fault(FaultKind::OutsideDomain)
        );
        assert_eq!(
            ball(q(-1, 1), q(1, 1)).root(2, 8, c).unwrap(),
            Settled::State(MathState::Undecided)
        );
    }

    #[test]
    fn ex3_pi_comes_from_machins_formula() {
        let c = &mut context();
        let double = |t: Rational, ctx: &mut Context| {
            let num = q(2, 1).multiply(&t, ctx).unwrap();
            let sq = t.multiply(&t, ctx).unwrap();
            let den = q(1, 1).subtract(&sq, ctx).unwrap();
            num.divide(&den, ctx).unwrap()
        };
        assert_eq!(double(q(1, 5), c), q(5, 12));
        assert_eq!(double(q(5, 12), c), q(120, 119));
        let (a, b) = (q(120, 119), q(1, 239));
        let diff = a.subtract(&b, c).unwrap();
        let denom = q(1, 1).add(&a.multiply(&b, c).unwrap(), c).unwrap();
        assert_eq!(diff.divide(&denom, c).unwrap(), q(1, 1));

        let pi = complete(RealBall::pi(64, 4096, c));
        assert!(brackets(
            &pi,
            &decimal("314159265358979323846", 20),
            &decimal("314159265358979323847", 20)
        ));
        let width = pi.width(c).unwrap();
        assert_eq!(
            compare(&width, &Rational::power_of_two_unchecked(false, 57), c).unwrap(),
            Ordering::Less,
            "{pi}"
        );
    }

    #[test]
    fn ex4_principal_branches_on_the_negative_real_axis() {
        let value = eval_complex_tight(64, |bits, ctx| {
            let neg_two = ComplexBall::from_rational(&q(-2, 1), bits, ctx)?;
            neg_two.enclose_log(bits, 4_096, ctx)
        });
        assert!(brackets(
            value.real(),
            &decimal("693147180559945309417", 21),
            &decimal("693147180559945309418", 21)
        ));
        assert!(brackets(
            value.imaginary(),
            &decimal("314159265358979323846", 20),
            &decimal("314159265358979323847", 20)
        ));

        let root = eval_complex_tight(64, |bits, ctx| {
            let neg_two = ComplexBall::from_rational(&q(-2, 1), bits, ctx)?;
            neg_two.root(2, bits, 4_096, ctx)
        });
        assert!(root.real().is_singleton() && root.real().contains_zero());
        let c = &mut context();
        let imaginary = root.imaginary();
        let lo_sq = imaginary.lower().multiply(imaginary.lower(), c).unwrap();
        let hi_sq = imaginary.upper().multiply(imaginary.upper(), c).unwrap();
        assert!(!matches!(
            compare(&lo_sq, &q(2, 1), c).unwrap(),
            Ordering::Greater
        ));
        assert!(!matches!(
            compare(&hi_sq, &q(2, 1), c).unwrap(),
            Ordering::Less
        ));
    }

    #[test]
    fn ex5_domain_edges_are_errors_or_unresolved() {
        let c = &mut context();
        assert_eq!(
            ball(q(-2, 1), q(-1, 1))
                .enclose_log(64, 4096, c)
                .unwrap_err()
                .kind(),
            ErrorKind::Fault(FaultKind::OutsideDomain)
        );
        assert_eq!(
            ball(q(-1, 1), q(1, 1)).enclose_log(64, 4096, c).unwrap(),
            Settled::State(MathState::Undecided)
        );
        assert_eq!(
            ball(q(2, 1), q(3, 1))
                .enclose_asin(64, 4096, c)
                .unwrap_err()
                .kind(),
            ErrorKind::Fault(FaultKind::OutsideDomain)
        );
        assert_eq!(
            ball(q(1, 2), q(2, 1)).enclose_asin(64, 4096, c).unwrap(),
            Settled::State(MathState::Undecided)
        );
        let origin = ComplexBall::from_rational(&q(0, 1), 64, c).unwrap();
        assert_eq!(
            origin.argument(64, 4096, c).unwrap_err().kind(),
            ErrorKind::Fault(FaultKind::OutsideDomain)
        );
    }

    #[test]
    fn ex6_wide_arguments_give_wide_but_valid_enclosures() {
        let c = &mut context();
        let sine = complete(ball(q(0, 1), q(100, 1)).enclose_sin(64, 4096, c));
        assert_eq!((sine.lower(), sine.upper()), (&q(-1, 1), &q(1, 1)));
        let cut =
            ComplexBall::new(&ball(q(-1, 1), q(-1, 1)), &ball(q(-1, 100), q(1, 100)), c).unwrap();
        let log = complete(cut.enclose_log(64, 4096, c));
        let pi_below = decimal("314159", 5);
        assert_eq!(
            compare(log.imaginary().lower(), &pi_below.negate(c).unwrap(), c).unwrap(),
            Ordering::Less
        );
        assert_eq!(
            compare(log.imaginary().upper(), &pi_below, c).unwrap(),
            Ordering::Greater
        );
    }
}

mod properties {
    use super::reference::{self, BigQ, Interval, bq};
    use super::*;

    const PRECISE: u32 = 192;

    #[test]
    fn interval_arithmetic_encloses_independent_exact_points() {
        let c = &mut context();
        let x = RealBall::from_bounds(&q(-3, 2), &q(7, 3), 24, c).unwrap();
        let y = RealBall::from_bounds(&q(1, 3), &q(5, 2), 24, c).unwrap();
        let add = x.add(&y, 24, c).unwrap();
        let mul = x.multiply(&y, 24, c).unwrap();
        let div = complete(x.divide(&y, 24, c));
        let x_span = q(7, 3).subtract(&q(-3, 2), c).unwrap();
        let y_span = q(5, 2).subtract(&q(1, 3), c).unwrap();
        for i in 0..=16 {
            for j in 0..=16 {
                let a = q(-3, 2)
                    .add(&x_span.multiply(&q(i, 16), c).unwrap(), c)
                    .unwrap();
                let b = q(1, 3)
                    .add(&y_span.multiply(&q(j, 16), c).unwrap(), c)
                    .unwrap();
                assert!(add.contains(&a.add(&b, c).unwrap(), c).unwrap());
                assert!(mul.contains(&a.multiply(&b, c).unwrap(), c).unwrap());
                assert!(div.contains(&a.divide(&b, c).unwrap(), c).unwrap());
            }
        }
        assert_eq!(
            x.reciprocal(24, c).unwrap(),
            Settled::State(MathState::Undecided)
        );
        let z = ComplexBall::new(&x, &y, c).unwrap();
        let inv = complete(z.reciprocal(24, c));
        let prod = z.multiply(&inv, 24, c).unwrap();
        assert!(prod.real().contains(&q(1, 1), c).unwrap());
        assert!(prod.imaginary().contains(&q(0, 1), c).unwrap());
        assert_eq!(x.square(24, c).unwrap().lower(), &q(0, 1));
        assert_eq!(x.abs(24, c).unwrap().lower(), &q(0, 1));
    }

    fn real_value_inside(
        function: &str,
        x: &BigQ,
        (lower, upper): (&BigQ, &BigQ),
        bits: u32,
    ) -> bool {
        let forward = |value: Interval| value.inside(lower, upper);
        let increasing = |inverse: fn(&BigQ, u32) -> Interval| {
            inverse(lower, bits).upper <= *x && *x <= inverse(upper, bits).lower
        };
        let half_turn = *lower >= bq(-3, 2) && *upper <= bq(3, 2);
        match function {
            "sin" => forward(reference::sin(x, bits)),
            "cos" => forward(reference::cos(x, bits)),
            "tan" => forward(reference::tan(x, bits)),
            "exp" => forward(reference::exp(x, bits)),
            "atan" => half_turn && increasing(reference::tan),
            "asin" => half_turn && increasing(reference::sin),
            "acos" => {
                *lower >= bq(0, 1)
                    && *upper <= bq(3, 1)
                    && reference::cos(upper, bits).upper <= *x
                    && *x <= reference::cos(lower, bits).lower
            }
            "log" => increasing(reference::exp),
            "sqrt" => {
                (*lower <= bq(0, 1) || lower * lower <= *x)
                    && *upper >= bq(0, 1)
                    && *x <= upper * upper
            }
            _ => panic!("no reference for {function}"),
        }
    }

    fn complex_value_inside(
        function: &str,
        (x, y): (&BigQ, &BigQ),
        enclosure: &ComplexBall,
        bits: u32,
    ) -> bool {
        let (r_lo, r_hi) = (
            to_big(enclosure.real().lower()),
            to_big(enclosure.real().upper()),
        );
        let (i_lo, i_hi) = (
            to_big(enclosure.imaginary().lower()),
            to_big(enclosure.imaginary().upper()),
        );
        let (re, im) = match function {
            "sin" => reference::complex_sin(x, y, bits),
            "cos" => reference::complex_cos(x, y, bits),
            "tan" => reference::complex_tan(x, y, bits),
            "exp" => reference::complex_exp(x, y, bits),
            "sqrt" => reference::complex_sqrt(x, y, bits),
            "rootn" => reference::complex_cube_root(x, y, bits),
            "log" => {
                let square = x * x + y * y;
                let double = |bound: &BigQ| reference::exp(&(bound * bq(2, 1)), bits);
                let argument = reference::argument(x, y, bits);
                return double(&r_lo).upper <= square
                    && square <= double(&r_hi).lower
                    && argument.inside(&i_lo, &i_hi);
            }
            _ => panic!("no reference for {function}"),
        };
        re.inside(&r_lo, &r_hi) && im.inside(&i_lo, &i_hi)
    }

    #[test]
    fn real_kernels_enclose_independent_brackets() {
        let mut samples = Vec::new();
        for k in [-5, -2, 0, 3, 6] {
            for function in ["sin", "cos", "tan", "exp", "atan", "asin", "acos"] {
                samples.push((function, q(k, 7)));
            }
        }
        for k in [1, 4, 7, 12] {
            samples.push(("log", q(k, 7)));
            samples.push(("sqrt", q(k, 7)));
        }
        for (index, (function, x)) in samples.into_iter().enumerate() {
            let bits = [32, 64, 100][index % 3];
            let real = eval_real_tight(bits, |work_bits, ctx| {
                eval_real_function(function, &x, work_bits, ctx)
            });
            let bx = to_big(&x);
            let lo = to_big(real.lower());
            let hi = to_big(real.upper());
            assert!(
                real_value_inside(function, &bx, (&lo, &hi), PRECISE),
                "{function}({x}) at {bits} bits: {real}"
            );
        }
    }

    #[test]
    fn complex_kernels_enclose_independent_brackets() {
        let points = [(2, 3), (-2, 3), (-2, -3), (2, -3), (0, 2), (0, -2), (-2, 0)];
        let functions = ["sin", "cos", "tan", "exp", "log", "sqrt", "rootn"];
        for (i, function) in functions.into_iter().enumerate() {
            for j in 0..3 {
                let (x, y) = points[(i + 3 * j) % 7];
                let bits = [32, 64, 100][(i + j) % 3];
                let enclosure = eval_complex_tight(bits, |work_bits, ctx| {
                    let re = RealBall::from_rational(&q(x, 1), work_bits, ctx)?;
                    let im = RealBall::from_rational(&q(y, 1), work_bits, ctx)?;
                    let z = ComplexBall::new(&re, &im, ctx)?;
                    eval_complex_function(function, &z, work_bits, ctx)
                });
                assert!(
                    complex_value_inside(function, (&bq(x, 1), &bq(y, 1)), &enclosure, PRECISE),
                    "{function}({x}+({y})*i) at {bits} bits: {enclosure}"
                );
            }
        }
    }

    #[test]
    fn uncertain_real_intervals_enclose_the_value_at_every_grid_point() {
        let (two, third, quarter) = ((q(-2, 1), q(2, 1)), (q(1, 3), q(3, 1)), (q(-3, 4), q(2, 3)));
        for (function, (lower, upper)) in [
            ("sin", two.clone()),
            ("cos", two.clone()),
            ("exp", two.clone()),
            ("atan", two),
            ("log", third.clone()),
            ("sqrt", third),
            ("asin", quarter.clone()),
            ("acos", quarter),
            ("tan", (q(-1, 3), q(1, 3))),
        ] {
            let c = &mut context();
            let input = RealBall::from_bounds(&lower, &upper, 40, c).unwrap();
            let real = complete(match function {
                "sin" => input.enclose_sin(36, 4_096, c),
                "cos" => input.enclose_cos(36, 4_096, c),
                "tan" => input.enclose_tan(36, 4_096, c),
                "exp" => input.enclose_exp(36, 4_096, c),
                "atan" => input.enclose_atan(36, 4_096, c),
                "asin" => input.enclose_asin(36, 4_096, c),
                "acos" => input.enclose_acos(36, 4_096, c),
                "log" => input.enclose_log(36, 4_096, c),
                "sqrt" => input.root(2, 36, c),
                _ => panic!("unknown real function {function}"),
            });
            let lo = to_big(real.lower());
            let hi = to_big(real.upper());
            let b_lo = to_big(&lower);
            let b_hi = to_big(&upper);
            for i in 0..=4 {
                let x = &b_lo + (&b_hi - &b_lo) * bq(i, 4);
                assert!(
                    real_value_inside(function, &x, (&lo, &hi), 32),
                    "{function}({x}): {real}"
                );
            }
        }
    }

    #[test]
    fn uncertain_complex_rectangles_enclose_the_value_at_every_grid_point() {
        for (real, imaginary) in [((-3, -1), (-1, 1)), ((-1, 1), (1, 2)), ((1, 2), (-2, -1))] {
            let c = &mut context();
            let input = ComplexBall::new(
                &RealBall::from_bounds(&q(real.0, 1), &q(real.1, 1), 40, c).unwrap(),
                &RealBall::from_bounds(&q(imaginary.0, 1), &q(imaginary.1, 1), 40, c).unwrap(),
                c,
            )
            .unwrap();
            for function in ["exp", "log", "sin", "cos", "sqrt"] {
                let enclosure = complete(eval_complex_function(function, &input, 36, c));
                for i in 0..=4 {
                    for j in 0..=4 {
                        let x = bq(real.0, 1) + bq(real.1 - real.0, 4) * bq(i, 1);
                        let y = bq(imaginary.0, 1) + bq(imaginary.1 - imaginary.0, 4) * bq(j, 1);
                        assert!(
                            complex_value_inside(function, (&x, &y), &enclosure, 32),
                            "{function}({x}+({y})*i): {enclosure}"
                        );
                    }
                }
            }
        }
    }

    fn least_complete_bound<T: PartialEq + std::fmt::Debug>(
        label: &str,
        kernel: impl Fn(usize, &mut Context) -> Result<Settled<T>>,
    ) -> usize {
        let run = |maximum: usize| {
            let mut c = context();
            let result = kernel(maximum, &mut c)
                .unwrap_or_else(|error| panic!("{label} with bound {maximum}: {error}"));
            (result, c.work_used())
        };
        let mut least = 0;
        let (first, work) = loop {
            let (result, work) = run(least);
            if result.is_value() {
                break (result, work);
            }
            assert_eq!(
                result.state(),
                Some(MathState::IterationLimit),
                "{label} with bound {least}"
            );
            least += 1;
            assert!(least <= 256, "{label}: no complete answer within 256 terms");
        };
        for maximum in least + 1..=least + 8 {
            let (result, used) = run(maximum);
            assert_eq!(result, first, "{label} with bound {maximum}");
            assert_eq!(used, work, "{label} with bound {maximum}");
        }
        least
    }

    #[test]
    fn raising_the_bound_keeps_complete_answers() {
        assert!(least_complete_bound("pi", |m, ctx| RealBall::pi(64, m, ctx)) > 0);
        let mut sequence = Sequence::new(0x0b0d_5e1e);
        for _ in 0..3 {
            let x = q(sequence.next_in(-40, 40), 16);
            let u = q(sequence.next_in(-15, 15), 16);
            let r = q(sequence.next_in(1, 64), 16);
            let (a, b) = match (sequence.next_in(-24, 24), sequence.next_in(-24, 24)) {
                (0, 0) => (1, 0),
                pair => pair,
            };
            let (real, unit, positive) = (
                ball(x.clone(), x.clone()),
                ball(u.clone(), u.clone()),
                ball(r.clone(), r.clone()),
            );
            let c = &mut context();
            let z = ComplexBall::new(&ball(q(a, 8), q(a, 8)), &ball(q(b, 8), q(b, 8)), c).unwrap();
            let w = ComplexBall::from_rational(&q(1, 3), 64, c).unwrap();
            let z_label = format!("{a}/8 + {b}/8*i");
            least_complete_bound(&format!("exp({x})"), |m, ctx| real.enclose_exp(64, m, ctx));
            least_complete_bound(&format!("atan({x})"), |m, ctx| {
                real.enclose_atan(64, m, ctx)
            });
            least_complete_bound(&format!("sin({x})"), |m, ctx| real.enclose_sin(64, m, ctx));
            least_complete_bound(&format!("cos({x})"), |m, ctx| real.enclose_cos(64, m, ctx));
            least_complete_bound(&format!("tan({x})"), |m, ctx| real.enclose_tan(64, m, ctx));
            least_complete_bound(&format!("asin({u})"), |m, ctx| {
                unit.enclose_asin(64, m, ctx)
            });
            least_complete_bound(&format!("acos({u})"), |m, ctx| {
                unit.enclose_acos(64, m, ctx)
            });
            least_complete_bound(&format!("log({r})"), |m, ctx| {
                positive.enclose_log(64, m, ctx)
            });
            least_complete_bound(&format!("exp({z_label})"), |m, ctx| {
                z.enclose_exp(64, m, ctx)
            });
            least_complete_bound(&format!("log({z_label})"), |m, ctx| {
                z.enclose_log(64, m, ctx)
            });
            least_complete_bound(&format!("sin({z_label})"), |m, ctx| {
                z.enclose_sin(64, m, ctx)
            });
            least_complete_bound(&format!("cos({z_label})"), |m, ctx| {
                z.enclose_cos(64, m, ctx)
            });
            least_complete_bound(&format!("tan({z_label})"), |m, ctx| {
                z.enclose_tan(64, m, ctx)
            });
            least_complete_bound(&format!("arg({z_label})"), |m, ctx| z.argument(64, m, ctx));
            least_complete_bound(&format!("root({z_label}, 3)"), |m, ctx| {
                z.root(3, 64, m, ctx)
            });
            least_complete_bound(&format!("({z_label})^(1/3)"), |m, ctx| {
                z.power(&w, 64, m, ctx)
            });
        }
    }
}

mod constructions {
    use super::*;

    #[test]
    fn elementary_bounds_and_principal_branches() {
        let c = &mut context();
        let two = RealBall::from_rational(&q(2, 1), 96, c).unwrap();
        let root = complete(two.root(2, 96, c));
        let lo_sq = root.lower().multiply(root.lower(), c).unwrap();
        let hi_sq = root.upper().multiply(root.upper(), c).unwrap();
        assert!(!matches!(
            compare(&lo_sq, &q(2, 1), c).unwrap(),
            Ordering::Greater
        ));
        assert!(!matches!(
            compare(&hi_sq, &q(2, 1), c).unwrap(),
            Ordering::Less
        ));

        let exp1 = eval_real_tight(100, |bits, ctx| {
            RealBall::from_rational(&q(1, 1), bits, ctx)?.enclose_exp(bits, 4_096, ctx)
        });
        let pi_val = eval_real_tight(100, |bits, ctx| RealBall::pi(bits, 4_096, ctx));
        let log2 = eval_real_tight(100, |bits, ctx| {
            RealBall::from_rational(&q(2, 1), bits, ctx)?.enclose_log(bits, 4_096, ctx)
        });
        let max_width = Rational::power_of_two_unchecked(false, 100);
        for (name, enc, lo_str, hi_str) in [
            (
                "exp(1)",
                &exp1,
                "2.718281828459045235360287471352662497757",
                "2.718281828459045235360287471352662497758",
            ),
            (
                "pi",
                &pi_val,
                "3.141592653589793238462643383279502884197",
                "3.141592653589793238462643383279502884198",
            ),
            (
                "log(2)",
                &log2,
                "0.693147180559945309417232121458176568075",
                "0.693147180559945309417232121458176568076",
            ),
        ] {
            let lo = Rational::parse_decimal(lo_str, c).unwrap();
            let hi = Rational::parse_decimal(hi_str, c).unwrap();
            assert!(
                !matches!(compare(enc.lower(), &hi, c).unwrap(), Ordering::Greater)
                    && !matches!(compare(enc.upper(), &lo, c).unwrap(), Ordering::Less),
                "{name}: {enc}"
            );
            assert_eq!(
                compare(&enc.width(c).unwrap(), &max_width, c).unwrap(),
                Ordering::Less,
                "{name}: {enc}"
            );
        }

        let log_neg_two = eval_complex_tight(64, |bits, ctx| {
            ComplexBall::from_rational(&q(-2, 1), bits, ctx)?.enclose_log(bits, 4_096, ctx)
        });
        assert_eq!(
            compare(log_neg_two.imaginary().lower(), &q(3, 1), c).unwrap(),
            Ordering::Greater
        );
        let sqrt_neg_two = eval_complex_tight(64, |bits, ctx| {
            ComplexBall::from_rational(&q(-2, 1), bits, ctx)?.root(2, bits, 4_096, ctx)
        });
        assert_eq!(sqrt_neg_two.real().lower(), &q(0, 1));
        assert_eq!(
            compare(sqrt_neg_two.imaginary().lower(), &q(1, 1), c).unwrap(),
            Ordering::Greater
        );

        let z23 = ComplexBall::new(&ball(q(2, 1), q(2, 1)), &ball(q(3, 1), q(3, 1)), c).unwrap();
        let z11 = ComplexBall::new(&ball(q(1, 1), q(1, 1)), &ball(q(1, 1), q(1, 1)), c).unwrap();
        let neg2 = ComplexBall::from_rational(&q(-2, 1), 64, c).unwrap();
        assert!(z23.enclose_sin(56, 4_096, c).unwrap().is_value());
        assert!(z23.enclose_cos(56, 4_096, c).unwrap().is_value());
        assert!(z11.enclose_tan(56, 4_096, c).unwrap().is_value());
        assert!(
            ball(q(1, 3), q(1, 3))
                .enclose_asin(56, 4_096, c)
                .unwrap()
                .is_value()
        );
        assert!(
            ball(q(-1, 3), q(-1, 3))
                .enclose_acos(56, 4_096, c)
                .unwrap()
                .is_value()
        );
        assert!(
            ball(q(-5, 1), q(-5, 1))
                .enclose_atan(56, 4_096, c)
                .unwrap()
                .is_value()
        );
        assert!(neg2.root(3, 56, 4_096, c).unwrap().is_value());
    }
}

mod boundaries {
    use super::reference::{self, Interval, bq};
    use super::*;
    use num_bigint::BigInt;

    #[test]
    fn large_arguments_and_cancellation_are_enclosed() {
        let big_int = BigInt::from(10_u32).pow(30);
        let big_ref = num_rational::BigRational::from_integer(big_int);
        let big = from_big(&big_ref);
        let tiny_ref = bq(1, 1) / &big_ref;
        let tiny = from_big(&tiny_ref);

        let pi_enc = eval_real_tight(64, |bits, ctx| RealBall::pi(bits, 4_096, ctx));
        assert!(reference::pi(192).inside(&to_big(pi_enc.lower()), &to_big(pi_enc.upper())));

        let million = q(1_000_000, 1);
        let sin_enc = eval_real_tight(100, |bits, ctx| {
            RealBall::from_rational(&million, bits, ctx)?.enclose_sin(bits, 4_096, ctx)
        });
        assert!(
            reference::sin_reduced(&bq(1_000_000, 1), 192)
                .inside(&to_big(sin_enc.lower()), &to_big(sin_enc.upper()))
        );

        let cos_enc = eval_real_tight(32, |bits, ctx| {
            RealBall::from_rational(&big, bits, ctx)?.enclose_cos(bits, 4_096, ctx)
        });
        assert!(
            reference::cos_reduced(&big_ref, 192)
                .inside(&to_big(cos_enc.lower()), &to_big(cos_enc.upper()))
        );

        let log_cancel = eval_real_tight(64, |bits, ctx| {
            let one_plus = q(1, 1).add(&tiny, ctx)?;
            let arg = RealBall::from_rational(&one_plus, bits, ctx)?;
            let scale = RealBall::from_rational(&big, bits, ctx)?;
            match arg.enclose_log(bits, 4_096, ctx)? {
                Settled::Value(v) => Ok(Settled::Value(v.multiply(&scale, bits, ctx)?)),
                Settled::State(s) => Ok(Settled::State(s)),
            }
        });
        let one_plus_ref = bq(1, 1) + &tiny_ref;
        assert!(
            reference::exp(&(to_big(log_cancel.lower()) * &tiny_ref), 256).upper <= one_plus_ref
        );
        assert!(
            one_plus_ref <= reference::exp(&(to_big(log_cancel.upper()) * &tiny_ref), 256).lower
        );

        let exp_cancel = eval_real_tight(100, |bits, ctx| {
            let arg = RealBall::from_rational(&tiny, bits, ctx)?;
            let one = RealBall::from_rational(&q(1, 1), bits, ctx)?;
            match arg.enclose_exp(bits, 4_096, ctx)? {
                Settled::Value(v) => Ok(Settled::Value(v.subtract(&one, bits, ctx)?)),
                Settled::State(s) => Ok(Settled::State(s)),
            }
        });
        let e = reference::exp(&tiny_ref, 320);
        let minus_one = Interval::new(e.lower - bq(1, 1), e.upper - bq(1, 1));
        assert!(minus_one.inside(&to_big(exp_cancel.lower()), &to_big(exp_cancel.upper())));
    }

    #[test]
    fn iteration_bound_is_a_state() {
        let c = &mut context();
        let one = ball(q(1, 1), q(1, 1));
        for (name, result) in [
            ("pi", RealBall::pi(64, 1, c)),
            ("exp(1)", one.enclose_exp(64, 1, c)),
            ("log(2)", ball(q(2, 1), q(2, 1)).enclose_log(64, 1, c)),
            ("atan(1/3)", ball(q(1, 3), q(1, 3)).enclose_atan(64, 1, c)),
            ("asin(1/2)", ball(q(1, 2), q(1, 2)).enclose_asin(64, 1, c)),
            ("acos(0)", ball(q(0, 1), q(0, 1)).enclose_acos(64, 1, c)),
            ("sin(1)", one.enclose_sin(64, 1, c)),
            ("cos(1)", one.enclose_cos(64, 1, c)),
            ("tan(1)", one.enclose_tan(64, 1, c)),
        ] {
            assert_eq!(
                result.unwrap(),
                Settled::State(MathState::IterationLimit),
                "{name}"
            );
        }
        let z = complex(1, 1);
        let half = ComplexBall::from_rational(&q(1, 2), 64, c).unwrap();
        for (name, result) in [
            ("exp(1+i)", z.enclose_exp(64, 1, c)),
            ("log(2)", complex(2, 0).enclose_log(64, 1, c)),
            ("sin(1+i)", z.enclose_sin(64, 1, c)),
            ("cos(1+i)", z.enclose_cos(64, 1, c)),
            ("tan(1+i)", z.enclose_tan(64, 1, c)),
            ("root(-2, 3)", complex(-2, 0).root(3, 64, 1, c)),
            ("2^(1/2)", complex(2, 0).power(&half, 64, 1, c)),
        ] {
            assert_eq!(
                result.unwrap(),
                Settled::State(MathState::IterationLimit),
                "{name}"
            );
        }
        assert_eq!(
            complex(-1, 1).argument(64, 1, c).unwrap(),
            Settled::State(MathState::IterationLimit)
        );
    }

    #[test]
    fn trivial_arguments_need_no_terms() {
        let c = &mut context();
        let zero = ball(q(0, 1), q(0, 1));
        let endpoints = |value: RealBall| (value.lower().clone(), value.upper().clone());
        for (name, result, expected) in [
            ("exp(0)", zero.enclose_exp(64, 0, c), q(1, 1)),
            (
                "log(1)",
                ball(q(1, 1), q(1, 1)).enclose_log(64, 0, c),
                q(0, 1),
            ),
            ("sin(0)", zero.enclose_sin(64, 0, c), q(0, 1)),
            ("cos(0)", zero.enclose_cos(64, 0, c), q(1, 1)),
            ("atan(0)", zero.enclose_atan(64, 0, c), q(0, 1)),
            ("arg(1)", complex(1, 0).argument(64, 0, c), q(0, 1)),
        ] {
            assert_eq!(
                endpoints(complete(result)),
                (expected.clone(), expected),
                "{name}"
            );
        }
        for (name, result, expected) in [
            ("sqrt(4)", complex(4, 0).root(2, 64, 0, c), q(2, 1)),
            (
                "2^3",
                complex(2, 0).power(&complex(3, 0), 64, 0, c),
                q(8, 1),
            ),
        ] {
            let value = complete(result);
            assert_eq!(
                (
                    endpoints(value.real().clone()),
                    endpoints(value.imaginary().clone())
                ),
                ((expected.clone(), expected), (q(0, 1), q(0, 1))),
                "{name}"
            );
        }
    }

    #[test]
    fn domain_checks_precede_series() {
        for (name, run) in [
            (
                "log([-2,-1])",
                Box::new(|ctx: &mut Context| {
                    ball(q(-2, 1), q(-1, 1)).enclose_log(64, 0, ctx).map(|_| ())
                }) as Box<dyn Fn(&mut Context) -> Result<()>>,
            ),
            (
                "asin([2,3])",
                Box::new(|ctx: &mut Context| {
                    ball(q(2, 1), q(3, 1)).enclose_asin(64, 0, ctx).map(|_| ())
                }),
            ),
            (
                "acos([2,3])",
                Box::new(|ctx: &mut Context| {
                    ball(q(2, 1), q(3, 1)).enclose_acos(64, 0, ctx).map(|_| ())
                }),
            ),
            (
                "arg(0)",
                Box::new(|ctx: &mut Context| complex(0, 0).argument(64, 0, ctx).map(|_| ())),
            ),
            (
                "clog(0)",
                Box::new(|ctx: &mut Context| complex(0, 0).enclose_log(64, 0, ctx).map(|_| ())),
            ),
        ] {
            let c = &mut context();
            assert_eq!(
                run(c).unwrap_err().kind(),
                ErrorKind::Fault(FaultKind::OutsideDomain),
                "{name}"
            );
            assert_eq!(c.work_used(), 0, "{name}");
        }
    }

    #[test]
    fn precedence_is_unchanged() {
        // Validation order fix: acos now validates domain before computing pi,
        // returning OutsideDomain at zero work even with maximum == 0.
        let outside = ball(q(2, 1), q(3, 1));
        for maximum in [0, 4096] {
            let c = &mut context();
            assert_eq!(
                outside.enclose_acos(64, maximum, c).unwrap_err().kind(),
                ErrorKind::Fault(FaultKind::OutsideDomain)
            );
            assert_eq!(c.work_used(), 0);
        }

        // exp still evaluates its lower endpoint before checking the magnitude
        // bound of the upper endpoint.
        let c = &mut context();
        let large = Rational::from(Integer::from(c.limits().max_integer_bits + 1));
        let wide = ball(q(1, 1), large);
        assert_eq!(
            wide.enclose_exp(64, 1, c).unwrap(),
            Settled::State(MathState::IterationLimit)
        );
        let err = wide.enclose_exp(64, 4096, c).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::ResourceLimit);
        assert_eq!(
            err.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::IntegerBits)
        );
    }

    #[test]
    fn bound_above_max_nodes_is_accepted_verbatim() {
        let c = &mut Context::new(
            Limits::new().with_max_nodes(64).with_max_work(500_000_000),
            CancelFlag::new(),
        );
        let one = ball(q(1, 1), q(1, 1));
        for bound in [65_usize, 5_000] {
            assert!(RealBall::pi(64, bound, c).unwrap().is_value());
            assert!(one.enclose_exp(64, bound, c).unwrap().is_value());
            assert!(one.enclose_log(64, bound, c).unwrap().is_value());
            assert!(one.enclose_sin(64, bound, c).unwrap().is_value());
            assert!(one.enclose_asin(64, bound, c).unwrap().is_value());
        }
    }

    #[test]
    fn large_iteration_bound_is_accepted_verbatim_and_bounded_by_work() {
        const LARGE_BOUND: usize = 1_518_500_250;
        let c = &mut Context::new(Limits::new().with_max_work(500_000_000), CancelFlag::new());
        let one = ball(q(1, 1), q(1, 1));
        for bound in [LARGE_BOUND, usize::MAX] {
            assert!(RealBall::pi(64, bound, c).unwrap().is_value());
            assert!(one.enclose_exp(64, bound, c).unwrap().is_value());
            assert!(one.enclose_log(64, bound, c).unwrap().is_value());
            assert!(one.enclose_sin(64, bound, c).unwrap().is_value());
            assert!(one.enclose_asin(64, bound, c).unwrap().is_value());
        }
        // Exhausting work under a huge iteration cap reports LimitField::Work,
        // never LimitId::Parameter.
        let tight = &mut Context::new(Limits::new().with_max_work(50), CancelFlag::new());
        let err = RealBall::pi(64, usize::MAX, tight).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::ResourceLimit);
        assert_eq!(
            err.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::Work)
        );
    }
}
