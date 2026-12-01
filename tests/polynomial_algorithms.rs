//! The shared algorithms of the polynomials over a coefficient field, the
//! derivative and evaluation as properties from fixed seeds over
//! $\mathbb{Q}$ and the prime fields $\mathbb F_p$ of the five primes of the
//! property-testing tool of `tests/field_properties/`: division with
//! remainder, the GCD and the extended GCD, the product rule, powers and
//! modular powers, evaluation as a ring homomorphism and against Horner's
//! rule, and the monic form with the conventions of the GCD, each on 1,000
//! cases for each of the six fields; and the generic helpers that reach the
//! coefficients only through the coefficient traits, instantiated with
//! $\mathbb{Q}$ and $\mathbb F_7$, and for the derivative and evaluation
//! also with $\mathbb{Q}[x]$.
//!
//! The polynomials are built through the public methods of `PolynomialRing`,
//! with the adapters, the views and the generator of the tool, and every
//! polynomial that an operation returns must be canonical, as the view of
//! the tool checks it. The expected values come from the model of the
//! coefficient field that the adapter of the tool holds, applied here to
//! tables of coefficients from degree zero up: sums, products, derivatives,
//! long division, remainders, modular powers by repeated products and by
//! repeated squares, and Horner's rule, on the values of the model, which
//! share no step with the polynomials of kalyx; the identities that compare
//! two operations of kalyx, and $\gcd(a c, b c)$, whose expected value is
//! the product of the monic form of $c$ and $\gcd(a, b)$, are also checked
//! against the model. A polynomial agrees with a
//! table when the values of its coefficients, read by the adapter, are those
//! of the table without its trailing zeros, and its degree is the place of
//! the last value.
//!
//! The model of $\mathbb{Q}$ is a reduced fraction of two `i128`s that
//! panics on an overflow, so the inputs over $\mathbb{Q}$ are small, as those
//! of the polynomial rings of the tool are: coefficients $n / d$ with
//! $\lvert n \rvert \le 9$ and $1 \le d \le 9$, and degrees of at most 6.
//! The modular powers, whose remainders divide by the leading coefficient of
//! the modulus at each step, take degrees of at most 2 and denominators of
//! at most 3, and exponents of at most 6. The GCDs take degrees of at most
//! 3 and denominators of at most 3, with a common factor of the same kind,
//! so that the cofactors of the extended GCD, quotients of determinants of
//! the Sylvester matrix, fit in the fractions of the model. The inputs over
//! $\mathbb F_p$ have degrees of at most 8, or 4 for the GCDs, whose common
//! factor doubles them, and any residues; their modular powers also take
//! exponents up to `u64::MAX`.

#![allow(
    clippy::expect_used,
    clippy::unwrap_used,
    clippy::panic,
    reason = "the helpers of the tests unwrap their results and panic on a failed premise, as the tests do"
)]

#[allow(
    dead_code,
    reason = "the tool also serves tests/coefficient.rs; these tests take only its adapters, models, views and generators"
)]
mod field_properties;
#[allow(
    dead_code,
    reason = "the module also serves the other tests; the tool draws through only some of its methods here"
)]
mod support;

use std::convert::Infallible;

use kalyx::coefficient::{CoefficientField, CoefficientRing, PrimeField, Rationals, ZeroTest};
use kalyx::number::Integer;
use kalyx::polynomial::{Polynomial, PolynomialRing};
use kalyx::{Context, ErrorKind, FaultKind};

use field_properties::primes::{self, PRIMES, PrimeAdapter};
use field_properties::rationals::{self, RATIONALS, q};
use field_properties::{
    Element, FieldModel, Inspect, Lazy, Library, Model, Modelled, Polynomials, Value, failure, ok,
    pairs, polynomials, roomy, triples,
};
use support::{Sequence, case};

/// The cases of each property for each field.
const CASES: usize = 1_000;

/// The seed of the properties: each test takes its variant `^ 1` to `^ 7`
/// in the order of the tests below.
const ALGORITHM_SEED: u64 = 0x9017_0C00;

/// The generated polynomials of a pool, after the zero polynomial, from
/// which the cases of a field draw.
const POOL: usize = 63;

/// The exponents beyond every degree with which the modular powers over
/// $\mathbb F_p$ are also checked.
const LARGE_EXPONENTS: [u64; 6] = [
    64,
    12_345_678_901,
    (1 << 40) + 3,
    1 << 63,
    u64::MAX - 1,
    u64::MAX,
];

/// The adapters of the five prime fields of the tool.
fn prime_fields() -> Vec<PrimeAdapter> {
    PRIMES.iter().map(|&p| PrimeAdapter::new(p)).collect()
}

/// Whether the result of a division is `DivisionByZero`.
fn divides_by_zero<T>(what: &str, result: kalyx::Result<T>) -> bool {
    failure(what, result).kind() == ErrorKind::Fault(FaultKind::DivisionByZero)
}

// ---------------------------------------------------------------------------
// Tables of coefficients in the model

/// The table of `p`: the values of its coefficients from degree zero up to
/// its degree in the model of the adapter, zero where `p` has no term; the
/// zero polynomial has the empty table.
fn table<K, A>(adapter: &A, p: &Polynomial<K>) -> Vec<Value<A>>
where
    K: CoefficientRing,
    A: Modelled<Ring = Library<K>>,
{
    let model = adapter.model();
    let length = p
        .degree()
        .map_or(0, |degree| usize::try_from(degree).unwrap() + 1);
    let mut values = vec![model.zero(); length];
    for (degree, c) in p.degrees().iter().zip(p.coefficients()) {
        values[usize::try_from(*degree).unwrap()] = adapter.value(c);
    }
    values
}

/// `values` without its trailing zeros.
fn trimmed<M: Model>(model: &M, mut values: Vec<M::Value>) -> Vec<M::Value> {
    let zero = model.zero();
    while values.last() == Some(&zero) {
        values.pop();
    }
    values
}

/// The degree of a trimmed table: the place of its last value.
fn degree_of<V>(values: &[V]) -> Option<u64> {
    values.len().checked_sub(1).map(|last| last as u64)
}

/// The value of `values` at `degree`, zero beyond it.
fn at<M: Model>(model: &M, values: &[M::Value], degree: usize) -> M::Value {
    values.get(degree).cloned().unwrap_or_else(|| model.zero())
}

fn table_sum<M: Model>(model: &M, a: &[M::Value], b: &[M::Value]) -> Vec<M::Value> {
    let values = (0..a.len().max(b.len()))
        .map(|i| model.add(&at(model, a, i), &at(model, b, i)))
        .collect();
    trimmed(model, values)
}

fn table_product<M: Model>(model: &M, a: &[M::Value], b: &[M::Value]) -> Vec<M::Value> {
    if a.is_empty() || b.is_empty() {
        return Vec::new();
    }
    let mut values = vec![model.zero(); a.len() + b.len() - 1];
    for (i, x) in a.iter().enumerate() {
        for (j, y) in b.iter().enumerate() {
            let term = model.multiply(x, y);
            values[i + j] = model.add(&values[i + j], &term);
        }
    }
    trimmed(model, values)
}

/// The derivative: the value $i c_i$ at degree $i - 1$, with $i$ the image
/// of the integer in the model.
fn table_derivative<M: Model>(model: &M, a: &[M::Value]) -> Vec<M::Value> {
    let values = a
        .iter()
        .enumerate()
        .skip(1)
        .map(|(i, c)| model.multiply(&model.integer(i128::try_from(i).unwrap()), c))
        .collect();
    trimmed(model, values)
}

/// Each value of `a` times `factor`.
fn table_scaled<M: Model>(model: &M, factor: &M::Value, a: &[M::Value]) -> Vec<M::Value> {
    let values = a.iter().map(|c| model.multiply(factor, c)).collect();
    trimmed(model, values)
}

/// The quotient and the remainder of the long division of `a` by the
/// nonzero `b` in the model: while the remainder has at least the degree
/// $m$ of $b$, its leading value $c$ at degree $d$ gives the quotient value
/// $c / \mathrm{lc}(b)$ at $d - m$, and $b$ times it, shifted by $d - m$, is
/// subtracted.
fn table_division<M: FieldModel>(
    model: &M,
    a: &[M::Value],
    b: &[M::Value],
) -> (Vec<M::Value>, Vec<M::Value>) {
    let m = b.len() - 1;
    let inverse = model.inverse(&b[m]).expect("a nonzero divisor");
    let mut remainder = trimmed(model, a.to_vec());
    let mut quotient = vec![model.zero(); remainder.len().saturating_sub(m)];
    while remainder.len() > m {
        let shift = remainder.len() - 1 - m;
        let factor = model.multiply(&remainder[remainder.len() - 1], &inverse);
        for (i, c) in b.iter().enumerate() {
            let product = model.multiply(&factor, c);
            remainder[shift + i] = model.subtract(&remainder[shift + i], &product);
        }
        quotient[shift] = factor;
        remainder = trimmed(model, remainder);
    }
    (trimmed(model, quotient), remainder)
}

fn table_remainder<M: FieldModel>(model: &M, a: &[M::Value], b: &[M::Value]) -> Vec<M::Value> {
    table_division(model, a, b).1
}

/// $a^k$ modulo the nonzero $m$ by repeated products: from the remainder of
/// 1, $k$ times the product with $a$ and its remainder.
fn power_mod_by_products<M: FieldModel>(
    model: &M,
    a: &[M::Value],
    exponent: u64,
    m: &[M::Value],
) -> Vec<M::Value> {
    let mut power = table_remainder(model, &[model.one()], m);
    for _ in 0..exponent {
        power = table_remainder(model, &table_product(model, &power, a), m);
    }
    power
}

/// $a^k$ modulo the nonzero $m$ by repeated squares: from the remainder of
/// 1, for each bit of $k$ from the top, the square and its remainder, and
/// when the bit is set the product with $a$ and its remainder.
fn power_mod_by_squares<M: FieldModel>(
    model: &M,
    a: &[M::Value],
    exponent: u64,
    m: &[M::Value],
) -> Vec<M::Value> {
    let mut power = table_remainder(model, &[model.one()], m);
    for bit in (0..u64::BITS).rev() {
        power = table_remainder(model, &table_product(model, &power, &power), m);
        if (exponent >> bit) & 1 == 1 {
            power = table_remainder(model, &table_product(model, &power, a), m);
        }
    }
    power
}

/// The value of `a` at `point` by Horner's rule, from the highest degree
/// down.
fn horner<M: Model>(model: &M, a: &[M::Value], point: &M::Value) -> M::Value {
    a.iter().rev().fold(model.zero(), |total, c| {
        model.add(&model.multiply(&total, point), c)
    })
}

/// Asserts that `p` agrees with the trimmed table `expected`.
fn assert_table<K, A>(adapter: &A, p: &Polynomial<K>, expected: &[Value<A>], what: &str)
where
    K: CoefficientRing,
    A: Modelled<Ring = Library<K>>,
{
    assert_eq!(table(adapter, p), expected, "{what}");
    assert_eq!(p.degree(), degree_of(expected), "the degree of {what}");
}

// ---------------------------------------------------------------------------
// Inputs

/// The zero polynomial and `POOL` polynomials over $\mathbb{Q}$ of degree at
/// most `max_degree`, generated by the tool, whose coefficients are $n / d$
/// with $\lvert n \rvert \le 9$ and $1 \le d \le$ `denominators`, zero among
/// them.
fn rational_pool(
    ring: &PolynomialRing<Rationals>,
    sequence: &mut Sequence,
    max_degree: u64,
    denominators: i64,
) -> Vec<Polynomial> {
    let view = Polynomials {
        ring,
        adapter: &RATIONALS,
    };
    polynomials(&view, sequence, POOL, max_degree, &mut |s| {
        q(s.next_in(-9, 9), s.next_in(1, denominators))
    })
}

/// The zero polynomial and `POOL` polynomials over $\mathbb F_p$ of degree
/// at most `max_degree`, generated by the tool, whose coefficients are the
/// samples of the adapter: zero, one, $p - 1$, small and any residues.
fn prime_pool(
    ring: &PolynomialRing<PrimeField>,
    adapter: &PrimeAdapter,
    sequence: &mut Sequence,
    max_degree: u64,
) -> Vec<Polynomial<PrimeField>> {
    let view = Polynomials { ring, adapter };
    polynomials(&view, sequence, POOL, max_degree, &mut |s| {
        adapter.element(&adapter.sample(s))
    })
}

/// `CASES` points, each built by the adapter from a value that `draw`
/// gives; every eighth point is zero.
fn points<A: Modelled>(
    adapter: &A,
    sequence: &mut Sequence,
    draw: &mut dyn FnMut(&mut Sequence) -> Value<A>,
) -> Vec<Element<A>> {
    (0..CASES)
        .map(|index| {
            let value = if index % 8 == 0 {
                adapter.model().zero()
            } else {
                draw(sequence)
            };
            adapter.element(&value)
        })
        .collect()
}

/// A small rational point: $n / d$ with $\lvert n \rvert \le 9$ and
/// $1 \le d \le 9$.
fn small_point(sequence: &mut Sequence) -> rationals::Fraction {
    rationals::Fraction::new(
        i128::from(sequence.next_in(-9, 9)),
        i128::from(sequence.next_in(1, 9)),
    )
}

// ---------------------------------------------------------------------------
// The checks of the properties, written once for every field of the tool

/// Division with remainder on the pairs `cases` of `inputs`: for a nonzero
/// divisor $b$, the quotient $q$ and the remainder $r$ are canonical,
/// $q b + r = a$ in the model and $\deg r \lt \deg b$, and for
/// $\deg a \lt \deg b$, $q = 0$ and $r = a$; for the zero divisor,
/// `DivisionByZero`. Returns the numbers of zero divisors and of dividends
/// of lower degree than their divisor.
fn division_identity<K, A>(
    ring: &PolynomialRing<K>,
    adapter: &A,
    inputs: &[Polynomial<K>],
    cases: &[(usize, usize)],
) -> (usize, usize)
where
    K: CoefficientField<Undecided = Infallible>,
    A: Modelled<Ring = Library<K>>,
{
    let view = Polynomials { ring, adapter };
    let model = adapter.model();
    let label = adapter.label();
    let (mut zero_divisors, mut lower) = (0, 0);
    for &(i, j) in cases {
        let (a, b) = (&inputs[i], &inputs[j]);
        case(
            Lazy(|f| write!(f, "division over {label}: polynomials {i} and {j}")),
            || {
                let context = &mut roomy();
                if b.is_zero() {
                    let result = ring.divide_with_remainder(a, b, context);
                    assert!(divides_by_zero("a / 0", result));
                    zero_divisors += 1;
                    return;
                }
                let division = ok("a / b", ring.divide_with_remainder(a, b, context));
                let (quotient, remainder) = (division.quotient(), division.remainder());
                assert!(view.canonical(quotient, context), "q is canonical");
                assert!(view.canonical(remainder, context), "r is canonical");
                let x = table(adapter, a);
                let product = table_product(model, &table(adapter, quotient), &table(adapter, b));
                let recombined = table_sum(model, &product, &table(adapter, remainder));
                assert_eq!(recombined, x, "q b + r = a");
                assert!(remainder.degree() < b.degree(), "deg r < deg b");
                if a.degree() < b.degree() {
                    assert!(quotient.is_zero(), "q = 0 for deg a < deg b");
                    assert_table(adapter, remainder, &x, "r = a for deg a < deg b");
                    lower += 1;
                }
            },
        );
    }
    (zero_divisors, lower)
}

/// The four cases of the cofactors of lowest degree, in the order of
/// POL-R12, which the GCD checks count.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Cofactors {
    /// $b = 0$: $t = 0$, and $s = 0$ exactly when $a = 0$.
    second_zero: usize,
    /// $a = b = 0$, among the cases of `second_zero`: $(0, 0, 0)$.
    both_zero: usize,
    /// $\deg b = \deg g$: $s = 0$.
    second_divides: usize,
    /// $\deg a = \deg g$ and $\deg b \ne \deg g$: $t = 0$.
    first_divides: usize,
    /// Otherwise $\deg s \lt \deg b - \deg g$ and
    /// $\deg t \lt \deg a - \deg g$.
    bounded: usize,
}

/// Asserts the degrees of the cofactors $s$ and $t$ of the extended GCD $g$
/// of $a$ and $b$ in the case of POL-R12 that holds, which it counts.
fn lowest_cofactors<K: CoefficientRing>(
    operands: (&Polynomial<K>, &Polynomial<K>),
    gcd: &Polynomial<K>,
    cofactors: (&Polynomial<K>, &Polynomial<K>),
    count: &mut Cofactors,
) {
    let (a, b) = operands;
    let (s, t) = cofactors;
    if b.is_zero() {
        assert!(t.is_zero(), "t = 0 for b = 0");
        assert_eq!(
            s.is_zero(),
            a.is_zero(),
            "s = 0 exactly when a = 0, for b = 0"
        );
        assert!(s.degree() <= Some(0), "s is a constant for b = 0");
        count.second_zero += 1;
        count.both_zero += usize::from(a.is_zero());
    } else if b.degree() == gcd.degree() {
        assert!(s.is_zero(), "s = 0 for deg b = deg g");
        assert_eq!(
            t.degree(),
            Some(0),
            "t is a nonzero constant for deg b = deg g"
        );
        count.second_divides += 1;
    } else if !a.is_zero() && a.degree() == gcd.degree() {
        assert!(t.is_zero(), "t = 0 for deg a = deg g");
        assert_eq!(
            s.degree(),
            Some(0),
            "s is a nonzero constant for deg a = deg g"
        );
        count.first_divides += 1;
    } else {
        let g = gcd.degree().unwrap();
        let (da, db) = (a.degree().unwrap(), b.degree().unwrap());
        assert!(
            s.degree().is_none_or(|d| d < db - g),
            "deg s < deg b - deg g"
        );
        assert!(
            t.degree().is_none_or(|d| d < da - g),
            "deg t < deg a - deg g"
        );
        count.bounded += 1;
    }
}

/// The GCD and the extended GCD on the triples `cases` of `inputs`: for the
/// case $(i, j, k)$ the operands are the inputs $a$ and $b$ at $i$ and $j$,
/// and in every second case $a c$ and $b c$ with the input $c$ at $k$, when
/// it is not zero. $g = \gcd(a, b)$ and the three results of the extended
/// GCD are canonical; $g$ is zero exactly when $a$ and $b$ are, and is
/// otherwise monic and divides both in the model; the extended GCD has the
/// same $g$, $s a + t b = g$ in the model, and its cofactors have the
/// degrees of POL-R12. As $g$ divides $a$ and $b$ and is a combination of
/// them, every common divisor divides it, so it is their monic GCD. Returns
/// the counts of the cases of POL-R12 and the number of GCDs of positive
/// degree.
fn gcd_properties<K, A>(
    ring: &PolynomialRing<K>,
    adapter: &A,
    inputs: &[Polynomial<K>],
    cases: &[(usize, usize, usize)],
) -> (Cofactors, usize)
where
    K: CoefficientField<Undecided = Infallible>,
    A: Modelled<Ring = Library<K>>,
    A::Model: FieldModel,
{
    let view = Polynomials { ring, adapter };
    let model = adapter.model();
    let label = adapter.label();
    let mut count = Cofactors::default();
    let mut nonconstant = 0;
    for (index, &(i, j, k)) in cases.iter().enumerate() {
        case(
            Lazy(|f| {
                write!(
                    f,
                    "GCDs over {label}: case {index}, polynomials {i}, {j}, {k}"
                )
            }),
            || {
                let context = &mut roomy();
                let factor = &inputs[k];
                let (a, b) = if index % 2 == 1 && !factor.is_zero() {
                    (
                        view.multiply(&inputs[i], factor, context),
                        view.multiply(&inputs[j], factor, context),
                    )
                } else {
                    (inputs[i].clone(), inputs[j].clone())
                };
                let gcd = view.checked("gcd(a, b)", ring.gcd(&a, &b, context), context);
                let bezout = ok("the extended GCD", ring.extended_gcd(&a, &b, context));
                let (s, t) = (bezout.left(), bezout.right());
                for (what, p) in [("s", s), ("t", t), ("g", bezout.gcd())] {
                    assert!(view.canonical(p, context), "{what} is canonical");
                }
                let (x, y, g) = (table(adapter, &a), table(adapter, &b), table(adapter, &gcd));
                assert_table(adapter, bezout.gcd(), &g, "the g of the extended GCD");
                assert_eq!(
                    gcd.is_zero(),
                    a.is_zero() && b.is_zero(),
                    "g = 0 for a = b = 0"
                );
                if !gcd.is_zero() {
                    assert_eq!(g.last(), Some(&model.one()), "g is monic");
                    assert!(table_remainder(model, &x, &g).is_empty(), "g divides a");
                    assert!(table_remainder(model, &y, &g).is_empty(), "g divides b");
                }
                let combination = table_sum(
                    model,
                    &table_product(model, &table(adapter, s), &x),
                    &table_product(model, &table(adapter, t), &y),
                );
                assert_eq!(combination, g, "s a + t b = g");
                lowest_cofactors((&a, &b), &gcd, (s, t), &mut count);
                if gcd.degree() > Some(0) {
                    nonconstant += 1;
                }
            },
        );
    }
    (count, nonconstant)
}

/// The product rule on the pairs `cases` of `inputs`: the derivative of the
/// product $p q$, and the sum of $p' q$ and $p q'$ formed by the ring, both
/// agree with $p' q + p q'$ formed in the model.
fn product_rule<K, A>(
    ring: &PolynomialRing<K>,
    adapter: &A,
    inputs: &[Polynomial<K>],
    cases: &[(usize, usize)],
) where
    K: CoefficientRing<Undecided = Infallible>,
    A: Modelled<Ring = Library<K>>,
{
    let view = Polynomials { ring, adapter };
    let model = adapter.model();
    let label = adapter.label();
    for &(i, j) in cases {
        let (p, q) = (&inputs[i], &inputs[j]);
        case(
            Lazy(|f| write!(f, "the product rule over {label}: polynomials {i} and {j}")),
            || {
                let context = &mut roomy();
                let (x, y) = (table(adapter, p), table(adapter, q));
                let expected = table_sum(
                    model,
                    &table_product(model, &table_derivative(model, &x), &y),
                    &table_product(model, &x, &table_derivative(model, &y)),
                );
                let product = view.multiply(p, q, context);
                assert_table(
                    adapter,
                    &view.derivative(&product, context),
                    &expected,
                    "(p q)'",
                );
                let left = view.multiply(&view.derivative(p, context), q, context);
                let right = view.multiply(p, &view.derivative(q, context), context);
                let sum = view.add(&left, &right, context);
                assert_table(adapter, &sum, &expected, "p' q + p q'");
            },
        );
    }
}

/// Powers and modular powers on the pairs `cases` of `inputs`, the base $a$
/// and the modulus $m$: for $k = 0, \dots, 6$, $a^k$ agrees with the
/// repeated product in the model; for a nonzero $m$ the modular power
/// agrees with $a^k$ modulo $m$ by repeated products in the model, and is
/// the remainder of the power by $m$ that the ring forms, and for
/// `large`, in every fourth case, the modular power to one of
/// `LARGE_EXPONENTS` in turn agrees with that of the model by repeated
/// squares; the zero modulus fails with `DivisionByZero`
/// for every exponent. Returns the numbers of zero and of nonzero constant
/// moduli.
fn powers<K, A>(
    ring: &PolynomialRing<K>,
    adapter: &A,
    inputs: &[Polynomial<K>],
    cases: &[(usize, usize)],
    large: bool,
) -> (usize, usize)
where
    K: CoefficientField<Undecided = Infallible>,
    A: Modelled<Ring = Library<K>>,
    A::Model: FieldModel,
{
    let view = Polynomials { ring, adapter };
    let model = adapter.model();
    let label = adapter.label();
    let (mut zero_moduli, mut constant_moduli) = (0, 0);
    for (index, &(i, j)) in cases.iter().enumerate() {
        let (a, m) = (&inputs[i], &inputs[j]);
        case(
            Lazy(|f| write!(f, "powers over {label}: case {index}, polynomials {i}, {j}")),
            || {
                let context = &mut roomy();
                let (x, modulus) = (table(adapter, a), table(adapter, m));
                let mut repeated = vec![model.one()];
                for k in 0..=6 {
                    let power = view.power(a, k, context);
                    assert_table(adapter, &power, &repeated, &format!("a^{k}"));
                    repeated = table_product(model, &repeated, &x);
                    if m.is_zero() {
                        let result = ring.power_mod(a, k, m, context);
                        assert!(divides_by_zero("a^k mod 0", result));
                        continue;
                    }
                    let what = format!("a^{k} mod m");
                    let reduced = view.checked(&what, ring.power_mod(a, k, m, context), context);
                    let expected = power_mod_by_products(model, &x, k, &modulus);
                    assert_table(adapter, &reduced, &expected, &what);
                    let remainder =
                        view.checked(&what, ring.remainder(&power, m, context), context);
                    assert!(
                        view.equal(&reduced, &remainder, context),
                        "{what}: a remainder"
                    );
                }
                if m.is_zero() {
                    let result = ring.power_mod(a, u64::MAX, m, context);
                    assert!(divides_by_zero("a^k mod 0", result));
                    zero_moduli += 1;
                    return;
                }
                if m.degree() == Some(0) {
                    constant_moduli += 1;
                }
                if large && index % 4 == 0 {
                    let k = LARGE_EXPONENTS[(index / 4) % LARGE_EXPONENTS.len()];
                    let what = format!("a^{k} mod m");
                    let reduced = view.checked(&what, ring.power_mod(a, k, m, context), context);
                    let expected = power_mod_by_squares(model, &x, k, &modulus);
                    assert_table(adapter, &reduced, &expected, &what);
                }
            },
        );
    }
    (zero_moduli, constant_moduli)
}

/// Evaluation as a ring homomorphism on the pairs `cases` of `inputs`, the
/// case $n$ at the point $n$ of `points`: the values of $a + b$, $a b$ and
/// the polynomial 1 are the sum and the product of the values of $a$ and
/// $b$ and the one of the model, also at the point zero. Every value is
/// canonical.
fn homomorphism<K, A>(
    ring: &PolynomialRing<K>,
    adapter: &A,
    inputs: &[Polynomial<K>],
    cases: &[(usize, usize)],
    points: &[K::Element],
) where
    K: CoefficientRing<Undecided = Infallible>,
    A: Modelled<Ring = Library<K>>,
{
    let view = Polynomials { ring, adapter };
    let model = adapter.model();
    let label = adapter.label();
    for (index, (&(i, j), point)) in cases.iter().zip(points).enumerate() {
        let (a, b) = (&inputs[i], &inputs[j]);
        case(
            Lazy(|f| {
                write!(
                    f,
                    "evaluation over {label}: case {index}, polynomials {i}, {j}"
                )
            }),
            || {
                let context = &mut roomy();
                let value = |p: &Polynomial<K>, context: &mut Context| {
                    let value = ok("p(c)", ring.evaluate(p, point, context));
                    assert!(adapter.canonical(&value), "a canonical value");
                    adapter.value(&value)
                };
                let (va, vb) = (value(a, context), value(b, context));
                let sum = view.add(a, b, context);
                assert_eq!(value(&sum, context), model.add(&va, &vb), "(a + b)(c)");
                let product = view.multiply(a, b, context);
                assert_eq!(
                    value(&product, context),
                    model.multiply(&va, &vb),
                    "(a b)(c)"
                );
                let one = view.one(context);
                assert_eq!(value(&one, context), model.one(), "1(c)");
            },
        );
    }
}

/// The monic form and the conventions of the GCD on the triples `cases` of
/// `inputs`, $a$, $b$ and $c$: the monic form of zero is zero, and that of
/// another $a$ is monic and $\mathrm{lc}(a)$ times it is $a$ in the model;
/// $\gcd(0, 0) = 0$, $\gcd(a, 0) = \gcd(0, a)$ is the monic form of $a$, and
/// the GCD with a nonzero constant, in both orders, is 1;
/// $\gcd(a, b) = \gcd(b, a)$, and a nonzero GCD leaves the remainder zero
/// of $a$ and of $b$, in the ring and in the model; for $c \ne 0$,
/// $\gcd(a c, b c)$ is the monic form of $c$ times $\gcd(a, b)$; and for
/// $b \ne 0$ the remainder alone is the remainder of the division with
/// remainder, and for $b = 0$ both fail with `DivisionByZero`.
fn conventions<K, A>(
    ring: &PolynomialRing<K>,
    adapter: &A,
    inputs: &[Polynomial<K>],
    cases: &[(usize, usize, usize)],
) where
    K: CoefficientField<Undecided = Infallible>,
    A: Modelled<Ring = Library<K>>,
    A::Model: FieldModel,
{
    let view = Polynomials { ring, adapter };
    let model = adapter.model();
    let label = adapter.label();
    let context = &mut roomy();
    let zero = view.zero(context);
    let one = view.one(context);
    assert!(
        view.checked("monic(0)", ring.monic(&zero, context), context)
            .is_zero()
    );
    assert!(
        view.checked("gcd(0, 0)", ring.gcd(&zero, &zero, context), context)
            .is_zero()
    );
    for (index, &(i, j, k)) in cases.iter().enumerate() {
        let (a, b, c) = (&inputs[i], &inputs[j], &inputs[k]);
        case(
            Lazy(|f| {
                write!(
                    f,
                    "conventions over {label}: case {index}, polynomials {i}, {j}, {k}"
                )
            }),
            || {
                let context = &mut roomy();
                let x = table(adapter, a);
                let monic = view.checked("monic(a)", ring.monic(a, context), context);
                let normal = table(adapter, &monic);
                if a.is_zero() {
                    assert!(monic.is_zero(), "monic(0) = 0");
                } else {
                    assert_eq!(normal.last(), Some(&model.one()), "monic(a) is monic");
                    let leading = x.last().unwrap();
                    assert_eq!(
                        table_scaled(model, leading, &normal),
                        x,
                        "lc(a) monic(a) = a"
                    );
                }
                let left = view.checked("gcd(a, 0)", ring.gcd(a, &zero, context), context);
                assert_table(adapter, &left, &normal, "gcd(a, 0)");
                let right = view.checked("gcd(0, a)", ring.gcd(&zero, a, context), context);
                assert_table(adapter, &right, &normal, "gcd(0, a)");
                let constant = match c.coefficients().last() {
                    Some(leading) => view.constant(leading, context),
                    None => one.clone(),
                };
                for (what, gcd) in [
                    ("gcd(a, k)", ring.gcd(a, &constant, context)),
                    ("gcd(k, a)", ring.gcd(&constant, a, context)),
                ] {
                    let gcd = view.checked(what, gcd, context);
                    assert_table(adapter, &gcd, &[model.one()], what);
                }
                let gcd = view.checked("gcd(a, b)", ring.gcd(a, b, context), context);
                let g = table(adapter, &gcd);
                let swapped = view.checked("gcd(b, a)", ring.gcd(b, a, context), context);
                assert_table(adapter, &swapped, &g, "gcd(b, a)");
                if !gcd.is_zero() {
                    for (what, p) in [("a", a), ("b", b)] {
                        let remainder = ring.remainder(p, &gcd, context);
                        let remainder = view.checked("remainder by g", remainder, context);
                        assert!(remainder.is_zero(), "g divides {what}");
                        let modelled = table_remainder(model, &table(adapter, p), &g);
                        assert!(modelled.is_empty(), "g divides {what} in the model");
                    }
                }
                if !c.is_zero() {
                    let (ac, bc) = (view.multiply(a, c, context), view.multiply(b, c, context));
                    let common = view.checked("gcd(ac, bc)", ring.gcd(&ac, &bc, context), context);
                    let monic_c = view.checked("monic(c)", ring.monic(c, context), context);
                    let expected = table_product(model, &table(adapter, &monic_c), &g);
                    assert_table(
                        adapter,
                        &common,
                        &expected,
                        "gcd(ac, bc) = monic(c) gcd(a, b)",
                    );
                }
                if b.is_zero() {
                    assert!(divides_by_zero("a rem 0", ring.remainder(a, b, context)));
                    let division = ring.divide_with_remainder(a, b, context);
                    assert!(divides_by_zero("a / 0", division));
                } else {
                    let remainder = view.checked("a rem b", ring.remainder(a, b, context), context);
                    let division = ok("a / b", ring.divide_with_remainder(a, b, context));
                    let expected = table(adapter, division.remainder());
                    assert_table(adapter, &remainder, &expected, "a rem b");
                }
            },
        );
    }
}

/// Evaluation against Horner's rule in the model, for the input at
/// `indices[n]` and the point `points[n]`; every value is canonical.
fn horner_agreement<K, A>(
    ring: &PolynomialRing<K>,
    adapter: &A,
    inputs: &[Polynomial<K>],
    indices: &[usize],
    points: &[K::Element],
) where
    K: CoefficientRing<Undecided = Infallible>,
    A: Modelled<Ring = Library<K>>,
{
    let model = adapter.model();
    let label = adapter.label();
    for (index, (&i, point)) in indices.iter().zip(points).enumerate() {
        let a = &inputs[i];
        case(
            Lazy(|f| {
                write!(
                    f,
                    "Horner's rule over {label}: case {index}, polynomial {i}"
                )
            }),
            || {
                let context = &mut roomy();
                let value = ok("a(c)", ring.evaluate(a, point, context));
                assert!(adapter.canonical(&value), "a canonical value");
                let expected = horner(model, &table(adapter, a), &adapter.value(point));
                assert_eq!(adapter.value(&value), expected, "a(c)");
            },
        );
    }
}

/// The cases of the GCD checks on a pool of `len` inputs, the zero
/// polynomial first: the zero operands $(0, 0)$, then `CASES` $- 1$ drawn
/// triples.
fn gcd_cases(len: usize, sequence: &mut Sequence) -> Vec<(usize, usize, usize)> {
    let mut cases = vec![(0, 0, 0)];
    cases.extend(triples(len, CASES - 1, sequence));
    cases
}

/// `CASES` indices into `inputs`.
fn indices<T>(inputs: &[T], sequence: &mut Sequence) -> Vec<usize> {
    (0..CASES).map(|_| sequence.index(inputs.len())).collect()
}

// ---------------------------------------------------------------------------
// The properties

// Division with remainder over $\mathbb{Q}$ and the five prime fields, 1,000
// pairs from a fixed seed for each field: $a = q b + r$ in the model and
// $\deg r \lt \deg b$, with $q = 0$ and $r = a$ below the degree of the
// divisor, and `DivisionByZero` for the zero divisor; the pairs meet both.
#[test]
fn division_with_remainder_satisfies_its_identity_and_degree_bound() {
    let mut sequence = Sequence::new(ALGORITHM_SEED ^ 1);
    let ring = rationals::polynomial_ring();
    let inputs = rational_pool(&ring, &mut sequence, 6, 9);
    let cases = pairs(inputs.len(), CASES, &mut sequence);
    let (zero, lower) = division_identity(&ring, &RATIONALS, &inputs, &cases);
    assert!(
        zero > 0 && lower > 0,
        "Q: {zero} zero divisors, {lower} lower dividends"
    );
    for field in prime_fields() {
        let ring = primes::polynomial_ring(&field);
        let inputs = prime_pool(&ring, &field, &mut sequence, 8);
        let cases = pairs(inputs.len(), CASES, &mut sequence);
        let (zero, lower) = division_identity(&ring, &field, &inputs, &cases);
        let label = field.label();
        assert!(
            zero > 0 && lower > 0,
            "{label}: {zero} zero divisors, {lower} lower dividends"
        );
    }
}

// The GCD and the extended GCD over $\mathbb{Q}$ and the five prime fields,
// 1,000 cases for each field, the two zero operands and 999 from a fixed
// seed, half of them with a common factor: the GCD is monic, or zero for
// two zero operands, divides both operands in the model and is $s a + t b$
// for the cofactors of the extended GCD, whose GCD is the same and whose
// cofactors have the degrees of POL-R12; the cases meet each of its four
// cases, $(0, 0, 0)$ among them, and GCDs of positive degree.
#[test]
fn greatest_common_divisors_are_monic_and_satisfy_bezout() {
    let mut sequence = Sequence::new(ALGORITHM_SEED ^ 2);
    let ring = rationals::polynomial_ring();
    let inputs = rational_pool(&ring, &mut sequence, 3, 3);
    let cases = gcd_cases(inputs.len(), &mut sequence);
    let mut results = vec![(
        "Q".to_owned(),
        gcd_properties(&ring, &RATIONALS, &inputs, &cases),
    )];
    for field in prime_fields() {
        let ring = primes::polynomial_ring(&field);
        let inputs = prime_pool(&ring, &field, &mut sequence, 4);
        let cases = gcd_cases(inputs.len(), &mut sequence);
        results.push((
            field.label(),
            gcd_properties(&ring, &field, &inputs, &cases),
        ));
    }
    for (label, (count, nonconstant)) in results {
        assert!(
            count.second_zero > 0
                && count.both_zero > 0
                && count.second_divides > 0
                && count.first_divides > 0
                && count.bounded > 0
                && nonconstant > 0,
            "{label}: {count:?}, {nonconstant} GCDs of positive degree"
        );
    }
}

// The product rule $(p q)' = p' q + p q'$ over $\mathbb{Q}$ and the five
// prime fields, 1,000 pairs from a fixed seed for each field, against the
// derivative and the product in the model, whose derivative takes the
// image of each degree in the field, as the characteristic requires.
#[test]
fn the_derivative_follows_leibniz() {
    let mut sequence = Sequence::new(ALGORITHM_SEED ^ 3);
    let ring = rationals::polynomial_ring();
    let inputs = rational_pool(&ring, &mut sequence, 6, 9);
    product_rule(
        &ring,
        &RATIONALS,
        &inputs,
        &pairs(inputs.len(), CASES, &mut sequence),
    );
    for field in prime_fields() {
        let ring = primes::polynomial_ring(&field);
        let inputs = prime_pool(&ring, &field, &mut sequence, 8);
        let cases = pairs(inputs.len(), CASES, &mut sequence);
        product_rule(&ring, &field, &inputs, &cases);
    }
}

// Powers and modular powers over $\mathbb{Q}$ and the five prime fields,
// 1,000 pairs of a base and a modulus from a fixed seed for each field:
// $a^k$ for $k \le 6$ is the repeated product, and the modular power is
// $a^k$ modulo $m$ in the model and the remainder of the power by $m$, so
// $a^0$ is the remainder of 1, zero modulo a constant; over $\mathbb F_p$
// also for exponents up to `u64::MAX`, against repeated squares in the
// model. The zero modulus fails with `DivisionByZero`, and the cases meet
// it and constant moduli. A test of the same name in `tests/polynomials.rs`
// checks the powers of $\mathbb{Q}[x]$ alone.
#[test]
fn powers_agree_with_repeated_products() {
    let mut sequence = Sequence::new(ALGORITHM_SEED ^ 4);
    let ring = rationals::polynomial_ring();
    let inputs = rational_pool(&ring, &mut sequence, 2, 3);
    let cases = pairs(inputs.len(), CASES, &mut sequence);
    let (zero, constant) = powers(&ring, &RATIONALS, &inputs, &cases, false);
    assert!(
        zero > 0 && constant > 0,
        "Q: {zero} zero, {constant} constant moduli"
    );
    for field in prime_fields() {
        let ring = primes::polynomial_ring(&field);
        let inputs = prime_pool(&ring, &field, &mut sequence, 8);
        let cases = pairs(inputs.len(), CASES, &mut sequence);
        let (zero, constant) = powers(&ring, &field, &inputs, &cases, true);
        let label = field.label();
        assert!(
            zero > 0 && constant > 0,
            "{label}: {zero} zero, {constant} constant moduli"
        );
    }
}

// Evaluation is a ring homomorphism over $\mathbb{Q}$ and the five prime
// fields, 1,000 pairs and points from a fixed seed for each field, every
// eighth point zero, where $c^0 = 1$: the values of a sum, a product and
// the polynomial 1, in the model.
#[test]
fn evaluation_is_a_ring_homomorphism() {
    let mut sequence = Sequence::new(ALGORITHM_SEED ^ 5);
    let ring = rationals::polynomial_ring();
    let inputs = rational_pool(&ring, &mut sequence, 6, 9);
    let cases = pairs(inputs.len(), CASES, &mut sequence);
    let at = points(&RATIONALS, &mut sequence, &mut small_point);
    homomorphism(&ring, &RATIONALS, &inputs, &cases, &at);
    for field in prime_fields() {
        let ring = primes::polynomial_ring(&field);
        let inputs = prime_pool(&ring, &field, &mut sequence, 8);
        let cases = pairs(inputs.len(), CASES, &mut sequence);
        let at = points(&field, &mut sequence, &mut |s| field.sample(s));
        homomorphism(&ring, &field, &inputs, &cases, &at);
    }
}

// The monic form and the conventions of the GCD over $\mathbb{Q}$ and the
// five prime fields, 1,000 triples from a fixed seed for each field: the
// monic forms, the GCDs with zero and with constants, symmetry,
// divisibility, $\gcd(a c, b c)$ as the monic form of $c$ times
// $\gcd(a, b)$, and the remainder alone as the remainder of the division.
#[test]
fn monic_forms_and_gcd_conventions_hold() {
    let mut sequence = Sequence::new(ALGORITHM_SEED ^ 6);
    let ring = rationals::polynomial_ring();
    let inputs = rational_pool(&ring, &mut sequence, 3, 3);
    let cases = triples(inputs.len(), CASES, &mut sequence);
    conventions(&ring, &RATIONALS, &inputs, &cases);
    for field in prime_fields() {
        let ring = primes::polynomial_ring(&field);
        let inputs = prime_pool(&ring, &field, &mut sequence, 4);
        let cases = triples(inputs.len(), CASES, &mut sequence);
        conventions(&ring, &field, &inputs, &cases);
    }
}

// Evaluation agrees with Horner's rule in the model over $\mathbb{Q}$ and the
// five prime fields, 1,000 polynomials and points from a fixed seed for each
// field, every eighth point zero. Over $\mathbb{Q}$ the polynomials have
// degree at most 6 and the coefficients and points are $n / d$ with
// $\lvert n \rvert, d \le 9$, which the model of `i128` fractions serves.
#[test]
fn evaluation_agrees_with_the_coefficient_model() {
    let mut sequence = Sequence::new(ALGORITHM_SEED ^ 7);
    let ring = rationals::polynomial_ring();
    let inputs = rational_pool(&ring, &mut sequence, 6, 9);
    let chosen = indices(&inputs, &mut sequence);
    let at = points(&RATIONALS, &mut sequence, &mut small_point);
    horner_agreement(&ring, &RATIONALS, &inputs, &chosen, &at);
    for field in prime_fields() {
        let ring = primes::polynomial_ring(&field);
        let inputs = prime_pool(&ring, &field, &mut sequence, 8);
        let chosen = indices(&inputs, &mut sequence);
        let at = points(&field, &mut sequence, &mut |s| field.sample(s));
        horner_agreement(&ring, &field, &inputs, &chosen, &at);
    }
}

// ---------------------------------------------------------------------------
// One implementation, through the coefficient traits

/// The constant $n \cdot 1$, through `from_integer` of the coefficient ring.
fn constant<K>(ring: &PolynomialRing<K>, n: i64, c: &mut Context) -> Polynomial<K>
where
    K: CoefficientRing<Undecided = Infallible>,
{
    let value = ring
        .coefficient_ring()
        .from_integer(&Integer::from(n), c)
        .unwrap();
    ring.constant(&value, c).unwrap()
}

/// The polynomial $\sum_i c_i x^i$ of the integers `coefficients` from
/// degree zero up, through the methods of the ring alone.
fn dense<K>(ring: &PolynomialRing<K>, coefficients: &[i64], c: &mut Context) -> Polynomial<K>
where
    K: CoefficientRing<Undecided = Infallible>,
{
    let x = ring.generator(c).unwrap();
    let mut total = ring.zero(c).unwrap();
    for (degree, &n) in (0_u64..).zip(coefficients) {
        let power = ring.power(&x, degree, c).unwrap();
        let term = ring.multiply(&constant(ring, n, c), &power, c).unwrap();
        total = ring.add(&total, &term, c).unwrap();
    }
    total
}

/// Whether `a` and `b` are equal: their difference, formed by the ring,
/// is the zero polynomial.
fn same<K>(ring: &PolynomialRing<K>, a: &Polynomial<K>, b: &Polynomial<K>, c: &mut Context) -> bool
where
    K: CoefficientRing<Undecided = Infallible>,
{
    ring.subtract(a, b, c).unwrap().is_zero()
}

/// Whether the elements `a` and `b` of `k` are equal: the zero test finds
/// their difference zero.
fn same_element<K>(k: &K, a: &K::Element, b: &K::Element, c: &mut Context) -> bool
where
    K: CoefficientRing<Undecided = Infallible>,
{
    let difference = k.subtract(a, b, c).unwrap();
    k.zero_test(&difference, c).unwrap() == ZeroTest::Zero
}

/// The derivative and evaluation, written once for every coefficient ring
/// whose zero test decides, through the methods of the ring and of the
/// coefficient trait alone: $(x^3)' = 3 x^2$, the value of $x^2 + 1$ at 2
/// is 5, and its value at 0 is 1, with $0^0 = 1$.
fn derivative_and_evaluation_hold<K>(ring: &PolynomialRing<K>, c: &mut Context)
where
    K: CoefficientRing<Undecided = Infallible>,
{
    let k = ring.coefficient_ring();
    let cube = dense(ring, &[0, 0, 0, 1], c);
    let derivative = ring.derivative(&cube, c).unwrap();
    assert!(
        same(ring, &derivative, &dense(ring, &[0, 0, 3], c), c),
        "(x^3)'"
    );
    let p = dense(ring, &[1, 0, 1], c);
    let two = k.from_integer(&Integer::from(2_i64), c).unwrap();
    let five = k.from_integer(&Integer::from(5_i64), c).unwrap();
    let value = ring.evaluate(&p, &two, c).unwrap();
    assert!(same_element(k, &value, &five, c), "(x^2 + 1)(2)");
    let zero = k.zero(c).unwrap();
    let one = k.one(c).unwrap();
    let value = ring.evaluate(&p, &zero, c).unwrap();
    assert!(same_element(k, &value, &one, c), "(x^2 + 1)(0)");
}

/// Modular powers, division with remainder and the GCDs, written once for
/// every coefficient field whose zero test decides, through the methods of
/// the ring and of the coefficient traits alone: $x^5 \bmod (x^2 + 1) = x$
/// and $x^0 \bmod 3 = 0$; $x^3 + 2 x + 1 = x (x^2 - 1) + (3 x + 1)$; and
/// the GCD of $(x + 1)^2 (x + 2)$ and $(x + 1)(x + 3)$ is $x + 1$, which
/// the extended GCD gives as $s a + t b$.
fn field_algorithms_hold<K>(ring: &PolynomialRing<K>, c: &mut Context)
where
    K: CoefficientField<Undecided = Infallible>,
{
    let x = ring.generator(c).unwrap();
    let modulus = dense(ring, &[1, 0, 1], c);
    let power = ring.power_mod(&x, 5, &modulus, c).unwrap();
    assert!(same(ring, &power, &x, c), "x^5 mod (x^2 + 1)");
    let power = ring.power_mod(&x, 0, &constant(ring, 3, c), c).unwrap();
    assert!(power.is_zero(), "x^0 mod 3");
    let a = dense(ring, &[1, 2, 0, 1], c);
    let b = dense(ring, &[-1, 0, 1], c);
    let division = ring.divide_with_remainder(&a, &b, c).unwrap();
    assert!(same(ring, division.quotient(), &x, c), "the quotient");
    let remainder = dense(ring, &[1, 3], c);
    assert!(
        same(ring, division.remainder(), &remainder, c),
        "the remainder"
    );
    let a = dense(ring, &[2, 5, 4, 1], c);
    let b = dense(ring, &[3, 4, 1], c);
    let gcd = ring.gcd(&a, &b, c).unwrap();
    assert!(same(ring, &gcd, &dense(ring, &[1, 1], c), c), "the GCD");
    let bezout = ring.extended_gcd(&a, &b, c).unwrap();
    let left = ring.multiply(bezout.left(), &a, c).unwrap();
    let right = ring.multiply(bezout.right(), &b, c).unwrap();
    let combination = ring.add(&left, &right, c).unwrap();
    assert!(same(ring, &combination, &gcd, c), "s a + t b");
    assert!(
        same(ring, bezout.gcd(), &gcd, c),
        "the g of the extended GCD"
    );
}

// The shared algorithms reach the coefficients only through the coefficient
// traits: the helpers above are written once, for every coefficient ring or
// field whose zero test decides, with no bound on the elements, and are
// instantiated with $\mathbb{Q}$ and with $\mathbb F_7$, where 2, 3 and 5 are
// not zero; the derivative and evaluation also with $\mathbb{Q}[x]$ as the
// coefficient ring of $\mathbb{Q}[x][y]$. The one derivative, the one
// evaluation and the one modular power serve every coefficient ring; the
// `compile_fail` documentation test of `power_mod` shows that the prime
// fields have no modular power of their own.
#[test]
fn shared_algorithms_reach_coefficients_only_through_the_trait() {
    let c = &mut roomy();
    let rationals: PolynomialRing<Rationals> = PolynomialRing::new(Rationals, "x", c).unwrap();
    derivative_and_evaluation_hold(&rationals, c);
    field_algorithms_hold(&rationals, c);
    let f7 = PrimeField::new(7, c).unwrap();
    let residues: PolynomialRing<PrimeField> = PolynomialRing::new(f7, "x", c).unwrap();
    derivative_and_evaluation_hold(&residues, c);
    field_algorithms_hold(&residues, c);
    let nested: PolynomialRing<PolynomialRing<Rationals>> =
        PolynomialRing::new(rationals, "y", c).unwrap();
    derivative_and_evaluation_hold(&nested, c);
}
