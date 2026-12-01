//! The polynomial rings as coefficient rings under the property checks: the
//! adapter of a polynomial ring over the adapter of its coefficient ring,
//! the model of coefficient tables over the model of the coefficient ring,
//! the family of zero tests from a fixed seed and the small coefficients of
//! the samples of $\mathbb{Q}\[x\]$.
//!
//! The operations of the checks are the methods of `CoefficientRing` for
//! `PolynomialRing` through [`Library`]; the adapter only reads stored forms
//! and builds inputs. A polynomial has no public constructor: only the
//! operations of its ring build one. The adapter therefore builds the
//! element of a model value and its large elements through the operations
//! of the ring, the generator, its powers, constants, products and sums, as
//! the adapter of the prime fields builds its elements through
//! `from_integer`, and checks every element that it builds against the
//! table that it was built from. The coefficients are those that the adapter
//! of the coefficient ring builds, and the adapter reads a polynomial
//! through `degrees` and `coefficients`, each coefficient through the
//! adapter of the coefficient ring.
//!
//! A value of the model is the table of the values of the coefficients from
//! degree zero up to the degree, whose last value is not zero; the zero
//! polynomial has the empty table. Sums, differences and negations of the
//! tables are those of the coefficient model at each degree, and products
//! the sums of the products of the coefficient model, so the model shares no
//! step with the polynomials of the library. The model of $\mathbb{Q}$ is a
//! fraction of two `i128`s that panics on an overflow, so the sampled
//! coefficients of $\mathbb{Q}\[x\]$ are small, numerators of at most 9 in
//! absolute value over denominators of at most 9, and the samples have
//! degree at most 3: the coefficients of a product of three samples then
//! have denominators that divide $2520^3 \lt 2^{35}$ and numerators below
//! $2^{48}$, far below $2^{127}$.

use std::convert::Infallible;
use std::fmt;

use kalyx::coefficient::CoefficientRing;
use kalyx::polynomial::{Polynomial, PolynomialRing};

use super::elements::CASES;
use super::rationals::{Fraction, RationalAdapter};
use super::{
    Elements, Inspect, Library, Model, Modelled, Polynomials, Value, exact_zero_test, roomy,
};
use crate::support::Sequence;

/// The number of degrees of the sampled polynomials, 0 to 3, and of the
/// terms of the large polynomials.
const SAMPLE_DEGREES: usize = 4;

/// The large polynomials have their terms below this degree, so that the
/// products of three stay below the default `max_exponent` of 4096.
const LARGE_DEGREE: i64 = 1_000;

/// A polynomial of the model: the values of its coefficients from degree
/// zero up to its degree, the last one not zero; the zero polynomial has
/// none.
#[derive(Clone, Debug, PartialEq)]
pub struct Table<V>(Vec<V>);

impl<V: fmt::Display> fmt::Display for Table<V> {
    /// The values in brackets, separated by commas: no value of the
    /// coefficient models holds a comma, so equal texts are equal tables.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let values: Vec<String> = self.0.iter().map(ToString::to_string).collect();
        write!(f, "[{}]", values.join(", "))
    }
}

/// The polynomials over the model `M` as coefficient tables.
pub struct Tables<'a, M>(&'a M);

impl<M: Model> Tables<'_, M> {
    /// The table of `values` without its trailing zeros.
    fn trimmed(&self, mut values: Vec<M::Value>) -> Table<M::Value> {
        let zero = self.0.zero();
        while values.last() == Some(&zero) {
            values.pop();
        }
        Table(values)
    }

    /// The value of `table` at `degree`, zero above its degree.
    fn at(&self, table: &Table<M::Value>, degree: usize) -> M::Value {
        table
            .0
            .get(degree)
            .cloned()
            .unwrap_or_else(|| self.0.zero())
    }
}

impl<M: Model> Model for Tables<'_, M> {
    type Value = Table<M::Value>;

    fn label(&self) -> String {
        format!("coefficient tables over {}", self.0.label())
    }

    fn zero(&self) -> Table<M::Value> {
        Table(Vec::new())
    }

    fn one(&self) -> Table<M::Value> {
        self.trimmed(vec![self.0.one()])
    }

    fn integer(&self, n: i128) -> Table<M::Value> {
        self.trimmed(vec![self.0.integer(n)])
    }

    fn add(&self, a: &Table<M::Value>, b: &Table<M::Value>) -> Table<M::Value> {
        let length = a.0.len().max(b.0.len());
        let values = (0..length)
            .map(|i| self.0.add(&self.at(a, i), &self.at(b, i)))
            .collect();
        self.trimmed(values)
    }

    fn subtract(&self, a: &Table<M::Value>, b: &Table<M::Value>) -> Table<M::Value> {
        let length = a.0.len().max(b.0.len());
        let values = (0..length)
            .map(|i| self.0.subtract(&self.at(a, i), &self.at(b, i)))
            .collect();
        self.trimmed(values)
    }

    fn multiply(&self, a: &Table<M::Value>, b: &Table<M::Value>) -> Table<M::Value> {
        if a.0.is_empty() || b.0.is_empty() {
            return self.zero();
        }
        let mut values = vec![self.0.zero(); a.0.len() + b.0.len() - 1];
        for (i, x) in a.0.iter().enumerate() {
            for (j, y) in b.0.iter().enumerate() {
                let term = self.0.multiply(x, y);
                values[i + j] = self.0.add(&values[i + j], &term);
            }
        }
        self.trimmed(values)
    }

    fn negate(&self, a: &Table<M::Value>) -> Table<M::Value> {
        self.trimmed(a.0.iter().map(|x| self.0.negate(x)).collect())
    }
}

/// The adapter of the polynomial ring over the coefficient ring `K`, with
/// the adapter `A` of `K`, which reads and builds the coefficients and
/// whose model the tables extend.
pub struct PolynomialRingAdapter<'a, K, A>
where
    K: CoefficientRing<Undecided = Infallible>,
    A: Modelled<Ring = Library<K>>,
{
    ring: Library<PolynomialRing<K>>,
    coefficients: &'a A,
    model: Tables<'a, A::Model>,
    /// Draws the value of a sampled coefficient, which may be zero.
    small: fn(&A, &mut Sequence) -> Value<A>,
}

impl<'a, K, A> PolynomialRingAdapter<'a, K, A>
where
    K: CoefficientRing<Undecided = Infallible>,
    A: Modelled<Ring = Library<K>>,
{
    /// The adapter of `ring`, whose coefficients `coefficients` reads and
    /// builds, and whose sampled coefficients `small` draws.
    pub fn new(
        ring: PolynomialRing<K>,
        coefficients: &'a A,
        small: fn(&A, &mut Sequence) -> Value<A>,
    ) -> Self {
        Self {
            ring: Library(ring),
            coefficients,
            model: Tables(coefficients.model()),
            small,
        }
    }

    /// The polynomial ring.
    pub fn polynomial_ring(&self) -> &PolynomialRing<K> {
        &self.ring.0
    }

    /// The polynomials of the ring over the adapter of the coefficients,
    /// through the inherent operations of the ring.
    pub fn view(&self) -> Polynomials<'_, K, A> {
        Polynomials {
            ring: &self.ring.0,
            adapter: self.coefficients,
        }
    }

    /// The polynomial with the terms `terms`, assembled by the view.
    fn assembled(&self, terms: &[(u64, K::Element)]) -> Polynomial<K> {
        self.view().polynomial(terms, &mut roomy())
    }
}

impl<K, A> Inspect for PolynomialRingAdapter<'_, K, A>
where
    K: CoefficientRing<Undecided = Infallible>,
    A: Modelled<Ring = Library<K>>,
{
    type Ring = Library<PolynomialRing<K>>;

    fn ring(&self) -> &Library<PolynomialRing<K>> {
        &self.ring
    }

    fn label(&self) -> String {
        format!(
            "the polynomials in {} over {}",
            self.ring.0.variable(),
            self.coefficients.label()
        )
    }

    /// The characteristic of the coefficient ring.
    fn characteristic(&self) -> u64 {
        self.coefficients.characteristic()
    }

    /// Each degree with the stored form of its coefficient.
    fn representation(&self, p: &Polynomial<K>) -> String {
        self.view().representation(p)
    }

    /// Whether the stored form is canonical, read without an operation: the
    /// degrees strictly increase, there is one coefficient for each, every
    /// coefficient is canonical and not the stored form of zero, the degree
    /// is the last degree, and the polynomial is zero exactly when it has no
    /// term.
    fn canonical(&self, p: &Polynomial<K>) -> bool {
        let (degrees, coefficients) = (p.degrees(), p.coefficients());
        degrees.windows(2).all(|pair| pair[0] < pair[1])
            && degrees.len() == coefficients.len()
            && coefficients
                .iter()
                .all(|c| self.coefficients.canonical(c) && !self.coefficients.stored_zero(c))
            && p.degree() == degrees.last().copied()
            && p.is_zero() == degrees.is_empty()
    }

    /// Whether the polynomial has no term.
    fn stored_zero(&self, p: &Polynomial<K>) -> bool {
        p.degrees().is_empty()
    }
}

impl<'a, K, A> Modelled for PolynomialRingAdapter<'a, K, A>
where
    K: CoefficientRing<Undecided = Infallible>,
    A: Modelled<Ring = Library<K>>,
{
    type Model = Tables<'a, A::Model>;

    fn model(&self) -> &Tables<'a, A::Model> {
        &self.model
    }

    /// The values of the coefficients from degree zero up to the degree,
    /// zero where the polynomial has no term, each read by the adapter of
    /// the coefficients. The table is not trimmed, so a stored zero
    /// coefficient at the top would not be the model value.
    fn value(&self, p: &Polynomial<K>) -> Table<Value<A>> {
        let model = self.coefficients.model();
        let length = p
            .degree()
            .map_or(0, |degree| usize::try_from(degree).unwrap() + 1);
        let mut values = vec![model.zero(); length];
        for (degree, c) in p.degrees().iter().zip(p.coefficients()) {
            values[usize::try_from(*degree).unwrap()] = self.coefficients.value(c);
        }
        Table(values)
    }

    /// The polynomial of `table`, assembled through the operations of the
    /// ring from the coefficients that the adapter of the coefficient ring
    /// builds, one for each nonzero value, and checked to hold `table`.
    fn element(&self, table: &Table<Value<A>>) -> Polynomial<K> {
        let zero = self.coefficients.model().zero();
        let terms: Vec<(u64, K::Element)> = table
            .0
            .iter()
            .zip(0_u64..)
            .filter(|(value, _)| **value != zero)
            .map(|(value, degree)| (degree, self.coefficients.element(value)))
            .collect();
        let element = self.assembled(&terms);
        assert_eq!(
            self.value(&element),
            *table,
            "{}: the element of {table}",
            self.label()
        );
        element
    }

    fn agrees(&self, p: &Polynomial<K>, table: &Table<Value<A>>) -> bool {
        self.value(p) == *table
    }

    /// The terms in increasing degree, each the display text of its
    /// coefficient followed by the power of the variable; 0 for the zero
    /// polynomial.
    fn text(&self, p: &Polynomial<K>) -> String {
        if p.degrees().is_empty() {
            return "0".into();
        }
        let variable = self.ring.0.variable();
        let terms: Vec<String> = p
            .degrees()
            .iter()
            .zip(p.coefficients())
            .map(|(degree, c)| format!("({}) {variable}^{degree}", self.coefficients.text(c)))
            .collect();
        terms.join(" + ")
    }

    /// Zero, one, a constant $n \cdot 1$ with $\lvert n \rvert \le 9$, a
    /// power $x^k$ with $k \le 3$, or a polynomial of degree at most 3 whose
    /// coefficients are drawn small, zero among them.
    fn sample(&self, random: &mut Sequence) -> Table<Value<A>> {
        let coefficients = self.coefficients.model();
        match random.index(8) {
            0 => self.model.zero(),
            1 => self.model.one(),
            2 => self.model.integer(i128::from(random.next_in(-9, 9))),
            3 => {
                let mut values = vec![coefficients.zero(); random.index(SAMPLE_DEGREES)];
                values.push(coefficients.one());
                self.model.trimmed(values)
            }
            _ => {
                let length = random.index(SAMPLE_DEGREES) + 1;
                let values = (0..length)
                    .map(|_| (self.small)(self.coefficients, random))
                    .collect();
                self.model.trimmed(values)
            }
        }
    }

    /// A sparse polynomial of up to four terms below degree 1,000, whose
    /// coefficients are the large elements of the adapter of the coefficient
    /// ring, assembled through the operations of the ring; a degree drawn
    /// twice is drawn again.
    fn large(&self, random: &mut Sequence) -> Polynomial<K> {
        let count = random.index(SAMPLE_DEGREES) + 1;
        let mut degrees: Vec<u64> = Vec::new();
        while degrees.len() < count {
            let degree = u64::try_from(random.next_in(0, LARGE_DEGREE - 1)).unwrap();
            if !degrees.contains(&degree) {
                degrees.push(degree);
            }
        }
        let terms: Vec<(u64, K::Element)> = degrees
            .into_iter()
            .map(|degree| (degree, self.coefficients.large(random)))
            .collect();
        self.assembled(&terms)
    }
}

/// A small rational for the coefficients of the samples of
/// $\mathbb{Q}\[x\]$: a numerator in $[-9, 9]$ over a denominator in
/// $[1, 9]$.
pub fn small_rational(_: &RationalAdapter, random: &mut Sequence) -> Fraction {
    let numerator = random.next_in(-9, 9);
    let denominator = random.next_in(1, 9);
    Fraction::new(i128::from(numerator), i128::from(denominator))
}

/// The zero test from a fixed seed, on the ring layer alone: for each of
/// 1,000 sampled values, built by the adapter, the zero test is zero exactly
/// when the value is the zero of the model, and agrees with the stored form;
/// the negation agrees with the model, its sum with the element and the
/// difference of the element with itself are zero, and the negation of the
/// negation has the stored form of the element. The samples meet zero.
pub fn zero_tests<A: Modelled>(adapter: &A, seed: u64) {
    let model = adapter.model();
    let ring = Elements(adapter);
    let mut random = Sequence::new(seed);
    let c = &mut roomy();
    let mut zeros = 0;
    for _ in 0..CASES {
        let value = adapter.sample(&mut random);
        let a = adapter.element(&value);
        let zero = value == model.zero();
        assert_eq!(
            exact_zero_test(adapter, &a, c),
            zero,
            "the zero test of {value}"
        );
        let negation = ring.negate(&a, c);
        let expected = model.negate(&value);
        assert!(
            adapter.agrees(&negation, &expected),
            "-a: {} is not {expected}",
            adapter.text(&negation)
        );
        let sum = ring.add(&a, &negation, c);
        assert!(exact_zero_test(adapter, &sum, c), "a + (-a) is zero");
        let difference = ring.subtract(&a, &a, c);
        assert!(exact_zero_test(adapter, &difference, c), "a - a is zero");
        let back = ring.negate(&negation, c);
        assert!(ring.same(&back, &a), "-(-a) = a for {value}");
        zeros += usize::from(zero);
    }
    assert!(zeros > 0, "{}: the samples meet zero", adapter.label());
}
