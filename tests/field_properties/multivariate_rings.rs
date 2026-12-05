//! The multivariate polynomial rings as coefficient rings under the property
//! checks: the adapter of a multivariate ring over the adapter of its
//! coefficient ring, an independent sparse polynomial model over the model of
//! the coefficient ring, and accounting/cancellation helpers for both the
//! `CoefficientRing` methods and multivariate operations.

use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::convert::Infallible;
use std::fmt;

use kalyx::coefficient::CoefficientRing;
use kalyx::multivariate::{MonomialOrder, MultivariatePolynomial, MultivariateRing};
use kalyx::{Context, Limits};

use super::accounting::{Check, Run, cancellation, work_accounting};
use super::{Inspect, Library, Model, Modelled, Value, roomy};
use crate::support::Sequence;

/// Maximum exponent per variable in sampled bivariate polynomials, keeping
/// three-way products over $\mathbb{Q}$ well within `i128` fraction bounds.
const SAMPLE_MAX_EXPONENT: i64 = 2;

/// Maximum number of terms in a sampled multivariate polynomial.
const SAMPLE_MAX_TERMS: usize = 4;

/// Maximum exponent per variable in large sparse multivariate polynomials, so
/// three-way products stay below the default `max_exponent` of 4096.
const LARGE_MAX_EXPONENT: i64 = 500;

/// An independent sparse polynomial in the model: a map from exponent vectors
/// to nonzero coefficient values.
#[derive(Clone, Debug, PartialEq)]
pub struct SparsePolynomial<V>(BTreeMap<Vec<u32>, V>);

impl<V: fmt::Display> fmt::Display for SparsePolynomial<V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.0.is_empty() {
            return write!(f, "0");
        }
        let entries: Vec<String> = self
            .0
            .iter()
            .map(|(powers, value)| {
                let exps: Vec<String> = powers.iter().map(ToString::to_string).collect();
                format!("[{}]: {value}", exps.join(","))
            })
            .collect();
        write!(f, "{{{}}}", entries.join("; "))
    }
}

/// Sparse multivariate polynomials over the coefficient model `M`.
pub struct SparseModel<'a, M> {
    coefficients: &'a M,
    arity: usize,
}

impl<'a, M: Model> SparseModel<'a, M> {
    /// Creates a sparse model over `coefficients` with `arity` variables.
    pub const fn new(coefficients: &'a M, arity: usize) -> Self {
        Self {
            coefficients,
            arity,
        }
    }

    /// Removes any zero coefficients and checks exponent vector lengths.
    pub fn trimmed(&self, terms: BTreeMap<Vec<u32>, M::Value>) -> SparsePolynomial<M::Value> {
        let zero = self.coefficients.zero();
        let kept = terms
            .into_iter()
            .filter(|(powers, value)| {
                assert_eq!(powers.len(), self.arity, "sparse model arity mismatch");
                *value != zero
            })
            .collect();
        SparsePolynomial(kept)
    }

    /// Inserts `value` for `powers` into `terms`, adding to any existing entry.
    fn insert_add(
        &self,
        terms: &mut BTreeMap<Vec<u32>, M::Value>,
        powers: Vec<u32>,
        value: M::Value,
    ) {
        let updated = match terms.get(&powers) {
            Some(existing) => self.coefficients.add(existing, &value),
            None => value,
        };
        if updated == self.coefficients.zero() {
            terms.remove(&powers);
        } else {
            terms.insert(powers, updated);
        }
    }
}

impl<M: Model> Model for SparseModel<'_, M> {
    type Value = SparsePolynomial<M::Value>;

    fn label(&self) -> String {
        format!(
            "sparse polynomials in {} variables over {}",
            self.arity,
            self.coefficients.label()
        )
    }

    fn zero(&self) -> SparsePolynomial<M::Value> {
        SparsePolynomial(BTreeMap::new())
    }

    fn one(&self) -> SparsePolynomial<M::Value> {
        self.trimmed(BTreeMap::from([(
            vec![0; self.arity],
            self.coefficients.one(),
        )]))
    }

    fn integer(&self, n: i128) -> SparsePolynomial<M::Value> {
        self.trimmed(BTreeMap::from([(
            vec![0; self.arity],
            self.coefficients.integer(n),
        )]))
    }

    fn add(
        &self,
        a: &SparsePolynomial<M::Value>,
        b: &SparsePolynomial<M::Value>,
    ) -> SparsePolynomial<M::Value> {
        let mut terms = a.0.clone();
        for (powers, value) in &b.0 {
            self.insert_add(&mut terms, powers.clone(), value.clone());
        }
        self.trimmed(terms)
    }

    fn subtract(
        &self,
        a: &SparsePolynomial<M::Value>,
        b: &SparsePolynomial<M::Value>,
    ) -> SparsePolynomial<M::Value> {
        let mut terms = a.0.clone();
        for (powers, value) in &b.0 {
            let negated = self.coefficients.negate(value);
            self.insert_add(&mut terms, powers.clone(), negated);
        }
        self.trimmed(terms)
    }

    fn multiply(
        &self,
        a: &SparsePolynomial<M::Value>,
        b: &SparsePolynomial<M::Value>,
    ) -> SparsePolynomial<M::Value> {
        let mut terms = BTreeMap::new();
        for (left_powers, left_coeff) in &a.0 {
            for (right_powers, right_coeff) in &b.0 {
                let sum_powers: Vec<u32> = left_powers
                    .iter()
                    .zip(right_powers.iter())
                    .map(|(x, y)| x.checked_add(*y).unwrap())
                    .collect();
                let prod_coeff = self.coefficients.multiply(left_coeff, right_coeff);
                self.insert_add(&mut terms, sum_powers, prod_coeff);
            }
        }
        self.trimmed(terms)
    }

    fn negate(&self, a: &SparsePolynomial<M::Value>) -> SparsePolynomial<M::Value> {
        let terms =
            a.0.iter()
                .map(|(powers, value)| (powers.clone(), self.coefficients.negate(value)))
                .collect();
        self.trimmed(terms)
    }
}

/// The adapter of a [`MultivariateRing`] over the coefficient ring `K`, with
/// adapter `A` of `K`.
pub struct MultivariateRingAdapter<'a, K, A>
where
    K: CoefficientRing<Undecided = Infallible>,
    A: Modelled<Ring = Library<K>>,
{
    ring: Library<MultivariateRing<K>>,
    coefficients: &'a A,
    model: SparseModel<'a, A::Model>,
    small: fn(&A, &mut Sequence) -> Value<A>,
}

impl<'a, K, A> MultivariateRingAdapter<'a, K, A>
where
    K: CoefficientRing<Undecided = Infallible>,
    A: Modelled<Ring = Library<K>>,
{
    /// Creates an adapter for `ring`, reading and building coefficients via
    /// `coefficients` and drawing small sampled coefficients via `small`.
    pub fn new(
        ring: MultivariateRing<K>,
        coefficients: &'a A,
        small: fn(&A, &mut Sequence) -> Value<A>,
    ) -> Self {
        let arity = ring.variables().len();
        Self {
            ring: Library(ring),
            coefficients,
            model: SparseModel::new(coefficients.model(), arity),
            small,
        }
    }

    /// The wrapped multivariate ring.
    pub fn multivariate_ring(&self) -> &MultivariateRing<K> {
        &self.ring.0
    }

    /// The adapter of the coefficient ring.
    pub fn coefficients(&self) -> &'a A {
        self.coefficients
    }

    /// Formats `p` using the stored representation of each coefficient.
    pub fn show_poly(&self, p: &MultivariatePolynomial<K>) -> String {
        let parts: Vec<String> = p
            .terms()
            .map(|(powers, coeff)| {
                let exps: Vec<String> = powers.iter().map(ToString::to_string).collect();
                format!(
                    "[{}]: {}",
                    exps.join(","),
                    self.coefficients.representation(coeff)
                )
            })
            .collect();
        format!("[{}]", parts.join(", "))
    }

    /// Whether `p` is stored in canonical form under the ring's monomial order.
    pub fn canonical_poly(&self, p: &MultivariatePolynomial<K>) -> bool {
        let order = self.ring.0.order();
        let arity = self.ring.0.variables().len();
        let monomials = p.monomials();
        let coefficients = p.coefficients();
        let lengths_match =
            monomials.len() == coefficients.len() && monomials.iter().all(|m| m.len() == arity);
        let strictly_increasing = monomials
            .windows(2)
            .all(|pair| order.compare_exponents(&pair[0], &pair[1]) == Ordering::Less);
        let coeffs_canonical = coefficients
            .iter()
            .all(|c| self.coefficients.canonical(c) && !self.coefficients.stored_zero(c));
        let max_deg = monomials
            .iter()
            .map(|m| m.iter().copied().sum::<u32>())
            .max();
        let expected_lead = monomials
            .last()
            .zip(coefficients.last())
            .map(|(m, c)| (m.as_slice(), c));
        let lead_matches = match (p.leading_term(), expected_lead) {
            (None, None) => true,
            (Some((lm, lc)), Some((em, ec))) => {
                lm == em
                    && self.coefficients.representation(lc) == self.coefficients.representation(ec)
            }
            _ => false,
        };
        lengths_match
            && strictly_increasing
            && coeffs_canonical
            && p.is_zero() == monomials.is_empty()
            && p.total_degree() == max_deg
            && lead_matches
    }

    /// Builds a polynomial from `(powers, coefficient)` pairs via `from_terms`.
    pub fn assembled(&self, terms: &[(Vec<u32>, K::Element)]) -> MultivariatePolynomial<K> {
        let refs: Vec<(&[u32], K::Element)> = terms
            .iter()
            .map(|(powers, coeff)| (powers.as_slice(), coeff.clone()))
            .collect();
        self.ring
            .0
            .from_terms(&refs, &mut roomy())
            .expect("assembled multivariate polynomial")
    }
}

impl<K, A> Inspect for MultivariateRingAdapter<'_, K, A>
where
    K: CoefficientRing<Undecided = Infallible>,
    A: Modelled<Ring = Library<K>>,
{
    type Ring = Library<MultivariateRing<K>>;

    fn ring(&self) -> &Library<MultivariateRing<K>> {
        &self.ring
    }

    fn label(&self) -> String {
        format!(
            "multivariate polynomials in [{}] ({}) over {}",
            self.ring.0.variables().join(", "),
            self.ring.0.order(),
            self.coefficients.label()
        )
    }

    fn characteristic(&self) -> u64 {
        self.coefficients.characteristic()
    }

    fn representation(&self, a: &MultivariatePolynomial<K>) -> String {
        self.show_poly(a)
    }

    fn canonical(&self, a: &MultivariatePolynomial<K>) -> bool {
        self.canonical_poly(a)
    }

    fn stored_zero(&self, a: &MultivariatePolynomial<K>) -> bool {
        a.is_zero() && a.monomials().is_empty()
    }
}

impl<'a, K, A> Modelled for MultivariateRingAdapter<'a, K, A>
where
    K: CoefficientRing<Undecided = Infallible>,
    A: Modelled<Ring = Library<K>>,
{
    type Model = SparseModel<'a, A::Model>;

    fn model(&self) -> &SparseModel<'a, A::Model> {
        &self.model
    }

    fn value(&self, p: &MultivariatePolynomial<K>) -> SparsePolynomial<Value<A>> {
        let mut map = BTreeMap::new();
        for (powers, coeff) in p.terms() {
            let prev = map.insert(powers.to_vec(), self.coefficients.value(coeff));
            assert!(prev.is_none(), "duplicate monomial in stored polynomial");
        }
        SparsePolynomial(map)
    }

    fn element(&self, value: &SparsePolynomial<Value<A>>) -> MultivariatePolynomial<K> {
        let terms: Vec<(Vec<u32>, K::Element)> = value
            .0
            .iter()
            .map(|(powers, v)| (powers.clone(), self.coefficients.element(v)))
            .collect();
        let element = self.assembled(&terms);
        assert!(self.canonical_poly(&element), "noncanonical element built");
        assert_eq!(
            self.value(&element),
            *value,
            "{}: built element disagrees with {value}",
            self.label()
        );
        element
    }

    fn agrees(&self, p: &MultivariatePolynomial<K>, value: &SparsePolynomial<Value<A>>) -> bool {
        self.value(p) == *value
    }

    fn text(&self, p: &MultivariatePolynomial<K>) -> String {
        if p.is_zero() {
            return "0".into();
        }
        let vars = self.ring.0.variables();
        let parts: Vec<String> = p
            .terms()
            .map(|(powers, coeff)| {
                let mono: Vec<String> = vars
                    .iter()
                    .zip(powers.iter())
                    .filter(|&(_, &e)| e > 0)
                    .map(|(v, &e)| {
                        if e == 1 {
                            v.clone()
                        } else {
                            format!("{v}^{e}")
                        }
                    })
                    .collect();
                if mono.is_empty() {
                    format!("({})", self.coefficients.text(coeff))
                } else {
                    format!("({})*{}", self.coefficients.text(coeff), mono.join("*"))
                }
            })
            .collect();
        parts.join(" + ")
    }

    fn sample(&self, random: &mut Sequence) -> SparsePolynomial<Value<A>> {
        let arity = self.ring.0.variables().len();
        let coeff_model = self.coefficients.model();
        match random.index(8) {
            0 => self.model.zero(),
            1 => self.model.one(),
            2 => self.model.integer(i128::from(random.next_in(-9, 9))),
            3 => {
                let mut powers = vec![0; arity];
                if arity > 0 {
                    let var = random.index(arity);
                    powers[var] = u32::try_from(random.next_in(0, SAMPLE_MAX_EXPONENT)).unwrap();
                }
                self.model
                    .trimmed(BTreeMap::from([(powers, coeff_model.one())]))
            }
            _ => {
                let count = random.index(SAMPLE_MAX_TERMS) + 1;
                let mut map = BTreeMap::new();
                for _ in 0..count {
                    let powers: Vec<u32> = (0..arity)
                        .map(|_| u32::try_from(random.next_in(0, SAMPLE_MAX_EXPONENT)).unwrap())
                        .collect();
                    let c = (self.small)(self.coefficients, random);
                    self.model.insert_add(&mut map, powers, c);
                }
                self.model.trimmed(map)
            }
        }
    }

    fn large(&self, random: &mut Sequence) -> MultivariatePolynomial<K> {
        let arity = self.ring.0.variables().len();
        let count = random.index(SAMPLE_MAX_TERMS) + 1;
        let mut monomials: Vec<Vec<u32>> = Vec::new();
        let mut attempts = 0;
        while monomials.len() < count && attempts < 32 {
            attempts += 1;
            let powers: Vec<u32> = (0..arity)
                .map(|_| u32::try_from(random.next_in(0, LARGE_MAX_EXPONENT - 1)).unwrap())
                .collect();
            if !monomials.contains(&powers) {
                monomials.push(powers);
            }
        }
        let terms: Vec<(Vec<u32>, K::Element)> = monomials
            .into_iter()
            .map(|powers| (powers, self.coefficients.large(random)))
            .collect();
        self.assembled(&terms)
    }
}

/// Applies `check` to `run`.
fn apply<T>(check: Check, limits: &Limits, run: &Run<'_, T>) {
    match check {
        Check::Work => work_accounting(limits, run),
        Check::Cancellation => cancellation(limits, run),
    }
}

/// Generates the zero polynomial and `count` multivariate polynomials over
/// `adapter`'s ring using `coefficient` to draw coefficients.
pub fn multivariate_inputs<K, A>(
    adapter: &MultivariateRingAdapter<'_, K, A>,
    sequence: &mut Sequence,
    count: usize,
    max_exponent: i64,
    coefficient: &mut dyn FnMut(&mut Sequence) -> K::Element,
) -> Vec<MultivariatePolynomial<K>>
where
    K: CoefficientRing<Undecided = Infallible>,
    A: Modelled<Ring = Library<K>>,
{
    let arity = adapter.multivariate_ring().variables().len();
    let mut result = vec![
        adapter
            .multivariate_ring()
            .zero(&mut roomy())
            .expect("zero polynomial"),
    ];
    for index in 0..count {
        let term_count = match index % 4 {
            0 => 1,
            1 => 4,
            2 => 3,
            _ => sequence.index(5) + 1,
        };
        let terms: Vec<(Vec<u32>, K::Element)> = (0..term_count)
            .map(|_| {
                let powers: Vec<u32> = (0..arity)
                    .map(|_| u32::try_from(sequence.next_in(0, max_exponent)).unwrap())
                    .collect();
                (powers, coefficient(sequence))
            })
            .collect();
        result.push(adapter.assembled(&terms));
    }
    result
}

/// Builds 10 pairs of [`MultivariateRing`]s over `k` and `other` for testing
/// `CoefficientRing::same_parent` accounting and cancellation: identical
/// rings, swapped variables, differing lengths/names, differing orders
/// (including `GradedReverseLex` vs `Block { first: 0 }`), and differing
/// coefficient rings.
pub fn multivariate_parent_pairs<K>(
    k: &K,
    other: &K,
) -> Vec<(MultivariateRing<K>, MultivariateRing<K>)>
where
    K: CoefficientRing<Undecided = Infallible> + Clone,
{
    let c = &mut roomy();
    let mut ring = |coeff: &K, vars: &[&str], order: MonomialOrder| {
        MultivariateRing::new(coeff.clone(), vars, order, c).unwrap()
    };
    let q_xy_grev = ring(k, &["x", "y"], MonomialOrder::GradedReverseLex);
    let q_xy_grev_2 = ring(k, &["x", "y"], MonomialOrder::GradedReverseLex);
    let q_yx_grev = ring(k, &["y", "x"], MonomialOrder::GradedReverseLex);
    let q_xy_lex = ring(k, &["x", "y"], MonomialOrder::Lex);
    let q_xy_block0 = ring(k, &["x", "y"], MonomialOrder::block(0));
    let q_xy_block1 = ring(k, &["x", "y"], MonomialOrder::block(1));
    let q_abc = ring(k, &["abc", "de"], MonomialOrder::GradedReverseLex);
    let q_abd = ring(k, &["abd", "de"], MonomialOrder::GradedReverseLex);
    let q_xyz = ring(k, &["x", "y", "z"], MonomialOrder::GradedReverseLex);
    let other_xy = ring(other, &["x", "y"], MonomialOrder::GradedReverseLex);
    let other_abc = ring(other, &["abc", "de"], MonomialOrder::GradedReverseLex);
    vec![
        (q_xy_grev.clone(), q_xy_grev_2),
        (q_xy_grev.clone(), q_yx_grev),
        (q_xy_grev.clone(), q_xy_lex),
        (q_xy_grev.clone(), q_xy_block0),
        (q_xy_block1, ring(k, &["x", "y"], MonomialOrder::block(1))),
        (q_abc.clone(), q_abd),
        (q_xy_grev.clone(), q_xyz),
        (q_xy_grev, other_xy.clone()),
        (other_xy, q_abc),
        (ring(k, &["abc", "de"], MonomialOrder::Lex), other_abc),
    ]
}

/// Applies `check` to `CoefficientRing::same_parent` for each pair in `parents`.
pub fn multivariate_parent_accounting<K>(
    check: Check,
    limits: &Limits,
    parents: &[(MultivariateRing<K>, MultivariateRing<K>)],
) -> usize
where
    K: CoefficientRing<Undecided = Infallible> + fmt::Debug,
{
    let show = |same: &bool| same.to_string();
    let canonical = |_: &bool| true;
    for (left, right) in parents {
        let label = format!("same_parent of {left:?} and {right:?}");
        let inputs = || format!("{left:?} {right:?}");
        let run = |c: &mut Context| CoefficientRing::same_parent(left, right, c);
        let run = Run {
            label: &label,
            run: &run,
            show: &show,
            canonical: &canonical,
            inputs: &inputs,
        };
        apply(check, limits, &run);
    }
    parents.len()
}

/// One multivariate operation accounting case: polynomial `a`, `exponent` for
/// `power`, `variable` for `derivative`, `point` for `evaluate`, and
/// `bindings` for `substitute`.
pub struct MultivariateOpCase<K: CoefficientRing> {
    pub polynomial: MultivariatePolynomial<K>,
    pub exponent: u64,
    pub variable: String,
    pub point: Vec<K::Element>,
    pub bindings: BTreeMap<String, MultivariatePolynomial<K>>,
}

/// Applies `check` to `power`, `derivative`, `evaluate` and `substitute` on
/// each case in `cases`. Returns the number of runs (`4 * cases.len()`).
pub fn multivariate_ops_accounting<K, A>(
    check: Check,
    adapter: &MultivariateRingAdapter<'_, K, A>,
    limits: &Limits,
    cases: &[MultivariateOpCase<K>],
) -> usize
where
    K: CoefficientRing<Undecided = Infallible>,
    A: Modelled<Ring = Library<K>>,
{
    let ring = adapter.multivariate_ring();
    let coeffs = adapter.coefficients();
    let label = adapter.label();
    let show_poly = |p: &MultivariatePolynomial<K>| adapter.representation(p);
    let canonical_poly = |p: &MultivariatePolynomial<K>| adapter.canonical(p);
    let show_coeff = |v: &K::Element| coeffs.representation(v);
    let canonical_coeff = |v: &K::Element| coeffs.canonical(v);

    for case in cases {
        let poly_str = adapter.representation(&case.polynomial);
        let point_str: Vec<String> = case
            .point
            .iter()
            .map(|v| coeffs.representation(v))
            .collect();
        let bind_str: Vec<String> = case
            .bindings
            .iter()
            .map(|(k, v)| format!("{k} -> {}", adapter.representation(v)))
            .collect();
        let inputs = || {
            format!(
                "{poly_str} | exp={} | var={} | pt=[{}] | sub={{{}}}",
                case.exponent,
                case.variable,
                point_str.join(", "),
                bind_str.join(", ")
            )
        };

        let power_label = format!("{label}: ({poly_str})^{}", case.exponent);
        let power_run = |c: &mut Context| ring.power(&case.polynomial, case.exponent, c);
        apply(
            check,
            limits,
            &Run {
                label: &power_label,
                run: &power_run,
                show: &show_poly,
                canonical: &canonical_poly,
                inputs: &inputs,
            },
        );

        let deriv_label = format!("{label}: d/d{} ({poly_str})", case.variable);
        let deriv_run = |c: &mut Context| ring.derivative(&case.polynomial, &case.variable, c);
        apply(
            check,
            limits,
            &Run {
                label: &deriv_label,
                run: &deriv_run,
                show: &show_poly,
                canonical: &canonical_poly,
                inputs: &inputs,
            },
        );

        let eval_label = format!("{label}: ({poly_str}) at [{}]", point_str.join(", "));
        let eval_run = |c: &mut Context| ring.evaluate(&case.polynomial, &case.point, c);
        apply(
            check,
            limits,
            &Run {
                label: &eval_label,
                run: &eval_run,
                show: &show_coeff,
                canonical: &canonical_coeff,
                inputs: &inputs,
            },
        );

        let sub_label = format!("{label}: ({poly_str})[{}]", bind_str.join(", "));
        let sub_run = |c: &mut Context| ring.substitute(&case.polynomial, &case.bindings, c);
        apply(
            check,
            limits,
            &Run {
                label: &sub_label,
                run: &sub_run,
                show: &show_poly,
                canonical: &canonical_poly,
                inputs: &inputs,
            },
        );
    }
    4 * cases.len()
}
