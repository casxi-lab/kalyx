//! Simple algebraic number fields $\mathbb{Q}(a) \cong \mathbb{Q}[a]/(m(a))$
//! under the property checks: the adapter of a certified number field, an
//! independent coordinate-vector model over reduced `i128` fractions, dedicated
//! inversion and canonical-uniqueness families for irrational elements,
//! polynomial-field algorithm checks, and `same_parent` accounting helpers.
//!
//! The operations under test are those of `NumberField` through [`Library`];
//! the adapter reads stored sparse polynomial coordinates via `degrees` and
//! `coefficients` and builds test elements via `NumberField::from_polynomial`.
//! The model represents field elements as dense coordinate vectors of length
//! $n = \deg(m)$ over [`Fraction`], with multiplication by convolution and
//! reduction modulo $m$, and inversion by an independent polynomial extended
//! Euclidean algorithm over dense fraction vectors, sharing no step with
//! `kalyx::polynomial` or `num-rational`.

use std::fmt;

use kalyx::algebra::factor_univariate;
use kalyx::coefficient::{CoefficientRing, NumberField, NumberFieldElement, Rationals};
use kalyx::context::CancelFlag;
use kalyx::number::{Integer, Rational};
use kalyx::polynomial::{Polynomial, PolynomialRing};
use kalyx::{Context, ErrorKind, FaultKind, Limits, Settled, parse};

use super::accounting::{Check, Run, cancellation, work_accounting};
use super::elements::{CASES, LARGE_CASES};
use super::rationals::{
    Fraction, RATIONALS, RationalModel, canonical as canonical_rational, gcd, q,
};
use super::{
    Elements, FieldLayer, FieldModel, Inspect, Lazy, Library, Model, Modelled, Polynomials,
    exact_zero_test, failure, ok, polynomials, roomy,
};
use crate::support::{Sequence, case};

/// The variable of the univariate polynomials built over a number field.
pub const VARIABLE: &str = "x";

/// The internal generator name fixed by `NumberField`.
const GENERATOR: &str = "a";

/// Specification of a certified number field: name, irreducible polynomial in
/// `x`, and lower coefficients `[m_0, ..., m_{n-1}]` of its monic minimal
/// polynomial as `(numerator, denominator)` pairs.
pub type FieldSpec = (&'static str, &'static str, &'static [(i64, i64)]);

/// The five certified number fields used across the property checks.
pub const FIELD_SPECS: [FieldSpec; 5] = [
    ("Q(a) / (a - 3/2)", "x - 3/2", &[(-3, 2)]),
    ("Q(a) / (a^2 - 2)", "x^2 - 2", &[(-2, 1), (0, 1)]),
    ("Q(a) / (a^2 + 1)", "x^2 + 1", &[(1, 1), (0, 1)]),
    ("Q(a) / (a^3 - 2)", "x^3 - 2", &[(-2, 1), (0, 1), (0, 1)]),
    (
        "Q(a) / (a^4 + 1)",
        "x^4 + 1",
        &[(1, 1), (0, 1), (0, 1), (0, 1)],
    ),
];

// ---------------------------------------------------------------------------
// Independent reduced-fraction helpers with cross-cancellation

fn frac_zero() -> Fraction {
    Fraction::new(0, 1)
}

fn frac_one() -> Fraction {
    Fraction::new(1, 1)
}

fn frac_add(a: Fraction, b: Fraction) -> Fraction {
    if a.numerator == 0 {
        return b;
    }
    if b.numerator == 0 {
        return a;
    }
    let g = gcd(a.denominator, b.denominator);
    let da = a.denominator / g;
    let db = b.denominator / g;
    let num = a
        .numerator
        .checked_mul(db)
        .unwrap()
        .checked_add(b.numerator.checked_mul(da).unwrap())
        .unwrap();
    let den = da.checked_mul(b.denominator).unwrap();
    Fraction::new(num, den)
}

fn frac_sub(a: Fraction, b: Fraction) -> Fraction {
    frac_add(a, frac_neg(b))
}

fn frac_neg(a: Fraction) -> Fraction {
    Fraction::new(a.numerator.checked_neg().unwrap(), a.denominator)
}

fn frac_mul(a: Fraction, b: Fraction) -> Fraction {
    if a.numerator == 0 || b.numerator == 0 {
        return frac_zero();
    }
    let g1 = gcd(a.numerator, b.denominator);
    let g2 = gcd(b.numerator, a.denominator);
    let num = (a.numerator / g1).checked_mul(b.numerator / g2).unwrap();
    let den = (a.denominator / g2)
        .checked_mul(b.denominator / g1)
        .unwrap();
    Fraction::new(num, den)
}

fn frac_inv(a: Fraction) -> Fraction {
    assert_ne!(a.numerator, 0, "cannot invert zero fraction");
    Fraction::new(a.denominator, a.numerator)
}

// ---------------------------------------------------------------------------
// Independent dense polynomial arithmetic over `Fraction`

fn poly_trim(mut coeffs: Vec<Fraction>) -> Vec<Fraction> {
    while coeffs.last().is_some_and(|c| c.numerator == 0) {
        coeffs.pop();
    }
    coeffs
}

fn poly_sub(a: &[Fraction], b: &[Fraction]) -> Vec<Fraction> {
    let len = a.len().max(b.len());
    let mut out = Vec::with_capacity(len);
    for i in 0..len {
        let lhs = a.get(i).copied().unwrap_or_else(frac_zero);
        let rhs = b.get(i).copied().unwrap_or_else(frac_zero);
        out.push(frac_sub(lhs, rhs));
    }
    poly_trim(out)
}

fn poly_mul(a: &[Fraction], b: &[Fraction]) -> Vec<Fraction> {
    if a.is_empty() || b.is_empty() {
        return Vec::new();
    }
    let mut out = vec![frac_zero(); a.len() + b.len() - 1];
    for (i, &x) in a.iter().enumerate() {
        if x.numerator == 0 {
            continue;
        }
        for (j, &y) in b.iter().enumerate() {
            if y.numerator == 0 {
                continue;
            }
            out[i + j] = frac_add(out[i + j], frac_mul(x, y));
        }
    }
    poly_trim(out)
}

fn poly_div_rem(dividend: &[Fraction], divisor: &[Fraction]) -> (Vec<Fraction>, Vec<Fraction>) {
    let divisor = poly_trim(divisor.to_vec());
    assert!(!divisor.is_empty(), "polynomial division by zero");
    let mut rem = poly_trim(dividend.to_vec());
    if rem.len() < divisor.len() {
        return (Vec::new(), rem);
    }
    let inv_lead = frac_inv(*divisor.last().unwrap());
    let div_deg = divisor.len() - 1;
    let mut quot = vec![frac_zero(); rem.len() - divisor.len() + 1];
    while rem.len() >= divisor.len() {
        let shift = rem.len() - divisor.len();
        let factor = frac_mul(*rem.last().unwrap(), inv_lead);
        quot[shift] = factor;
        for (i, &d) in divisor.iter().enumerate() {
            rem[shift + i] = frac_sub(rem[shift + i], frac_mul(factor, d));
        }
        // The leading term cancels exactly.
        assert_eq!(rem[shift + div_deg].numerator, 0);
        rem = poly_trim(rem);
    }
    (poly_trim(quot), rem)
}

// ---------------------------------------------------------------------------
// Independent coordinate-vector model

/// Coordinates `[c_0, ..., c_{n-1}]` of a number-field element in the power
/// basis `1, a, ..., a^{n-1}`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Coordinates(pub Vec<Fraction>);

impl fmt::Display for Coordinates {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let parts: Vec<String> = self.0.iter().map(ToString::to_string).collect();
        write!(f, "[{}]", parts.join(", "))
    }
}

/// Independent model of $\mathbb{Q}[a]/(m(a))$ storing the lower coefficients
/// `[m_0, ..., m_{n-1}]` of the monic minimal polynomial
/// $a^n + m_{n-1} a^{n-1} + \dots + m_0$.
pub struct Basis {
    minimal: Vec<Fraction>,
}

impl Basis {
    /// Constructs a model from the lower coefficients `[m_0, ..., m_{n-1}]`.
    pub fn new(minimal: Vec<Fraction>) -> Self {
        assert!(
            !minimal.is_empty(),
            "minimal polynomial degree must be >= 1"
        );
        Self { minimal }
    }

    /// Reduces a dense coefficient vector modulo the minimal polynomial to
    /// length `n`.
    pub fn reduce(&self, mut coeffs: Vec<Fraction>) -> Coordinates {
        let n = self.minimal.len();
        while coeffs.len() > n {
            let top = coeffs.pop().unwrap();
            if top.numerator != 0 {
                let shift = coeffs.len() - n;
                for (i, &m_i) in self.minimal.iter().enumerate() {
                    let term = frac_mul(top, m_i);
                    coeffs[shift + i] = frac_sub(coeffs[shift + i], term);
                }
            }
        }
        coeffs.resize(n, frac_zero());
        Coordinates(coeffs)
    }
}

impl Model for Basis {
    type Value = Coordinates;

    fn label(&self) -> String {
        format!("power-basis coordinates of degree {}", self.minimal.len())
    }

    fn zero(&self) -> Coordinates {
        Coordinates(vec![frac_zero(); self.minimal.len()])
    }

    fn one(&self) -> Coordinates {
        let mut coords = vec![frac_zero(); self.minimal.len()];
        coords[0] = frac_one();
        Coordinates(coords)
    }

    fn integer(&self, n: i128) -> Coordinates {
        self.reduce(vec![Fraction::new(n, 1)])
    }

    fn add(&self, a: &Coordinates, b: &Coordinates) -> Coordinates {
        assert_eq!(a.0.len(), self.minimal.len());
        assert_eq!(b.0.len(), self.minimal.len());
        Coordinates(
            a.0.iter()
                .zip(&b.0)
                .map(|(&x, &y)| frac_add(x, y))
                .collect(),
        )
    }

    fn subtract(&self, a: &Coordinates, b: &Coordinates) -> Coordinates {
        assert_eq!(a.0.len(), self.minimal.len());
        assert_eq!(b.0.len(), self.minimal.len());
        Coordinates(
            a.0.iter()
                .zip(&b.0)
                .map(|(&x, &y)| frac_sub(x, y))
                .collect(),
        )
    }

    fn multiply(&self, a: &Coordinates, b: &Coordinates) -> Coordinates {
        assert_eq!(a.0.len(), self.minimal.len());
        assert_eq!(b.0.len(), self.minimal.len());
        let mut product = vec![frac_zero(); 2 * self.minimal.len()];
        for (i, &x) in a.0.iter().enumerate() {
            if x.numerator == 0 {
                continue;
            }
            for (j, &y) in b.0.iter().enumerate() {
                if y.numerator == 0 {
                    continue;
                }
                product[i + j] = frac_add(product[i + j], frac_mul(x, y));
            }
        }
        self.reduce(product)
    }

    fn negate(&self, a: &Coordinates) -> Coordinates {
        assert_eq!(a.0.len(), self.minimal.len());
        Coordinates(a.0.iter().map(|&x| frac_neg(x)).collect())
    }
}

impl FieldModel for Basis {
    /// Computes the inverse of `a` by an independent polynomial extended
    /// Euclidean algorithm over dense `Vec<Fraction>` between the monic
    /// minimal polynomial `m` and trimmed `a`.
    fn inverse(&self, a: &Coordinates) -> Option<Coordinates> {
        let trimmed = poly_trim(a.0.clone());
        if trimmed.is_empty() {
            return None;
        }
        let mut m = self.minimal.clone();
        m.push(frac_one());

        let (mut r_prev, mut r_curr) = (m, trimmed);
        let (mut u_prev, mut u_curr) = (Vec::new(), vec![frac_one()]);
        while !r_curr.is_empty() {
            let (q_poly, rem) = poly_div_rem(&r_prev, &r_curr);
            let u_next = poly_sub(&u_prev, &poly_mul(&q_poly, &u_curr));
            r_prev = r_curr;
            r_curr = rem;
            u_prev = u_curr;
            u_curr = u_next;
        }
        assert_eq!(
            r_prev.len(),
            1,
            "minimal polynomial must be coprime to every nonzero reduced element"
        );
        let scale = frac_inv(r_prev[0]);
        let scaled: Vec<Fraction> = u_prev.into_iter().map(|c| frac_mul(c, scale)).collect();
        let inv = self.reduce(scaled);
        assert_eq!(
            self.multiply(a, &inv),
            self.one(),
            "model inverse must satisfy a * a^-1 = 1"
        );
        Some(inv)
    }

    fn fraction(&self, value: &Coordinates, scale: i64) -> (Integer, Integer) {
        assert!(
            value.0.iter().skip(1).all(|c| c.numerator == 0),
            "fraction representation applies only to rational elements"
        );
        RationalModel.fraction(&value.0[0], scale)
    }
}

// ---------------------------------------------------------------------------
// Number-field adapter

/// Adapter of a certified [`NumberField`] with its independent [`Basis`] model.
pub struct NumberFieldAdapter {
    ring: Library<NumberField>,
    model: Basis,
    name: &'static str,
}

impl NumberFieldAdapter {
    /// The underlying number field.
    pub fn field(&self) -> &NumberField {
        &self.ring.0
    }

    /// The extension degree $n = [\mathbb{Q}(a) : \mathbb{Q}]$.
    pub fn degree(&self) -> usize {
        self.model.minimal.len()
    }

    /// Builds a field element from `(numerator, denominator)` pairs at degrees
    /// `0, 1, ...` by assembling a polynomial in `"a"` and reducing it via
    /// `NumberField::from_polynomial`.
    pub fn element_from_pairs(
        &self,
        coords: &[(i64, i64)],
        context: &mut Context,
    ) -> NumberFieldElement {
        let qa = ok("Q[a]", PolynomialRing::new(Rationals, GENERATOR, context));
        let view = Polynomials {
            ring: &qa,
            adapter: &RATIONALS,
        };
        let terms: Vec<(u64, Rational)> = coords
            .iter()
            .zip(0_u64..)
            .filter(|&(&(num, _), _)| num != 0)
            .map(|(&(num, den), deg)| (deg, q(num, den)))
            .collect();
        let poly = view.polynomial(&terms, context);
        let elem = ok(
            "from_polynomial",
            self.field().from_polynomial(&poly, context),
        );
        assert!(
            self.canonical(&elem),
            "{}: from_polynomial produced noncanonical element {}",
            self.name,
            self.representation(&elem)
        );
        elem
    }

    /// Builds a genuinely wide multi-word nonzero element across all `0..n`
    /// basis powers using 64- to 80-bit numerators and denominators.
    pub fn large_nonzero(&self, random: &mut Sequence) -> NumberFieldElement {
        let context = &mut roomy();
        let qa = ok("Q[a]", PolynomialRing::new(Rationals, GENERATOR, context));
        let view = Polynomials {
            ring: &qa,
            adapter: &RATIONALS,
        };
        let mut terms = Vec::with_capacity(self.degree());
        for deg in 0..self.degree() {
            let num_bits = u64::try_from(random.next_in(64, 80)).unwrap();
            let den_bits = u64::try_from(random.next_in(64, 80)).unwrap();
            let mut num = random.integer_bits(num_bits, true);
            if random.index(2) == 0 {
                num = ok("-num", Rational::from(num).negate(context))
                    .numerator()
                    .clone();
            }
            let den = random.integer_bits(den_bits, true);
            let coeff = ok("n / d", Rational::new(num, den, context));
            terms.push((u64::try_from(deg).unwrap(), coeff));
        }
        let poly = view.polynomial(&terms, context);
        let elem = ok(
            "from_polynomial",
            self.field().from_polynomial(&poly, context),
        );
        assert!(
            self.canonical(&elem),
            "{}: noncanonical large element",
            self.name
        );
        assert!(
            !elem.is_zero(),
            "{}: large_nonzero returned zero",
            self.name
        );
        if self.degree() >= 2 {
            assert!(
                elem.degree().unwrap_or(0) >= 1,
                "{}: large_nonzero must be irrational for degree >= 2",
                self.name
            );
        }
        elem
    }
}

/// Builds a certified [`NumberFieldAdapter`] by parsing `expr` in `Q[x]`,
/// certifying irreducibility via `factor_univariate`, constructing the
/// [`NumberField`], and verifying that its stored minimal polynomial agrees
/// with `minimal`.
pub fn build_field(name: &'static str, expr: &str, minimal: &[(i64, i64)]) -> NumberFieldAdapter {
    let context = &mut roomy();
    let qx = ok("Q[x]", PolynomialRing::new(Rationals, VARIABLE, context));
    let term = ok("parse minimal polynomial", parse(expr, context));
    let poly = ok("expand minimal polynomial", qx.expand(&term, context));
    let Settled::Value(fac) = ok(
        "factor minimal polynomial",
        factor_univariate(&qx, &poly, context),
    ) else {
        panic!("{name}: factor_univariate did not settle for {expr}");
    };
    assert_eq!(
        fac.factors().len(),
        1,
        "{name}: expected single irreducible factor"
    );
    assert_eq!(
        fac.factors()[0].multiplicity(),
        1,
        "{name}: expected multiplicity 1"
    );
    let cert = fac.factors()[0].certificate();
    let field = ok("NumberField::new", NumberField::new(cert, context));

    let n = minimal.len();
    assert_eq!(
        field.degree(),
        u64::try_from(n).unwrap(),
        "{name}: field degree mismatch"
    );

    let minimal_fracs: Vec<Fraction> = minimal
        .iter()
        .map(|&(num, den)| Fraction::new(i128::from(num), i128::from(den)))
        .collect();
    let mut expected_degrees = Vec::new();
    let mut expected_coeffs = Vec::new();
    for (deg, &frac) in minimal_fracs.iter().enumerate() {
        if frac.numerator != 0 {
            expected_degrees.push(u64::try_from(deg).unwrap());
            expected_coeffs.push(RATIONALS.element(&frac));
        }
    }
    expected_degrees.push(u64::try_from(n).unwrap());
    expected_coeffs.push(Rational::from(1_i64));
    assert_eq!(
        field.minimal_polynomial().degrees(),
        expected_degrees.as_slice(),
        "{name}: minimal polynomial degrees mismatch"
    );
    assert_eq!(
        field.minimal_polynomial().coefficients(),
        expected_coeffs.as_slice(),
        "{name}: minimal polynomial coefficients mismatch"
    );

    NumberFieldAdapter {
        ring: Library(field),
        model: Basis::new(minimal_fracs),
        name,
    }
}

/// The five certified number fields of the property suite.
pub fn fields() -> Vec<NumberFieldAdapter> {
    FIELD_SPECS
        .iter()
        .map(|&(name, expr, minimal)| build_field(name, expr, minimal))
        .collect()
}

impl Inspect for NumberFieldAdapter {
    type Ring = Library<NumberField>;

    fn ring(&self) -> &Library<NumberField> {
        &self.ring
    }

    fn label(&self) -> String {
        self.name.into()
    }

    fn characteristic(&self) -> u64 {
        0
    }

    fn representation(&self, a: &NumberFieldElement) -> String {
        let terms: Vec<String> = a
            .degrees()
            .iter()
            .zip(a.coefficients())
            .map(|(degree, coeff)| format!("{degree}: {}", RATIONALS.representation(coeff)))
            .collect();
        format!("[{}]", terms.join(", "))
    }

    fn canonical(&self, a: &NumberFieldElement) -> bool {
        let (degrees, coefficients) = (a.degrees(), a.coefficients());
        let increasing = degrees.windows(2).all(|pair| pair[0] < pair[1]);
        let below_degree = a.degree().is_none_or(|d| d < self.field().degree());
        let coeffs_ok = coefficients
            .iter()
            .all(|c| !c.numerator().is_zero() && canonical_rational(c));
        degrees.len() == coefficients.len()
            && increasing
            && below_degree
            && coeffs_ok
            && a.degree() == degrees.last().copied()
            && a.is_zero() == degrees.is_empty()
    }

    fn stored_zero(&self, a: &NumberFieldElement) -> bool {
        a.degrees().is_empty() && a.coefficients().is_empty() && a.is_zero()
    }
}

impl Modelled for NumberFieldAdapter {
    type Model = Basis;

    fn model(&self) -> &Basis {
        &self.model
    }

    fn value(&self, a: &NumberFieldElement) -> Coordinates {
        let n = self.degree();
        let mut coords = vec![frac_zero(); n];
        for (&deg, coeff) in a.degrees().iter().zip(a.coefficients()) {
            let idx = usize::try_from(deg).unwrap();
            assert!(idx < n, "{}: stored degree {deg} >= {n}", self.name);
            coords[idx] = RATIONALS.value(coeff);
        }
        Coordinates(coords)
    }

    fn element(&self, value: &Coordinates) -> NumberFieldElement {
        assert_eq!(value.0.len(), self.degree());
        let context = &mut roomy();
        let qa = ok("Q[a]", PolynomialRing::new(Rationals, GENERATOR, context));
        let view = Polynomials {
            ring: &qa,
            adapter: &RATIONALS,
        };
        let terms: Vec<(u64, Rational)> = value
            .0
            .iter()
            .zip(0_u64..)
            .filter(|(c, _)| c.numerator != 0)
            .map(|(c, deg)| (deg, RATIONALS.element(c)))
            .collect();
        let poly = view.polynomial(&terms, context);
        let elem = ok(
            "from_polynomial",
            self.field().from_polynomial(&poly, context),
        );
        assert!(
            self.agrees(&elem, value),
            "{}: element built from {value} does not agree: {}",
            self.name,
            self.text(&elem)
        );
        elem
    }

    fn agrees(&self, a: &NumberFieldElement, value: &Coordinates) -> bool {
        if !self.canonical(a) || value.0.len() != self.degree() {
            return false;
        }
        let degrees = a.degrees();
        let coefficients = a.coefficients();
        let mut pos = 0_usize;
        for (deg, expected) in value.0.iter().enumerate() {
            let deg_u64 = u64::try_from(deg).unwrap();
            if expected.numerator == 0 {
                if degrees.get(pos) == Some(&deg_u64) {
                    return false;
                }
            } else {
                if degrees.get(pos) != Some(&deg_u64) {
                    return false;
                }
                let actual = &coefficients[pos];
                if actual.numerator().to_string() != expected.numerator.to_string()
                    || actual.denominator().to_string() != expected.denominator.to_string()
                {
                    return false;
                }
                pos += 1;
            }
        }
        pos == degrees.len()
    }

    fn text(&self, a: &NumberFieldElement) -> String {
        if a.degrees().is_empty() {
            return "0".into();
        }
        let parts: Vec<String> = a
            .degrees()
            .iter()
            .zip(a.coefficients())
            .map(|(deg, coeff)| format!("{deg}:{coeff}"))
            .collect();
        format!("[{}]", parts.join(", "))
    }

    fn sample(&self, random: &mut Sequence) -> Coordinates {
        let n = self.degree();
        let (num_bound, den_bound) = if n <= 2 { (7, 5) } else { (5, 4) };
        let draw_frac = |rng: &mut Sequence| {
            Fraction::new(
                i128::from(rng.next_in(-num_bound, num_bound)),
                i128::from(rng.next_in(1, den_bound)),
            )
        };
        let draw_nonzero_frac = |rng: &mut Sequence| {
            let mut num = rng.next_in(-num_bound, num_bound);
            if num == 0 {
                num = 1;
            }
            Fraction::new(i128::from(num), i128::from(rng.next_in(1, den_bound)))
        };
        match random.index(8) {
            0 => self.model.zero(),
            1 => {
                let mut coords = vec![frac_zero(); n];
                coords[0] = draw_frac(random);
                Coordinates(coords)
            }
            2 => {
                let mut coords = vec![frac_zero(); n];
                let k = random.index(n);
                coords[k] = draw_nonzero_frac(random);
                Coordinates(coords)
            }
            3 => self.model.integer(i128::from(random.next_in(-3, 3))),
            _ => Coordinates((0..n).map(|_| draw_frac(random)).collect()),
        }
    }

    fn large(&self, random: &mut Sequence) -> NumberFieldElement {
        self.large_nonzero(random)
    }
}

// ---------------------------------------------------------------------------
// Dedicated number-field inverses and canonical-uniqueness checks

fn assert_same(
    adapter: &NumberFieldAdapter,
    left: &NumberFieldElement,
    right: &NumberFieldElement,
    law: &str,
) {
    let (lhs, rhs) = (adapter.representation(left), adapter.representation(right));
    assert!(
        lhs == rhs,
        "{}: {law} fails: {lhs} and {rhs}",
        adapter.label()
    );
}

fn assert_agrees(
    adapter: &NumberFieldAdapter,
    elem: &NumberFieldElement,
    value: &Coordinates,
    what: &str,
) {
    assert!(
        adapter.agrees(elem, value),
        "{}: {what}: {} is not {value}",
        adapter.label(),
        adapter.text(elem)
    );
}

fn is_irrational(value: &Coordinates) -> bool {
    value.0.iter().skip(1).any(|c| c.numerator != 0)
}

/// Checks additive negation, multiplicative inverses, quotients, and zero
/// divisors on genuine irrational number-field samples against the independent
/// [`Basis`] model, followed by large-operand identity checks.
pub fn inverses(adapter: &NumberFieldAdapter, seed: u64) {
    let model = adapter.model();
    let ring = Elements(adapter);
    let mut random = Sequence::new(seed);
    let c = &mut roomy();
    let one = ring.one(c);
    let mut zeros = 0_usize;
    let mut irrationals = 0_usize;

    for _ in 0..CASES {
        let av = adapter.sample(&mut random);
        let a = adapter.element(&av);
        let bv = adapter.sample(&mut random);
        let b = adapter.element(&bv);
        if is_irrational(&av) || is_irrational(&bv) {
            irrationals += 1;
        }

        let negated = ring.negate(&a, c);
        assert_agrees(adapter, &negated, &model.negate(&av), "-a");
        let sum = ring.add(&a, &negated, c);
        assert!(exact_zero_test(adapter, &sum, c), "a + (-a) is zero");
        assert_agrees(adapter, &sum, &model.zero(), "a + (-a)");
        assert_agrees(adapter, &ring.negate(&negated, c), &av, "-(-a)");
        assert_eq!(exact_zero_test(adapter, &a, c), av == model.zero());

        match model.inverse(&av) {
            Some(inv_val) => {
                let actual = ring.inverse(&a, c);
                assert_agrees(adapter, &actual, &inv_val, "1 / a");
                let prod = ring.multiply(&a, &actual, c);
                assert_agrees(adapter, &prod, &model.one(), "a (1 / a)");
                assert_same(adapter, &prod, &one, "a (1 / a) = 1");
            }
            None => {
                zeros += 1;
                let before = c.work_used();
                let expected = ErrorKind::Fault(FaultKind::DivisionByZero);
                let error = failure("1 / 0", adapter.ring().inverse(&a, c));
                assert_eq!(error.kind(), expected);
                let error = failure("b / 0", adapter.ring().divide(&b, &a, c));
                assert_eq!(error.kind(), expected);
                assert_eq!(c.work_used(), before);
            }
        }

        if let Some(b_inv) = model.inverse(&bv) {
            let quotient = ring.divide(&a, &b, c);
            let expected = model.multiply(&av, &b_inv);
            assert_agrees(adapter, &quotient, &expected, "a / b");
            let product = ring.multiply(&a, &ring.inverse(&b, c), c);
            assert_same(adapter, &quotient, &product, "a / b = a b^-1");
        }
    }

    assert!(zeros > 0, "{}: sample must include zeros", adapter.label());
    if adapter.degree() >= 2 {
        assert!(
            irrationals > 0,
            "{}: sample must include irrational elements",
            adapter.label()
        );
    }

    let zero = ring.zero(c);
    for _ in 0..LARGE_CASES {
        let a = adapter.large_nonzero(&mut random);
        let inv = ring.inverse(&a, c);
        let prod = ring.multiply(&a, &inv, c);
        assert!(ring.equal(&prod, &one, c), "a a^-1 = 1");
        assert_same(adapter, &prod, &one, "a a^-1 = 1");
        let neg = ring.negate(&a, c);
        let sum = ring.add(&a, &neg, c);
        assert_same(adapter, &sum, &zero, "a + (-a) = 0");
        let before = c.work_used();
        let error = failure("a / 0", adapter.ring().divide(&a, &zero, c));
        assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::DivisionByZero));
        assert_eq!(c.work_used(), before);
    }
}

/// Checks canonical stored-form uniqueness across four algebraic paths to
/// genuine irrational elements, followed by large-operand cancellation checks.
pub fn canonical_uniqueness(adapter: &NumberFieldAdapter, seed: u64) {
    let ring = Elements(adapter);
    let mut random = Sequence::new(seed);
    let c = &mut roomy();
    let mut irrationals = 0_usize;

    for _ in 0..CASES {
        let value = adapter.sample(&mut random);
        if is_irrational(&value) {
            irrationals += 1;
        }
        let x = adapter.element(&value);
        let k = random.next_in(1, 1 << 15);
        let k_elem = ring.integer(&Integer::from(k), c);
        let neg_k_elem = ring.integer(&Integer::from(-k), c);

        let kx = ring.multiply(&k_elem, &x, c);
        let scaled = ring.divide(&kx, &k_elem, c);
        let inverted = ring.multiply(&kx, &ring.inverse(&k_elem, c), c);
        let neg_kx = ring.multiply(&neg_k_elem, &x, c);
        let negated = ring.negate(&ring.divide(&neg_kx, &k_elem, c), c);
        let w = adapter.element(&adapter.sample(&mut random));
        let shifted = ring.subtract(&ring.add(&x, &w, c), &w, c);

        for other in [&scaled, &inverted, &negated, &shifted] {
            assert_same(adapter, &x, other, "one stored form per value");
            assert_eq!(adapter.text(&x), adapter.text(other));
            assert!(ring.equal(&x, other, c));
            assert_agrees(adapter, other, &value, "canonical path");
        }
    }

    if adapter.degree() >= 2 {
        assert!(
            irrationals > 0,
            "{}: sample must include irrational elements",
            adapter.label()
        );
    }

    for _ in 0..LARGE_CASES {
        let a = adapter.large_nonzero(&mut random);
        let b = adapter.large_nonzero(&mut random);
        let product = ring.multiply(&a, &b, c);
        let back = ring.divide(&product, &b, c);
        assert_same(adapter, &back, &a, "(a b) / b = a");
        assert_eq!(adapter.text(&back), adapter.text(&a));
    }
}

// ---------------------------------------------------------------------------
// Input generators, polynomial-field algorithms, and accounting helpers

/// The seven fixed elements (`0`, `1`, `-1`, `a`, `-a`, `1 + a`,
/// `1/2 - 1/2 a`, reduced modulo `m`) followed by `count` generated elements
/// built from `1..=n+1` coordinates to exercise modular reduction.
pub fn elements(
    adapter: &NumberFieldAdapter,
    random: &mut Sequence,
    count: usize,
) -> Vec<NumberFieldElement> {
    let context = &mut roomy();
    let fixed_specs: [&[(i64, i64)]; 7] = [
        &[],
        &[(1, 1)],
        &[(-1, 1)],
        &[(0, 1), (1, 1)],
        &[(0, 1), (-1, 1)],
        &[(1, 1), (1, 1)],
        &[(1, 2), (-1, 2)],
    ];
    let mut values: Vec<NumberFieldElement> = fixed_specs
        .iter()
        .map(|coords| adapter.element_from_pairs(coords, context))
        .collect();

    let n = adapter.degree();
    let (num_bound, den_bound) = if n <= 2 { (5, 4) } else { (4, 3) };
    for _ in 0..count {
        let len = random.index(n + 1) + 1;
        let pairs: Vec<(i64, i64)> = (0..len)
            .map(|_| {
                (
                    random.next_in(-num_bound, num_bound),
                    random.next_in(1, den_bound),
                )
            })
            .collect();
        values.push(adapter.element_from_pairs(&pairs, context));
    }
    values
}

/// The polynomial ring $K\[x\]$ over the number field of `adapter`.
pub fn polynomial_ring(adapter: &NumberFieldAdapter) -> PolynomialRing<NumberField> {
    ok(
        "K[x]",
        PolynomialRing::new(adapter.field().clone(), VARIABLE, &mut roomy()),
    )
}

/// A tiny number-field coefficient suitable for generated polynomials whose
/// products and Euclidean sequences stay fast and bounded.
fn small_polynomial_coefficient(
    adapter: &NumberFieldAdapter,
    random: &mut Sequence,
) -> NumberFieldElement {
    let context = &mut roomy();
    if random.index(4) == 0 {
        return ok("0", adapter.field().zero(context));
    }
    let n = adapter.degree();
    let pairs: Vec<(i64, i64)> = (0..n)
        .map(|_| {
            let num = if random.index(2) == 0 {
                0
            } else {
                random.next_in(-3, 3)
            };
            (num, random.next_in(1, 2))
        })
        .collect();
    adapter.element_from_pairs(&pairs, context)
}

/// Returns `1 + generated_count` polynomials of degree at most `max_degree`
/// (starting with the zero polynomial) together with three evaluation points
/// (`1`, `a`, and one generated element).
pub fn polynomial_inputs(
    adapter: &NumberFieldAdapter,
    random: &mut Sequence,
    generated_count: usize,
    max_degree: u64,
) -> (Vec<Polynomial<NumberField>>, Vec<NumberFieldElement>) {
    let ring = polynomial_ring(adapter);
    let view = Polynomials {
        ring: &ring,
        adapter,
    };
    let polys = polynomials(&view, random, generated_count, max_degree, &mut |rng| {
        small_polynomial_coefficient(adapter, rng)
    });
    let context = &mut roomy();
    let points = vec![
        ok("1", adapter.field().one(context)),
        ok("a", adapter.field().generator(context)),
        small_polynomial_coefficient(adapter, random),
    ];
    (polys, points)
}

/// Checks the shared `CoefficientField` algorithms on `PolynomialRing<NumberField>`:
/// `divide_with_remainder`, `remainder`, `monic`, `gcd`, and `extended_gcd`.
pub fn polynomial_field_algorithms(
    adapter: &NumberFieldAdapter,
    ring: &PolynomialRing<NumberField>,
    polys: &[Polynomial<NumberField>],
    pairs: &[(usize, usize)],
) {
    let view = Polynomials { ring, adapter };
    let field_elems = Elements(adapter);
    let label = adapter.label();
    let context = &mut roomy();
    let zero_poly = view.zero(context);
    let one_elem = field_elems.one(context);

    for (index, a) in polys.iter().enumerate() {
        case(
            Lazy(|f| write!(f, "field algorithms over {label}: polynomial {index}")),
            || {
                let c = &mut roomy();
                let m = view.checked("monic(a)", ring.monic(a, c), c);
                if a.is_zero() {
                    assert!(m.is_zero(), "monic(0) = 0");
                } else {
                    let lead = a.coefficients().last().unwrap();
                    let m_lead = m.coefficients().last().unwrap();
                    assert!(
                        field_elems.same(m_lead, &one_elem),
                        "leading coefficient of monic(a) is 1"
                    );
                    let scaled = view.multiply(&view.constant(lead, c), &m, c);
                    assert_eq!(
                        view.representation(&scaled),
                        view.representation(a),
                        "lead(a) * monic(a) = a"
                    );
                    let idempotent = view.checked("monic(monic(a))", ring.monic(&m, c), c);
                    assert_eq!(
                        view.representation(&idempotent),
                        view.representation(&m),
                        "monic(monic(a)) = monic(a)"
                    );
                }

                let mut zero_budget =
                    Context::new(Limits::new().with_max_work(0), CancelFlag::new());
                let err_div = failure(
                    "divide_with_remainder by 0",
                    ring.divide_with_remainder(a, &zero_poly, &mut zero_budget),
                );
                assert_eq!(err_div.kind(), ErrorKind::Fault(FaultKind::DivisionByZero));
                assert_eq!(zero_budget.work_used(), 0);
                let err_rem = failure(
                    "remainder by 0",
                    ring.remainder(a, &zero_poly, &mut zero_budget),
                );
                assert_eq!(err_rem.kind(), ErrorKind::Fault(FaultKind::DivisionByZero));
                assert_eq!(zero_budget.work_used(), 0);
            },
        );
    }

    for &(i, j) in pairs {
        let (a, b) = (&polys[i], &polys[j]);
        case(
            Lazy(|f| write!(f, "field algorithms over {label}: polynomials {i}, {j}")),
            || {
                let c = &mut roomy();
                if b.is_zero() {
                    let mut zero_budget =
                        Context::new(Limits::new().with_max_work(0), CancelFlag::new());
                    let err_div = failure(
                        "divide_with_remainder by 0",
                        ring.divide_with_remainder(a, b, &mut zero_budget),
                    );
                    assert_eq!(err_div.kind(), ErrorKind::Fault(FaultKind::DivisionByZero));
                    assert_eq!(zero_budget.work_used(), 0);
                    let err_rem = failure("remainder by 0", ring.remainder(a, b, &mut zero_budget));
                    assert_eq!(err_rem.kind(), ErrorKind::Fault(FaultKind::DivisionByZero));
                    assert_eq!(zero_budget.work_used(), 0);
                } else {
                    let div = ok("divide_with_remainder", ring.divide_with_remainder(a, b, c));
                    let q_poly = div.quotient();
                    let r_poly = div.remainder();
                    assert!(view.canonical(q_poly, c), "quotient canonical");
                    assert!(view.canonical(r_poly, c), "remainder canonical");
                    assert!(
                        r_poly.is_zero() || r_poly.degree() < b.degree(),
                        "deg(r) < deg(b)"
                    );
                    let reconstructed = view.add(&view.multiply(b, q_poly, c), r_poly, c);
                    assert_eq!(
                        view.representation(&reconstructed),
                        view.representation(a),
                        "b * q + r = a"
                    );
                    let rem = view.checked("remainder", ring.remainder(a, b, c), c);
                    assert_eq!(
                        view.representation(&rem),
                        view.representation(r_poly),
                        "remainder agrees with divide_with_remainder"
                    );
                }

                let g = view.checked("gcd(a, b)", ring.gcd(a, b, c), c);
                let g_rev = view.checked("gcd(b, a)", ring.gcd(b, a, c), c);
                assert_eq!(
                    view.representation(&g),
                    view.representation(&g_rev),
                    "gcd(a, b) = gcd(b, a)"
                );
                if a.is_zero() && b.is_zero() {
                    assert!(g.is_zero(), "gcd(0, 0) = 0");
                } else {
                    assert!(!g.is_zero(), "gcd of nonzero pair is nonzero");
                    let g_lead = g.coefficients().last().unwrap();
                    assert!(field_elems.same(g_lead, &one_elem), "gcd is monic");
                    let rem_a = view.checked("a rem g", ring.remainder(a, &g, c), c);
                    let rem_b = view.checked("b rem g", ring.remainder(b, &g, c), c);
                    assert!(rem_a.is_zero(), "g divides a");
                    assert!(rem_b.is_zero(), "g divides b");
                }

                let bezout = ok("extended_gcd", ring.extended_gcd(a, b, c));
                assert!(view.canonical(bezout.left(), c), "bezout left canonical");
                assert!(view.canonical(bezout.right(), c), "bezout right canonical");
                assert!(view.canonical(bezout.gcd(), c), "bezout gcd canonical");
                assert_eq!(
                    view.representation(bezout.gcd()),
                    view.representation(&g),
                    "bezout gcd agrees with gcd"
                );
                let left_term = view.multiply(bezout.left(), a, c);
                let right_term = view.multiply(bezout.right(), b, c);
                let combined = view.add(&left_term, &right_term, c);
                assert_eq!(
                    view.representation(&combined),
                    view.representation(bezout.gcd()),
                    "s * a + t * b = g"
                );
            },
        );
    }
}

/// Three fixed element pairs for work-accounting and cancellation checks,
/// including irrational operands and a zero divisor.
pub fn accounting_elements(
    adapter: &NumberFieldAdapter,
) -> Vec<(NumberFieldElement, NumberFieldElement)> {
    let c = &mut roomy();
    vec![
        (
            adapter.element_from_pairs(&[(1, 2), (1, 1)], c),
            adapter.element_from_pairs(&[(-3, 1), (2, 3)], c),
        ),
        (
            adapter.element_from_pairs(&[(0, 1), (1, 1)], c),
            adapter.element_from_pairs(&[(5, 4)], c),
        ),
        (
            adapter.element_from_pairs(&[(1, 1)], c),
            adapter.element_from_pairs(&[], c),
        ),
    ]
}

/// Two fixed polynomial pairs over a number field for work-accounting and
/// cancellation checks.
pub fn accounting_polynomials(
    ring: &PolynomialRing<NumberField>,
    adapter: &NumberFieldAdapter,
) -> Vec<(Polynomial<NumberField>, Polynomial<NumberField>)> {
    let view = Polynomials { ring, adapter };
    let c = &mut roomy();
    let generator = ok("a", adapter.field().generator(c));
    let one = ok("1", adapter.field().one(c));
    vec![
        (
            view.polynomial(&[(0, generator.clone()), (2, one.clone())], c),
            view.polynomial(&[(1, one)], c),
        ),
        (
            view.polynomial(&[(1, generator)], c),
            view.polynomial(&[], c),
        ),
    ]
}

fn field_representation(field: &NumberField) -> String {
    let poly = field.minimal_polynomial();
    let terms: Vec<String> = poly
        .degrees()
        .iter()
        .zip(poly.coefficients())
        .map(|(degree, coeff)| format!("{degree}: {}", RATIONALS.representation(coeff)))
        .collect();
    format!(
        "NumberField(deg={}, [{}])",
        field.degree(),
        terms.join(", ")
    )
}

fn same_parent_check(
    check: Check,
    adapter: &NumberFieldAdapter,
    other_equal: &NumberField,
    other_different: &NumberField,
) {
    let limits = Limits::new();
    let field = adapter.field();
    let show = |same: &bool| same.to_string();
    let canonical = |_: &bool| true;
    let pairs: [(&str, &NumberField, &NumberField, bool); 4] = [
        ("same handle", field, field, true),
        ("separately constructed equal", field, other_equal, true),
        ("distinct parent", field, other_different, false),
        ("distinct parent reversed", other_different, field, false),
    ];
    for (kind, left, right, expected) in pairs {
        let actual = ok("same_parent", left.same_parent(right, &mut roomy()));
        assert_eq!(actual, expected, "{}: {kind}", adapter.label());
        let label = format!("{}: same_parent ({kind})", adapter.label());
        let inputs = || {
            format!(
                "{} {}",
                field_representation(left),
                field_representation(right)
            )
        };
        let run = |c: &mut Context| left.same_parent(right, c);
        let run = Run {
            label: &label,
            run: &run,
            show: &show,
            canonical: &canonical,
            inputs: &inputs,
        };
        match check {
            Check::Work => work_accounting(&limits, &run),
            Check::Cancellation => cancellation(&limits, &run),
        }
    }
}

/// Checks exact work accounting and rollback of `NumberField::same_parent` for
/// equal (cloned and separately constructed) and distinct parents.
pub fn same_parent_accounting(
    adapter: &NumberFieldAdapter,
    other_equal: &NumberField,
    other_different: &NumberField,
) {
    same_parent_check(Check::Work, adapter, other_equal, other_different);
}

/// Checks cancellation at every charge point of `NumberField::same_parent` for
/// equal (cloned and separately constructed) and distinct parents.
pub fn same_parent_cancellation(
    adapter: &NumberFieldAdapter,
    other_equal: &NumberField,
    other_different: &NumberField,
) {
    same_parent_check(Check::Cancellation, adapter, other_equal, other_different);
}
