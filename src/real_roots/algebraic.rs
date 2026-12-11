//! Exact real algebraic numbers over $\mathbb{Q}$.
//!
//! A [`RealAlgebraic`] value is stored in canonical form:
//!
//! - every rational number folds to an exact [`Rational`] (minimal polynomial
//!   $x - q$ of degree $1$);
//! - every irrational real algebraic number is uniquely identified by the pair
//!   $(m, k)$ where $m \in \mathbb{Q}[x]$ is its monic irreducible minimal
//!   polynomial of degree at least $2$ and $k$ is its 0-based ascending index
//!   among the distinct real roots of $m$, accompanied by a cached strict open
//!   isolating interval $(l, u)$ whose endpoints are not roots of $m$.
//!
//! All algorithms are iterative, use exact integer and rational arithmetic
//! without floating-point operations or `unsafe` code, charge [`Context`] work
//! and storage deterministically, and preserve receiver values and retained
//! context storage on failure or cancellation.

mod arithmetic;
mod display;
pub(super) mod eval;

use std::cmp::Ordering;
use std::marker::PhantomData;
use std::rc::Rc;

use crate::algebra::factor_univariate;
use crate::coefficient::Rationals;
use crate::context::{Storage, StorageCost};
use crate::number::Rational;
use crate::polynomial::{Polynomial, PolynomialRing};
use crate::{Context, Error, Evidence, FaultKind, LimitField, LimitScope, Result, Settled};

use super::comparison::same_polynomial_terms;
use super::sign::evaluate_rational_poly_sign;
use super::sturm::{Sturm, bit_length, internal, linear_root, midpoint, polynomial_storage_no_var};
use super::{
    DEGREE_WIDTH, check_poly_coeff_bits, check_polynomial_without_ring, check_rational_bits,
    isolate_real_roots,
};

/// Internal canonical representation of a [`RealAlgebraic`] number.
#[derive(Clone, Debug)]
pub(super) enum RealAlgebraicRepr {
    /// An exact rational number (minimal polynomial $x - q$ of degree $1$).
    Rational(Rational),
    /// An irrational real algebraic number of degree at least $2$, identified
    /// by its monic irreducible minimal polynomial $m \in \mathbb{Q}[x]$, its
    /// 0-based ascending real-root index $k$, and a strict open isolating
    /// interval $(l, u)$ containing that unique root.
    Irrational {
        minpoly: Polynomial<Rationals>,
        index: usize,
        interval: (Rational, Rational),
    },
}

/// An exact real algebraic number in canonical minimal-polynomial form.
///
/// Rational values fold to degree-$1$ exact rationals; irrational values carry
/// their unique monic irreducible minimal polynomial $m \in \mathbb{Q}[x]$ of
/// degree $\ge 2$, their 0-based ascending real-root index among the distinct
/// real roots of $m$, and a cached strict open isolating interval $(l, u)$.
///
/// `RealAlgebraic` keeps all fields private, omits `PartialEq`, `Eq`, `Ord`,
/// and `Hash` so arbitrarily large minimal polynomials are never compared
/// without charging a [`Context`], and is not `Send`:
///
/// ```compile_fail,E0369
/// use kalyx::context::CancelFlag;
/// use kalyx::number::Rational;
/// use kalyx::real_roots::RealAlgebraic;
/// use kalyx::{Context, Limits};
///
/// let mut context = Context::new(Limits::new(), CancelFlag::new());
/// let a = RealAlgebraic::from_rational(&Rational::from(2_i64), &mut context).unwrap();
/// let _same = a == a.clone();
/// ```
///
/// ```compile_fail,E0277
/// use kalyx::context::CancelFlag;
/// use kalyx::number::Rational;
/// use kalyx::real_roots::RealAlgebraic;
/// use kalyx::{Context, Limits};
///
/// let mut context = Context::new(Limits::new(), CancelFlag::new());
/// let a = RealAlgebraic::from_rational(&Rational::from(2_i64), &mut context).unwrap();
/// std::thread::spawn(move || drop(a));
/// ```
#[derive(Clone, Debug)]
pub struct RealAlgebraic {
    pub(super) repr: RealAlgebraicRepr,
    _not_send: PhantomData<Rc<()>>,
}

impl RealAlgebraic {
    pub(super) const fn from_repr(repr: RealAlgebraicRepr) -> Self {
        Self {
            repr,
            _not_send: PhantomData,
        }
    }

    /// Embeds a checked exact rational as a canonical real algebraic number.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit` when `value` exceeds `max_integer_bits` or its
    /// storage exceeds `max_nodes` or `max_storage_bytes`, and `Cancelled` or
    /// `DeadlineExceeded` on request interruption.
    pub fn from_rational(value: &Rational, context: &mut Context) -> Result<Self> {
        check_rational_bits(value, context)?;
        context.charge(1)?;
        let result = Self::from_repr(RealAlgebraicRepr::Rational(value.clone()));
        result.check_storage_exact(context)?;
        Ok(result)
    }

    /// Selects the `index`-th distinct real root (0-based, strictly ascending)
    /// of a non-constant univariate polynomial over $\mathbb{Q}$ and normalizes
    /// it to its canonical minimal polynomial and root index.
    ///
    /// Rational roots fold directly to degree-$1$ canonical rationals.
    ///
    /// # Errors
    ///
    /// Returns `Fault(OutsideDomain)` when `polynomial` is zero or constant or
    /// when `index` is out of range for the distinct real roots of `polynomial`,
    /// `ResourceLimit` when `max_exponent`, `max_integer_bits`, `max_work`,
    /// `max_nodes`, or `max_storage_bytes` is exceeded, `Cancelled` or
    /// `DeadlineExceeded` on request interruption, and `Fault(Internal)` if an
    /// internal invariant fails.
    pub fn from_root(
        polynomial: &Polynomial<Rationals>,
        index: u64,
        context: &mut Context,
    ) -> Result<Self> {
        let mark = context.mark();
        let result = Self::from_root_inner(polynomial, index, context);
        context.restore(mark);
        result
    }

    fn from_root_inner(
        polynomial: &Polynomial<Rationals>,
        index: u64,
        context: &mut Context,
    ) -> Result<Self> {
        check_polynomial_without_ring(polynomial, context)?;
        match polynomial.degree() {
            None | Some(0) => {
                return Err(Error::new(
                    FaultKind::OutsideDomain,
                    None,
                    "real algebraic root requires a polynomial of degree at least 1",
                ));
            }
            Some(_) => {}
        }
        context.check_width_at(LimitField::Exponent, DEGREE_WIDTH, Some(index), None)?;

        let ring = PolynomialRing::new(Rationals, "x", context)?;
        let isolated = isolate_real_roots(&ring, polynomial, context)?;
        let idx = usize::try_from(index)
            .ok()
            .filter(|&i| i < isolated.roots().len())
            .ok_or_else(|| {
                Error::new(
                    FaultKind::OutsideDomain,
                    None,
                    "real root index is out of range for the polynomial",
                )
            })?;

        let chosen = &isolated.roots()[idx];
        if let Some(q) = chosen.rational() {
            return Self::from_rational(q, context);
        }
        let Some(def_poly) = chosen.defining_polynomial() else {
            return Err(internal(
                "open isolated root is missing defining polynomial",
            ));
        };
        let (lower, upper) = chosen.interval();
        canonicalize_from_poly_and_interval(&ring, def_poly, lower, upper, context)
    }

    /// Returns the exact rational value if this algebraic number has degree
    /// $1$, or `None` if it is irrational.
    #[must_use]
    pub const fn as_rational(&self) -> Option<&Rational> {
        match &self.repr {
            RealAlgebraicRepr::Rational(r) => Some(r),
            RealAlgebraicRepr::Irrational { .. } => None,
        }
    }

    /// Returns the algebraic degree over $\mathbb{Q}$ (`1` for rationals, or
    /// $\deg(m) \ge 2$ for irrationals).
    #[must_use]
    pub fn degree(&self) -> u64 {
        match &self.repr {
            RealAlgebraicRepr::Rational(_) => 1,
            RealAlgebraicRepr::Irrational { minpoly, .. } => minpoly.degree().unwrap_or(0),
        }
    }

    /// Returns the 0-based ascending real-root index among the distinct real
    /// roots of the minimal polynomial (`0` for every rational).
    #[must_use]
    pub const fn root_index(&self) -> usize {
        match &self.repr {
            RealAlgebraicRepr::Rational(_) => 0,
            RealAlgebraicRepr::Irrational { index, .. } => *index,
        }
    }

    /// Returns the cached isolating endpoints `(lower, upper)`.
    ///
    /// Equal `[r, r]` for a rational value, and strictly ordered `(lower < upper)`
    /// for an irrational value whose endpoints are not roots of the minimal
    /// polynomial.
    #[must_use]
    pub const fn isolating_interval(&self) -> (&Rational, &Rational) {
        match &self.repr {
            RealAlgebraicRepr::Rational(r) => (r, r),
            RealAlgebraicRepr::Irrational {
                interval: (l, u), ..
            } => (l, u),
        }
    }

    /// Alias for [`isolating_interval`](RealAlgebraic::isolating_interval).
    #[must_use]
    pub const fn interval(&self) -> (&Rational, &Rational) {
        self.isolating_interval()
    }

    /// Crate-internal reference to the irreducible minimal polynomial for
    /// irrational values (`None` for rationals).
    #[allow(
        dead_code,
        reason = "consumed by term algebraic-constant embedding in later batches"
    )]
    #[must_use]
    pub(crate) const fn irrational_minpoly(&self) -> Option<&Polynomial<Rationals>> {
        match &self.repr {
            RealAlgebraicRepr::Rational(_) => None,
            RealAlgebraicRepr::Irrational { minpoly, .. } => Some(minpoly),
        }
    }

    /// Logical storage cost of this canonical real algebraic number.
    #[must_use]
    pub fn storage(&self) -> Storage {
        <Self as StorageCost>::storage(self)
    }

    /// Exact zero test returning type-level [`Evidence`].
    ///
    /// Returns [`Evidence::Proved`] for rational `0` and [`Evidence::Refuted`]
    /// for every nonzero rational and every irrational real algebraic number
    /// (whose minimal polynomial is irreducible of degree $\ge 2$ and therefore
    /// never vanishes at $0$). Never returns `NumericEvidence` or `Unknown`,
    /// and charges nothing.
    #[must_use]
    pub fn is_zero(&self) -> Evidence {
        match &self.repr {
            RealAlgebraicRepr::Rational(r) if r.is_zero() => Evidence::Proved,
            RealAlgebraicRepr::Rational(_) | RealAlgebraicRepr::Irrational { .. } => {
                Evidence::Refuted
            }
        }
    }

    /// Returns the monic irreducible minimal polynomial over $\mathbb{Q}$ in
    /// `ring`: $x - q$ for a rational $q$, or the canonical monic irreducible
    /// minimal polynomial of degree $\ge 2$ rebuilt in `ring`.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit` when `max_integer_bits`, `max_exponent`,
    /// `max_work`, `max_nodes`, or `max_storage_bytes` is exceeded, `Cancelled`
    /// or `DeadlineExceeded` on request interruption, and `Fault(Internal)` if
    /// an internal invariant fails.
    pub fn minimal_polynomial(
        &self,
        ring: &PolynomialRing<Rationals>,
        context: &mut Context,
    ) -> Result<Polynomial<Rationals>> {
        let mark = context.mark();
        let result = self.minimal_polynomial_inner(ring, context);
        context.restore(mark);
        result
    }

    fn minimal_polynomial_inner(
        &self,
        ring: &PolynomialRing<Rationals>,
        context: &mut Context,
    ) -> Result<Polynomial<Rationals>> {
        self.check(context)?;
        match &self.repr {
            RealAlgebraicRepr::Rational(q) => {
                let x = ring.generator(context)?;
                let c = ring.constant(q, context)?;
                ring.subtract(&x, &c, context)
            }
            RealAlgebraicRepr::Irrational { minpoly, .. } => {
                rebuild_in_ring(ring, minpoly, context)
            }
        }
    }

    /// Charged canonical equality of two real algebraic numbers.
    ///
    /// Because `(minpoly, root_index)` is canonical and rationals fold to
    /// degree $1$, equality requires no interval refinement.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit`, `Cancelled`, `DeadlineExceeded`, or
    /// `Fault(Internal)` if an internal invariant fails.
    pub fn equals(&self, other: &Self, context: &mut Context) -> Result<bool> {
        self.check(context)?;
        other.check(context)?;
        match (&self.repr, &other.repr) {
            (RealAlgebraicRepr::Rational(a), RealAlgebraicRepr::Rational(b)) => {
                context.charge(1)?;
                Ok(a == b)
            }
            (
                RealAlgebraicRepr::Irrational {
                    minpoly: ma,
                    index: ia,
                    ..
                },
                RealAlgebraicRepr::Irrational {
                    minpoly: mb,
                    index: ib,
                    ..
                },
            ) => {
                if ia != ib {
                    context.charge(1)?;
                    return Ok(false);
                }
                same_polynomial_terms(ma, mb, context)
            }
            (RealAlgebraicRepr::Rational(_), RealAlgebraicRepr::Irrational { .. })
            | (RealAlgebraicRepr::Irrational { .. }, RealAlgebraicRepr::Rational(_)) => {
                context.charge(1)?;
                Ok(false)
            }
        }
    }

    /// Exact mathematical comparison of two real algebraic numbers.
    ///
    /// Equal canonical identities decide immediately, distinct roots of the
    /// same minimal polynomial decide by index, and roots of distinct
    /// irreducible minimal polynomials decide by hull separation and iterative
    /// bisection without mutating either operand.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit`, `Cancelled`, `DeadlineExceeded`, or
    /// `Fault(Internal)` if an internal invariant fails.
    pub fn compare(&self, other: &Self, context: &mut Context) -> Result<Ordering> {
        let mark = context.mark();
        let result = self.compare_inner(other, context);
        context.restore(mark);
        result
    }

    fn compare_inner(&self, other: &Self, context: &mut Context) -> Result<Ordering> {
        self.check(context)?;
        other.check(context)?;
        match (&self.repr, &other.repr) {
            (RealAlgebraicRepr::Rational(a), RealAlgebraicRepr::Rational(b)) => {
                a.compare(b, context)
            }
            (
                RealAlgebraicRepr::Rational(q),
                RealAlgebraicRepr::Irrational {
                    minpoly,
                    interval: (l, u),
                    ..
                },
            ) => compare_rational_to_irrational(q, minpoly, l, u, context),
            (
                RealAlgebraicRepr::Irrational {
                    minpoly,
                    interval: (l, u),
                    ..
                },
                RealAlgebraicRepr::Rational(q),
            ) => compare_rational_to_irrational(q, minpoly, l, u, context).map(Ordering::reverse),
            (
                RealAlgebraicRepr::Irrational {
                    minpoly: ma,
                    index: ia,
                    interval: (la, ua),
                },
                RealAlgebraicRepr::Irrational {
                    minpoly: mb,
                    index: ib,
                    interval: (lb, ub),
                },
            ) => {
                if same_polynomial_terms(ma, mb, context)? {
                    return Ok(ia.cmp(ib));
                }
                compare_distinct_irrationals(ma, la, ua, mb, lb, ub, context)
            }
        }
    }

    /// Exact sign of this real algebraic number relative to zero.
    pub(super) fn sign(&self, context: &mut Context) -> Result<Ordering> {
        match &self.repr {
            RealAlgebraicRepr::Rational(q) => {
                context.charge(1)?;
                if q.is_zero() {
                    Ok(Ordering::Equal)
                } else if q.is_positive() {
                    Ok(Ordering::Greater)
                } else {
                    Ok(Ordering::Less)
                }
            }
            RealAlgebraicRepr::Irrational {
                minpoly,
                interval: (l, u),
                ..
            } => {
                let zero = Rational::from(0_i64);
                compare_rational_to_irrational(&zero, minpoly, l, u, context).map(Ordering::reverse)
            }
        }
    }

    /// Re-validates this number's invariants and resource limits against `context`.
    pub(super) fn check(&self, context: &mut Context) -> Result<()> {
        match &self.repr {
            RealAlgebraicRepr::Rational(q) => {
                check_rational_bits(q, context)?;
            }
            RealAlgebraicRepr::Irrational {
                minpoly,
                interval: (l, u),
                ..
            } => {
                let Some(deg) = minpoly.degree() else {
                    return Err(internal("irrational algebraic number has zero minpoly"));
                };
                if deg < 2 {
                    return Err(internal(
                        "irrational algebraic number minpoly has degree < 2",
                    ));
                }
                context.check_width_at(LimitField::Exponent, DEGREE_WIDTH, Some(deg), None)?;
                check_poly_coeff_bits(minpoly, context)?;
                check_rational_bits(l, context)?;
                check_rational_bits(u, context)?;
                if l.compare(u, context)? != Ordering::Less {
                    return Err(internal(
                        "irrational algebraic number interval does not satisfy lower < upper",
                    ));
                }
            }
        }
        self.check_storage_exact(context)
    }

    /// Exact overflow-checked `Value` storage check matching [`StorageCost::storage`].
    pub(super) fn check_storage_exact(&self, context: &Context) -> Result<()> {
        let (nodes, bytes) = match &self.repr {
            RealAlgebraicRepr::Rational(q) => {
                let qs = q.storage();
                (1_u64.checked_add(qs.nodes), 4_u64.checked_add(qs.bytes))
            }
            RealAlgebraicRepr::Irrational {
                minpoly,
                index,
                interval: (l, u),
            } => {
                let mut n = Some(1_u64);
                let mut b = Some(bit_length(*index as u64).saturating_add(4));
                for part in [polynomial_storage_no_var(minpoly), l.storage(), u.storage()] {
                    n = n.and_then(|acc| acc.checked_add(part.nodes));
                    b = b.and_then(|acc| acc.checked_add(part.bytes));
                }
                (n, b)
            }
        };
        match (nodes, bytes) {
            (Some(n), Some(b)) => context.check_storage(Storage::new(n, b), LimitScope::Value),
            (None, _) => context.check_bound_at(LimitField::Nodes, None, None),
            (Some(n), None) => {
                context.check_storage(Storage::new(n, 0), LimitScope::Value)?;
                context.check_bound_at(LimitField::StorageBytes, None, None)
            }
        }
    }
}

impl StorageCost for RealAlgebraic {
    /// Logical storage cost of this canonical real algebraic number:
    ///
    /// - for a rational $q$: `(1, 4) + q.storage()`;
    /// - for an irrational `(minpoly, index, (lower, upper))`:
    ///   `(1, bit_length(index) + 4) + poly_storage(minpoly) + lower.storage() + upper.storage()`,
    ///   saturating at `u64::MAX`.
    fn storage(&self) -> Storage {
        match &self.repr {
            RealAlgebraicRepr::Rational(q) => Storage::new(1, 4).saturating_add(q.storage()),
            RealAlgebraicRepr::Irrational {
                minpoly,
                index,
                interval: (l, u),
            } => Storage::new(1, bit_length(*index as u64).saturating_add(4))
                .saturating_add(polynomial_storage_no_var(minpoly))
                .saturating_add(l.storage())
                .saturating_add(u.storage()),
        }
    }
}

/// Rebuilds a polynomial from its sparse `(degree, coefficient)` pairs inside `ring`.
pub(super) fn rebuild_in_ring(
    ring: &PolynomialRing<Rationals>,
    poly: &Polynomial<Rationals>,
    context: &mut Context,
) -> Result<Polynomial<Rationals>> {
    let degrees = poly.degrees();
    let coeffs = poly.coefficients();
    if coeffs.is_empty() {
        return ring.zero(context);
    }
    let x = ring.generator(context)?;
    let mut acc = ring.zero(context)?;
    let mut i = 0_usize;
    while i < degrees.len() {
        context.charge(1)?;
        let deg = degrees[i];
        let coeff = &coeffs[i];
        check_rational_bits(coeff, context)?;
        let c_poly = ring.constant(coeff, context)?;
        let term_poly = if deg == 0 {
            c_poly
        } else {
            let x_pow = ring.power(&x, deg, context)?;
            ring.multiply(&c_poly, &x_pow, context)?
        };
        acc = ring.add(&acc, &term_poly, context)?;
        i += 1;
    }
    Ok(acc)
}

/// Performs one iterative bisection step on an isolating interval `(lower, upper)`
/// of an irreducible polynomial `minpoly` of degree $\ge 2$, reusing `known_left`
/// when available. Because `minpoly` is irreducible of degree $\ge 2$, no
/// rational midpoint can ever be a root.
pub(super) fn bisect_irreducible(
    minpoly: &Polynomial<Rationals>,
    lower: &mut Rational,
    upper: &mut Rational,
    known_left: Option<Ordering>,
    context: &mut Context,
) -> Result<Ordering> {
    context.charge(1)?;
    let left = match known_left {
        Some(sign) => sign,
        None => evaluate_rational_poly_sign(minpoly, lower, context)?,
    };
    if left == Ordering::Equal {
        return Err(internal(
            "irreducible degree >= 2 polynomial vanished at rational endpoint",
        ));
    }
    let mid = midpoint(lower, upper, context)?;
    let mid_sign = evaluate_rational_poly_sign(minpoly, &mid, context)?;
    if mid_sign == Ordering::Equal {
        return Err(internal(
            "irreducible degree >= 2 polynomial vanished at rational midpoint",
        ));
    }
    if left == mid_sign {
        *lower = mid;
    } else {
        *upper = mid;
    }
    Ok(left)
}

/// Compares a rational `point` against an irrational root of `minpoly` isolated
/// in `(lower, upper)`.
fn compare_rational_to_irrational(
    point: &Rational,
    minpoly: &Polynomial<Rationals>,
    lower: &Rational,
    upper: &Rational,
    context: &mut Context,
) -> Result<Ordering> {
    if point.compare(lower, context)? != Ordering::Greater {
        return Ok(Ordering::Less);
    }
    if point.compare(upper, context)? != Ordering::Less {
        return Ok(Ordering::Greater);
    }
    let sign_l = evaluate_rational_poly_sign(minpoly, lower, context)?;
    let sign_p = evaluate_rational_poly_sign(minpoly, point, context)?;
    if sign_l == Ordering::Equal || sign_p == Ordering::Equal {
        return Err(internal(
            "irreducible degree >= 2 polynomial vanished at a rational point",
        ));
    }
    if sign_l == sign_p {
        Ok(Ordering::Less)
    } else {
        Ok(Ordering::Greater)
    }
}

/// Compares two roots belonging to distinct monic irreducible polynomials
/// `ma != mb` (which therefore share no roots) by iterative bisection until
/// their intervals separate.
fn compare_distinct_irrationals(
    ma: &Polynomial<Rationals>,
    la: &Rational,
    ua: &Rational,
    mb: &Polynomial<Rationals>,
    lb: &Rational,
    ub: &Rational,
    context: &mut Context,
) -> Result<Ordering> {
    if ua.compare(lb, context)? != Ordering::Greater {
        return Ok(Ordering::Less);
    }
    if ub.compare(la, context)? != Ordering::Greater {
        return Ok(Ordering::Greater);
    }

    let mut al = la.clone();
    let mut au = ua.clone();
    let mut bl = lb.clone();
    let mut bu = ub.clone();
    let mut a_left: Option<Ordering> = None;
    let mut b_left: Option<Ordering> = None;

    loop {
        context.charge(1)?;
        if au.compare(&bl, context)? != Ordering::Greater {
            return Ok(Ordering::Less);
        }
        if bu.compare(&al, context)? != Ordering::Greater {
            return Ok(Ordering::Greater);
        }
        a_left = Some(bisect_irreducible(ma, &mut al, &mut au, a_left, context)?);
        b_left = Some(bisect_irreducible(mb, &mut bl, &mut bu, b_left, context)?);
        let temp = al
            .storage()
            .saturating_add(au.storage())
            .saturating_add(bl.storage())
            .saturating_add(bu.storage());
        context.check_storage(temp, LimitScope::Temporary)?;
    }
}

/// Given a square-free polynomial `poly` in `ring` and a strict open interval
/// `(lower, upper)` (`lower < upper`, neither endpoint a root of `poly`)
/// containing a unique real root of `poly`, factors `poly` over $\mathbb{Q}$
/// via [`factor_univariate`] and returns the canonical [`RealAlgebraic`] number.
pub(super) fn canonicalize_from_poly_and_interval(
    ring: &PolynomialRing<Rationals>,
    poly: &Polynomial<Rationals>,
    lower: &Rational,
    upper: &Rational,
    context: &mut Context,
) -> Result<RealAlgebraic> {
    let factorization = match factor_univariate(ring, poly, context)? {
        Settled::Value(fac) => fac,
        Settled::State(_) => {
            return Err(internal(
                "univariate factorization did not settle while canonicalizing algebraic number",
            ));
        }
    };

    let mut matched_rational: Option<Rational> = None;
    let mut matched_irrational: Option<Polynomial<Rationals>> = None;

    for entry in factorization.factors() {
        context.charge(1)?;
        let factor = entry.factor();
        match factor.degree() {
            Some(1) => {
                let r = linear_root(factor, context)?;
                if r.compare(lower, context)? == Ordering::Greater
                    && r.compare(upper, context)? == Ordering::Less
                {
                    if matched_rational.is_some() || matched_irrational.is_some() {
                        return Err(internal(
                            "multiple irreducible factors share a root in isolating interval",
                        ));
                    }
                    matched_rational = Some(r);
                }
            }
            Some(deg) if deg >= 2 => {
                let s_low = evaluate_rational_poly_sign(factor, lower, context)?;
                let s_high = evaluate_rational_poly_sign(factor, upper, context)?;
                if s_low == Ordering::Equal || s_high == Ordering::Equal {
                    return Err(internal(
                        "irreducible degree >= 2 factor vanished at rational endpoint",
                    ));
                }
                if s_low != s_high {
                    if matched_rational.is_some() || matched_irrational.is_some() {
                        return Err(internal(
                            "multiple irreducible factors changed sign in isolating interval",
                        ));
                    }
                    matched_irrational = Some(factor.clone());
                }
            }
            _ => {
                return Err(internal(
                    "factor_univariate returned non-positive degree factor",
                ));
            }
        }
    }

    if let Some(q) = matched_rational {
        return RealAlgebraic::from_rational(&q, context);
    }
    let Some(minpoly) = matched_irrational else {
        return Err(internal(
            "no irreducible factor matched the unique root in isolating interval",
        ));
    };

    let sturm = Sturm::new(&minpoly, context)?;
    let in_interval = sturm.closed_count(Some(lower), Some(upper), context)?;
    if in_interval != 1 {
        return Err(internal(
            "minimal polynomial does not have a unique root in isolating interval",
        ));
    }
    let index = sturm.closed_count(None, Some(lower), context)?;

    let result = RealAlgebraic::from_repr(RealAlgebraicRepr::Irrational {
        minpoly,
        index,
        interval: (lower.clone(), upper.clone()),
    });
    result.check(context)?;
    Ok(result)
}
