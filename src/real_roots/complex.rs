//! Exact complex algebraic numbers and complex root isolation over $\mathbb{Q}$.
//!
//! A [`ComplexAlgebraic`] value is stored in canonical minimal-polynomial form:
//!
//! - every real value folds into [`RealAlgebraic`] (exact rational for degree
//!   $1$, or canonical real algebraic number for irrational real values);
//! - every non-real value is uniquely identified by `(minpoly, index)` where
//!   `minpoly` is its monic irreducible minimal polynomial over $\mathbb{Q}$ of
//!   degree at least $2$ and `index` is its 0-based ascending index among ALL
//!   distinct complex roots of `minpoly` ordered by `(Re, Im)`, accompanied by
//!   a cached isolating rectangle with dyadic corners (with lower-half-plane
//!   roots holding the exact mirror of their upper-half-plane conjugate's
//!   rectangle).
//!
//! A complex algebraic number is NEVER stored as a pair of `RealAlgebraic`
//! values, and neither representation, isolation, equality, nor ordering
//! computes $d^2$-degree projections.

mod arithmetic;
mod display;
pub(super) mod eval;
mod isolate;
mod order;
pub(super) mod projection;

use std::boxed::Box;
use std::cmp::Ordering;
use std::marker::PhantomData;
use std::rc::Rc;

use crate::algebra::factor_univariate;
use crate::coefficient::Rationals;
use crate::context::{Storage, StorageCost};
use crate::number::Rational;
use crate::polynomial::{Polynomial, PolynomialRing};
use crate::{
    Completeness, Context, Error, Evidence, FaultKind, LimitField, LimitScope, Result, Settled,
};

use super::algebraic::{RealAlgebraic, RealAlgebraicRepr, bisect_irreducible, rebuild_in_ring};
use super::comparison::same_polynomial_terms;
use super::sturm::{
    bit_length, internal, linear_root, polynomial_storage_no_var, to_primitive_integer_poly,
};
use super::{
    DEGREE_WIDTH, RootCount, check_poly_coeff_bits, check_polynomial_in_ring,
    check_polynomial_without_ring, check_rational_bits, isolate_real_roots, zero_polynomial_error,
};

use isolate::{isolate_irreducible_upper_half_plane, separate_two_nonreal_rects};
use order::{OrderTarget, compare_complex_order};

/// Axis-aligned isolating rectangle `[re_lo, re_hi] x [im_lo, im_hi]`.
#[derive(Clone, Debug)]
pub(super) struct ComplexRect {
    pub(super) re_lo: Rational,
    pub(super) re_hi: Rational,
    pub(super) im_lo: Rational,
    pub(super) im_hi: Rational,
}

impl ComplexRect {
    pub(super) fn mirror_conjugate(&self, context: &mut Context) -> Result<Self> {
        Ok(Self {
            re_lo: self.re_lo.clone(),
            re_hi: self.re_hi.clone(),
            im_lo: self.im_hi.negate(context)?,
            im_hi: self.im_lo.negate(context)?,
        })
    }

    pub(super) fn storage(&self) -> Storage {
        self.re_lo
            .storage()
            .saturating_add(self.re_hi.storage())
            .saturating_add(self.im_lo.storage())
            .saturating_add(self.im_hi.storage())
    }
}

/// Internal canonical representation of a [`ComplexAlgebraic`] number.
#[derive(Clone, Debug)]
pub(super) enum ComplexAlgebraicRepr {
    /// A real algebraic number (degree 1 rational or real irrational).
    Real(RealAlgebraic),
    /// A non-real algebraic number of degree at least $2$, identified by its
    /// monic irreducible minimal polynomial $m \in \mathbb{Q}[x]$, its 0-based
    /// `(Re, Im)` ascending index among all distinct complex roots of $m$, and
    /// a cached isolating rectangle with dyadic corners.
    NonReal {
        minpoly: Polynomial<Rationals>,
        index: usize,
        rect: ComplexRect,
    },
}

/// An exact complex algebraic number in canonical minimal-polynomial form.
///
/// Real values fold into [`RealAlgebraic`]; non-real values store a single
/// monic irreducible minimal polynomial $m \in \mathbb{Q}[x]$ of degree
/// $\ge 2$, a 0-based `(Re, Im)` all-root index, and a cached dyadic isolating
/// rectangle (never a pair of `RealAlgebraic` values).
///
/// `ComplexAlgebraic` keeps all fields private, omits `PartialEq`, `Eq`,
/// `Ord`, and `Hash` so arbitrarily large minimal polynomials are never
/// compared without charging a [`Context`], and is not `Send`:
///
/// ```compile_fail,E0369
/// use kalyx::context::CancelFlag;
/// use kalyx::number::Rational;
/// use kalyx::real_roots::ComplexAlgebraic;
/// use kalyx::{Context, Limits};
///
/// let mut context = Context::new(Limits::new(), CancelFlag::new());
/// let a = ComplexAlgebraic::from_rational(&Rational::from(2_i64), &mut context).unwrap();
/// let _same = a == a.clone();
/// ```
///
/// ```compile_fail,E0277
/// use kalyx::context::CancelFlag;
/// use kalyx::number::Rational;
/// use kalyx::real_roots::ComplexAlgebraic;
/// use kalyx::{Context, Limits};
///
/// let mut context = Context::new(Limits::new(), CancelFlag::new());
/// let a = ComplexAlgebraic::from_rational(&Rational::from(2_i64), &mut context).unwrap();
/// std::thread::spawn(move || drop(a));
/// ```
#[derive(Clone, Debug)]
pub struct ComplexAlgebraic {
    pub(super) repr: ComplexAlgebraicRepr,
    zero_im: Rational,
    _not_send: PhantomData<Rc<()>>,
}

impl ComplexAlgebraic {
    pub(super) fn from_repr(repr: ComplexAlgebraicRepr) -> Self {
        Self {
            repr,
            zero_im: Rational::from(0_i64),
            _not_send: PhantomData,
        }
    }

    /// Embeds a checked exact rational as a canonical complex algebraic number.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit`, `Cancelled`, or `DeadlineExceeded`.
    pub fn from_rational(value: &Rational, context: &mut Context) -> Result<Self> {
        let mark = context.mark();
        let result = RealAlgebraic::from_rational(value, context)
            .and_then(|r| Self::from_real_inner(&r, context));
        context.restore(mark);
        result
    }

    /// Embeds a canonical [`RealAlgebraic`] as a [`ComplexAlgebraic`].
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit`, `Cancelled`, `DeadlineExceeded`, or
    /// `Fault(Internal)`.
    pub fn from_real(value: &RealAlgebraic, context: &mut Context) -> Result<Self> {
        let mark = context.mark();
        let result = Self::from_real_inner(value, context);
        context.restore(mark);
        result
    }

    pub(super) fn from_real_inner(value: &RealAlgebraic, context: &mut Context) -> Result<Self> {
        value.check(context)?;
        context.charge(1)?;
        let result = Self::from_repr(ComplexAlgebraicRepr::Real(value.clone()));
        result.check_storage_exact(context)?;
        Ok(result)
    }

    /// Selects the `index`-th distinct complex root (0-based, in canonical
    /// `(Re, Im)` ascending order) of a non-constant univariate polynomial over
    /// $\mathbb{Q}$ and normalizes it to its canonical minimal polynomial and
    /// root index.
    ///
    /// # Errors
    ///
    /// Returns `Fault(OutsideDomain)` when `polynomial` is zero or constant or
    /// when `index` is out of range for the distinct complex roots of
    /// `polynomial`, `ResourceLimit` when `max_exponent` or other limits are
    /// exceeded, `Cancelled` or `DeadlineExceeded` on request interruption,
    /// and `Fault(Internal)` if an internal invariant fails.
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
                    "complex algebraic root requires a polynomial of degree at least 1",
                ));
            }
            Some(_) => {}
        }
        context.check_width_at(LimitField::Exponent, DEGREE_WIDTH, Some(index), None)?;

        let ring = PolynomialRing::new(Rationals, "x", context)?;
        let entries = isolate_complex_entries(&ring, polynomial, false, context)?;
        let idx = usize::try_from(index)
            .ok()
            .filter(|&i| i < entries.len())
            .ok_or_else(|| {
                Error::new(
                    FaultKind::OutsideDomain,
                    None,
                    "complex root index is out of range for the polynomial",
                )
            })?;
        let chosen = entries[idx].0.clone();
        chosen.check(context)?;
        Ok(chosen)
    }

    /// Returns the underlying [`RealAlgebraic`] if this value is real, or
    /// `None` if it is non-real.
    #[must_use]
    pub const fn as_real(&self) -> Option<&RealAlgebraic> {
        match &self.repr {
            ComplexAlgebraicRepr::Real(r) => Some(r),
            ComplexAlgebraicRepr::NonReal { .. } => None,
        }
    }

    /// Returns the exact rational value if this complex algebraic number has
    /// degree $1$, or `None` otherwise.
    #[must_use]
    pub const fn as_rational(&self) -> Option<&Rational> {
        match &self.repr {
            ComplexAlgebraicRepr::Real(r) => r.as_rational(),
            ComplexAlgebraicRepr::NonReal { .. } => None,
        }
    }

    /// Returns the algebraic degree over $\mathbb{Q}$ (`1` for rationals, or
    /// $\deg(m) \ge 2$ otherwise).
    #[must_use]
    pub fn degree(&self) -> u64 {
        match &self.repr {
            ComplexAlgebraicRepr::Real(r) => r.degree(),
            ComplexAlgebraicRepr::NonReal { minpoly, .. } => minpoly.degree().unwrap_or(0),
        }
    }

    /// Returns the minimal polynomial directly when this complex algebraic
    /// number is non-real (`None` for real values).
    #[must_use]
    pub(crate) const fn nonreal_minpoly(&self) -> Option<&Polynomial<Rationals>> {
        match &self.repr {
            ComplexAlgebraicRepr::Real(_) => None,
            ComplexAlgebraicRepr::NonReal { minpoly, .. } => Some(minpoly),
        }
    }

    /// Returns the 0-based canonical root index: the ascending real-root index
    /// for real values (`RealAlgebraic::root_index`), or the ascending
    /// `(Re, Im)` all-root index among all complex roots of the minimal
    /// polynomial for non-real values.
    #[must_use]
    pub const fn root_index(&self) -> usize {
        match &self.repr {
            ComplexAlgebraicRepr::Real(r) => r.root_index(),
            ComplexAlgebraicRepr::NonReal { index, .. } => *index,
        }
    }

    /// Returns the cached isolating rectangle `(re_lo, re_hi, im_lo, im_hi)`.
    ///
    /// For real values, `(re_lo, re_hi)` is the real isolating interval and
    /// `(im_lo, im_hi)` is `(0, 0)`. For non-real values, `re_lo < re_hi`,
    /// `im_lo < im_hi`, and either `im_lo > 0` or `im_hi < 0`.
    #[must_use]
    pub const fn isolating_rectangle(&self) -> (&Rational, &Rational, &Rational, &Rational) {
        match &self.repr {
            ComplexAlgebraicRepr::Real(r) => {
                let (lo, hi) = r.isolating_interval();
                (lo, hi, &self.zero_im, &self.zero_im)
            }
            ComplexAlgebraicRepr::NonReal { rect, .. } => {
                (&rect.re_lo, &rect.re_hi, &rect.im_lo, &rect.im_hi)
            }
        }
    }

    /// Logical storage cost of this canonical complex algebraic number.
    #[must_use]
    pub fn storage(&self) -> Storage {
        <Self as StorageCost>::storage(self)
    }

    /// Exact zero test returning type-level [`Evidence`].
    ///
    /// Returns [`Evidence::Proved`] for rational `0` and [`Evidence::Refuted`]
    /// for every nonzero real and every non-real complex algebraic number.
    /// Never returns `NumericEvidence` or `Unknown`, and charges nothing.
    #[must_use]
    pub fn is_zero(&self) -> Evidence {
        match &self.repr {
            ComplexAlgebraicRepr::Real(r) => r.is_zero(),
            ComplexAlgebraicRepr::NonReal { .. } => Evidence::Refuted,
        }
    }

    /// Returns the monic irreducible minimal polynomial over $\mathbb{Q}$ in
    /// `ring`.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit`, `Cancelled`, `DeadlineExceeded`, or
    /// `Fault(Internal)`.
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
            ComplexAlgebraicRepr::Real(r) => r.minimal_polynomial(ring, context),
            ComplexAlgebraicRepr::NonReal { minpoly, .. } => {
                rebuild_in_ring(ring, minpoly, context)
            }
        }
    }

    /// Charged canonical equality of two complex algebraic numbers returning
    /// exact [`Evidence`] (`Proved` or `Refuted`).
    ///
    /// Because `(minpoly, index)` is canonical and real numbers fold into
    /// `RealAlgebraic`, equality requires no rectangle refinement and no
    /// $d^2$-degree projection.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit`, `Cancelled`, `DeadlineExceeded`, or
    /// `Fault(Internal)`.
    pub fn equals(&self, other: &Self, context: &mut Context) -> Result<Evidence> {
        let mark = context.mark();
        let result = self.equals_inner(other, context);
        context.restore(mark);
        result
    }

    fn equals_inner(&self, other: &Self, context: &mut Context) -> Result<Evidence> {
        self.check(context)?;
        other.check(context)?;
        match (&self.repr, &other.repr) {
            (ComplexAlgebraicRepr::Real(a), ComplexAlgebraicRepr::Real(b)) => {
                if a.equals(b, context)? {
                    Ok(Evidence::Proved)
                } else {
                    Ok(Evidence::Refuted)
                }
            }
            (
                ComplexAlgebraicRepr::NonReal {
                    minpoly: ma,
                    index: ia,
                    ..
                },
                ComplexAlgebraicRepr::NonReal {
                    minpoly: mb,
                    index: ib,
                    ..
                },
            ) => {
                if ia != ib {
                    context.charge(1)?;
                    return Ok(Evidence::Refuted);
                }
                if same_polynomial_terms(ma, mb, context)? {
                    Ok(Evidence::Proved)
                } else {
                    Ok(Evidence::Refuted)
                }
            }
            (ComplexAlgebraicRepr::Real(_), ComplexAlgebraicRepr::NonReal { .. })
            | (ComplexAlgebraicRepr::NonReal { .. }, ComplexAlgebraicRepr::Real(_)) => {
                context.charge(1)?;
                Ok(Evidence::Refuted)
            }
        }
    }

    pub(super) fn enclosing_box(&self) -> ComplexRect {
        let (re_lo, re_hi, im_lo, im_hi) = self.isolating_rectangle();
        ComplexRect {
            re_lo: re_lo.clone(),
            re_hi: re_hi.clone(),
            im_lo: im_lo.clone(),
            im_hi: im_hi.clone(),
        }
    }

    fn order_target(&self) -> OrderTarget<'_> {
        match &self.repr {
            ComplexAlgebraicRepr::Real(r) => OrderTarget::Real(r),
            ComplexAlgebraicRepr::NonReal { minpoly, rect, .. } => {
                OrderTarget::NonReal { minpoly, rect }
            }
        }
    }

    /// Re-validates this complex algebraic number's invariants and resource
    /// limits against `context`.
    pub(super) fn check(&self, context: &mut Context) -> Result<()> {
        match &self.repr {
            ComplexAlgebraicRepr::Real(r) => {
                r.check(context)?;
            }
            ComplexAlgebraicRepr::NonReal { minpoly, rect, .. } => {
                let Some(deg) = minpoly.degree() else {
                    return Err(internal("non-real algebraic number has zero minpoly"));
                };
                if deg < 2 {
                    return Err(internal("non-real algebraic number minpoly has degree < 2"));
                }
                context.check_width_at(LimitField::Exponent, DEGREE_WIDTH, Some(deg), None)?;
                check_poly_coeff_bits(minpoly, context)?;
                check_rational_bits(&rect.re_lo, context)?;
                check_rational_bits(&rect.re_hi, context)?;
                check_rational_bits(&rect.im_lo, context)?;
                check_rational_bits(&rect.im_hi, context)?;
                if rect.re_lo.compare(&rect.re_hi, context)? != Ordering::Less
                    || rect.im_lo.compare(&rect.im_hi, context)? != Ordering::Less
                {
                    return Err(internal("non-real isolating rectangle is degenerate"));
                }
                let in_upper = rect.im_lo.is_positive();
                let in_lower = rect.im_hi.is_negative();
                if !in_upper && !in_lower {
                    return Err(internal(
                        "non-real isolating rectangle is not strictly in one half-plane",
                    ));
                }
            }
        }
        self.check_storage_exact(context)
    }

    /// Exact overflow-checked `Value` storage check matching [`StorageCost::storage`].
    pub(super) fn check_storage_exact(&self, context: &Context) -> Result<()> {
        let (nodes, bytes) = match &self.repr {
            ComplexAlgebraicRepr::Real(r) => {
                let rs = r.storage();
                (Some(rs.nodes), Some(rs.bytes))
            }
            ComplexAlgebraicRepr::NonReal {
                minpoly,
                index,
                rect,
            } => {
                let mut n = Some(1_u64);
                let mut b = Some(bit_length(*index as u64).saturating_add(4));
                for part in [
                    polynomial_storage_no_var(minpoly),
                    rect.re_lo.storage(),
                    rect.re_hi.storage(),
                    rect.im_lo.storage(),
                    rect.im_hi.storage(),
                ] {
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

impl StorageCost for ComplexAlgebraic {
    /// Logical storage cost of this canonical complex algebraic number:
    ///
    /// - for a real value `r`: `r.storage()`;
    /// - for a non-real value `(minpoly, index, rect)`:
    ///   `(1, bit_length(index) + 4) + poly_storage(minpoly) + rect.storage()`,
    ///   saturating at `u64::MAX`.
    fn storage(&self) -> Storage {
        match &self.repr {
            ComplexAlgebraicRepr::Real(r) => r.storage(),
            ComplexAlgebraicRepr::NonReal {
                minpoly,
                index,
                rect,
            } => Storage::new(1, bit_length(*index as u64).saturating_add(4))
                .saturating_add(polynomial_storage_no_var(minpoly))
                .saturating_add(rect.storage()),
        }
    }
}

/// An isolated complex root: a canonical [`ComplexAlgebraic`] value paired with
/// its positive multiplicity in the source polynomial.
///
/// `ComplexRoot` omits `PartialEq` and `Eq`; compare root values with
/// [`ComplexAlgebraic::equals`].
#[derive(Clone, Debug)]
pub struct ComplexRoot {
    pub(super) value: ComplexAlgebraic,
    pub(super) multiplicity: u64,
}

impl ComplexRoot {
    /// Canonical complex algebraic value of this root.
    #[must_use]
    pub const fn value(&self) -> &ComplexAlgebraic {
        &self.value
    }

    /// Positive multiplicity of this root in the source polynomial.
    #[must_use]
    pub const fn multiplicity(&self) -> u64 {
        self.multiplicity
    }

    /// Logical storage cost of this root entry.
    #[must_use]
    pub fn storage(&self) -> Storage {
        Storage::new(1, bit_length(self.multiplicity).saturating_add(4))
            .saturating_add(self.value.storage())
    }

    fn check(&self, context: &mut Context) -> Result<()> {
        if self.multiplicity == 0 {
            return Err(internal("complex root multiplicity must be positive"));
        }
        self.value.check(context)?;
        let vs = self.value.storage();
        let nodes = 1_u64.checked_add(vs.nodes);
        let bytes = bit_length(self.multiplicity)
            .saturating_add(4)
            .checked_add(vs.bytes);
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

/// Complete list of distinct isolated complex roots of a univariate polynomial
/// over $\mathbb{Q}[x]$, ordered strictly ascending by `(Re, Im)` with
/// pairwise strictly disjoint isolating regions.
///
/// `ComplexRoots` omits `PartialEq` and `Eq`.
#[derive(Clone, Debug)]
pub struct ComplexRoots {
    pub(super) variable: Box<str>,
    pub(super) roots: Vec<ComplexRoot>,
    pub(super) completeness: Completeness,
}

impl ComplexRoots {
    /// The variable name of the polynomial ring in which the roots were isolated.
    #[must_use]
    pub fn variable(&self) -> &str {
        &self.variable
    }

    /// Isolated distinct complex roots in strictly ascending `(Re, Im)` order
    /// with pairwise strictly disjoint isolating regions.
    #[must_use]
    pub fn roots(&self) -> &[ComplexRoot] {
        &self.roots
    }

    /// Total distinct and multiplicity-weighted counts of the isolated roots.
    #[must_use]
    pub fn count(&self) -> RootCount {
        let mut with_multiplicity = 0_usize;
        for root in &self.roots {
            with_multiplicity = with_multiplicity.saturating_add(root.multiplicity as usize);
        }
        RootCount {
            distinct: self.roots.len(),
            with_multiplicity,
        }
    }

    /// Whether the returned root list is mathematically complete.
    #[must_use]
    pub const fn completeness(&self) -> Completeness {
        self.completeness
    }

    /// Logical storage cost of this complex root list.
    #[must_use]
    pub fn storage(&self) -> Storage {
        let mut total = Storage::new(1, self.variable.len() as u64);
        for root in &self.roots {
            total = total.saturating_add(root.storage());
        }
        total
    }

    pub(super) fn check(&self, context: &mut Context) -> Result<()> {
        context.charge(1)?;
        let mut nodes = Some(1_u64);
        let mut bytes = Some(self.variable.len() as u64);
        for root in &self.roots {
            root.check(context)?;
            let rs = root.storage();
            nodes = nodes.and_then(|n| n.checked_add(rs.nodes));
            bytes = bytes.and_then(|b| b.checked_add(rs.bytes));
        }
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

/// Isolates all complex roots of `polynomial` in `ring` ($\mathbb{Q}[x]$).
///
/// Factors `polynomial` into monic irreducible factors over $\mathbb{Q}$ via
/// [`factor_univariate`], isolates real roots via [`isolate_real_roots`] and
/// upper-half-plane non-real roots via Cauchy bounds, Mahler–Landau separation
/// bands, and iterative quadtree subdivision with signed subresultant Sturm
/// winding counts, mirrors lower-half-plane roots from their upper-half-plane
/// conjugates, orders all distinct roots strictly ascending by `(Re, Im)`
/// without $d^2$-degree projections, and ensures pairwise disjoint isolating
/// regions.
///
/// # Errors
///
/// Returns `Fault(OutsideDomain)` when `polynomial` is zero, `ResourceLimit`
/// when limits are exceeded, `Cancelled` or `DeadlineExceeded` on request
/// interruption, and `Fault(Internal)` if an internal invariant fails.
pub fn isolate_complex_roots(
    ring: &PolynomialRing<Rationals>,
    polynomial: &Polynomial<Rationals>,
    context: &mut Context,
) -> Result<ComplexRoots> {
    let mark = context.mark();
    let result = isolate_complex_roots_inner(ring, polynomial, context);
    context.restore(mark);
    result
}

fn isolate_complex_roots_inner(
    ring: &PolynomialRing<Rationals>,
    polynomial: &Polynomial<Rationals>,
    context: &mut Context,
) -> Result<ComplexRoots> {
    check_polynomial_in_ring(ring, polynomial, context)?;

    if polynomial.is_zero() {
        return Err(zero_polynomial_error());
    }

    if polynomial.degree() == Some(0) {
        context.charge(1)?;
        let empty = ComplexRoots {
            variable: Box::from(ring.variable()),
            roots: Vec::new(),
            completeness: Completeness::Complete,
        };
        empty.check(context)?;
        return Ok(empty);
    }

    let entries = isolate_complex_entries(ring, polynomial, true, context)?;
    let roots = entries
        .into_iter()
        .map(|(value, multiplicity)| ComplexRoot {
            value,
            multiplicity,
        })
        .collect();

    let result = ComplexRoots {
        variable: Box::from(ring.variable()),
        roots,
        completeness: Completeness::Complete,
    };
    result.check(context)?;
    Ok(result)
}

/// Isolates all distinct complex roots of a monic irreducible polynomial
/// `minpoly` ($\deg \ge 2$) in exact `(Re, Im)` ascending order, assigning
/// each non-real root its canonical 0-based all-root index and mirrored
/// lower-half-plane rectangle.
pub(super) fn isolate_irreducible_complex_roots(
    ring: &PolynomialRing<Rationals>,
    minpoly: &Polynomial<Rationals>,
    context: &mut Context,
) -> Result<Vec<ComplexAlgebraic>> {
    let Some(deg_u64) = minpoly.degree() else {
        return Err(internal("irreducible factor has no degree"));
    };
    let deg = usize::try_from(deg_u64).map_err(|_| internal("factor degree exceeds usize"))?;
    if deg < 2 {
        return Err(internal(
            "isolate_irreducible_complex_roots requires degree >= 2",
        ));
    }

    // 1. Isolate real roots of minpoly.
    let real_isolated = isolate_real_roots(ring, minpoly, context)?;
    let real_count = real_isolated.roots().len();
    if real_count > deg || !(deg - real_count).is_multiple_of(2) {
        return Err(internal(
            "irreducible polynomial has invalid parity of non-real roots",
        ));
    }
    let uhp_count = (deg - real_count) / 2;

    // Build canonical RealAlgebraic values for each real root of minpoly.
    let mut all_roots: Vec<ComplexAlgebraic> = Vec::with_capacity(deg);
    for (real_idx, rr) in real_isolated.roots().iter().enumerate() {
        context.charge(1)?;
        let real_alg = if let Some(q) = rr.rational() {
            RealAlgebraic::from_rational(q, context)?
        } else {
            let (l, u) = rr.interval();
            RealAlgebraic::from_repr(RealAlgebraicRepr::Irrational {
                minpoly: minpoly.clone(),
                index: real_idx,
                interval: (l.clone(), u.clone()),
            })
        };
        all_roots.push(ComplexAlgebraic::from_repr(ComplexAlgebraicRepr::Real(
            real_alg,
        )));
    }

    // 2. Isolate upper-half-plane non-real roots and create mirrored lower conjugates.
    let uhp_rects = isolate_irreducible_upper_half_plane(minpoly, uhp_count, context)?;
    for upper_rect in uhp_rects {
        context.charge(1)?;
        let lower_rect = upper_rect.mirror_conjugate(context)?;
        all_roots.push(ComplexAlgebraic::from_repr(ComplexAlgebraicRepr::NonReal {
            minpoly: minpoly.clone(),
            index: 0,
            rect: lower_rect,
        }));
        all_roots.push(ComplexAlgebraic::from_repr(ComplexAlgebraicRepr::NonReal {
            minpoly: minpoly.clone(),
            index: 0,
            rect: upper_rect,
        }));
    }

    // 3. Sort all `deg` roots strictly ascending in (Re, Im) order.
    sort_complex_values(&mut all_roots, context)?;

    // 4. Assign exact canonical 0-based all-root indices to NonReal entries.
    let mut k = 0_usize;
    while k < all_roots.len() {
        if let ComplexAlgebraicRepr::NonReal { index, .. } = &mut all_roots[k].repr {
            *index = k;
        }
        k += 1;
    }

    Ok(all_roots)
}

/// Factors `polynomial` over $\mathbb{Q}$, isolates every irreducible factor's
/// complex roots, optionally separates cross-factor isolating regions so every
/// pair in the returned list is strictly disjoint, and sorts all entries in
/// strictly ascending `(Re, Im)` order.
fn isolate_complex_entries(
    ring: &PolynomialRing<Rationals>,
    polynomial: &Polynomial<Rationals>,
    separate_cross_factor: bool,
    context: &mut Context,
) -> Result<Vec<(ComplexAlgebraic, u64)>> {
    let factorization = match factor_univariate(ring, polynomial, context)? {
        Settled::Value(fac) => fac,
        Settled::State(_) => {
            return Err(internal(
                "univariate factorization did not settle during complex root isolation",
            ));
        }
    };

    let mut factors = Vec::with_capacity(factorization.factors().len());
    for entry in factorization.factors() {
        factors.push((entry.factor(), entry.multiplicity()));
    }
    isolate_factor_entries(ring, &factors, separate_cross_factor, context)
}

/// The entries of [`isolate_complex_entries`] for the product of `factors`, the
/// different monic irreducible factors of a polynomial in canonical order, each
/// with its multiplicity.
pub(super) fn isolate_factor_entries(
    ring: &PolynomialRing<Rationals>,
    factors: &[(&Polynomial<Rationals>, u64)],
    separate_cross_factor: bool,
    context: &mut Context,
) -> Result<Vec<(ComplexAlgebraic, u64)>> {
    let mut entries: Vec<(ComplexAlgebraic, u64)> = Vec::new();

    for &(factor, mult) in factors {
        context.charge(1)?;
        match factor.degree() {
            Some(1) => {
                let r = linear_root(factor, context)?;
                let alg = ComplexAlgebraic::from_rational(&r, context)?;
                entries.push((alg, mult));
            }
            Some(deg) if deg >= 2 => {
                let factor_roots = isolate_irreducible_complex_roots(ring, factor, context)?;
                for root in factor_roots {
                    entries.push((root, mult));
                }
            }
            _ => return Err(internal("irreducible factor has degree < 1")),
        }
    }

    // Separate cross-factor isolating regions when building ComplexRoots so
    // every returned pair has strictly disjoint rectangles / intervals, while
    // preserving exact conjugate mirroring between upper and lower half-planes.
    if separate_cross_factor && factors.len() > 1 {
        separate_cross_factor_entries(&mut entries, context)?;
    }

    // Insertion sort all entries in strictly ascending (Re, Im) order.
    let mut i = 1_usize;
    while i < entries.len() {
        let mut j = i;
        while j > 0 {
            let ord = compare_complex_order(
                entries[j - 1].0.order_target(),
                entries[j].0.order_target(),
                context,
            )?;
            if ord == Ordering::Less {
                break;
            }
            if ord == Ordering::Equal {
                return Err(internal("duplicate distinct complex roots after factoring"));
            }
            entries.swap(j - 1, j);
            j -= 1;
        }
        i += 1;
    }

    Ok(entries)
}

/// Strictly separates isolating intervals of distinct irrational real roots and
/// isolating rectangles of distinct upper-half-plane non-real roots across
/// distinct irreducible factors, then re-mirrors lower-half-plane rectangles
/// from their upper-half-plane conjugates.
fn separate_cross_factor_entries(
    entries: &mut [(ComplexAlgebraic, u64)],
    context: &mut Context,
) -> Result<()> {
    // 1. Separate distinct irrational real roots from each other and from rationals.
    let mut i = 0_usize;
    while i < entries.len() {
        let mut j = i + 1;
        while j < entries.len() {
            let (left, right) = entries.split_at_mut(j);
            match (&mut left[i].0.repr, &mut right[0].0.repr) {
                (ComplexAlgebraicRepr::Real(ra), ComplexAlgebraicRepr::Real(rb)) => {
                    separate_two_real_algebraics(ra, rb, context)?;
                }
                (
                    ComplexAlgebraicRepr::NonReal {
                        minpoly: ma,
                        rect: ra,
                        ..
                    },
                    ComplexAlgebraicRepr::NonReal {
                        minpoly: mb,
                        rect: rb,
                        ..
                    },
                ) if ra.im_lo.is_positive()
                    && rb.im_lo.is_positive()
                    && !same_polynomial_terms(ma, mb, context)? =>
                {
                    let prim_a = to_primitive_integer_poly(ma, context)?;
                    let prim_b = to_primitive_integer_poly(mb, context)?;
                    separate_two_nonreal_rects(&prim_a, ra, &prim_b, rb, context)?;
                }
                _ => {}
            }
            j += 1;
        }
        i += 1;
    }

    // 2. Re-mirror every lower-half-plane rectangle from its conjugate in the
    //    upper half-plane so lower-half-plane boxes stay exact mirrors and
    //    strictly pairwise disjoint.
    let mut upper_mirrors: Vec<(Polynomial<Rationals>, ComplexRect, ComplexRect)> = Vec::new();
    for (alg, _) in entries.iter() {
        if let ComplexAlgebraicRepr::NonReal { minpoly, rect, .. } = &alg.repr
            && rect.im_lo.is_positive()
        {
            let mirror = rect.mirror_conjugate(context)?;
            upper_mirrors.push((minpoly.clone(), rect.clone(), mirror));
        }
    }

    for (alg, _) in entries.iter_mut() {
        if let ComplexAlgebraicRepr::NonReal { minpoly, rect, .. } = &mut alg.repr
            && rect.im_hi.is_negative()
        {
            for (um, _, mirror) in &upper_mirrors {
                if same_polynomial_terms(minpoly, um, context)?
                    && isolate::rects_open_overlap(rect, mirror, context)?
                {
                    *rect = mirror.clone();
                    break;
                }
            }
        }
    }

    Ok(())
}

/// Strictly separates two distinct [`RealAlgebraic`] isolating intervals in place.
fn separate_two_real_algebraics(
    a: &mut RealAlgebraic,
    b: &mut RealAlgebraic,
    context: &mut Context,
) -> Result<()> {
    match (&mut a.repr, &mut b.repr) {
        (RealAlgebraicRepr::Rational(_), RealAlgebraicRepr::Rational(_)) => Ok(()),
        (
            RealAlgebraicRepr::Rational(q),
            RealAlgebraicRepr::Irrational {
                minpoly,
                interval: (l, u),
                ..
            },
        )
        | (
            RealAlgebraicRepr::Irrational {
                minpoly,
                interval: (l, u),
                ..
            },
            RealAlgebraicRepr::Rational(q),
        ) => {
            let mut left_sign: Option<Ordering> = None;
            while q.compare(l, context)? != Ordering::Less
                && q.compare(u, context)? != Ordering::Greater
            {
                left_sign = Some(bisect_irreducible(minpoly, l, u, left_sign, context)?);
            }
            Ok(())
        }
        (
            RealAlgebraicRepr::Irrational {
                minpoly: ma,
                interval: (la, ua),
                ..
            },
            RealAlgebraicRepr::Irrational {
                minpoly: mb,
                interval: (lb, ub),
                ..
            },
        ) => {
            let mut a_left: Option<Ordering> = None;
            let mut b_left: Option<Ordering> = None;
            while ua.compare(lb, context)? != Ordering::Less
                && ub.compare(la, context)? != Ordering::Less
            {
                a_left = Some(bisect_irreducible(ma, la, ua, a_left, context)?);
                b_left = Some(bisect_irreducible(mb, lb, ub, b_left, context)?);
            }
            Ok(())
        }
    }
}

fn sort_complex_values(values: &mut [ComplexAlgebraic], context: &mut Context) -> Result<()> {
    let mut i = 1_usize;
    while i < values.len() {
        let mut j = i;
        while j > 0 {
            let ord = compare_complex_order(
                values[j - 1].order_target(),
                values[j].order_target(),
                context,
            )?;
            if ord == Ordering::Less {
                break;
            }
            if ord == Ordering::Equal {
                return Err(internal("duplicate distinct complex roots during sort"));
            }
            values.swap(j - 1, j);
            j -= 1;
        }
        i += 1;
    }
    Ok(())
}

/// Test-only inspection helpers verifying representation and projection call
/// isolation.
#[cfg(test)]
pub(crate) mod test_support {
    use crate::coefficient::Rationals;
    use crate::number::Integer;
    use crate::polynomial::Polynomial;
    use crate::{Context, Result};

    use super::order::{delta_re_bit_threshold, eighth_power_bits};
    use super::projection;
    use super::{ComplexAlgebraic, ComplexAlgebraicRepr, to_primitive_integer_poly};

    /// The bits below which the real parts of a root of `left`, which is real or
    /// not as `left_is_real` says, and of a nonreal root of `right` are equal.
    pub(crate) fn equal_real_part_bits(
        left: &Polynomial<Rationals>,
        right: &Polynomial<Rationals>,
        left_is_real: bool,
        context: &mut Context,
    ) -> Result<u64> {
        let left = to_primitive_integer_poly(left, context)?;
        let right = to_primitive_integer_poly(right, context)?;
        delta_re_bit_threshold(&left, &right, left_is_real, context)
    }

    /// The work that the bound on the eighth power of `base` charges.
    pub(crate) fn eighth_power_work(base: &Integer, context: &mut Context) -> Result<u64> {
        let before = context.work_used();
        eighth_power_bits(base, context)?;
        Ok(context.work_used() - before)
    }

    pub(crate) fn is_nonreal_single_minpoly_repr(value: &ComplexAlgebraic) -> bool {
        matches!(value.repr, ComplexAlgebraicRepr::NonReal { .. })
    }

    pub(crate) fn is_real_repr(value: &ComplexAlgebraic) -> bool {
        matches!(value.repr, ComplexAlgebraicRepr::Real(_))
    }

    pub(crate) fn reset_projection_call_count() {
        projection::reset_projection_call_count();
    }

    pub(crate) fn projection_call_count() -> u64 {
        projection::projection_call_count()
    }
}
