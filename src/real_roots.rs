//! Exact real root isolation, counting, refinement, comparison, and real
//! algebraic number arithmetic over $\mathbb{Q}$.
//!
//! Real roots are isolated on the monic square-free components produced by
//! [`yun_squarefree`](crate::algebra::yun_squarefree) using primitive integer
//! Sturm remainder sequences and iterative Cauchy-bound bisection. Rational
//! roots from degree-1 square-free components and exact dyadic midpoint hits
//! are normalized to exact point intervals $[r, r]$ with no defining
//! polynomial; all remaining roots are represented by strict open intervals
//! $(l, u)$ together with a monic square-free defining polynomial of degree
//! at least $2$.
//!
//! All algorithms are iterative, pre-check integer bit growth before creating
//! larger integers, charge work and check storage deterministically, and
//! preserve receiver values and retained context storage on failure or
//! cancellation.
//!
//! The rules of this module are stated in the component contract,
//! `docs/components/real-roots/contract.md`.

mod algebraic;
mod comparison;
mod complex;
mod identity;
mod number_field;
mod sign;
mod sturm;
#[cfg(test)]
mod tests;

pub use algebraic::RealAlgebraic;
pub use algebraic::eval::{
    evaluate_algebraic_term, evaluate_polynomial, evaluate_rational_function,
};
pub(crate) use comparison::same_polynomial_terms;
pub use complex::eval::{
    evaluate_complex_polynomial, evaluate_complex_rational_function, evaluate_complex_term,
};
pub use complex::{ComplexAlgebraic, ComplexRoot, ComplexRoots, isolate_complex_roots};
pub(crate) use identity::{RootIdentity, decoded_number_field};
pub(crate) use number_field::number_field_text;
pub use number_field::{
    FieldElement, evaluate_field_element, format_number_field, number_field_embedding,
    number_field_from_embedding, number_field_from_polynomial, resolve_number_field_embedding,
};

use std::boxed::Box;
use std::cmp::Ordering;
use std::fmt::Write as _;

use crate::algebra::yun_squarefree;
use crate::coefficient::Rationals;
use crate::context::{Storage, StorageCost};
use crate::number::Rational;
use crate::polynomial::{Polynomial, PolynomialRing};
use crate::term::Term;
use crate::{Completeness, Context, Error, FaultKind, LimitField, LimitScope, Result};

use sign::evaluate_rational_poly_sign;
use sturm::{
    IsolatedComponentRoot, Sturm, bit_length, internal, linear_root, midpoint,
    polynomial_storage_no_var,
};

/// Maximum polynomial degree supported by `Polynomial`: `i64::MAX`.
const DEGREE_WIDTH: u64 = i64::MAX as u64;

/// Finite counts of real roots, distinguishing distinct roots from roots
/// counted with multiplicity.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RootCount {
    distinct: usize,
    with_multiplicity: usize,
}

impl RootCount {
    /// Number of distinct real roots.
    #[must_use]
    pub const fn distinct(&self) -> usize {
        self.distinct
    }

    /// Total number of real roots counted with multiplicity.
    #[must_use]
    pub const fn with_multiplicity(&self) -> usize {
        self.with_multiplicity
    }

    /// Logical storage cost of this count record.
    #[must_use]
    pub(crate) fn storage(&self) -> Storage {
        let bytes = bit_length(self.distinct as u64)
            .saturating_add(bit_length(self.with_multiplicity as u64))
            .saturating_add(8);
        Storage::new(1, bytes)
    }

    /// Formats the count as a single printable ASCII line
    /// `"distinct: <N>; with multiplicity: <M>"`, charging every byte to
    /// `context` via [`Context::charge_output`] before constructing the output.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit` when `max_output_bytes` or `max_work` is
    /// exceeded, and `Cancelled` or `DeadlineExceeded` on request
    /// interruption, returning no partial output.
    pub fn format_display(&self, context: &mut Context) -> Result<String> {
        const DISTINCT: &str = "distinct: ";
        const WITH_MULTIPLICITY: &str = "; with multiplicity: ";
        let distinct_len = decimal_digits(self.distinct as u64);
        let mult_len = decimal_digits(self.with_multiplicity as u64);
        let mut out = String::new();
        context.charge_output(DISTINCT.len() as u64)?;
        out.push_str(DISTINCT);
        context.charge_output(distinct_len)?;
        let _ = write!(out, "{}", self.distinct);
        context.charge_output(WITH_MULTIPLICITY.len() as u64)?;
        out.push_str(WITH_MULTIPLICITY);
        context.charge_output(mult_len)?;
        let _ = write!(out, "{}", self.with_multiplicity);
        Ok(out)
    }
}

/// An isolated real root: either an exact rational point $[r, r]$ or a
/// strict open isolating interval $(l, u)$ containing a unique root of a monic
/// square-free defining polynomial of degree at least $2$, with its positive
/// multiplicity.
///
/// `RealRoot` does not implement `PartialEq` or `Eq` because mathematical
/// equality across different interval widths or defining polynomials requires
/// charged computation; use [`RealRoot::compare`] instead.
#[derive(Clone, Debug)]
pub struct RealRoot {
    polynomial: Option<Polynomial<Rationals>>,
    lower: Rational,
    upper: Rational,
    multiplicity: u64,
}

impl RealRoot {
    /// The exact rational value when this root is represented as a point
    /// interval `[r, r]`, or `None` for an open-interval root.
    #[must_use]
    pub const fn rational(&self) -> Option<&Rational> {
        if self.polynomial.is_none() {
            Some(&self.lower)
        } else {
            None
        }
    }

    /// The monic square-free defining polynomial of degree at least `2` for
    /// an open-interval root, or `None` for an exact rational point root.
    #[must_use]
    pub const fn defining_polynomial(&self) -> Option<&Polynomial<Rationals>> {
        self.polynomial.as_ref()
    }

    /// Isolating endpoints `(lower, upper)`.
    ///
    /// Equal `[r, r]` for an exact rational root, and strictly ordered
    /// `(lower < upper)` for an open-interval root whose endpoints are not
    /// roots of the defining polynomial.
    #[must_use]
    pub const fn interval(&self) -> (&Rational, &Rational) {
        (&self.lower, &self.upper)
    }

    /// Positive multiplicity of this root in the source polynomial.
    #[must_use]
    pub const fn multiplicity(&self) -> u64 {
        self.multiplicity
    }

    /// Logical storage cost of this root certificate.
    #[must_use]
    pub(crate) fn storage(&self) -> Storage {
        let mut total = Storage::new(1, bit_length(self.multiplicity).saturating_add(4))
            .saturating_add(self.lower.storage())
            .saturating_add(self.upper.storage());
        if let Some(poly) = &self.polynomial {
            total = total.saturating_add(polynomial_storage_no_var(poly));
        }
        total
    }

    /// Returns a refined copy of this root whose isolating interval satisfies
    /// `upper - lower <= max_width`.
    ///
    /// Exact rational point roots stay `[r, r]`. Open-interval roots whose width
    /// already satisfies `upper - lower <= max_width` pass without shrinking.
    /// If a bisection midpoint lands directly on a root of the defining
    /// polynomial, the returned root is promoted to an exact rational point
    /// `[mid, mid]`.
    ///
    /// # Errors
    ///
    /// Returns `Fault(InvalidInterval)` when `max_width <= 0`, `ResourceLimit`
    /// when limits are exceeded, `Cancelled` or `DeadlineExceeded` on request
    /// interruption, and `Fault(Internal)` if an internal invariant fails.
    pub fn refine(&self, max_width: &Rational, context: &mut Context) -> Result<Self> {
        self.check(context)?;
        check_positive_width(max_width, context)?;
        self.refine_checked(max_width, context)
    }

    fn refine_checked(&self, max_width: &Rational, context: &mut Context) -> Result<Self> {
        let mut result = self.clone();
        let mut left_sign: Option<Ordering> = None;
        while result.polynomial.is_some() {
            let width = result.upper.subtract(&result.lower, context)?;
            if width.compare(max_width, context)? != Ordering::Greater {
                break;
            }
            left_sign = Some(result.bisect_with_left_sign(left_sign, context)?);
        }
        result.check(context)?;
        Ok(result)
    }

    /// Performs one bisection step on an open-interval root, optionally reusing
    /// the cached sign of `self.lower`, and promoting exact midpoint hits to
    /// `[mid, mid]`.
    pub(super) fn bisect_with_left_sign(
        &mut self,
        known_left: Option<Ordering>,
        context: &mut Context,
    ) -> Result<Ordering> {
        context.charge(1)?;
        let Some(poly) = self.polynomial.clone() else {
            return Ok(Ordering::Equal);
        };
        let mid = midpoint(&self.lower, &self.upper, context)?;
        let left = match known_left {
            Some(sign) => sign,
            None => evaluate_rational_poly_sign(&poly, &self.lower, context)?,
        };
        if left == Ordering::Equal {
            return Err(internal("open root interval endpoint is a root"));
        }
        let mid_sign = evaluate_rational_poly_sign(&poly, &mid, context)?;
        if mid_sign == Ordering::Equal {
            self.polynomial = None;
            self.lower = mid.clone();
            self.upper = mid;
            return Ok(Ordering::Equal);
        }
        if left == mid_sign {
            self.lower = mid;
        } else {
            self.upper = mid;
        }
        Ok(left)
    }

    /// Re-validates this root's invariants and resource limits against `context`.
    pub(super) fn check(&self, context: &mut Context) -> Result<()> {
        check_rational_bits(&self.lower, context)?;
        check_rational_bits(&self.upper, context)?;
        if self.multiplicity == 0 {
            return Err(internal("real root multiplicity must be positive"));
        }
        if let Some(poly) = &self.polynomial {
            let Some(deg) = poly.degree() else {
                return Err(internal("open root has zero defining polynomial"));
            };
            if deg < 2 {
                return Err(internal("open root defining polynomial has degree < 2"));
            }
            context.check_width_at(LimitField::Exponent, DEGREE_WIDTH, Some(deg), None)?;
            check_poly_coeff_bits(poly, context)?;
            if self.lower.compare(&self.upper, context)? != Ordering::Less {
                return Err(internal(
                    "open root interval does not satisfy lower < upper",
                ));
            }
        } else if self.lower != self.upper {
            return Err(internal("rational root interval endpoints differ"));
        }
        let mut nodes = Some(1_u64);
        let mut bytes = Some(bit_length(self.multiplicity).saturating_add(4));
        for part in [
            Some(self.lower.storage()),
            Some(self.upper.storage()),
            self.polynomial.as_ref().map(polynomial_storage_no_var),
        ]
        .into_iter()
        .flatten()
        {
            nodes = nodes.and_then(|n| n.checked_add(part.nodes));
            bytes = bytes.and_then(|b| b.checked_add(part.bytes));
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

/// Complete list of distinct isolated real roots of a univariate polynomial
/// over $\mathbb{Q}[x]$, sorted in strictly increasing mathematical order with
/// pairwise strictly disjoint isolating intervals (`upper[i] < lower[i+1]`).
///
/// `RealRoots` does not implement `PartialEq` or `Eq`; compare individual
/// roots with [`RealRoot::compare`].
#[derive(Clone, Debug)]
pub struct RealRoots {
    variable: Box<str>,
    roots: Vec<RealRoot>,
    completeness: Completeness,
}

impl RealRoots {
    /// The variable name of the polynomial ring in which the roots were isolated.
    #[must_use]
    pub fn variable(&self) -> &str {
        &self.variable
    }

    /// Isolated distinct roots in strictly increasing order with strictly
    /// pairwise disjoint intervals.
    #[must_use]
    pub fn roots(&self) -> &[RealRoot] {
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

    /// Logical storage cost of this root list.
    #[must_use]
    pub fn storage(&self) -> Storage {
        let mut total = Storage::new(1, self.variable.len() as u64);
        for root in &self.roots {
            total = total.saturating_add(root.storage());
        }
        total
    }

    /// Refines every root interval to at most `max_width`, preserving variable,
    /// ascending order, pairwise disjointness, multiplicities, and completeness.
    ///
    /// # Errors
    ///
    /// Returns `Fault(InvalidInterval)` when `max_width <= 0`, `ResourceLimit`
    /// when limits are exceeded, `Cancelled` or `DeadlineExceeded` on request
    /// interruption, and `Fault(Internal)` if an internal invariant fails.
    pub fn refine(&self, max_width: &Rational, context: &mut Context) -> Result<Self> {
        self.check(context)?;
        check_positive_width(max_width, context)?;

        let mut refined_roots = Vec::with_capacity(self.roots.len());
        for root in &self.roots {
            refined_roots.push(root.refine_checked(max_width, context)?);
        }

        let result = Self {
            variable: self.variable.clone(),
            roots: refined_roots,
            completeness: self.completeness,
        };
        result.check(context)?;
        Ok(result)
    }

    /// The canonical number of the root `index`, counted from 0 in ascending
    /// order. Its defining polynomial is factored in `ring`, a ring of
    /// polynomials over $\mathbb{Q}$ in any one variable.
    ///
    /// # Errors
    ///
    /// `Fault(OutsideDomain)` when the list has no such root, and otherwise as
    /// [`refine`](RealRoots::refine).
    pub(crate) fn number(
        &self,
        ring: &PolynomialRing<Rationals>,
        index: u64,
        context: &mut Context,
    ) -> Result<RealAlgebraic> {
        let mark = context.mark();
        let result = self.number_inner(ring, index, context);
        context.restore(mark);
        result
    }

    fn number_inner(
        &self,
        ring: &PolynomialRing<Rationals>,
        index: u64,
        context: &mut Context,
    ) -> Result<RealAlgebraic> {
        let position = usize::try_from(index).ok();
        let Some(chosen) = position.and_then(|position| self.roots.get(position)) else {
            return Err(Error::new(
                FaultKind::OutsideDomain,
                None,
                "real root index is out of range for the polynomial",
            ));
        };
        if let Some(q) = chosen.rational() {
            return RealAlgebraic::from_rational(q, context);
        }
        let Some(def_poly) = chosen.defining_polynomial() else {
            return Err(internal(
                "open isolated root is missing defining polynomial",
            ));
        };
        let (lower, upper) = chosen.interval();
        algebraic::canonicalize_from_poly_and_interval(ring, def_poly, lower, upper, context)
    }

    /// Formats the isolated root list as a single-line printable ASCII string
    /// in [`variable`](RealRoots::variable):
    ///
    /// - `"[]"` when the list is empty;
    /// - otherwise `entry; entry; ...`, where each exact rational root `[r, r]`
    ///   is formatted as `<rational>; multiplicity: <N>` and each open-interval
    ///   root `(l, u)` with defining polynomial `p` is formatted as
    ///   `root(<poly>, (<lower>, <upper>)); multiplicity: <N>`.
    ///
    /// Every output byte is charged to `context` via
    /// [`Context::charge_output`], so exceeding `max_output_bytes` or
    /// `max_work`, or hitting cancellation or a deadline, fails with no partial
    /// output.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit` when `max_output_bytes`, `max_work`,
    /// `max_integer_bits`, `max_exponent`, `max_nodes`, `max_storage_bytes`, or
    /// `max_depth` is exceeded, and `Cancelled` or `DeadlineExceeded` on
    /// request interruption, returning no partial output.
    pub fn format_display(&self, context: &mut Context) -> Result<String> {
        const ENTRY_SEP: &str = "; ";
        const MULT_PREFIX: &str = "; multiplicity: ";
        const ROOT_PREFIX: &str = "root(";
        const POLY_SEP: &str = ", (";
        const ENDPOINT_SEP: &str = ", ";
        const ROOT_SUFFIX: &str = ")); multiplicity: ";

        if self.roots.is_empty() {
            context.charge_output(2)?;
            return Ok(String::from("[]"));
        }

        let mut out = String::new();
        let mut ring: Option<PolynomialRing<Rationals>> = None;
        let mut index = 0;
        while index < self.roots.len() {
            if index > 0 {
                context.charge_output(ENTRY_SEP.len() as u64)?;
                out.push_str(ENTRY_SEP);
            }
            let root = &self.roots[index];
            match root.defining_polynomial() {
                None => {
                    let r_term = Term::number(root.lower.clone(), context)?;
                    let r_text = r_term.display(context)?;
                    out.push_str(&r_text);
                    context.charge_output(MULT_PREFIX.len() as u64)?;
                    out.push_str(MULT_PREFIX);
                }
                Some(poly) => {
                    context.charge_output(ROOT_PREFIX.len() as u64)?;
                    out.push_str(ROOT_PREFIX);
                    let active_ring = match &ring {
                        Some(existing) => existing,
                        None => {
                            let built = PolynomialRing::new(Rationals, &self.variable, context)?;
                            ring.insert(built)
                        }
                    };
                    let poly_term = active_ring.to_term(poly, context)?;
                    let poly_text = poly_term.display(context)?;
                    out.push_str(&poly_text);
                    context.charge_output(POLY_SEP.len() as u64)?;
                    out.push_str(POLY_SEP);
                    let lower_term = Term::number(root.lower.clone(), context)?;
                    let lower_text = lower_term.display(context)?;
                    out.push_str(&lower_text);
                    context.charge_output(ENDPOINT_SEP.len() as u64)?;
                    out.push_str(ENDPOINT_SEP);
                    let upper_term = Term::number(root.upper.clone(), context)?;
                    let upper_text = upper_term.display(context)?;
                    out.push_str(&upper_text);
                    context.charge_output(ROOT_SUFFIX.len() as u64)?;
                    out.push_str(ROOT_SUFFIX);
                }
            }
            let mult_len = decimal_digits(root.multiplicity);
            context.charge_output(mult_len)?;
            let _ = write!(out, "{}", root.multiplicity);
            index += 1;
        }
        Ok(out)
    }

    fn check(&self, context: &mut Context) -> Result<()> {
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

/// Isolates all real roots of `polynomial` in `ring` ($\mathbb{Q}[x]$).
///
/// Decomposes `polynomial` into monic square-free components via
/// [`yun_squarefree`], isolates linear factors directly as exact rationals and
/// higher-degree components by primitive integer Sturm bisection with midpoint
/// deflation, and orders and separates all isolating intervals so they are
/// strictly ascending and pairwise disjoint (`upper[i] < lower[i+1]`).
///
/// # Errors
///
/// Returns `Fault(OutsideDomain)` when `polynomial` is zero, `ResourceLimit`
/// when limits are exceeded, `Cancelled` or `DeadlineExceeded` on request
/// interruption, and `Fault(Internal)` if an internal invariant fails.
pub fn isolate_real_roots(
    ring: &PolynomialRing<Rationals>,
    polynomial: &Polynomial<Rationals>,
    context: &mut Context,
) -> Result<RealRoots> {
    check_polynomial_in_ring(ring, polynomial, context)?;

    if polynomial.is_zero() {
        return Err(zero_polynomial_error());
    }

    if polynomial.degree() == Some(0) {
        context.charge(1)?;
        let empty = RealRoots {
            variable: Box::from(ring.variable()),
            roots: Vec::new(),
            completeness: Completeness::Complete,
        };
        empty.check(context)?;
        return Ok(empty);
    }

    let decomp = yun_squarefree(ring, polynomial, context)?;
    let mut roots = Vec::new();

    for entry in decomp.factors() {
        let factor = entry.factor();
        let multiplicity = entry.multiplicity();
        match factor.degree() {
            Some(1) => {
                context.charge(1)?;
                let r = linear_root(factor, context)?;
                roots.push(RealRoot {
                    polynomial: None,
                    lower: r.clone(),
                    upper: r,
                    multiplicity,
                });
            }
            Some(deg) if deg >= 2 => {
                let sturm = Sturm::new(factor, context)?;
                let component_roots = sturm.isolate(ring, factor, context)?;
                for iso in component_roots {
                    context.charge(1)?;
                    match iso {
                        IsolatedComponentRoot::Rational(r) => {
                            roots.push(RealRoot {
                                polynomial: None,
                                lower: r.clone(),
                                upper: r,
                                multiplicity,
                            });
                        }
                        IsolatedComponentRoot::Algebraic {
                            polynomial: def_poly,
                            lower,
                            upper,
                        } => {
                            roots.push(RealRoot {
                                polynomial: Some(def_poly),
                                lower,
                                upper,
                                multiplicity,
                            });
                        }
                    }
                }
            }
            _ => return Err(internal("square-free factor has degree < 1")),
        }
    }

    // Insertion sort orders roots mathematically and narrows overlapping hulls
    // until all pairs are strictly disjoint.
    let mut i = 1_usize;
    while i < roots.len() {
        let mut j = i;
        while j > 0 {
            let (left, right) = roots.split_at_mut(j);
            if comparison::separate_pair(&mut left[j - 1], &mut right[0], context)?
                == Ordering::Less
            {
                break;
            }
            roots.swap(j - 1, j);
            j -= 1;
        }
        i += 1;
    }

    // Verify strict pairwise disjointness and ascending order.
    let mut k = 1_usize;
    while k < roots.len() {
        if roots[k - 1].upper.compare(&roots[k].lower, context)? != Ordering::Less {
            return Err(internal(
                "isolated root intervals are not strictly disjoint",
            ));
        }
        k += 1;
    }

    let result = RealRoots {
        variable: Box::from(ring.variable()),
        roots,
        completeness: Completeness::Complete,
    };
    result.check(context)?;
    Ok(result)
}

/// Counts distinct and multiplicity-weighted real roots of `polynomial` in
/// the closed interval `[lower, upper]`, where `None` stands for $-\infty$ on
/// `lower` or $+\infty$ on `upper`.
///
/// Equal endpoints `[a, a]` count the root at `a` if `polynomial(a) == 0`.
///
/// # Errors
///
/// Returns `Fault(InvalidInterval)` when both bounds are given and
/// `lower > upper`, `Fault(OutsideDomain)` when `polynomial` is zero (even on
/// a point interval `[a, a]`), `ResourceLimit` when limits are exceeded,
/// `Cancelled` or `DeadlineExceeded` on request interruption, and
/// `Fault(Internal)` if an internal invariant fails.
pub fn count_real_roots(
    polynomial: &Polynomial<Rationals>,
    lower: Option<&Rational>,
    upper: Option<&Rational>,
    context: &mut Context,
) -> Result<RootCount> {
    check_polynomial_without_ring(polynomial, context)?;
    if let Some(l) = lower {
        check_rational_bits(l, context)?;
        context.check_storage(l.storage(), LimitScope::Value)?;
    }
    if let Some(u) = upper {
        check_rational_bits(u, context)?;
        context.check_storage(u.storage(), LimitScope::Value)?;
    }
    if let (Some(l), Some(u)) = (lower, upper)
        && l.compare(u, context)? == Ordering::Greater
    {
        return Err(Error::new(
            FaultKind::InvalidInterval,
            None,
            "lower endpoint exceeds upper endpoint",
        ));
    }

    if polynomial.is_zero() {
        return Err(zero_polynomial_error());
    }

    if polynomial.degree() == Some(0) {
        context.charge(1)?;
        let count = RootCount {
            distinct: 0,
            with_multiplicity: 0,
        };
        context.check_storage(count.storage(), LimitScope::Value)?;
        return Ok(count);
    }

    let ring = PolynomialRing::new(Rationals, "x", context)?;
    let decomp = yun_squarefree(&ring, polynomial, context)?;
    let mut distinct = 0_usize;
    let mut with_multiplicity = 0_usize;

    for entry in decomp.factors() {
        let sturm = Sturm::new(entry.factor(), context)?;
        let factor_count = sturm.closed_count(lower, upper, context)?;
        distinct = distinct
            .checked_add(factor_count)
            .ok_or_else(|| internal("distinct root count overflow"))?;
        let mult_usize = usize::try_from(entry.multiplicity())
            .map_err(|_| internal("multiplicity exceeds usize"))?;
        let weighted = factor_count
            .checked_mul(mult_usize)
            .ok_or_else(|| internal("multiplicity-weighted root count overflow"))?;
        with_multiplicity = with_multiplicity
            .checked_add(weighted)
            .ok_or_else(|| internal("total root count overflow"))?;
    }

    let count = RootCount {
        distinct,
        with_multiplicity,
    };
    context.check_storage(count.storage(), LimitScope::Value)?;
    Ok(count)
}

fn zero_polynomial_error() -> Error {
    Error::new(
        FaultKind::OutsideDomain,
        None,
        "zero polynomial has infinitely many roots",
    )
}

fn check_rational_bits(value: &Rational, context: &Context) -> Result<()> {
    let bits = value.numerator().bits().max(value.denominator().bits());
    context.check(LimitField::IntegerBits, bits)
}

fn check_positive_width(width: &Rational, context: &mut Context) -> Result<()> {
    check_rational_bits(width, context)?;
    context.check_storage(width.storage(), LimitScope::Value)?;
    context.charge(1)?;
    if !width.is_positive() {
        return Err(Error::new(
            FaultKind::InvalidInterval,
            None,
            "maximum root interval width must be positive",
        ));
    }
    Ok(())
}

fn check_poly_coeff_bits(polynomial: &Polynomial<Rationals>, context: &Context) -> Result<()> {
    for coeff in polynomial.coefficients() {
        check_rational_bits(coeff, context)?;
    }
    Ok(())
}

fn check_polynomial_in_ring(
    ring: &PolynomialRing<Rationals>,
    polynomial: &Polynomial<Rationals>,
    context: &Context,
) -> Result<()> {
    if let Some(degree) = polynomial.degree() {
        context.check_width_at(LimitField::Exponent, DEGREE_WIDTH, Some(degree), None)?;
    }
    check_poly_coeff_bits(polynomial, context)?;
    context.check_storage(ring.storage(polynomial), LimitScope::Value)
}

fn check_polynomial_without_ring(
    polynomial: &Polynomial<Rationals>,
    context: &Context,
) -> Result<()> {
    if let Some(degree) = polynomial.degree() {
        context.check_width_at(LimitField::Exponent, DEGREE_WIDTH, Some(degree), None)?;
    }
    check_poly_coeff_bits(polynomial, context)?;
    context.check_storage(polynomial_storage_no_var(polynomial), LimitScope::Value)
}

/// Number of decimal digits in `value` (at least `1`).
const fn decimal_digits(value: u64) -> u64 {
    let mut rest = value / 10;
    let mut digits = 1;
    while rest > 0 {
        rest /= 10;
        digits += 1;
    }
    digits
}
