//! Mathematical comparison of isolated real roots and strict hull separation.

use std::cmp::Ordering;

use crate::algebra::multimodular_gcd;
use crate::coefficient::Rationals;
use crate::number::Rational;
use crate::polynomial::{Polynomial, PolynomialRing};
use crate::{Context, Result};

use super::RealRoot;
use super::sign::evaluate_rational_poly_sign;
use super::sturm::{Sturm, internal, linear_root};

impl RealRoot {
    /// Embeds a checked rational as an exact point root `[value, value]` with
    /// multiplicity `1`.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit` when `value` exceeds `max_integer_bits` or its
    /// storage exceeds `max_nodes` or `max_storage_bytes`, and `Cancelled` or
    /// `DeadlineExceeded` on request interruption.
    pub fn from_rational(value: &Rational, context: &mut Context) -> Result<Self> {
        super::check_rational_bits(value, context)?;
        context.charge(1)?;
        let root = Self {
            polynomial: None,
            lower: value.clone(),
            upper: value.clone(),
            multiplicity: 1,
        };
        context.check_storage(root.storage(), crate::LimitScope::Value)?;
        Ok(root)
    }

    /// Exact mathematical comparison of two real roots, independent of
    /// multiplicity, polynomial variable name, and isolating interval width.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit`, `Cancelled`, `DeadlineExceeded`, or
    /// `Fault(Internal)` if an internal invariant fails.
    pub fn compare(&self, other: &Self, context: &mut Context) -> Result<Ordering> {
        self.check(context)?;
        other.check(context)?;

        match (self.rational(), other.rational()) {
            (Some(left), Some(right)) => left.compare(right, context),
            (Some(point), None) => compare_rational_to_root(point, other, context),
            (None, Some(point)) => {
                compare_rational_to_root(point, self, context).map(Ordering::reverse)
            }
            (None, None) => compare_open_roots(self, other, context),
        }
    }
}

/// Compares a rational point `point` against an algebraic root `root`.
fn compare_rational_to_root(
    point: &Rational,
    root: &RealRoot,
    context: &mut Context,
) -> Result<Ordering> {
    let Some(poly) = root.defining_polynomial() else {
        return point.compare(&root.lower, context);
    };
    if point.compare(&root.lower, context)? != Ordering::Greater {
        return Ok(Ordering::Less);
    }
    if point.compare(&root.upper, context)? != Ordering::Less {
        return Ok(Ordering::Greater);
    }

    let sign_point = evaluate_rational_poly_sign(poly, point, context)?;
    if sign_point == Ordering::Equal {
        return Ok(Ordering::Equal);
    }
    let sign_left = evaluate_rational_poly_sign(poly, &root.lower, context)?;
    if sign_left == Ordering::Equal {
        return Err(internal("open root interval endpoint is a root"));
    }
    if sign_left != sign_point {
        Ok(Ordering::Greater)
    } else {
        Ok(Ordering::Less)
    }
}

/// Compares two open-interval algebraic roots, detecting equality on
/// overlapping intervals via shared polynomial or GCD Sturm counting, and
/// iteratively bisecting distinct roots until disjoint.
fn compare_open_roots(
    left: &RealRoot,
    right: &RealRoot,
    context: &mut Context,
) -> Result<Ordering> {
    if left.upper.compare(&right.lower, context)? != Ordering::Greater {
        return Ok(Ordering::Less);
    }
    if right.upper.compare(&left.lower, context)? != Ordering::Greater {
        return Ok(Ordering::Greater);
    }

    let (Some(poly_a), Some(poly_b)) = (left.defining_polynomial(), right.defining_polynomial())
    else {
        return Err(internal("missing defining polynomial on open root"));
    };

    let overlap_l = if left.lower.compare(&right.lower, context)? == Ordering::Greater {
        &left.lower
    } else {
        &right.lower
    };
    let overlap_u = if left.upper.compare(&right.upper, context)? == Ordering::Less {
        &left.upper
    } else {
        &right.upper
    };

    if overlap_l.compare(overlap_u, context)? == Ordering::Less
        && share_root_in_overlap(poly_a, poly_b, overlap_l, overlap_u, context)?
    {
        return Ok(Ordering::Equal);
    }

    let mut a = left.clone();
    let mut b = right.clone();
    loop {
        context.charge(1)?;
        if let Some(ra) = a.rational() {
            return compare_rational_to_root(ra, &b, context);
        }
        if let Some(rb) = b.rational() {
            return compare_rational_to_root(rb, &a, context).map(Ordering::reverse);
        }
        if a.upper.compare(&b.lower, context)? != Ordering::Greater {
            return Ok(Ordering::Less);
        }
        if b.upper.compare(&a.lower, context)? != Ordering::Greater {
            return Ok(Ordering::Greater);
        }
        a.bisect_with_left_sign(None, context)?;
        b.bisect_with_left_sign(None, context)?;
    }
}

/// Checks whether two monic square-free polynomials share a root in the open
/// interval `(overlap_l, overlap_u)`.
fn share_root_in_overlap(
    poly_a: &Polynomial<Rationals>,
    poly_b: &Polynomial<Rationals>,
    overlap_l: &Rational,
    overlap_u: &Rational,
    context: &mut Context,
) -> Result<bool> {
    if same_polynomial_terms(poly_a, poly_b, context)? {
        let chain = Sturm::new(poly_a, context)?;
        return Ok(chain.closed_count(Some(overlap_l), Some(overlap_u), context)? == 1);
    }

    let ring = PolynomialRing::new(Rationals, "x", context)?;
    let g = multimodular_gcd(&ring, poly_a, poly_b, context)?;
    match g.degree() {
        None | Some(0) => Ok(false),
        Some(1) => {
            let r = linear_root(&g, context)?;
            Ok(r.compare(overlap_l, context)? == Ordering::Greater
                && r.compare(overlap_u, context)? == Ordering::Less)
        }
        Some(_) => {
            let chain = Sturm::new(&g, context)?;
            Ok(chain.closed_count(Some(overlap_l), Some(overlap_u), context)? == 1)
        }
    }
}

/// Charged structural equality of two polynomials' `(degree, coefficient)` lists.
pub(super) fn same_polynomial_terms(
    left: &Polynomial<Rationals>,
    right: &Polynomial<Rationals>,
    context: &mut Context,
) -> Result<bool> {
    let l_deg = left.degrees();
    let r_deg = right.degrees();
    if l_deg.len() != r_deg.len() {
        return Ok(false);
    }
    let l_coeff = left.coefficients();
    let r_coeff = right.coefficients();
    let mut idx = 0_usize;
    while idx < l_deg.len() {
        context.charge(1)?;
        if l_deg[idx] != r_deg[idx] || l_coeff[idx] != r_coeff[idx] {
            return Ok(false);
        }
        idx += 1;
    }
    Ok(true)
}

/// Strictly separates and orders two distinct isolated roots so that the
/// smaller root's upper endpoint is strictly less than the larger root's
/// lower endpoint (`upper < lower`).
pub(super) fn separate_pair(
    left: &mut RealRoot,
    right: &mut RealRoot,
    context: &mut Context,
) -> Result<Ordering> {
    loop {
        context.charge(1)?;
        if left.upper.compare(&right.lower, context)? == Ordering::Less {
            return Ok(Ordering::Less);
        }
        if right.upper.compare(&left.lower, context)? == Ordering::Less {
            return Ok(Ordering::Greater);
        }
        if left.polynomial.is_none() && right.polynomial.is_none() {
            return Err(internal(
                "duplicate rational roots across square-free components",
            ));
        }
        if left.polynomial.is_some() {
            left.bisect_with_left_sign(None, context)?;
        }
        if right.polynomial.is_some() {
            right.bisect_with_left_sign(None, context)?;
        }
    }
}
