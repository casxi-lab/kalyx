//! Exact resultant arithmetic, conjugation, powers, and principal $n$-th roots
//! for [`ComplexAlgebraic`].
//!
//! All algorithms are strictly iterative, use exact integer and rational
//! arithmetic without floating-point operations or `unsafe` code, never compute
//! $d^2$-degree projections, charge [`Context`] deterministically, and restore
//! temporary context storage on both success and failure.

use std::cmp::Ordering;

use crate::algebra::{factor_univariate, subresultant_resultant};
use crate::coefficient::Rationals;
use crate::context::{Storage, StorageCost};
use crate::number::Rational;
use crate::polynomial::{Polynomial, PolynomialRing};
use crate::{Context, Error, Evidence, FaultKind, LimitField, LimitScope, Result, Settled};

use super::super::DEGREE_WIDTH;
use super::super::algebraic::arithmetic::{
    horner_compose, narrow_away_from_zero, negate_polynomial, newton_interpolate,
    product_slice_poly, reciprocal_polynomial, sample_point, squarefree_part,
    substitute_monomial_power,
};
use super::super::algebraic::eval::{interval_mul, interval_power};
use super::super::algebraic::{
    RealAlgebraicRepr, bisect_irreducible, canonicalize_from_poly_and_interval,
};
use super::super::comparison::same_polynomial_terms;
use super::super::sturm::{Sturm, internal, to_primitive_integer_poly};
use super::eval::evaluate_reduced_poly_at_nonreal;
use super::isolate::{
    WindingOutcome, poly_rect_winding_number, rect_winding_number, rects_open_overlap,
    rects_strictly_disjoint, refine_rect_both,
};
use super::{
    ComplexAlgebraic, ComplexAlgebraicRepr, ComplexRect, isolate_complex_roots,
    isolate_irreducible_complex_roots,
};

impl ComplexAlgebraic {
    /// Exact complex conjugate $\bar z$.
    ///
    /// Preserves real values unchanged and maps a non-real value to its exact
    /// mirrored conjugate root of the same minimal polynomial.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit`, `Cancelled`, `DeadlineExceeded`, or
    /// `Fault(Internal)` if an internal invariant fails.
    pub fn conjugate(&self, context: &mut Context) -> Result<Self> {
        let mark = context.mark();
        let result = self.conjugate_inner(context);
        context.restore(mark);
        result
    }

    pub(super) fn conjugate_inner(&self, context: &mut Context) -> Result<Self> {
        self.check(context)?;
        match &self.repr {
            ComplexAlgebraicRepr::Real(_) => {
                context.charge(1)?;
                Ok(self.clone())
            }
            ComplexAlgebraicRepr::NonReal {
                minpoly,
                index,
                rect,
            } => {
                let mirror = rect.mirror_conjugate(context)?;
                if minpoly.degree() == Some(2) {
                    let new_index = 1_usize
                        .checked_sub(*index)
                        .ok_or_else(|| internal("quadratic non-real root index out of range"))?;
                    let result = Self::from_repr(ComplexAlgebraicRepr::NonReal {
                        minpoly: minpoly.clone(),
                        index: new_index,
                        rect: mirror,
                    });
                    result.check(context)?;
                    return Ok(result);
                }
                let ring = PolynomialRing::new(Rationals, "x", context)?;
                match_canonical_nonreal_root(&ring, minpoly, &mirror, context)
            }
        }
    }

    /// Exact negation $-z$.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit`, `Cancelled`, `DeadlineExceeded`, or
    /// `Fault(Internal)` if an internal invariant fails.
    pub fn negate(&self, context: &mut Context) -> Result<Self> {
        let mark = context.mark();
        let result = self.negate_inner(context);
        context.restore(mark);
        result
    }

    pub(super) fn negate_inner(&self, context: &mut Context) -> Result<Self> {
        self.check(context)?;
        match &self.repr {
            ComplexAlgebraicRepr::Real(r) => {
                let neg = r.negate(context)?;
                Self::from_real_inner(&neg, context)
            }
            ComplexAlgebraicRepr::NonReal { minpoly, rect, .. } => {
                let ring = PolynomialRing::new(Rationals, "x", context)?;
                let neg_poly = negate_polynomial(&ring, minpoly, context)?;
                let neg_rect = ComplexRect {
                    re_lo: rect.re_hi.negate(context)?,
                    re_hi: rect.re_lo.negate(context)?,
                    im_lo: rect.im_hi.negate(context)?,
                    im_hi: rect.im_lo.negate(context)?,
                };
                match_canonical_nonreal_root(&ring, &neg_poly, &neg_rect, context)
            }
        }
    }

    /// Exact multiplicative inverse $1/z$.
    ///
    /// Rejects zero with `Fault(DivisionByZero)` before charging work.
    ///
    /// # Errors
    ///
    /// Returns `Fault(DivisionByZero)` when `self` is zero, `ResourceLimit`,
    /// `Cancelled`, `DeadlineExceeded`, or `Fault(Internal)` if an internal
    /// invariant fails.
    pub fn reciprocal(&self, context: &mut Context) -> Result<Self> {
        let mark = context.mark();
        let result = self.reciprocal_inner(context);
        context.restore(mark);
        result
    }

    pub(super) fn reciprocal_inner(&self, context: &mut Context) -> Result<Self> {
        if self.is_zero() == Evidence::Proved {
            return Err(Error::new(
                FaultKind::DivisionByZero,
                None,
                "division by zero",
            ));
        }
        self.check(context)?;
        match &self.repr {
            ComplexAlgebraicRepr::Real(r) => {
                let inv = r.reciprocal(context)?;
                Self::from_real_inner(&inv, context)
            }
            ComplexAlgebraicRepr::NonReal { minpoly, rect, .. } => {
                let ring = PolynomialRing::new(Rationals, "x", context)?;
                let rec_poly = reciprocal_polynomial(&ring, minpoly, context)?;
                let prim_m = to_primitive_integer_poly(minpoly, context)?;
                let prim_rec = to_primitive_integer_poly(&rec_poly, context)?;

                let mut loc = rect.clone();
                let inv_box = loop {
                    context.charge(1)?;
                    let cand_box = complex_box_reciprocal(&loc, context)?;
                    if let WindingOutcome::Count(1) =
                        rect_winding_number(&prim_rec, &cand_box, context)?
                    {
                        break cand_box;
                    }
                    refine_rect_both(&prim_m, &mut loc, context)?;
                    context.check_storage(loc.storage(), LimitScope::Temporary)?;
                };
                match_canonical_nonreal_root(&ring, &rec_poly, &inv_box, context)
            }
        }
    }

    /// Exact sum $z + w$.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit`, `Cancelled`, `DeadlineExceeded`, or
    /// `Fault(Internal)` if an internal invariant fails.
    pub fn add(&self, other: &Self, context: &mut Context) -> Result<Self> {
        let mark = context.mark();
        let result = self.add_inner(other, context);
        context.restore(mark);
        result
    }

    pub(super) fn add_inner(&self, other: &Self, context: &mut Context) -> Result<Self> {
        self.check(context)?;
        other.check(context)?;
        match (&self.repr, &other.repr) {
            (ComplexAlgebraicRepr::Real(a), ComplexAlgebraicRepr::Real(b)) => {
                let sum = a.add(b, context)?;
                Self::from_real_inner(&sum, context)
            }
            (ComplexAlgebraicRepr::NonReal { .. }, ComplexAlgebraicRepr::Real(r))
                if r.as_rational().is_some() =>
            {
                let Some(q) = r.as_rational() else {
                    return Err(internal("checked rational missing"));
                };
                shift_nonreal(self, q, context)
            }
            (ComplexAlgebraicRepr::Real(r), ComplexAlgebraicRepr::NonReal { .. })
                if r.as_rational().is_some() =>
            {
                let Some(q) = r.as_rational() else {
                    return Err(internal("checked rational missing"));
                };
                shift_nonreal(other, q, context)
            }
            _ => add_general(self, other, context),
        }
    }

    /// Exact difference $z - w$.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit`, `Cancelled`, `DeadlineExceeded`, or
    /// `Fault(Internal)` if an internal invariant fails.
    pub fn subtract(&self, other: &Self, context: &mut Context) -> Result<Self> {
        let mark = context.mark();
        let result = self.subtract_inner(other, context);
        context.restore(mark);
        result
    }

    pub(super) fn subtract_inner(&self, other: &Self, context: &mut Context) -> Result<Self> {
        self.check(context)?;
        other.check(context)?;
        match (&self.repr, &other.repr) {
            (ComplexAlgebraicRepr::Real(a), ComplexAlgebraicRepr::Real(b)) => {
                let diff = a.subtract(b, context)?;
                Self::from_real_inner(&diff, context)
            }
            _ => {
                let neg = other.negate_inner(context)?;
                self.add_inner(&neg, context)
            }
        }
    }

    /// Exact product $z \cdot w$.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit`, `Cancelled`, `DeadlineExceeded`, or
    /// `Fault(Internal)` if an internal invariant fails.
    pub fn multiply(&self, other: &Self, context: &mut Context) -> Result<Self> {
        let mark = context.mark();
        let result = self.multiply_inner(other, context);
        context.restore(mark);
        result
    }

    pub(super) fn multiply_inner(&self, other: &Self, context: &mut Context) -> Result<Self> {
        self.check(context)?;
        other.check(context)?;
        match (&self.repr, &other.repr) {
            (ComplexAlgebraicRepr::Real(a), ComplexAlgebraicRepr::Real(b)) => {
                let prod = a.multiply(b, context)?;
                Self::from_real_inner(&prod, context)
            }
            (ComplexAlgebraicRepr::NonReal { .. }, ComplexAlgebraicRepr::Real(r))
                if r.as_rational().is_some() =>
            {
                let Some(q) = r.as_rational() else {
                    return Err(internal("checked rational missing"));
                };
                scale_nonreal(self, q, context)
            }
            (ComplexAlgebraicRepr::Real(r), ComplexAlgebraicRepr::NonReal { .. })
                if r.as_rational().is_some() =>
            {
                let Some(q) = r.as_rational() else {
                    return Err(internal("checked rational missing"));
                };
                scale_nonreal(other, q, context)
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
            ) if ia == ib && same_polynomial_terms(ma, mb, context)? => {
                // Squaring a single non-real number uses a degree-d characteristic
                // resultant instead of a degree-d^2 product resultant.
                self.power_inner(2, context)
            }
            _ => multiply_general(self, other, context),
        }
    }

    /// Exact quotient $z / w$.
    ///
    /// Rejects a zero divisor with `Fault(DivisionByZero)` before charging work.
    ///
    /// # Errors
    ///
    /// Returns `Fault(DivisionByZero)` when `other` is zero, `ResourceLimit`,
    /// `Cancelled`, `DeadlineExceeded`, or `Fault(Internal)` if an internal
    /// invariant fails.
    pub fn divide(&self, other: &Self, context: &mut Context) -> Result<Self> {
        let mark = context.mark();
        let result = self.divide_inner(other, context);
        context.restore(mark);
        result
    }

    pub(super) fn divide_inner(&self, other: &Self, context: &mut Context) -> Result<Self> {
        if other.is_zero() == Evidence::Proved {
            return Err(Error::new(
                FaultKind::DivisionByZero,
                None,
                "division by zero",
            ));
        }
        self.check(context)?;
        other.check(context)?;
        match (&self.repr, &other.repr) {
            (ComplexAlgebraicRepr::Real(a), ComplexAlgebraicRepr::Real(b)) => {
                let quot = a.divide(b, context)?;
                Self::from_real_inner(&quot, context)
            }
            (ComplexAlgebraicRepr::NonReal { .. }, ComplexAlgebraicRepr::Real(r))
                if r.as_rational().is_some() =>
            {
                let Some(q) = r.as_rational() else {
                    return Err(internal("checked rational missing"));
                };
                let inv = q.inverse(context)?;
                scale_nonreal(self, &inv, context)
            }
            _ => {
                let inv = other.reciprocal_inner(context)?;
                self.multiply_inner(&inv, context)
            }
        }
    }

    /// Exact integer power $z^e$ with the convention $0^0 = 1$.
    ///
    /// Rejects negative powers of zero with `Fault(DivisionByZero)` before
    /// charging work, and bounds $|e|$ against `max_exponent`.
    ///
    /// # Errors
    ///
    /// Returns `Fault(DivisionByZero)` when `self` is zero and `exponent < 0`,
    /// `ResourceLimit` when `|exponent| > max_exponent` or other limits are
    /// exceeded, `Cancelled` or `DeadlineExceeded` on request interruption, and
    /// `Fault(Internal)` if an internal invariant fails.
    pub fn power(&self, exponent: i64, context: &mut Context) -> Result<Self> {
        let mark = context.mark();
        let result = self.power_inner(exponent, context);
        context.restore(mark);
        result
    }

    pub(super) fn power_inner(&self, exponent: i64, context: &mut Context) -> Result<Self> {
        if exponent < 0 && self.is_zero() == Evidence::Proved {
            return Err(Error::new(
                FaultKind::DivisionByZero,
                None,
                "negative power of zero",
            ));
        }
        self.check(context)?;
        let abs_exp = exponent.unsigned_abs();
        context.check_width_at(LimitField::Exponent, DEGREE_WIDTH, Some(abs_exp), None)?;

        if exponent == 0 {
            return Self::from_rational(&Rational::from(1_i64), context);
        }
        if exponent == 1 {
            context.charge(1)?;
            return Ok(self.clone());
        }
        if exponent == -1 {
            return self.reciprocal_inner(context);
        }

        if let ComplexAlgebraicRepr::Real(r) = &self.repr {
            let p = r.power(exponent, context)?;
            return Self::from_real_inner(&p, context);
        }

        // For non-real z, reduce x^abs_exp mod m(x) and evaluate via a single
        // degree-d characteristic resultant.
        let base = if exponent < 0 {
            self.reciprocal_inner(context)?
        } else {
            self.clone()
        };
        let ComplexAlgebraicRepr::NonReal { minpoly, rect, .. } = &base.repr else {
            return Err(internal(
                "reciprocal of non-real algebraic number became real",
            ));
        };
        let ring_y = PolynomialRing::new(Rationals, "y", context)?;
        let y = ring_y.generator(context)?;
        let m_y = super::super::algebraic::rebuild_in_ring(&ring_y, minpoly, context)?;
        let rem = ring_y.power_mod(&y, abs_exp, &m_y, context)?;
        match rem.degree() {
            None => Self::from_rational(&Rational::from(0_i64), context),
            Some(0) => {
                let c = rem
                    .coefficients()
                    .first()
                    .ok_or_else(|| internal("degree-0 polynomial missing constant"))?;
                Self::from_rational(c, context)
            }
            Some(_) => evaluate_reduced_poly_at_nonreal(&ring_y, &m_y, rect, &rem, context),
        }
    }

    /// Exact principal $n$-th root $z^{1/n}$ with principal argument
    /// $\mathrm{Arg}(z) \in (-\pi, \pi]$ (negative reals take $+\pi$, so e.g.
    /// `principal_root(-8, 3) = 1 + i*sqrt(3)`).
    ///
    /// # Errors
    ///
    /// Returns `Fault(OutsideDomain)` when `degree == 0`, `ResourceLimit` when
    /// `degree > max_exponent` or other limits are exceeded, `Cancelled` or
    /// `DeadlineExceeded` on request interruption, and `Fault(Internal)` if an
    /// internal invariant fails.
    pub fn principal_root(&self, degree: u64, context: &mut Context) -> Result<Self> {
        let mark = context.mark();
        let result = self.principal_root_inner(degree, context);
        context.restore(mark);
        result
    }

    pub(super) fn principal_root_inner(&self, degree: u64, context: &mut Context) -> Result<Self> {
        self.check(context)?;
        if degree == 0 {
            return Err(Error::new(
                FaultKind::OutsideDomain,
                None,
                "principal root degree must be positive",
            ));
        }
        context.check_width_at(LimitField::Exponent, DEGREE_WIDTH, Some(degree), None)?;

        if degree == 1 {
            context.charge(1)?;
            return Ok(self.clone());
        }
        if self.is_zero() == Evidence::Proved {
            return Self::from_rational(&Rational::from(0_i64), context);
        }

        // Fast path: positive real numbers keep their positive real n-th root.
        if let ComplexAlgebraicRepr::Real(r) = &self.repr
            && r.sign(context)? == Ordering::Greater
        {
            let root = r.nth_root(degree, context)?;
            return Self::from_real_inner(&root, context);
        }

        // General case: build P(x) = m(x^n) and isolate all complex roots of P.
        let ring = PolynomialRing::new(Rationals, "x", context)?;
        let minpoly = self.minimal_polynomial(&ring, context)?;
        let d = minpoly
            .degree()
            .ok_or_else(|| internal("minimal polynomial has no degree"))?;
        let target_deg = d.checked_mul(degree);
        context.check_width_at(LimitField::Exponent, DEGREE_WIDTH, target_deg, None)?;

        let composed = substitute_monomial_power(&ring, &minpoly, degree, context)?;
        let all_roots = isolate_complex_roots(&ring, &composed, context)?;

        // Among all roots w of m(x^n), keep those satisfying w^n = self.
        // Because all n roots of w^n = z lie on the circle |w| = |z|^(1/n)
        // and cos(theta) is strictly decreasing in |theta| on [0, pi], the
        // unique principal root with Arg(w) = Arg(z)/n in (-pi/n, pi/n] is
        // ALWAYS the last (maximum) matching root in canonical (Re, Im) order!
        let mut matching: Vec<ComplexAlgebraic> = Vec::new();
        if d == 1 {
            // For rational z < 0, m(x^n) = x^n - z, so EVERY root satisfies w^n = z.
            for root in all_roots.roots() {
                matching.push(root.value().clone());
            }
        } else {
            let z_box = self.enclosing_box();
            for root in all_roots.roots() {
                context.charge(1)?;
                let cand = root.value();
                if candidate_satisfies_power_eq(cand, degree, &minpoly, &z_box, context)? {
                    matching.push(cand.clone());
                }
            }
        }

        let expected = usize::try_from(degree).map_err(|_| internal("degree exceeds usize"))?;
        if matching.len() != expected {
            return Err(internal(
                "principal root candidate filter did not yield exactly degree roots",
            ));
        }

        let winner = matching
            .pop()
            .ok_or_else(|| internal("principal root candidate list was empty"))?;
        winner.check(context)?;
        Ok(winner)
    }
}

/// Checks whether candidate root `w` of $m(x^n) = 0$ satisfies $w^n = z$, where
/// `z_box` isolates the unique root $z$ of monic irreducible `minpoly_z` ($m$).
///
/// Refines `w` locally until either $R_w^n$ is strictly disjoint from `z_box`
/// (returning `false`) or $R_w^n$ lies strictly inside `z_box` (returning
/// `true`, since $w^n$ is a root of $m$ and $z$ is the only root of $m$ in
/// `z_box`).
fn candidate_satisfies_power_eq(
    cand: &ComplexAlgebraic,
    degree: u64,
    minpoly_z: &Polynomial<Rationals>,
    z_box: &ComplexRect,
    context: &mut Context,
) -> Result<bool> {
    let mut w_state = OperandBox::from_complex(cand, context)?;
    let z_is_real = z_box.im_lo.is_zero() && z_box.im_hi.is_zero();

    // If z is non-real, a real candidate w can never satisfy w^n = z.
    if !z_is_real && matches!(cand.repr, ComplexAlgebraicRepr::Real(_)) {
        return Ok(false);
    }

    // If z is irrational real, its isolating interval (z_box.re_lo, z_box.re_hi)
    // is real-only; check containment via complex box power against z's real
    // interval and non-real box against z_box.
    let z_prim = to_primitive_integer_poly(minpoly_z, context)?;
    let mut z_loc = z_box.clone();
    let mut z_left: Option<Ordering> = None;

    loop {
        context.charge(1)?;
        let cur_w_box = w_state.current_box();
        let pow_box = complex_box_power(&cur_w_box, degree, context)?;

        if z_is_real {
            // z is irrational real in (z_loc.re_lo, z_loc.re_hi) x {0}.
            let disjoint = pow_box.re_hi.compare(&z_loc.re_lo, context)? == Ordering::Less
                || z_loc.re_hi.compare(&pow_box.re_lo, context)? == Ordering::Less
                || pow_box.im_lo.is_positive()
                || pow_box.im_hi.is_negative();
            if disjoint {
                return Ok(false);
            }
            // If pow_box.re is strictly inside (z_loc.re_lo, z_loc.re_hi) and
            // minpoly_z has only 1 complex root inside the thickened box around
            // z_loc, then w^n must equal z!
            let re_inside = pow_box.re_lo.compare(&z_loc.re_lo, context)? == Ordering::Greater
                && pow_box.re_hi.compare(&z_loc.re_hi, context)? == Ordering::Less;
            if re_inside && pow_box.im_lo.compare(&pow_box.im_hi, context)? == Ordering::Less {
                let test_box = ComplexRect {
                    re_lo: z_loc.re_lo.clone(),
                    re_hi: z_loc.re_hi.clone(),
                    im_lo: pow_box.im_lo.clone(),
                    im_hi: pow_box.im_hi.clone(),
                };
                if let WindingOutcome::Count(1) = rect_winding_number(&z_prim, &test_box, context)?
                {
                    return Ok(true);
                }
            }
            if re_inside && pow_box.im_lo.is_zero() && pow_box.im_hi.is_zero() {
                // Real candidate whose real power lies strictly in z's isolating interval.
                return Ok(true);
            }
            if !w_state.refine_once(context)? {
                // Exact rational candidate w: refine z_loc instead.
                z_left = Some(bisect_irreducible(
                    minpoly_z,
                    &mut z_loc.re_lo,
                    &mut z_loc.re_hi,
                    z_left,
                    context,
                )?);
            }
        } else {
            if rects_strictly_disjoint(&pow_box, &z_loc, context)? {
                return Ok(false);
            }
            if rect_strictly_inside(&pow_box, &z_loc, context)? {
                return Ok(true);
            }
            if !w_state.refine_once(context)? {
                // Exact rational candidate w cannot have non-real w^n.
                return Ok(false);
            }
        }

        let temp = w_state
            .current_box()
            .storage()
            .saturating_add(z_loc.storage());
        context.check_storage(temp, LimitScope::Temporary)?;
    }
}

/// Shifts a non-real algebraic number by a rational $q$: $z + q$.
fn shift_nonreal(
    value: &ComplexAlgebraic,
    q: &Rational,
    context: &mut Context,
) -> Result<ComplexAlgebraic> {
    if q.is_zero() {
        context.charge(1)?;
        return Ok(value.clone());
    }
    let ComplexAlgebraicRepr::NonReal { minpoly, rect, .. } = &value.repr else {
        return Err(internal("shift_nonreal called on real value"));
    };
    let ring = PolynomialRing::new(Rationals, "x", context)?;
    let x = ring.generator(context)?;
    let q_poly = ring.constant(q, context)?;
    let x_minus_q = ring.subtract(&x, &q_poly, context)?;
    let shifted = horner_compose(&ring, minpoly, &x_minus_q, context)?;
    let shifted_rect = ComplexRect {
        re_lo: rect.re_lo.add(q, context)?,
        re_hi: rect.re_hi.add(q, context)?,
        im_lo: rect.im_lo.clone(),
        im_hi: rect.im_hi.clone(),
    };
    match_canonical_nonreal_root(&ring, &shifted, &shifted_rect, context)
}

/// Scales a non-real algebraic number by a rational $q$: $q \cdot z$.
fn scale_nonreal(
    value: &ComplexAlgebraic,
    q: &Rational,
    context: &mut Context,
) -> Result<ComplexAlgebraic> {
    if q.is_zero() {
        return ComplexAlgebraic::from_rational(&Rational::from(0_i64), context);
    }
    if q == &Rational::from(1_i64) {
        context.charge(1)?;
        return Ok(value.clone());
    }
    if q == &Rational::from(-1_i64) {
        return value.negate_inner(context);
    }
    let ComplexAlgebraicRepr::NonReal { minpoly, rect, .. } = &value.repr else {
        return Err(internal("scale_nonreal called on real value"));
    };
    let Some(deg) = minpoly.degree() else {
        return Err(internal("non-real algebraic number has zero minpoly"));
    };
    let ring = PolynomialRing::new(Rationals, "x", context)?;
    let x = ring.generator(context)?;
    let degrees = minpoly.degrees();
    let coeffs = minpoly.coefficients();
    let mut acc = ring.zero(context)?;
    let mut i = 0_usize;
    while i < degrees.len() {
        context.charge(1)?;
        let k = degrees[i];
        let power_exp =
            i64::try_from(deg - k).map_err(|_| internal("polynomial degree exceeds i64::MAX"))?;
        let scale = q.power(power_exp, context)?;
        let new_coeff = coeffs[i].multiply(&scale, context)?;
        let c_poly = ring.constant(&new_coeff, context)?;
        let term = if k == 0 {
            c_poly
        } else {
            let x_k = ring.power(&x, k, context)?;
            ring.multiply(&c_poly, &x_k, context)?
        };
        acc = ring.add(&acc, &term, context)?;
        i += 1;
    }

    let scaled_rect = if q.is_positive() {
        ComplexRect {
            re_lo: rect.re_lo.multiply(q, context)?,
            re_hi: rect.re_hi.multiply(q, context)?,
            im_lo: rect.im_lo.multiply(q, context)?,
            im_hi: rect.im_hi.multiply(q, context)?,
        }
    } else {
        ComplexRect {
            re_lo: rect.re_hi.multiply(q, context)?,
            re_hi: rect.re_lo.multiply(q, context)?,
            im_lo: rect.im_hi.multiply(q, context)?,
            im_hi: rect.im_lo.multiply(q, context)?,
        }
    };
    match_canonical_nonreal_root(&ring, &acc, &scaled_rect, context)
}

/// Adds two non-rational complex algebraic numbers (at least one non-real) via
/// the composed sum resultant $R(x) = \mathrm{Res}_y(p(y), q(x - y))$.
fn add_general(
    left: &ComplexAlgebraic,
    right: &ComplexAlgebraic,
    context: &mut Context,
) -> Result<ComplexAlgebraic> {
    let ring_y = PolynomialRing::new(Rationals, "y", context)?;
    let p = left.minimal_polynomial(&ring_y, context)?;
    let q = right.minimal_polynomial(&ring_y, context)?;
    let (Some(d), Some(e)) = (p.degree(), q.degree()) else {
        return Err(internal("algebraic number has zero minpoly"));
    };
    let prod_deg = d.checked_mul(e);
    context.check_width_at(LimitField::Exponent, DEGREE_WIDTH, prod_deg, None)?;
    let n = usize::try_from(prod_deg.ok_or_else(|| internal("resultant degree overflow"))?)
        .map_err(|_| internal("resultant degree exceeds usize"))?;

    let y = ring_y.generator(context)?;
    let sample_count = u64::try_from(n + 1).map_err(|_| internal("sample count exceeds u64"))?;
    context.check_storage(Storage::new(sample_count, 0), LimitScope::Temporary)?;
    let mut xs = Vec::with_capacity(n + 1);
    let mut ys = Vec::with_capacity(n + 1);
    let mut sample_storage = Storage::ZERO;
    let mut k = 0_usize;
    while k <= n {
        context.charge(1)?;
        let x0 = sample_point(k);
        let x0_poly = ring_y.constant(&x0, context)?;
        let x0_minus_y = ring_y.subtract(&x0_poly, &y, context)?;
        let q_shifted = horner_compose(&ring_y, &q, &x0_minus_y, context)?;
        let val = subresultant_resultant(&ring_y, &p, &q_shifted, context)?;
        sample_storage = sample_storage
            .saturating_add(x0.storage())
            .saturating_add(val.storage());
        context.check_storage(sample_storage, LimitScope::Temporary)?;
        xs.push(x0);
        ys.push(val);
        k += 1;
    }

    let ring_x = PolynomialRing::new(Rationals, "x", context)?;
    let resultant_poly = newton_interpolate(&ring_x, &xs, &ys, context)?;
    if resultant_poly.degree() != prod_deg {
        return Err(internal(
            "complex sum resultant did not attain expected degree",
        ));
    }
    let sqf = squarefree_part(&ring_x, &resultant_poly, context)?;
    let prim_sqf = to_primitive_integer_poly(&sqf, context)?;

    let mut a_state = OperandBox::from_complex(left, context)?;
    let mut b_state = OperandBox::from_complex(right, context)?;

    let isolating_box = loop {
        context.charge(1)?;
        let box_sum = complex_box_add(&a_state.current_box(), &b_state.current_box(), context)?;
        if box_is_nondegenerate(&box_sum, context)? {
            match rect_winding_number(&prim_sqf, &box_sum, context)? {
                WindingOutcome::Count(0) => {
                    return Err(internal("complex sum box contains no root of resultant"));
                }
                WindingOutcome::Count(1) => break box_sum,
                WindingOutcome::Count(_) | WindingOutcome::RootOnBoundary => {}
            }
        }
        a_state.refine_once(context)?;
        b_state.refine_once(context)?;
        let temp = a_state
            .current_box()
            .storage()
            .saturating_add(b_state.current_box().storage());
        context.check_storage(temp, LimitScope::Temporary)?;
    };

    canonicalize_from_sqf_and_box(&ring_x, &sqf, &isolating_box, context)
}

/// Multiplies two non-rational complex algebraic numbers (at least one
/// non-real) via the composed product resultant
/// $R(x) = \mathrm{Res}_y(p(y), y^e q(x / y))$.
fn multiply_general(
    left: &ComplexAlgebraic,
    right: &ComplexAlgebraic,
    context: &mut Context,
) -> Result<ComplexAlgebraic> {
    let ring_y = PolynomialRing::new(Rationals, "y", context)?;
    let p = left.minimal_polynomial(&ring_y, context)?;
    let q = right.minimal_polynomial(&ring_y, context)?;
    let (Some(d), Some(e)) = (p.degree(), q.degree()) else {
        return Err(internal("algebraic number has zero minpoly"));
    };
    let prod_deg = d.checked_mul(e);
    context.check_width_at(LimitField::Exponent, DEGREE_WIDTH, prod_deg, None)?;
    let n = usize::try_from(prod_deg.ok_or_else(|| internal("resultant degree overflow"))?)
        .map_err(|_| internal("resultant degree exceeds usize"))?;

    let sample_count = u64::try_from(n + 1).map_err(|_| internal("sample count exceeds u64"))?;
    context.check_storage(Storage::new(sample_count, 0), LimitScope::Temporary)?;
    let mut xs = Vec::with_capacity(n + 1);
    let mut ys = Vec::with_capacity(n + 1);
    let mut sample_storage = Storage::ZERO;
    let mut k = 0_usize;
    while k <= n {
        context.charge(1)?;
        let x0 = sample_point(k);
        let q_scaled = product_slice_poly(&ring_y, &q, e, &x0, context)?;
        let val = subresultant_resultant(&ring_y, &p, &q_scaled, context)?;
        sample_storage = sample_storage
            .saturating_add(x0.storage())
            .saturating_add(val.storage());
        context.check_storage(sample_storage, LimitScope::Temporary)?;
        xs.push(x0);
        ys.push(val);
        k += 1;
    }

    let ring_x = PolynomialRing::new(Rationals, "x", context)?;
    let resultant_poly = newton_interpolate(&ring_x, &xs, &ys, context)?;
    if resultant_poly.degree() != prod_deg {
        return Err(internal(
            "complex product resultant did not attain expected degree",
        ));
    }
    let sqf = squarefree_part(&ring_x, &resultant_poly, context)?;
    let prim_sqf = to_primitive_integer_poly(&sqf, context)?;

    let mut a_state = OperandBox::from_complex_away_from_zero(left, context)?;
    let mut b_state = OperandBox::from_complex_away_from_zero(right, context)?;

    let isolating_box = loop {
        context.charge(1)?;
        let box_prod = complex_box_mul(&a_state.current_box(), &b_state.current_box(), context)?;
        if box_is_nondegenerate(&box_prod, context)? {
            match rect_winding_number(&prim_sqf, &box_prod, context)? {
                WindingOutcome::Count(0) => {
                    return Err(internal(
                        "complex product box contains no root of resultant",
                    ));
                }
                WindingOutcome::Count(1) => break box_prod,
                WindingOutcome::Count(_) | WindingOutcome::RootOnBoundary => {}
            }
        }
        a_state.refine_once(context)?;
        b_state.refine_once(context)?;
        let temp = a_state
            .current_box()
            .storage()
            .saturating_add(b_state.current_box().storage());
        context.check_storage(temp, LimitScope::Temporary)?;
    };

    canonicalize_from_sqf_and_box(&ring_x, &sqf, &isolating_box, context)
}

/// Given a square-free polynomial `sqf` in `ring_x` and a rectangle `rect`
/// whose boundary is root-free for `sqf` and whose interior holds a unique root
/// of `sqf` (`winding == 1`), canonicalizes that unique root into a canonical
/// [`ComplexAlgebraic`] (folding real roots into `Real` and matching non-real
/// roots to their canonical irreducible `(minpoly, index, rect)`).
pub(super) fn canonicalize_from_sqf_and_box(
    ring_x: &PolynomialRing<Rationals>,
    sqf: &Polynomial<Rationals>,
    rect: &ComplexRect,
    context: &mut Context,
) -> Result<ComplexAlgebraic> {
    let mut nonreal_box = rect.clone();
    let straddles_real_axis = !rect.im_lo.is_positive() && !rect.im_hi.is_negative();
    if straddles_real_axis {
        let sturm = Sturm::new(sqf, context)?;
        let real_count = sturm.closed_count(Some(&rect.re_lo), Some(&rect.re_hi), context)?;
        if real_count == 1 {
            let real_alg = canonicalize_from_poly_and_interval(
                ring_x,
                sqf,
                &rect.re_lo,
                &rect.re_hi,
                context,
            )?;
            return ComplexAlgebraic::from_real_inner(&real_alg, context);
        }
        if real_count > 1 {
            return Err(internal(
                "isolating box with winding 1 contained multiple real roots",
            ));
        }
        // Unique root is non-real while box straddles y = 0: split along y = 0
        // (guaranteed root-free on [re_lo, re_hi] since real_count == 0).
        if rect.im_lo.is_negative() && rect.im_hi.is_positive() {
            let zero = Rational::from(0_i64);
            let upper = ComplexRect {
                re_lo: rect.re_lo.clone(),
                re_hi: rect.re_hi.clone(),
                im_lo: zero.clone(),
                im_hi: rect.im_hi.clone(),
            };
            match poly_rect_winding_number(sqf, &upper, context)? {
                WindingOutcome::Count(1) => nonreal_box = upper,
                WindingOutcome::Count(0) => {
                    nonreal_box = ComplexRect {
                        re_lo: rect.re_lo.clone(),
                        re_hi: rect.re_hi.clone(),
                        im_lo: rect.im_lo.clone(),
                        im_hi: zero,
                    };
                }
                _ => {
                    return Err(internal(
                        "splitting straddling box along real axis failed to isolate non-real root",
                    ));
                }
            }
        }
    }

    let factorization = match factor_univariate(ring_x, sqf, context)? {
        Settled::Value(fac) => fac,
        Settled::State(_) => {
            return Err(internal(
                "univariate factorization did not settle while canonicalizing complex algebraic number",
            ));
        }
    };

    let mut matched_minpoly: Option<Polynomial<Rationals>> = None;
    for entry in factorization.factors() {
        context.charge(1)?;
        let factor = entry.factor();
        let Some(deg) = factor.degree() else {
            return Err(internal("zero factor in factorization"));
        };
        if deg < 2 {
            // Linear factors over Q have only real roots.
            continue;
        }
        match poly_rect_winding_number(factor, &nonreal_box, context)? {
            WindingOutcome::Count(0) => {}
            WindingOutcome::Count(1) => {
                if matched_minpoly.is_some() {
                    return Err(internal(
                        "multiple irreducible factors claimed the unique root in isolating box",
                    ));
                }
                matched_minpoly = Some(factor.clone());
            }
            WindingOutcome::Count(_) | WindingOutcome::RootOnBoundary => {
                return Err(internal(
                    "irreducible factor had unexpected winding number on isolating box",
                ));
            }
        }
    }

    let Some(minpoly) = matched_minpoly else {
        return Err(internal(
            "no irreducible factor matched the unique non-real root in isolating box",
        ));
    };

    match_canonical_nonreal_root(ring_x, &minpoly, &nonreal_box, context)
}

/// Given a monic irreducible polynomial `minpoly` ($\deg \ge 2$) and an
/// isolating rectangle `target_box` whose boundary is root-free for `minpoly`
/// and whose interior contains a unique non-real root of `minpoly`, returns the
/// canonical [`ComplexAlgebraic`] matching that root from
/// [`isolate_irreducible_complex_roots`].
pub(super) fn match_canonical_nonreal_root(
    ring: &PolynomialRing<Rationals>,
    minpoly: &Polynomial<Rationals>,
    target_box: &ComplexRect,
    context: &mut Context,
) -> Result<ComplexAlgebraic> {
    let canonical_roots = isolate_irreducible_complex_roots(ring, minpoly, context)?;
    let mut overlapping: Vec<ComplexAlgebraic> = Vec::new();
    for root in canonical_roots {
        if let ComplexAlgebraicRepr::NonReal { rect, .. } = &root.repr
            && rects_open_overlap(target_box, rect, context)?
        {
            overlapping.push(root);
        }
    }
    if overlapping.len() == 1 {
        let winner = overlapping
            .pop()
            .ok_or_else(|| internal("overlapping list unexpectedly empty"))?;
        winner.check(context)?;
        return Ok(winner);
    }
    if overlapping.is_empty() {
        return Err(internal(
            "no canonical non-real root overlapped the isolating box",
        ));
    }

    // Multiple canonical boxes overlapped target_box; test winding number on
    // each exact intersection rectangle (guaranteed root-free on its boundary).
    let prim = to_primitive_integer_poly(minpoly, context)?;
    let mut matched: Option<ComplexAlgebraic> = None;
    for cand in overlapping {
        let ComplexAlgebraicRepr::NonReal { rect, .. } = &cand.repr else {
            continue;
        };
        let inter = ComplexRect {
            re_lo: max_rat(&target_box.re_lo, &rect.re_lo, context)?,
            re_hi: min_rat(&target_box.re_hi, &rect.re_hi, context)?,
            im_lo: max_rat(&target_box.im_lo, &rect.im_lo, context)?,
            im_hi: min_rat(&target_box.im_hi, &rect.im_hi, context)?,
        };
        match rect_winding_number(&prim, &inter, context)? {
            WindingOutcome::Count(1) => {
                if matched.is_some() {
                    return Err(internal(
                        "multiple canonical roots fell inside the same isolating box",
                    ));
                }
                matched = Some(cand);
            }
            WindingOutcome::Count(0) => {}
            _ => {
                return Err(internal(
                    "unexpected winding count on intersection of root-free isolating boxes",
                ));
            }
        }
    }
    let winner = matched.ok_or_else(|| {
        internal("no overlapping canonical root had winding number 1 in isolating box")
    })?;
    winner.check(context)?;
    Ok(winner)
}

/// Local refinable state for an operand during complex resultant arithmetic.
enum OperandBox<'a> {
    Rational(Rational),
    IrrationalReal {
        minpoly: &'a Polynomial<Rationals>,
        lo: Rational,
        hi: Rational,
        left_sign: Option<Ordering>,
    },
    NonReal {
        prim: super::super::sturm::IntegerPoly,
        rect: ComplexRect,
    },
}

impl<'a> OperandBox<'a> {
    fn from_complex(value: &'a ComplexAlgebraic, context: &mut Context) -> Result<Self> {
        match &value.repr {
            ComplexAlgebraicRepr::Real(r) => match &r.repr {
                RealAlgebraicRepr::Rational(q) => Ok(Self::Rational(q.clone())),
                RealAlgebraicRepr::Irrational {
                    minpoly,
                    interval: (l, u),
                    ..
                } => Ok(Self::IrrationalReal {
                    minpoly,
                    lo: l.clone(),
                    hi: u.clone(),
                    left_sign: None,
                }),
            },
            ComplexAlgebraicRepr::NonReal { minpoly, rect, .. } => Ok(Self::NonReal {
                prim: to_primitive_integer_poly(minpoly, context)?,
                rect: rect.clone(),
            }),
        }
    }

    fn from_complex_away_from_zero(
        value: &'a ComplexAlgebraic,
        context: &mut Context,
    ) -> Result<Self> {
        match &value.repr {
            ComplexAlgebraicRepr::Real(r) => match &r.repr {
                RealAlgebraicRepr::Rational(q) => Ok(Self::Rational(q.clone())),
                RealAlgebraicRepr::Irrational {
                    minpoly,
                    interval: (l, u),
                    ..
                } => {
                    let (al, au) = narrow_away_from_zero(minpoly, l, u, context)?;
                    Ok(Self::IrrationalReal {
                        minpoly,
                        lo: al,
                        hi: au,
                        left_sign: None,
                    })
                }
            },
            ComplexAlgebraicRepr::NonReal { minpoly, rect, .. } => Ok(Self::NonReal {
                prim: to_primitive_integer_poly(minpoly, context)?,
                rect: rect.clone(),
            }),
        }
    }

    fn current_box(&self) -> ComplexRect {
        let zero = Rational::from(0_i64);
        match self {
            Self::Rational(q) => ComplexRect {
                re_lo: q.clone(),
                re_hi: q.clone(),
                im_lo: zero.clone(),
                im_hi: zero,
            },
            Self::IrrationalReal { lo, hi, .. } => ComplexRect {
                re_lo: lo.clone(),
                re_hi: hi.clone(),
                im_lo: zero.clone(),
                im_hi: zero,
            },
            Self::NonReal { rect, .. } => rect.clone(),
        }
    }

    /// Refines the operand's local enclosure once; returns `false` if the
    /// operand is an exact rational point that cannot be refined further.
    fn refine_once(&mut self, context: &mut Context) -> Result<bool> {
        match self {
            Self::Rational(_) => Ok(false),
            Self::IrrationalReal {
                minpoly,
                lo,
                hi,
                left_sign,
            } => {
                *left_sign = Some(bisect_irreducible(minpoly, lo, hi, *left_sign, context)?);
                Ok(true)
            }
            Self::NonReal { prim, rect } => {
                refine_rect_both(prim, rect, context)?;
                Ok(true)
            }
        }
    }
}

/// Exact complex interval addition.
pub(super) fn complex_box_add(
    a: &ComplexRect,
    b: &ComplexRect,
    context: &mut Context,
) -> Result<ComplexRect> {
    Ok(ComplexRect {
        re_lo: a.re_lo.add(&b.re_lo, context)?,
        re_hi: a.re_hi.add(&b.re_hi, context)?,
        im_lo: a.im_lo.add(&b.im_lo, context)?,
        im_hi: a.im_hi.add(&b.im_hi, context)?,
    })
}

/// Exact complex interval multiplication:
/// $([a,b] + i[c,d])([e,f] + i[g,h]) = ([a,b][e,f] - [c,d][g,h]) + i([a,b][g,h] + [c,d][e,f])$.
pub(super) fn complex_box_mul(
    a: &ComplexRect,
    b: &ComplexRect,
    context: &mut Context,
) -> Result<ComplexRect> {
    let (rr_lo, rr_hi) = interval_mul(&a.re_lo, &a.re_hi, &b.re_lo, &b.re_hi, context)?;
    let (ii_lo, ii_hi) = interval_mul(&a.im_lo, &a.im_hi, &b.im_lo, &b.im_hi, context)?;
    let (ri_lo, ri_hi) = interval_mul(&a.re_lo, &a.re_hi, &b.im_lo, &b.im_hi, context)?;
    let (ir_lo, ir_hi) = interval_mul(&a.im_lo, &a.im_hi, &b.re_lo, &b.re_hi, context)?;
    Ok(ComplexRect {
        re_lo: rr_lo.subtract(&ii_hi, context)?,
        re_hi: rr_hi.subtract(&ii_lo, context)?,
        im_lo: ri_lo.add(&ir_lo, context)?,
        im_hi: ri_hi.add(&ir_hi, context)?,
    })
}

/// Exact complex interval power $B^n$ for $n \ge 1$ by binary exponentiation.
pub(super) fn complex_box_power(
    base: &ComplexRect,
    exp: u64,
    context: &mut Context,
) -> Result<ComplexRect> {
    if exp == 0 {
        let one = Rational::from(1_i64);
        let zero = Rational::from(0_i64);
        return Ok(ComplexRect {
            re_lo: one.clone(),
            re_hi: one,
            im_lo: zero.clone(),
            im_hi: zero,
        });
    }
    if exp == 1 {
        return Ok(base.clone());
    }
    let mut acc: Option<ComplexRect> = None;
    let mut cur = base.clone();
    let mut e = exp;
    while e > 0 {
        context.charge(1)?;
        if e & 1 == 1 {
            acc = match acc {
                None => Some(cur.clone()),
                Some(prev) => Some(complex_box_mul(&prev, &cur, context)?),
            };
        }
        e >>= 1;
        if e > 0 {
            cur = complex_box_mul(&cur, &cur, context)?;
        }
    }
    acc.ok_or_else(|| internal("complex box power left empty accumulator"))
}

/// Exact complex interval reciprocal $1 / ([a, b] + i [c, d])$ where $0 \notin [c, d]$.
fn complex_box_reciprocal(rect: &ComplexRect, context: &mut Context) -> Result<ComplexRect> {
    let (re2_lo, re2_hi) = interval_power(&rect.re_lo, &rect.re_hi, 2, context)?;
    let (im2_lo, im2_hi) = interval_power(&rect.im_lo, &rect.im_hi, 2, context)?;
    let m_lo = re2_lo.add(&im2_lo, context)?;
    let m_hi = re2_hi.add(&im2_hi, context)?;
    if !m_lo.is_positive() {
        return Err(internal(
            "non-real rectangle modulus squared was not positive",
        ));
    }
    let inv_m_lo = m_hi.inverse(context)?;
    let inv_m_hi = m_lo.inverse(context)?;
    let (re_lo, re_hi) = interval_mul(&rect.re_lo, &rect.re_hi, &inv_m_lo, &inv_m_hi, context)?;
    let neg_im_lo = rect.im_hi.negate(context)?;
    let neg_im_hi = rect.im_lo.negate(context)?;
    let (im_lo, im_hi) = interval_mul(&neg_im_lo, &neg_im_hi, &inv_m_lo, &inv_m_hi, context)?;
    Ok(ComplexRect {
        re_lo,
        re_hi,
        im_lo,
        im_hi,
    })
}

pub(super) fn box_is_nondegenerate(rect: &ComplexRect, context: &mut Context) -> Result<bool> {
    Ok(rect.re_lo.compare(&rect.re_hi, context)? == Ordering::Less
        && rect.im_lo.compare(&rect.im_hi, context)? == Ordering::Less)
}

fn rect_strictly_inside(
    inner: &ComplexRect,
    outer: &ComplexRect,
    context: &mut Context,
) -> Result<bool> {
    Ok(
        inner.re_lo.compare(&outer.re_lo, context)? == Ordering::Greater
            && inner.re_hi.compare(&outer.re_hi, context)? == Ordering::Less
            && inner.im_lo.compare(&outer.im_lo, context)? == Ordering::Greater
            && inner.im_hi.compare(&outer.im_hi, context)? == Ordering::Less,
    )
}

fn min_rat(a: &Rational, b: &Rational, context: &mut Context) -> Result<Rational> {
    if a.compare(b, context)? == Ordering::Less {
        Ok(a.clone())
    } else {
        Ok(b.clone())
    }
}

fn max_rat(a: &Rational, b: &Rational, context: &mut Context) -> Result<Rational> {
    if a.compare(b, context)? == Ordering::Greater {
        Ok(a.clone())
    } else {
        Ok(b.clone())
    }
}
