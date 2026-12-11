//! Exact resultant arithmetic, powers, and real $n$-th roots for
//! [`RealAlgebraic`].
//!
//! Composed polynomials for sums and products are obtained via
//! [`subresultant_resultant`] and exact Newton interpolation over $\mathbb{Q}$,
//! reduced to square-free form via [`yun_squarefree`], isolated by adaptive
//! interval refinement against primitive integer Sturm sequences, and
//! canonicalized by [`factor_univariate`](crate::algebra::factor_univariate).

use std::cmp::Ordering;

use crate::algebra::{subresultant_resultant, yun_squarefree};
use crate::coefficient::Rationals;
use crate::context::{Storage, StorageCost};
use crate::number::Rational;
use crate::polynomial::{Polynomial, PolynomialRing};
use crate::{Context, Error, Evidence, FaultKind, LimitField, LimitScope, Result};

use super::super::DEGREE_WIDTH;
use super::super::sturm::{Sturm, internal, midpoint};
use super::{
    RealAlgebraic, RealAlgebraicRepr, bisect_irreducible, canonicalize_from_poly_and_interval,
};

impl RealAlgebraic {
    /// Exact negation $-\alpha$.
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

    fn negate_inner(&self, context: &mut Context) -> Result<Self> {
        self.check(context)?;
        match &self.repr {
            RealAlgebraicRepr::Rational(q) => Self::from_rational(&q.negate(context)?, context),
            RealAlgebraicRepr::Irrational {
                minpoly,
                index,
                interval: (l, u),
            } => {
                let ring = PolynomialRing::new(Rationals, "x", context)?;
                let neg_poly = negate_polynomial(&ring, minpoly, context)?;
                let sturm = Sturm::new(minpoly, context)?;
                let total = sturm.closed_count(None, None, context)?;
                if *index >= total {
                    return Err(internal("algebraic root index exceeds real root count"));
                }
                let new_index = total - 1 - *index;
                let new_l = u.negate(context)?;
                let new_u = l.negate(context)?;
                let result = Self::from_repr(RealAlgebraicRepr::Irrational {
                    minpoly: neg_poly,
                    index: new_index,
                    interval: (new_l, new_u),
                });
                result.check(context)?;
                Ok(result)
            }
        }
    }

    /// Exact multiplicative inverse $1/\alpha$.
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

    fn reciprocal_inner(&self, context: &mut Context) -> Result<Self> {
        if self.is_zero() == Evidence::Proved {
            return Err(Error::new(
                FaultKind::DivisionByZero,
                None,
                "division by zero",
            ));
        }
        self.check(context)?;
        match &self.repr {
            RealAlgebraicRepr::Rational(q) => Self::from_rational(&q.inverse(context)?, context),
            RealAlgebraicRepr::Irrational {
                minpoly,
                interval: (l, u),
                ..
            } => {
                let ring = PolynomialRing::new(Rationals, "x", context)?;
                let rec_poly = reciprocal_polynomial(&ring, minpoly, context)?;
                let (al, au) = narrow_away_from_zero(minpoly, l, u, context)?;
                let inv_l = au.inverse(context)?;
                let inv_u = al.inverse(context)?;
                let sturm = Sturm::new(&rec_poly, context)?;
                let in_interval = sturm.closed_count(Some(&inv_l), Some(&inv_u), context)?;
                if in_interval != 1 {
                    return Err(internal(
                        "reciprocal minimal polynomial does not isolate a unique root",
                    ));
                }
                let new_index = sturm.closed_count(None, Some(&inv_l), context)?;
                let result = Self::from_repr(RealAlgebraicRepr::Irrational {
                    minpoly: rec_poly,
                    index: new_index,
                    interval: (inv_l, inv_u),
                });
                result.check(context)?;
                Ok(result)
            }
        }
    }

    /// Exact sum $\alpha + \beta$.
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

    fn add_inner(&self, other: &Self, context: &mut Context) -> Result<Self> {
        self.check(context)?;
        other.check(context)?;
        match (&self.repr, &other.repr) {
            (RealAlgebraicRepr::Rational(a), RealAlgebraicRepr::Rational(b)) => {
                Self::from_rational(&a.add(b, context)?, context)
            }
            (RealAlgebraicRepr::Irrational { .. }, RealAlgebraicRepr::Rational(q)) => {
                shift_irrational(self, q, context)
            }
            (RealAlgebraicRepr::Rational(q), RealAlgebraicRepr::Irrational { .. }) => {
                shift_irrational(other, q, context)
            }
            (
                RealAlgebraicRepr::Irrational {
                    minpoly: p,
                    interval: (la, ua),
                    ..
                },
                RealAlgebraicRepr::Irrational {
                    minpoly: q,
                    interval: (lb, ub),
                    ..
                },
            ) => add_irrationals(p, la, ua, q, lb, ub, context),
        }
    }

    /// Exact difference $\alpha - \beta$.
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

    fn subtract_inner(&self, other: &Self, context: &mut Context) -> Result<Self> {
        self.check(context)?;
        other.check(context)?;
        match (&self.repr, &other.repr) {
            (RealAlgebraicRepr::Rational(a), RealAlgebraicRepr::Rational(b)) => {
                Self::from_rational(&a.subtract(b, context)?, context)
            }
            _ => {
                let neg = other.negate_inner(context)?;
                self.add_inner(&neg, context)
            }
        }
    }

    /// Exact product $\alpha \cdot \beta$.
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

    fn multiply_inner(&self, other: &Self, context: &mut Context) -> Result<Self> {
        self.check(context)?;
        other.check(context)?;
        match (&self.repr, &other.repr) {
            (RealAlgebraicRepr::Rational(a), RealAlgebraicRepr::Rational(b)) => {
                Self::from_rational(&a.multiply(b, context)?, context)
            }
            (RealAlgebraicRepr::Irrational { .. }, RealAlgebraicRepr::Rational(q)) => {
                scale_irrational(self, q, context)
            }
            (RealAlgebraicRepr::Rational(q), RealAlgebraicRepr::Irrational { .. }) => {
                scale_irrational(other, q, context)
            }
            (
                RealAlgebraicRepr::Irrational {
                    minpoly: p,
                    interval: (la, ua),
                    ..
                },
                RealAlgebraicRepr::Irrational {
                    minpoly: q,
                    interval: (lb, ub),
                    ..
                },
            ) => multiply_irrationals(p, la, ua, q, lb, ub, context),
        }
    }

    /// Exact quotient $\alpha / \beta$.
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

    fn divide_inner(&self, other: &Self, context: &mut Context) -> Result<Self> {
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
            (RealAlgebraicRepr::Rational(a), RealAlgebraicRepr::Rational(b)) => {
                Self::from_rational(&a.divide(b, context)?, context)
            }
            (RealAlgebraicRepr::Irrational { .. }, RealAlgebraicRepr::Rational(b)) => {
                let inv = b.inverse(context)?;
                scale_irrational(self, &inv, context)
            }
            _ => {
                let inv = other.reciprocal_inner(context)?;
                self.multiply_inner(&inv, context)
            }
        }
    }

    /// Exact integer power $\alpha^e$ with the convention $0^0 = 1$.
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

    fn power_inner(&self, exponent: i64, context: &mut Context) -> Result<Self> {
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

        if let RealAlgebraicRepr::Rational(q) = &self.repr {
            return Self::from_rational(&q.power(exponent, context)?, context);
        }

        let mut base = if exponent < 0 {
            self.reciprocal_inner(context)?
        } else {
            self.clone()
        };
        let mut acc = Self::from_rational(&Rational::from(1_i64), context)?;
        let mut exp = abs_exp;
        while exp > 0 {
            context.charge(1)?;
            if exp & 1 == 1 {
                acc = acc.multiply_inner(&base, context)?;
            }
            exp >>= 1;
            if exp > 0 {
                base = base.multiply_inner(&base, context)?;
            }
        }
        Ok(acc)
    }

    /// Real $n$-th root $\sqrt[n]{\alpha}$ on the real branch:
    ///
    /// - odd $n \ge 1$ preserves the sign of $\alpha$;
    /// - even $n \ge 2$ returns the unique nonnegative real $n$-th root for
    ///   $\alpha \ge 0$ and rejects $\alpha < 0$ with `Fault(OutsideDomain)`;
    /// - $n = 0$ is rejected with `Fault(OutsideDomain)`.
    ///
    /// # Errors
    ///
    /// Returns `Fault(OutsideDomain)` when `degree == 0` or when `degree` is
    /// even and `self < 0`, `ResourceLimit` when `degree > max_exponent` or
    /// other limits are exceeded, `Cancelled` or `DeadlineExceeded` on request
    /// interruption, and `Fault(Internal)` if an internal invariant fails.
    pub fn nth_root(&self, degree: u64, context: &mut Context) -> Result<Self> {
        let mark = context.mark();
        let result = self.nth_root_inner(degree, context);
        context.restore(mark);
        result
    }

    fn nth_root_inner(&self, degree: u64, context: &mut Context) -> Result<Self> {
        self.check(context)?;
        if degree == 0 {
            return Err(Error::new(
                FaultKind::OutsideDomain,
                None,
                "radical degree must be at least 1",
            ));
        }
        context.check_width_at(LimitField::Exponent, DEGREE_WIDTH, Some(degree), None)?;

        if degree == 1 || self.is_zero() == Evidence::Proved {
            context.charge(1)?;
            return Ok(self.clone());
        }

        let sgn = self.sign(context)?;
        if sgn == Ordering::Less {
            if degree.is_multiple_of(2) {
                return Err(Error::new(
                    FaultKind::OutsideDomain,
                    None,
                    "even real root of negative algebraic number is outside the real domain",
                ));
            }
            let pos = self.negate_inner(context)?;
            let pos_root = pos.nth_root_positive(degree, context)?;
            return pos_root.negate_inner(context);
        }

        self.nth_root_positive(degree, context)
    }

    /// Positive real `degree`-th root (`degree >= 2`) for strictly positive `self`.
    fn nth_root_positive(&self, degree: u64, context: &mut Context) -> Result<Self> {
        let ring = PolynomialRing::new(Rationals, "x", context)?;
        match &self.repr {
            RealAlgebraicRepr::Rational(q) => {
                let x = ring.generator(context)?;
                let x_n = ring.power(&x, degree, context)?;
                let c = ring.constant(q, context)?;
                let poly = ring.subtract(&x_n, &c, context)?;
                let lower = Rational::from(0_i64);
                let upper = q.add(&Rational::from(1_i64), context)?;
                canonicalize_from_poly_and_interval(&ring, &poly, &lower, &upper, context)
            }
            RealAlgebraicRepr::Irrational {
                minpoly,
                interval: (l, u),
                ..
            } => {
                let Some(d) = minpoly.degree() else {
                    return Err(internal("irrational algebraic number has zero minpoly"));
                };
                let prod_deg = d.checked_mul(degree);
                context.check_width_at(LimitField::Exponent, DEGREE_WIDTH, prod_deg, None)?;
                let composed = substitute_monomial_power(&ring, minpoly, degree, context)?;
                let sqf = squarefree_part(&ring, &composed, context)?;
                let sturm = Sturm::new(&sqf, context)?;

                let (mut al, mut au) = narrow_away_from_zero(minpoly, l, u, context)?;
                if !al.is_positive() {
                    return Err(internal(
                        "positive irrational narrowed to non-positive interval",
                    ));
                }
                let mut a_left: Option<Ordering> = None;

                let mut rl = Rational::from(0_i64);
                let mut ru = au.add(&Rational::from(1_i64), context)?;
                let degree_i64 = i64::try_from(degree)
                    .map_err(|_| internal("checked radical degree exceeds i64::MAX"))?;

                loop {
                    context.charge(1)?;
                    let low_zero = sturm.evaluate_base_sign(&rl, context)? == Ordering::Equal;
                    let high_zero = sturm.evaluate_base_sign(&ru, context)? == Ordering::Equal;
                    if !low_zero && !high_zero {
                        let count = sturm.closed_count(Some(&rl), Some(&ru), context)?;
                        if count == 0 {
                            return Err(internal("nth_root interval contains no real root"));
                        }
                        if count == 1 {
                            break;
                        }
                    }

                    let mid = midpoint(&rl, &ru, context)?;
                    let mid_pow = mid.power(degree_i64, context)?;
                    loop {
                        context.charge(1)?;
                        if mid_pow.compare(&al, context)? != Ordering::Greater {
                            rl = mid;
                            break;
                        }
                        if mid_pow.compare(&au, context)? != Ordering::Less {
                            ru = mid;
                            break;
                        }
                        a_left = Some(bisect_irreducible(
                            minpoly, &mut al, &mut au, a_left, context,
                        )?);
                    }
                    let temp = al
                        .storage()
                        .saturating_add(au.storage())
                        .saturating_add(rl.storage())
                        .saturating_add(ru.storage());
                    context.check_storage(temp, LimitScope::Temporary)?;
                }

                canonicalize_from_poly_and_interval(&ring, &sqf, &rl, &ru, context)
            }
        }
    }
}

/// Computes the monic polynomial $(-1)^d m(-x)$ for monic $m$ of degree $d$.
pub(in crate::real_roots) fn negate_polynomial(
    ring: &PolynomialRing<Rationals>,
    poly: &Polynomial<Rationals>,
    context: &mut Context,
) -> Result<Polynomial<Rationals>> {
    let Some(deg) = poly.degree() else {
        return Err(internal("negate_polynomial called on zero polynomial"));
    };
    let x = ring.generator(context)?;
    let degrees = poly.degrees();
    let coeffs = poly.coefficients();
    let mut acc = ring.zero(context)?;
    let mut i = 0_usize;
    while i < degrees.len() {
        context.charge(1)?;
        let k = degrees[i];
        let flip = (deg - k) & 1 == 1;
        let coeff = if flip {
            coeffs[i].negate(context)?
        } else {
            coeffs[i].clone()
        };
        let c_poly = ring.constant(&coeff, context)?;
        let term = if k == 0 {
            c_poly
        } else {
            let x_k = ring.power(&x, k, context)?;
            ring.multiply(&c_poly, &x_k, context)?
        };
        acc = ring.add(&acc, &term, context)?;
        i += 1;
    }
    Ok(acc)
}

/// Computes the monic reciprocal polynomial $c_0^{-1} x^d m(1/x)$ for an
/// irreducible polynomial $m$ of degree $d \ge 2$ (so $c_0 = m(0) \neq 0$).
pub(in crate::real_roots) fn reciprocal_polynomial(
    ring: &PolynomialRing<Rationals>,
    poly: &Polynomial<Rationals>,
    context: &mut Context,
) -> Result<Polynomial<Rationals>> {
    let Some(deg) = poly.degree() else {
        return Err(internal("reciprocal_polynomial called on zero polynomial"));
    };
    let degrees = poly.degrees();
    let coeffs = poly.coefficients();
    if degrees.first() != Some(&0) {
        return Err(internal(
            "irreducible degree >= 2 polynomial has zero constant term",
        ));
    }
    let c0_inv = coeffs[0].inverse(context)?;
    let x = ring.generator(context)?;
    let mut acc = ring.zero(context)?;
    let mut i = 0_usize;
    while i < degrees.len() {
        context.charge(1)?;
        let new_deg = deg - degrees[i];
        let scaled = coeffs[i].multiply(&c0_inv, context)?;
        let c_poly = ring.constant(&scaled, context)?;
        let term = if new_deg == 0 {
            c_poly
        } else {
            let x_k = ring.power(&x, new_deg, context)?;
            ring.multiply(&c_poly, &x_k, context)?
        };
        acc = ring.add(&acc, &term, context)?;
        i += 1;
    }
    Ok(acc)
}

/// Shifts an irrational algebraic number by a rational $q$: $\alpha + q$.
fn shift_irrational(
    value: &RealAlgebraic,
    q: &Rational,
    context: &mut Context,
) -> Result<RealAlgebraic> {
    if q.is_zero() {
        context.charge(1)?;
        return Ok(value.clone());
    }
    let RealAlgebraicRepr::Irrational {
        minpoly,
        index,
        interval: (l, u),
    } = &value.repr
    else {
        return Err(internal("shift_irrational called on rational"));
    };
    let ring = PolynomialRing::new(Rationals, "x", context)?;
    let x = ring.generator(context)?;
    let q_poly = ring.constant(q, context)?;
    let x_minus_q = ring.subtract(&x, &q_poly, context)?;
    let shifted = horner_compose(&ring, minpoly, &x_minus_q, context)?;
    let new_l = l.add(q, context)?;
    let new_u = u.add(q, context)?;
    let result = RealAlgebraic::from_repr(RealAlgebraicRepr::Irrational {
        minpoly: shifted,
        index: *index,
        interval: (new_l, new_u),
    });
    result.check(context)?;
    Ok(result)
}

/// Scales an irrational algebraic number by a rational $q$: $q \cdot \alpha$.
fn scale_irrational(
    value: &RealAlgebraic,
    q: &Rational,
    context: &mut Context,
) -> Result<RealAlgebraic> {
    if q.is_zero() {
        return RealAlgebraic::from_rational(&Rational::from(0_i64), context);
    }
    if q == &Rational::from(1_i64) {
        context.charge(1)?;
        return Ok(value.clone());
    }
    if q == &Rational::from(-1_i64) {
        return value.negate_inner(context);
    }
    let RealAlgebraicRepr::Irrational {
        minpoly,
        index,
        interval: (l, u),
    } = &value.repr
    else {
        return Err(internal("scale_irrational called on rational"));
    };
    let Some(deg) = minpoly.degree() else {
        return Err(internal("irrational algebraic number has zero minpoly"));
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

    let (new_index, new_l, new_u) = if q.is_positive() {
        (*index, l.multiply(q, context)?, u.multiply(q, context)?)
    } else {
        let sturm = Sturm::new(minpoly, context)?;
        let total = sturm.closed_count(None, None, context)?;
        if *index >= total {
            return Err(internal("algebraic root index exceeds real root count"));
        }
        (
            total - 1 - *index,
            u.multiply(q, context)?,
            l.multiply(q, context)?,
        )
    };

    let result = RealAlgebraic::from_repr(RealAlgebraicRepr::Irrational {
        minpoly: acc,
        index: new_index,
        interval: (new_l, new_u),
    });
    result.check(context)?;
    Ok(result)
}

/// Adds two irrational real algebraic numbers using the composed sum resultant
/// $R(x) = \mathrm{Res}_y(p(y), q(x - y))$ via [`subresultant_resultant`],
/// square-free reduction via [`yun_squarefree`], adaptive interval refinement,
/// and canonicalization via `factor_univariate`.
fn add_irrationals(
    p: &Polynomial<Rationals>,
    la: &Rational,
    ua: &Rational,
    q: &Polynomial<Rationals>,
    lb: &Rational,
    ub: &Rational,
    context: &mut Context,
) -> Result<RealAlgebraic> {
    let (Some(d), Some(e)) = (p.degree(), q.degree()) else {
        return Err(internal("irrational algebraic number has zero minpoly"));
    };
    let prod_deg = d.checked_mul(e);
    context.check_width_at(LimitField::Exponent, DEGREE_WIDTH, prod_deg, None)?;
    let n = usize::try_from(prod_deg.ok_or_else(|| internal("resultant degree overflow"))?)
        .map_err(|_| internal("resultant degree exceeds usize"))?;

    let ring_y = PolynomialRing::new(Rationals, "y", context)?;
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
        let q_shifted = horner_compose(&ring_y, q, &x0_minus_y, context)?;
        let val = subresultant_resultant(&ring_y, p, &q_shifted, context)?;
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
            "sum resultant polynomial did not attain expected degree",
        ));
    }

    let sqf = squarefree_part(&ring_x, &resultant_poly, context)?;
    let sturm = Sturm::new(&sqf, context)?;

    let mut al = la.clone();
    let mut au = ua.clone();
    let mut bl = lb.clone();
    let mut bu = ub.clone();
    let mut a_left: Option<Ordering> = None;
    let mut b_left: Option<Ordering> = None;

    let (sum_l, sum_u) = loop {
        context.charge(1)?;
        let sl = al.add(&bl, context)?;
        let su = au.add(&bu, context)?;
        let low_zero = sturm.evaluate_base_sign(&sl, context)? == Ordering::Equal;
        let high_zero = sturm.evaluate_base_sign(&su, context)? == Ordering::Equal;
        if !low_zero && !high_zero {
            let count = sturm.closed_count(Some(&sl), Some(&su), context)?;
            if count == 0 {
                return Err(internal("sum resultant interval contains no real root"));
            }
            if count == 1 {
                break (sl, su);
            }
        }
        a_left = Some(bisect_irreducible(p, &mut al, &mut au, a_left, context)?);
        b_left = Some(bisect_irreducible(q, &mut bl, &mut bu, b_left, context)?);
        let temp = al
            .storage()
            .saturating_add(au.storage())
            .saturating_add(bl.storage())
            .saturating_add(bu.storage());
        context.check_storage(temp, LimitScope::Temporary)?;
    };

    canonicalize_from_poly_and_interval(&ring_x, &sqf, &sum_l, &sum_u, context)
}

/// Multiplies two irrational real algebraic numbers using the composed product
/// resultant $R(x) = \mathrm{Res}_y(p(y), y^e q(x / y))$ via
/// [`subresultant_resultant`], square-free reduction via [`yun_squarefree`],
/// adaptive interval refinement, and canonicalization via `factor_univariate`.
fn multiply_irrationals(
    p: &Polynomial<Rationals>,
    la: &Rational,
    ua: &Rational,
    q: &Polynomial<Rationals>,
    lb: &Rational,
    ub: &Rational,
    context: &mut Context,
) -> Result<RealAlgebraic> {
    let (Some(d), Some(e)) = (p.degree(), q.degree()) else {
        return Err(internal("irrational algebraic number has zero minpoly"));
    };
    let prod_deg = d.checked_mul(e);
    context.check_width_at(LimitField::Exponent, DEGREE_WIDTH, prod_deg, None)?;
    let n = usize::try_from(prod_deg.ok_or_else(|| internal("resultant degree overflow"))?)
        .map_err(|_| internal("resultant degree exceeds usize"))?;

    let ring_y = PolynomialRing::new(Rationals, "y", context)?;

    let sample_count = u64::try_from(n + 1).map_err(|_| internal("sample count exceeds u64"))?;
    context.check_storage(Storage::new(sample_count, 0), LimitScope::Temporary)?;
    let mut xs = Vec::with_capacity(n + 1);
    let mut ys = Vec::with_capacity(n + 1);
    let mut sample_storage = Storage::ZERO;
    let mut k = 0_usize;
    while k <= n {
        context.charge(1)?;
        let x0 = sample_point(k);
        let q_scaled = product_slice_poly(&ring_y, q, e, &x0, context)?;
        let val = subresultant_resultant(&ring_y, p, &q_scaled, context)?;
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
            "product resultant polynomial did not attain expected degree",
        ));
    }

    let sqf = squarefree_part(&ring_x, &resultant_poly, context)?;
    let sturm = Sturm::new(&sqf, context)?;

    let (mut al, mut au) = narrow_away_from_zero(p, la, ua, context)?;
    let (mut bl, mut bu) = narrow_away_from_zero(q, lb, ub, context)?;
    let mut a_left: Option<Ordering> = None;
    let mut b_left: Option<Ordering> = None;

    let (prod_l, prod_u) = loop {
        context.charge(1)?;
        let (pl, pu) = product_interval(&al, &au, &bl, &bu, context)?;
        let low_zero = sturm.evaluate_base_sign(&pl, context)? == Ordering::Equal;
        let high_zero = sturm.evaluate_base_sign(&pu, context)? == Ordering::Equal;
        if !low_zero && !high_zero {
            let count = sturm.closed_count(Some(&pl), Some(&pu), context)?;
            if count == 0 {
                return Err(internal("product resultant interval contains no real root"));
            }
            if count == 1 {
                break (pl, pu);
            }
        }
        a_left = Some(bisect_irreducible(p, &mut al, &mut au, a_left, context)?);
        b_left = Some(bisect_irreducible(q, &mut bl, &mut bu, b_left, context)?);
        let temp = al
            .storage()
            .saturating_add(au.storage())
            .saturating_add(bl.storage())
            .saturating_add(bu.storage());
        context.check_storage(temp, LimitScope::Temporary)?;
    };

    canonicalize_from_poly_and_interval(&ring_x, &sqf, &prod_l, &prod_u, context)
}

/// Builds $Q_{x_0}(y) = y^e q(x_0 / y) = \sum_{j=0}^e (q_j x_0^j) y^{e - j}$.
pub(in crate::real_roots) fn product_slice_poly(
    ring: &PolynomialRing<Rationals>,
    q: &Polynomial<Rationals>,
    e: u64,
    x0: &Rational,
    context: &mut Context,
) -> Result<Polynomial<Rationals>> {
    let y = ring.generator(context)?;
    let degrees = q.degrees();
    let coeffs = q.coefficients();
    let mut acc = ring.zero(context)?;
    let mut i = 0_usize;
    while i < degrees.len() {
        context.charge(1)?;
        let j = degrees[i];
        let j_i64 = i64::try_from(j).map_err(|_| internal("polynomial degree exceeds i64::MAX"))?;
        let x0_pow = x0.power(j_i64, context)?;
        if !x0_pow.is_zero() {
            let coeff = coeffs[i].multiply(&x0_pow, context)?;
            let c_poly = ring.constant(&coeff, context)?;
            let y_deg = e - j;
            let term = if y_deg == 0 {
                c_poly
            } else {
                let y_pow = ring.power(&y, y_deg, context)?;
                ring.multiply(&c_poly, &y_pow, context)?
            };
            acc = ring.add(&acc, &term, context)?;
        }
        i += 1;
    }
    Ok(acc)
}

/// Evaluates `poly(inner)` in `ring` iteratively by sparse Horner evaluation.
pub(in crate::real_roots) fn horner_compose(
    ring: &PolynomialRing<Rationals>,
    poly: &Polynomial<Rationals>,
    inner: &Polynomial<Rationals>,
    context: &mut Context,
) -> Result<Polynomial<Rationals>> {
    let degrees = poly.degrees();
    let coeffs = poly.coefficients();
    let Some(&top_deg) = degrees.last() else {
        return ring.zero(context);
    };
    let mut acc = ring.constant(&coeffs[coeffs.len() - 1], context)?;
    let mut prev_deg = top_deg;
    let mut idx = coeffs.len() - 1;
    while idx > 0 {
        idx -= 1;
        context.charge(1)?;
        let deg = degrees[idx];
        let gap = prev_deg - deg;
        let factor = ring.power(inner, gap, context)?;
        acc = ring.multiply(&acc, &factor, context)?;
        let c_poly = ring.constant(&coeffs[idx], context)?;
        acc = ring.add(&acc, &c_poly, context)?;
        prev_deg = deg;
    }
    if prev_deg > 0 {
        let factor = ring.power(inner, prev_deg, context)?;
        acc = ring.multiply(&acc, &factor, context)?;
    }
    Ok(acc)
}

/// Builds $m(x^n) = \sum c_j x^{j \cdot n}$ in `ring`.
pub(in crate::real_roots) fn substitute_monomial_power(
    ring: &PolynomialRing<Rationals>,
    poly: &Polynomial<Rationals>,
    n: u64,
    context: &mut Context,
) -> Result<Polynomial<Rationals>> {
    let x = ring.generator(context)?;
    let degrees = poly.degrees();
    let coeffs = poly.coefficients();
    let mut acc = ring.zero(context)?;
    let mut i = 0_usize;
    while i < degrees.len() {
        context.charge(1)?;
        let new_deg = degrees[i]
            .checked_mul(n)
            .ok_or_else(|| internal("substituted degree overflow"))?;
        let c_poly = ring.constant(&coeffs[i], context)?;
        let term = if new_deg == 0 {
            c_poly
        } else {
            let x_pow = ring.power(&x, new_deg, context)?;
            ring.multiply(&c_poly, &x_pow, context)?
        };
        acc = ring.add(&acc, &term, context)?;
        i += 1;
    }
    Ok(acc)
}

/// Computes the monic square-free part $\mathrm{sqf}(f) = \prod f_i$ via
/// [`yun_squarefree`].
pub(in crate::real_roots) fn squarefree_part(
    ring: &PolynomialRing<Rationals>,
    poly: &Polynomial<Rationals>,
    context: &mut Context,
) -> Result<Polynomial<Rationals>> {
    let decomp = yun_squarefree(ring, poly, context)?;
    let mut acc = ring.one(context)?;
    for entry in decomp.factors() {
        context.charge(1)?;
        acc = ring.multiply(&acc, entry.factor(), context)?;
    }
    Ok(acc)
}

/// Small centered integer sample sequence `0, 1, -1, 2, -2, ...` to keep
/// interpolation bit lengths minimal.
pub(in crate::real_roots) fn sample_point(k: usize) -> Rational {
    if k == 0 {
        return Rational::from(0_i64);
    }
    let mag = (k.div_ceil(2)) as i64;
    if k & 1 == 1 {
        Rational::from(mag)
    } else {
        Rational::from(-mag)
    }
}

/// Exact Newton divided-difference interpolation over $\mathbb{Q}$ recovering
/// the unique polynomial of degree $\le n$ passing through `(xs[k], ys[k])`.
pub(in crate::real_roots) fn newton_interpolate(
    ring: &PolynomialRing<Rationals>,
    xs: &[Rational],
    ys: &[Rational],
    context: &mut Context,
) -> Result<Polynomial<Rationals>> {
    if xs.is_empty() || xs.len() != ys.len() {
        return Err(internal("invalid interpolation node table"));
    }
    let count = xs.len();
    let mut table = ys.to_vec();
    let mut j = 1_usize;
    while j < count {
        let mut i = count - 1;
        while i >= j {
            context.charge(1)?;
            let num = table[i].subtract(&table[i - 1], context)?;
            let den = xs[i].subtract(&xs[i - j], context)?;
            table[i] = num.divide(&den, context)?;
            if i == j {
                break;
            }
            i -= 1;
        }
        let mut temp = Storage::ZERO;
        for v in &table {
            temp = temp.saturating_add(v.storage());
        }
        context.check_storage(temp, LimitScope::Temporary)?;
        j += 1;
    }

    let x = ring.generator(context)?;
    let mut acc = ring.constant(&table[count - 1], context)?;
    let mut idx = count - 1;
    while idx > 0 {
        idx -= 1;
        context.charge(1)?;
        let node = ring.constant(&xs[idx], context)?;
        let factor = ring.subtract(&x, &node, context)?;
        acc = ring.multiply(&acc, &factor, context)?;
        let c = ring.constant(&table[idx], context)?;
        acc = ring.add(&acc, &c, context)?;
    }
    Ok(acc)
}

/// Narrows an isolating interval `(lower, upper)` of an irrational root of
/// `minpoly` until $0 \notin [\text{lower}, \text{upper}]$.
pub(in crate::real_roots) fn narrow_away_from_zero(
    minpoly: &Polynomial<Rationals>,
    lower: &Rational,
    upper: &Rational,
    context: &mut Context,
) -> Result<(Rational, Rational)> {
    let mut al = lower.clone();
    let mut au = upper.clone();
    let mut left_sign: Option<Ordering> = None;
    while !al.is_positive() && !au.is_negative() {
        left_sign = Some(bisect_irreducible(
            minpoly, &mut al, &mut au, left_sign, context,
        )?);
        let temp = al.storage().saturating_add(au.storage());
        context.check_storage(temp, LimitScope::Temporary)?;
    }
    Ok((al, au))
}

/// Computes the exact strict open product interval `(min, max)` of two
/// sign-definite open intervals `(al, au)` and `(bl, bu)`.
fn product_interval(
    al: &Rational,
    au: &Rational,
    bl: &Rational,
    bu: &Rational,
    context: &mut Context,
) -> Result<(Rational, Rational)> {
    let corners = [
        al.multiply(bl, context)?,
        al.multiply(bu, context)?,
        au.multiply(bl, context)?,
        au.multiply(bu, context)?,
    ];
    let mut min_val = corners[0].clone();
    let mut max_val = corners[0].clone();
    let mut idx = 1_usize;
    while idx < corners.len() {
        if corners[idx].compare(&min_val, context)? == Ordering::Less {
            min_val = corners[idx].clone();
        }
        if corners[idx].compare(&max_val, context)? == Ordering::Greater {
            max_val = corners[idx].clone();
        }
        idx += 1;
    }
    Ok((min_val, max_val))
}
