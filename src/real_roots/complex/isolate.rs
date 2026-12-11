//! Complex root isolation over $\mathbb{Q}[x]$ via the argument principle,
//! subresultant Sturm sequences, Cauchy bounds, and Mahler–Landau separation
//! bands.
//!
//! All algorithms are strictly iterative (explicit heap worklists, no native
//! recursion), use exact integer and rational arithmetic without floating-point
//! operations or `unsafe` code, build no polynomial of degree above $\deg m$,
//! and never compute $d^2$-degree projections.

use std::cmp::Ordering;

use crate::algebra::yun_squarefree;
use crate::coefficient::{ExactDivision, Integers, Rationals, RingQuotient};
use crate::context::{Storage, StorageCost};
use crate::number::{Integer, Rational};
use crate::polynomial::{Polynomial, PolynomialRing};
use crate::{Context, LimitField, LimitScope, Result};

use super::super::sign::{evaluate_integer_poly_sign, integer_power};
use super::super::sturm::{
    IntegerPoly, Sturm, cauchy_power_of_two_bound, divide_by_positive_content, internal, midpoint,
    positive_content, subtract_shifted_scaled, to_primitive_integer_poly,
};
use super::ComplexRect;

/// Orientation of an axis-aligned line in the complex plane.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum LineKind {
    /// Horizontal line $z(t) = t + i y_0$ parameterized by $t = \mathrm{Re}(z)$.
    Horizontal,
    /// Vertical line $z(t) = x_0 + i t$ parameterized by $t = \mathrm{Im}(z)$.
    Vertical,
}

/// Signed subresultant Sturm sequence for the restriction $f(z(t)) = A(t) + i B(t)$
/// of a nonzero polynomial $f \in \mathbb{Z}[z]$ to an axis-aligned line.
///
/// Both `a` and `b` are primitive integer polynomials (when nonzero) scaled by
/// strictly positive factors so all signs and roots on the line are preserved.
pub(super) struct LineRestriction {
    /// Primitive real part $A(t)$, or `None` when $A(t) \equiv 0$.
    a: Option<IntegerPoly>,
    /// Primitive imaginary part $B(t)$, or `None` when $B(t) \equiv 0$.
    b: Option<IntegerPoly>,
    /// Signed subresultant Sturm sequence `[P_0, P_1, ..., P_m]` when both $A$
    /// and $B$ are nonzero; `P_0 = A`, `P_1 = B`, and `P_m` is proportional to
    /// $\gcd(A, B)$.
    sturm_seq: Vec<IntegerPoly>,
    /// Cached square-free Sturm sequence of the common factor $\gcd(A, B)$ when
    /// it has positive degree (`None` when $\gcd(A, B)$ is constant, guaranteeing
    /// the entire line is root-free).
    gcd_sturm: Option<Sturm>,
}

/// Outcome of computing the quarter-turn winding contribution of an edge or
/// the total root count of a rectangle.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum WindingOutcome {
    /// The boundary is root-free and the exact integer count (quarter-turns for
    /// a single edge, or root count for a closed rectangle) was computed.
    Count(i64),
    /// At least one root of the polynomial lies on the edge or rectangle boundary.
    RootOnBoundary,
}

impl LineRestriction {
    /// Restricts the primitive integer polynomial `poly` ($f \in \mathbb{Z}[z]$)
    /// to either $z(t) = t + i c$ (`Horizontal`) or $z(t) = c + i t$ (`Vertical`),
    /// builds its signed subresultant Sturm sequence, and prepares a root-on-line
    /// detector whenever $\deg \gcd(A, B) \ge 1$.
    pub(super) fn build(
        poly: &IntegerPoly,
        kind: LineKind,
        coord: &Rational,
        context: &mut Context,
    ) -> Result<Self> {
        let (a, b) = restrict_integer_poly_to_line(poly, kind, coord, context)?;
        match (&a, &b) {
            (None, None) => Err(internal(
                "nonzero polynomial vanished identically on a line",
            )),
            (Some(only), None) | (None, Some(only)) => {
                let gcd_sturm = if only.degree()? >= 1 {
                    Some(sturm_from_integer_poly(only, context)?)
                } else {
                    None
                };
                Ok(Self {
                    a,
                    b,
                    sturm_seq: Vec::new(),
                    gcd_sturm,
                })
            }
            (Some(a_poly), Some(b_poly)) => {
                let sturm_seq = build_subresultant_sturm_pair(a_poly, b_poly, context)?;
                let last = sturm_seq
                    .last()
                    .ok_or_else(|| internal("empty subresultant Sturm sequence"))?;
                let gcd_sturm = if last.degree()? >= 1 {
                    Some(sturm_from_integer_poly(last, context)?)
                } else {
                    None
                };
                Ok(Self {
                    a,
                    b,
                    sturm_seq,
                    gcd_sturm,
                })
            }
        }
    }

    /// Returns `true` iff the polynomial has at least one root on this line with
    /// parameter $t \in [t_0, t_1]$ (closed interval, $t_0 \le t_1$).
    pub(super) fn has_root_on_closed_segment(
        &self,
        t0: &Rational,
        t1: &Rational,
        context: &mut Context,
    ) -> Result<bool> {
        let Some(gcd_sturm) = &self.gcd_sturm else {
            return Ok(false);
        };
        let count = gcd_sturm.closed_count(Some(t0), Some(t1), context)?;
        Ok(count > 0)
    }

    /// Computes the exact signed quarter-turn winding contribution $\Delta(E)$
    /// along the directed segment from $t_0$ to $t_1$ ($t_0 < t_1$, increasing
    /// $t$), returning `RootOnBoundary` if a root of $f$ lies on $[t_0, t_1]$.
    ///
    /// By Eisermann's algebraic winding formula, for $f(z(t)) = A(t) + i B(t)$
    /// with no common zero on $[t_0, t_1]$:
    /// - if $A \equiv 0$ or $B \equiv 0$, the phase is constant and $\Delta = 0$;
    /// - otherwise $\Delta = 2(V(t_1) - V(t_0)) + \mathbf{1}_{A(t_1)=0} - \mathbf{1}_{A(t_0)=0}$.
    pub(super) fn forward_quarter_turns(
        &self,
        t0: &Rational,
        t1: &Rational,
        context: &mut Context,
    ) -> Result<WindingOutcome> {
        if self.has_root_on_closed_segment(t0, t1, context)? {
            return Ok(WindingOutcome::RootOnBoundary);
        }
        let (Some(a_poly), Some(_)) = (&self.a, &self.b) else {
            // Either A == 0 or B == 0 identically on a root-free segment, so
            // f stays on a single axis ray and contributes 0 winding.
            return Ok(WindingOutcome::Count(0));
        };
        let v0 = sequence_variations(&self.sturm_seq, t0, context)?;
        let v1 = sequence_variations(&self.sturm_seq, t1, context)?;
        let a0_zero =
            i64::from(evaluate_integer_poly_sign(&a_poly.terms, t0, context)? == Ordering::Equal);
        let a1_zero =
            i64::from(evaluate_integer_poly_sign(&a_poly.terms, t1, context)? == Ordering::Equal);
        let delta = 2_i64
            .checked_mul(v1 - v0)
            .and_then(|d| d.checked_add(a1_zero - a0_zero))
            .ok_or_else(|| internal("winding quarter-turn overflow"))?;
        Ok(WindingOutcome::Count(delta))
    }
}

/// Computes the exact number of roots (counted with multiplicity) of the
/// primitive integer polynomial `poly` strictly inside `rect`, or returns
/// `RootOnBoundary` if any root lies on $\partial(\mathrm{rect})$.
pub(super) fn rect_winding_number(
    poly: &IntegerPoly,
    rect: &ComplexRect,
    context: &mut Context,
) -> Result<WindingOutcome> {
    let bottom = LineRestriction::build(poly, LineKind::Horizontal, &rect.im_lo, context)?;
    let right = LineRestriction::build(poly, LineKind::Vertical, &rect.re_hi, context)?;
    let top = LineRestriction::build(poly, LineKind::Horizontal, &rect.im_hi, context)?;
    let left = LineRestriction::build(poly, LineKind::Vertical, &rect.re_lo, context)?;
    rect_winding_from_lines(&bottom, &right, &top, &left, rect, context)
}

/// Computes the exact winding number of `rect` given prebuilt restrictions on
/// its four boundary lines (`bottom`, `right`, `top`, `left`).
pub(super) fn rect_winding_from_lines(
    bottom: &LineRestriction,
    right: &LineRestriction,
    top: &LineRestriction,
    left: &LineRestriction,
    rect: &ComplexRect,
    context: &mut Context,
) -> Result<WindingOutcome> {
    let d_bottom = match bottom.forward_quarter_turns(&rect.re_lo, &rect.re_hi, context)? {
        WindingOutcome::Count(c) => c,
        WindingOutcome::RootOnBoundary => return Ok(WindingOutcome::RootOnBoundary),
    };
    let d_right = match right.forward_quarter_turns(&rect.im_lo, &rect.im_hi, context)? {
        WindingOutcome::Count(c) => c,
        WindingOutcome::RootOnBoundary => return Ok(WindingOutcome::RootOnBoundary),
    };
    let d_top_fwd = match top.forward_quarter_turns(&rect.re_lo, &rect.re_hi, context)? {
        WindingOutcome::Count(c) => c,
        WindingOutcome::RootOnBoundary => return Ok(WindingOutcome::RootOnBoundary),
    };
    let d_left_fwd = match left.forward_quarter_turns(&rect.im_lo, &rect.im_hi, context)? {
        WindingOutcome::Count(c) => c,
        WindingOutcome::RootOnBoundary => return Ok(WindingOutcome::RootOnBoundary),
    };
    let total = d_bottom + d_right - d_top_fwd - d_left_fwd;
    if total < 0 || total % 4 != 0 {
        return Err(internal("invalid algebraic winding number on rectangle"));
    }
    Ok(WindingOutcome::Count(total / 4))
}

/// Computes the exact winding number of `polynomial` (over $\mathbb{Q}[x]$) on
/// `rect`.
pub(super) fn poly_rect_winding_number(
    polynomial: &Polynomial<Rationals>,
    rect: &ComplexRect,
    context: &mut Context,
) -> Result<WindingOutcome> {
    let prim = to_primitive_integer_poly(polynomial, context)?;
    rect_winding_number(&prim, rect, context)
}

/// Computes the Mahler–Landau separation band $c_0 = 2^{-k}$ for a square-free
/// primitive integer polynomial `poly` of degree $d \ge 2$, satisfying
/// $3 \cdot 4^k \ge 4 d^{d+2} \|f\|_2^{2(d-1)}$ so every non-real root $\alpha$
/// satisfies $|\mathrm{Im}(\alpha)| > c_0$.
pub(super) fn mahler_landau_band(poly: &IntegerPoly, context: &mut Context) -> Result<Rational> {
    let d = poly.degree()?;
    if d < 2 {
        return Err(internal("mahler_landau_band requires degree >= 2"));
    }
    let d_int = Integer::from(d);
    let d_bits = d_int.bits();

    // Compute bit-length upper bound for N = ||f||_2^2 = sum a_j^2.
    let mut max_coeff_bits = 0_u64;
    for (_, coeff) in &poly.terms {
        context.charge(1)?;
        let b = coeff.bits();
        if b > max_coeff_bits {
            max_coeff_bits = b;
        }
    }
    let term_count_bits = super::super::sturm::bit_length(poly.terms.len() as u64);
    let n_bits_upper = max_coeff_bits
        .saturating_mul(2)
        .saturating_add(term_count_bits);

    // Check whether exact rhs = 4 * d^(d+2) * N^(d-1) fits comfortably in max_integer_bits.
    let rhs_bits_upper = 2_u64
        .saturating_add(d.saturating_add(2).saturating_mul(d_bits))
        .saturating_add(d.saturating_sub(1).saturating_mul(n_bits_upper));

    let k = if rhs_bits_upper.saturating_add(4) <= context.limits().max_integer_bits {
        // Compute exact N = sum a_j^2 and exact least k with 3 * 4^k >= 4 * d^(d+2) * N^(d-1).
        let mut norm_sq = Integer::from(0_i64);
        for (_, coeff) in &poly.terms {
            context.charge(1)?;
            let sq = coeff.multiply(coeff, context)?;
            norm_sq = norm_sq.add(&sq, context)?;
        }
        let d_pow = integer_power(&d_int, d + 2, context)?;
        let n_pow = integer_power(&norm_sq, d - 1, context)?;
        let rhs = Integer::from(4_i64)
            .multiply(&d_pow, context)?
            .multiply(&n_pow, context)?;

        let three = Integer::from(3_i64);
        let four = Integer::from(4_i64);
        // Initial guess from bit length of rhs.
        let mut k_cand = rhs.bits().saturating_sub(2) / 2;
        let mut lhs = three.multiply(&integer_power(&four, k_cand, context)?, context)?;
        while lhs < rhs {
            context.charge(1)?;
            k_cand = k_cand
                .checked_add(1)
                .ok_or_else(|| internal("Mahler-Landau exponent overflow"))?;
            lhs = lhs.multiply(&four, context)?;
        }
        k_cand
    } else {
        // Sound bit-length bound without constructing the huge integer:
        // 4 * d^(d+2) * N^(d-1) < 2^rhs_bits_upper <= 3 * 4^k for k = ceil(rhs_bits_upper / 2).
        rhs_bits_upper.div_ceil(2)
    };

    context.check(LimitField::IntegerBits, k.saturating_add(1))?;
    let den = integer_power(&Integer::from(2_i64), k, context)?;
    Rational::new(Integer::from(1_i64), den, context)
}

/// Isolates all upper-half-plane non-real roots of a monic irreducible
/// polynomial `minpoly` of degree $d \ge 2$ that is known to have
/// `expected_uhp_count >= 1` roots with $\mathrm{Im}(z) > 0$.
///
/// Returns `expected_uhp_count` pairwise strictly disjoint isolating rectangles
/// with dyadic corners inside $[-B, B] \times [c_0, B]$, each containing a
/// unique root of `minpoly` strictly in its interior.
pub(super) fn isolate_irreducible_upper_half_plane(
    minpoly: &Polynomial<Rationals>,
    expected_uhp_count: usize,
    context: &mut Context,
) -> Result<Vec<ComplexRect>> {
    if expected_uhp_count == 0 {
        return Ok(Vec::new());
    }
    let prim = to_primitive_integer_poly(minpoly, context)?;
    let bound = cauchy_power_of_two_bound(&prim, context)?;
    let neg_bound = bound.negate(context)?;
    let c0 = mahler_landau_band(&prim, context)?;

    let init_rect = ComplexRect {
        re_lo: neg_bound,
        re_hi: bound.clone(),
        im_lo: c0,
        im_hi: bound,
    };

    // Verify exact initial winding number on the guaranteed root-free initial box.
    let init_count = match rect_winding_number(&prim, &init_rect, context)? {
        WindingOutcome::Count(c) => usize::try_from(c)
            .map_err(|_| internal("negative initial upper-half-plane root count"))?,
        WindingOutcome::RootOnBoundary => {
            return Err(internal(
                "initial Cauchy/Mahler-Landau rectangle hit a root on its boundary",
            ));
        }
    };
    if init_count != expected_uhp_count {
        return Err(internal(
            "upper-half-plane winding count disagreed with degree minus real root count",
        ));
    }

    if init_count == 1 {
        return Ok(vec![init_rect]);
    }

    let mut pending: Vec<(ComplexRect, usize)> = vec![(init_rect, init_count)];
    let mut isolated: Vec<ComplexRect> = Vec::with_capacity(expected_uhp_count);

    while let Some((rect, count)) = pending.pop() {
        context.charge(1)?;
        if count == 0 {
            continue;
        }
        if count == 1 {
            isolated.push(rect);
            check_rect_worklist_storage(&pending, &isolated, context)?;
            continue;
        }

        // Quadtree subdivision: pick root-free vertical and horizontal split lines.
        let (x_mid, mid_vert) = find_root_free_split(
            &prim,
            LineKind::Vertical,
            &rect.re_lo,
            &rect.re_hi,
            &rect.im_lo,
            &rect.im_hi,
            context,
        )?;
        let (y_mid, mid_horiz) = find_root_free_split(
            &prim,
            LineKind::Horizontal,
            &rect.im_lo,
            &rect.im_hi,
            &rect.re_lo,
            &rect.re_hi,
            context,
        )?;

        let bottom = LineRestriction::build(&prim, LineKind::Horizontal, &rect.im_lo, context)?;
        let right = LineRestriction::build(&prim, LineKind::Vertical, &rect.re_hi, context)?;
        let top = LineRestriction::build(&prim, LineKind::Horizontal, &rect.im_hi, context)?;
        let left = LineRestriction::build(&prim, LineKind::Vertical, &rect.re_lo, context)?;

        let quads = [
            (
                ComplexRect {
                    re_lo: rect.re_lo.clone(),
                    re_hi: x_mid.clone(),
                    im_lo: rect.im_lo.clone(),
                    im_hi: y_mid.clone(),
                },
                &bottom,
                &mid_vert,
                &mid_horiz,
                &left,
            ),
            (
                ComplexRect {
                    re_lo: x_mid.clone(),
                    re_hi: rect.re_hi.clone(),
                    im_lo: rect.im_lo.clone(),
                    im_hi: y_mid.clone(),
                },
                &bottom,
                &right,
                &mid_horiz,
                &mid_vert,
            ),
            (
                ComplexRect {
                    re_lo: rect.re_lo.clone(),
                    re_hi: x_mid.clone(),
                    im_lo: y_mid.clone(),
                    im_hi: rect.im_hi.clone(),
                },
                &mid_horiz,
                &mid_vert,
                &top,
                &left,
            ),
            (
                ComplexRect {
                    re_lo: x_mid,
                    re_hi: rect.re_hi,
                    im_lo: y_mid,
                    im_hi: rect.im_hi,
                },
                &mid_horiz,
                &right,
                &top,
                &mid_vert,
            ),
        ];

        let mut sum_counts = 0_usize;
        for (sub_rect, b_line, r_line, t_line, l_line) in quads {
            context.charge(1)?;
            let sub_count = match rect_winding_from_lines(
                b_line, r_line, t_line, l_line, &sub_rect, context,
            )? {
                WindingOutcome::Count(c) => {
                    usize::try_from(c).map_err(|_| internal("negative sub-rectangle root count"))?
                }
                WindingOutcome::RootOnBoundary => {
                    return Err(internal(
                        "root-free quadtree split produced a boundary root",
                    ));
                }
            };
            sum_counts = sum_counts
                .checked_add(sub_count)
                .ok_or_else(|| internal("sub-rectangle root count overflow"))?;
            if sub_count == 1 {
                isolated.push(sub_rect);
            } else if sub_count > 1 {
                pending.push((sub_rect, sub_count));
            }
        }
        if sum_counts != count {
            return Err(internal(
                "quadtree sub-rectangle root counts did not sum to parent count",
            ));
        }
        check_rect_worklist_storage(&pending, &isolated, context)?;
    }

    if isolated.len() != expected_uhp_count {
        return Err(internal(
            "quadtree isolation returned wrong number of upper-half-plane roots",
        ));
    }

    // Strictly separate any rectangles that share an edge or corner so every pair
    // has strictly disjoint closures (`re_hi < re_lo` or `im_hi < im_lo`).
    strictly_separate_same_poly_rects(&prim, &mut isolated, context)?;

    Ok(isolated)
}

/// Stateful vertical bisector for a single isolating rectangle of `poly` that
/// caches the fixed horizontal boundaries (`bottom`, `top`) and current `left`
/// vertical line across repeated refinement steps.
pub(super) struct VerticalRefiner<'a> {
    poly: &'a IntegerPoly,
    bottom: LineRestriction,
    top: LineRestriction,
    left: LineRestriction,
}

impl<'a> VerticalRefiner<'a> {
    pub(super) fn new(
        poly: &'a IntegerPoly,
        rect: &ComplexRect,
        context: &mut Context,
    ) -> Result<Self> {
        let bottom = LineRestriction::build(poly, LineKind::Horizontal, &rect.im_lo, context)?;
        let top = LineRestriction::build(poly, LineKind::Horizontal, &rect.im_hi, context)?;
        let left = LineRestriction::build(poly, LineKind::Vertical, &rect.re_lo, context)?;
        Ok(Self {
            poly,
            bottom,
            top,
            left,
        })
    }

    pub(super) fn refine_once(
        &mut self,
        rect: &mut ComplexRect,
        context: &mut Context,
    ) -> Result<()> {
        let (x_mid, mid_vert) = find_root_free_split(
            self.poly,
            LineKind::Vertical,
            &rect.re_lo,
            &rect.re_hi,
            &rect.im_lo,
            &rect.im_hi,
            context,
        )?;
        let left_rect = ComplexRect {
            re_lo: rect.re_lo.clone(),
            re_hi: x_mid.clone(),
            im_lo: rect.im_lo.clone(),
            im_hi: rect.im_hi.clone(),
        };
        match rect_winding_from_lines(
            &self.bottom,
            &mid_vert,
            &self.top,
            &self.left,
            &left_rect,
            context,
        )? {
            WindingOutcome::Count(1) => {
                rect.re_hi = x_mid;
                Ok(())
            }
            WindingOutcome::Count(0) => {
                rect.re_lo = x_mid;
                self.left = mid_vert;
                Ok(())
            }
            WindingOutcome::Count(_) => Err(internal(
                "isolated rectangle did not contain a unique root during vertical split",
            )),
            WindingOutcome::RootOnBoundary => Err(internal(
                "root-free vertical split hit a root on the boundary",
            )),
        }
    }
}

/// Refines a single isolating rectangle `rect` of `poly` (containing a unique
/// root strictly inside `rect`) vertically once, cutting its real-part width
/// with a root-free dyadic split line.
pub(super) fn refine_rect_vertical(
    poly: &IntegerPoly,
    rect: &mut ComplexRect,
    context: &mut Context,
) -> Result<()> {
    let mut refiner = VerticalRefiner::new(poly, rect, context)?;
    refiner.refine_once(rect, context)
}

/// Refines a single isolating rectangle `rect` of `poly` (containing a unique
/// root strictly inside `rect`) horizontally once, cutting its imaginary-part
/// width with a root-free dyadic split line.
pub(super) fn refine_rect_horizontal(
    poly: &IntegerPoly,
    rect: &mut ComplexRect,
    context: &mut Context,
) -> Result<()> {
    let (y_mid, mid_horiz) = find_root_free_split(
        poly,
        LineKind::Horizontal,
        &rect.im_lo,
        &rect.im_hi,
        &rect.re_lo,
        &rect.re_hi,
        context,
    )?;
    let bottom = LineRestriction::build(poly, LineKind::Horizontal, &rect.im_lo, context)?;
    let right = LineRestriction::build(poly, LineKind::Vertical, &rect.re_hi, context)?;
    let left = LineRestriction::build(poly, LineKind::Vertical, &rect.re_lo, context)?;

    let lower_rect = ComplexRect {
        re_lo: rect.re_lo.clone(),
        re_hi: rect.re_hi.clone(),
        im_lo: rect.im_lo.clone(),
        im_hi: y_mid.clone(),
    };
    match rect_winding_from_lines(&bottom, &right, &mid_horiz, &left, &lower_rect, context)? {
        WindingOutcome::Count(1) => {
            rect.im_hi = y_mid;
            Ok(())
        }
        WindingOutcome::Count(0) => {
            rect.im_lo = y_mid;
            Ok(())
        }
        WindingOutcome::Count(_) => Err(internal(
            "isolated rectangle did not contain a unique root during horizontal split",
        )),
        WindingOutcome::RootOnBoundary => Err(internal(
            "root-free horizontal split hit a root on the boundary",
        )),
    }
}

/// Refines a single isolating rectangle `rect` of `poly` in both dimensions
/// (one vertical split followed by one horizontal split).
pub(super) fn refine_rect_both(
    poly: &IntegerPoly,
    rect: &mut ComplexRect,
    context: &mut Context,
) -> Result<()> {
    refine_rect_vertical(poly, rect, context)?;
    refine_rect_horizontal(poly, rect, context)
}

/// Splits `rect` vertically at a known root-free vertical line `x_split`
/// strictly inside `(rect.re_lo, rect.re_hi)`, returning `true` iff the unique
/// root of `poly` lies strictly to the left of `x_split`.
pub(super) fn root_is_left_of_vertical_line(
    poly: &IntegerPoly,
    rect: &ComplexRect,
    x_split: &Rational,
    split_line: &LineRestriction,
    context: &mut Context,
) -> Result<bool> {
    let bottom = LineRestriction::build(poly, LineKind::Horizontal, &rect.im_lo, context)?;
    let top = LineRestriction::build(poly, LineKind::Horizontal, &rect.im_hi, context)?;
    let left = LineRestriction::build(poly, LineKind::Vertical, &rect.re_lo, context)?;
    let left_rect = ComplexRect {
        re_lo: rect.re_lo.clone(),
        re_hi: x_split.clone(),
        im_lo: rect.im_lo.clone(),
        im_hi: rect.im_hi.clone(),
    };
    match rect_winding_from_lines(&bottom, split_line, &top, &left, &left_rect, context)? {
        WindingOutcome::Count(1) => Ok(true),
        WindingOutcome::Count(0) => Ok(false),
        _ => Err(internal(
            "vertical line split did not partition unique root cleanly",
        )),
    }
}

/// Returns `true` iff the closed closures of `a` and `b` are strictly disjoint
/// (i.e. separated by a strict gap in either real or imaginary coordinates).
pub(super) fn rects_strictly_disjoint(
    a: &ComplexRect,
    b: &ComplexRect,
    context: &mut Context,
) -> Result<bool> {
    if a.re_hi.compare(&b.re_lo, context)? == Ordering::Less
        || b.re_hi.compare(&a.re_lo, context)? == Ordering::Less
        || a.im_hi.compare(&b.im_lo, context)? == Ordering::Less
        || b.im_hi.compare(&a.im_lo, context)? == Ordering::Less
    {
        return Ok(true);
    }
    Ok(false)
}

/// Returns `true` iff the open interiors of `a` and `b` overlap.
pub(super) fn rects_open_overlap(
    a: &ComplexRect,
    b: &ComplexRect,
    context: &mut Context,
) -> Result<bool> {
    let re_overlap = a.re_lo.compare(&b.re_hi, context)? == Ordering::Less
        && b.re_lo.compare(&a.re_hi, context)? == Ordering::Less;
    if !re_overlap {
        return Ok(false);
    }
    let im_overlap = a.im_lo.compare(&b.im_hi, context)? == Ordering::Less
        && b.im_lo.compare(&a.im_hi, context)? == Ordering::Less;
    Ok(im_overlap)
}

/// Refines a pair of isolating rectangles belonging to distinct roots until
/// their closed closures are strictly disjoint.
pub(super) fn separate_two_nonreal_rects(
    poly_a: &IntegerPoly,
    rect_a: &mut ComplexRect,
    poly_b: &IntegerPoly,
    rect_b: &mut ComplexRect,
    context: &mut Context,
) -> Result<()> {
    while !rects_strictly_disjoint(rect_a, rect_b, context)? {
        context.charge(1)?;
        refine_rect_both(poly_a, rect_a, context)?;
        if rects_strictly_disjoint(rect_a, rect_b, context)? {
            break;
        }
        refine_rect_both(poly_b, rect_b, context)?;
        let temp = rect_a.storage().saturating_add(rect_b.storage());
        context.check_storage(temp, LimitScope::Temporary)?;
    }
    Ok(())
}

/// Ensures every pair of rectangles in `rects` (all roots of the same `poly`)
/// has strictly disjoint closures.
fn strictly_separate_same_poly_rects(
    poly: &IntegerPoly,
    rects: &mut [ComplexRect],
    context: &mut Context,
) -> Result<()> {
    let mut i = 0_usize;
    while i < rects.len() {
        let mut j = i + 1;
        while j < rects.len() {
            let (left_slice, right_slice) = rects.split_at_mut(j);
            separate_two_nonreal_rects(
                poly,
                &mut left_slice[i],
                poly,
                &mut right_slice[0],
                context,
            )?;
            j += 1;
        }
        i += 1;
    }
    Ok(())
}

/// Finds a root-free dyadic split coordinate strictly inside `(lo, hi)` along
/// `kind` (testing `mid`, then `mid +/- w/4`, `mid +/- w/8`, `mid +/- 3w/8`,
/// ...), returning the coordinate and its prebuilt `LineRestriction`.
fn find_root_free_split(
    poly: &IntegerPoly,
    kind: LineKind,
    lo: &Rational,
    hi: &Rational,
    span_lo: &Rational,
    span_hi: &Rational,
    context: &mut Context,
) -> Result<(Rational, LineRestriction)> {
    let mid = midpoint(lo, hi, context)?;
    let line = LineRestriction::build(poly, kind, &mid, context)?;
    if !line.has_root_on_closed_segment(span_lo, span_hi, context)? {
        return Ok((mid, line));
    }

    let width = hi.subtract(lo, context)?;
    let two = Rational::from(2_i64);
    let mut step = width.divide(&Rational::from(4_i64), context)?;
    let mut half_count = 1_u64;
    let deg = poly.degree()?;
    let mut tried = 1_u64;

    // A polynomial of degree d has at most d distinct roots, so at most d
    // parallel lines can hit a root; testing d + 1 distinct lines must succeed.
    while tried <= deg.saturating_add(2) {
        let mut odd = 1_u64;
        while odd < half_count.saturating_mul(2) {
            let offset = step.multiply(&Rational::from(odd as i64), context)?;
            for cand in [mid.add(&offset, context)?, mid.subtract(&offset, context)?] {
                context.charge(1)?;
                let cand_line = LineRestriction::build(poly, kind, &cand, context)?;
                if !cand_line.has_root_on_closed_segment(span_lo, span_hi, context)? {
                    return Ok((cand, cand_line));
                }
                tried = tried.saturating_add(1);
                if tried > deg.saturating_add(2) {
                    break;
                }
            }
            if tried > deg.saturating_add(2) {
                break;
            }
            odd = odd.saturating_add(2);
        }
        step = step.divide(&two, context)?;
        half_count = half_count
            .checked_mul(2)
            .ok_or_else(|| internal("split-line denominator overflow"))?;
    }

    Err(internal(
        "failed to locate a root-free split line within degree + 1 candidates",
    ))
}

/// Evaluates the primitive integer polynomials $A(t), B(t) \in \mathbb{Z}[t]$
/// such that $q^d f(z(t)) = \tilde A(t) + i \tilde B(t)$ for $c = p/q$ ($q > 0$),
/// dividing each nonzero part by its strictly positive content so all signs and
/// roots are preserved with minimal bit lengths.
fn restrict_integer_poly_to_line(
    poly: &IntegerPoly,
    kind: LineKind,
    coord: &Rational,
    context: &mut Context,
) -> Result<(Option<IntegerPoly>, Option<IntegerPoly>)> {
    let d_u64 = poly.degree()?;
    let d = usize::try_from(d_u64).map_err(|_| internal("polynomial degree exceeds usize"))?;

    // Unpack sparse poly into dense coefficients a[0..=d].
    let mut dense = vec![Integer::from(0_i64); d + 1];
    for &(deg, ref coeff) in &poly.terms {
        let idx = usize::try_from(deg).map_err(|_| internal("term degree exceeds usize"))?;
        dense[idx] = coeff.clone();
    }

    let p = coord.numerator();
    let q = coord.denominator();
    let mut re = vec![dense[d].clone()];
    let mut im = vec![Integer::from(0_i64)];
    let mut q_pow = Integer::from(1_i64);

    let mut j = d;
    while j > 0 {
        j -= 1;
        context.charge(1)?;
        q_pow = q_pow.multiply(q, context)?;
        let old_len = re.len();
        let new_len = old_len + 1;
        let mut next_re = vec![Integer::from(0_i64); new_len];
        let mut next_im = vec![Integer::from(0_i64); new_len];

        match kind {
            LineKind::Horizontal => {
                // (re + i im) * (q*t + i*p) + a_j * q_pow
                let mut k = 0_usize;
                while k < old_len {
                    context.charge(1)?;
                    if !re[k].is_zero() {
                        let qt = re[k].multiply(q, context)?;
                        next_re[k + 1] = next_re[k + 1].add(&qt, context)?;
                        let pr = re[k].multiply(p, context)?;
                        next_im[k] = next_im[k].add(&pr, context)?;
                    }
                    if !im[k].is_zero() {
                        let pi = im[k].multiply(p, context)?;
                        next_re[k] = next_re[k].subtract(&pi, context)?;
                        let qt = im[k].multiply(q, context)?;
                        next_im[k + 1] = next_im[k + 1].add(&qt, context)?;
                    }
                    k += 1;
                }
            }
            LineKind::Vertical => {
                // (re + i im) * (p + i*q*t) + a_j * q_pow
                let mut k = 0_usize;
                while k < old_len {
                    context.charge(1)?;
                    if !re[k].is_zero() {
                        let pr = re[k].multiply(p, context)?;
                        next_re[k] = next_re[k].add(&pr, context)?;
                        let qt = re[k].multiply(q, context)?;
                        next_im[k + 1] = next_im[k + 1].add(&qt, context)?;
                    }
                    if !im[k].is_zero() {
                        let qt = im[k].multiply(q, context)?;
                        next_re[k + 1] = next_re[k + 1].subtract(&qt, context)?;
                        let pi = im[k].multiply(p, context)?;
                        next_im[k] = next_im[k].add(&pi, context)?;
                    }
                    k += 1;
                }
            }
        }

        if !dense[j].is_zero() {
            let scaled_aj = dense[j].multiply(&q_pow, context)?;
            next_re[0] = next_re[0].add(&scaled_aj, context)?;
        }

        re = next_re;
        im = next_im;

        let mut temp = q_pow.storage();
        for c in &re {
            temp = temp.saturating_add(c.storage());
        }
        for c in &im {
            temp = temp.saturating_add(c.storage());
        }
        context.check_storage(temp, LimitScope::Temporary)?;
    }

    let a_poly = dense_to_primitive_int_poly(re, context)?;
    let b_poly = dense_to_primitive_int_poly(im, context)?;
    Ok((a_poly, b_poly))
}

/// Converts a dense integer polynomial `coeffs[k] * t^k` to a sparse primitive
/// `IntegerPoly` scaled by `1 / content > 0`, or `None` if identically zero.
fn dense_to_primitive_int_poly(
    coeffs: Vec<Integer>,
    context: &mut Context,
) -> Result<Option<IntegerPoly>> {
    let mut terms = Vec::new();
    for (deg, coeff) in coeffs.into_iter().enumerate() {
        if !coeff.is_zero() {
            terms.push((deg as u64, coeff));
        }
    }
    if terms.is_empty() {
        return Ok(None);
    }
    let content = positive_content(&terms, context)?;
    let reduced = divide_by_positive_content(terms, &content, false, context)?;
    Ok(Some(IntegerPoly { terms: reduced }))
}

/// Builds the signed subresultant Sturm sequence `[P_0, P_1, ..., P_m]` for
/// nonzero primitive integer polynomials `a` ($P_0$) and `b` ($P_1$), where
/// every subsequent $P_{k+1}$ has the exact sign of $-\mathrm{rem}(P_{k-1}, P_k)$
/// and $P_m$ is proportional to $\gcd(A, B)$.
fn build_subresultant_sturm_pair(
    a: &IntegerPoly,
    b: &IntegerPoly,
    context: &mut Context,
) -> Result<Vec<IntegerPoly>> {
    let mut sequence = Vec::new();
    let mut total_storage = a.storage().saturating_add(b.storage());
    context.check_storage(total_storage, LimitScope::Temporary)?;
    sequence.push(a.clone());
    sequence.push(b.clone());

    let (mut u, mut v, mut su, mut sv) = if a.degree()? < b.degree()? {
        // rem(A, B) = A, so P_2 = -A.
        let neg_a = negate_int_poly(a, context)?;
        total_storage = total_storage.saturating_add(neg_a.storage());
        context.check_storage(total_storage, LimitScope::Temporary)?;
        let deg_neg_a = neg_a.degree()?;
        sequence.push(neg_a.clone());
        if deg_neg_a == 0 {
            return Ok(sequence);
        }
        (b.terms.clone(), neg_a.terms, 1_i8, 1_i8)
    } else {
        if b.degree()? == 0 {
            return Ok(sequence);
        }
        (a.terms.clone(), b.terms.clone(), 1_i8, 1_i8)
    };

    let mut g = Integer::from(1_i64);
    let mut h = Integer::from(1_i64);

    loop {
        let d_u = terms_deg(&u)?;
        let d_v = terms_deg(&v)?;
        if d_v == 0 {
            break;
        }
        context.charge(1)?;
        let delta = d_u - d_v;
        let r = pseudo_remainder_int(&u, &v, context)?;
        if r.is_empty() {
            break;
        }

        let h_pow = integer_power(&h, delta, context)?;
        let beta = g.multiply(&h_pow, context)?;
        let w = exact_divide_terms(r, &beta, context)?;

        let lc_v = terms_lc(&v)?;
        let lc_v_sign: i8 = if lc_v.is_positive() { 1 } else { -1 };
        let lc_pow_sign: i8 = if (delta + 1) & 1 == 1 { lc_v_sign } else { 1 };
        let beta_sign: i8 = if beta.is_positive() { 1 } else { -1 };
        let sw: i8 = -su * beta_sign * lc_pow_sign;

        let sturm_entry = if sw < 0 {
            negate_terms(&w, context)?
        } else {
            w.clone()
        };
        let entry_poly = IntegerPoly { terms: sturm_entry };
        total_storage = total_storage.saturating_add(entry_poly.storage());
        context.check_storage(total_storage, LimitScope::Temporary)?;
        sequence.push(entry_poly);

        let g_new = lc_v.clone();
        let h_new = if delta == 0 {
            h
        } else if delta == 1 {
            g_new.clone()
        } else {
            let num = integer_power(&g_new, delta, context)?;
            let den = integer_power(&h, delta - 1, context)?;
            exact_divide_int(&num, &den, context)?
        };

        u = v;
        su = sv;
        v = w;
        sv = sw;
        g = g_new;
        h = h_new;
    }

    Ok(sequence)
}

/// Counts sign variations of `sequence` at rational `point`, omitting zeros.
fn sequence_variations(
    sequence: &[IntegerPoly],
    point: &Rational,
    context: &mut Context,
) -> Result<i64> {
    let mut prev: Option<bool> = None;
    let mut changes = 0_i64;
    for poly in sequence {
        context.charge(1)?;
        let sign = evaluate_integer_poly_sign(&poly.terms, point, context)?;
        if sign == Ordering::Equal {
            continue;
        }
        let pos = sign == Ordering::Greater;
        if prev.is_some_and(|p| p != pos) {
            changes += 1;
        }
        prev = Some(pos);
    }
    Ok(changes)
}

/// Builds a square-free real-root `Sturm` sequence from a nonzero `IntegerPoly`
/// of degree at least 1, so we can count its real roots on any closed segment.
fn sturm_from_integer_poly(poly: &IntegerPoly, context: &mut Context) -> Result<Sturm> {
    let ring = PolynomialRing::new(Rationals, "t", context)?;
    let t = ring.generator(context)?;
    let mut q_poly = ring.zero(context)?;
    for &(deg, ref coeff) in &poly.terms {
        context.charge(1)?;
        let c = ring.constant(&Rational::from(coeff.clone()), context)?;
        let term = if deg == 0 {
            c
        } else {
            let t_pow = ring.power(&t, deg, context)?;
            ring.multiply(&c, &t_pow, context)?
        };
        q_poly = ring.add(&q_poly, &term, context)?;
    }
    let decomp = yun_squarefree(&ring, &q_poly, context)?;
    let mut sqf = ring.one(context)?;
    for entry in decomp.factors() {
        context.charge(1)?;
        sqf = ring.multiply(&sqf, entry.factor(), context)?;
    }
    Sturm::new(&sqf, context)
}

/// Exact pseudo-remainder $R$ with $\mathrm{lc}(b)^{\deg a - \deg b + 1} a = q b + R$.
fn pseudo_remainder_int(
    a: &[(u64, Integer)],
    b: &[(u64, Integer)],
    context: &mut Context,
) -> Result<Vec<(u64, Integer)>> {
    let d_a = terms_deg(a)?;
    let d_b = terms_deg(b)?;
    let b_lc = terms_lc(b)?;
    let delta = d_a - d_b;

    let mut rem = a.to_vec();
    let mut steps = 0_u64;
    while let Some(&(rem_deg, ref rem_lc)) = rem.last() {
        if rem_deg < d_b {
            break;
        }
        context.charge(1)?;
        let shift = rem_deg - d_b;
        let next_rem = subtract_shifted_scaled(&rem, b_lc, b, shift, rem_lc, context)?;
        if let Some(&(next_deg, _)) = next_rem.last()
            && next_deg >= rem_deg
        {
            return Err(internal("pseudo-remainder step did not lower degree"));
        }
        rem = next_rem;
        steps += 1;
    }

    let needed = delta.saturating_add(1);
    if !rem.is_empty() && steps < needed {
        let missing = needed - steps;
        let factor = integer_power(b_lc, missing, context)?;
        for (_, coeff) in &mut rem {
            context.charge(1)?;
            *coeff = coeff.multiply(&factor, context)?;
        }
    }
    Ok(rem)
}

fn exact_divide_terms(
    terms: Vec<(u64, Integer)>,
    divisor: &Integer,
    context: &mut Context,
) -> Result<Vec<(u64, Integer)>> {
    let mut out = Vec::with_capacity(terms.len());
    for (deg, coeff) in terms {
        context.charge(1)?;
        let reduced = exact_divide_int(&coeff, divisor, context)?;
        out.push((deg, reduced));
    }
    Ok(out)
}

fn exact_divide_int(a: &Integer, b: &Integer, context: &mut Context) -> Result<Integer> {
    match Integers.exact_divide(a, b, context)? {
        RingQuotient::Quotient(q) => Ok(q),
        RingQuotient::Inexact => Err(internal("subresultant Sturm division was not exact")),
    }
}

fn negate_terms(terms: &[(u64, Integer)], context: &mut Context) -> Result<Vec<(u64, Integer)>> {
    let mut out = Vec::with_capacity(terms.len());
    for (deg, coeff) in terms {
        context.charge(1)?;
        out.push((*deg, coeff.negate(context)?));
    }
    Ok(out)
}

fn negate_int_poly(poly: &IntegerPoly, context: &mut Context) -> Result<IntegerPoly> {
    Ok(IntegerPoly {
        terms: negate_terms(&poly.terms, context)?,
    })
}

fn terms_deg(terms: &[(u64, Integer)]) -> Result<u64> {
    terms
        .last()
        .map(|(d, _)| *d)
        .ok_or_else(|| internal("unexpected zero polynomial in subresultant Sturm sequence"))
}

fn terms_lc(terms: &[(u64, Integer)]) -> Result<&Integer> {
    terms
        .last()
        .map(|(_, c)| c)
        .ok_or_else(|| internal("unexpected zero polynomial in subresultant Sturm sequence"))
}

fn check_rect_worklist_storage(
    pending: &[(ComplexRect, usize)],
    isolated: &[ComplexRect],
    context: &Context,
) -> Result<()> {
    let mut total = Storage::ZERO;
    for (r, _) in pending {
        total = total.saturating_add(r.storage());
    }
    for r in isolated {
        total = total.saturating_add(r.storage());
    }
    context.check_storage(total, LimitScope::Temporary)
}
