//! Deterministic Berlekamp factorization over $\mathbb{F}_p[x]$ using
//! [`PolynomialRing::power_mod`] and the crate-internal Gauss–Jordan
//! [`elimination`](crate::elimination) skeleton.

use std::cmp::Ordering;

use crate::coefficient::{CoefficientRing, PrimeField, PrimeResidue};
use crate::context::Storage;
use crate::elimination::{self, EliminationRows};
use crate::number::Integer;
use crate::polynomial::{Polynomial, PolynomialRing};
use crate::{Context, LimitField, Result};

use super::{FACTOR_MAX_PRIME_MODULUS, FactorizationFailure, bit_length};

/// Dense square matrix storage over [`PrimeField`] for Berlekamp nullspace
/// reduction via [`crate::elimination::reduce`].
///
/// The caller owns this storage and wraps the reduction in
/// [`Context::mark`] / [`Context::restore`] so all temporary reservations are
/// released unconditionally on return or error.
struct BerlekampRows {
    dim: usize,
    cells: Vec<PrimeResidue>,
}

impl BerlekampRows {
    fn index(&self, row: usize, column: usize) -> usize {
        row * self.dim + column
    }
}

impl EliminationRows for BerlekampRows {
    type Element = PrimeResidue;

    fn rows(&self) -> usize {
        self.dim
    }

    fn width(&self) -> usize {
        self.dim
    }

    fn entry(&self, row: usize, column: usize) -> &PrimeResidue {
        &self.cells[self.index(row, column)]
    }

    fn begin_reduction(&mut self, variables: usize, context: &mut Context) -> Result<Vec<usize>> {
        if variables > self.dim {
            return Err(FactorizationFailure::SelfCheck(
                "berlekamp elimination variables exceed width",
            )
            .into_internal_error());
        }
        context.charge(1)?;
        Ok(Vec::new())
    }

    fn candidate_step(&self, context: &mut Context) -> Result<()> {
        context.charge(1)
    }

    fn swap_cell(
        &mut self,
        row: usize,
        other: usize,
        column: usize,
        context: &mut Context,
    ) -> Result<()> {
        context.charge(1)?;
        let left = self.index(row, column);
        let right = self.index(other, column);
        self.cells.swap(left, right);
        Ok(())
    }

    fn begin_pivot(
        &mut self,
        row: usize,
        column: usize,
        _swapped: bool,
        context: &mut Context,
    ) -> Result<PrimeResidue> {
        context.charge(1)?;
        Ok(self.cells[self.index(row, column)])
    }

    fn store(
        &mut self,
        row: usize,
        column: usize,
        value: PrimeResidue,
        context: &mut Context,
    ) -> Result<()> {
        context.charge(1)?;
        let idx = self.index(row, column);
        self.cells[idx] = value;
        Ok(())
    }

    fn first_target(&self, _row: usize) -> usize {
        0
    }

    fn target_step(&self, context: &mut Context) -> Result<()> {
        context.charge(1)
    }

    fn end_pivot(&mut self, _row: usize, _column: usize, context: &mut Context) -> Result<()> {
        context.charge(1)
    }

    fn reserve_pivot(&mut self, pivots: &mut Vec<usize>, context: &mut Context) -> Result<()> {
        context.charge(1)?;
        let _ = context.reserve(Storage::new(1, 8))?;
        pivots.reserve(1);
        Ok(())
    }

    fn end_reduction(&mut self, context: &mut Context) -> Result<()> {
        context.charge(1)
    }
}

/// Factors a monic square-free polynomial `f` of degree at least `1` in
/// $\mathbb{F}_p[x]$ ($p \le$ [`FACTOR_MAX_PRIME_MODULUS`]) into its monic
/// irreducible factors in deterministic canonical order.
pub(crate) fn berlekamp_factor_mod_p(
    field: &PrimeField,
    fp_ring: &PolynomialRing<PrimeField>,
    f: &Polynomial<PrimeField>,
    context: &mut Context,
) -> Result<Vec<Polynomial<PrimeField>>> {
    let degree = match f.degree() {
        Some(deg) if deg >= 1 => deg,
        _ => {
            return Err(
                FactorizationFailure::SelfCheck("berlekamp input must have degree >= 1")
                    .into_internal_error(),
            );
        }
    };
    if field.modulus() > FACTOR_MAX_PRIME_MODULUS {
        return Err(FactorizationFailure::SelfCheck(
            "berlekamp modulus exceeds FACTOR_MAX_PRIME_MODULUS",
        )
        .into_internal_error());
    }
    if degree == 1 {
        context.charge(1)?;
        return Ok(vec![f.clone()]);
    }

    let (factor_count, basis) = berlekamp_nullspace(field, fp_ring, f, degree, context)?;
    if factor_count == 0 {
        return Err(
            FactorizationFailure::SelfCheck("berlekamp nullspace dimension is zero")
                .into_internal_error(),
        );
    }
    if factor_count == 1 {
        return Ok(vec![f.clone()]);
    }

    let mut factors = vec![f.clone()];
    let p = field.modulus();
    let one_poly = fp_ring.one(context)?;

    let mut basis_idx = 0_usize;
    while basis_idx < basis.len() && factors.len() < factor_count {
        let h = &basis[basis_idx];
        let mut next_factors = Vec::with_capacity(factors.len());
        let mut factor_idx = 0_usize;
        while factor_idx < factors.len() {
            let current = &factors[factor_idx];
            if current.degree().unwrap_or(0) <= 1
                || next_factors.len() + (factors.len() - factor_idx) >= factor_count
            {
                next_factors.push(current.clone());
            } else {
                split_factor_with_basis(
                    field,
                    fp_ring,
                    current,
                    h,
                    p,
                    &one_poly,
                    &mut next_factors,
                    context,
                )?;
            }
            factor_idx += 1;
        }
        factors = next_factors;
        basis_idx += 1;
    }

    if factors.len() != factor_count {
        return Err(FactorizationFailure::SelfCheck(
            "berlekamp did not split into expected factor count",
        )
        .into_internal_error());
    }

    let mut monic_factors = Vec::with_capacity(factors.len());
    for factor in &factors {
        monic_factors.push(fp_ring.monic(factor, context)?);
    }

    // Insertion sort deterministically so all downstream steps are reproducible.
    let mut i = 1_usize;
    while i < monic_factors.len() {
        let mut j = i;
        while j > 0 {
            context.charge(1)?;
            if compare_fp_polys(&monic_factors[j - 1], &monic_factors[j]) != Ordering::Greater {
                break;
            }
            monic_factors.swap(j - 1, j);
            j -= 1;
        }
        i += 1;
    }

    // Self-check: the product of the modular factors must equal `f`.
    let mut product = one_poly;
    for factor in &monic_factors {
        product = fp_ring.multiply(&product, factor, context)?;
    }
    if !fp_polys_equal(&product, f) {
        return Err(
            FactorizationFailure::SelfCheck("berlekamp product verification failed")
                .into_internal_error(),
        );
    }

    Ok(monic_factors)
}

/// Computes the Berlekamp nullspace dimension `r` and all non-constant basis
/// polynomials of $\ker(Q^T - I)$ while guaranteeing that every temporary
/// matrix reservation is released via [`Context::mark`] / [`Context::restore`].
fn berlekamp_nullspace(
    field: &PrimeField,
    fp_ring: &PolynomialRing<PrimeField>,
    f: &Polynomial<PrimeField>,
    degree: u64,
    context: &mut Context,
) -> Result<(usize, Vec<Polynomial<PrimeField>>)> {
    let mark = context.mark();
    let outcome = berlekamp_nullspace_reserved(field, fp_ring, f, degree, context);
    context.restore(mark);
    outcome
}

/// Reserves all `d^2` matrix cells before allocation, builds `A = Q^T - I`
/// using `PolynomialRing::<PrimeField>::power_mod`, reduces via
/// `crate::elimination`, and extracts the non-constant nullspace basis.
fn berlekamp_nullspace_reserved(
    field: &PrimeField,
    fp_ring: &PolynomialRing<PrimeField>,
    f: &Polynomial<PrimeField>,
    degree: u64,
    context: &mut Context,
) -> Result<(usize, Vec<Polynomial<PrimeField>>)> {
    let Some(cells_u64) = degree.checked_mul(degree) else {
        context.check_bound_at(LimitField::Nodes, None, None)?;
        return Err(
            FactorizationFailure::SelfCheck("berlekamp cell count overflow").into_internal_error(),
        );
    };
    let bytes_per_cell = bit_length(u64::from(field.modulus())).saturating_add(4);
    let Some(matrix_bytes) = cells_u64.checked_mul(bytes_per_cell) else {
        context.check(LimitField::Nodes, cells_u64)?;
        context.check_bound_at(LimitField::StorageBytes, None, None)?;
        return Err(
            FactorizationFailure::SelfCheck("berlekamp matrix byte overflow").into_internal_error(),
        );
    };
    let matrix_cost = Storage::new(cells_u64, matrix_bytes);
    let _matrix_reservation = context.reserve(matrix_cost)?;

    let dim = usize::try_from(degree).map_err(|_| {
        FactorizationFailure::SelfCheck("berlekamp dimension exceeds usize").into_internal_error()
    })?;
    let total_cells = usize::try_from(cells_u64).map_err(|_| {
        FactorizationFailure::SelfCheck("berlekamp matrix size exceeds usize").into_internal_error()
    })?;

    let zero = field.zero(context)?;
    let one = field.one(context)?;
    let mut rows = BerlekampRows {
        dim,
        cells: vec![zero; total_cells],
    };

    // Column j holds x^{j*p} mod f minus e_j.
    let x = fp_ring.generator(context)?;
    let x_pow_p = fp_ring.power_mod(&x, u64::from(field.modulus()), f, context)?;
    let mut current = fp_ring.one(context)?;

    let mut col = 0_usize;
    while col < dim {
        context.charge(1)?;
        let degs = current.degrees();
        let coeffs = current.coefficients();
        let mut idx = 0_usize;
        while idx < degs.len() {
            let row = usize::try_from(degs[idx]).map_err(|_| {
                FactorizationFailure::SelfCheck("power_mod degree exceeds dimension")
                    .into_internal_error()
            })?;
            if row >= dim {
                return Err(
                    FactorizationFailure::SelfCheck("power_mod degree >= deg(f)")
                        .into_internal_error(),
                );
            }
            let cell_idx = rows.index(row, col);
            rows.cells[cell_idx] = coeffs[idx];
            idx += 1;
        }
        let diag_idx = rows.index(col, col);
        rows.cells[diag_idx] = field.subtract(&rows.cells[diag_idx], &one, context)?;

        col += 1;
        if col < dim {
            let prod = fp_ring.multiply(&current, &x_pow_p, context)?;
            current = fp_ring.remainder(&prod, f, context)?;
        }
    }

    #[cfg(test)]
    let () = super::cr_counters::record_elimination();
    let reduction = elimination::reduce(field, &mut rows, dim, context)?;
    let pivots = elimination::complete(reduction);

    let factor_count = dim.checked_sub(pivots.len()).ok_or_else(|| {
        FactorizationFailure::SelfCheck("more pivots than matrix columns").into_internal_error()
    })?;
    if factor_count <= 1 {
        return Ok((factor_count, Vec::new()));
    }

    let mut is_pivot = vec![false; dim];
    for &p_col in &pivots {
        if p_col >= dim {
            return Err(
                FactorizationFailure::SelfCheck("pivot column out of range").into_internal_error()
            );
        }
        is_pivot[p_col] = true;
    }

    // Extract one basis polynomial per free column > 0 (column 0 gives the
    // constant polynomial 1 and never splits).
    let mut basis = Vec::with_capacity(factor_count.saturating_sub(1));
    let mut free_col = 1_usize;
    while free_col < dim {
        if !is_pivot[free_col] {
            context.charge(1)?;
            let mut terms: Vec<(u64, PrimeResidue)> = Vec::new();
            let mut p_row = 0_usize;
            while p_row < pivots.len() {
                context.charge(1)?;
                let pivot_col = pivots[p_row];
                let entry = *rows.entry(p_row, free_col);
                if entry.value() != 0 {
                    let neg = field.negate(&entry, context)?;
                    terms.push((pivot_col as u64, neg));
                }
                p_row += 1;
            }
            terms.push((free_col as u64, one));
            // Sort sparse terms by ascending degree before building the polynomial.
            let mut ti = 1_usize;
            while ti < terms.len() {
                let mut tj = ti;
                while tj > 0 && terms[tj - 1].0 > terms[tj].0 {
                    terms.swap(tj - 1, tj);
                    tj -= 1;
                }
                ti += 1;
            }
            let poly = build_fp_poly(fp_ring, &terms, context)?;
            if poly.degree().unwrap_or(0) >= 1 {
                basis.push(poly);
            }
        }
        free_col += 1;
    }

    Ok((factor_count, basis))
}

/// Splits `factor` using `gcd(rem, h - c)` across `c in 0..p`, charging every
/// step and exiting early as soon as `h mod rem` becomes constant or `rem`
/// becomes linear or unit.
#[allow(
    clippy::too_many_arguments,
    reason = "internal Berlekamp splitting helper sharing prebuilt field, ring, and unit polynomial"
)]
fn split_factor_with_basis(
    field: &PrimeField,
    fp_ring: &PolynomialRing<PrimeField>,
    factor: &Polynomial<PrimeField>,
    basis_poly: &Polynomial<PrimeField>,
    p: u32,
    one_poly: &Polynomial<PrimeField>,
    output: &mut Vec<Polynomial<PrimeField>>,
    context: &mut Context,
) -> Result<()> {
    let mut rem = factor.clone();
    let mut h_rem = fp_ring.remainder(basis_poly, &rem, context)?;
    if h_rem.degree().unwrap_or(0) == 0 {
        output.push(rem);
        return Ok(());
    }

    let mut c = 0_u32;
    while c < p {
        context.charge(1)?;
        let c_elem = field.from_integer(&Integer::from(u64::from(c)), context)?;
        let c_poly = fp_ring.constant(&c_elem, context)?;
        let shifted = fp_ring.subtract(&h_rem, &c_poly, context)?;
        let g = fp_ring.gcd(&rem, &shifted, context)?;
        let g_deg = g.degree().unwrap_or(0);
        let rem_deg = rem.degree().unwrap_or(0);
        if g_deg == rem_deg {
            output.push(rem);
            return Ok(());
        }
        if g_deg >= 1 {
            output.push(g.clone());
            let div = fp_ring.divide_with_remainder(&rem, &g, context)?;
            if !div.remainder().is_zero() {
                return Err(FactorizationFailure::SelfCheck(
                    "berlekamp gcd division left nonzero remainder",
                )
                .into_internal_error());
            }
            rem = div.quotient().clone();
            let next_deg = rem.degree().unwrap_or(0);
            if next_deg == 0 {
                return Ok(());
            }
            if next_deg == 1 {
                output.push(rem);
                return Ok(());
            }
            h_rem = fp_ring.remainder(&h_rem, &rem, context)?;
            if h_rem.degree().unwrap_or(0) == 0 {
                output.push(rem);
                return Ok(());
            }
        }
        c += 1;
    }

    if rem.degree().unwrap_or(0) >= 1 && !fp_polys_equal(&rem, one_poly) {
        return Err(
            FactorizationFailure::SelfCheck("berlekamp split did not exhaust factor")
                .into_internal_error(),
        );
    }
    Ok(())
}

/// Builds a `Polynomial<PrimeField>` from sparse `(degree, residue)` terms in
/// strictly increasing degree using a sparse Horner scheme.
pub(crate) fn build_fp_poly(
    fp_ring: &PolynomialRing<PrimeField>,
    terms: &[(u64, PrimeResidue)],
    context: &mut Context,
) -> Result<Polynomial<PrimeField>> {
    if terms.is_empty() {
        return fp_ring.zero(context);
    }
    let last_idx = terms.len() - 1;
    let (top_deg, top_coeff) = terms[last_idx];
    let mut acc = fp_ring.constant(&top_coeff, context)?;
    if terms.len() == 1 {
        if top_deg == 0 {
            return Ok(acc);
        }
        let x = fp_ring.generator(context)?;
        let x_pow = if top_deg == 1 {
            x
        } else {
            fp_ring.power(&x, top_deg, context)?
        };
        return fp_ring.multiply(&acc, &x_pow, context);
    }

    let x = fp_ring.generator(context)?;
    let mut prev_deg = top_deg;
    let mut idx = last_idx;
    while idx > 0 {
        idx -= 1;
        context.charge(1)?;
        let (deg, coeff) = terms[idx];
        let gap = prev_deg - deg;
        let x_gap = if gap == 1 {
            x.clone()
        } else {
            fp_ring.power(&x, gap, context)?
        };
        acc = fp_ring.multiply(&acc, &x_gap, context)?;
        let term = fp_ring.constant(&coeff, context)?;
        acc = fp_ring.add(&acc, &term, context)?;
        prev_deg = deg;
    }
    if prev_deg > 0 {
        context.charge(1)?;
        let x_gap = if prev_deg == 1 {
            x
        } else {
            fp_ring.power(&x, prev_deg, context)?
        };
        acc = fp_ring.multiply(&acc, &x_gap, context)?;
    }
    Ok(acc)
}

/// Canonical deterministic order on `Polynomial<PrimeField>`: ascending degree,
/// then lexicographic on sparse `(degree, residue)` pairs.
fn compare_fp_polys(left: &Polynomial<PrimeField>, right: &Polynomial<PrimeField>) -> Ordering {
    let deg_ord = left.degree().cmp(&right.degree());
    if deg_ord != Ordering::Equal {
        return deg_ord;
    }
    let l_degs = left.degrees();
    let r_degs = right.degrees();
    let l_coeffs = left.coefficients();
    let r_coeffs = right.coefficients();
    let len = l_degs.len().min(r_degs.len());
    let mut idx = 0_usize;
    while idx < len {
        let ord = l_degs[idx]
            .cmp(&r_degs[idx])
            .then_with(|| l_coeffs[idx].value().cmp(&r_coeffs[idx].value()));
        if ord != Ordering::Equal {
            return ord;
        }
        idx += 1;
    }
    l_degs.len().cmp(&r_degs.len())
}

/// Structural equality on canonical `Polynomial<PrimeField>` values of the same
/// prime field.
pub(crate) fn fp_polys_equal(
    left: &Polynomial<PrimeField>,
    right: &Polynomial<PrimeField>,
) -> bool {
    let l_degs = left.degrees();
    let r_degs = right.degrees();
    if l_degs != r_degs {
        return false;
    }
    let l_coeffs = left.coefficients();
    let r_coeffs = right.coefficients();
    let mut idx = 0_usize;
    while idx < l_coeffs.len() {
        if l_coeffs[idx].value() != r_coeffs[idx].value() {
            return false;
        }
        idx += 1;
    }
    true
}
