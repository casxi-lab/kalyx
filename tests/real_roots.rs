//! Integration, property, fixture-replay, and domain/interval fault tests for
//! `kalyx::real_roots`.
//!
//! Tests in this file exercise `isolate_real_roots`, `count_real_roots`,
//! `RealRoot::from_rational`, `RealRoot::compare`, `RealRoot::refine`, and
//! `RealRoots::refine` strictly through public interfaces:
//!
//! - `isolated_roots_are_disjoint_unique_and_bracket_exact_roots`: 1,000
//!   fixed-seed polynomials over $\mathbb{Q}[x]$ checked for strict ordering,
//!   pairwise disjoint hulls, rational roots evaluating to zero, open-interval
//!   defining-polynomial invariants, and agreement with an independent dense
//!   rational Sturm oracle;
//! - `root_multiplicities_match_yun_squarefree_decomposition`: multiplicity
//!   agreement with `kalyx::algebra::yun_squarefree`, degree-1 normalization,
//!   and exact dyadic midpoint normalization to `[r, r]`;
//! - `count_real_roots_matches_independent_sign_variation_count`: open/unbounded,
//!   half-unbounded, closed, and point-interval counts against an independent
//!   sign-variation oracle;
//! - `refine_shrinks_intervals_within_requested_width_bound`: `RealRoots::refine`,
//!   `RealRoot::refine`, `RealRoot::from_rational`, and `RealRoot::compare`;
//! - `endpoint_comparisons_use_corrected_rational_compare`: large-bit rational
//!   endpoint and root comparisons near `max_integer_bits`;
//! - `zero_polynomial_reports_outside_domain_for_roots_and_counts`: zero
//!   polynomial rejection with `FaultKind::OutsideDomain`;
//! - `invalid_interval_reports_for_reversed_bounds_and_nonpositive_width`:
//!   reversed count bounds and non-positive refinement widths returning
//!   `FaultKind::InvalidInterval`;
//! - `real_roots_fixture_192_rows_match_expected`: byte-exact 192-row replay
//!   of `tests/fixtures/real-roots.tsv`;
//! - `root_count_work_fixture_2_rows_match_expected`: 2-row replay of
//!   `tests/fixtures/root-count-work.tsv` (`legendre-128`, `chebyshev-u-128`)
//!   and tight `max_integer_bits` pre-check verification.

#![forbid(unsafe_code)]
#![deny(clippy::float_arithmetic)]
#![allow(
    clippy::panic,
    clippy::unwrap_used,
    clippy::expect_used,
    reason = "property and integration tests panic with diagnostic context on failed invariants"
)]

#[allow(
    dead_code,
    reason = "the test support module also serves other integration test files"
)]
mod support;

use std::cmp::Ordering;
use std::collections::BTreeSet;

use kalyx::algebra::{multimodular_gcd, yun_squarefree};
use kalyx::coefficient::Rationals;
use kalyx::context::{CancelFlag, Storage, StorageCost};
use kalyx::number::{Integer, Rational};
use kalyx::polynomial::{Polynomial, PolynomialRing};
use kalyx::real_roots::{RealRoot, count_real_roots, isolate_real_roots};
use kalyx::{
    Completeness, Context, Error, ErrorKind, FaultKind, LimitField, LimitId, Limits, parse,
};
use support::{Sequence, case};

const REAL_ROOTS_FIXTURE: &str = include_str!("fixtures/real-roots.tsv");
const ROOT_COUNT_WORK_FIXTURE: &str = include_str!("fixtures/root-count-work.tsv");

const REAL_ROOTS_HEADER: &str =
    "id\texpression\troots (multiplicity@center@radicand@sign)\tlower\tupper\tdistinct\ttotal";
const ROOT_COUNT_WORK_HEADER: &str = "id\tpolynomial\tlower\tupper\tdistinct\tmultiplicity";

const ISOLATION_CASES: u64 = 1_000;
const ISOLATION_SEED: u64 = 0x524C_5254_0001_0001;
const MULTIPLICITY_SEED: u64 = 0x524C_5254_0002_0002;
const COUNT_SEED: u64 = 0x524C_5254_0003_0003;

const DENOMINATORS: [i64; 7] = [1, 2, 3, 4, 5, 6, 7];

/// Builds a context with generous limits for independent oracle and test
/// verification steps.
fn roomy_context() -> Context {
    Context::new(
        Limits::new()
            .with_max_work(u64::MAX)
            .with_max_output_bytes(u64::MAX)
            .with_max_input_bytes(1 << 20)
            .with_max_depth(1 << 12)
            .with_max_nodes(1 << 32)
            .with_max_storage_bytes(1 << 40)
            .with_max_integer_bits(1 << 18)
            .with_max_exponent(1 << 20),
        CancelFlag::new(),
    )
}

fn q(n: i64, d: i64, ctx: &mut Context) -> Rational {
    Rational::new(Integer::from(n), Integer::from(d), ctx).unwrap()
}

fn parse_rational(text: &str, ctx: &mut Context) -> Rational {
    let term = parse(text, ctx).unwrap();
    if let Some(val) = term.as_number() {
        return val.clone();
    }
    let ring = PolynomialRing::new(Rationals, "x", ctx).unwrap();
    let poly = ring.expand(&term, ctx).unwrap();
    assert!(
        poly.degree().is_none_or(|d| d == 0),
        "expected rational constant, got {text}"
    );
    poly.coefficients()
        .first()
        .cloned()
        .unwrap_or_else(|| Rational::from(0_i64))
}

fn parse_poly(
    ring: &PolynomialRing<Rationals>,
    source: &str,
    ctx: &mut Context,
) -> Polynomial<Rationals> {
    let term = parse(source, ctx).unwrap();
    ring.expand(&term, ctx).unwrap()
}

fn poly_from_terms(
    ring: &PolynomialRing<Rationals>,
    terms: &[(u64, Rational)],
    ctx: &mut Context,
) -> Polynomial<Rationals> {
    let x = ring.generator(ctx).unwrap();
    let mut acc = ring.zero(ctx).unwrap();
    for (deg, coeff) in terms {
        if coeff.is_zero() {
            continue;
        }
        let c_poly = ring.constant(coeff, ctx).unwrap();
        let term = if *deg == 0 {
            c_poly
        } else {
            let x_pow = ring.power(&x, *deg, ctx).unwrap();
            ring.multiply(&c_poly, &x_pow, ctx).unwrap()
        };
        acc = ring.add(&acc, &term, ctx).unwrap();
    }
    acc
}

fn assert_poly_eq(left: &Polynomial<Rationals>, right: &Polynomial<Rationals>, label: &str) {
    assert_eq!(left.degrees(), right.degrees(), "{label}: degree slices");
    assert_eq!(
        left.coefficients(),
        right.coefficients(),
        "{label}: coefficient slices"
    );
}

fn assert_fault(err: &Error, expected: FaultKind, label: &str) {
    assert_eq!(err.kind(), ErrorKind::Fault(expected), "{label}: {err}");
}

fn assert_limit(err: &Error, expected: LimitField, label: &str) {
    assert_eq!(err.kind(), ErrorKind::ResourceLimit, "{label}: {err}");
    assert_eq!(
        err.exceeded().unwrap().id(),
        &LimitId::Field(expected),
        "{label}: {err}"
    );
}

fn random_nonzero_rational(seq: &mut Sequence, max_num: i64, ctx: &mut Context) -> Rational {
    let abs_num = seq.next_in(1, max_num);
    let num = if seq.next_in(0, 1) == 0 {
        -abs_num
    } else {
        abs_num
    };
    let den = *seq.pick(&DENOMINATORS);
    q(num, den, ctx)
}

fn random_rational(seq: &mut Sequence, max_num: i64, ctx: &mut Context) -> Rational {
    if seq.next_in(0, 4) == 0 {
        return Rational::from(0_i64);
    }
    random_nonzero_rational(seq, max_num, ctx)
}

// ---------------------------------------------------------------------------
// Independent dense rational Sturm / sign-variation oracle

/// Dense univariate polynomial over $\mathbb{Q}[x]$ in ascending degree,
/// completely independent of `kalyx::real_roots`.
#[derive(Clone, Debug, PartialEq, Eq)]
struct DensePoly {
    coeffs: Vec<Rational>,
}

impl DensePoly {
    fn from_coeffs(mut coeffs: Vec<Rational>) -> Self {
        while coeffs.last().is_some_and(Rational::is_zero) {
            coeffs.pop();
        }
        Self { coeffs }
    }

    fn from_polynomial(poly: &Polynomial<Rationals>) -> Self {
        let Some(deg) = poly.degree() else {
            return Self { coeffs: Vec::new() };
        };
        let deg_usize = usize::try_from(deg).unwrap();
        let mut coeffs = vec![Rational::from(0_i64); deg_usize + 1];
        for (&d, c) in poly.degrees().iter().zip(poly.coefficients()) {
            coeffs[usize::try_from(d).unwrap()] = c.clone();
        }
        Self::from_coeffs(coeffs)
    }

    fn is_zero(&self) -> bool {
        self.coeffs.is_empty()
    }

    fn degree(&self) -> Option<usize> {
        self.coeffs.len().checked_sub(1)
    }

    fn eval(&self, x: &Rational, ctx: &mut Context) -> Rational {
        let mut acc = Rational::from(0_i64);
        for c in self.coeffs.iter().rev() {
            acc = acc.multiply(x, ctx).unwrap().add(c, ctx).unwrap();
        }
        acc
    }

    fn sign_at(&self, x: &Rational, ctx: &mut Context) -> Ordering {
        let val = self.eval(x, ctx);
        if val.is_zero() {
            Ordering::Equal
        } else if val.is_positive() {
            Ordering::Greater
        } else {
            Ordering::Less
        }
    }

    fn sign_at_inf(&self, pos_inf: bool) -> Ordering {
        let Some(lc) = self.coeffs.last() else {
            return Ordering::Equal;
        };
        let lead = if lc.is_positive() {
            Ordering::Greater
        } else {
            Ordering::Less
        };
        let deg = self.coeffs.len() - 1;
        if pos_inf || deg.is_multiple_of(2) {
            lead
        } else {
            lead.reverse()
        }
    }

    fn derivative(&self, ctx: &mut Context) -> Self {
        if self.coeffs.len() <= 1 {
            return Self { coeffs: Vec::new() };
        }
        let mut out = Vec::with_capacity(self.coeffs.len() - 1);
        for (deg, c) in self.coeffs.iter().enumerate().skip(1) {
            let factor = Rational::from(i64::try_from(deg).unwrap());
            out.push(c.multiply(&factor, ctx).unwrap());
        }
        Self::from_coeffs(out)
    }

    fn negate(&self, ctx: &mut Context) -> Self {
        let out = self.coeffs.iter().map(|c| c.negate(ctx).unwrap()).collect();
        Self::from_coeffs(out)
    }

    /// Positive-scalar normalization dividing by `|lc|` to keep rational
    /// bit widths compact while strictly preserving every point's sign.
    fn scale_positive_unit_lead(&self, ctx: &mut Context) -> Self {
        let Some(lc) = self.coeffs.last() else {
            return self.clone();
        };
        let abs_lc = if lc.is_negative() {
            lc.negate(ctx).unwrap()
        } else {
            lc.clone()
        };
        let out = self
            .coeffs
            .iter()
            .map(|c| c.divide(&abs_lc, ctx).unwrap())
            .collect();
        Self::from_coeffs(out)
    }

    fn div_rem(&self, divisor: &Self, ctx: &mut Context) -> (Self, Self) {
        let d_div = divisor.degree().expect("division by zero polynomial");
        let mut rem = self.coeffs.clone();
        let mut quot = vec![Rational::from(0_i64); self.coeffs.len()];
        let lc_div = divisor.coeffs[d_div].clone();
        while rem.len() > d_div {
            let cur_deg = rem.len() - 1;
            let cur_lc = rem[cur_deg].clone();
            if !cur_lc.is_zero() {
                let factor = cur_lc.divide(&lc_div, ctx).unwrap();
                let shift = cur_deg - d_div;
                quot[shift] = quot[shift].add(&factor, ctx).unwrap();
                for (i, dc) in divisor.coeffs.iter().enumerate() {
                    let sub = factor.multiply(dc, ctx).unwrap();
                    rem[i + shift] = rem[i + shift].subtract(&sub, ctx).unwrap();
                }
            }
            while rem.last().is_some_and(Rational::is_zero) {
                rem.pop();
            }
        }
        (Self::from_coeffs(quot), Self::from_coeffs(rem))
    }

    fn monic(&self, ctx: &mut Context) -> Self {
        let Some(lc) = self.coeffs.last() else {
            return self.clone();
        };
        let out = self
            .coeffs
            .iter()
            .map(|c| c.divide(lc, ctx).unwrap())
            .collect();
        Self::from_coeffs(out)
    }

    fn gcd(&self, other: &Self, ctx: &mut Context) -> Self {
        let mut a = self.clone();
        let mut b = other.clone();
        while !b.is_zero() {
            let (_, r) = a.div_rem(&b, ctx);
            a = b;
            b = r.monic(ctx);
        }
        a.monic(ctx)
    }

    fn squarefree_part(&self, ctx: &mut Context) -> Self {
        match self.degree() {
            None | Some(0) => self.clone(),
            Some(1) => self.monic(ctx),
            Some(_) => {
                let d = self.derivative(ctx);
                let g = self.gcd(&d, ctx);
                let (q, r) = self.div_rem(&g, ctx);
                assert!(r.is_zero());
                q.monic(ctx)
            }
        }
    }

    fn sturm_chain_sqfree(&self, ctx: &mut Context) -> Vec<Self> {
        if self.is_zero() {
            return Vec::new();
        }
        if self.degree() == Some(0) {
            return vec![self.clone()];
        }
        let mut chain = Vec::new();
        let p0 = self.scale_positive_unit_lead(ctx);
        let p1 = p0.derivative(ctx).scale_positive_unit_lead(ctx);
        chain.push(p0);
        if !p1.is_zero() {
            chain.push(p1);
        }
        while chain.len() >= 2 && chain.last().unwrap().degree().unwrap_or(0) > 0 {
            let n = chain.len();
            let (_, r) = chain[n - 2].div_rem(&chain[n - 1], ctx);
            if r.is_zero() {
                break;
            }
            chain.push(r.negate(ctx).scale_positive_unit_lead(ctx));
        }
        chain
    }
}

fn sturm_variations(
    chain: &[DensePoly],
    point: Option<&Rational>,
    pos_inf: bool,
    ctx: &mut Context,
) -> usize {
    let mut prev: Option<bool> = None;
    let mut count = 0_usize;
    for p in chain {
        let sign = match point {
            Some(pt) => p.sign_at(pt, ctx),
            None => p.sign_at_inf(pos_inf),
        };
        if sign == Ordering::Equal {
            continue;
        }
        let pos = sign == Ordering::Greater;
        if prev.is_some_and(|p_pos| p_pos != pos) {
            count += 1;
        }
        prev = Some(pos);
    }
    count
}

fn oracle_closed_count_sqfree(
    sqfree: &DensePoly,
    lower: Option<&Rational>,
    upper: Option<&Rational>,
    ctx: &mut Context,
) -> usize {
    if sqfree.degree().is_none_or(|d| d == 0) {
        return 0;
    }
    let chain = sqfree.sturm_chain_sqfree(ctx);
    let left = sturm_variations(&chain, lower, false, ctx);
    let right = sturm_variations(&chain, upper, true, ctx);
    let corr = match lower {
        Some(l) => usize::from(sqfree.sign_at(l, ctx) == Ordering::Equal),
        None => 0,
    };
    left + corr - right
}

fn oracle_closed_count_poly(
    ring: &PolynomialRing<Rationals>,
    poly: &Polynomial<Rationals>,
    lower: Option<&Rational>,
    upper: Option<&Rational>,
    ctx: &mut Context,
) -> (usize, usize) {
    if poly.degree().is_none_or(|d| d == 0) {
        return (0, 0);
    }
    let decomp = yun_squarefree(ring, poly, ctx).unwrap();
    let mut distinct = 0_usize;
    let mut total = 0_usize;
    for entry in decomp.factors() {
        let dense = DensePoly::from_polynomial(entry.factor());
        let c = oracle_closed_count_sqfree(&dense, lower, upper, ctx);
        distinct += c;
        total += c * usize::try_from(entry.multiplicity()).unwrap();
    }
    (distinct, total)
}

/// Exact comparison of `center + sign * sqrt(radicand)` against `point` using
/// rational arithmetic only.
fn compare_radical(
    center: &Rational,
    radicand: &Rational,
    sign: i32,
    point: &Rational,
    ctx: &mut Context,
) -> Ordering {
    if sign == 0 {
        return center.compare(point, ctx).unwrap();
    }
    let dist = point.subtract(center, ctx).unwrap();
    if sign > 0 {
        if !dist.is_positive() {
            return Ordering::Greater;
        }
        let d_sq = dist.multiply(&dist, ctx).unwrap();
        radicand.compare(&d_sq, ctx).unwrap()
    } else {
        if !dist.is_negative() {
            return Ordering::Less;
        }
        let d_sq = dist.multiply(&dist, ctx).unwrap();
        d_sq.compare(radicand, ctx).unwrap()
    }
}

// ---------------------------------------------------------------------------
// Fixture TSV parsers with strict format checks

fn parse_real_roots_rows(text: &str) -> Result<Vec<[&str; 7]>, String> {
    let mut lines = text.lines().enumerate();
    match lines.next() {
        Some((_, line)) if line == REAL_ROOTS_HEADER => {}
        _ => return Err("line 1: expected the header row".to_owned()),
    }
    let mut rows = Vec::new();
    let mut ids = BTreeSet::new();
    for (index, line) in lines {
        let line_no = index + 1;
        if line.is_empty() || line.starts_with('#') {
            return Err(format!("line {line_no}: empty or comment line"));
        }
        let fields: Vec<&str> = line.split('\t').collect();
        let row = <[&str; 7]>::try_from(fields.as_slice())
            .map_err(|_| format!("line {line_no}: {} columns instead of 7", fields.len()))?;
        if !ids.insert(row[0]) {
            return Err(format!("line {line_no}: duplicate id {}", row[0]));
        }
        rows.push(row);
    }
    Ok(rows)
}

fn parse_root_count_work_rows(text: &str) -> Result<Vec<[&str; 6]>, String> {
    let mut lines = text.lines().enumerate();
    match lines.next() {
        Some((_, line)) if line == ROOT_COUNT_WORK_HEADER => {}
        _ => return Err("line 1: expected the header row".to_owned()),
    }
    let mut rows = Vec::new();
    let mut ids = BTreeSet::new();
    for (index, line) in lines {
        let line_no = index + 1;
        if line.is_empty() || line.starts_with('#') {
            return Err(format!("line {line_no}: empty or comment line"));
        }
        let fields: Vec<&str> = line.split('\t').collect();
        let row = <[&str; 6]>::try_from(fields.as_slice())
            .map_err(|_| format!("line {line_no}: {} columns instead of 6", fields.len()))?;
        if !ids.insert(row[0]) {
            return Err(format!("line {line_no}: duplicate id {}", row[0]));
        }
        rows.push(row);
    }
    Ok(rows)
}

// ---------------------------------------------------------------------------
// Property and integration tests

#[test]
fn isolated_roots_are_disjoint_unique_and_bracket_exact_roots() {
    let mut ctx = roomy_context();
    let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();
    let x = ring.generator(&mut ctx).unwrap();
    let mut seq = Sequence::new(ISOLATION_SEED);

    for idx in 0..ISOLATION_CASES {
        let poly = match idx % 4 {
            0 => {
                // Nonzero constants and linear polynomials.
                let deg = if idx % 20 == 0 { 0 } else { 1 };
                let mut terms = Vec::new();
                for d in 0..deg {
                    terms.push((d, random_rational(&mut seq, 7, &mut ctx)));
                }
                terms.push((deg, random_nonzero_rational(&mut seq, 7, &mut ctx)));
                poly_from_terms(&ring, &terms, &mut ctx)
            }
            1 => {
                // Random dense polynomial of degree 2..=6.
                let deg = u64::try_from(seq.next_in(2, 6)).unwrap();
                let mut terms = Vec::new();
                for d in 0..deg {
                    if seq.next_in(0, 2) != 0 {
                        terms.push((d, random_nonzero_rational(&mut seq, 7, &mut ctx)));
                    }
                }
                terms.push((deg, random_nonzero_rational(&mut seq, 7, &mut ctx)));
                poly_from_terms(&ring, &terms, &mut ctx)
            }
            2 => {
                // Mixed-multiplicity product of linear and quadratic factors.
                let lead = ring
                    .constant(&random_nonzero_rational(&mut seq, 5, &mut ctx), &mut ctx)
                    .unwrap();
                let mut acc = lead;
                let n_factors = seq.next_in(1, 3);
                for _ in 0..n_factors {
                    let mult = u64::try_from(seq.next_in(1, 3)).unwrap();
                    let factor = if seq.next_in(0, 1) == 0 {
                        let r = random_rational(&mut seq, 5, &mut ctx);
                        let c = ring.constant(&r, &mut ctx).unwrap();
                        ring.subtract(&x, &c, &mut ctx).unwrap()
                    } else {
                        let b = random_rational(&mut seq, 4, &mut ctx);
                        let c = random_nonzero_rational(&mut seq, 5, &mut ctx);
                        poly_from_terms(
                            &ring,
                            &[(0, c), (1, b), (2, Rational::from(1_i64))],
                            &mut ctx,
                        )
                    };
                    let pow = ring.power(&factor, mult, &mut ctx).unwrap();
                    acc = ring.multiply(&acc, &pow, &mut ctx).unwrap();
                }
                acc
            }
            _ => {
                // Close / touching-hull roots with quadratic and linear factors.
                let r1 = random_nonzero_rational(&mut seq, 4, &mut ctx);
                let r2 = r1.add(&q(1, 100, &mut ctx), &mut ctx).unwrap();
                let lin_shift = random_rational(&mut seq, 4, &mut ctx);
                let f1 = poly_from_terms(
                    &ring,
                    &[
                        (0, r1.negate(&mut ctx).unwrap()),
                        (2, Rational::from(1_i64)),
                    ],
                    &mut ctx,
                );
                let f2 = poly_from_terms(
                    &ring,
                    &[
                        (0, r2.negate(&mut ctx).unwrap()),
                        (2, Rational::from(1_i64)),
                    ],
                    &mut ctx,
                );
                let f3 = poly_from_terms(
                    &ring,
                    &[
                        (0, lin_shift.negate(&mut ctx).unwrap()),
                        (1, Rational::from(1_i64)),
                    ],
                    &mut ctx,
                );
                let p12 = ring.multiply(&f1, &f2, &mut ctx).unwrap();
                ring.multiply(&p12, &f3, &mut ctx).unwrap()
            }
        };

        case(format_args!("isolated_roots case {idx}"), || {
            let roots = isolate_real_roots(&ring, &poly, &mut ctx).unwrap();
            assert_eq!(roots.variable(), "x");
            assert_eq!(roots.completeness(), Completeness::Complete);

            let listed = roots.roots();
            assert_eq!(roots.count().distinct(), listed.len());
            let mult_sum: usize = listed
                .iter()
                .map(|r| usize::try_from(r.multiplicity()).unwrap())
                .sum();
            assert_eq!(roots.count().with_multiplicity(), mult_sum);

            // Strict ascending order and strict pairwise hull separation.
            for pair in listed.windows(2) {
                let u_i = pair[0].interval().1;
                let l_next = pair[1].interval().0;
                assert_eq!(u_i.compare(l_next, &mut ctx).unwrap(), Ordering::Less);
                assert_eq!(pair[0].compare(&pair[1], &mut ctx).unwrap(), Ordering::Less);
            }

            let dense_poly = DensePoly::from_polynomial(&poly);
            let sqfree_poly = dense_poly.squarefree_part(&mut ctx);

            for root in listed {
                assert!(root.multiplicity() >= 1);
                let (l, u) = root.interval();
                if let Some(r_val) = root.rational() {
                    assert!(root.defining_polynomial().is_none());
                    assert_eq!(l, r_val);
                    assert_eq!(u, r_val);
                    let eval = ring.evaluate(&poly, r_val, &mut ctx).unwrap();
                    assert!(eval.is_zero(), "rational root {r_val} must evaluate to 0");
                } else {
                    let def = root.defining_polynomial().expect("open root has def poly");
                    assert!(def.degree().unwrap() >= 2);
                    assert_eq!(def.coefficients().last(), Some(&Rational::from(1_i64)));

                    // Defining polynomial must be square-free and divide `poly`.
                    let deriv = ring.derivative(def, &mut ctx).unwrap();
                    let gcd = ring.gcd(def, &deriv, &mut ctx).unwrap();
                    assert_eq!(gcd.degree(), Some(0));
                    assert!(ring.remainder(&poly, def, &mut ctx).unwrap().is_zero());

                    assert_eq!(l.compare(u, &mut ctx).unwrap(), Ordering::Less);

                    // Nonzero endpoint values of opposite sign and unique root in (l, u).
                    let val_l = ring.evaluate(def, l, &mut ctx).unwrap();
                    let val_u = ring.evaluate(def, u, &mut ctx).unwrap();
                    assert!(!val_l.is_zero() && !val_u.is_zero());
                    assert_ne!(val_l.is_positive(), val_u.is_positive());

                    let dense_def = DensePoly::from_polynomial(def);
                    assert_eq!(
                        oracle_closed_count_sqfree(&dense_def, Some(l), Some(u), &mut ctx),
                        1
                    );
                    assert_eq!(
                        oracle_closed_count_sqfree(&sqfree_poly, Some(l), Some(u), &mut ctx),
                        1
                    );
                }
            }

            let oracle_total_distinct =
                oracle_closed_count_sqfree(&sqfree_poly, None, None, &mut ctx);
            assert_eq!(listed.len(), oracle_total_distinct);
        });
    }
}

#[test]
fn root_multiplicities_match_yun_squarefree_decomposition() {
    let mut ctx = roomy_context();
    let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();

    // 1. Degree-1 components and exact dyadic midpoint hits normalize to [r, r].
    let explicit_cases = [
        "(3*x - 2)^5 * (x + 1/3)^2",
        "(x - 1) * (x^2 + 1)",
        "(x - 1/2) * (x^2 + 1)",
        "(x - 2) * (x + 1) * (x^2 + 3)",
        "(x - 1/4)^3 * (x^2 - 2)^2",
        "-5/3 * (x + 2)^3 * x^2 * (x^2 - 2)^4 * (x^2 + 5)^2",
    ];

    for source in explicit_cases {
        let poly = parse_poly(&ring, source, &mut ctx);
        verify_multiplicities_against_yun(&ring, &poly, source, &mut ctx);
    }

    // Specifically verify rational normalization for degree-1 and midpoint cases.
    for (source, expected_rationals) in [
        ("(3*x - 2)^5 * (x + 1/3)^2", vec![(-1, 3, 2_u64), (2, 3, 5)]),
        ("(x - 2) * (x^2 - 2)", vec![(2, 1, 1)]),
        ("(x + 2) * (x - 2) * (x^2 + 3)", vec![(-2, 1, 1), (2, 1, 1)]),
    ] {
        let poly = parse_poly(&ring, source, &mut ctx);
        let roots = isolate_real_roots(&ring, &poly, &mut ctx).unwrap();
        for (root, (num, den, mult)) in roots
            .roots()
            .iter()
            .filter(|r| r.rational().is_some())
            .zip(expected_rationals.iter().copied())
        {
            let expected = q(num, den, &mut ctx);
            assert_eq!(root.rational(), Some(&expected), "{source}");
            assert!(root.defining_polynomial().is_none(), "{source}");
            assert_eq!(root.interval(), (&expected, &expected), "{source}");
            assert_eq!(root.multiplicity(), mult, "{source}");
        }
    }

    // Dyadic midpoint hit during refinement promotes to [r, r] as well.
    let single_rat = parse_poly(&ring, "(x - 1) * (x^2 + 1)", &mut ctx);
    let single_roots = isolate_real_roots(&ring, &single_rat, &mut ctx).unwrap();
    let refined_rat = single_roots.refine(&q(1, 2, &mut ctx), &mut ctx).unwrap();
    let one = q(1, 1, &mut ctx);
    assert_eq!(refined_rat.roots()[0].rational(), Some(&one));
    assert!(refined_rat.roots()[0].defining_polynomial().is_none());

    // 2. 50 seeded random mixed-multiplicity polynomials.
    let mut seq = Sequence::new(MULTIPLICITY_SEED);
    let x = ring.generator(&mut ctx).unwrap();
    for idx in 0..50 {
        let lead = ring
            .constant(&random_nonzero_rational(&mut seq, 5, &mut ctx), &mut ctx)
            .unwrap();
        let mut poly = lead;
        let factors = seq.next_in(1, 4);
        for _ in 0..factors {
            let mult = u64::try_from(seq.next_in(1, 4)).unwrap();
            let base = match seq.next_in(0, 2) {
                0 => {
                    let r = random_rational(&mut seq, 4, &mut ctx);
                    let c = ring.constant(&r, &mut ctx).unwrap();
                    ring.subtract(&x, &c, &mut ctx).unwrap()
                }
                1 => {
                    let c = random_nonzero_rational(&mut seq, 5, &mut ctx);
                    let b = random_rational(&mut seq, 4, &mut ctx);
                    poly_from_terms(
                        &ring,
                        &[(0, c), (1, b), (2, Rational::from(1_i64))],
                        &mut ctx,
                    )
                }
                _ => {
                    let r = random_nonzero_rational(&mut seq, 3, &mut ctx);
                    let lin = ring
                        .subtract(&x, &ring.constant(&r, &mut ctx).unwrap(), &mut ctx)
                        .unwrap();
                    let irr = poly_from_terms(
                        &ring,
                        &[(0, Rational::from(1_i64)), (2, Rational::from(1_i64))],
                        &mut ctx,
                    );
                    ring.multiply(&lin, &irr, &mut ctx).unwrap()
                }
            };
            let pow = ring.power(&base, mult, &mut ctx).unwrap();
            poly = ring.multiply(&poly, &pow, &mut ctx).unwrap();
        }
        verify_multiplicities_against_yun(
            &ring,
            &poly,
            &format!("multiplicity seeded {idx}"),
            &mut ctx,
        );
    }
}

fn verify_multiplicities_against_yun(
    ring: &PolynomialRing<Rationals>,
    poly: &Polynomial<Rationals>,
    label: &str,
    ctx: &mut Context,
) {
    let decomp = yun_squarefree(ring, poly, ctx).unwrap();
    let roots = isolate_real_roots(ring, poly, ctx).unwrap();

    let mut expected_total_mult = 0_usize;
    for entry in decomp.factors() {
        let factor = entry.factor();
        let m = entry.multiplicity();
        let dense = DensePoly::from_polynomial(factor);
        let factor_roots = oracle_closed_count_sqfree(&dense, None, None, ctx);
        expected_total_mult += factor_roots * usize::try_from(m).unwrap();

        let mut matched_for_factor = 0_usize;
        for root in roots.roots() {
            let belongs = if let Some(r_val) = root.rational() {
                ring.evaluate(factor, r_val, ctx).unwrap().is_zero()
            } else {
                let def = root.defining_polynomial().unwrap();
                let g = multimodular_gcd(ring, factor, def, ctx).unwrap();
                if g.degree().is_none_or(|d| d == 0) {
                    false
                } else {
                    let (l, u) = root.interval();
                    oracle_closed_count_sqfree(
                        &DensePoly::from_polynomial(&g),
                        Some(l),
                        Some(u),
                        ctx,
                    ) == 1
                }
            };
            if belongs {
                assert_eq!(root.multiplicity(), m, "{label}: multiplicity mismatch");
                matched_for_factor += 1;
            }
        }
        assert_eq!(
            matched_for_factor, factor_roots,
            "{label}: root count mismatch for factor"
        );
    }

    assert_eq!(
        roots.count().with_multiplicity(),
        expected_total_mult,
        "{label}: total multiplicity"
    );
}

#[test]
fn count_real_roots_matches_independent_sign_variation_count() {
    let mut ctx = roomy_context();
    let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();

    // 1. Explicit cases across unbounded, half-unbounded, closed, and point intervals.
    for (source, bounds, expected) in [
        ("3/7", [None, None], (0, 0)),
        ("(x^2 + 1)^3", [Some("-10"), Some("10")], (0, 0)),
        ("-7*(x+2)^3*x^2*(x-1)^4*(x^2+1)", [None, None], (3, 9)),
        ("-7*(x+2)^3*x^2*(x-1)^4*(x^2+1)", [None, Some("0")], (2, 5)),
        ("-7*(x+2)^3*x^2*(x-1)^4*(x^2+1)", [Some("0"), None], (2, 6)),
        (
            "-7*(x+2)^3*x^2*(x-1)^4*(x^2+1)",
            [Some("-2"), Some("1")],
            (3, 9),
        ),
        (
            "-7*(x+2)^3*x^2*(x-1)^4*(x^2+1)",
            [Some("-1"), Some("1")],
            (2, 6),
        ),
        (
            "-7*(x+2)^3*x^2*(x-1)^4*(x^2+1)",
            [Some("-2"), Some("-2")],
            (1, 3),
        ),
        (
            "-7*(x+2)^3*x^2*(x-1)^4*(x^2+1)",
            [Some("0"), Some("0")],
            (1, 2),
        ),
        (
            "-7*(x+2)^3*x^2*(x-1)^4*(x^2+1)",
            [Some("1"), Some("1")],
            (1, 4),
        ),
        (
            "-7*(x+2)^3*x^2*(x-1)^4*(x^2+1)",
            [Some("-1"), Some("-1")],
            (0, 0),
        ),
        ("(x^2 - 2)^2 * (x^2 - 3)", [Some("-2"), Some("-1")], (2, 3)),
        (
            "(x^2 - 2)^2 * (x^2 - 3)",
            [Some("-7/5"), Some("7/5")],
            (0, 0),
        ),
        (
            "(x^2 - 2)^2 * (x^2 - 3)",
            [Some("-3/2"), Some("3/2")],
            (2, 4),
        ),
    ] {
        let poly = parse_poly(&ring, source, &mut ctx);
        let lower = bounds[0].map(|s| parse_rational(s, &mut ctx));
        let upper = bounds[1].map(|s| parse_rational(s, &mut ctx));
        let count = count_real_roots(&poly, lower.as_ref(), upper.as_ref(), &mut ctx).unwrap();
        assert_eq!(
            (count.distinct(), count.with_multiplicity()),
            expected,
            "{source} on [{:?}, {:?}]",
            bounds[0],
            bounds[1]
        );
        let oracle =
            oracle_closed_count_poly(&ring, &poly, lower.as_ref(), upper.as_ref(), &mut ctx);
        assert_eq!(oracle, expected, "oracle mismatch for {source}");
    }

    // 2. 50 seeded random polynomials checked against independent sign-variation oracle.
    let mut seq = Sequence::new(COUNT_SEED);
    let x = ring.generator(&mut ctx).unwrap();
    for idx in 0..50 {
        let deg = u64::try_from(seq.next_in(1, 5)).unwrap();
        let mut terms = Vec::new();
        for d in 0..deg {
            if seq.next_in(0, 2) != 0 {
                terms.push((d, random_nonzero_rational(&mut seq, 5, &mut ctx)));
            }
        }
        terms.push((deg, random_nonzero_rational(&mut seq, 5, &mut ctx)));
        let base = poly_from_terms(&ring, &terms, &mut ctx);
        let r_pt = random_rational(&mut seq, 3, &mut ctx);
        let lin = ring
            .subtract(&x, &ring.constant(&r_pt, &mut ctx).unwrap(), &mut ctx)
            .unwrap();
        let lin_sq = ring.multiply(&lin, &lin, &mut ctx).unwrap();
        let poly = ring.multiply(&base, &lin_sq, &mut ctx).unwrap();

        let interval_shapes = [
            (None, None),
            (None, Some(Rational::from(0_i64))),
            (Some(Rational::from(0_i64)), None),
            (Some(q(-2, 1, &mut ctx)), Some(q(2, 1, &mut ctx))),
            (Some(q(-1, 3, &mut ctx)), Some(q(5, 4, &mut ctx))),
            (Some(r_pt.clone()), Some(r_pt.clone())),
            (Some(q(1, 2, &mut ctx)), Some(q(1, 2, &mut ctx))),
        ];
        for (lower, upper) in interval_shapes {
            let count = count_real_roots(&poly, lower.as_ref(), upper.as_ref(), &mut ctx).unwrap();
            let oracle =
                oracle_closed_count_poly(&ring, &poly, lower.as_ref(), upper.as_ref(), &mut ctx);
            assert_eq!(
                (count.distinct(), count.with_multiplicity()),
                oracle,
                "count_real_roots case {idx} on [{lower:?}, {upper:?}]"
            );
        }
    }
}

#[test]
fn refine_shrinks_intervals_within_requested_width_bound() {
    let mut ctx = roomy_context();
    let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();

    let sources = [
        "(x - 1) * (x^2 - 2)",
        "(x^2 - 2)^3 * (x^2 - 3)^2 * (3*x - 1)",
        "x^3 - 3*x + 1",
    ];
    let widths = [
        q(1000, 1, &mut ctx),
        q(1, 1, &mut ctx),
        q(1, 10, &mut ctx),
        q(1, 1000, &mut ctx),
        q(1, 100_000, &mut ctx),
    ];

    for source in sources {
        let poly = parse_poly(&ring, source, &mut ctx);
        let original = isolate_real_roots(&ring, &poly, &mut ctx).unwrap();

        for width in &widths {
            let refined = original.refine(width, &mut ctx).unwrap();
            assert_eq!(refined.variable(), original.variable());
            assert_eq!(refined.completeness(), Completeness::Complete);
            assert_eq!(refined.count(), original.count());
            assert_eq!(refined.roots().len(), original.roots().len());

            for pair in refined.roots().windows(2) {
                assert_eq!(
                    pair[0]
                        .interval()
                        .1
                        .compare(pair[1].interval().0, &mut ctx)
                        .unwrap(),
                    Ordering::Less
                );
            }

            for (old, new) in original.roots().iter().zip(refined.roots()) {
                let single = old.refine(width, &mut ctx).unwrap();
                assert_eq!(single.interval(), new.interval());
                assert_eq!(single.multiplicity(), old.multiplicity());

                assert_eq!(new.multiplicity(), old.multiplicity());
                let (old_l, old_u) = old.interval();
                let (new_l, new_u) = new.interval();
                assert_ne!(new_l.compare(old_l, &mut ctx).unwrap(), Ordering::Less);
                assert_ne!(new_u.compare(old_u, &mut ctx).unwrap(), Ordering::Greater);

                let span = new_u.subtract(new_l, &mut ctx).unwrap();
                assert_ne!(span.compare(width, &mut ctx).unwrap(), Ordering::Greater);

                if let Some(r_val) = old.rational() {
                    assert_eq!(new.rational(), Some(r_val));
                    assert_eq!(new.interval(), (r_val, r_val));
                    assert!(new.defining_polynomial().is_none());
                } else {
                    let old_def = old.defining_polynomial().unwrap();
                    let new_def = new.defining_polynomial().unwrap();
                    assert_poly_eq(old_def, new_def, source);
                    assert_eq!(old.compare(new, &mut ctx).unwrap(), Ordering::Equal);
                    assert_eq!(old.compare(&single, &mut ctx).unwrap(), Ordering::Equal);
                }
            }
        }
    }

    // Already-satisfied width leaves open intervals unchanged.
    let quad = parse_poly(&ring, "x^2 - 2", &mut ctx);
    let quad_roots = isolate_real_roots(&ring, &quad, &mut ctx).unwrap();
    let wide_refined = quad_roots
        .refine(&q(10_000, 1, &mut ctx), &mut ctx)
        .unwrap();
    assert_eq!(
        wide_refined.roots()[0].interval(),
        quad_roots.roots()[0].interval()
    );
    assert_eq!(
        wide_refined.roots()[1].interval(),
        quad_roots.roots()[1].interval()
    );

    // RealRoot::from_rational and RealRoot::compare across multiplicities & variables.
    let ring_t = PolynomialRing::new(Rationals, "t", &mut ctx).unwrap();
    let repeated = parse_poly(&ring_t, "(t^2 - 2)^3 * (t^2 + 1)", &mut ctx);
    let repeated_roots = isolate_real_roots(&ring_t, &repeated, &mut ctx).unwrap();

    let sqrt2_x = &quad_roots.roots()[1];
    let sqrt2_t = &repeated_roots.roots()[1];
    assert_eq!(sqrt2_x.compare(sqrt2_t, &mut ctx).unwrap(), Ordering::Equal);
    assert_eq!(sqrt2_t.compare(sqrt2_x, &mut ctx).unwrap(), Ordering::Equal);

    let r_below = RealRoot::from_rational(&q(7, 5, &mut ctx), &mut ctx).unwrap();
    let r_above = RealRoot::from_rational(&q(3, 2, &mut ctx), &mut ctx).unwrap();
    assert_eq!(r_below.rational(), Some(&q(7, 5, &mut ctx)));
    assert!(r_below.defining_polynomial().is_none());
    assert_eq!(r_below.multiplicity(), 1);
    assert_eq!(r_below.compare(sqrt2_x, &mut ctx).unwrap(), Ordering::Less);
    assert_eq!(sqrt2_x.compare(&r_above, &mut ctx).unwrap(), Ordering::Less);
    assert_eq!(r_below.compare(&r_above, &mut ctx).unwrap(), Ordering::Less);

    // Distinct close roots compare correctly.
    let close = parse_poly(&ring, "(x^2 - 2) * (x^2 - 2000001/1000000)", &mut ctx);
    let close_roots = isolate_real_roots(&ring, &close, &mut ctx).unwrap();
    assert_eq!(close_roots.roots().len(), 4);
    assert_eq!(
        close_roots.roots()[2]
            .compare(&close_roots.roots()[3], &mut ctx)
            .unwrap(),
        Ordering::Less
    );
}

#[test]
fn endpoint_comparisons_use_corrected_rational_compare() {
    let mut build_ctx = roomy_context();
    let two = Rational::from(2_i64);
    let one = Rational::from(1_i64);
    let three = Rational::from(3_i64);

    // Build 601-bit integers: base = 2^600, d = 2^600 + 3 (odd, coprime to base+1 and base+2).
    let base = two.power(600, &mut build_ctx).unwrap();
    let num1 = base.add(&one, &mut build_ctx).unwrap();
    let num2 = base.add(&two, &mut build_ctx).unwrap();
    let den = base.add(&three, &mut build_ctx).unwrap();

    let r1 = Rational::new(
        num1.numerator().clone(),
        den.numerator().clone(),
        &mut build_ctx,
    )
    .unwrap();
    let r2 = Rational::new(
        num2.numerator().clone(),
        den.numerator().clone(),
        &mut build_ctx,
    )
    .unwrap();

    // Near max_integer_bits = 1024: a subtraction preflight would require ~1203 bits
    // and fail, while corrected Rational::compare uses SameDenominator and succeeds.
    let mut ctx = Context::new(
        Limits::new()
            .with_max_integer_bits(1024)
            .with_max_work(1_000_000),
        CancelFlag::new(),
    );
    let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();
    let linear = parse_poly(&ring, "x - 1", &mut ctx);

    let root1 = RealRoot::from_rational(&r1, &mut ctx).unwrap();
    let root2 = RealRoot::from_rational(&r2, &mut ctx).unwrap();
    assert_eq!(root1.compare(&root2, &mut ctx).unwrap(), Ordering::Less);
    assert_eq!(root1.compare(&root1, &mut ctx).unwrap(), Ordering::Equal);

    // count_real_roots with large same-denominator bounds succeeds near 1024 bits.
    let count = count_real_roots(&linear, Some(&r1), Some(&r2), &mut ctx).unwrap();
    assert_eq!((count.distinct(), count.with_multiplicity()), (0, 0));

    // Reversed large bounds report FaultKind::InvalidInterval rather than ResourceLimit.
    let err = count_real_roots(&linear, Some(&r2), Some(&r1), &mut ctx).unwrap_err();
    assert_fault(&err, FaultKind::InvalidInterval, "reversed large bounds");

    // BitLengths shortcut: 2^900 / 3 vs open root of x^2 - 2 without evaluating poly(2^900 / 3).
    let huge = two
        .power(900, &mut build_ctx)
        .unwrap()
        .divide(&three, &mut build_ctx)
        .unwrap();
    let huge_root = RealRoot::from_rational(&huge, &mut ctx).unwrap();
    let quad = parse_poly(&ring, "x^2 - 2", &mut ctx);
    let quad_roots = isolate_real_roots(&ring, &quad, &mut ctx).unwrap();
    assert_eq!(
        quad_roots.roots()[1].compare(&huge_root, &mut ctx).unwrap(),
        Ordering::Less
    );
    assert_eq!(
        huge_root.compare(&quad_roots.roots()[1], &mut ctx).unwrap(),
        Ordering::Greater
    );

    // Genuine cross-product overflow when distinct non-dyadic denominators exceed max_integer_bits.
    let den_other = base.add(&Rational::from(5_i64), &mut build_ctx).unwrap();
    let r_cross = Rational::new(
        num1.numerator().clone(),
        den_other.numerator().clone(),
        &mut build_ctx,
    )
    .unwrap();
    let root_cross = RealRoot::from_rational(&r_cross, &mut ctx).unwrap();
    let err = root_cross.compare(&root1, &mut ctx).unwrap_err();
    assert_limit(&err, LimitField::IntegerBits, "cross-product overflow");

    let mut wide = roomy_context();
    assert_eq!(
        root_cross.compare(&root1, &mut wide).unwrap(),
        Ordering::Less
    );
}

#[test]
fn zero_polynomial_reports_outside_domain_for_roots_and_counts() {
    let mut ctx = roomy_context();
    let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();
    let zero = ring.zero(&mut ctx).unwrap();
    let one = Rational::from(1_i64);
    let zero_rat = Rational::from(0_i64);

    let err = isolate_real_roots(&ring, &zero, &mut ctx).unwrap_err();
    assert_fault(&err, FaultKind::OutsideDomain, "isolate zero polynomial");

    let err = count_real_roots(&zero, None, None, &mut ctx).unwrap_err();
    assert_fault(&err, FaultKind::OutsideDomain, "count zero unbounded");

    let err = count_real_roots(&zero, Some(&one), Some(&one), &mut ctx).unwrap_err();
    assert_fault(&err, FaultKind::OutsideDomain, "count zero point [1, 1]");

    let err = count_real_roots(&zero, Some(&zero_rat), Some(&one), &mut ctx).unwrap_err();
    assert_fault(&err, FaultKind::OutsideDomain, "count zero [0, 1]");

    assert_eq!(ctx.retained(), Storage::ZERO);
}

#[test]
fn invalid_interval_reports_for_reversed_bounds_and_nonpositive_width() {
    let mut ctx = roomy_context();
    let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();
    let linear = parse_poly(&ring, "x", &mut ctx);
    let quad = parse_poly(&ring, "(x - 1) * (x^2 - 2)", &mut ctx);
    let roots = isolate_real_roots(&ring, &quad, &mut ctx).unwrap();
    let retained_before = ctx.retained();

    // Reversed bounds in count_real_roots.
    let err = count_real_roots(
        &linear,
        Some(&q(2, 1, &mut ctx)),
        Some(&q(-2, 1, &mut ctx)),
        &mut ctx,
    )
    .unwrap_err();
    assert_fault(&err, FaultKind::InvalidInterval, "reversed integer bounds");
    assert_eq!(ctx.retained(), retained_before);

    let err = count_real_roots(
        &linear,
        Some(&q(1, 3, &mut ctx)),
        Some(&q(1, 4, &mut ctx)),
        &mut ctx,
    )
    .unwrap_err();
    assert_fault(
        &err,
        FaultKind::InvalidInterval,
        "reversed fractional bounds",
    );
    assert_eq!(ctx.retained(), retained_before);

    // Zero and negative widths in RealRoots::refine and RealRoot::refine.
    for width in [Rational::from(0_i64), q(-1, 2, &mut ctx)] {
        let err = roots.refine(&width, &mut ctx).unwrap_err();
        assert_fault(
            &err,
            FaultKind::InvalidInterval,
            "RealRoots::refine non-positive",
        );
        assert_eq!(ctx.retained(), retained_before);

        for root in roots.roots() {
            let err = root.refine(&width, &mut ctx).unwrap_err();
            assert_fault(
                &err,
                FaultKind::InvalidInterval,
                "RealRoot::refine non-positive",
            );
            assert_eq!(ctx.retained(), retained_before);
        }
    }

    // Oversized max_width storage is rejected at LimitScope::Value before width check.
    let small_root = RealRoot::from_rational(&Rational::from(1_i64), &mut ctx).unwrap();
    let wide_neg = q(-2, 1, &mut ctx).power(661, &mut ctx).unwrap();
    let max_bytes = wide_neg
        .storage()
        .bytes
        .checked_sub(1)
        .expect("rational width storage non-zero");
    let mut tight_storage_ctx = Context::new(
        Limits::new()
            .with_max_integer_bits(4096)
            .with_max_storage_bytes(max_bytes),
        CancelFlag::new(),
    );
    assert!(
        small_root
            .refine(&Rational::from(1_i64), &mut tight_storage_ctx)
            .is_ok(),
        "receiver and small width must fit tight_storage_ctx"
    );
    let retained_before = tight_storage_ctx.retained();
    let err = small_root
        .refine(&wide_neg, &mut tight_storage_ctx)
        .unwrap_err();
    assert_limit(
        &err,
        LimitField::StorageBytes,
        "oversized max_width storage",
    );
    assert_eq!(tight_storage_ctx.retained(), retained_before);
}

#[test]
fn real_roots_fixture_192_rows_match_expected() {
    // Reject malformed TSV inputs.
    let sample_row = "roots_000\t(1)*(x-(0))^2\t2@0@0@0\t-5\t8\t1\t2";
    for (bad, expected_err) in [
        (format!("{sample_row}\n"), "line 1: expected the header row"),
        (
            format!("# {REAL_ROOTS_HEADER}\n{sample_row}\n"),
            "line 1: expected the header row",
        ),
        (
            format!("{REAL_ROOTS_HEADER}\n# comment\n{sample_row}\n"),
            "line 2: empty or comment line",
        ),
        (
            format!("{REAL_ROOTS_HEADER}\n{sample_row}\n\n"),
            "line 3: empty or comment line",
        ),
        (
            format!("{REAL_ROOTS_HEADER}\nroots_000\t(1)\n"),
            "line 2: 2 columns instead of 7",
        ),
        (
            format!("{REAL_ROOTS_HEADER}\n{sample_row}\n{sample_row}\n"),
            "line 3: duplicate id roots_000",
        ),
    ] {
        assert_eq!(parse_real_roots_rows(&bad), Err(expected_err.to_owned()));
    }

    let rows = parse_real_roots_rows(REAL_ROOTS_FIXTURE).unwrap();
    assert_eq!(rows.len(), 192, "expected exactly 192 data rows");

    let mut ctx = roomy_context();
    let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();
    let refine_width = q(1, 1000, &mut ctx);

    for [id, source, expected, lower_s, upper_s, distinct_s, total_s] in rows {
        let poly = parse_poly(&ring, source, &mut ctx);
        let roots =
            isolate_real_roots(&ring, &poly, &mut ctx).unwrap_or_else(|e| panic!("{id}: {e}"));
        let refined = roots
            .refine(&refine_width, &mut ctx)
            .unwrap_or_else(|e| panic!("{id}: {e}"));

        type RootDescriptor = (u64, Rational, Rational, i32);
        let descriptors: Vec<RootDescriptor> = if expected == "-" {
            Vec::new()
        } else {
            expected
                .split('#')
                .map(|piece| {
                    let parts: Vec<&str> = piece.split('@').collect();
                    assert_eq!(parts.len(), 4, "{id}: malformed descriptor {piece}");
                    (
                        parts[0].parse::<u64>().unwrap(),
                        parse_rational(parts[1], &mut ctx),
                        parse_rational(parts[2], &mut ctx),
                        parts[3].parse::<i32>().unwrap(),
                    )
                })
                .collect()
        };

        assert_eq!(roots.roots().len(), descriptors.len(), "{id}: root count");
        assert_eq!(
            refined.roots().len(),
            descriptors.len(),
            "{id}: refined count"
        );

        for result in [&roots, &refined] {
            for pair in result.roots().windows(2) {
                assert_eq!(
                    pair[0]
                        .interval()
                        .1
                        .compare(pair[1].interval().0, &mut ctx)
                        .unwrap(),
                    Ordering::Less,
                    "{id}: hulls not strictly disjoint"
                );
            }
            let mut matched = vec![false; descriptors.len()];
            for root in result.roots() {
                let (a, b) = root.interval();
                let matches: Vec<(usize, &RootDescriptor)> = descriptors
                    .iter()
                    .enumerate()
                    .filter(|(_, (_, c, r, s))| {
                        if *s == 0 {
                            if let Some(val) = root.rational() {
                                val == c
                            } else if let Some(def) = root.defining_polynomial() {
                                // Non-dyadic rational root sharing a higher-degree square-free
                                // component is bracketed strictly in (a, b) with def(c) == 0.
                                a.compare(c, &mut ctx).unwrap() == Ordering::Less
                                    && c.compare(b, &mut ctx).unwrap() == Ordering::Less
                                    && ring.evaluate(def, c, &mut ctx).unwrap().is_zero()
                            } else {
                                false
                            }
                        } else {
                            root.rational().is_none()
                                && root.defining_polynomial().is_some()
                                && compare_radical(c, r, *s, a, &mut ctx) == Ordering::Greater
                                && compare_radical(c, r, *s, b, &mut ctx) == Ordering::Less
                        }
                    })
                    .collect();
                assert_eq!(matches.len(), 1, "{id}: expected unique match for {root:?}");
                let (idx, (mult, _, _, _)) = matches[0];
                assert!(!matched[idx], "{id}: descriptor {idx} matched twice");
                matched[idx] = true;
                assert_eq!(root.multiplicity(), *mult, "{id}: multiplicity");
            }
            assert!(matched.iter().all(|flag| *flag), "{id}: unmatched roots");
        }

        for (old, new) in roots.roots().iter().zip(refined.roots()) {
            assert_ne!(
                new.interval()
                    .0
                    .compare(old.interval().0, &mut ctx)
                    .unwrap(),
                Ordering::Less,
                "{id}: refined lower escaped hull"
            );
            assert_ne!(
                new.interval()
                    .1
                    .compare(old.interval().1, &mut ctx)
                    .unwrap(),
                Ordering::Greater,
                "{id}: refined upper escaped hull"
            );
            let span = new
                .interval()
                .1
                .subtract(new.interval().0, &mut ctx)
                .unwrap();
            assert_ne!(
                span.compare(&refine_width, &mut ctx).unwrap(),
                Ordering::Greater,
                "{id}: refined width exceeds bound"
            );
            match (old.defining_polynomial(), new.defining_polynomial()) {
                (None, None) => {}
                (Some(op), Some(np)) => assert_poly_eq(op, np, id),
                (Some(op), None) => {
                    let r = new.rational().expect("promoted rational root");
                    assert!(
                        ring.evaluate(op, r, &mut ctx).unwrap().is_zero(),
                        "{id}: promoted rational root is not a root of defining polynomial"
                    );
                }
                (None, Some(_)) => panic!("{id}: rational root turned into open interval"),
            }
        }

        let lower = parse_rational(lower_s, &mut ctx);
        let upper = parse_rational(upper_s, &mut ctx);
        let expected_distinct = distinct_s.parse::<usize>().unwrap();
        let expected_total = total_s.parse::<usize>().unwrap();
        let counted = count_real_roots(&poly, Some(&lower), Some(&upper), &mut ctx).unwrap();
        assert_eq!(counted.distinct(), expected_distinct, "{id}: distinct");
        assert_eq!(counted.with_multiplicity(), expected_total, "{id}: total");
        assert_eq!(
            count_real_roots(&poly, None, None, &mut ctx).unwrap(),
            roots.count(),
            "{id}: unbounded count"
        );
    }
}

#[test]
fn root_count_work_fixture_2_rows_match_expected() {
    let sample_row = "legendre-128\tx\t-1\t1\t1\t1";
    for (bad, expected_err) in [
        (format!("{sample_row}\n"), "line 1: expected the header row"),
        (
            format!("# {ROOT_COUNT_WORK_HEADER}\n{sample_row}\n"),
            "line 1: expected the header row",
        ),
        (
            format!("{ROOT_COUNT_WORK_HEADER}\n# comment\n{sample_row}\n"),
            "line 2: empty or comment line",
        ),
        (
            format!("{ROOT_COUNT_WORK_HEADER}\n{sample_row}\n\n"),
            "line 3: empty or comment line",
        ),
        (
            format!("{ROOT_COUNT_WORK_HEADER}\nlegendre-128\tx\n"),
            "line 2: 2 columns instead of 6",
        ),
        (
            format!("{ROOT_COUNT_WORK_HEADER}\n{sample_row}\n{sample_row}\n"),
            "line 3: duplicate id legendre-128",
        ),
    ] {
        assert_eq!(
            parse_root_count_work_rows(&bad),
            Err(expected_err.to_owned())
        );
    }

    let rows = parse_root_count_work_rows(ROOT_COUNT_WORK_FIXTURE).unwrap();
    assert_eq!(rows.len(), 2, "expected exactly 2 data rows");

    let mut parse_ctx = roomy_context();
    let ring = PolynomialRing::new(Rationals, "x", &mut parse_ctx).unwrap();

    for [id, poly_src, lower_s, upper_s, distinct_s, mult_s] in rows {
        let poly = parse_poly(&ring, poly_src, &mut parse_ctx);
        let lower = parse_rational(lower_s, &mut parse_ctx);
        let upper = parse_rational(upper_s, &mut parse_ctx);
        let expected_distinct = distinct_s.parse::<usize>().unwrap();
        let expected_mult = mult_s.parse::<usize>().unwrap();

        let mut count_ctx = roomy_context();
        let counted = count_real_roots(&poly, Some(&lower), Some(&upper), &mut count_ctx)
            .unwrap_or_else(|e| panic!("{id}: {e}"));
        assert_eq!(counted.distinct(), expected_distinct, "{id}: distinct");
        assert_eq!(
            counted.with_multiplicity(),
            expected_mult,
            "{id}: multiplicity"
        );

        // Measure minimum max_integer_bits where count_real_roots succeeds.
        let mut lo_bits = 1_u64;
        let mut hi_bits = 4096_u64;
        while lo_bits < hi_bits {
            let mid = lo_bits + (hi_bits - lo_bits) / 2;
            let mut probe_ctx = Context::new(
                Limits::new()
                    .with_max_work(u64::MAX)
                    .with_max_nodes(1 << 32)
                    .with_max_storage_bytes(1 << 40)
                    .with_max_integer_bits(mid),
                CancelFlag::new(),
            );
            if count_real_roots(&poly, Some(&lower), Some(&upper), &mut probe_ctx).is_ok() {
                hi_bits = mid;
            } else {
                lo_bits = mid + 1;
            }
        }

        // Verify exact explicit bounds succeed on the measured work and bit budgets.
        let explicit_work_cap = if id == "legendre-128" {
            700_000
        } else {
            200_000
        };
        assert!(
            count_ctx.work_used() <= explicit_work_cap,
            "{id}: work {} exceeded cap {explicit_work_cap}",
            count_ctx.work_used()
        );
        let mut explicit_ctx = Context::new(
            Limits::new()
                .with_max_work(explicit_work_cap)
                .with_max_nodes(1 << 20)
                .with_max_storage_bytes(1 << 24)
                .with_max_integer_bits(lo_bits),
            CancelFlag::new(),
        );
        let explicit_count = count_real_roots(&poly, Some(&lower), Some(&upper), &mut explicit_ctx)
            .unwrap_or_else(|e| panic!("{id} explicit limits: {e}"));
        assert_eq!(explicit_count, counted, "{id}: explicit count");

        // Tight max_integer_bits below min_integer_bits must fail cleanly with
        // ResourceLimit(IntegerBits) before coefficient growth without panicking.
        for tight_bits in [64_u64, 128, lo_bits.saturating_sub(1)] {
            let mut tight_ctx = Context::new(
                Limits::new()
                    .with_max_work(u64::MAX)
                    .with_max_nodes(1 << 32)
                    .with_max_storage_bytes(1 << 40)
                    .with_max_integer_bits(tight_bits),
                CancelFlag::new(),
            );
            let err =
                count_real_roots(&poly, Some(&lower), Some(&upper), &mut tight_ctx).unwrap_err();
            assert_limit(
                &err,
                LimitField::IntegerBits,
                &format!("{id} tight_bits={tight_bits}"),
            );
            assert_eq!(tight_ctx.retained(), Storage::ZERO);
        }
    }
}
