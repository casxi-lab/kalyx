//! Integration and property tests for complete univariate polynomial
//! factorization over $\mathbb{Q}$.
//!
//! These tests exercise `kalyx::algebra::factor_univariate`, `Factorization`,
//! `IrreducibleFactor`, and the factorization constants strictly through
//! public library interfaces:
//!
//! - `factorization_recompose_matches_input_and_orders_factors`: boundary
//!   cases (zero, nonzero constants, linear, negative non-monic, repeated
//!   factors, higher-degree irreducibles, variable mismatch), 120 fixed-seed
//!   random polynomials verifying exact recomposition, monic degree `>= 1`
//!   factors, strict ascending `(degree, canonical coefficient)` ordering, and
//!   deterministic display with exact `max_output_bytes` boundary enforcement;
//! - `deterministic_good_prime_selection_obeys_prime_and_modulus_bounds`:
//!   public contract bounds, deterministic ascending prime selection skipping
//!   bad leading-coefficient and discriminant primes, repeatable work counts
//!   across independent runs, and `ResourceLimit(Work)` under tight budgets;
//! - `independent_irreducibility_check_confirms_factors_up_to_degree_five`:
//!   independent Rational-Root and Kronecker quadratic-factor verification of
//!   every output factor of degree `<= 5` across diverse linear, quadratic,
//!   cubic, quartic (`q = 0` and `q != 0`), and quintic inputs;
//! - `berlekamp_matrix_reservation_returns_resource_limit_without_panic`:
//!   Berlekamp $d^2$ matrix storage reservation failing cleanly with
//!   `ResourceLimit(Nodes)` or `ResourceLimit(StorageBytes)`, without panicking
//!   or leaking retained storage;
//! - `swinnerton_dyer_inputs_succeed_or_hit_work_limit_without_panic`:
//!   Swinnerton-Dyer-type polynomials under default `Limits::new()` (plus
//!   verification of the degree-16 case under raised `max_work`) with zero
//!   panics and zero leaked reservations;
//! - `factorization_fixture_matches_all_320_cases`: strict TSV validation and
//!   exact verification of all 320 rows of `tests/fixtures/factorization.tsv`;
//! - `representative_factor_and_apart_inputs_obey_exact_limits_and_cancellation`:
//!   exact resource-limit boundaries, one-below `ResourceLimit` checks, Berlekamp
//!   $d^2$ matrix reservation boundaries, and cancellation at every charge point
//!   for representative `factor` and `apart` requests;
//! - `seeded_random_factor_and_apart_requests_never_panic`: 1,000 fixed-seed
//!   random `factor` and `apart` requests through `execute` and `serialize` on
//!   a 2 MiB test thread stack with zero panics and bounded fallback error lines.

#![allow(
    clippy::panic,
    clippy::unwrap_used,
    clippy::expect_used,
    reason = "integration and property tests panic with diagnostic context on failed invariants"
)]

use std::cmp::Ordering;
use std::collections::BTreeSet;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering as AtomicOrdering};
use std::time::Instant;

use kalyx::algebra::{
    FACTOR_MAX_PRIME_MODULUS, FACTOR_MAX_PRIMES, INDEPENDENT_IRREDUCIBILITY_MAX_DEGREE,
    factor_univariate,
};
use kalyx::coefficient::Rationals;
use kalyx::command::{Answer, serialize};
use kalyx::context::{CancelFlag, CancelProbe, Clock, Storage};
use kalyx::number::{Integer, Rational};
use kalyx::polynomial::{Polynomial, PolynomialRing};
use kalyx::{
    Context, Error, ErrorKind, FaultKind, LimitAmount, LimitField, LimitId, LimitScope, Limits,
    MathState, Outcome, Request, Settled, execute, parse,
};

/// Number of fixed-seed random polynomials checked in the recomposition and
/// ordering property test.
const RANDOM_CASES: u64 = 120;

/// Fixed seed for the random factorization property suite.
const FACTORIZATION_SEED: u64 = 0x4641_4354_4F52_0001;

/// Exact header line required by `tests/fixtures/factorization.tsv`.
const FACTORIZATION_HEADER: &str =
    "id\texpanded_input\tcoefficient\tirreducible_factors\tsquarefree_components\tproofs";

/// Small denominators used when synthesizing random rational polynomials.
const DENOMINATORS: [i64; 6] = [1, 2, 3, 4, 5, 6];

/// Deterministic SplitMix64 generator.
struct SplitMix64(u64);

impl SplitMix64 {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn below(&mut self, bound: u64) -> u64 {
        self.next() % bound
    }

    fn between(&mut self, low: u64, high: u64) -> u64 {
        low + self.below(high - low + 1)
    }

    fn between_i64(&mut self, low: i64, high: i64) -> i64 {
        let span = u64::try_from(high - low + 1).unwrap();
        low + i64::try_from(self.below(span)).unwrap()
    }

    fn chance(&mut self, numerator: u64, denominator: u64) -> bool {
        self.below(denominator) < numerator
    }

    fn pick<T: Copy>(&mut self, items: &[T]) -> T {
        let idx = usize::try_from(self.below(items.len() as u64)).unwrap();
        items[idx]
    }
}

/// Builds a context with default request limits.
fn default_context() -> Context {
    Context::new(Limits::new(), CancelFlag::new())
}

/// Builds a context with generous limits for property and fixture checks.
fn roomy_context() -> Context {
    Context::new(
        Limits::new()
            .with_max_work(u64::MAX)
            .with_max_output_bytes(u64::MAX)
            .with_max_input_bytes(1 << 20)
            .with_max_depth(1 << 12)
            .with_max_nodes(1 << 28)
            .with_max_storage_bytes(1 << 36)
            .with_max_integer_bits(1 << 16)
            .with_max_exponent(1 << 20),
        CancelFlag::new(),
    )
}

/// Parses `source` and expands it into `ring`.
fn parse_poly(
    ring: &PolynomialRing<Rationals>,
    source: &str,
    context: &mut Context,
) -> Polynomial<Rationals> {
    let term = parse(source, context).unwrap();
    ring.expand(&term, context).unwrap()
}

/// Constructs a rational `num / den`.
fn rat(num: i64, den: i64, context: &mut Context) -> Rational {
    Rational::new(Integer::from(num), Integer::from(den), context).unwrap()
}

/// Asserts structural equality between two univariate polynomials over Q.
fn assert_poly_eq(left: &Polynomial<Rationals>, right: &Polynomial<Rationals>, label: &str) {
    assert_eq!(left.degrees(), right.degrees(), "{label}: degree slices");
    assert_eq!(
        left.coefficients(),
        right.coefficients(),
        "{label}: coefficient slices"
    );
}

/// Independent canonical comparison on `Polynomial<Rationals>`: ascending
/// degree, then lexicographic on coefficients at degrees `k = 0, 1, ..., d`
/// using exact `Rational::compare` (absent terms treated as zero).
fn compare_canonical_poly(
    left: &Polynomial<Rationals>,
    right: &Polynomial<Rationals>,
    context: &mut Context,
) -> Ordering {
    let deg_ord = left.degree().cmp(&right.degree());
    if deg_ord != Ordering::Equal {
        return deg_ord;
    }
    let Some(max_deg) = left.degree() else {
        return Ordering::Equal;
    };
    let zero = Rational::from(0_i64);
    for deg in 0..=max_deg {
        let lc = left
            .degrees()
            .binary_search(&deg)
            .map_or(&zero, |idx| &left.coefficients()[idx]);
        let rc = right
            .degrees()
            .binary_search(&deg)
            .map_or(&zero, |idx| &right.coefficients()[idx]);
        let ord = lc.compare(rc, context).unwrap();
        if ord != Ordering::Equal {
            return ord;
        }
    }
    Ordering::Equal
}

/// Asserts that every factor in `fac` is monic of degree `>= 1`, has positive
/// multiplicity, and appears in strictly ascending canonical order.
fn assert_canonical_monic_factors(
    fac: &kalyx::algebra::Factorization,
    context: &mut Context,
    label: &str,
) {
    let one = Rational::from(1_i64);
    for (idx, entry) in fac.factors().iter().enumerate() {
        assert!(
            entry.multiplicity() >= 1,
            "{label}: factor {idx} must have positive multiplicity"
        );
        let deg = entry.factor().degree().expect("factor must be non-zero");
        assert!(deg >= 1, "{label}: factor {idx} must have degree >= 1");
        assert_eq!(
            entry.factor().coefficients().last(),
            Some(&one),
            "{label}: factor {idx} must be monic"
        );
        if idx > 0 {
            let prev = fac.factors()[idx - 1].factor();
            assert_eq!(
                compare_canonical_poly(prev, entry.factor(), context),
                Ordering::Less,
                "{label}: factors at indices {} and {idx} must be strictly ordered",
                idx - 1
            );
        }
    }
}

/// Verifies that `format_display` is deterministic across independent contexts,
/// charges the exact output byte length, and fails with
/// `ResourceLimit(OutputBytes)` one byte below the exact length.
fn assert_display_determinism_and_output_boundary(
    fac: &kalyx::algebra::Factorization,
    label: &str,
) {
    let mut ctx_a = default_context();
    let display_a = fac.format_display(&mut ctx_a).unwrap();
    let exact_bytes = u64::try_from(display_a.len()).unwrap();
    assert_eq!(
        ctx_a.output_used(),
        exact_bytes,
        "{label}: output_used must equal byte length"
    );
    assert!(
        display_a.bytes().all(|b| (0x20..=0x7E).contains(&b)),
        "{label}: display must be single-line printable ASCII (len={exact_bytes})"
    );

    let mut ctx_b = default_context();
    let display_b = fac.format_display(&mut ctx_b).unwrap();
    assert_eq!(
        display_a, display_b,
        "{label}: display must be deterministic"
    );
    assert_eq!(ctx_b.output_used(), exact_bytes);

    let mut ctx_exact = Context::new(
        Limits::new().with_max_output_bytes(exact_bytes),
        CancelFlag::new(),
    );
    let display_exact = fac.format_display(&mut ctx_exact).unwrap();
    assert_eq!(display_exact, display_a);
    assert_eq!(ctx_exact.output_used(), exact_bytes);

    if exact_bytes > 0 {
        let mut ctx_short = Context::new(
            Limits::new().with_max_output_bytes(exact_bytes - 1),
            CancelFlag::new(),
        );
        let err = fac.format_display(&mut ctx_short).unwrap_err();
        assert_eq!(
            err.kind(),
            ErrorKind::ResourceLimit,
            "{label}: expected ResourceLimit one byte below exact output"
        );
        assert_eq!(
            err.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::OutputBytes),
            "{label}: expected OutputBytes limit id"
        );
        assert_eq!(ctx_short.retained(), Storage::ZERO);
    }
}

/// Builds a polynomial from `(degree, coefficient)` pairs via ring operations.
fn poly_from_terms(
    ring: &PolynomialRing<Rationals>,
    terms: &[(u64, Rational)],
    context: &mut Context,
) -> Polynomial<Rationals> {
    let x = ring.generator(context).unwrap();
    let mut acc = ring.zero(context).unwrap();
    for (degree, coeff) in terms {
        if coeff.is_zero() {
            continue;
        }
        let c_poly = ring.constant(coeff, context).unwrap();
        let term = if *degree == 0 {
            c_poly
        } else {
            let x_pow = ring.power(&x, *degree, context).unwrap();
            ring.multiply(&c_poly, &x_pow, context).unwrap()
        };
        acc = ring.add(&acc, &term, context).unwrap();
    }
    acc
}

/// Draws a random nonzero rational `num / den`.
fn random_nonzero_rational(rng: &mut SplitMix64, max_num: i64, context: &mut Context) -> Rational {
    let abs_num = rng.between_i64(1, max_num);
    let num = if rng.chance(1, 2) { -abs_num } else { abs_num };
    let den = rng.pick(&DENOMINATORS);
    rat(num, den, context)
}

/// Draws a random nonconstant polynomial with small degree and rational
/// coefficients to serve as a building block in synthetic products.
fn random_seed_factor(
    rng: &mut SplitMix64,
    ring: &PolynomialRing<Rationals>,
    max_degree: u64,
    context: &mut Context,
) -> Polynomial<Rationals> {
    let degree = rng.between(1, max_degree);
    let mut terms = Vec::new();
    for d in 0..degree {
        if rng.chance(3, 4) {
            terms.push((d, random_nonzero_rational(rng, 5, context)));
        }
    }
    terms.push((degree, Rational::from(1_i64)));
    poly_from_terms(ring, &terms, context)
}

/// Computes `gcd(a, b)` for non-negative `i128` integers.
fn gcd_i128(mut a: i128, mut b: i128) -> i128 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

/// Computes `lcm(a, b)` for positive `i128` integers.
fn lcm_i128(a: i128, b: i128) -> i128 {
    if a == 0 || b == 0 {
        0
    } else {
        (a / gcd_i128(a, b)) * b
    }
}

/// Parses a canonical rational string (`"n"` or `"n/d"`) into `(i128, i128)`.
fn rational_to_i128_pair(r: &Rational) -> (i128, i128) {
    let text = r.to_string();
    if let Some((num_s, den_s)) = text.split_once('/') {
        let num = num_s.parse::<i128>().expect("numerator fits in i128");
        let den = den_s.parse::<i128>().expect("denominator fits in i128");
        assert!(den > 0);
        (num, den)
    } else {
        let num = text.parse::<i128>().expect("integer fits in i128");
        (num, 1)
    }
}

/// Converts a monic `Polynomial<Rationals>` into its dense primitive integer
/// coefficient vector `coeffs[0..=deg]` with `coeffs[deg] > 0`.
fn primitive_int_coeffs(poly: &Polynomial<Rationals>) -> Vec<i128> {
    let deg = usize::try_from(poly.degree().expect("nonzero polynomial")).unwrap();
    let mut pairs = vec![(0_i128, 1_i128); deg + 1];
    let mut common_den = 1_i128;
    for (&d, coeff) in poly.degrees().iter().zip(poly.coefficients()) {
        let (n, den) = rational_to_i128_pair(coeff);
        pairs[usize::try_from(d).unwrap()] = (n, den);
        common_den = lcm_i128(common_den, den);
    }
    let mut ints: Vec<i128> = pairs
        .into_iter()
        .map(|(n, den)| n * (common_den / den))
        .collect();
    let mut content = 0_i128;
    for &c in &ints {
        content = gcd_i128(content, c);
    }
    assert!(content > 0);
    for c in &mut ints {
        *c /= content;
    }
    if *ints.last().unwrap() < 0 {
        for c in &mut ints {
            *c = -*c;
        }
    }
    ints
}

/// Evaluates `coeffs[0] + coeffs[1]*x + ... + coeffs[d]*x^d` at integer `x`.
fn eval_int_poly(coeffs: &[i128], x: i128) -> i128 {
    let mut acc = 0_i128;
    for &c in coeffs.iter().rev() {
        acc = acc.checked_mul(x).unwrap().checked_add(c).unwrap();
    }
    acc
}

/// Evaluates the homogeneous polynomial `sum_i coeffs[i] * num^i * den^(d-i)`.
fn eval_homogeneous(coeffs: &[i128], num: i128, den: i128) -> i128 {
    let deg = coeffs.len() - 1;
    let mut total = 0_i128;
    let mut num_pow = 1_i128;
    for (i, &c) in coeffs.iter().enumerate() {
        let mut den_pow = 1_i128;
        for _ in 0..(deg - i) {
            den_pow = den_pow.checked_mul(den).unwrap();
        }
        let term = c
            .checked_mul(num_pow)
            .unwrap()
            .checked_mul(den_pow)
            .unwrap();
        total = total.checked_add(term).unwrap();
        if i < deg {
            num_pow = num_pow.checked_mul(num).unwrap();
        }
    }
    total
}

/// Returns all positive integer divisors of `|n|` (for `n != 0`).
fn positive_divisors(n: i128) -> Vec<i128> {
    let abs = n.abs();
    assert!(abs > 0);
    let mut small = Vec::new();
    let mut large = Vec::new();
    let mut d = 1_i128;
    while d * d <= abs {
        if abs % d == 0 {
            small.push(d);
            if d * d != abs {
                large.push(abs / d);
            }
        }
        d += 1;
    }
    large.reverse();
    small.extend(large);
    small
}

/// Checks whether integer polynomial `divisor` divides `dividend` exactly in
/// `Z[x]`.
fn divides_in_z_poly(dividend: &[i128], divisor: &[i128]) -> bool {
    let div_deg = divisor.len() - 1;
    let div_lc = divisor[div_deg];
    assert_ne!(div_lc, 0);
    if dividend.len() < divisor.len() {
        return false;
    }
    let mut rem = dividend.to_vec();
    while rem.len() >= divisor.len() {
        let top = rem.len() - 1;
        let lc = rem[top];
        if lc == 0 {
            rem.pop();
            continue;
        }
        if lc % div_lc != 0 {
            return false;
        }
        let q = lc / div_lc;
        let shift = top - div_deg;
        for (i, &dc) in divisor.iter().enumerate() {
            rem[shift + i] = rem[shift + i]
                .checked_sub(q.checked_mul(dc).unwrap())
                .unwrap();
        }
        while rem.last() == Some(&0) {
            rem.pop();
        }
    }
    rem.is_empty()
}

/// Independent irreducibility check over Q for polynomials of degree `1..=5`:
/// - degree 1: irreducible;
/// - degrees 2..=5: checks every Rational Root Theorem candidate `+-p/q`;
/// - degrees 4..=5: additionally checks every Kronecker candidate primitive
///   quadratic factor `c2*x^2 + c1*x + c0` via divisors of `a_d`, `f(0)`,
///   `f(1)`, and `f(-1)` with exact polynomial division in `Z[x]`.
fn independently_is_irreducible_deg_le_5(poly: &Polynomial<Rationals>) -> bool {
    let coeffs = primitive_int_coeffs(poly);
    let deg = coeffs.len() - 1;
    assert!((1..=5).contains(&deg), "expected degree 1..=5, got {deg}");
    if deg == 1 {
        return true;
    }
    if coeffs[0] == 0 {
        return false;
    }
    // Rational Root Theorem check.
    let p_divs = positive_divisors(coeffs[0]);
    let q_divs = positive_divisors(coeffs[deg]);
    for &p in &p_divs {
        for &q in &q_divs {
            if gcd_i128(p, q) != 1 {
                continue;
            }
            if eval_homogeneous(&coeffs, p, q) == 0 || eval_homogeneous(&coeffs, -p, q) == 0 {
                return false;
            }
        }
    }
    if deg <= 3 {
        return true;
    }
    // Kronecker quadratic factor search for degree 4 and 5.
    let f0 = eval_int_poly(&coeffs, 0);
    let f1 = eval_int_poly(&coeffs, 1);
    let fm1 = eval_int_poly(&coeffs, -1);
    // Already checked rational roots, so f(0), f(1), f(-1) are all nonzero.
    assert!(f0 != 0 && f1 != 0 && fm1 != 0);
    let c2_divs = positive_divisors(coeffs[deg]);
    let f0_divs = positive_divisors(f0);
    let f1_divs = positive_divisors(f1);
    for &c2 in &c2_divs {
        for &c0_abs in &f0_divs {
            for c0 in [c0_abs, -c0_abs] {
                for &g1_abs in &f1_divs {
                    for g1 in [g1_abs, -g1_abs] {
                        let c1 = g1 - c2 - c0;
                        let gm1 = c2 - c1 + c0;
                        if gm1 == 0 || fm1 % gm1 != 0 {
                            continue;
                        }
                        if gcd_i128(gcd_i128(c2, c1), c0) != 1 {
                            continue;
                        }
                        if divides_in_z_poly(&coeffs, &[c0, c1, c2]) {
                            return false;
                        }
                    }
                }
            }
        }
    }
    true
}

/// Parses `tests/fixtures/factorization.tsv` strictly according to
/// `tests/fixtures/README.md`.
fn parse_factorization_rows(text: &str) -> Result<Vec<[&str; 6]>, String> {
    let mut lines = text.lines().enumerate();
    let Some((_, first)) = lines.next() else {
        return Err("line 1: expected the header row".to_owned());
    };
    if first != FACTORIZATION_HEADER {
        return Err("line 1: expected the header row".to_owned());
    }
    let mut seen_ids = BTreeSet::new();
    let mut rows = Vec::new();
    for (idx, line) in lines {
        let line_no = idx + 1;
        if line.is_empty() || line.starts_with('#') {
            return Err(format!("line {line_no}: empty or comment line"));
        }
        let fields: Vec<&str> = line.split('\t').collect();
        let row = <[&str; 6]>::try_from(fields.as_slice())
            .map_err(|_| format!("line {line_no}: {} columns instead of 6", fields.len()))?;
        if !seen_ids.insert(row[0]) {
            return Err(format!("line {line_no}: duplicate id {}", row[0]));
        }
        rows.push(row);
    }
    Ok(rows)
}

#[test]
fn factorization_recompose_matches_input_and_orders_factors() {
    let mut ctx = roomy_context();
    let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();

    // 1. Boundary cases: zero, constants, linear, negative non-monic, repeated
    //    factors, and higher-degree irreducibles.
    let zero_poly = ring.zero(&mut ctx).unwrap();
    let zero_fac = factor_univariate(&ring, &zero_poly, &mut ctx)
        .unwrap()
        .into_value()
        .unwrap();
    assert_eq!(zero_fac.variable(), "x");
    assert_eq!(zero_fac.leading(), &Rational::from(0_i64));
    assert!(zero_fac.factors().is_empty());
    assert_poly_eq(
        &zero_fac.recompose(&ring, &mut ctx).unwrap(),
        &zero_poly,
        "zero",
    );
    assert_eq!(zero_fac.format_display(&mut ctx).unwrap(), "0");
    assert_display_determinism_and_output_boundary(&zero_fac, "zero");

    for (src, expected_lead, expected_display) in [
        ("1", rat(1, 1, &mut ctx), "1"),
        ("-7/3", rat(-7, 3, &mut ctx), "-7/3"),
    ] {
        let poly = parse_poly(&ring, src, &mut ctx);
        let fac = factor_univariate(&ring, &poly, &mut ctx)
            .unwrap()
            .into_value()
            .unwrap();
        assert_eq!(fac.leading(), &expected_lead, "{src}: leading");
        assert!(fac.factors().is_empty(), "{src}: no nonconstant factors");
        assert_poly_eq(&fac.recompose(&ring, &mut ctx).unwrap(), &poly, src);
        assert_eq!(fac.format_display(&mut ctx).unwrap(), expected_display);
        assert_display_determinism_and_output_boundary(&fac, src);
    }

    for (src, expected_count, expected_display) in [
        ("x", 1, "x"),
        ("-6*x + 4", 1, "-6*(-2/3 + x)"),
        (
            "-(x - 2)^3*(x^2 + 1)^2 / 3",
            2,
            "-1/3*(-2 + x)^3*(1 + x^2)^2",
        ),
        (
            "(-5/7)*(3*x + 2)^2*(2*x - 5)^3*(x^2 + 1)^2*(x^3 - 2)",
            4,
            "-360/7*(-5/2 + x)^3*(2/3 + x)^2*(1 + x^2)^2*(-2 + x^3)",
        ),
        (
            "x^6 + x^5 + x^4 + x^3 + x^2 + x + 1",
            1,
            "1 + x + x^2 + x^3 + x^4 + x^5 + x^6",
        ),
        ("x^8 + 1", 1, "1 + x^8"),
        ("x^6 + 2*x + 2", 1, "2 + 2*x + x^6"),
    ] {
        let poly = parse_poly(&ring, src, &mut ctx);
        let fac = factor_univariate(&ring, &poly, &mut ctx)
            .unwrap()
            .into_value()
            .unwrap();
        assert_eq!(fac.factors().len(), expected_count, "{src}: factor count");
        assert_canonical_monic_factors(&fac, &mut ctx, src);
        assert_poly_eq(&fac.recompose(&ring, &mut ctx).unwrap(), &poly, src);
        assert_eq!(
            fac.format_display(&mut ctx).unwrap(),
            expected_display,
            "{src}: display"
        );
        assert_display_determinism_and_output_boundary(&fac, src);
    }

    // Construction-order invariance for display: expanded form vs factored form
    // produce byte-identical display output.
    let expanded_form = parse_poly(&ring, "x^4 - 1", &mut ctx);
    let factored_form = parse_poly(&ring, "(x^2 + 1)*(x + 1)*(x - 1)", &mut ctx);
    let fac_exp = factor_univariate(&ring, &expanded_form, &mut ctx)
        .unwrap()
        .into_value()
        .unwrap();
    let fac_prod = factor_univariate(&ring, &factored_form, &mut ctx)
        .unwrap()
        .into_value()
        .unwrap();
    assert_eq!(
        fac_exp.format_display(&mut ctx).unwrap(),
        fac_prod.format_display(&mut ctx).unwrap()
    );

    // Variable mismatch on recompose fails with Fault(VariableMismatch).
    let ring_y = PolynomialRing::new(Rationals, "y", &mut ctx).unwrap();
    let err = fac_exp.recompose(&ring_y, &mut ctx).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::VariableMismatch));
    assert_eq!(err.span(), None);

    // 2. Fixed-seed random polynomial suite (120 polynomials of varied degrees,
    //    multiplicities, and rational coefficients).
    let mut rng = SplitMix64(FACTORIZATION_SEED);
    for case in 0..RANDOM_CASES {
        let lead = random_nonzero_rational(&mut rng, 7, &mut ctx);
        let mut poly = ring.constant(&lead, &mut ctx).unwrap();
        let num_blocks = rng.between(1, 3);
        let mut total_deg = 0_u64;
        for _ in 0..num_blocks {
            let max_deg = if total_deg >= 5 { 2 } else { 3 };
            let block = random_seed_factor(&mut rng, &ring, max_deg, &mut ctx);
            let mult = if total_deg >= 5 { 1 } else { rng.between(1, 2) };
            let block_pow = ring.power(&block, mult, &mut ctx).unwrap();
            total_deg += block.degree().unwrap() * mult;
            poly = ring.multiply(&poly, &block_pow, &mut ctx).unwrap();
        }
        let label = format!("random case {case}");
        let fac = factor_univariate(&ring, &poly, &mut ctx)
            .unwrap()
            .into_value()
            .unwrap();
        assert_canonical_monic_factors(&fac, &mut ctx, &label);
        let recomposed = fac.recompose(&ring, &mut ctx).unwrap();
        assert_poly_eq(&recomposed, &poly, &label);
        assert_eq!(ctx.retained(), Storage::ZERO, "{label}: retained");

        if case < 24 {
            assert_display_determinism_and_output_boundary(&fac, &label);
        }
    }
}

#[test]
fn deterministic_good_prime_selection_obeys_prime_and_modulus_bounds() {
    assert_eq!(FACTOR_MAX_PRIMES, 512);
    assert_eq!(FACTOR_MAX_PRIME_MODULUS, 65_537);
    assert_eq!(INDEPENDENT_IRREDUCIBILITY_MAX_DEGREE, 5);

    // Cases whose leading coefficients or discriminants force skipping small
    // ascending primes (2, 3, 5, 7, 11).
    let cases = [
        ("210*x^2 - 1", 1_usize),
        ("(2310*x - 1)*(2310*x + 1)", 2_usize),
        ("x^2 - 2310", 1_usize),
        ("(2310*x^2 + 1)*(x^2 - 2310)", 2_usize),
        ("(x^2 + 2310*x + 1)*(x^2 - 2310*x - 1)", 2_usize),
    ];

    for (src, expected_count) in cases {
        let mut ctx_a = default_context();
        let ring_a = PolynomialRing::new(Rationals, "x", &mut ctx_a).unwrap();
        let poly_a = parse_poly(&ring_a, src, &mut ctx_a);
        let work_before_a = ctx_a.work_used();
        let fac_a = factor_univariate(&ring_a, &poly_a, &mut ctx_a)
            .unwrap()
            .into_value()
            .unwrap();
        let work_a = ctx_a.work_used() - work_before_a;

        let mut ctx_b = default_context();
        let ring_b = PolynomialRing::new(Rationals, "x", &mut ctx_b).unwrap();
        let poly_b = parse_poly(&ring_b, src, &mut ctx_b);
        let work_before_b = ctx_b.work_used();
        let fac_b = factor_univariate(&ring_b, &poly_b, &mut ctx_b)
            .unwrap()
            .into_value()
            .unwrap();
        let work_b = ctx_b.work_used() - work_before_b;

        assert_eq!(fac_a.factors().len(), expected_count, "{src}: factor count");
        assert_eq!(
            work_a, work_b,
            "{src}: deterministic prime selection must use identical work across runs"
        );
        assert_eq!(
            fac_a.format_display(&mut ctx_a).unwrap(),
            fac_b.format_display(&mut ctx_b).unwrap(),
            "{src}: identical factorization across runs"
        );
        assert_poly_eq(&fac_a.recompose(&ring_a, &mut ctx_a).unwrap(), &poly_a, src);
        assert_eq!(ctx_a.retained(), Storage::ZERO);
        assert_eq!(ctx_b.retained(), Storage::ZERO);
    }

    // Tight work budget returns ResourceLimit(Work) deterministically without
    // random prime fallback or leaked reservations.
    let mut probe = default_context();
    let probe_ring = PolynomialRing::new(Rationals, "x", &mut probe).unwrap();
    let hard = parse_poly(&probe_ring, "(2310*x^2 + 1)*(x^2 - 2310)", &mut probe);
    let setup_work = probe.work_used();
    let _ = factor_univariate(&probe_ring, &hard, &mut probe)
        .unwrap()
        .into_value()
        .unwrap();
    let factor_work = probe.work_used() - setup_work;
    assert!(factor_work > 10);

    for cap in [10_u64, factor_work - 1] {
        let mut bounded = Context::new(
            Limits::new().with_max_work(setup_work + cap),
            CancelFlag::new(),
        );
        let bounded_ring = PolynomialRing::new(Rationals, "x", &mut bounded).unwrap();
        let bounded_poly = parse_poly(&bounded_ring, "(2310*x^2 + 1)*(x^2 - 2310)", &mut bounded);
        let err = factor_univariate(&bounded_ring, &bounded_poly, &mut bounded).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::ResourceLimit);
        assert_eq!(
            err.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::Work)
        );
        assert_eq!(bounded.retained(), Storage::ZERO);
    }
}

#[test]
fn independent_irreducibility_check_confirms_factors_up_to_degree_five() {
    let mut ctx = roomy_context();
    let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();

    let cases: &[(&str, usize)] = &[
        // Linear
        ("x - 1/3", 1),
        ("3*x - 1", 1),
        ("7*x + 5", 1),
        // Quadratics (reducible with non-dyadic roots and irreducible)
        ("x^2 - 1", 2),
        ("(3*x - 1)*(5*x + 2)", 2),
        ("x^2 + 1", 1),
        ("x^2 - 2", 1),
        ("3*x^2 + x + 1", 1),
        // Cubics
        ("(3*x - 1)*(x^2 + 1)", 2),
        ("(2*x - 1)*(3*x + 1)*(5*x - 2)", 3),
        ("x^3 - 2", 1),
        ("x^3 - 3*x + 1", 1),
        ("2*x^3 + 3*x + 1", 1),
        // Quartics: irreducible, q = 0 reducible, q != 0 reducible
        ("x^4 + 1", 1),
        ("x^4 - 10*x^2 + 1", 1),
        ("x^4 + x + 1", 1),
        ("x^4 + x^3 + x^2 + x + 1", 1),
        ("x^4 + x^3 + 1", 1),
        ("(x^2 + 1)*(x^2 + 2)", 2),
        ("(x^2 + x + 1)*(x^2 - x + 1)", 2),
        ("x^4 + 4", 2),
        ("(x^2 + x + 1)*(x^2 - x + 2)", 2),
        ("(x^2 + 2*x + 2)*(x^2 + 3*x + 5)", 2),
        ("(3*x - 1)*(x^3 - 2)", 2),
        // Quintics: irreducible and reducible
        ("x^5 - 2", 1),
        ("x^5 - x - 1", 1),
        ("x^5 + 2*x + 2", 1),
        ("(x^2 + 1)*(x^3 - 2)", 2),
        ("(x^2 + x + 1)*(x^3 - 3*x + 1)", 2),
        ("(3*x - 1)*(x^4 + x + 1)", 2),
        ("(2*x - 1)*(x^2 + 1)*(x^2 + 2)", 3),
    ];

    for &(src, expected_factors) in cases {
        let poly = parse_poly(&ring, src, &mut ctx);
        let fac = factor_univariate(&ring, &poly, &mut ctx)
            .unwrap()
            .into_value()
            .unwrap();
        assert_eq!(fac.factors().len(), expected_factors, "{src}: factor count");
        assert_canonical_monic_factors(&fac, &mut ctx, src);
        assert_poly_eq(&fac.recompose(&ring, &mut ctx).unwrap(), &poly, src);

        for entry in fac.factors() {
            let deg = entry.factor().degree().unwrap();
            if deg <= INDEPENDENT_IRREDUCIBILITY_MAX_DEGREE {
                assert!(
                    independently_is_irreducible_deg_le_5(entry.factor()),
                    "{src}: independent verifier found reducible degree-{deg} factor"
                );
            }
        }
    }
}

#[test]
fn berlekamp_matrix_reservation_returns_resource_limit_without_panic() {
    // Case 1: raised max_work, max_exponent, and max_integer_bits with default
    // max_nodes = 8_192. The trinomial x^120 + x + 1 easily fits in 8_192
    // nodes, whereas Berlekamp's d^2 = 14_400 matrix cells exceed max_nodes.
    let node_limits = Limits::new()
        .with_max_work(5_000_000)
        .with_max_exponent(512)
        .with_max_integer_bits(16_384)
        .with_max_nodes(8_192)
        .with_max_storage_bytes(262_144);
    let mut ctx = Context::new(node_limits, CancelFlag::new());
    let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();
    let poly = parse_poly(&ring, "x^120 + x + 1", &mut ctx);
    let retained_before = ctx.retained();

    let err = factor_univariate(&ring, &poly, &mut ctx).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ResourceLimit);
    let exceeded = err.exceeded().expect("structured resource limit");
    assert!(
        exceeded.id() == &LimitId::Field(LimitField::Nodes)
            || exceeded.id() == &LimitId::Field(LimitField::StorageBytes),
        "expected Nodes or StorageBytes limit id, got {:?}",
        exceeded.id()
    );
    assert_eq!(
        ctx.retained(),
        retained_before,
        "matrix reservation must not leak retained storage on error"
    );

    // Case 2: raise max_nodes so d^2 = 120^2 = 14_400 fits in nodes, while
    // max_storage_bytes = 32_768 rejects the matrix byte reservation cleanly.
    let byte_limits = Limits::new()
        .with_max_work(5_000_000)
        .with_max_exponent(512)
        .with_max_integer_bits(16_384)
        .with_max_nodes(65_536)
        .with_max_storage_bytes(32_768);
    let mut byte_ctx = Context::new(byte_limits, CancelFlag::new());
    let byte_ring = PolynomialRing::new(Rationals, "x", &mut byte_ctx).unwrap();
    let byte_poly = parse_poly(&byte_ring, "x^120 + x + 1", &mut byte_ctx);
    let byte_retained_before = byte_ctx.retained();

    let byte_err = factor_univariate(&byte_ring, &byte_poly, &mut byte_ctx).unwrap_err();
    assert_eq!(byte_err.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        byte_err.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::StorageBytes)
    );
    assert_eq!(byte_ctx.retained(), byte_retained_before);
}

#[test]
fn swinnerton_dyer_inputs_succeed_or_hit_work_limit_without_panic() {
    // First four Swinnerton-Dyer-type inputs must produce exact factorizations
    // under default Limits::new().
    let must_succeed: &[(&str, &[&str])] = &[
        ("x^4 + 1", &["x^4 + 1"]),
        ("x^4 - 10*x^2 + 1", &["x^4 - 10*x^2 + 1"]),
        (
            "x^8 - 40*x^6 + 352*x^4 - 960*x^2 + 576",
            &["x^8 - 40*x^6 + 352*x^4 - 960*x^2 + 576"],
        ),
        (
            "x^6 - 12*x^4 + 21*x^2 - 2",
            &["x^2 - 2", "x^4 - 10*x^2 + 1"],
        ),
    ];

    for &(src, expected_strs) in must_succeed {
        let mut ctx = default_context();
        let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();
        let poly = parse_poly(&ring, src, &mut ctx);
        let fac = factor_univariate(&ring, &poly, &mut ctx)
            .unwrap_or_else(|err| panic!("expected default-limit success on {src}: {err}"))
            .into_value()
            .unwrap_or_else(|| panic!("expected settled value on {src}"));
        assert_eq!(fac.leading(), &Rational::from(1_i64), "{src}: leading");
        assert_eq!(fac.factors().len(), expected_strs.len(), "{src}: count");
        assert_canonical_monic_factors(&fac, &mut ctx, src);
        for (entry, &exp_src) in fac.factors().iter().zip(expected_strs) {
            let exp_poly = parse_poly(&ring, exp_src, &mut ctx);
            assert_eq!(entry.multiplicity(), 1, "{src}: multiplicity");
            assert_poly_eq(entry.factor(), &exp_poly, src);
        }
        assert_poly_eq(&fac.recompose(&ring, &mut ctx).unwrap(), &poly, src);
        assert_eq!(ctx.retained(), Storage::ZERO);
    }

    // Degree-16 Swinnerton-Dyer polynomial S_4(x): under default Limits::new(),
    // must either return the exact irreducible factor or hit ResourceLimit(Work)
    // without panicking or leaking reservations.
    let s4_src = "x^16 - 136*x^14 + 6476*x^12 - 141912*x^10 + 1513334*x^8 \
                  - 7453176*x^6 + 13950764*x^4 - 5596840*x^2 + 46225";
    {
        let mut ctx = default_context();
        let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();
        let poly = parse_poly(&ring, s4_src, &mut ctx);
        match factor_univariate(&ring, &poly, &mut ctx) {
            Ok(Settled::Value(fac)) => {
                assert_eq!(fac.leading(), &Rational::from(1_i64));
                assert_eq!(fac.factors().len(), 1);
                assert_eq!(fac.factors()[0].multiplicity(), 1);
                assert_poly_eq(fac.factors()[0].factor(), &poly, "degree-16 default");
                assert_poly_eq(
                    &fac.recompose(&ring, &mut ctx).unwrap(),
                    &poly,
                    "degree-16 default",
                );
            }
            Ok(other) => {
                panic!(
                    "unexpected settled state on degree-16 default: {:?}",
                    other.state()
                );
            }
            Err(err) => {
                assert_eq!(err.kind(), ErrorKind::ResourceLimit);
                assert_eq!(
                    err.exceeded().unwrap().id(),
                    &LimitId::Field(LimitField::Work)
                );
            }
        }
        assert_eq!(ctx.retained(), Storage::ZERO);
    }

    // Under raised max_work, S_4(x) always succeeds with exact irreducibility.
    {
        let mut ctx = Context::new(Limits::new().with_max_work(5_000_000), CancelFlag::new());
        let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();
        let poly = parse_poly(&ring, s4_src, &mut ctx);
        let fac = factor_univariate(&ring, &poly, &mut ctx)
            .unwrap()
            .into_value()
            .unwrap();
        assert_eq!(fac.leading(), &Rational::from(1_i64));
        assert_eq!(fac.factors().len(), 1);
        assert_eq!(fac.factors()[0].multiplicity(), 1);
        assert_poly_eq(fac.factors()[0].factor(), &poly, "degree-16 raised work");
        assert_poly_eq(
            &fac.recompose(&ring, &mut ctx).unwrap(),
            &poly,
            "degree-16 raised work",
        );
        assert_eq!(ctx.retained(), Storage::ZERO);
    }
}

#[test]
fn factorization_fixture_matches_all_320_cases() {
    let sample_row = "factor-000\t0\t0\t-\t-\tconstant";
    for (bad, expected_err) in [
        (format!("{sample_row}\n"), "line 1: expected the header row"),
        (
            format!("# {FACTORIZATION_HEADER}\n{sample_row}\n"),
            "line 1: expected the header row",
        ),
        (
            format!("{FACTORIZATION_HEADER}\n# comment\n{sample_row}\n"),
            "line 2: empty or comment line",
        ),
        (
            format!("{FACTORIZATION_HEADER}\n{sample_row}\n\n"),
            "line 3: empty or comment line",
        ),
        (
            format!("{FACTORIZATION_HEADER}\nfactor-000\t0\t0\t-\t-\n"),
            "line 2: 5 columns instead of 6",
        ),
        (
            format!("{FACTORIZATION_HEADER}\n{sample_row}\n{sample_row}\n"),
            "line 3: duplicate id factor-000",
        ),
    ] {
        assert_eq!(parse_factorization_rows(&bad), Err(expected_err.to_owned()));
    }

    let text = include_str!("fixtures/factorization.tsv");
    let rows = parse_factorization_rows(text).unwrap();
    assert_eq!(rows.len(), 320, "expected exactly 320 fixture rows");

    let mut ctx = roomy_context();
    let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();

    for [
        id,
        expanded_src,
        coeff_src,
        factors_src,
        _sqfree_src,
        _proofs_src,
    ] in rows
    {
        let input = parse_poly(&ring, expanded_src, &mut ctx);
        let expected_coeff = parse(coeff_src, &mut ctx)
            .unwrap()
            .as_number()
            .unwrap()
            .clone();

        let mut expected_factors: Vec<(Polynomial<Rationals>, u64)> = Vec::new();
        if factors_src != "-" {
            for item in factors_src.split('#') {
                let (mult_s, poly_s) = item
                    .split_once('@')
                    .unwrap_or_else(|| panic!("{id}: malformed factor entry {item:?}"));
                let mult = mult_s
                    .parse::<u64>()
                    .unwrap_or_else(|err| panic!("{id}: bad multiplicity {mult_s:?}: {err}"));
                let poly = parse_poly(&ring, poly_s, &mut ctx);
                expected_factors.push((poly, mult));
            }
        }
        // Sort expected factors into canonical ascending (degree, coefficient) order.
        expected_factors.sort_by(|a, b| compare_canonical_poly(&a.0, &b.0, &mut ctx));

        let actual = factor_univariate(&ring, &input, &mut ctx)
            .unwrap_or_else(|err| panic!("{id}: factor_univariate failed: {err}"))
            .into_value()
            .unwrap_or_else(|| panic!("{id}: factor_univariate returned non-value settled state"));
        assert_eq!(
            actual.leading(),
            &expected_coeff,
            "{id}: leading coefficient"
        );
        assert_canonical_monic_factors(&actual, &mut ctx, id);
        assert_eq!(
            actual.factors().len(),
            expected_factors.len(),
            "{id}: irreducible factor count"
        );
        for (idx, (got, (exp_poly, exp_mult))) in actual
            .factors()
            .iter()
            .zip(expected_factors.iter())
            .enumerate()
        {
            assert_eq!(
                got.multiplicity(),
                *exp_mult,
                "{id}: factor {idx} multiplicity"
            );
            assert_poly_eq(got.factor(), exp_poly, &format!("{id}: factor {idx}"));
        }
        let recomposed = actual.recompose(&ring, &mut ctx).unwrap();
        assert_poly_eq(&recomposed, &input, &format!("{id}: recomposition"));
        assert_eq!(ctx.retained(), Storage::ZERO, "{id}: retained storage");
    }
}

// ---------------------------------------------------------------------------
// Resource boundaries, cancellation, and seeded random requests for `factor`
// and `apart`

/// Constant clock for deterministic cancellation polling without timeouts.
#[derive(Clone, Default)]
struct FixedClock;

impl Clock for FixedClock {
    fn now(&mut self) -> u64 {
        0
    }

    fn fork(&self) -> Box<dyn Clock> {
        Box::new(Self)
    }
}

/// Probe that counts charge polls and triggers cancellation after `cancel_after`
/// polls.
#[derive(Clone)]
struct CountingProbe {
    polls: Arc<AtomicU64>,
    cancel_after: u64,
}

impl CountingProbe {
    fn after(cancel_after: u64) -> Self {
        Self {
            polls: Arc::new(AtomicU64::new(0)),
            cancel_after,
        }
    }

    fn never() -> Self {
        Self::after(u64::MAX)
    }

    fn polls(&self) -> u64 {
        self.polls.load(AtomicOrdering::SeqCst)
    }
}

impl CancelProbe for CountingProbe {
    fn is_cancelled(&mut self) -> bool {
        let poll = self.polls.fetch_add(1, AtomicOrdering::SeqCst) + 1;
        poll > self.cancel_after
    }

    fn fork(&self) -> Box<dyn CancelProbe> {
        Box::new(self.clone())
    }
}

/// Safe structural polynomial equality assertion that logs only lengths.
fn assert_poly_eq_safe(left: &Polynomial<Rationals>, right: &Polynomial<Rationals>, label: &str) {
    assert!(
        left.degrees() == right.degrees(),
        "{label}: degree slice mismatch ({} vs {})",
        left.degrees().len(),
        right.degrees().len()
    );
    assert!(
        left.coefficients() == right.coefficients(),
        "{label}: coefficient slice mismatch (len={})",
        left.coefficients().len()
    );
}

fn with_limit_field(limits: Limits, field: LimitField, value: u64) -> Limits {
    match field {
        LimitField::Work => limits.with_max_work(value),
        LimitField::OutputBytes => limits.with_max_output_bytes(value),
        LimitField::Nodes => limits.with_max_nodes(value),
        LimitField::StorageBytes => limits.with_max_storage_bytes(value),
        _ => panic!("unsupported limit field in boundary helper"),
    }
}

fn run_execute_and_serialize(
    request: &Request,
    limits: Limits,
) -> (Result<(Outcome, Vec<u8>), Error>, Context) {
    let mut ctx = Context::new(limits, CancelFlag::new());
    let outcome = execute(request, &mut ctx);
    if let Err(err) = outcome.result() {
        return (Err(err.clone()), ctx);
    }
    match serialize(&outcome, &mut ctx) {
        Ok(bytes) => (Ok((outcome, bytes)), ctx),
        Err(err) => (Err(err), ctx),
    }
}

fn least_limit_for_field(
    label: &str,
    request: &Request,
    base: Limits,
    field: LimitField,
) -> (u64, Option<LimitScope>) {
    let mut limit = 0_u64;
    let mut last_scope = None;
    loop {
        let limits = with_limit_field(base, field, limit);
        let (result, ctx) = run_execute_and_serialize(request, limits);
        assert_eq!(
            ctx.retained(),
            Storage::ZERO,
            "{label}: retained during probe"
        );
        assert_eq!(ctx.open_frames(), 0, "{label}: open frames during probe");
        match result {
            Ok(_) => return (limit, last_scope),
            Err(err) => {
                assert_eq!(err.kind(), ErrorKind::ResourceLimit, "{label}: probe kind");
                let exceeded = err.exceeded().unwrap();
                assert_eq!(exceeded.id(), &LimitId::Field(field), "{label}: probe id");
                last_scope = exceeded.scope();
                let needed = exceeded.amount().value();
                assert_eq!(
                    exceeded.amount(),
                    LimitAmount::Required(needed),
                    "{label}: expected exact Required amount"
                );
                assert!(needed > limit, "{label}: needed {needed} <= {limit}");
                limit = needed;
            }
        }
    }
}

enum ExpectedRepresentative {
    Factor {
        leading: (i64, i64),
        factors: &'static [(&'static str, u64)],
    },
    Apart {
        polynomial: &'static str,
        terms: &'static [(&'static str, &'static str, u64)],
        conditions: &'static [&'static str],
    },
}

struct RepresentativeCase {
    label: &'static str,
    operation: &'static str,
    variable: &'static str,
    input: &'static str,
    expected: ExpectedRepresentative,
}

fn assert_representative_outcome(case: &RepresentativeCase, outcome: &Outcome, line_bytes: &[u8]) {
    let mut check_ctx = roomy_context();
    let ring = PolynomialRing::new(Rationals, case.variable, &mut check_ctx).unwrap();
    let line_str = std::str::from_utf8(line_bytes).expect("utf-8 line");
    let cols: Vec<&str> = line_str
        .strip_suffix('\n')
        .expect("trailing newline")
        .split('\t')
        .collect();
    assert_eq!(
        cols.len(),
        8,
        "{}: expected 8-field answer line",
        case.label
    );
    assert!(cols[0] == "answer", "{}: expected answer tag", case.label);

    match (&case.expected, outcome.result()) {
        (
            ExpectedRepresentative::Factor { leading, factors },
            Ok(Settled::Value(Answer::Factorization(fac))),
        ) => {
            assert!(cols[4] == "factorization", "{}", case.label);
            assert!(cols[6] == "-", "{}", case.label);
            assert!(cols[7] == "-", "{}", case.label);
            let exp_lead = rat(leading.0, leading.1, &mut check_ctx);
            assert!(
                fac.leading() == &exp_lead,
                "{}: leading mismatch",
                case.label
            );
            assert_eq!(fac.factors().len(), factors.len(), "{}", case.label);
            for (idx, (got, &(exp_src, exp_mult))) in fac.factors().iter().zip(*factors).enumerate()
            {
                assert_eq!(
                    got.multiplicity(),
                    exp_mult,
                    "{}: factor {idx} mult",
                    case.label
                );
                let exp_poly = parse_poly(&ring, exp_src, &mut check_ctx);
                assert_poly_eq_safe(got.factor(), &exp_poly, case.label);
            }
            let disp = fac.format_display(&mut check_ctx).unwrap();
            assert!(cols[5] == disp, "{}: display field mismatch", case.label);
        }
        (
            ExpectedRepresentative::Apart {
                polynomial,
                terms,
                conditions,
            },
            Ok(Settled::Value(Answer::PartialFractions(pf))),
        ) => {
            assert!(cols[4] == "partial-fractions", "{}", case.label);
            assert!(cols[7] == "-", "{}", case.label);
            let exp_poly = parse_poly(&ring, polynomial, &mut check_ctx);
            assert_poly_eq_safe(pf.polynomial(), &exp_poly, case.label);
            assert_eq!(pf.terms().len(), terms.len(), "{}", case.label);
            for (idx, (got, &(exp_num, exp_base, exp_pow))) in
                pf.terms().iter().zip(*terms).enumerate()
            {
                assert_eq!(got.power(), exp_pow, "{}: term {idx} power", case.label);
                let exp_n = parse_poly(&ring, exp_num, &mut check_ctx);
                let exp_b = parse_poly(&ring, exp_base, &mut check_ctx);
                assert_poly_eq_safe(got.numerator(), &exp_n, case.label);
                assert_poly_eq_safe(got.denominator_base(), &exp_b, case.label);
            }
            assert_eq!(pf.conditions().len(), conditions.len(), "{}", case.label);
            for (idx, (got_c, &exp_c_src)) in pf.conditions().iter().zip(*conditions).enumerate() {
                let exp_c = parse_poly(&ring, exp_c_src, &mut check_ctx);
                assert_poly_eq_safe(got_c, &exp_c, &format!("{}: cond {idx}", case.label));
            }
            let disp = pf.format_display(&mut check_ctx).unwrap();
            let cond = pf.format_conditions(&mut check_ctx).unwrap();
            assert!(cols[5] == disp, "{}: display field mismatch", case.label);
            assert!(cols[6] == cond, "{}: condition field mismatch", case.label);
        }
        _ => panic!("{}: unexpected outcome variant", case.label),
    }
}

#[test]
fn representative_factor_and_apart_inputs_obey_exact_limits_and_cancellation() {
    let cases = [
        RepresentativeCase {
            label: "factor-quartic-t",
            operation: "factor",
            variable: "t",
            input: "t^4 - 1",
            expected: ExpectedRepresentative::Factor {
                leading: (1, 1),
                factors: &[("t - 1", 1), ("t + 1", 1), ("t^2 + 1", 1)],
            },
        },
        RepresentativeCase {
            label: "factor-repeated-non-monic",
            operation: "factor",
            variable: "x",
            input: "(2*x + 1)^2*(3*x - 2)^3",
            expected: ExpectedRepresentative::Factor {
                leading: (108, 1),
                factors: &[("x - 2/3", 3), ("x + 1/2", 2)],
            },
        },
        RepresentativeCase {
            label: "factor-irreducible-quartic",
            operation: "factor",
            variable: "x",
            input: "x^4 - 10*x^2 + 1",
            expected: ExpectedRepresentative::Factor {
                leading: (1, 1),
                factors: &[("x^4 - 10*x^2 + 1", 1)],
            },
        },
        RepresentativeCase {
            label: "apart-linear-pole",
            operation: "apart",
            variable: "x",
            input: "(x + 1)/(x - 1)",
            expected: ExpectedRepresentative::Apart {
                polynomial: "1",
                terms: &[("2", "x - 1", 1)],
                conditions: &["x - 1"],
            },
        },
        RepresentativeCase {
            label: "apart-repeated-linear-and-quadratic",
            operation: "apart",
            variable: "x",
            input: "(2*x^3 + x + 1)/((x - 1)^2*(x^2 + 1))",
            expected: ExpectedRepresentative::Apart {
                polynomial: "0",
                terms: &[
                    ("3/2", "x - 1", 1),
                    ("2", "x - 1", 2),
                    ("1/2*x + 1/2", "x^2 + 1", 1),
                ],
                conditions: &["x - 1", "x^2 + 1"],
            },
        },
        RepresentativeCase {
            label: "apart-removable-hole",
            operation: "apart",
            variable: "x",
            input: "((x + 1)/(x - 1))*(x - 11)/(x - 11)",
            expected: ExpectedRepresentative::Apart {
                polynomial: "1",
                terms: &[("2", "x - 1", 1)],
                conditions: &["x - 11", "x - 1"],
            },
        },
    ];

    for case in &cases {
        let start = Instant::now();
        let request = Request::new(case.operation, case.variable, case.input);
        let snapshot = request.clone();

        // 1. Measure baseline work, output bytes, and charge points.
        let count_probe = CountingProbe::never();
        let mut measure_ctx = Context::with_observers(
            Limits::new(),
            Box::new(FixedClock),
            Box::new(count_probe.clone()),
        );
        let outcome = execute(&request, &mut measure_ctx);
        let exec_work = measure_ctx.work_used();
        let exec_points = count_probe.polls();
        let line_bytes = serialize(&outcome, &mut measure_ctx).unwrap();
        let total_work = measure_ctx.work_used();
        let total_points = count_probe.polls();
        let output_bytes = measure_ctx.output_used();
        assert_eq!(output_bytes, line_bytes.len() as u64);
        assert_eq!(measure_ctx.retained(), Storage::ZERO);
        assert_eq!(measure_ctx.open_frames(), 0);
        assert!(exec_points > 0 && total_points > exec_points);
        assert_representative_outcome(case, &outcome, &line_bytes);

        // 2. Probe minimal passing limits for nodes and storage bytes.
        let (nodes, nodes_scope) =
            least_limit_for_field(case.label, &request, Limits::new(), LimitField::Nodes);
        let (storage_bytes, storage_scope) = least_limit_for_field(
            case.label,
            &request,
            Limits::new(),
            LimitField::StorageBytes,
        );

        // 3. Exact limits pass and produce identical serialized bytes.
        let exact = Limits::new()
            .with_max_work(total_work)
            .with_max_nodes(nodes)
            .with_max_storage_bytes(storage_bytes)
            .with_max_output_bytes(output_bytes);
        let (exact_res, exact_ctx) = run_execute_and_serialize(&request, exact);
        let (exact_outcome, exact_line) = exact_res.unwrap();
        assert!(
            exact_line == line_bytes,
            "{}: exact-limit line mismatch (len={})",
            case.label,
            exact_line.len()
        );
        assert_representative_outcome(case, &exact_outcome, &exact_line);
        assert_eq!(exact_ctx.work_used(), total_work);
        assert_eq!(exact_ctx.output_used(), output_bytes);
        assert_eq!(exact_ctx.retained(), Storage::ZERO);
        assert_eq!(exact_ctx.open_frames(), 0);

        // 4. Execution work - 1 stops `execute` with ResourceLimit(Work) and zero output.
        {
            let mut ctx = Context::new(exact.with_max_work(exec_work - 1), CancelFlag::new());
            let out = execute(&request, &mut ctx);
            let err = out.result().as_ref().unwrap_err();
            assert_eq!(
                err.kind(),
                ErrorKind::ResourceLimit,
                "{}: exec_work-1",
                case.label
            );
            assert_eq!(
                err.exceeded().unwrap().id(),
                &LimitId::Field(LimitField::Work)
            );
            assert_eq!(ctx.output_used(), 0);
            assert_eq!(ctx.retained(), Storage::ZERO);
            assert_eq!(ctx.open_frames(), 0);
            assert_eq!(request, snapshot);
        }

        // 5. Each active limit tightened by 1 below exact fails with ResourceLimit
        //    naming its structured LimitId, leaves Storage::ZERO retained, and
        //    returns no partial line.
        for (field, needed, expected_scope) in [
            (LimitField::Work, total_work, None),
            (LimitField::OutputBytes, output_bytes, None),
            (LimitField::Nodes, nodes, nodes_scope),
            (LimitField::StorageBytes, storage_bytes, storage_scope),
        ] {
            let allowed = needed - 1;
            let (res, ctx) =
                run_execute_and_serialize(&request, with_limit_field(exact, field, allowed));
            let err = res.unwrap_err();
            assert_eq!(
                err.kind(),
                ErrorKind::ResourceLimit,
                "{}: {field:?}-1",
                case.label
            );
            let exceeded = err.exceeded().unwrap();
            assert_eq!(
                exceeded.id(),
                &LimitId::Field(field),
                "{}: {field:?}-1",
                case.label
            );
            assert_eq!(exceeded.allowed(), allowed, "{}: {field:?}-1", case.label);
            assert_eq!(
                exceeded.scope(),
                expected_scope,
                "{}: {field:?}-1",
                case.label
            );
            assert!(ctx.output_used() < output_bytes);
            assert_eq!(ctx.retained(), Storage::ZERO);
            assert_eq!(ctx.open_frames(), 0);
            assert_eq!(request, snapshot);
        }

        // 6. Cancellation injected at every charge point 1..=K returns Cancelled
        //    with Storage::ZERO retained and no partial line.
        for k in 1..=total_points {
            let probe = CountingProbe::after(k - 1);
            let mut ctx = Context::with_observers(
                Limits::new(),
                Box::new(FixedClock),
                Box::new(probe.clone()),
            );
            let out = execute(&request, &mut ctx);
            if k <= exec_points {
                let err = out.result().as_ref().unwrap_err();
                assert_eq!(err.kind(), ErrorKind::Cancelled, "{}: k={k}", case.label);
                assert_eq!(probe.polls(), k, "{}: k={k}", case.label);
                assert_eq!(ctx.output_used(), 0, "{}: k={k}", case.label);
            } else {
                assert!(out.result().is_ok(), "{}: k={k}", case.label);
                let err = serialize(&out, &mut ctx).unwrap_err();
                assert_eq!(err.kind(), ErrorKind::Cancelled, "{}: k={k}", case.label);
                assert_eq!(probe.polls(), k, "{}: k={k}", case.label);
                assert!(ctx.output_used() < output_bytes, "{}: k={k}", case.label);
            }
            assert_eq!(ctx.retained(), Storage::ZERO, "{}: k={k}", case.label);
            assert_eq!(ctx.open_frames(), 0, "{}: k={k}", case.label);
            assert_eq!(request, snapshot);
        }

        let elapsed_ms = start.elapsed().as_millis();
        println!(
            "resource-boundary\t{}\texec_work={exec_work}\ttotal_work={total_work}\tnodes={nodes}\tstorage_bytes={storage_bytes}\toutput_bytes={output_bytes}\texec_points={exec_points}\ttotal_points={total_points}\telapsed_ms={elapsed_ms}",
            case.label
        );
    }

    // 7. Berlekamp d^2 matrix cell reservation boundary through `execute("factor", ...)`:
    //    `x^16 + x + 1` is square-free of degree 16 (d^2 = 256 cells). With max_work
    //    and max_exponent raised, tightening max_nodes below 256 (and independently
    //    tightening max_storage_bytes below the matrix byte reservation) triggers
    //    ResourceLimit(Temporary) before matrix allocation, with Storage::ZERO retained,
    //    unchanged input, and Cancelled at every charge point 1..=K up to rejection.
    {
        let start = Instant::now();
        let request = Request::new("factor", "x", "x^16 + x + 1");
        let snapshot = request.clone();
        let raised = Limits::new()
            .with_max_work(5_000_000)
            .with_max_exponent(512)
            .with_max_integer_bits(16_384);

        // Nodes rejection at Berlekamp d^2 = 256 matrix reservation.
        let nodes_limit = 255_u64;
        let nodes_limits = raised
            .with_max_nodes(nodes_limit)
            .with_max_storage_bytes(262_144);
        let probe = CountingProbe::never();
        let mut ctx =
            Context::with_observers(nodes_limits, Box::new(FixedClock), Box::new(probe.clone()));
        let out = execute(&request, &mut ctx);
        let err = out.result().as_ref().unwrap_err();
        assert_eq!(err.kind(), ErrorKind::ResourceLimit);
        let exceeded = err.exceeded().unwrap();
        assert_eq!(exceeded.id(), &LimitId::Field(LimitField::Nodes));
        assert_eq!(exceeded.scope(), Some(LimitScope::Temporary));
        assert_eq!(exceeded.allowed(), nodes_limit);
        let required_nodes = exceeded.amount().value();
        assert!(required_nodes >= 256, "expected d^2 >= 256 nodes");
        assert_eq!(ctx.output_used(), 0);
        assert_eq!(ctx.retained(), Storage::ZERO);
        assert_eq!(ctx.open_frames(), 0);
        assert_eq!(request, snapshot);
        let reject_work = ctx.work_used();
        let reject_points = probe.polls();
        assert!(reject_points > 0);

        // StorageBytes rejection at Berlekamp d^2 matrix reservation (exact 1 below 1536).
        let bytes_limit = 1_535_u64;
        let bytes_limits = raised
            .with_max_nodes(4_096)
            .with_max_storage_bytes(bytes_limit);
        let mut b_ctx = Context::new(bytes_limits, CancelFlag::new());
        let b_out = execute(&request, &mut b_ctx);
        let b_err = b_out.result().as_ref().unwrap_err();
        assert_eq!(b_err.kind(), ErrorKind::ResourceLimit);
        let b_exceeded = b_err.exceeded().unwrap();
        assert_eq!(b_exceeded.id(), &LimitId::Field(LimitField::StorageBytes));
        assert_eq!(b_exceeded.scope(), Some(LimitScope::Temporary));
        assert_eq!(b_exceeded.allowed(), bytes_limit);
        let required_bytes = b_exceeded.amount().value();
        assert!(required_bytes > bytes_limit);
        assert_eq!(b_ctx.output_used(), 0);
        assert_eq!(b_ctx.retained(), Storage::ZERO);
        assert_eq!(b_ctx.open_frames(), 0);
        assert_eq!(request, snapshot);

        // Cancellation at every charge point 1..=reject_points up to the rejection point.
        for k in 1..=reject_points {
            let cancel_probe = CountingProbe::after(k - 1);
            let mut c_ctx = Context::with_observers(
                nodes_limits,
                Box::new(FixedClock),
                Box::new(cancel_probe.clone()),
            );
            let c_out = execute(&request, &mut c_ctx);
            let c_err = c_out.result().as_ref().unwrap_err();
            assert_eq!(c_err.kind(), ErrorKind::Cancelled, "berlekamp-d2: k={k}");
            assert_eq!(cancel_probe.polls(), k, "berlekamp-d2: k={k}");
            assert_eq!(c_ctx.output_used(), 0);
            assert_eq!(c_ctx.retained(), Storage::ZERO);
            assert_eq!(c_ctx.open_frames(), 0);
            assert_eq!(request, snapshot);
        }

        let elapsed_ms = start.elapsed().as_millis();
        println!(
            "resource-boundary\tfactor-berlekamp-d2\treject_work={reject_work}\tnodes_allowed={nodes_limit}\tnodes_required={required_nodes}\tbytes_allowed={bytes_limit}\tbytes_required={required_bytes}\treject_points={reject_points}\telapsed_ms={elapsed_ms}"
        );
    }
}

/// Command contract text used to extract `$d` and `$B` bounds without duplicating
/// magic constants.
const COMMAND_CONTRACT: &str = include_str!("../docs/components/command/contract.md");

fn contract_bound(marker: &str) -> usize {
    let values: Vec<usize> = COMMAND_CONTRACT
        .split(marker)
        .skip(1)
        .filter_map(|rest| {
            let (token, _) = rest.split_once('$')?;
            token.parse().ok()
        })
        .collect();
    assert!(!values.is_empty(), "command contract must state {marker}");
    assert!(values.windows(2).all(|pair| pair[0] == pair[1]));
    values[0]
}

fn verify_serialized_line_shape(line: &[u8]) -> Result<&'static str, &'static str> {
    if line.last() != Some(&b'\n') {
        return Err("missing trailing newline");
    }
    let body = &line[..line.len() - 1];
    if body.contains(&b'\n') {
        return Err("embedded newline");
    }
    let cols: Vec<&[u8]> = body.split(|&b| b == b'\t').collect();
    match cols.first().copied() {
        Some(b"answer") if cols.len() == 8 => Ok("answer"),
        Some(b"state") if cols.len() == 5 => Ok("state"),
        Some(b"error") if cols.len() == 11 => Ok("error"),
        Some(b"error-at") if cols.len() == 12 => Ok("error-at"),
        _ => Err("unexpected line tag or column count"),
    }
}

fn random_factor_or_apart_request(index: u64) -> (Request, Limits) {
    const RANDOM_REQUEST_SEED: u64 = 0x5EED_0000_0000_0401;
    let mut rng = SplitMix64(RANDOM_REQUEST_SEED.wrapping_add(index));
    let op = if index.is_multiple_of(2) {
        "factor"
    } else {
        "apart"
    };
    let variable = rng.pick(&["x", "x", "x", "t", "t", "u", "1x", "pi", ""]);
    let active_var = match variable {
        "t" | "u" => variable,
        _ => "x",
    };

    let gen_poly = |r: &mut SplitMix64, v: &str| -> String {
        let mut expr = String::new();
        let blocks = r.between(1, 2);
        for b in 0..blocks {
            if b > 0 {
                expr.push('*');
            }
            let c0 = r.pick(&["-3", "-2", "-1", "1", "2", "3", "1/2", "-2/3", "0"]);
            let c1 = r.pick(&["1", "-1", "2", "3", "1/2"]);
            let form = r.below(4);
            match form {
                0 => expr.push_str(&format!("({c1}*{v} + {c0})")),
                1 => expr.push_str(&format!("({v}^2 + {c0})")),
                2 => expr.push_str(&format!("({v}^2 + {c1}*{v} + {c0})")),
                _ => expr.push_str(&format!("({c1}*{v} + {c0})^2")),
            }
        }
        expr
    };

    let input = match (op, rng.below(14)) {
        ("factor", 0..=6) => gen_poly(&mut rng, active_var),
        ("factor", 7) => rng
            .pick(&["0", "1", "-7/3", "x^4 - 10*x^2 + 1", "t^4 - 1"])
            .to_owned(),
        ("factor", 8) => rng
            .pick(&[
                "x/x", "1/x", "x^(-1)", "sin(x)", "pi", "y + 1", "x^(1/2)", "(", "",
            ])
            .to_owned(),
        ("apart", 0..=4) => {
            let num = gen_poly(&mut rng, active_var);
            let den = gen_poly(&mut rng, active_var);
            format!("({num})/({den})")
        }
        ("apart", 5..=6) => {
            let hole = rng.pick(&["7", "11", "13"]);
            let p1 = gen_poly(&mut rng, active_var);
            format!(
                "(1/({active_var} - 1) + ({p1})/({active_var}^2 + 1))*({active_var} - {hole})/({active_var} - {hole})"
            )
        }
        ("apart", 7) => rng
            .pick(&[
                "0",
                "x^2 + 1",
                "(x + 1)/(x - 1)",
                "(2*x^3 + x + 1)/((x - 1)^2*(x^2 + 1))",
            ])
            .to_owned(),
        ("apart", 8) => rng
            .pick(&[
                "1/0",
                "1/(x - x)",
                "1/((x + 1)^2 - x^2 - 2*x - 1)",
                "1/y",
                "sin(x)",
                "pi",
                "piecewise(x > 0, 1, 2)",
                "(",
                "",
            ])
            .to_owned(),
        (_, 9) => {
            let depth = usize::try_from(40 + rng.below(120)).unwrap();
            format!(
                "{}({active_var} + 1){}",
                "(".repeat(depth),
                ")".repeat(depth)
            )
        }
        (_, 10) => rng
            .pick(&["x^5000", "x^4294967296", "2^200*x + 1"])
            .to_owned(),
        (_, 11) => format!("({active_var} - 1)^2*({active_var} + 1)"),
        (_, 12) => format!("({active_var}^3 - 2)"),
        _ => format!("({active_var} + 1/2)^2"),
    };

    let mut request = Request::new(op, variable, &input)
        .with_input_version(rng.below(100))
        .with_context_version(rng.below(10))
        .with_settings_version(rng.below(100));
    if rng.below(10) == 0 {
        let role = rng.pick(&["right", "scope", "extra"]);
        request = request.with_operand(role, "x");
    }

    let limits = match rng.below(11) {
        0 => Limits::new().with_max_work(1 + rng.below(800)),
        1 => Limits::new().with_max_nodes(1 + rng.below(32)),
        2 => Limits::new().with_max_storage_bytes(1 + rng.below(160)),
        3 => Limits::new().with_max_integer_bits(1 + rng.below(48)),
        4 => Limits::new().with_max_output_bytes(1 + rng.below(48)),
        5 => Limits::new().with_max_depth(1 + rng.below(64)),
        6 => Limits::new().with_max_frames(rng.below(2)),
        _ => Limits::new(),
    };
    (request, limits)
}

fn is_valid_factor_apart_error(kind: ErrorKind) -> bool {
    matches!(
        kind,
        ErrorKind::ResourceLimit
            | ErrorKind::Fault(
                FaultKind::Syntax
                    | FaultKind::UnknownSymbol
                    | FaultKind::DivisionByZero
                    | FaultKind::NonIntegerExponent
                    | FaultKind::NotPolynomial
                    | FaultKind::Unsupported
            )
    )
}

#[test]
fn seeded_random_factor_and_apart_requests_never_panic() {
    const RANDOM_REQUEST_COUNT: u64 = 1_000;
    let max_nested = contract_bound("$d = ");
    let max_fallback = contract_bound("$B = ");
    assert_eq!(max_nested, 1);
    assert_eq!(max_fallback, 1_048);

    let handle = std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(move || {
            let mut factor_ok = 0_u64;
            let mut apart_ok = 0_u64;
            let mut factor_fault = 0_u64;
            let mut apart_fault = 0_u64;
            let mut factor_limit = 0_u64;
            let mut apart_limit = 0_u64;

            for index in 0..RANDOM_REQUEST_COUNT {
                let (request, limits) = random_factor_or_apart_request(index);
                let op = request.operation.clone();
                let res = catch_unwind(AssertUnwindSafe(|| {
                    let mut ctx = Context::new(limits, CancelFlag::new());
                    let outcome = execute(&request, &mut ctx);
                    let category: u8 = match outcome.result() {
                        Ok(Settled::Value(Answer::Factorization(_))) if op == "factor" => 0,
                        Ok(Settled::Value(Answer::PartialFractions(_))) if op == "apart" => 0,
                        Ok(Settled::State(MathState::NotApplicable)) => 0,
                        Ok(_) => return Err("unexpected settled variant"),
                        Err(err) if !is_valid_factor_apart_error(err.kind()) => {
                            return Err("unlisted error kind");
                        }
                        Err(err) => {
                            if err.frames().len().saturating_sub(1) > max_nested {
                                return Err("nested frames exceeded bound");
                            }
                            let mut fb_ctx = Context::new(Limits::new(), CancelFlag::new());
                            let fb = serialize(&outcome, &mut fb_ctx)
                                .map_err(|_| "fallback serialize failed")?;
                            let fb_tag = verify_serialized_line_shape(&fb)?;
                            if fb_tag != "error" && fb_tag != "error-at" {
                                return Err("fallback line was not error/error-at");
                            }
                            if fb.len() > max_fallback {
                                return Err("fallback line exceeded bound");
                            }
                            if fb_ctx.retained() != Storage::ZERO || fb_ctx.open_frames() != 0 {
                                return Err("fallback leaked retained storage or frames");
                            }
                            if err.kind() == ErrorKind::ResourceLimit {
                                2
                            } else {
                                1
                            }
                        }
                    };

                    let ser = serialize(&outcome, &mut ctx);
                    if ctx.retained() != Storage::ZERO || ctx.open_frames() != 0 {
                        return Err("context leaked retained storage or frames");
                    }
                    match &ser {
                        Ok(bytes) => {
                            let _ = verify_serialized_line_shape(bytes)?;
                        }
                        Err(err) if err.kind() == ErrorKind::ResourceLimit => {}
                        Err(_) => return Err("unexpected serialize error kind"),
                    }

                    // Spot-check determinism on every 10th request.
                    if index.is_multiple_of(10) {
                        let mut ctx2 = Context::new(limits, CancelFlag::new());
                        let out2 = execute(&request, &mut ctx2);
                        let ser2 = serialize(&out2, &mut ctx2);
                        if ctx2.retained() != Storage::ZERO || ctx2.open_frames() != 0 {
                            return Err("rerun leaked retained storage or frames");
                        }
                        if ctx.work_used() != ctx2.work_used()
                            || ctx.output_used() != ctx2.output_used()
                        {
                            return Err("non-deterministic metering");
                        }
                        match (&ser, &ser2) {
                            (Ok(a), Ok(b)) if a == b => {}
                            (Err(e1), Err(e2)) if e1.kind() == e2.kind() => {}
                            _ => return Err("non-deterministic serialize result"),
                        }
                    }

                    Ok(category)
                }));

                let category = match res {
                    Ok(Ok(cat)) => cat,
                    Ok(Err(reason)) => panic!("random request {index} failed: {reason}"),
                    Err(_) => panic!("random request {index} panicked"),
                };
                match (op.as_str(), category) {
                    ("factor", 0) => factor_ok += 1,
                    ("factor", 1) => factor_fault += 1,
                    ("factor", 2) => factor_limit += 1,
                    ("apart", 0) => apart_ok += 1,
                    ("apart", 1) => apart_fault += 1,
                    ("apart", 2) => apart_limit += 1,
                    _ => panic!("unexpected operation/category pair"),
                }
            }

            assert_eq!(
                factor_ok + factor_fault + factor_limit + apart_ok + apart_fault + apart_limit,
                RANDOM_REQUEST_COUNT
            );
            assert!(factor_ok > 0 && factor_fault > 0 && factor_limit > 0);
            assert!(apart_ok > 0 && apart_fault > 0 && apart_limit > 0);
        })
        .expect("spawn 2 MiB test thread");
    handle.join().expect("random factor/apart thread panicked");
}
