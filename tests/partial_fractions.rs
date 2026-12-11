//! Integration and property tests for univariate rational functions over
//! $\mathbb{Q}$ and exact partial fraction decomposition.
//!
//! These tests exercise `kalyx::algebra::RationalFunction`,
//! `PartialFractionTerm`, `PartialFractions`, and `partial_fractions` strictly
//! through public library interfaces:
//!
//! - `partial_fractions_recompose_and_preserve_removable_holes`: boundary
//!   cases (zero, constants, pure polynomials, proper and improper fractions,
//!   repeated linear and irreducible quadratic/cubic denominators, rational
//!   coefficients, `from_polynomials` condition normalization, `from_term`
//!   witness preservation, and deep nested rational evaluation on a 2 MiB
//!   thread stack), plus 64 fixed-seed synthetic rational functions checking
//!   proper-fraction invariants, strict canonical `(base, power)` ordering,
//!   exact `recompose` equality, removable-hole retention, deterministic
//!   display across runs and construction orders, and exact `max_output_bytes`
//!   boundary enforcement for both `RationalFunction::format_display` and
//!   `PartialFractions::format_display`;
//! - `rational_function_and_partial_fractions_reject_zero_denominator`:
//!   `FaultKind::DivisionByZero` for zero denominators and zero conditions in
//!   `from_polynomials` and algebraically zero denominators in `from_term`,
//!   `FaultKind::UnknownSymbol` for foreign symbols in both `"x"` and `"y"`
//!   rings, `FaultKind::NotPolynomial` for non-polynomial terms, and
//!   `ResourceLimit` (`Depth`, `Exponent`, `Work`) under tight budgets with
//!   zero retained storage;
//! - `partial_fractions_fixture_matches_all_64_cases`: strict TSV parser
//!   validation and exact verification of all 64 rows of
//!   `tests/fixtures/partial_fractions.tsv`, including polynomial part, proper
//!   partial fraction terms, exact recomposition, and removable-hole condition
//!   retention at $x = 11$;
//! - `apart_command_preserves_limits_and_holes_without_leak`: command-entry
//!   `apart` resource boundaries (`Work`, `Nodes`, `StorageBytes`, `OutputBytes`),
//!   cancellation cleanup, and removable-hole condition serialization;
//! - `rational_function_derivative_and_evaluate_preserve_domain_and_holes`:
//!   positive, negative, bit-limit, exact `max_work`, and `1..=K` cancellation
//!   tests for `RationalFunction::derivative` and `RationalFunction::evaluate`;
//! - `calculus_rational_tsv_320_rows_match_derivative_and_evaluate`: SHA-256
//!   verification, strict parsing, and exact verification of all 320 rows of
//!   `tests/fixtures/calculus_rational.tsv` (176 `outside` faults and 144 exact
//!   rational values);
//! - `deep_rational_differentiation_passes_on_a_2_mib_stack`: deep continued
//!   fraction rational differentiation and evaluation on a 2 MiB thread stack.

#![allow(
    clippy::panic,
    clippy::unwrap_used,
    clippy::expect_used,
    reason = "integration and property tests panic with diagnostic metadata on failed invariants"
)]

use std::cmp::Ordering;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering as AtomicOrdering};

use kalyx::algebra::{PartialFractions, RationalFunction, partial_fractions};
use kalyx::coefficient::Rationals;
use kalyx::command::{Answer, serialize};
use kalyx::context::{CancelFlag, CancelProbe, Clock, Storage};
use kalyx::number::{Integer, Rational};
use kalyx::polynomial::{Polynomial, PolynomialRing};
use kalyx::syntax::parse_condition;
use kalyx::term::Term;
use kalyx::{
    Context, ErrorKind, FaultKind, LimitField, LimitId, Limits, Request, Settled, execute, parse,
};

/// Number of fixed-seed synthetic rational functions checked in the property
/// suite.
const RANDOM_CASES: u64 = 64;

/// Fixed seed for the random partial-fraction property suite.
const PARTIAL_FRACTIONS_SEED: u64 = 0x5041_5254_4941_4C01;

/// Exact header line required by `tests/fixtures/partial_fractions.tsv`.
const PARTIAL_FRACTIONS_HEADER: &str = "source\tpolynomial\tterms";

/// Small denominators used when synthesizing random rational coefficients.
const DENOMINATORS: [i64; 5] = [1, 2, 3, 4, 5];

/// Pool of known monic irreducible polynomials over Q up to degree 3.
const IRREDUCIBLE_BASES: [&str; 12] = [
    "x",
    "x - 1",
    "x + 1",
    "x - 2",
    "x + 2",
    "x - 1/2",
    "x^2 + 1",
    "x^2 + 2",
    "x^2 - 2",
    "x^2 + x + 1",
    "x^3 - 2",
    "x^3 + x + 1",
];

/// Removable hole locations disjoint from every linear root in
/// `IRREDUCIBLE_BASES`.
const HOLE_POINTS: [i64; 6] = [7, 11, 13, -7, -11, 17];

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

/// Parses `source` and evaluates it into a `RationalFunction` in `ring`.
fn parse_rational(
    ring: &PolynomialRing<Rationals>,
    source: &str,
    context: &mut Context,
) -> RationalFunction {
    let term = parse(source, context).unwrap();
    RationalFunction::from_term(ring, &term, context).unwrap()
}

/// Constructs a rational `num / den`.
fn rat(num: i64, den: i64, context: &mut Context) -> Rational {
    Rational::new(Integer::from(num), Integer::from(den), context).unwrap()
}

/// Asserts structural equality between two univariate polynomials over Q
/// without interpolating polynomial values into panic messages.
fn assert_poly_eq(left: &Polynomial<Rationals>, right: &Polynomial<Rationals>, label: &str) {
    assert!(
        left.degrees() == right.degrees(),
        "{label}: degree mismatch (left_len={}, right_len={})",
        left.degrees().len(),
        right.degrees().len()
    );
    assert!(
        left.coefficients() == right.coefficients(),
        "{label}: coefficient mismatch (term_count={})",
        left.coefficients().len()
    );
}

/// Asserts structural equality between two condition slices.
fn assert_conditions_eq(
    left: &[Polynomial<Rationals>],
    right: &[Polynomial<Rationals>],
    label: &str,
) {
    assert_eq!(
        left.len(),
        right.len(),
        "{label}: condition count mismatch (left={}, right={})",
        left.len(),
        right.len()
    );
    for (idx, (l, r)) in left.iter().zip(right.iter()).enumerate() {
        assert_poly_eq(l, r, &format!("{label}: condition {idx}"));
    }
}

/// Asserts exact equality between two `RationalFunction` values across
/// variable, numerator, denominator, and preserved conditions.
fn assert_rational_eq(left: &RationalFunction, right: &RationalFunction, label: &str) {
    assert_eq!(left.variable(), right.variable(), "{label}: variable");
    assert_poly_eq(
        left.numerator(),
        right.numerator(),
        &format!("{label}: num"),
    );
    assert_poly_eq(
        left.denominator(),
        right.denominator(),
        &format!("{label}: den"),
    );
    assert_conditions_eq(
        left.conditions(),
        right.conditions(),
        &format!("{label}: conditions"),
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

/// Asserts that every condition is monic of degree `>= 1` and strictly sorted
/// in canonical polynomial order.
fn assert_canonical_conditions(
    conditions: &[Polynomial<Rationals>],
    context: &mut Context,
    label: &str,
) {
    let one = Rational::from(1_i64);
    for (idx, cond) in conditions.iter().enumerate() {
        let deg = cond.degree().expect("condition must be nonzero");
        assert!(
            deg >= 1,
            "{label}: condition {idx} must have degree >= 1 (deg={deg})"
        );
        assert!(
            cond.coefficients().last() == Some(&one),
            "{label}: condition {idx} must be monic"
        );
        if idx > 0 {
            assert_eq!(
                compare_canonical_poly(&conditions[idx - 1], cond, context),
                Ordering::Less,
                "{label}: conditions at indices {} and {idx} must be strictly ordered",
                idx - 1
            );
        }
    }
}

/// Asserts proper-fraction invariants, monic irreducible bases, positive
/// powers, and strict canonical `(base, power)` ordering on `pf.terms()`.
fn assert_canonical_pf_invariants(pf: &PartialFractions, context: &mut Context, label: &str) {
    let one = Rational::from(1_i64);
    assert_canonical_conditions(pf.conditions(), context, label);
    for (idx, entry) in pf.terms().iter().enumerate() {
        assert!(
            !entry.numerator().is_zero(),
            "{label}: term {idx} numerator must be nonzero"
        );
        let base_deg = entry
            .denominator_base()
            .degree()
            .expect("denominator base must be nonzero");
        assert!(
            base_deg >= 1,
            "{label}: term {idx} base must have degree >= 1 (deg={base_deg})"
        );
        let num_deg = entry
            .numerator()
            .degree()
            .expect("nonzero numerator must have degree");
        assert!(
            num_deg < base_deg,
            "{label}: term {idx} must be proper (num_deg={num_deg}, base_deg={base_deg})"
        );
        assert!(entry.power() >= 1, "{label}: term {idx} power must be >= 1");
        assert!(
            entry.denominator_base().coefficients().last() == Some(&one),
            "{label}: term {idx} base must be monic"
        );
        if idx > 0 {
            let prev = &pf.terms()[idx - 1];
            let base_ord =
                compare_canonical_poly(prev.denominator_base(), entry.denominator_base(), context);
            let strictly_ordered = match base_ord {
                Ordering::Less => true,
                Ordering::Equal => prev.power() < entry.power(),
                Ordering::Greater => false,
            };
            assert!(
                strictly_ordered,
                "{label}: terms at indices {} (power={}) and {idx} (power={}) out of canonical order",
                idx - 1,
                prev.power(),
                entry.power()
            );
        }
    }
}

/// Runs `partial_fractions` and returns the settled `PartialFractions`,
/// panicking only with safe metadata if an error or non-value state occurs.
fn expect_partial_fractions(
    rf: &RationalFunction,
    context: &mut Context,
    label: &str,
) -> PartialFractions {
    match partial_fractions(rf, context) {
        Ok(Settled::Value(pf)) => pf,
        Ok(other) => panic!(
            "{label}: expected Settled::Value, got state {:?}",
            other.state()
        ),
        Err(err) => panic!("{label}: partial_fractions failed: {err}"),
    }
}

/// Checks whether at least one retained condition vanishes at `x = point`.
fn has_condition_vanishing_at(
    ring: &PolynomialRing<Rationals>,
    conditions: &[Polynomial<Rationals>],
    point: i64,
    context: &mut Context,
) -> bool {
    let val = Rational::from(point);
    for cond in conditions {
        if ring.evaluate(cond, &val, context).unwrap().is_zero() {
            return true;
        }
    }
    false
}

/// Verifies `RationalFunction::format_display` determinism across independent
/// contexts, printable ASCII output, exact `output_used()`, success at exact
/// `max_output_bytes`, and `ResourceLimit(OutputBytes)` one byte below with
/// `Storage::ZERO` retained.
fn assert_rational_display_boundary(rf: &RationalFunction, label: &str) -> String {
    let mut ctx_a = default_context();
    let display_a = rf.format_display(&mut ctx_a).unwrap();
    let exact_bytes = u64::try_from(display_a.len()).unwrap();
    assert_eq!(
        ctx_a.output_used(),
        exact_bytes,
        "{label}: RationalFunction output_used must equal byte length"
    );
    assert!(
        display_a.bytes().all(|b| (0x20..=0x7E).contains(&b)),
        "{label}: RationalFunction display must be single-line printable ASCII (len={exact_bytes})"
    );
    assert_eq!(ctx_a.retained(), Storage::ZERO, "{label}: retained a");

    let mut ctx_b = default_context();
    let display_b = rf.format_display(&mut ctx_b).unwrap();
    assert!(
        display_a == display_b,
        "{label}: RationalFunction display must be deterministic (len={exact_bytes})"
    );
    assert_eq!(ctx_b.output_used(), exact_bytes);
    assert_eq!(ctx_b.retained(), Storage::ZERO, "{label}: retained b");

    let mut ctx_exact = Context::new(
        Limits::new().with_max_output_bytes(exact_bytes),
        CancelFlag::new(),
    );
    let display_exact = rf.format_display(&mut ctx_exact).unwrap();
    assert!(
        display_exact == display_a,
        "{label}: RationalFunction display at exact limit mismatch (len={exact_bytes})"
    );
    assert_eq!(ctx_exact.output_used(), exact_bytes);
    assert_eq!(
        ctx_exact.retained(),
        Storage::ZERO,
        "{label}: retained exact"
    );

    if exact_bytes > 0 {
        let mut ctx_short = Context::new(
            Limits::new().with_max_output_bytes(exact_bytes - 1),
            CancelFlag::new(),
        );
        let err = rf.format_display(&mut ctx_short).unwrap_err();
        assert_eq!(
            err.kind(),
            ErrorKind::ResourceLimit,
            "{label}: expected ResourceLimit one byte below exact RationalFunction display"
        );
        assert_eq!(
            err.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::OutputBytes),
            "{label}: expected OutputBytes limit id"
        );
        assert_eq!(
            ctx_short.retained(),
            Storage::ZERO,
            "{label}: retained short"
        );
    }

    display_a
}

/// Verifies `PartialFractions::format_display` determinism across independent
/// contexts, printable ASCII output, exact `output_used()`, success at exact
/// `max_output_bytes`, and `ResourceLimit(OutputBytes)` one byte below with
/// `Storage::ZERO` retained.
fn assert_pf_display_boundary(pf: &PartialFractions, label: &str) -> String {
    let mut ctx_a = default_context();
    let display_a = pf.format_display(&mut ctx_a).unwrap();
    let exact_bytes = u64::try_from(display_a.len()).unwrap();
    assert_eq!(
        ctx_a.output_used(),
        exact_bytes,
        "{label}: PartialFractions output_used must equal byte length"
    );
    assert!(
        display_a.bytes().all(|b| (0x20..=0x7E).contains(&b)),
        "{label}: PartialFractions display must be single-line printable ASCII (len={exact_bytes})"
    );
    assert_eq!(ctx_a.retained(), Storage::ZERO, "{label}: retained a");

    let mut ctx_b = default_context();
    let display_b = pf.format_display(&mut ctx_b).unwrap();
    assert!(
        display_a == display_b,
        "{label}: PartialFractions display must be deterministic (len={exact_bytes})"
    );
    assert_eq!(ctx_b.output_used(), exact_bytes);
    assert_eq!(ctx_b.retained(), Storage::ZERO, "{label}: retained b");

    let mut ctx_exact = Context::new(
        Limits::new().with_max_output_bytes(exact_bytes),
        CancelFlag::new(),
    );
    let display_exact = pf.format_display(&mut ctx_exact).unwrap();
    assert!(
        display_exact == display_a,
        "{label}: PartialFractions display at exact limit mismatch (len={exact_bytes})"
    );
    assert_eq!(ctx_exact.output_used(), exact_bytes);
    assert_eq!(
        ctx_exact.retained(),
        Storage::ZERO,
        "{label}: retained exact"
    );

    if exact_bytes > 0 {
        let mut ctx_short = Context::new(
            Limits::new().with_max_output_bytes(exact_bytes - 1),
            CancelFlag::new(),
        );
        let err = pf.format_display(&mut ctx_short).unwrap_err();
        assert_eq!(
            err.kind(),
            ErrorKind::ResourceLimit,
            "{label}: expected ResourceLimit one byte below exact PartialFractions display"
        );
        assert_eq!(
            err.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::OutputBytes),
            "{label}: expected OutputBytes limit id"
        );
        assert_eq!(
            ctx_short.retained(),
            Storage::ZERO,
            "{label}: retained short"
        );
    }

    display_a
}

/// Draws a random nonzero rational `num / den`.
fn random_nonzero_rational(rng: &mut SplitMix64, max_num: i64, context: &mut Context) -> Rational {
    let abs_num = rng.between_i64(1, max_num);
    let num = if rng.chance(1, 2) { -abs_num } else { abs_num };
    let den = rng.pick(&DENOMINATORS);
    rat(num, den, context)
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

/// Draws a random nonzero polynomial of degree `< max_deg_exclusive`.
fn random_proper_numerator(
    rng: &mut SplitMix64,
    ring: &PolynomialRing<Rationals>,
    max_deg_exclusive: u64,
    context: &mut Context,
) -> Polynomial<Rationals> {
    let target_deg = rng.below(max_deg_exclusive);
    let mut terms = Vec::new();
    for deg in 0..target_deg {
        if rng.chance(2, 3) {
            terms.push((deg, random_nonzero_rational(rng, 4, context)));
        }
    }
    terms.push((target_deg, random_nonzero_rational(rng, 4, context)));
    poly_from_terms(ring, &terms, context)
}

/// Formats a `Polynomial<Rationals>` as an input term string.
fn poly_to_source(
    ring: &PolynomialRing<Rationals>,
    poly: &Polynomial<Rationals>,
    context: &mut Context,
) -> String {
    let term = ring.to_term(poly, context).unwrap();
    term.display(context).unwrap()
}

/// Parses `tests/fixtures/partial_fractions.tsv` strictly according to
/// `tests/fixtures/README.md`.
fn parse_partial_fractions_rows(text: &str) -> Result<Vec<[&str; 3]>, String> {
    let mut lines = text.lines().enumerate();
    let Some((_, first)) = lines.next() else {
        return Err("line 1: expected the header row".to_owned());
    };
    if first != PARTIAL_FRACTIONS_HEADER {
        return Err("line 1: expected the header row".to_owned());
    }
    let mut rows = Vec::new();
    for (idx, line) in lines {
        let line_no = idx + 1;
        if line.is_empty() || line.starts_with('#') {
            return Err(format!("line {line_no}: empty or comment line"));
        }
        let fields: Vec<&str> = line.split('\t').collect();
        let row = <[&str; 3]>::try_from(fields.as_slice())
            .map_err(|_| format!("line {line_no}: {} columns instead of 3", fields.len()))?;
        rows.push(row);
    }
    Ok(rows)
}

#[test]
fn partial_fractions_recompose_and_preserve_removable_holes() {
    let mut ctx = roomy_context();
    let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();

    // 1. Boundary cases: zero, constants, pure polynomials, proper fractions,
    //    improper fractions, repeated linear factors, irreducible quadratics
    //    and cubics, and rational coefficients.
    let boundary_cases: &[(&str, &str, &str, usize)] = &[
        ("zero", "0", "0", 0),
        ("const-pos", "5", "5", 0),
        ("const-neg-rat", "-7/3", "-7/3", 0),
        ("pure-poly", "x^3 - 2*x + 1/2", "1/2 - 2*x + x^3", 0),
        ("proper-linear", "1/(x - 1)", "0", 1),
        ("proper-two-linear", "(3*x - 5)/(x^2 - 1)", "0", 2),
        (
            "improper-linear",
            "(x^3 + 2*x^2 - x + 5)/(x - 1)",
            "x^2 + 3*x + 2",
            1,
        ),
        ("repeated-linear-sq", "(2*x + 3)/(x - 1)^2", "0", 2),
        ("repeated-linear-cube", "(x^2 + 1)/(x + 2)^3", "0", 3),
        ("irred-quadratic", "(x + 2)/(x^2 + 1)", "0", 1),
        (
            "irred-quad-and-cubic",
            "(2*x^2 - x + 3)/((x^2 + 1)*(x^3 + x + 1))",
            "0",
            2,
        ),
        (
            "repeated-quad-and-cubic",
            "(x^4 + 1)/((x^2 + 1)^2*(x^3 - 2))",
            "0",
            3,
        ),
        (
            "rational-coefficients",
            "(2/3*x - 1/5)/((3*x - 2)*(2*x^2 + 1/2))",
            "0",
            2,
        ),
    ];

    for &(label, src, expected_poly_src, expected_term_count) in boundary_cases {
        let rf = parse_rational(&ring, src, &mut ctx);
        assert_canonical_conditions(rf.conditions(), &mut ctx, label);
        let pf = expect_partial_fractions(&rf, &mut ctx, label);
        assert_eq!(pf.variable(), "x", "{label}: variable");
        let expected_poly = parse_poly(&ring, expected_poly_src, &mut ctx);
        assert_poly_eq(pf.polynomial(), &expected_poly, &format!("{label}: poly"));
        assert_eq!(pf.terms().len(), expected_term_count, "{label}: term count");
        assert_canonical_pf_invariants(&pf, &mut ctx, label);
        let recomposed = pf.recompose(&mut ctx).unwrap();
        assert_rational_eq(&recomposed, &rf, &format!("{label}: recompose"));
        assert_eq!(ctx.retained(), Storage::ZERO, "{label}: retained");
        let _ = assert_rational_display_boundary(&rf, label);
        let _ = assert_pf_display_boundary(&pf, label);
    }

    // Exact display checks on canonical forms.
    let rf_poly = parse_rational(&ring, "(x^2 - 1)/(x - 1)", &mut ctx);
    let disp_rf_poly = assert_rational_display_boundary(&rf_poly, "display-unit-den");
    assert!(
        disp_rf_poly == "1 + x",
        "unexpected unit-denominator display length={}",
        disp_rf_poly.len()
    );
    let pf_poly = expect_partial_fractions(&rf_poly, &mut ctx, "pf-unit-den");
    let disp_pf_poly = assert_pf_display_boundary(&pf_poly, "pf-display-none");
    assert!(
        disp_pf_poly == "polynomial: 1 + x; terms: none",
        "unexpected empty-terms display length={}",
        disp_pf_poly.len()
    );

    // 2. `from_polynomials` with extra unnormalized, duplicate, and constant
    //    conditions.
    {
        let num = parse_poly(&ring, "2*x^3 + 2*x^2 - 2*x - 2", &mut ctx);
        let den = parse_poly(&ring, "4*x^2 - 4", &mut ctx);
        let cond_dup = parse_poly(&ring, "3*x^2 - 3", &mut ctx);
        let cond_const = parse_poly(&ring, "9/2", &mut ctx);
        let cond_hole = parse_poly(&ring, "5*x - 55", &mut ctx);
        let rf = RationalFunction::from_polynomials(
            &ring,
            &num,
            &den,
            &[cond_dup, cond_const, cond_hole],
            &mut ctx,
        )
        .unwrap();
        assert_eq!(rf.conditions().len(), 2, "from_polynomials condition count");
        let exp_c0 = parse_poly(&ring, "x - 11", &mut ctx);
        let exp_c1 = parse_poly(&ring, "x^2 - 1", &mut ctx);
        assert_poly_eq(&rf.conditions()[0], &exp_c0, "from_polynomials cond 0");
        assert_poly_eq(&rf.conditions()[1], &exp_c1, "from_polynomials cond 1");

        let pf = expect_partial_fractions(&rf, &mut ctx, "from_polynomials");
        assert_canonical_pf_invariants(&pf, &mut ctx, "from_polynomials");
        let recomposed = pf.recompose(&mut ctx).unwrap();
        assert_rational_eq(&recomposed, &rf, "from_polynomials recompose");
        assert!(has_condition_vanishing_at(
            &ring,
            pf.conditions(),
            11,
            &mut ctx
        ));
        assert_eq!(ctx.retained(), Storage::ZERO);

        // Negative leading-coefficient denominators normalize to monic and flip
        // numerator signs accurately.
        let neg_num = parse_poly(&ring, "2*x + 6", &mut ctx);
        let neg_den = parse_poly(&ring, "-4*x + 4", &mut ctx);
        let neg_rf =
            RationalFunction::from_polynomials(&ring, &neg_num, &neg_den, &[], &mut ctx).unwrap();
        let exp_neg_num = parse_poly(&ring, "-1/2*x - 3/2", &mut ctx);
        let exp_neg_den = parse_poly(&ring, "x - 1", &mut ctx);
        assert_poly_eq(neg_rf.numerator(), &exp_neg_num, "neg-lc numerator");
        assert_poly_eq(neg_rf.denominator(), &exp_neg_den, "neg-lc denominator");
        assert_eq!(neg_rf.conditions().len(), 1);
        assert_poly_eq(&neg_rf.conditions()[0], &exp_neg_den, "neg-lc cond");

        let const_num = parse_poly(&ring, "6*x - 9", &mut ctx);
        let const_den = parse_poly(&ring, "-3", &mut ctx);
        let const_rf =
            RationalFunction::from_polynomials(&ring, &const_num, &const_den, &[], &mut ctx)
                .unwrap();
        let exp_const_num = parse_poly(&ring, "-2*x + 3", &mut ctx);
        let exp_one = ring.one(&mut ctx).unwrap();
        assert_poly_eq(
            const_rf.numerator(),
            &exp_const_num,
            "neg-const-den numerator",
        );
        assert_poly_eq(
            const_rf.denominator(),
            &exp_one,
            "neg-const-den denominator",
        );
        assert!(const_rf.conditions().is_empty());
        assert_eq!(ctx.retained(), Storage::ZERO);
    }

    // 3. `from_term` witness preservation cases.
    struct WitnessCase {
        label: &'static str,
        source: &'static str,
        expected_num: &'static str,
        expected_den: &'static str,
        expected_conds: &'static [&'static str],
        hole_x: i64,
    }

    let witness_cases = [
        WitnessCase {
            label: "zero-mul-inv",
            source: "0*(1/x)",
            expected_num: "0",
            expected_den: "1",
            expected_conds: &["x"],
            hole_x: 0,
        },
        WitnessCase {
            label: "cancel-inv-diff",
            source: "1/x - 1/x",
            expected_num: "0",
            expected_den: "1",
            expected_conds: &["x"],
            hole_x: 0,
        },
        WitnessCase {
            label: "inv-zero-power",
            source: "(1/x)^0",
            expected_num: "1",
            expected_den: "1",
            expected_conds: &["x"],
            hole_x: 0,
        },
        WitnessCase {
            label: "removable-hole-linear",
            source: "(x^2 - 1)/(x - 1)",
            expected_num: "x + 1",
            expected_den: "1",
            expected_conds: &["x - 1"],
            hole_x: 1,
        },
        WitnessCase {
            label: "scaled-inv-sum",
            source: "1/x + 1/(-2*x)",
            expected_num: "1/2",
            expected_den: "x",
            expected_conds: &["x"],
            hole_x: 0,
        },
        WitnessCase {
            label: "partial-cancel-quad",
            source: "((x + 1)^2)/(x^2 - 1)",
            expected_num: "x + 1",
            expected_den: "x - 1",
            expected_conds: &["x^2 - 1"],
            hole_x: -1,
        },
        WitnessCase {
            label: "reciprocal-of-reciprocal",
            source: "1/(1/x)",
            expected_num: "x",
            expected_den: "1",
            expected_conds: &["x"],
            hole_x: 0,
        },
    ];

    for case in witness_cases {
        let WitnessCase {
            label,
            source: src,
            expected_num: exp_num_s,
            expected_den: exp_den_s,
            expected_conds: exp_conds_s,
            hole_x,
        } = case;
        let rf = parse_rational(&ring, src, &mut ctx);
        let exp_num = parse_poly(&ring, exp_num_s, &mut ctx);
        let exp_den = parse_poly(&ring, exp_den_s, &mut ctx);
        let exp_conds: Vec<Polynomial<Rationals>> = exp_conds_s
            .iter()
            .map(|c| parse_poly(&ring, c, &mut ctx))
            .collect();
        assert_poly_eq(rf.numerator(), &exp_num, &format!("{label}: num"));
        assert_poly_eq(rf.denominator(), &exp_den, &format!("{label}: den"));
        assert_conditions_eq(rf.conditions(), &exp_conds, &format!("{label}: conds"));
        assert!(
            has_condition_vanishing_at(&ring, rf.conditions(), hole_x, &mut ctx),
            "{label}: hole at x={hole_x} must vanish in conditions"
        );

        let pf = expect_partial_fractions(&rf, &mut ctx, label);
        assert_canonical_pf_invariants(&pf, &mut ctx, label);
        let recomposed = pf.recompose(&mut ctx).unwrap();
        assert_rational_eq(&recomposed, &rf, &format!("{label}: recompose"));
        assert!(
            has_condition_vanishing_at(&ring, pf.conditions(), hole_x, &mut ctx),
            "{label}: hole at x={hole_x} must survive partial_fractions"
        );
        assert_eq!(ctx.retained(), Storage::ZERO, "{label}: retained");
        let _ = assert_rational_display_boundary(&rf, label);
        let _ = assert_pf_display_boundary(&pf, label);
    }

    // 4. Construction-order invariance for display.
    {
        let order_a = parse_rational(
            &ring,
            "(1/(x - 1) + 2/(x - 1)^2 + (x + 1)/(x^2 + 1))*(x - 11)/(x - 11)",
            &mut ctx,
        );
        let order_b = parse_rational(
            &ring,
            "((x + 1)/(x^2 + 1) + 2/(x - 1)^2 + 1/(x - 1))*(x - 11)/(x - 11)",
            &mut ctx,
        );
        let from_polys = RationalFunction::from_polynomials(
            &ring,
            order_a.numerator(),
            order_a.denominator(),
            order_a.conditions(),
            &mut ctx,
        )
        .unwrap();
        let rf_disp_a = assert_rational_display_boundary(&order_a, "order-a-rf");
        let rf_disp_b = assert_rational_display_boundary(&order_b, "order-b-rf");
        let rf_disp_p = assert_rational_display_boundary(&from_polys, "order-poly-rf");
        assert!(
            rf_disp_a == rf_disp_b,
            "rf display order invariance (a vs b)"
        );
        assert!(
            rf_disp_a == rf_disp_p,
            "rf display order invariance (a vs from_polynomials)"
        );

        let pf_a = expect_partial_fractions(&order_a, &mut ctx, "order-a-pf");
        let pf_b = expect_partial_fractions(&order_b, &mut ctx, "order-b-pf");
        let pf_p = expect_partial_fractions(&from_polys, &mut ctx, "order-poly-pf");
        let pf_disp_a = assert_pf_display_boundary(&pf_a, "order-a-pf");
        let pf_disp_b = assert_pf_display_boundary(&pf_b, "order-b-pf");
        let pf_disp_p = assert_pf_display_boundary(&pf_p, "order-poly-pf");
        assert!(
            pf_disp_a == pf_disp_b,
            "pf display order invariance (a vs b)"
        );
        assert!(
            pf_disp_a == pf_disp_p,
            "pf display order invariance (a vs from_polynomials)"
        );
    }

    // 5. Deep nested rational expression on a 2 MiB thread stack (explicit
    //    heap stack must avoid native stack overflow).
    let stack_handle = std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            let iterations = 180_u64;
            let mut deep_ctx = Context::new(
                Limits::new()
                    .with_max_depth(2 * iterations + 16)
                    .with_max_work(50_000_000)
                    .with_max_nodes(1_000_000)
                    .with_max_storage_bytes(64 * 1024 * 1024),
                CancelFlag::new(),
            );
            let deep_ring = PolynomialRing::new(Rationals, "x", &mut deep_ctx).unwrap();
            let x = Term::symbol("x", &mut deep_ctx).unwrap();
            let one = Term::number(Rational::from(1_i64), &mut deep_ctx).unwrap();
            let mut nested = x;
            for _ in 0..iterations {
                let inv = nested.power(-1, &mut deep_ctx).unwrap();
                nested = Term::sum(&[one.clone(), inv], &mut deep_ctx).unwrap();
            }
            assert!(
                nested.depth() > 256,
                "deep term must exceed 256 levels (depth={})",
                nested.depth()
            );
            let rf = RationalFunction::from_term(&deep_ring, &nested, &mut deep_ctx).unwrap();
            assert!(!rf.numerator().is_zero());
            assert!(!rf.denominator().is_zero());
            assert_eq!(rf.denominator().degree(), Some(1));
            let pf = expect_partial_fractions(&rf, &mut deep_ctx, "deep-nested");
            assert_canonical_pf_invariants(&pf, &mut deep_ctx, "deep-nested");
            let recomposed = pf.recompose(&mut deep_ctx).unwrap();
            assert_rational_eq(&recomposed, &rf, "deep-nested recompose");
            assert_eq!(deep_ctx.retained(), Storage::ZERO);
        })
        .expect("spawn 2 MiB stack thread");
    stack_handle
        .join()
        .expect("deep nested rational test thread panicked");

    // 6. Fixed-seed random suite (64 synthetic rational functions with
    //    polynomial part, distinct irreducible bases up to degree 3, powers
    //    1..=2, and removable holes (x - h)/(x - h)).
    let parsed_bases: Vec<Polynomial<Rationals>> = IRREDUCIBLE_BASES
        .iter()
        .map(|s| parse_poly(&ring, s, &mut ctx))
        .collect();

    let mut rng = SplitMix64(PARTIAL_FRACTIONS_SEED);
    for case in 0..RANDOM_CASES {
        let label = format!("random case {case}");

        // Random polynomial part (zero or degree 0..=2).
        let poly_part = if rng.chance(1, 5) {
            ring.zero(&mut ctx).unwrap()
        } else {
            let poly_deg = rng.between(0, 2);
            let mut p_terms = Vec::new();
            for d in 0..=poly_deg {
                if d == poly_deg || rng.chance(2, 3) {
                    p_terms.push((d, random_nonzero_rational(&mut rng, 4, &mut ctx)));
                }
            }
            poly_from_terms(&ring, &p_terms, &mut ctx)
        };

        // Pick 1..=3 distinct irreducible bases with total denominator degree
        // bounded to keep factorization fast while exercising degrees 1..=3
        // and powers 1..=2.
        let num_bases = usize::try_from(rng.between(1, 3)).unwrap();
        let mut chosen_indices: Vec<usize> = Vec::with_capacity(num_bases);
        let mut total_den_deg = 0_u64;
        while chosen_indices.len() < num_bases {
            let idx = usize::try_from(rng.below(parsed_bases.len() as u64)).unwrap();
            if chosen_indices.contains(&idx) {
                continue;
            }
            let base_deg = parsed_bases[idx].degree().unwrap();
            if total_den_deg + base_deg > 7 && !chosen_indices.is_empty() {
                continue;
            }
            chosen_indices.push(idx);
            total_den_deg += base_deg;
        }

        // Build synthetic proper partial fraction terms.
        let mut expected_terms: Vec<(Polynomial<Rationals>, u64, Polynomial<Rationals>)> =
            Vec::new();
        let mut term_exprs: Vec<String> = Vec::new();
        for &base_idx in &chosen_indices {
            let base = &parsed_bases[base_idx];
            let base_deg = base.degree().unwrap();
            let max_power = if base_deg <= 2 || total_den_deg <= 5 {
                rng.between(1, 2)
            } else {
                1
            };
            let base_src = IRREDUCIBLE_BASES[base_idx];
            for power in 1..=max_power {
                // Always include the highest power so the base multiplicity is
                // exact; optionally include lower powers.
                if power < max_power && rng.chance(1, 4) {
                    continue;
                }
                let num = random_proper_numerator(&mut rng, &ring, base_deg, &mut ctx);
                let num_src = poly_to_source(&ring, &num, &mut ctx);
                term_exprs.push(format!("({num_src})/({base_src})^{power}"));
                expected_terms.push((base.clone(), power, num));
            }
        }

        // Sort expected terms into canonical (base, power) order.
        expected_terms.sort_by(|a, b| {
            let ord = compare_canonical_poly(&a.0, &b.0, &mut ctx);
            if ord == Ordering::Equal {
                a.1.cmp(&b.1)
            } else {
                ord
            }
        });

        let hole = rng.pick(&HOLE_POINTS);
        let poly_src = poly_to_source(&ring, &poly_part, &mut ctx);
        let hole_factor = if hole >= 0 {
            format!("(x - {hole})/(x - {hole})")
        } else {
            let pos = -hole;
            format!("(x + {pos})/(x + {pos})")
        };

        let mut forward_parts = Vec::with_capacity(term_exprs.len() + 1);
        forward_parts.push(format!("({poly_src})"));
        forward_parts.extend(term_exprs.iter().cloned());
        let forward_src = format!("({})*({hole_factor})", forward_parts.join(" + "));

        let rf = parse_rational(&ring, &forward_src, &mut ctx);
        assert_canonical_conditions(rf.conditions(), &mut ctx, &label);
        assert!(
            has_condition_vanishing_at(&ring, rf.conditions(), hole, &mut ctx),
            "{label}: removable hole at x={hole} must be retained in RationalFunction"
        );

        let pf = expect_partial_fractions(&rf, &mut ctx, &label);
        assert_canonical_pf_invariants(&pf, &mut ctx, &label);
        assert_poly_eq(pf.polynomial(), &poly_part, &format!("{label}: poly part"));
        assert_eq!(
            pf.terms().len(),
            expected_terms.len(),
            "{label}: term count"
        );
        for (t_idx, (got, (exp_base, exp_pow, exp_num))) in
            pf.terms().iter().zip(expected_terms.iter()).enumerate()
        {
            assert_eq!(got.power(), *exp_pow, "{label}: term {t_idx} power");
            assert_poly_eq(
                got.denominator_base(),
                exp_base,
                &format!("{label}: term {t_idx} base"),
            );
            assert_poly_eq(
                got.numerator(),
                exp_num,
                &format!("{label}: term {t_idx} num"),
            );
        }

        let recomposed = pf.recompose(&mut ctx).unwrap();
        assert_rational_eq(&recomposed, &rf, &format!("{label}: recompose"));
        assert!(
            has_condition_vanishing_at(&ring, pf.conditions(), hole, &mut ctx),
            "{label}: removable hole at x={hole} must be retained in PartialFractions"
        );
        assert_eq!(ctx.retained(), Storage::ZERO, "{label}: retained");

        // Display determinism across runs, construction orders, and exact
        // max_output_bytes boundary checks.
        if case < 24 {
            let rf_disp_fwd = assert_rational_display_boundary(&rf, &label);
            let pf_disp_fwd = assert_pf_display_boundary(&pf, &label);

            let mut reversed_parts: Vec<String> = term_exprs.iter().rev().cloned().collect();
            reversed_parts.push(format!("({poly_src})"));
            let reversed_src = format!("({})*({hole_factor})", reversed_parts.join(" + "));
            let rf_rev = parse_rational(&ring, &reversed_src, &mut ctx);
            let pf_rev = expect_partial_fractions(&rf_rev, &mut ctx, &format!("{label} rev"));
            let rf_disp_rev = assert_rational_display_boundary(&rf_rev, &format!("{label} rev"));
            let pf_disp_rev = assert_pf_display_boundary(&pf_rev, &format!("{label} rev"));
            assert!(
                rf_disp_fwd == rf_disp_rev,
                "{label}: RationalFunction display must be construction-order invariant"
            );
            assert!(
                pf_disp_fwd == pf_disp_rev,
                "{label}: PartialFractions display must be construction-order invariant"
            );
        }
    }
}

#[test]
fn rational_function_and_partial_fractions_reject_zero_denominator() {
    let mut ctx = default_context();
    let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();
    let ring_y = PolynomialRing::new(Rationals, "y", &mut ctx).unwrap();

    let zero_x = ring.zero(&mut ctx).unwrap();
    let x_plus_1 = parse_poly(&ring, "x + 1", &mut ctx);
    let x_minus_1 = parse_poly(&ring, "x - 1", &mut ctx);

    // 1. Zero denominator and zero extra condition in `from_polynomials`.
    for (label, num, den, conds) in [
        ("nonzero-over-zero", &x_plus_1, &zero_x, &[][..]),
        ("zero-over-zero", &zero_x, &zero_x, &[][..]),
        (
            "zero-extra-condition",
            &x_plus_1,
            &x_minus_1,
            std::slice::from_ref(&zero_x),
        ),
    ] {
        let err = RationalFunction::from_polynomials(&ring, num, den, conds, &mut ctx).unwrap_err();
        assert_eq!(
            err.kind(),
            ErrorKind::Fault(FaultKind::DivisionByZero),
            "{label}: expected DivisionByZero"
        );
        assert_eq!(ctx.retained(), Storage::ZERO, "{label}: retained");
    }

    // 2. Algebraically zero denominators in `from_term`.
    let algebraic_zero_cases = [
        "1 / ((x + 1)^2 - x^2 - 2*x - 1)",
        "1 / (x*(x - 1) - x^2 + x)",
        "((x + 1)^2 - x^2 - 2*x - 1)^(-2)",
        "((x^2 - 1)/(x - 1) - (x + 1))^(-1)",
    ];
    for src in algebraic_zero_cases {
        let term = parse(src, &mut ctx).unwrap();
        let err = RationalFunction::from_term(&ring, &term, &mut ctx).unwrap_err();
        assert_eq!(
            err.kind(),
            ErrorKind::Fault(FaultKind::DivisionByZero),
            "algebraic zero denominator must return DivisionByZero: {src}"
        );
        assert_eq!(ctx.retained(), Storage::ZERO, "{src}: retained");
    }

    // 3. Foreign symbols (`UnknownSymbol`).
    for src in ["y", "1/y", "0*(1/y)", "(x + 1)/(y - 1)"] {
        let term = parse(src, &mut ctx).unwrap();
        let err = RationalFunction::from_term(&ring, &term, &mut ctx).unwrap_err();
        assert_eq!(
            err.kind(),
            ErrorKind::Fault(FaultKind::UnknownSymbol),
            "foreign symbol must return UnknownSymbol: {src}"
        );
        assert_eq!(ctx.retained(), Storage::ZERO, "{src}: retained");
    }

    // 4. Non-polynomial terms (`NotPolynomial`): calls, constants, conditions.
    for src in ["sin(x)", "pi"] {
        let term = parse(src, &mut ctx).unwrap();
        let err = RationalFunction::from_term(&ring, &term, &mut ctx).unwrap_err();
        assert_eq!(
            err.kind(),
            ErrorKind::Fault(FaultKind::NotPolynomial),
            "non-polynomial term must return NotPolynomial: {src}"
        );
        assert_eq!(ctx.retained(), Storage::ZERO, "{src}: retained");
    }
    let cond_term = parse_condition("x > 0", &mut ctx).unwrap();
    let cond_err = RationalFunction::from_term(&ring, &cond_term, &mut ctx).unwrap_err();
    assert_eq!(
        cond_err.kind(),
        ErrorKind::Fault(FaultKind::NotPolynomial),
        "condition term `x > 0` must return NotPolynomial"
    );
    assert_eq!(ctx.retained(), Storage::ZERO);

    // 5. Foreign symbols checked symmetrically against a `"y"` ring, plus
    //    `Depth` and `Exponent` resource-limit boundaries in `from_term`.
    //    (`Polynomial<Rationals>` intentionally omits its parent variable, so
    //    variable identity is enforced at the `Term` boundary via
    //    `UnknownSymbol`.)
    for src in ["x", "1/(x - 1)", "(y + 1)/(x - 1)"] {
        let term = parse(src, &mut ctx).unwrap();
        let err = RationalFunction::from_term(&ring_y, &term, &mut ctx).unwrap_err();
        assert_eq!(
            err.kind(),
            ErrorKind::Fault(FaultKind::UnknownSymbol),
            "ring y must reject symbol x with UnknownSymbol: {src}"
        );
        assert_eq!(ctx.retained(), Storage::ZERO, "ring y {src}: retained");
    }

    // Tight `max_depth` limit rejects deeper terms with `ResourceLimit(Depth)`.
    {
        let deep_term = parse("1/(1 + 1/(1 + 1/(1 + x)))", &mut ctx).unwrap();
        let depth = deep_term.depth();
        assert!(depth > 1);
        let mut depth_ctx =
            Context::new(Limits::new().with_max_depth(depth - 1), CancelFlag::new());
        let err = RationalFunction::from_term(&ring, &deep_term, &mut depth_ctx).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::ResourceLimit);
        assert_eq!(
            err.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::Depth)
        );
        assert_eq!(depth_ctx.retained(), Storage::ZERO);
    }

    // Tight `max_exponent` limit rejects negative powers cleanly.
    {
        let mut wide_ctx =
            Context::new(Limits::new().with_max_exponent(u64::MAX), CancelFlag::new());
        let x_term = Term::symbol("x", &mut wide_ctx).unwrap();
        let big_neg = x_term.power(-5_000, &mut wide_ctx).unwrap();
        let mut exp_ctx = Context::new(Limits::new().with_max_exponent(100), CancelFlag::new());
        let err = RationalFunction::from_term(&ring, &big_neg, &mut exp_ctx).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::ResourceLimit);
        assert_eq!(
            err.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::Exponent)
        );
        assert_eq!(exp_ctx.retained(), Storage::ZERO);
    }

    // 6. Tight `max_work` budget returning `ResourceLimit(Work)` with
    //    `Storage::ZERO` retained (both `from_term` and `partial_fractions`).
    let work_src = "((1)/(x - 1) + (2)/(x - 1)^2 + (x + 1)/(x^2 + 1) + (x - 1)/(x^3 + x + 1))*(x - 11)/(x - 11)";
    let mut probe = roomy_context();
    let probe_ring = PolynomialRing::new(Rationals, "x", &mut probe).unwrap();
    let probe_term = parse(work_src, &mut probe).unwrap();
    let before_from_term = probe.work_used();
    let probe_rf = RationalFunction::from_term(&probe_ring, &probe_term, &mut probe).unwrap();
    let from_term_work = probe.work_used() - before_from_term;
    assert!(from_term_work > 10);

    let before_pf = probe.work_used();
    let _ = expect_partial_fractions(&probe_rf, &mut probe, "work-probe");
    let pf_work = probe.work_used() - before_pf;
    assert!(pf_work > 10);

    for cap in [10_u64, from_term_work - 1] {
        let mut bounded = Context::new(
            Limits::new().with_max_work(before_from_term + cap),
            CancelFlag::new(),
        );
        let b_ring = PolynomialRing::new(Rationals, "x", &mut bounded).unwrap();
        let b_term = parse(work_src, &mut bounded).unwrap();
        let err = RationalFunction::from_term(&b_ring, &b_term, &mut bounded).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::ResourceLimit);
        assert_eq!(
            err.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::Work)
        );
        assert_eq!(bounded.retained(), Storage::ZERO);
    }

    for cap in [10_u64, pf_work - 1] {
        let mut bounded = Context::new(Limits::new().with_max_work(cap), CancelFlag::new());
        let err = partial_fractions(&probe_rf, &mut bounded).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::ResourceLimit);
        assert_eq!(
            err.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::Work)
        );
        assert_eq!(bounded.retained(), Storage::ZERO);
    }
}

#[test]
fn partial_fractions_fixture_matches_all_64_cases() {
    // 1. Strict TSV parser validation tests.
    let sample_row = "(((-4/3)*x^0)+(-1/3)/(x-1)^1)*(x-11)/(x-11)\t(-4/3)*x^0\tx-1|1|-1/3";
    for (bad, expected_err) in [
        (format!("{sample_row}\n"), "line 1: expected the header row"),
        (
            format!("# {PARTIAL_FRACTIONS_HEADER}\n{sample_row}\n"),
            "line 1: expected the header row",
        ),
        (
            format!("{PARTIAL_FRACTIONS_HEADER}\n# comment\n{sample_row}\n"),
            "line 2: empty or comment line",
        ),
        (
            format!("{PARTIAL_FRACTIONS_HEADER}\n{sample_row}\n\n"),
            "line 3: empty or comment line",
        ),
        (
            format!("{PARTIAL_FRACTIONS_HEADER}\n1/(x-1)\t0\n"),
            "line 2: 2 columns instead of 3",
        ),
        (
            format!("{PARTIAL_FRACTIONS_HEADER}\n1/(x-1)\t0\tx-1|1|1\textra\n"),
            "line 2: 4 columns instead of 3",
        ),
    ] {
        assert_eq!(
            parse_partial_fractions_rows(&bad),
            Err(expected_err.to_owned())
        );
    }

    // 2. Verify all 64 rows of `tests/fixtures/partial_fractions.tsv`.
    let text = include_str!("fixtures/partial_fractions.tsv");
    let rows = parse_partial_fractions_rows(text).unwrap();
    assert_eq!(rows.len(), 64, "expected exactly 64 fixture rows");

    let mut ctx = roomy_context();
    let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();

    for (row_idx, [source_src, poly_src, terms_src]) in rows.into_iter().enumerate() {
        let label = format!("row {}", row_idx + 1);
        let term = parse(source_src, &mut ctx)
            .unwrap_or_else(|err| panic!("{label}: parse source failed: {err}"));
        let rf = RationalFunction::from_term(&ring, &term, &mut ctx)
            .unwrap_or_else(|err| panic!("{label}: from_term failed: {err}"));

        assert!(
            has_condition_vanishing_at(&ring, rf.conditions(), 11, &mut ctx),
            "{label}: RationalFunction must retain removable hole at x = 11"
        );

        let pf = expect_partial_fractions(&rf, &mut ctx, &label);
        assert_canonical_pf_invariants(&pf, &mut ctx, &label);

        let expected_poly = parse_poly(&ring, poly_src, &mut ctx);
        assert_poly_eq(pf.polynomial(), &expected_poly, &format!("{label}: poly"));

        let mut expected_terms: Vec<(Polynomial<Rationals>, u64, Polynomial<Rationals>)> =
            Vec::new();
        if !terms_src.is_empty() && terms_src != "-" {
            for (item_idx, item) in terms_src.split(';').enumerate() {
                let parts: Vec<&str> = item.split('|').collect();
                assert_eq!(
                    parts.len(),
                    3,
                    "{label}: term entry {item_idx} must have 3 fields"
                );
                let base = parse_poly(&ring, parts[0], &mut ctx);
                let power = parts[1].parse::<u64>().unwrap_or_else(|err| {
                    panic!("{label}: term entry {item_idx} bad power: {err}")
                });
                let num = parse_poly(&ring, parts[2], &mut ctx);
                expected_terms.push((base, power, num));
            }
        }

        assert_eq!(
            pf.terms().len(),
            expected_terms.len(),
            "{label}: term count"
        );
        for (t_idx, (got, (exp_base, exp_pow, exp_num))) in
            pf.terms().iter().zip(expected_terms.iter()).enumerate()
        {
            assert_eq!(got.power(), *exp_pow, "{label}: term {t_idx} power");
            assert_poly_eq(
                got.denominator_base(),
                exp_base,
                &format!("{label}: term {t_idx} denominator_base"),
            );
            assert_poly_eq(
                got.numerator(),
                exp_num,
                &format!("{label}: term {t_idx} numerator"),
            );
        }

        let recomposed = pf.recompose(&mut ctx).unwrap();
        assert_rational_eq(&recomposed, &rf, &format!("{label}: recompose"));
        assert!(
            has_condition_vanishing_at(&ring, pf.conditions(), 11, &mut ctx),
            "{label}: PartialFractions must retain removable hole at x = 11"
        );
        assert_eq!(ctx.retained(), Storage::ZERO, "{label}: retained");

        if row_idx < 12 {
            let _ = assert_rational_display_boundary(&rf, &label);
            let _ = assert_pf_display_boundary(&pf, &label);
        }
    }
}

#[test]
fn apart_command_preserves_limits_and_holes_without_leak() {
    let cases = [
        ("(x + 1)/(x - 1)", 1_usize, 1_usize, "-1 + x != 0"),
        (
            "(2*x^3 + x + 1)/((x - 1)^2*(x^2 + 1))",
            3_usize,
            2_usize,
            "and(-1 + x != 0, 1 + x^2 != 0)",
        ),
        (
            "((x + 1)/(x - 1))*(x - 11)/(x - 11)",
            1_usize,
            2_usize,
            "and(-11 + x != 0, -1 + x != 0)",
        ),
    ];

    for &(input, expected_terms, expected_conds, expected_cond_col) in &cases {
        let request = Request::new("apart", "x", input);
        let mut ctx = default_context();
        let outcome = execute(&request, &mut ctx);
        let exec_work = ctx.work_used();
        assert_eq!(ctx.retained(), Storage::ZERO);

        let Ok(Settled::Value(Answer::PartialFractions(pf))) = outcome.result() else {
            panic!("expected Answer::PartialFractions");
        };
        assert_eq!(pf.terms().len(), expected_terms);
        assert_eq!(pf.conditions().len(), expected_conds);

        let line_bytes = serialize(&outcome, &mut ctx).unwrap();
        let total_work = ctx.work_used();
        let output_bytes = ctx.output_used();
        assert_eq!(output_bytes, line_bytes.len() as u64);
        assert_eq!(ctx.retained(), Storage::ZERO);

        let line_str = std::str::from_utf8(&line_bytes).expect("utf-8 answer line");
        let cols: Vec<&str> = line_str
            .strip_suffix('\n')
            .expect("trailing newline")
            .split('\t')
            .collect();
        assert_eq!(cols.len(), 8);
        assert!(cols[0] == "answer", "apart tag mismatch");
        assert!(cols[4] == "partial-fractions", "apart kind mismatch");
        assert!(
            cols[6] == expected_cond_col,
            "apart condition column mismatch"
        );
        assert!(cols[7] == "-", "apart assumptions mismatch");

        // Exact work and output limits succeed; 1 below fails cleanly with Storage::ZERO.
        let mut exact_ctx = Context::new(
            Limits::new()
                .with_max_work(total_work)
                .with_max_output_bytes(output_bytes),
            CancelFlag::new(),
        );
        let exact_out = execute(&request, &mut exact_ctx);
        let exact_bytes = serialize(&exact_out, &mut exact_ctx).unwrap();
        assert!(exact_bytes == line_bytes, "exact-limit line mismatch");
        assert_eq!(exact_ctx.retained(), Storage::ZERO);

        let mut short_work_ctx = Context::new(
            Limits::new().with_max_work(exec_work - 1),
            CancelFlag::new(),
        );
        let short_out = execute(&request, &mut short_work_ctx);
        let err = short_out.result().as_ref().unwrap_err();
        assert_eq!(err.kind(), ErrorKind::ResourceLimit);
        assert_eq!(
            err.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::Work)
        );
        assert_eq!(short_work_ctx.output_used(), 0);
        assert_eq!(short_work_ctx.retained(), Storage::ZERO);

        let mut short_out_ctx = Context::new(
            Limits::new().with_max_output_bytes(output_bytes - 1),
            CancelFlag::new(),
        );
        let err = serialize(&outcome, &mut short_out_ctx).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::ResourceLimit);
        assert_eq!(
            err.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::OutputBytes)
        );
        assert_eq!(short_out_ctx.retained(), Storage::ZERO);

        // Pre-cancelled flag stops cleanly with Cancelled and zero retained storage.
        let flag = CancelFlag::new();
        flag.cancel();
        let mut cancel_ctx = Context::new(Limits::new(), flag);
        let cancel_out = execute(&request, &mut cancel_ctx);
        let err = cancel_out.result().as_ref().unwrap_err();
        assert_eq!(err.kind(), ErrorKind::Cancelled);
        assert_eq!(cancel_ctx.work_used(), 0);
        assert_eq!(cancel_ctx.output_used(), 0);
        assert_eq!(cancel_ctx.retained(), Storage::ZERO);
    }
}

const CALCULUS_RATIONAL_SHA256: &str =
    "7355e65c305289f9d7710c0d01f62b6c36aab8e9fbcabd06fed15b9d5efed6ed";
const CALCULUS_RATIONAL_COMMENT: &str = "# Exact calculus oracle; seed=212145152; cases=320";

#[derive(Clone, Copy)]
struct FixedClock(u64);

impl Clock for FixedClock {
    fn now(&mut self) -> u64 {
        self.0
    }

    fn fork(&self) -> Box<dyn Clock> {
        Box::new(FixedClock(self.0))
    }
}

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

fn observed_context(limits: Limits, probe: &CountingProbe) -> Context {
    Context::with_observers(limits, Box::new(FixedClock(0)), Box::new(probe.clone()))
}

/// Pure-Rust FIPS 180-4 SHA-256 hex digest helper for fixture verification.
fn sha256_hex(data: &[u8]) -> String {
    const K: [u32; 64] = [
        0x428a_2f98,
        0x7137_4491,
        0xb5c0_fbcf,
        0xe9b5_dba5,
        0x3956_c25b,
        0x59f1_11f1,
        0x923f_82a4,
        0xab1c_5ed5,
        0xd807_aa98,
        0x1283_5b01,
        0x2431_85be,
        0x550c_7dc3,
        0x72be_5d74,
        0x80de_b1fe,
        0x9bdc_06a7,
        0xc19b_f174,
        0xe49b_69c1,
        0xefbe_4786,
        0x0fc1_9dc6,
        0x240c_a1cc,
        0x2de9_2c6f,
        0x4a74_84aa,
        0x5cb0_a9dc,
        0x76f9_88da,
        0x983e_5152,
        0xa831_c66d,
        0xb003_27c8,
        0xbf59_7fc7,
        0xc6e0_0bf3,
        0xd5a7_9147,
        0x06ca_6351,
        0x1429_2967,
        0x27b7_0a85,
        0x2e1b_2138,
        0x4d2c_6dfc,
        0x5338_0d13,
        0x650a_7354,
        0x766a_0abb,
        0x81c2_c92e,
        0x9272_2c85,
        0xa2bf_e8a1,
        0xa81a_664b,
        0xc24b_8b70,
        0xc76c_51a3,
        0xd192_e819,
        0xd699_0624,
        0xf40e_3585,
        0x106a_a070,
        0x19a4_c116,
        0x1e37_6c08,
        0x2748_774c,
        0x34b0_bcb5,
        0x391c_0cb3,
        0x4ed8_aa4a,
        0x5b9c_ca4f,
        0x682e_6ff3,
        0x748f_82ee,
        0x78a5_636f,
        0x84c8_7814,
        0x8cc7_0208,
        0x90be_fffa,
        0xa450_6ceb,
        0xbef9_a3f7,
        0xc671_78f2,
    ];

    let mut h: [u32; 8] = [
        0x6a09_e667,
        0xbb67_ae85,
        0x3c6e_f372,
        0xa54f_f53a,
        0x510e_527f,
        0x9b05_688c,
        0x1f83_d9ab,
        0x5be0_cd19,
    ];

    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut padded = Vec::with_capacity(data.len() + 72);
    padded.extend_from_slice(data);
    padded.push(0x80);
    while padded.len() % 64 != 56 {
        padded.push(0);
    }
    padded.extend_from_slice(&bit_len.to_be_bytes());

    for chunk in padded.as_chunks::<64>().0 {
        let mut w = [0_u32; 64];
        for (idx, word) in chunk.as_chunks::<4>().0.iter().enumerate() {
            w[idx] = u32::from_be_bytes(*word);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }

        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);

            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
        }

        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }

    let mut out = String::with_capacity(64);
    for word in h {
        use std::fmt::Write as _;
        let _ = write!(&mut out, "{word:08x}");
    }
    out
}

fn parse_signed_decimal(text: &str, ctx: &mut Context) -> Rational {
    if let Some(rest) = text.strip_prefix('-') {
        let pos = Rational::parse_decimal(rest, ctx).unwrap();
        pos.negate(ctx).unwrap()
    } else {
        Rational::parse_decimal(text, ctx).unwrap()
    }
}

fn parse_rational_str(text: &str, ctx: &mut Context) -> Rational {
    if let Some((num_s, den_s)) = text.split_once('/') {
        let num = parse_signed_decimal(num_s, ctx);
        let den = parse_signed_decimal(den_s, ctx);
        num.divide(&den, ctx).unwrap()
    } else {
        parse_signed_decimal(text, ctx)
    }
}

fn parse_calculus_rational_rows(text: &str) -> Result<Vec<[&str; 4]>, String> {
    let mut lines = text.lines().enumerate();
    let Some((_, first)) = lines.next() else {
        return Err("line 1: expected the leading comment line".to_owned());
    };
    if first != CALCULUS_RATIONAL_COMMENT {
        return Err("line 1: expected the leading comment line".to_owned());
    }
    let mut rows = Vec::new();
    for (idx, line) in lines {
        let line_no = idx + 1;
        if line.is_empty() || line.starts_with('#') {
            return Err(format!("line {line_no}: empty or comment line"));
        }
        let fields: Vec<&str> = line.split('\t').collect();
        let row = <[&str; 4]>::try_from(fields.as_slice())
            .map_err(|_| format!("line {line_no}: {} columns instead of 4", fields.len()))?;
        rows.push(row);
    }
    Ok(rows)
}

#[test]
fn rational_function_derivative_and_evaluate_preserve_domain_and_holes() {
    let mut ctx = roomy_context();
    let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();

    // 1. Positive derivative cases: zero, constants, polynomials, rational
    //    quotients with GCD cancellation.
    let deriv_cases: &[(&str, &str, &str, &str)] = &[
        ("zero", "0", "0", "1"),
        ("const-pos", "5", "0", "1"),
        ("const-neg-rat", "-7/3", "0", "1"),
        ("poly", "x^3 - 2*x + 1/2", "3*x^2 - 2", "1"),
        (
            "quotient-gcd",
            "(x^2 + 1)/(x - 1)",
            "x^2 - 2*x - 1",
            "(x - 1)^2",
        ),
        ("partial-cancel", "((x + 1)^2)/(x^2 - 1)", "-2", "(x - 1)^2"),
    ];
    for &(label, src, exp_num_s, exp_den_s) in deriv_cases {
        let rf = parse_rational(&ring, src, &mut ctx);
        let deriv = rf.derivative(&mut ctx).unwrap();
        let exp_num = parse_poly(&ring, exp_num_s, &mut ctx);
        let exp_den = parse_poly(&ring, exp_den_s, &mut ctx);
        assert_poly_eq(deriv.numerator(), &exp_num, &format!("{label}: num"));
        assert_poly_eq(deriv.denominator(), &exp_den, &format!("{label}: den"));
        assert_conditions_eq(
            deriv.conditions(),
            rf.conditions(),
            &format!("{label}: inherited conditions"),
        );
        assert_eq!(ctx.retained(), Storage::ZERO, "{label}: retained");
    }

    // 2. Removable hole preservation: `(x^2 - 1)/(x - 1)` -> derivative `1`
    //    with condition `x - 1 != 0`; `evaluate(1)` -> `OutsideDomain`,
    //    `evaluate(2)` -> `1`.
    let hole_rf = parse_rational(&ring, "(x^2 - 1)/(x - 1)", &mut ctx);
    let hole_deriv = hole_rf.derivative(&mut ctx).unwrap();
    let one_poly = parse_poly(&ring, "1", &mut ctx);
    let x_minus_1 = parse_poly(&ring, "x - 1", &mut ctx);
    assert_poly_eq(hole_deriv.numerator(), &one_poly, "hole deriv num");
    assert_poly_eq(hole_deriv.denominator(), &one_poly, "hole deriv den");
    assert_conditions_eq(
        hole_deriv.conditions(),
        std::slice::from_ref(&x_minus_1),
        "hole deriv cond",
    );

    let err_hole = hole_deriv
        .evaluate(&Rational::from(1_i64), &mut ctx)
        .unwrap_err();
    assert_eq!(err_hole.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
    assert_eq!(ctx.retained(), Storage::ZERO);

    let val_hole_2 = hole_deriv
        .evaluate(&Rational::from(2_i64), &mut ctx)
        .unwrap();
    assert_eq!(val_hole_2, Rational::from(1_i64));
    assert_eq!(ctx.retained(), Storage::ZERO);

    // 3. Pole preservation: `1/(x - 2)` -> derivative `-1/(x - 2)^2` with
    //    condition `x - 2 != 0`; `evaluate(2)` -> `OutsideDomain`,
    //    `evaluate(0)` -> `-1/4`.
    let pole_rf = parse_rational(&ring, "1/(x - 2)", &mut ctx);
    let pole_deriv = pole_rf.derivative(&mut ctx).unwrap();
    let neg_one_poly = parse_poly(&ring, "-1", &mut ctx);
    let x_minus_2_sq = parse_poly(&ring, "(x - 2)^2", &mut ctx);
    let x_minus_2 = parse_poly(&ring, "x - 2", &mut ctx);
    assert_poly_eq(pole_deriv.numerator(), &neg_one_poly, "pole deriv num");
    assert_poly_eq(pole_deriv.denominator(), &x_minus_2_sq, "pole deriv den");
    assert_conditions_eq(
        pole_deriv.conditions(),
        std::slice::from_ref(&x_minus_2),
        "pole deriv cond",
    );

    let err_pole = pole_deriv
        .evaluate(&Rational::from(2_i64), &mut ctx)
        .unwrap_err();
    assert_eq!(err_pole.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
    assert_eq!(ctx.retained(), Storage::ZERO);

    let val_pole_0 = pole_deriv
        .evaluate(&Rational::from(0_i64), &mut ctx)
        .unwrap();
    assert_eq!(val_pole_0, rat(-1, 4, &mut ctx));
    assert_eq!(ctx.retained(), Storage::ZERO);

    // 4. `point` exceeding `max_integer_bits` fails with
    //    `ResourceLimit(IntegerBits)` and `Storage::ZERO` retained.
    let big_point = Rational::from(2_i64).power(200, &mut ctx).unwrap();
    let mut bit_ctx = Context::new(Limits::new().with_max_integer_bits(64), CancelFlag::new());
    let err_bits = pole_deriv.evaluate(&big_point, &mut bit_ctx).unwrap_err();
    assert_eq!(err_bits.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        err_bits.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::IntegerBits)
    );
    assert_eq!(bit_ctx.retained(), Storage::ZERO);

    // 5. Exact `max_work` / `max_work - 1` and `1..=K` cancellation rollback
    //    for both `derivative` and `evaluate`.
    let target_rf = parse_rational(&ring, "((x^2 + 3)/(x - 2))*(x - 5)/(x - 5)", &mut ctx);
    let eval_pt = rat(7, 3, &mut ctx);

    // `derivative` limits and cancellation
    {
        let baseline_probe = CountingProbe::never();
        let mut baseline_ctx = observed_context(Limits::new(), &baseline_probe);
        let baseline = target_rf.derivative(&mut baseline_ctx).unwrap();
        let exact_work = baseline_ctx.work_used();
        let total_polls = baseline_probe.polls();
        assert!(exact_work > 0);
        assert!(total_polls > 0);
        assert_eq!(baseline_ctx.retained(), Storage::ZERO);

        let mut ok_ctx = Context::new(Limits::new().with_max_work(exact_work), CancelFlag::new());
        let ok_res = target_rf.derivative(&mut ok_ctx).unwrap();
        assert_rational_eq(&ok_res, &baseline, "derivative exact work");
        assert_eq!(ok_ctx.retained(), Storage::ZERO);

        let mut short_ctx = Context::new(
            Limits::new().with_max_work(exact_work - 1),
            CancelFlag::new(),
        );
        let err = target_rf.derivative(&mut short_ctx).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::ResourceLimit);
        assert_eq!(
            err.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::Work)
        );
        assert_eq!(short_ctx.retained(), Storage::ZERO);

        for k in 1..=total_polls {
            let probe = CountingProbe::after(k - 1);
            let mut cancel_ctx = observed_context(Limits::new(), &probe);
            let err = target_rf.derivative(&mut cancel_ctx).unwrap_err();
            assert_eq!(
                err.kind(),
                ErrorKind::Cancelled,
                "derivative expected Cancelled at poll={k}"
            );
            assert_eq!(probe.polls(), k);
            assert_eq!(cancel_ctx.retained(), Storage::ZERO);
        }

        let pass_probe = CountingProbe::after(total_polls);
        let mut pass_ctx = observed_context(Limits::new(), &pass_probe);
        let pass_res = target_rf.derivative(&mut pass_ctx).unwrap();
        assert_rational_eq(&pass_res, &baseline, "derivative exact polls");
        assert_eq!(pass_probe.polls(), total_polls);
        assert_eq!(pass_ctx.retained(), Storage::ZERO);
    }

    // `evaluate` limits and cancellation
    {
        let deriv = target_rf.derivative(&mut ctx).unwrap();
        let baseline_probe = CountingProbe::never();
        let mut baseline_ctx = observed_context(Limits::new(), &baseline_probe);
        let baseline = deriv.evaluate(&eval_pt, &mut baseline_ctx).unwrap();
        let exact_work = baseline_ctx.work_used();
        let total_polls = baseline_probe.polls();
        assert!(exact_work > 0);
        assert!(total_polls > 0);
        assert_eq!(baseline_ctx.retained(), Storage::ZERO);

        let mut ok_ctx = Context::new(Limits::new().with_max_work(exact_work), CancelFlag::new());
        let ok_res = deriv.evaluate(&eval_pt, &mut ok_ctx).unwrap();
        assert_eq!(ok_res, baseline);
        assert_eq!(ok_ctx.retained(), Storage::ZERO);

        let mut short_ctx = Context::new(
            Limits::new().with_max_work(exact_work - 1),
            CancelFlag::new(),
        );
        let err = deriv.evaluate(&eval_pt, &mut short_ctx).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::ResourceLimit);
        assert_eq!(
            err.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::Work)
        );
        assert_eq!(short_ctx.retained(), Storage::ZERO);

        for k in 1..=total_polls {
            let probe = CountingProbe::after(k - 1);
            let mut cancel_ctx = observed_context(Limits::new(), &probe);
            let err = deriv.evaluate(&eval_pt, &mut cancel_ctx).unwrap_err();
            assert_eq!(
                err.kind(),
                ErrorKind::Cancelled,
                "evaluate expected Cancelled at poll={k}"
            );
            assert_eq!(probe.polls(), k);
            assert_eq!(cancel_ctx.retained(), Storage::ZERO);
        }

        let pass_probe = CountingProbe::after(total_polls);
        let mut pass_ctx = observed_context(Limits::new(), &pass_probe);
        let pass_res = deriv.evaluate(&eval_pt, &mut pass_ctx).unwrap();
        assert_eq!(pass_res, baseline);
        assert_eq!(pass_probe.polls(), total_polls);
        assert_eq!(pass_ctx.retained(), Storage::ZERO);
    }
}

#[test]
fn calculus_rational_tsv_320_rows_match_derivative_and_evaluate() {
    // 1. Strict parser negative checks.
    let sample_row = "((0)*(x-(3/2)))/(x-(3/2))\t0\t3/2\toutside";
    for (bad, expected_err) in [
        (
            format!("{sample_row}\n"),
            "line 1: expected the leading comment line",
        ),
        (
            format!("{CALCULUS_RATIONAL_COMMENT}\n# second comment\n{sample_row}\n"),
            "line 2: empty or comment line",
        ),
        (
            format!("{CALCULUS_RATIONAL_COMMENT}\n{sample_row}\n\n"),
            "line 3: empty or comment line",
        ),
        (
            format!("{CALCULUS_RATIONAL_COMMENT}\n0\t0\t0\n"),
            "line 2: 3 columns instead of 4",
        ),
    ] {
        assert_eq!(
            parse_calculus_rational_rows(&bad),
            Err(expected_err.to_owned())
        );
    }

    // 2. Verify exact SHA-256 and replay all 320 rows.
    let raw_bytes = include_bytes!("fixtures/calculus_rational.tsv");
    assert_eq!(
        sha256_hex(raw_bytes),
        CALCULUS_RATIONAL_SHA256,
        "tests/fixtures/calculus_rational.tsv SHA-256 mismatch"
    );
    let text = std::str::from_utf8(raw_bytes).expect("calculus_rational.tsv must be UTF-8");
    let rows = parse_calculus_rational_rows(text).unwrap();
    assert_eq!(rows.len(), 320, "expected exactly 320 data rows");

    let mut ctx = roomy_context();
    let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();

    let mut outside_count = 0_usize;
    let mut value_count = 0_usize;

    for (idx, [source_src, expected_deriv_src, point_src, expected_val_src]) in
        rows.into_iter().enumerate()
    {
        let label = format!("calculus_rational row {}", idx + 1);
        let rf = parse_rational(&ring, source_src, &mut ctx);
        let deriv = rf
            .derivative(&mut ctx)
            .unwrap_or_else(|err| panic!("{label}: derivative failed: {err}"));

        let expected_rf = parse_rational(&ring, expected_deriv_src, &mut ctx);
        assert_poly_eq(
            deriv.numerator(),
            expected_rf.numerator(),
            &format!("{label}: deriv num"),
        );
        assert_poly_eq(
            deriv.denominator(),
            expected_rf.denominator(),
            &format!("{label}: deriv den"),
        );
        assert_conditions_eq(
            deriv.conditions(),
            rf.conditions(),
            &format!("{label}: deriv conditions"),
        );

        let point = parse_rational_str(point_src, &mut ctx);
        if expected_val_src == "outside" {
            let err = deriv.evaluate(&point, &mut ctx).unwrap_err();
            assert_eq!(
                err.kind(),
                ErrorKind::Fault(FaultKind::OutsideDomain),
                "{label}: expected OutsideDomain at `{point_src}`"
            );
            outside_count += 1;
        } else {
            let expected_val = parse_rational_str(expected_val_src, &mut ctx);
            let actual_val = deriv
                .evaluate(&point, &mut ctx)
                .unwrap_or_else(|err| panic!("{label}: evaluate failed at `{point_src}`: {err}"));
            assert_eq!(
                actual_val, expected_val,
                "{label}: evaluate mismatch at `{point_src}`"
            );
            value_count += 1;
        }
        assert_eq!(ctx.retained(), Storage::ZERO, "{label}: retained");
    }

    assert_eq!(outside_count, 176, "expected 176 outside rows");
    assert_eq!(value_count, 144, "expected 144 exact value rows");
    assert_eq!(outside_count + value_count, 320);
}

#[test]
fn deep_rational_differentiation_passes_on_a_2_mib_stack() {
    let handle = std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            let layers = 210_u64;
            let mut ctx = Context::new(
                Limits::new()
                    .with_max_depth(2 * layers + 32)
                    .with_max_work(50_000_000)
                    .with_max_nodes(1_000_000)
                    .with_max_storage_bytes(64 * 1024 * 1024),
                CancelFlag::new(),
            );
            let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();
            let x = Term::symbol("x", &mut ctx).unwrap();
            let one = Term::number(Rational::from(1_i64), &mut ctx).unwrap();
            let mut nested = x;
            for _ in 0..layers {
                let inv = nested.power(-1, &mut ctx).unwrap();
                nested = Term::sum(&[one.clone(), inv], &mut ctx).unwrap();
            }
            assert!(
                nested.depth() > 400,
                "deep rational term must exceed 400 levels (depth={})",
                nested.depth()
            );

            let rf = RationalFunction::from_term(&ring, &nested, &mut ctx).unwrap();
            let deriv = rf.derivative(&mut ctx).unwrap();
            assert!(!deriv.numerator().is_zero());
            assert_eq!(deriv.denominator().degree(), Some(2));

            let pt = Rational::from(2_i64);
            let val = deriv.evaluate(&pt, &mut ctx).unwrap();
            assert!(!val.is_zero());
            assert_eq!(ctx.retained(), Storage::ZERO);
        })
        .expect("spawn 2 MiB stack thread");
    handle
        .join()
        .expect("deep rational differentiation thread panicked");
}

#[test]
fn rational_functions_tsv_576_rows_match_at_evaluation_columns() {
    const HEADER: &str =
        "source\tnumerator\tmonic denominator\tpoint\texact result or OutsideDomain";
    const DATA_SHA256: &str = "6fd16068a1cef49619334362c1aaf6a4035d4e02aae9a255abf6126de963440f";

    let raw = include_str!("fixtures/rational_functions.tsv");
    let first_nl = raw
        .find('\n')
        .expect("rational_functions.tsv header newline");
    assert_eq!(
        &raw[..first_nl],
        HEADER,
        "rational_functions.tsv neutral header"
    );
    let data_bytes = &raw.as_bytes()[first_nl + 1..];
    assert_eq!(
        sha256_hex(data_bytes),
        DATA_SHA256,
        "rational_functions.tsv data rows must stay byte-identical to source"
    );

    let porting = include_str!("../PORTING.md");
    assert!(porting.contains("tests/fixtures/rational_functions.tsv"));
    assert!(porting.contains(DATA_SHA256));
    let readme = include_str!("fixtures/README.md");
    assert!(readme.contains("rational_functions.tsv"));
    assert!(readme.contains(DATA_SHA256));

    let mut ctx = roomy_context();
    let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();

    // Explicit domain-first `OutsideDomain` vs strict `DivisionByZero` check.
    for (src, pt) in [
        ("(x^2 - 1)/(x - 1)", "1"),
        ("0*(1/x)", "0"),
        ("(1/x)^0", "0"),
    ] {
        let rf = parse_rational(&ring, src, &mut ctx);
        let q = parse_rational_str(pt, &mut ctx);
        let err = rf.evaluate(&q, &mut ctx).unwrap_err();
        assert_eq!(
            err.kind(),
            ErrorKind::Fault(FaultKind::OutsideDomain),
            "expected OutsideDomain for {src} at {pt}"
        );
    }
    let err_div0 = parse("1/0", &mut ctx).unwrap_err();
    assert_eq!(err_div0.kind(), ErrorKind::Fault(FaultKind::DivisionByZero));

    // Verify all 576 evaluation rows (cols 0, 3, 4); cols 1-2 cancellation are deferred to 0.4.
    let mut row_count = 0_usize;
    let mut numeric_count = 0_usize;
    let mut outside_count = 0_usize;
    for (idx, line) in raw[first_nl + 1..].lines().enumerate() {
        let line_no = idx + 2;
        assert!(
            !line.is_empty() && !line.starts_with('#'),
            "rational_functions.tsv line {line_no}: empty or comment line"
        );
        let cols: Vec<&str> = line.split('\t').collect();
        assert_eq!(
            cols.len(),
            5,
            "rational_functions.tsv line {line_no}: expected 5 cols"
        );
        let rf = parse_rational(&ring, cols[0], &mut ctx);
        let point = parse_rational_str(cols[3], &mut ctx);
        if cols[4] == "OutsideDomain" {
            let err = rf.evaluate(&point, &mut ctx).unwrap_err();
            assert_eq!(
                err.kind(),
                ErrorKind::Fault(FaultKind::OutsideDomain),
                "rational_functions.tsv line {line_no}: expected OutsideDomain"
            );
            outside_count += 1;
        } else {
            let expected = parse_rational_str(cols[4], &mut ctx);
            let actual = rf
                .evaluate(&point, &mut ctx)
                .unwrap_or_else(|e| panic!("rational_functions.tsv line {line_no}: {e}"));
            assert_eq!(
                actual, expected,
                "rational_functions.tsv line {line_no}: value mismatch"
            );
            numeric_count += 1;
        }
        row_count += 1;
    }
    assert_eq!(row_count, 576);
    assert_eq!(numeric_count, 336);
    assert_eq!(outside_count, 240);
    assert_eq!(ctx.retained(), Storage::ZERO);
}

#[test]
fn deep_rational_function_evaluate_passes_on_a_2_mib_stack() {
    let handle = std::thread::Builder::new()
        .name("deep-rational-eval-2mib".to_owned())
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            let layers = 250_usize;
            let mut ctx = Context::new(
                Limits::new()
                    .with_max_depth(1_000)
                    .with_max_work(10_000_000)
                    .with_max_nodes(500_000)
                    .with_max_storage_bytes(32 * 1024 * 1024),
                CancelFlag::new(),
            );
            let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();
            let mut src = String::with_capacity(layers * 8 + 16);
            for _ in 0..layers {
                src.push_str("(x + (");
            }
            src.push_str("1/(x - 1)");
            for _ in 0..layers {
                src.push_str("))");
            }
            let term = parse(&src, &mut ctx).unwrap();
            let rf = RationalFunction::from_term(&ring, &term, &mut ctx).unwrap();
            let at_two = rf.evaluate(&Rational::from(2_i64), &mut ctx).unwrap();
            assert_eq!(at_two, Rational::from(501_i64));
            let err_hole = rf.evaluate(&Rational::from(1_i64), &mut ctx).unwrap_err();
            assert_eq!(err_hole.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
            assert_eq!(ctx.retained(), Storage::ZERO);
        })
        .expect("spawn 2 MiB stack thread");
    handle
        .join()
        .expect("deep rational evaluate 2 MiB stack thread panicked");
}
