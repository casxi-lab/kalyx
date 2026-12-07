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
//!   cancellation cleanup, and removable-hole condition serialization.

#![allow(
    clippy::panic,
    clippy::unwrap_used,
    clippy::expect_used,
    reason = "integration and property tests panic with diagnostic metadata on failed invariants"
)]

use std::cmp::Ordering;

use kalyx::algebra::{PartialFractions, RationalFunction, partial_fractions};
use kalyx::coefficient::Rationals;
use kalyx::command::{Answer, serialize};
use kalyx::context::{CancelFlag, Storage};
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
