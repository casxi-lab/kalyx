//! Integration and property tests for rational univariate polynomial algebra.
//!
//! These tests exercise `kalyx::algebra` and `kalyx::polynomial` strictly
//! through their public interfaces:
//!
//! - `multimodular_gcd_matches_euclid_gcd_on_rationals`: 1,000 fixed-seed cases
//!   plus boundary cases comparing `multimodular_gcd` with
//!   `PolynomialRing::<Rationals>::gcd` and verifying exact divisibility;
//! - `extended_gcd_satisfies_bezout_identity_and_degree_bound`: 1,000
//!   fixed-seed cases plus boundary cases verifying $s a + t b = g$, monic
//!   normalization, and lowest-degree cofactor bounds;
//! - `subresultant_resultant_matches_sylvester_determinant`: comparison against
//!   an independent Sylvester matrix determinant over $\mathbb{Q}$, swap
//!   symmetry, scalar scaling, and vanishing on non-coprime inputs;
//! - `discriminant_and_compose_examples_match_expected`: closed-form
//!   discriminant formulas, repeated-root vanishing, same/distinct variable
//!   composition, and the evaluation homomorphism;
//! - `yun_squarefree_factors_are_coprime_and_recompose`: 1,000 fixed-seed cases
//!   plus boundary cases verifying strictly ascending multiplicities, monic
//!   square-free pairwise-coprime factors, and exact recomposition;
//! - `factored_primitive_display_stays_in_display_layer`: verification that
//!   `SquarefreeDecomposition::format_display` keeps factored primitive form
//!   in the display layer while `Term` keeps expanded canonical sums;
//! - `deterministic_prime_sequence_handles_unlucky_primes_within_bound`: cases
//!   with denominator skips, leading-coefficient degree drops, unlucky primes,
//!   and multi-prime symmetric CRT reconstruction;
//! - `gcd_public_entry_exercises_reduction_crt_and_exact_division`: public API
//!   verification that the inputs exercise `RationalReduction` (including
//!   `NotInDomain` skips), `PrimeField` polynomial GCD, `number::crt`, and
//!   `Integers` exact division;
//! - `advanced_algebra_fixture_matches_resultant_discriminant_and_gcdex`:
//!   99-row fixture check for `subresultant_resultant`, `discriminant`,
//!   `multimodular_gcd`, `PolynomialRing::gcd`, and `PolynomialRing::extended_gcd`.

#![allow(
    clippy::panic,
    clippy::unwrap_used,
    clippy::expect_used,
    reason = "property and integration tests panic with diagnostic context on failed invariants"
)]

use kalyx::algebra::{
    MULTIMODULAR_GCD_MAX_PRIMES, compose, discriminant, multimodular_gcd, subresultant_resultant,
    yun_squarefree,
};
use kalyx::coefficient::{
    ExactDivision, Integers, MapResult, PrimeField, RationalReduction, Rationals, RingQuotient,
};
use kalyx::context::CancelFlag;
use kalyx::number::{self, Congruence, CrtResult, Integer, Rational};
use kalyx::polynomial::{Polynomial, PolynomialRing};
use kalyx::{Context, Limits, parse};

/// Number of fixed-seed property cases for GCD, extended GCD, and square-free
/// decomposition.
const CASES: u64 = 1_000;

/// Fixed PRNG seeds per property.
const GCD_SEED: u64 = 0x5241_5441_4C47_0001;
const EXTENDED_GCD_SEED: u64 = 0x5241_5441_4C47_0002;
const RESULTANT_SEED: u64 = 0x5241_5441_4C47_0003;
const SQUAREFREE_SEED: u64 = 0x5241_5441_4C47_0004;

/// Allowed small denominators for generated fractional coefficients.
const DENOMINATORS: [i64; 10] = [1, 2, 3, 4, 5, 6, 7, 10, 11, 12];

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

/// Builds a context with generous limits for algebraic property checks.
fn roomy_context() -> Context {
    Context::new(
        Limits::new()
            .with_max_work(u64::MAX)
            .with_max_output_bytes(u64::MAX)
            .with_max_input_bytes(1 << 20)
            .with_max_depth(1 << 12)
            .with_max_nodes(1 << 32)
            .with_max_storage_bytes(1 << 40)
            .with_max_integer_bits(1 << 16)
            .with_max_exponent(1 << 30),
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

/// Asserts exact structural equality between two polynomials over $\mathbb{Q}$.
fn assert_poly_eq(left: &Polynomial<Rationals>, right: &Polynomial<Rationals>, label: &str) {
    assert_eq!(left.degrees(), right.degrees(), "{label}: degree slices");
    assert_eq!(
        left.coefficients(),
        right.coefficients(),
        "{label}: coefficient slices"
    );
}

/// Asserts that `poly` is monic when nonzero, or zero when `poly.is_zero()`.
fn assert_monic_or_zero(poly: &Polynomial<Rationals>, label: &str) {
    if !poly.is_zero() {
        assert_eq!(
            poly.coefficients().last(),
            Some(&Rational::from(1_i64)),
            "{label}: nonzero GCD must be monic"
        );
    }
}

/// Builds a polynomial from `(degree, coefficient)` terms using ring operations.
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

/// Draws a random nonzero rational `n / d` with `1 <= |n| <= max_num`.
fn random_nonzero_rational(rng: &mut SplitMix64, max_num: i64, context: &mut Context) -> Rational {
    let abs_num = rng.between_i64(1, max_num);
    let num = if rng.chance(1, 2) { -abs_num } else { abs_num };
    let den = rng.pick(&DENOMINATORS);
    rat(num, den, context)
}

/// Draws a random polynomial of degree at most `max_degree`.
fn random_poly(
    rng: &mut SplitMix64,
    ring: &PolynomialRing<Rationals>,
    max_degree: u64,
    allow_zero: bool,
    max_num: i64,
    context: &mut Context,
) -> Polynomial<Rationals> {
    if allow_zero && rng.chance(1, 14) {
        return ring.zero(context).unwrap();
    }
    if rng.chance(1, 8) {
        let c = random_nonzero_rational(rng, max_num, context);
        return ring.constant(&c, context).unwrap();
    }
    let degree = rng.between(0, max_degree);
    let mut terms = Vec::new();
    for d in 0..=degree {
        if d == degree || rng.chance(2, 3) {
            terms.push((d, random_nonzero_rational(rng, max_num, context)));
        }
    }
    poly_from_terms(ring, &terms, context)
}

/// Draws a random monic polynomial of degree `1..=max_degree`.
fn random_nonconstant_poly(
    rng: &mut SplitMix64,
    ring: &PolynomialRing<Rationals>,
    max_degree: u64,
    max_num: i64,
    context: &mut Context,
) -> Polynomial<Rationals> {
    let degree = rng.between(1, max_degree);
    let mut terms = Vec::new();
    for d in 0..degree {
        if rng.chance(2, 3) {
            terms.push((d, random_nonzero_rational(rng, max_num, context)));
        }
    }
    terms.push((degree, random_nonzero_rational(rng, max_num, context)));
    poly_from_terms(ring, &terms, context)
}

/// Independent Sylvester matrix determinant over $\mathbb{Q}$ using Gaussian
/// elimination.
fn sylvester_determinant(
    f: &Polynomial<Rationals>,
    g: &Polynomial<Rationals>,
    context: &mut Context,
) -> Rational {
    let Some(m) = f.degree() else {
        return Rational::from(0_i64);
    };
    let Some(n) = g.degree() else {
        return Rational::from(0_i64);
    };
    if m == 0 && n == 0 {
        return Rational::from(1_i64);
    }

    let m = usize::try_from(m).unwrap();
    let n = usize::try_from(n).unwrap();
    let size = m + n;
    let mut matrix = vec![vec![Rational::from(0_i64); size]; size];

    let coeff_at = |poly: &Polynomial<Rationals>, target_deg: usize| -> Rational {
        for (&deg, coeff) in poly.degrees().iter().zip(poly.coefficients()) {
            if deg == target_deg as u64 {
                return coeff.clone();
            }
        }
        Rational::from(0_i64)
    };

    for (row, matrix_row) in matrix.iter_mut().enumerate().take(n) {
        for col_deg in 0..=m {
            let col = row + (m - col_deg);
            matrix_row[col] = coeff_at(f, col_deg);
        }
    }
    for (row, matrix_row) in matrix[n..n + m].iter_mut().enumerate() {
        for col_deg in 0..=n {
            let col = row + (n - col_deg);
            matrix_row[col] = coeff_at(g, col_deg);
        }
    }

    let mut det = Rational::from(1_i64);
    for pivot in 0..size {
        let swap_row = (pivot..size).find(|&row| !matrix[row][pivot].is_zero());
        let Some(swap_row) = swap_row else {
            return Rational::from(0_i64);
        };
        if swap_row != pivot {
            matrix.swap(swap_row, pivot);
            det = det.negate(context).unwrap();
        }
        let pivot_val = matrix[pivot][pivot].clone();
        det = det.multiply(&pivot_val, context).unwrap();

        let (upper, lower) = matrix.split_at_mut(pivot + 1);
        let pivot_row = &upper[pivot];
        for matrix_row in lower {
            if matrix_row[pivot].is_zero() {
                continue;
            }
            let factor = matrix_row[pivot].divide(&pivot_val, context).unwrap();
            for (cell, pivot_cell) in matrix_row[pivot..size]
                .iter_mut()
                .zip(&pivot_row[pivot..size])
            {
                let prod = factor.multiply(pivot_cell, context).unwrap();
                *cell = cell.subtract(&prod, context).unwrap();
            }
        }
    }
    det
}

#[test]
fn multimodular_gcd_matches_euclid_gcd_on_rationals() {
    let mut ctx = roomy_context();
    let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();

    // Explicit boundary and structured cases.
    let zero = ring.zero(&mut ctx).unwrap();
    let one = ring.one(&mut ctx).unwrap();
    let c_left = parse_poly(&ring, "-3/7", &mut ctx);
    let c_right = parse_poly(&ring, "5/11", &mut ctx);
    let p_frac = parse_poly(&ring, "-3/5*x^2 + 7/10*x - 1/2", &mut ctx);
    let q_frac = parse_poly(&ring, "2/3*x + 5/6", &mut ctx);
    let pq = ring.multiply(&p_frac, &q_frac, &mut ctx).unwrap();
    let p_scaled = ring
        .multiply(
            &p_frac,
            &parse_poly(&ring, "4/9*x - 1/3", &mut ctx),
            &mut ctx,
        )
        .unwrap();

    let boundary_pairs = [
        (&zero, &zero),
        (&p_frac, &zero),
        (&zero, &p_frac),
        (&c_left, &c_right),
        (&c_left, &p_frac),
        (&p_frac, &c_right),
        (&p_frac, &q_frac),
        (&pq, &p_scaled),
        (&p_frac, &pq),
        (&pq, &p_frac),
    ];

    for (idx, (left, right)) in boundary_pairs.iter().enumerate() {
        let mm = multimodular_gcd(&ring, left, right, &mut ctx).unwrap();
        let euclid = ring.gcd(left, right, &mut ctx).unwrap();
        assert_poly_eq(&mm, &euclid, &format!("boundary case {idx}"));
        assert_monic_or_zero(&mm, &format!("boundary case {idx}"));
        if !mm.is_zero() {
            assert!(
                ring.divide_with_remainder(left, &mm, &mut ctx)
                    .unwrap()
                    .remainder()
                    .is_zero()
            );
            assert!(
                ring.divide_with_remainder(right, &mm, &mut ctx)
                    .unwrap()
                    .remainder()
                    .is_zero()
            );
        }
    }
    assert_poly_eq(
        &multimodular_gcd(&ring, &c_left, &c_right, &mut ctx).unwrap(),
        &one,
        "constants",
    );

    // 1,000 fixed-seed property cases.
    let mut rng = SplitMix64(GCD_SEED);
    let vars = ["x", "t", "y"];
    let mut zero_count = 0_u64;
    let mut const_count = 0_u64;
    let mut coprime_pos_count = 0_u64;
    let mut nontrivial_count = 0_u64;
    let mut same_deg_count = 0_u64;
    let mut lt_deg_count = 0_u64;
    let mut gt_deg_count = 0_u64;

    for case_idx in 0..CASES {
        let var = rng.pick(&vars);
        let case_ring = PolynomialRing::new(Rationals, var, &mut ctx).unwrap();
        let a = random_poly(&mut rng, &case_ring, 4, true, 12, &mut ctx);
        let b = random_poly(&mut rng, &case_ring, 4, true, 12, &mut ctx);
        let (left, right) = if case_idx % 2 == 0 {
            let common = random_nonconstant_poly(&mut rng, &case_ring, 2, 8, &mut ctx);
            (
                case_ring.multiply(&a, &common, &mut ctx).unwrap(),
                case_ring.multiply(&b, &common, &mut ctx).unwrap(),
            )
        } else {
            (a, b)
        };

        if left.is_zero() || right.is_zero() {
            zero_count += 1;
        }
        if left.degree() == Some(0) || right.degree() == Some(0) {
            const_count += 1;
        }
        match (left.degree(), right.degree()) {
            (Some(dl), Some(dr)) if dl == dr => same_deg_count += 1,
            (Some(dl), Some(dr)) if dl < dr => lt_deg_count += 1,
            (Some(dl), Some(dr)) if dl > dr => gt_deg_count += 1,
            _ => {}
        }

        let mm = multimodular_gcd(&case_ring, &left, &right, &mut ctx).unwrap();
        let euclid = case_ring.gcd(&left, &right, &mut ctx).unwrap();
        assert_poly_eq(&mm, &euclid, &format!("case {case_idx}"));
        assert_monic_or_zero(&mm, &format!("case {case_idx}"));

        if mm.is_zero() {
            assert!(left.is_zero() && right.is_zero());
        } else {
            let rem_l = case_ring
                .divide_with_remainder(&left, &mm, &mut ctx)
                .unwrap();
            let rem_r = case_ring
                .divide_with_remainder(&right, &mm, &mut ctx)
                .unwrap();
            assert!(
                rem_l.remainder().is_zero(),
                "case {case_idx}: gcd divides left"
            );
            assert!(
                rem_r.remainder().is_zero(),
                "case {case_idx}: gcd divides right"
            );
            if mm.degree() == Some(0)
                && left.degree().unwrap_or(0) >= 1
                && right.degree().unwrap_or(0) >= 1
            {
                coprime_pos_count += 1;
            } else if mm.degree().unwrap_or(0) >= 1 {
                nontrivial_count += 1;
            }
        }
    }

    assert!(zero_count > 0);
    assert!(const_count > 0);
    assert!(coprime_pos_count > 0);
    assert!(nontrivial_count > 0);
    assert!(same_deg_count > 0);
    assert!(lt_deg_count > 0);
    assert!(gt_deg_count > 0);
}

#[derive(Default)]
struct CofactorBranches {
    b_zero: u64,
    b_divides: u64,
    a_divides: u64,
    strict_bounds: u64,
}

fn verify_extended_gcd_case(
    ring: &PolynomialRing<Rationals>,
    a: &Polynomial<Rationals>,
    b: &Polynomial<Rationals>,
    branches: &mut CofactorBranches,
    ctx: &mut Context,
    label: &str,
) {
    let bezout = ring.extended_gcd(a, b, ctx).unwrap();
    let expected_g = multimodular_gcd(ring, a, b, ctx).unwrap();
    let (s, t, g) = (bezout.left(), bezout.right(), bezout.gcd());

    assert_poly_eq(g, &expected_g, label);
    assert_monic_or_zero(g, label);
    assert_eq!(
        g.is_zero(),
        a.is_zero() && b.is_zero(),
        "{label}: zero iff both zero"
    );

    // Verify s * a + t * b = g identically.
    let sa = ring.multiply(s, a, ctx).unwrap();
    let tb = ring.multiply(t, b, ctx).unwrap();
    let sum = ring.add(&sa, &tb, ctx).unwrap();
    assert_poly_eq(&sum, g, &format!("{label}: Bezout identity"));

    // Verify cofactor degree bounds.
    if b.is_zero() {
        assert!(t.is_zero(), "{label}: b == 0 implies t == 0");
        assert_eq!(
            s.is_zero(),
            a.is_zero(),
            "{label}: b == 0 implies s == 0 iff a == 0"
        );
        assert!(s.degree() <= Some(0), "{label}: b == 0 implies deg(s) <= 0");
        branches.b_zero += 1;
    } else if b.degree() == g.degree() {
        assert!(s.is_zero(), "{label}: deg(b) == deg(g) implies s == 0");
        assert_eq!(
            t.degree(),
            Some(0),
            "{label}: deg(b) == deg(g) implies deg(t) == 0"
        );
        branches.b_divides += 1;
    } else if !a.is_zero() && a.degree() == g.degree() {
        assert!(t.is_zero(), "{label}: deg(a) == deg(g) implies t == 0");
        assert_eq!(
            s.degree(),
            Some(0),
            "{label}: deg(a) == deg(g) implies deg(s) == 0"
        );
        branches.a_divides += 1;
    } else {
        let dg = g.degree().unwrap();
        let da = a.degree().unwrap();
        let db = b.degree().unwrap();
        assert!(
            da > dg && db > dg,
            "{label}: strictly larger operand degrees"
        );
        assert!(
            s.degree().is_none_or(|ds| ds < db - dg),
            "{label}: deg(s) < deg(b) - deg(g)"
        );
        assert!(
            t.degree().is_none_or(|dt| dt < da - dg),
            "{label}: deg(t) < deg(a) - deg(g)"
        );
        branches.strict_bounds += 1;
    }
}

#[test]
fn extended_gcd_satisfies_bezout_identity_and_degree_bound() {
    let mut ctx = roomy_context();
    let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();
    let mut branches = CofactorBranches::default();

    let zero = ring.zero(&mut ctx).unwrap();
    let c1 = parse_poly(&ring, "-5/3", &mut ctx);
    let c2 = parse_poly(&ring, "7/4", &mut ctx);
    let a = parse_poly(&ring, "2/3*x^2 - 1/2*x + 5/6", &mut ctx);
    let k = parse_poly(&ring, "-3/4*x + 2/5", &mut ctx);
    let ak = ring.multiply(&a, &k, &mut ctx).unwrap();
    let coprime = parse_poly(&ring, "5/7*x^3 + 1/3*x - 2", &mut ctx);

    let boundary = [
        (&zero, &zero),
        (&a, &zero),
        (&zero, &a),
        (&c1, &c2),
        (&a, &ak),
        (&ak, &a),
        (&a, &coprime),
    ];
    for (idx, (left, right)) in boundary.iter().enumerate() {
        verify_extended_gcd_case(
            &ring,
            left,
            right,
            &mut branches,
            &mut ctx,
            &format!("boundary {idx}"),
        );
    }

    let mut rng = SplitMix64(EXTENDED_GCD_SEED);
    for case_idx in 0..CASES {
        let p = random_poly(&mut rng, &ring, 3, true, 10, &mut ctx);
        let q = random_poly(&mut rng, &ring, 3, true, 10, &mut ctx);
        let (left, right) = if case_idx % 3 == 0 {
            let common = random_nonconstant_poly(&mut rng, &ring, 2, 6, &mut ctx);
            (
                ring.multiply(&p, &common, &mut ctx).unwrap(),
                ring.multiply(&q, &common, &mut ctx).unwrap(),
            )
        } else {
            (p, q)
        };
        verify_extended_gcd_case(
            &ring,
            &left,
            &right,
            &mut branches,
            &mut ctx,
            &format!("case {case_idx}"),
        );
    }

    assert!(branches.b_zero > 0);
    assert!(branches.b_divides > 0);
    assert!(branches.a_divides > 0);
    assert!(branches.strict_bounds > 0);
}

#[test]
fn subresultant_resultant_matches_sylvester_determinant() {
    let mut ctx = roomy_context();
    let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();

    let structured_pairs = [
        ("0", "0"),
        ("0", "x^2 + 3/4"),
        ("x^2 + 3/4", "0"),
        ("-3/5", "7/2"),
        ("-3/5", "2*x^3 - x/2 + 1/3"),
        ("2*x^3 - x/2 + 1/3", "-3/5"),
        ("2/3*x + 5/7", "3/4*x - 1/2"),
        ("1/2*x^2 - 3/4*x + 1", "2/3*x^3 + 5/6*x - 7/8"),
        ("2/3*x^3 + 5/6*x - 7/8", "1/2*x^2 - 3/4*x + 1"),
        ("3/2*x^4 - x^2 + 1/4", "5/3*x^3 + 2*x - 1/2"),
        ("(2*x - 1/3)*(x^2 + 1/2)", "(2*x - 1/3)*(3*x + 4/5)"),
    ];

    let scale_c = rat(-3, 5, &mut ctx);
    let scale_poly = ring.constant(&scale_c, &mut ctx).unwrap();

    for (f_src, g_src) in structured_pairs {
        let f = parse_poly(&ring, f_src, &mut ctx);
        let g = parse_poly(&ring, g_src, &mut ctx);
        let actual = subresultant_resultant(&ring, &f, &g, &mut ctx).unwrap();
        let expected = sylvester_determinant(&f, &g, &mut ctx);
        assert_eq!(
            actual, expected,
            "resultant mismatch for ({f_src}, {g_src})"
        );

        // Swap symmetry: Res(f, g) = (-1)^(deg(f)*deg(g)) * Res(g, f).
        let swapped = subresultant_resultant(&ring, &g, &f, &mut ctx).unwrap();
        let expected_swapped = match (f.degree(), g.degree()) {
            (Some(m), Some(n)) if (m & 1) == 1 && (n & 1) == 1 => actual.negate(&mut ctx).unwrap(),
            _ => actual.clone(),
        };
        assert_eq!(
            swapped, expected_swapped,
            "swap symmetry for ({f_src}, {g_src})"
        );

        // Scaling rule: Res(c*f, g) = c^deg(g) * Res(f, g) when g != 0.
        if let Some(n) = g.degree() {
            let cf = ring.multiply(&scale_poly, &f, &mut ctx).unwrap();
            let res_cf_g = subresultant_resultant(&ring, &cf, &g, &mut ctx).unwrap();
            let c_pow_n = scale_c.power(i64::try_from(n).unwrap(), &mut ctx).unwrap();
            let expected_scaled = c_pow_n.multiply(&actual, &mut ctx).unwrap();
            assert_eq!(
                res_cf_g, expected_scaled,
                "scaling rule for ({f_src}, {g_src})"
            );
        }

        // Nonzero inputs have resultant 0 iff deg(gcd) >= 1.
        if !f.is_zero() && !g.is_zero() {
            let g_poly = multimodular_gcd(&ring, &f, &g, &mut ctx).unwrap();
            assert_eq!(
                actual.is_zero(),
                g_poly.degree().is_some_and(|d| d >= 1),
                "vanishing iff nontrivial gcd for ({f_src}, {g_src})"
            );
        }
    }

    // Fixed-seed small polynomial cases against Sylvester determinant.
    let mut rng = SplitMix64(RESULTANT_SEED);
    for case_idx in 0..100 {
        let mut f = random_poly(&mut rng, &ring, 4, true, 6, &mut ctx);
        let mut g = random_poly(&mut rng, &ring, 4, true, 6, &mut ctx);
        if case_idx % 4 == 0 {
            let common = random_nonconstant_poly(&mut rng, &ring, 2, 4, &mut ctx);
            f = ring.multiply(&f, &common, &mut ctx).unwrap();
            g = ring.multiply(&g, &common, &mut ctx).unwrap();
        }
        let actual = subresultant_resultant(&ring, &f, &g, &mut ctx).unwrap();
        let expected = sylvester_determinant(&f, &g, &mut ctx);
        assert_eq!(actual, expected, "random resultant case {case_idx}");
    }
}

#[test]
fn discriminant_and_compose_examples_match_expected() {
    let mut ctx = roomy_context();
    let ring_x = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();
    let ring_y = PolynomialRing::new(Rationals, "y", &mut ctx).unwrap();

    // Discriminant cases: zero, constant, linear, quadratic, cubic, repeated factor.
    assert_eq!(
        discriminant(&ring_x, &ring_x.zero(&mut ctx).unwrap(), &mut ctx).unwrap(),
        Rational::from(0_i64)
    );
    assert_eq!(
        discriminant(&ring_x, &parse_poly(&ring_x, "-7/4", &mut ctx), &mut ctx).unwrap(),
        Rational::from(0_i64)
    );
    assert_eq!(
        discriminant(
            &ring_x,
            &parse_poly(&ring_x, "-3/7*x + 11/5", &mut ctx),
            &mut ctx
        )
        .unwrap(),
        Rational::from(1_i64)
    );

    // Quadratic a*x^2 + b*x + c -> b^2 - 4*a*c.
    let quad_cases = [
        (
            rat(3, 1, &mut ctx),
            rat(1, 1, &mut ctx),
            rat(1, 1, &mut ctx),
        ),
        (
            rat(2, 3, &mut ctx),
            rat(-5, 2, &mut ctx),
            rat(3, 4, &mut ctx),
        ),
    ];
    for (a, b, c) in quad_cases {
        let q = poly_from_terms(
            &ring_x,
            &[(0, c.clone()), (1, b.clone()), (2, a.clone())],
            &mut ctx,
        );
        let b2 = b.multiply(&b, &mut ctx).unwrap();
        let four_ac = Rational::from(4_i64)
            .multiply(&a, &mut ctx)
            .unwrap()
            .multiply(&c, &mut ctx)
            .unwrap();
        let expected = b2.subtract(&four_ac, &mut ctx).unwrap();
        assert_eq!(discriminant(&ring_x, &q, &mut ctx).unwrap(), expected);
    }

    // Cubic a*x^3 + b*x^2 + c*x + d -> 18abcd - 4b^3d + b^2c^2 - 4ac^3 - 27a^2d^2.
    let cubic_cases = [
        (
            rat(1, 1, &mut ctx),
            rat(-2, 1, &mut ctx),
            rat(3, 1, &mut ctx),
            rat(-5, 1, &mut ctx),
        ),
        (
            rat(1, 2, &mut ctx),
            rat(3, 4, &mut ctx),
            rat(-2, 3, &mut ctx),
            rat(5, 6, &mut ctx),
        ),
    ];
    for (a, b, c, d) in cubic_cases {
        let p = poly_from_terms(
            &ring_x,
            &[
                (0, d.clone()),
                (1, c.clone()),
                (2, b.clone()),
                (3, a.clone()),
            ],
            &mut ctx,
        );
        let t1 = Rational::from(18_i64)
            .multiply(&a, &mut ctx)
            .unwrap()
            .multiply(&b, &mut ctx)
            .unwrap()
            .multiply(&c, &mut ctx)
            .unwrap()
            .multiply(&d, &mut ctx)
            .unwrap();
        let t2 = Rational::from(4_i64)
            .multiply(&b.power(3, &mut ctx).unwrap(), &mut ctx)
            .unwrap()
            .multiply(&d, &mut ctx)
            .unwrap();
        let t3 = b
            .power(2, &mut ctx)
            .unwrap()
            .multiply(&c.power(2, &mut ctx).unwrap(), &mut ctx)
            .unwrap();
        let t4 = Rational::from(4_i64)
            .multiply(&a, &mut ctx)
            .unwrap()
            .multiply(&c.power(3, &mut ctx).unwrap(), &mut ctx)
            .unwrap();
        let t5 = Rational::from(27_i64)
            .multiply(&a.power(2, &mut ctx).unwrap(), &mut ctx)
            .unwrap()
            .multiply(&d.power(2, &mut ctx).unwrap(), &mut ctx)
            .unwrap();
        let expected = t1
            .subtract(&t2, &mut ctx)
            .unwrap()
            .add(&t3, &mut ctx)
            .unwrap()
            .subtract(&t4, &mut ctx)
            .unwrap()
            .subtract(&t5, &mut ctx)
            .unwrap();
        assert_eq!(discriminant(&ring_x, &p, &mut ctx).unwrap(), expected);
    }

    // Repeated factors yield 0 discriminant.
    let repeated = parse_poly(&ring_x, "(x - 1/2)^2*(3*x + 1)", &mut ctx);
    assert_eq!(
        discriminant(&ring_x, &repeated, &mut ctx).unwrap(),
        Rational::from(0_i64)
    );

    // Compose: same variable.
    let outer_x = parse_poly(&ring_x, "2*x^2 - 1/2*x + 3", &mut ctx);
    let inner_x = parse_poly(&ring_x, "3*x - 1/2", &mut ctx);
    let comp_same = compose(&ring_x, &outer_x, &ring_x, &inner_x, &mut ctx).unwrap();
    let expected_same = parse_poly(&ring_x, "2*(3*x - 1/2)^2 - 1/2*(3*x - 1/2) + 3", &mut ctx);
    assert_poly_eq(&comp_same, &expected_same, "compose same variable");

    // Compose: distinct variables (outer in x, inner in y, result in y).
    let outer_sparse = parse_poly(&ring_x, "1/3*x^3 - 2*x + 5/4", &mut ctx);
    let inner_y = parse_poly(&ring_y, "2*y^2 - 1/3", &mut ctx);
    let comp_distinct = compose(&ring_x, &outer_sparse, &ring_y, &inner_y, &mut ctx).unwrap();
    let expected_distinct = parse_poly(
        &ring_y,
        "1/3*(2*y^2 - 1/3)^3 - 2*(2*y^2 - 1/3) + 5/4",
        &mut ctx,
    );
    assert_poly_eq(
        &comp_distinct,
        &expected_distinct,
        "compose distinct variables",
    );

    // Constant outer, zero outer, and zero inner.
    let const_outer = parse_poly(&ring_x, "7/3", &mut ctx);
    let comp_const = compose(&ring_x, &const_outer, &ring_y, &inner_y, &mut ctx).unwrap();
    assert_poly_eq(
        &comp_const,
        &parse_poly(&ring_y, "7/3", &mut ctx),
        "constant outer",
    );

    let zero_outer = ring_x.zero(&mut ctx).unwrap();
    let comp_zero_out = compose(&ring_x, &zero_outer, &ring_y, &inner_y, &mut ctx).unwrap();
    assert!(comp_zero_out.is_zero());

    let zero_inner = ring_y.zero(&mut ctx).unwrap();
    let comp_zero_in = compose(&ring_x, &outer_sparse, &ring_y, &zero_inner, &mut ctx).unwrap();
    assert_poly_eq(
        &comp_zero_in,
        &parse_poly(&ring_y, "5/4", &mut ctx),
        "zero inner",
    );

    // Evaluation homomorphism: eval(compose(f, g), a) == eval(f, eval(g, a)).
    let points = [
        Rational::from(0_i64),
        Rational::from(1_i64),
        Rational::from(-2_i64),
        rat(3, 5, &mut ctx),
        rat(-7, 4, &mut ctx),
    ];
    for f in [&outer_x, &outer_sparse, &const_outer, &zero_outer] {
        for g in [
            &inner_y,
            &parse_poly(&ring_y, "y - 2/5", &mut ctx),
            &zero_inner,
        ] {
            let fg = compose(&ring_x, f, &ring_y, g, &mut ctx).unwrap();
            for pt in &points {
                let lhs = ring_y.evaluate(&fg, pt, &mut ctx).unwrap();
                let ga = ring_y.evaluate(g, pt, &mut ctx).unwrap();
                let rhs = ring_x.evaluate(f, &ga, &mut ctx).unwrap();
                assert_eq!(lhs, rhs, "compose evaluation homomorphism");
            }
        }
    }
}

fn verify_squarefree_case(
    ring: &PolynomialRing<Rationals>,
    poly: &Polynomial<Rationals>,
    ctx: &mut Context,
    label: &str,
) {
    let decomp = yun_squarefree(ring, poly, ctx).unwrap();
    if poly.is_zero() {
        assert!(decomp.leading().is_zero(), "{label}: zero leading");
        assert!(decomp.factors().is_empty(), "{label}: zero factors");
        return;
    }
    if poly.degree() == Some(0) {
        assert_eq!(
            decomp.leading(),
            &poly.coefficients()[0],
            "{label}: constant leading"
        );
        assert!(decomp.factors().is_empty(), "{label}: constant factors");
        return;
    }

    assert!(
        !decomp.factors().is_empty(),
        "{label}: positive degree has factors"
    );
    let mut prev_mult = 0_u64;
    let mut recomposed = ring.constant(decomp.leading(), ctx).unwrap();

    for (idx, entry) in decomp.factors().iter().enumerate() {
        assert!(
            entry.multiplicity() > prev_mult,
            "{label}: strictly ascending positive multiplicities"
        );
        prev_mult = entry.multiplicity();

        let f = entry.factor();
        assert!(
            f.degree().is_some_and(|d| d >= 1),
            "{label}: factor {idx} has degree >= 1"
        );
        assert_monic_or_zero(f, &format!("{label}: factor {idx}"));

        // Each factor must itself be square-free: gcd(f, f') == 1.
        let df = ring.derivative(f, ctx).unwrap();
        let self_gcd = multimodular_gcd(ring, f, &df, ctx).unwrap();
        assert_eq!(
            self_gcd.degree(),
            Some(0),
            "{label}: factor {idx} is square-free"
        );

        let pow_f = ring.power(f, entry.multiplicity(), ctx).unwrap();
        recomposed = ring.multiply(&recomposed, &pow_f, ctx).unwrap();
    }

    // All pairs of factors must be pairwise coprime.
    let factors = decomp.factors();
    for i in 0..factors.len() {
        for j in (i + 1)..factors.len() {
            let pair_gcd =
                multimodular_gcd(ring, factors[i].factor(), factors[j].factor(), ctx).unwrap();
            assert_eq!(
                pair_gcd.degree(),
                Some(0),
                "{label}: factors {i} and {j} must be coprime"
            );
        }
    }

    assert_poly_eq(&recomposed, poly, &format!("{label}: recomposition"));
}

#[test]
fn yun_squarefree_factors_are_coprime_and_recompose() {
    let mut ctx = roomy_context();
    let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();

    let structured = [
        "0",
        "-5/7",
        "6*x - 3/2",
        "(2*x + 1)*(3*x - 4)",
        "5/3*(x + 1/2)*(x - 2)^3*(x^2 + 1)^5",
        "(x^2 + 2)*(x^2 + 2)*(x - 1/3)^2",
    ];
    for (idx, src) in structured.iter().enumerate() {
        let p = parse_poly(&ring, src, &mut ctx);
        verify_squarefree_case(&ring, &p, &mut ctx, &format!("structured {idx}"));
    }

    // 1,000 fixed-seed cases with varying multiplicities, overlapping factors,
    // fractional leading coefficients, zero, and constants.
    let mut rng = SplitMix64(SQUAREFREE_SEED);
    let mut zero_count = 0_u64;
    let mut const_count = 0_u64;
    let mut multi_factor_count = 0_u64;
    let mut high_mult_count = 0_u64;

    for case_idx in 0..CASES {
        let poly = if rng.chance(1, 20) {
            zero_count += 1;
            ring.zero(&mut ctx).unwrap()
        } else if rng.chance(1, 15) {
            const_count += 1;
            let c = random_nonzero_rational(&mut rng, 10, &mut ctx);
            ring.constant(&c, &mut ctx).unwrap()
        } else {
            let lead = random_nonzero_rational(&mut rng, 10, &mut ctx);
            let mut acc = ring.constant(&lead, &mut ctx).unwrap();
            let num_bases = rng.between(1, 3);
            let mut used_high_mult = false;
            for _ in 0..num_bases {
                let base = random_nonconstant_poly(&mut rng, &ring, 2, 6, &mut ctx);
                let mult = rng.between(1, 3);
                if mult >= 2 {
                    used_high_mult = true;
                }
                let pow = ring.power(&base, mult, &mut ctx).unwrap();
                acc = ring.multiply(&acc, &pow, &mut ctx).unwrap();
            }
            if used_high_mult {
                high_mult_count += 1;
            }
            acc
        };

        let decomp = yun_squarefree(&ring, &poly, &mut ctx).unwrap();
        if decomp.factors().len() >= 2 {
            multi_factor_count += 1;
        }
        verify_squarefree_case(&ring, &poly, &mut ctx, &format!("case {case_idx}"));
    }

    assert!(zero_count > 0);
    assert!(const_count > 0);
    assert!(multi_factor_count > 0);
    assert!(high_mult_count > 0);
}

#[test]
fn factored_primitive_display_stays_in_display_layer() {
    let mut ctx = roomy_context();
    let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();

    // Example 1: 108*(1/2 + x)^2*(-2/3 + x)^3 keeps factored form in display,
    // while Term::display on the polynomial retains the expanded canonical sum.
    let poly1 = parse_poly(&ring, "(2*x + 1)^2*(3*x - 2)^3", &mut ctx);
    let decomp1 = yun_squarefree(&ring, &poly1, &mut ctx).unwrap();
    assert_eq!(decomp1.variable(), "x");
    let factored_text1 = decomp1.format_display(&mut ctx).unwrap();
    assert_eq!(factored_text1, "108*(1/2 + x)^2*(-2/3 + x)^3");

    let expanded_term1 = ring.to_term(&poly1, &mut ctx).unwrap();
    let expanded_text1 = expanded_term1.display(&mut ctx).unwrap();
    assert!(!expanded_text1.contains('('));
    assert_poly_eq(
        &parse_poly(&ring, &expanded_text1, &mut ctx),
        &poly1,
        "expanded term 1",
    );

    // Example 2: rational leading coefficient with multiplicity 1 and 2 factors.
    let poly2 = parse_poly(&ring, "-5/6*(2*x - 1)*(x + 3)^2", &mut ctx);
    let decomp2 = yun_squarefree(&ring, &poly2, &mut ctx).unwrap();
    let factored_text2 = decomp2.format_display(&mut ctx).unwrap();
    assert_eq!(factored_text2, "-5/3*(-1/2 + x)*(3 + x)^2");

    let expanded_term2 = ring.to_term(&poly2, &mut ctx).unwrap();
    let expanded_text2 = expanded_term2.display(&mut ctx).unwrap();
    assert!(!expanded_text2.contains('('));
    assert_poly_eq(
        &parse_poly(&ring, &expanded_text2, &mut ctx),
        &poly2,
        "expanded term 2",
    );

    // Example 3: single non-monic square-free factor keeps outer leading coeff.
    let poly3 = parse_poly(&ring, "3*x^2 + 3", &mut ctx);
    let decomp3 = yun_squarefree(&ring, &poly3, &mut ctx).unwrap();
    assert_eq!(decomp3.format_display(&mut ctx).unwrap(), "3*(1 + x^2)");
    assert_eq!(
        ring.to_term(&poly3, &mut ctx)
            .unwrap()
            .display(&mut ctx)
            .unwrap(),
        "3 + 3*x^2"
    );

    // Zero, constant, and monic square-free single factor.
    let zero_decomp = yun_squarefree(&ring, &ring.zero(&mut ctx).unwrap(), &mut ctx).unwrap();
    assert_eq!(zero_decomp.format_display(&mut ctx).unwrap(), "0");

    let const_decomp =
        yun_squarefree(&ring, &parse_poly(&ring, "-2/3", &mut ctx), &mut ctx).unwrap();
    assert_eq!(const_decomp.format_display(&mut ctx).unwrap(), "-2/3");

    let monic_sf =
        yun_squarefree(&ring, &parse_poly(&ring, "x^2 + 1", &mut ctx), &mut ctx).unwrap();
    assert_eq!(monic_sf.format_display(&mut ctx).unwrap(), "1 + x^2");
}

#[test]
fn deterministic_prime_sequence_handles_unlucky_primes_within_bound() {
    assert_eq!(MULTIMODULAR_GCD_MAX_PRIMES, 512);

    let mut ctx = roomy_context();
    let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();

    let frozen_cases = [
        ("denom_skips_2_3_5", "1/30*x^2 - 1/30", "x - 1", "x - 1"),
        (
            "leading_coeff_210_degree_drop",
            "(210*x + 1)*(x + 1)",
            "(210*x + 1)*(x + 2)",
            "x + 1/210",
        ),
        ("unlucky_coprime_diff_30", "x^2 - 1", "x^2 + 29", "1"),
        (
            "unlucky_nontrivial_diff_210",
            "(x - 1)*(x^2 + 1)",
            "(x - 1)*(x^2 + 211)",
            "x - 1",
        ),
        (
            "unlucky_after_good_prime_2",
            "(x - 1)*(x^2 + 2)",
            "(x - 1)*(x^2 + 17)",
            "x - 1",
        ),
        (
            "multi_prime_symmetric_crt",
            "(x + 1)*(1000003*x - 999983)",
            "(x + 2)*(1000003*x - 999983)",
            "x - 999983/1000003",
        ),
        (
            "ten_unlucky_primes_resolved_at_31",
            "(x + 1)*(x^2 + 1)",
            "(x + 1)*(x^2 + 6469693231)",
            "x + 1",
        ),
        (
            "leading_gcd_210_negative_symmetric",
            "(210*x - 10007)*(x^2 + 1)",
            "(210*x - 10007)*(x^2 + 3)",
            "x - 10007/210",
        ),
        (
            "prime_two_unlucky_resolved_at_3",
            "x^2 + x + 1",
            "x^2 + x + 3",
            "1",
        ),
        (
            "mixed_denominators_and_multi_prime_crt",
            "1/6*(x^3 - 7919*x + 1)*(x^2 + 1)",
            "1/10*(x^3 - 7919*x + 1)*(x^2 + 11)",
            "x^3 - 7919*x + 1",
        ),
    ];

    for (label, f_src, g_src, expected_src) in frozen_cases {
        let f = parse_poly(&ring, f_src, &mut ctx);
        let g = parse_poly(&ring, g_src, &mut ctx);
        let expected = parse_poly(&ring, expected_src, &mut ctx);

        let actual = multimodular_gcd(&ring, &f, &g, &mut ctx).unwrap();
        assert_poly_eq(&actual, &expected, label);
        assert_monic_or_zero(&actual, label);

        let euclid = ring.gcd(&f, &g, &mut ctx).unwrap();
        assert_poly_eq(&actual, &euclid, &format!("{label}: matches Euclid"));

        assert!(
            ring.divide_with_remainder(&f, &actual, &mut ctx)
                .unwrap()
                .remainder()
                .is_zero(),
            "{label}: divides left operand"
        );
        assert!(
            ring.divide_with_remainder(&g, &actual, &mut ctx)
                .unwrap()
                .remainder()
                .is_zero(),
            "{label}: divides right operand"
        );
    }
}

#[test]
fn gcd_public_entry_exercises_reduction_crt_and_exact_division() {
    let mut ctx = roomy_context();
    let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();

    // Public entry on mixed denominators requiring NotInDomain skips at 2, 3, 5
    // and multi-prime CRT combination at primes >= 7.
    let f = parse_poly(&ring, "1/6*(x^3 - 7919*x + 1)*(x^2 + 1)", &mut ctx);
    let g = parse_poly(&ring, "1/10*(x^3 - 7919*x + 1)*(x^2 + 11)", &mut ctx);
    let expected = parse_poly(&ring, "x^3 - 7919*x + 1", &mut ctx);

    let actual = multimodular_gcd(&ring, &f, &g, &mut ctx).unwrap();
    assert_poly_eq(&actual, &expected, "public multimodular_gcd");
    assert!(
        ring.divide_with_remainder(&f, &actual, &mut ctx)
            .unwrap()
            .remainder()
            .is_zero()
    );
    assert!(
        ring.divide_with_remainder(&g, &actual, &mut ctx)
            .unwrap()
            .remainder()
            .is_zero()
    );

    // Verify RationalReduction behavior across primes 2, 3, 5 (NotInDomain) and 7, 11, 13 (Mapped).
    let mut crt_images = Vec::new();
    for p in [2_u32, 3, 5] {
        let field = PrimeField::new(p, &mut ctx).unwrap();
        let reduction = RationalReduction::new(field);
        let fp_ring = PolynomialRing::new(field, "x", &mut ctx).unwrap();
        let f_map = fp_ring.map(&reduction, &f, &mut ctx).unwrap();
        let g_map = fp_ring.map(&reduction, &g, &mut ctx).unwrap();
        assert!(
            matches!(f_map, MapResult::NotInDomain) || matches!(g_map, MapResult::NotInDomain),
            "prime {p} must trigger NotInDomain on rational denominators"
        );
    }

    for p in [7_u32, 11, 13, 17] {
        let field = PrimeField::new(p, &mut ctx).unwrap();
        let reduction = RationalReduction::new(field);
        let fp_ring = PolynomialRing::new(field, "x", &mut ctx).unwrap();
        let MapResult::Mapped(f_p) = fp_ring.map(&reduction, &f, &mut ctx).unwrap() else {
            panic!("expected mapped f mod {p}");
        };
        let MapResult::Mapped(g_p) = fp_ring.map(&reduction, &g, &mut ctx).unwrap() else {
            panic!("expected mapped g mod {p}");
        };
        let gcd_p = fp_ring.gcd(&f_p, &g_p, &mut ctx).unwrap();
        assert_eq!(gcd_p.degree(), Some(3));
        // Linear term coefficient (-7919 mod p) must be reconstructed via CRT.
        let x1_coeff = gcd_p
            .degrees()
            .iter()
            .zip(gcd_p.coefficients())
            .find_map(|(&d, c)| if d == 1 { Some(c.value()) } else { None })
            .unwrap_or(0);
        crt_images.push((p, x1_coeff));
    }

    // Verify CRT combines the modular residues to recover -7919 symmetrically.
    let congruences: Vec<Congruence> = crt_images
        .iter()
        .map(|&(p, r)| {
            Congruence::new(
                &Integer::from(u64::from(r)),
                &Integer::from(u64::from(p)),
                &mut ctx,
            )
            .unwrap()
        })
        .collect();
    let CrtResult::Solution(sol) = number::crt(&congruences, &mut ctx).unwrap() else {
        panic!("distinct prime congruences must have a CRT solution");
    };
    let lifted = if sol
        .residue()
        .multiply(&Integer::from(2_i64), &mut ctx)
        .unwrap()
        > *sol.modulus()
    {
        sol.residue().subtract(sol.modulus(), &mut ctx).unwrap()
    } else {
        sol.residue().clone()
    };
    assert_eq!(lifted, Integer::from(-7919_i64));

    // Verify Integers::exact_divide on content/trial division step.
    assert!(matches!(
        Integers
            .exact_divide(&Integer::from(-7919_i64), &Integer::from(1_i64), &mut ctx)
            .unwrap(),
        RingQuotient::Quotient(q) if q == Integer::from(-7919_i64)
    ));
    assert!(matches!(
        Integers
            .exact_divide(&Integer::from(-7919_i64), &Integer::from(7_i64), &mut ctx)
            .unwrap(),
        RingQuotient::Inexact
    ));
}

const ADVANCED_ALGEBRA_HEADER: &str = "f\tg\tSylvester resultant\tdiscriminant";

fn parse_advanced_algebra_rows(text: &str) -> Result<Vec<[&str; 4]>, String> {
    let mut lines = text.lines().enumerate();
    match lines.next() {
        Some((_, line)) if line == ADVANCED_ALGEBRA_HEADER => {}
        _ => return Err("line 1: expected the header row".to_owned()),
    }
    let mut rows = Vec::new();
    for (index, line) in lines {
        let line_no = index + 1;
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
fn advanced_algebra_fixture_matches_resultant_discriminant_and_gcdex() {
    let sample_row = "0\t(1)*x^0\t0\t0";
    for (bad, expected_err) in [
        (format!("{sample_row}\n"), "line 1: expected the header row"),
        (
            format!("# {ADVANCED_ALGEBRA_HEADER}\n{sample_row}\n"),
            "line 1: expected the header row",
        ),
        (
            format!("{ADVANCED_ALGEBRA_HEADER}\n# comment\n{sample_row}\n"),
            "line 2: empty or comment line",
        ),
        (
            format!("{ADVANCED_ALGEBRA_HEADER}\n{sample_row}\n\n"),
            "line 3: empty or comment line",
        ),
        (
            format!("{ADVANCED_ALGEBRA_HEADER}\n0\t(1)*x^0\t0\n"),
            "line 2: 3 columns instead of 4",
        ),
    ] {
        assert_eq!(
            parse_advanced_algebra_rows(&bad),
            Err(expected_err.to_owned())
        );
    }

    let text = include_str!("fixtures/advanced_algebra.tsv");
    let rows = parse_advanced_algebra_rows(text).unwrap();
    assert_eq!(rows.len(), 99, "expected exactly 99 data rows");

    let mut ctx = roomy_context();
    let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();
    let mut branches = CofactorBranches::default();

    for (idx, [f_src, g_src, res_src, disc_src]) in rows.into_iter().enumerate() {
        let line_no = idx + 2;
        let label = format!("advanced_algebra line {line_no}");
        let f_poly = parse_poly(&ring, f_src, &mut ctx);
        let g_poly = parse_poly(&ring, g_src, &mut ctx);
        let expected_res = parse(res_src, &mut ctx)
            .unwrap()
            .as_number()
            .unwrap()
            .clone();
        let expected_disc = parse(disc_src, &mut ctx)
            .unwrap()
            .as_number()
            .unwrap()
            .clone();

        let actual_res = subresultant_resultant(&ring, &f_poly, &g_poly, &mut ctx).unwrap();
        assert_eq!(actual_res, expected_res, "{label}: resultant");

        let actual_disc = discriminant(&ring, &f_poly, &mut ctx).unwrap();
        assert_eq!(actual_disc, expected_disc, "{label}: discriminant");

        let mm_gcd = multimodular_gcd(&ring, &f_poly, &g_poly, &mut ctx).unwrap();
        let euclid_gcd = ring.gcd(&f_poly, &g_poly, &mut ctx).unwrap();
        assert_poly_eq(&mm_gcd, &euclid_gcd, &format!("{label}: gcd agreement"));
        if !f_poly.is_zero() && !g_poly.is_zero() {
            assert_eq!(
                expected_res.is_zero(),
                mm_gcd.degree().is_some_and(|d| d >= 1),
                "{label}: resultant vanishes iff nonconstant common factor"
            );
        }

        verify_extended_gcd_case(&ring, &f_poly, &g_poly, &mut branches, &mut ctx, &label);
    }
}
