//! Integration tests for complex embeddings of algebraic number fields and
//! paired number-field elements (`FieldElement`).

#![forbid(unsafe_code)]
#![deny(clippy::float_arithmetic)]
#![allow(
    clippy::panic,
    clippy::unwrap_used,
    clippy::expect_used,
    reason = "integration tests panic with diagnostic context on failed invariants"
)]

use kalyx::algebra::factor_univariate;
use kalyx::coefficient::{CoefficientRing, NumberField, Rationals};
use kalyx::context::{CancelFlag, StorageCost};
use kalyx::number::Rational;
use kalyx::polynomial::PolynomialRing;
use kalyx::real_roots::{
    ComplexAlgebraic, FieldElement, evaluate_complex_term, evaluate_field_element,
    format_number_field, number_field_embedding, number_field_from_embedding,
    number_field_from_polynomial, resolve_number_field_embedding,
};
use kalyx::{Context, ErrorKind, Evidence, FaultKind, LimitField, LimitId, Limits, Settled, parse};

fn ctx() -> Context {
    Context::new(Limits::new(), CancelFlag::new())
}

fn poly_in(
    var: &str,
    expr: &str,
    context: &mut Context,
) -> kalyx::polynomial::Polynomial<Rationals> {
    let ring = PolynomialRing::new(Rationals, var, context).unwrap();
    let term = parse(expr, context).unwrap();
    ring.expand(&term, context).unwrap()
}

fn complex_of(expr: &str, context: &mut Context) -> ComplexAlgebraic {
    let term = parse(expr, context).unwrap();
    evaluate_complex_term(&term, context).unwrap()
}

/// Deterministic SplitMix64 PRNG for fixed-seed property tests.
struct SplitMix64(u64);

impl SplitMix64 {
    fn new(seed: u64) -> Self {
        Self(seed)
    }

    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn range_usize(&mut self, upper: usize) -> usize {
        (self.next_u64() as usize) % upper
    }

    fn small_rational(&mut self, context: &mut Context) -> Rational {
        let num = ((self.next_u64() % 9) as i64) - 4;
        let den = ((self.next_u64() % 4) as i64) + 1;
        Rational::new(num.into(), den.into(), context).unwrap()
    }
}

fn random_field_element(
    field: &NumberField,
    rng: &mut SplitMix64,
    context: &mut Context,
) -> FieldElement {
    let ring_a = PolynomialRing::new(Rationals, "a", context).unwrap();
    let deg = field.degree() as usize;
    let mut poly = ring_a.zero(context).unwrap();
    let a = ring_a.generator(context).unwrap();
    let mut a_pow = ring_a.one(context).unwrap();
    let skip_slot = if deg >= 3 {
        Some(rng.range_usize(deg))
    } else {
        None
    };
    for slot in 0..deg {
        let coeff = if deg >= 3 {
            if skip_slot == Some(slot) {
                Rational::from(0_i64)
            } else {
                let num = ((rng.next_u64() % 5) as i64) - 2;
                Rational::from(num)
            }
        } else {
            rng.small_rational(context)
        };
        let term = ring_a.constant(&coeff, context).unwrap();
        let scaled = ring_a.multiply(&term, &a_pow, context).unwrap();
        poly = ring_a.add(&poly, &scaled, context).unwrap();
        a_pow = ring_a.multiply(&a_pow, &a, context).unwrap();
    }
    let elem = field.from_polynomial(&poly, context).unwrap();
    FieldElement::new(field.clone(), elem, context).unwrap()
}

#[test]
fn number_field_embedding_selection_and_compatibility_across_degrees() {
    let mut c = ctx();

    // Degrees 1 through 6 covering both real and non-real embeddings.
    let specs: &[(&str, u64)] = &[
        ("x - 3/2", 1),
        ("x^2 - 2", 2),
        ("x^2 + 1", 2),
        ("x^3 - 2", 3),
        ("x^4 + 1", 4),
        ("x^4 - 2", 4),
        ("x^5 - 2", 5),
        ("x^6 + x^3 + 1", 6),
    ];

    for &(expr, deg) in specs {
        let mut sc = ctx();
        let p = poly_in("x", expr, &mut sc);
        let mut fields = Vec::new();
        for k in 0..deg {
            let mut kc = Context::new(
                Limits::new()
                    .with_max_work(2_000_000)
                    .with_max_integer_bits(16_384),
                CancelFlag::new(),
            );
            let f = number_field_from_polynomial(&p, k, &mut kc).unwrap();
            assert_eq!(f.degree(), deg);
            assert_eq!(f.embedding(), Some(k));
            let alpha = number_field_embedding(&f, &mut kc).unwrap();
            let resolved = resolve_number_field_embedding(&p, &alpha, &mut kc).unwrap();
            assert_eq!(resolved, k, "poly {expr} root {k}");
            let f_via_emb = number_field_from_embedding(&p, &alpha, &mut kc).unwrap();
            assert!(f.same_parent(&f_via_emb, &mut kc).unwrap());
            fields.push(f);
        }

        // Distinct embeddings of the same minimal polynomial are incompatible.
        for i in 0..fields.len() {
            for j in (i + 1)..fields.len() {
                assert!(!fields[i].same_parent(&fields[j], &mut sc).unwrap());
                assert!(!fields[j].same_parent(&fields[i], &mut sc).unwrap());
            }
        }
    }

    // Specific critical case: real root cbrt(2) of x^3 - 2 has real-root index
    // 0, but its all-complex-root `(Re, Im)` canonical index is 2!
    let p_cubic = poly_in("x", "x^3 - 2", &mut c);
    let real_cbrt2 = complex_of("root(x^3 - 2, 0)", &mut c);
    assert_eq!(
        resolve_number_field_embedding(&p_cubic, &real_cbrt2, &mut c).unwrap(),
        2
    );
    let f_cbrt2 = number_field_from_embedding(&p_cubic, &real_cbrt2, &mut c).unwrap();
    assert_eq!(f_cbrt2.embedding(), Some(2));
    assert_eq!(
        number_field_embedding(&f_cbrt2, &mut c)
            .unwrap()
            .equals(&real_cbrt2, &mut c)
            .unwrap(),
        Evidence::Proved
    );

    // Gaussian rationals: i is root 1, -i is root 0 of x^2 + 1.
    let p_gauss = poly_in("x", "x^2 + 1", &mut c);
    let i_val = complex_of("i", &mut c);
    let neg_i_val = complex_of("-i", &mut c);
    assert_eq!(
        resolve_number_field_embedding(&p_gauss, &neg_i_val, &mut c).unwrap(),
        0
    );
    assert_eq!(
        resolve_number_field_embedding(&p_gauss, &i_val, &mut c).unwrap(),
        1
    );

    // Negative: non-root embedding, reducible, repeated-factor, constant, zero,
    // out-of-range index, and unembedded field all report `OutsideDomain`.
    let one = complex_of("1", &mut c);
    assert_eq!(
        resolve_number_field_embedding(&p_gauss, &one, &mut c)
            .unwrap_err()
            .kind(),
        ErrorKind::Fault(FaultKind::OutsideDomain)
    );
    assert_eq!(
        number_field_from_embedding(&p_gauss, &one, &mut c)
            .unwrap_err()
            .kind(),
        ErrorKind::Fault(FaultKind::OutsideDomain)
    );
    for bad in ["0", "5", "x^2 - 1", "(x - 1)^2"] {
        let bp = poly_in("x", bad, &mut c);
        assert_eq!(
            number_field_from_polynomial(&bp, 0, &mut c)
                .unwrap_err()
                .kind(),
            ErrorKind::Fault(FaultKind::OutsideDomain),
            "bad poly {bad}"
        );
        assert_eq!(
            number_field_from_embedding(&bp, &one, &mut c)
                .unwrap_err()
                .kind(),
            ErrorKind::Fault(FaultKind::OutsideDomain),
            "bad poly {bad}"
        );
    }
    assert_eq!(
        number_field_from_polynomial(&p_gauss, 2, &mut c)
            .unwrap_err()
            .kind(),
        ErrorKind::Fault(FaultKind::OutsideDomain)
    );

    // Unembedded NumberField::new rejects embedding evaluation & field display.
    let ring = PolynomialRing::new(Rationals, "x", &mut c).unwrap();
    let Settled::Value(fac) = factor_univariate(&ring, &p_gauss, &mut c).unwrap() else {
        panic!("x^2 + 1 must factor");
    };
    let unembedded = NumberField::new(fac.factors()[0].certificate(), &mut c).unwrap();
    let a_unemb = unembedded.generator(&mut c).unwrap();
    assert_eq!(
        number_field_embedding(&unembedded, &mut c)
            .unwrap_err()
            .kind(),
        ErrorKind::Fault(FaultKind::OutsideDomain)
    );
    assert_eq!(
        evaluate_field_element(&unembedded, &a_unemb, &mut c)
            .unwrap_err()
            .kind(),
        ErrorKind::Fault(FaultKind::OutsideDomain)
    );
    assert_eq!(
        format_number_field(&unembedded, &mut c).unwrap_err().kind(),
        ErrorKind::Fault(FaultKind::OutsideDomain)
    );
}

#[test]
fn field_element_cross_embedding_operations_fail_with_variable_mismatch() {
    let mut c = ctx();
    let p = poly_in("x", "x^2 + 1", &mut c);
    let f0 = number_field_from_polynomial(&p, 0, &mut c).unwrap();
    let f1 = number_field_from_polynomial(&p, 1, &mut c).unwrap();

    let u0 = FieldElement::from_term(f0.clone(), &parse("a + 1", &mut c).unwrap(), &mut c).unwrap();
    let v1 = FieldElement::from_term(f1.clone(), &parse("a - 1", &mut c).unwrap(), &mut c).unwrap();
    let zero1 = FieldElement::from_term(f1, &parse("0", &mut c).unwrap(), &mut c).unwrap();

    for err in [
        u0.add(&v1, &mut c).unwrap_err(),
        u0.subtract(&v1, &mut c).unwrap_err(),
        u0.multiply(&v1, &mut c).unwrap_err(),
        u0.divide(&v1, &mut c).unwrap_err(),
        // Parent mismatch takes precedence over division by zero!
        u0.divide(&zero1, &mut c).unwrap_err(),
        u0.equals(&v1, &mut c).unwrap_err(),
    ] {
        assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::VariableMismatch));
    }
}

#[test]
fn field_element_construction_arithmetic_inversion_and_evaluation_match_reference() {
    let mut c = ctx();

    // 1. Gaussian rationals Q(i) = field(x^2 + 1, 1)
    let p_gauss = poly_in("x", "x^2 + 1", &mut c);
    let q_i = number_field_from_polynomial(&p_gauss, 1, &mut c).unwrap();
    let q_neg_i = number_field_from_polynomial(&p_gauss, 0, &mut c).unwrap();

    let a_inv =
        FieldElement::from_term(q_i.clone(), &parse("a^-1", &mut c).unwrap(), &mut c).unwrap();
    let neg_a =
        FieldElement::from_term(q_i.clone(), &parse("-a", &mut c).unwrap(), &mut c).unwrap();
    assert_eq!(a_inv.equals(&neg_a, &mut c).unwrap(), Evidence::Proved);
    assert_eq!(a_inv.is_zero(), Evidence::Refuted);

    let a_sq =
        FieldElement::from_term(q_i.clone(), &parse("a^2", &mut c).unwrap(), &mut c).unwrap();
    let neg_one = complex_of("-1", &mut c);
    assert_eq!(
        a_sq.to_complex(&mut c)
            .unwrap()
            .equals(&neg_one, &mut c)
            .unwrap(),
        Evidence::Proved
    );

    // (1 + a) * (1 - a) = 2; (1 + a)^-1 = 1/2 - 1/2*a -> 1/2 - 1/2*i in Q(i), 1/2 + 1/2*i in Q(-i)
    let one_plus_a =
        FieldElement::from_term(q_i.clone(), &parse("1 + a", &mut c).unwrap(), &mut c).unwrap();
    let one_minus_a =
        FieldElement::from_term(q_i.clone(), &parse("1 - a", &mut c).unwrap(), &mut c).unwrap();
    let prod = one_plus_a.multiply(&one_minus_a, &mut c).unwrap();
    let two = FieldElement::from_term(q_i.clone(), &parse("2", &mut c).unwrap(), &mut c).unwrap();
    assert_eq!(prod.equals(&two, &mut c).unwrap(), Evidence::Proved);

    let inv = one_plus_a.inverse(&mut c).unwrap();
    let expected_inv_val = complex_of("1/2 - 1/2*i", &mut c);
    assert_eq!(
        inv.to_complex(&mut c)
            .unwrap()
            .equals(&expected_inv_val, &mut c)
            .unwrap(),
        Evidence::Proved
    );

    let one_plus_a_conj =
        FieldElement::from_term(q_neg_i.clone(), &parse("1 + a", &mut c).unwrap(), &mut c).unwrap();
    let inv_conj = one_plus_a_conj.inverse(&mut c).unwrap();
    let expected_inv_conj_val = complex_of("1/2 + 1/2*i", &mut c);
    assert_eq!(
        inv_conj
            .to_complex(&mut c)
            .unwrap()
            .equals(&expected_inv_conj_val, &mut c)
            .unwrap(),
        Evidence::Proved
    );

    // 2. Real quadratic Q(sqrt(2)) = field(x^2 - 2, 1) and Q(-sqrt(2)) = field(x^2 - 2, 0)
    let p_sqrt2 = poly_in("x", "x^2 - 2", &mut c);
    let q_sqrt2 = number_field_from_polynomial(&p_sqrt2, 1, &mut c).unwrap();
    let q_neg_sqrt2 = number_field_from_polynomial(&p_sqrt2, 0, &mut c).unwrap();
    let elem_pos = FieldElement::from_term(
        q_sqrt2,
        &parse("(3 + 2*a) / (1 + a)", &mut c).unwrap(),
        &mut c,
    )
    .unwrap();
    let elem_neg = FieldElement::from_term(
        q_neg_sqrt2,
        &parse("(3 + 2*a) / (1 + a)", &mut c).unwrap(),
        &mut c,
    )
    .unwrap();
    let ref_pos = complex_of("(3 + 2*sqrt(2)) / (1 + sqrt(2))", &mut c);
    let ref_neg = complex_of("(3 - 2*sqrt(2)) / (1 - sqrt(2))", &mut c);
    assert_eq!(
        elem_pos
            .to_complex(&mut c)
            .unwrap()
            .equals(&ref_pos, &mut c)
            .unwrap(),
        Evidence::Proved
    );
    assert_eq!(
        elem_neg
            .to_complex(&mut c)
            .unwrap()
            .equals(&ref_neg, &mut c)
            .unwrap(),
        Evidence::Proved
    );

    // 3. Cubic Q(cbrt(2)) = field(x^3 - 2, 2) and non-real conjugate field(x^3 - 2, 1)
    let mut c3 = ctx();
    let p_cbrt2 = poly_in("x", "x^3 - 2", &mut c3);
    let q_cbrt2_real = number_field_from_polynomial(&p_cbrt2, 2, &mut c3).unwrap();
    let q_cbrt2_uhp = number_field_from_polynomial(&p_cbrt2, 1, &mut c3).unwrap();
    let elem_r = FieldElement::from_term(
        q_cbrt2_real,
        &parse("(a^2 + a + 1)^-1", &mut c3).unwrap(),
        &mut c3,
    )
    .unwrap();
    // (a - 1)*(a^2 + a + 1) = a^3 - 1 = 1, so (a^2 + a + 1)^-1 = a - 1!
    let ref_r = complex_of("root(x^3 - 2, 0) - 1", &mut c3);
    assert_eq!(
        elem_r
            .to_complex(&mut c3)
            .unwrap()
            .equals(&ref_r, &mut c3)
            .unwrap(),
        Evidence::Proved
    );
    let mut c3u = ctx();
    let elem_u = FieldElement::from_term(
        q_cbrt2_uhp,
        &parse("(a^2 + a + 1)^-1", &mut c3u).unwrap(),
        &mut c3u,
    )
    .unwrap();
    let ref_u = complex_of("croot(x^3 - 2, 1) - 1", &mut c3u);
    assert_eq!(
        elem_u
            .to_complex(&mut c3u)
            .unwrap()
            .equals(&ref_u, &mut c3u)
            .unwrap(),
        Evidence::Proved
    );

    // 4. Power 0^0 = 1 and negative power of zero -> DivisionByZero.
    let zero_i =
        FieldElement::from_term(q_i.clone(), &parse("a^2 + 1", &mut c).unwrap(), &mut c).unwrap();
    assert_eq!(zero_i.is_zero(), Evidence::Proved);
    let one_i = FieldElement::from_term(q_i.clone(), &parse("1", &mut c).unwrap(), &mut c).unwrap();
    assert_eq!(
        zero_i
            .power(0, &mut c)
            .unwrap()
            .equals(&one_i, &mut c)
            .unwrap(),
        Evidence::Proved
    );
    assert_eq!(
        zero_i.power(-1, &mut c).unwrap_err().kind(),
        ErrorKind::Fault(FaultKind::DivisionByZero)
    );
    assert_eq!(
        zero_i.inverse(&mut c).unwrap_err().kind(),
        ErrorKind::Fault(FaultKind::DivisionByZero)
    );

    // 5. Negative `from_term` checks: division by zero, unknown symbol, constant, call.
    assert_eq!(
        FieldElement::from_term(q_i.clone(), &parse("1/(a^2 + 1)", &mut c).unwrap(), &mut c)
            .unwrap_err()
            .kind(),
        ErrorKind::Fault(FaultKind::DivisionByZero)
    );
    for unknown_expr in ["x", "a + b", "y^2 + 1"] {
        let t = parse(unknown_expr, &mut c).unwrap();
        assert_eq!(
            FieldElement::from_term(q_i.clone(), &t, &mut c)
                .unwrap_err()
                .kind(),
            ErrorKind::Fault(FaultKind::UnknownSymbol),
            "expr {unknown_expr}"
        );
    }
    for domain_expr in ["i", "pi", "sin(a)", "sqrt(2)"] {
        let t = parse(domain_expr, &mut c).unwrap();
        assert_eq!(
            FieldElement::from_term(q_i.clone(), &t, &mut c)
                .unwrap_err()
                .kind(),
            ErrorKind::Fault(FaultKind::OutsideDomain),
            "expr {domain_expr}"
        );
    }
}

// D2: 1,000 fixed-seed tests verifying that complex-embedding evaluation
// commutes with field addition, subtraction, multiplication, division,
// inversion, and negation across real and non-real number fields.
#[test]
fn seeded_1000_field_element_evaluation_commutes_with_complex_arithmetic() {
    let field_defs: &[(&str, u64)] = &[
        ("x - 5/3", 0),
        ("x^2 - 2", 0),
        ("x^2 - 2", 1),
        ("x^2 + 1", 0),
        ("x^2 + 1", 1),
        ("x^2 + x + 1", 0),
        ("x^2 + x + 1", 1),
        ("x^2 - 3", 0),
        ("x^2 - 3", 1),
        ("x^2 - 2*x + 2", 0),
        ("x^2 - 2*x + 2", 1),
        ("x^3 - 2", 0),
        ("x^3 - 2", 1),
        ("x^3 - 2", 2),
    ];
    let mut fields = Vec::with_capacity(field_defs.len());
    for &(expr, k) in field_defs {
        let mut fc = ctx();
        let p = poly_in("x", expr, &mut fc);
        fields.push(number_field_from_polynomial(&p, k, &mut fc).unwrap());
    }

    let mut rng = SplitMix64::new(0xA1B2_C3D4_E5F6_0123);
    for case in 0..1_000_usize {
        let mut cc = Context::new(
            Limits::new()
                .with_max_work(500_000)
                .with_max_integer_bits(8_192),
            CancelFlag::new(),
        );
        let field = &fields[rng.range_usize(fields.len())];
        let u = random_field_element(field, &mut rng, &mut cc);
        // For degree >= 3, keep the second operand rational so the independent
        // `ComplexAlgebraic` oracle stays degree <= 3 instead of forming a
        // degree-9 composed resultant on every random pair.
        let v = if field.degree() >= 3 {
            let q = rng.small_rational(&mut cc);
            let ring_a = PolynomialRing::new(Rationals, "a", &mut cc).unwrap();
            let poly = ring_a.constant(&q, &mut cc).unwrap();
            let elem = field.from_polynomial(&poly, &mut cc).unwrap();
            FieldElement::new(field.clone(), elem, &mut cc).unwrap()
        } else {
            random_field_element(field, &mut rng, &mut cc)
        };
        let op = rng.range_usize(6);

        let fu = u.to_complex(&mut cc).unwrap();
        let fv = v.to_complex(&mut cc).unwrap();

        match op {
            0 => {
                // add
                let lhs = u.add(&v, &mut cc).unwrap().to_complex(&mut cc).unwrap();
                let rhs = fu.add(&fv, &mut cc).unwrap();
                assert_eq!(
                    lhs.equals(&rhs, &mut cc).unwrap(),
                    Evidence::Proved,
                    "case {case}: add mismatch"
                );
            }
            1 => {
                // subtract
                let lhs = u
                    .subtract(&v, &mut cc)
                    .unwrap()
                    .to_complex(&mut cc)
                    .unwrap();
                let rhs = fu.subtract(&fv, &mut cc).unwrap();
                assert_eq!(
                    lhs.equals(&rhs, &mut cc).unwrap(),
                    Evidence::Proved,
                    "case {case}: subtract mismatch"
                );
            }
            2 => {
                // multiply
                let lhs = u
                    .multiply(&v, &mut cc)
                    .unwrap()
                    .to_complex(&mut cc)
                    .unwrap();
                let rhs = fu.multiply(&fv, &mut cc).unwrap();
                assert_eq!(
                    lhs.equals(&rhs, &mut cc).unwrap(),
                    Evidence::Proved,
                    "case {case}: multiply mismatch"
                );
            }
            3 => {
                // divide (or verify both fail DivisionByZero when v == 0)
                if v.is_zero() == Evidence::Proved {
                    assert_eq!(fv.is_zero(), Evidence::Proved, "case {case}: zero check");
                    assert_eq!(
                        u.divide(&v, &mut cc).unwrap_err().kind(),
                        ErrorKind::Fault(FaultKind::DivisionByZero)
                    );
                } else {
                    let lhs = u.divide(&v, &mut cc).unwrap().to_complex(&mut cc).unwrap();
                    let rhs = fu.divide(&fv, &mut cc).unwrap();
                    assert_eq!(
                        lhs.equals(&rhs, &mut cc).unwrap(),
                        Evidence::Proved,
                        "case {case}: divide mismatch"
                    );
                }
            }
            4 => {
                // inverse
                if u.is_zero() == Evidence::Proved {
                    assert_eq!(fu.is_zero(), Evidence::Proved, "case {case}: zero check");
                    assert_eq!(
                        u.inverse(&mut cc).unwrap_err().kind(),
                        ErrorKind::Fault(FaultKind::DivisionByZero)
                    );
                } else {
                    let lhs = u.inverse(&mut cc).unwrap().to_complex(&mut cc).unwrap();
                    let rhs = fu.reciprocal(&mut cc).unwrap();
                    assert_eq!(
                        lhs.equals(&rhs, &mut cc).unwrap(),
                        Evidence::Proved,
                        "case {case}: inverse mismatch"
                    );
                }
            }
            _ => {
                // negate
                let lhs = u.negate(&mut cc).unwrap().to_complex(&mut cc).unwrap();
                let rhs = fu.negate(&mut cc).unwrap();
                assert_eq!(
                    lhs.equals(&rhs, &mut cc).unwrap(),
                    Evidence::Proved,
                    "case {case}: negate mismatch"
                );
            }
        }
    }
}

#[test]
fn number_field_and_field_element_display_determinism_and_output_bounds() {
    let mut c = ctx();
    let p_x = poly_in("x", "x^2 + 1", &mut c);
    let p_t = poly_in("t", "t^2 + 1", &mut c);
    let f_x = number_field_from_polynomial(&p_x, 1, &mut c).unwrap();
    let f_t = number_field_from_polynomial(&p_t, 1, &mut c).unwrap();

    // Exact deterministic single-line ASCII display independent of source variable.
    let mut c1 = ctx();
    let text1 = format_number_field(&f_x, &mut c1).unwrap();
    assert_eq!(text1, "field(1 + x^2, 1)");
    assert_eq!(c1.output_used(), text1.len() as u64);

    let mut c2 = ctx();
    let text2 = format_number_field(&f_t, &mut c2).unwrap();
    assert_eq!(text1, text2);
    assert_eq!(c2.output_used(), text2.len() as u64);

    // Output byte limit boundary for format_number_field.
    let needed_nf = text1.len() as u64;
    let mut c_tight = Context::new(
        Limits::new().with_max_output_bytes(needed_nf - 1),
        CancelFlag::new(),
    );
    let err = format_number_field(&f_x, &mut c_tight).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        err.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::OutputBytes)
    );
    assert_eq!(c_tight.retained(), kalyx::context::Storage::ZERO);

    let mut c_exact = Context::new(
        Limits::new().with_max_output_bytes(needed_nf),
        CancelFlag::new(),
    );
    assert_eq!(format_number_field(&f_x, &mut c_exact).unwrap(), text1);

    // FieldElement display determinism and output byte limit boundary.
    let elem = FieldElement::from_term(f_x, &parse("a^-1", &mut c).unwrap(), &mut c).unwrap();
    let mut ce1 = ctx();
    let etext1 = elem.format_display(&mut ce1).unwrap();
    assert_eq!(etext1, "field_element(field(1 + x^2, 1), -a)");
    assert_eq!(ce1.output_used(), etext1.len() as u64);

    let needed_fe = etext1.len() as u64;
    let mut ce_tight = Context::new(
        Limits::new().with_max_output_bytes(needed_fe - 1),
        CancelFlag::new(),
    );
    let e_err = elem.format_display(&mut ce_tight).unwrap_err();
    assert_eq!(e_err.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        e_err.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::OutputBytes)
    );
    assert_eq!(ce_tight.retained(), kalyx::context::Storage::ZERO);

    let mut ce_exact = Context::new(
        Limits::new().with_max_output_bytes(needed_fe),
        CancelFlag::new(),
    );
    assert_eq!(elem.format_display(&mut ce_exact).unwrap(), etext1);
}

#[test]
fn field_element_storage_and_rollback_on_failure() {
    let mut c = ctx();
    let p = poly_in("x", "x^3 - 2", &mut c);
    let f = number_field_from_polynomial(&p, 2, &mut c).unwrap();
    let elem = FieldElement::from_term(f.clone(), &parse("a^2 + 3*a - 1", &mut c).unwrap(), &mut c)
        .unwrap();
    let needed = elem.storage();
    assert_eq!(<FieldElement as StorageCost>::storage(&elem), needed);

    let mut tight_nodes = Context::new(
        Limits::new().with_max_nodes(needed.nodes - 1),
        CancelFlag::new(),
    );
    assert_eq!(
        FieldElement::new(f.clone(), elem.element().clone(), &mut tight_nodes)
            .unwrap_err()
            .exceeded()
            .unwrap()
            .id(),
        &LimitId::Field(LimitField::Nodes)
    );
    assert_eq!(tight_nodes.retained(), kalyx::context::Storage::ZERO);

    let mut tight_bytes = Context::new(
        Limits::new().with_max_storage_bytes(needed.bytes - 1),
        CancelFlag::new(),
    );
    assert_eq!(
        FieldElement::new(f.clone(), elem.element().clone(), &mut tight_bytes)
            .unwrap_err()
            .exceeded()
            .unwrap()
            .id(),
        &LimitId::Field(LimitField::StorageBytes)
    );
    assert_eq!(tight_bytes.retained(), kalyx::context::Storage::ZERO);

    // Cancelled evaluation leaves retained storage at zero.
    let flag = CancelFlag::new();
    flag.cancel();
    let mut c_cancel = Context::new(Limits::new(), flag);
    assert_eq!(
        elem.to_complex(&mut c_cancel).unwrap_err().kind(),
        ErrorKind::Cancelled
    );
    assert_eq!(c_cancel.retained(), kalyx::context::Storage::ZERO);
}
