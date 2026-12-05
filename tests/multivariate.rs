//! Integration tests of the multivariate polynomial rings and monomial
//! orders: order axioms (total order, compatibility with multiplication,
//! constant least, block elimination), FLD-R06 leading-term examples,
//! ring/dimension/syntax/limit faults, canonical normalization, `is_monic`,
//! and storage costs.

#![allow(
    clippy::expect_used,
    clippy::unwrap_used,
    clippy::panic,
    reason = "integration tests unwrap setup values and panic on failed assertions"
)]

#[allow(
    dead_code,
    reason = "the test support module also serves other integration test files"
)]
mod support;

use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering as AtomicOrdering};

use kalyx::coefficient::{CoefficientRing, PrimeField, Rationals, ResidueRing};
use kalyx::context::{CancelFlag, CancelProbe, Clock, Storage};
use kalyx::multivariate::{MonomialOrder, MultivariatePolynomial, MultivariateRing};
use kalyx::number::{Integer, Rational};
use kalyx::polynomial::PolynomialRing;
use kalyx::term::{Term, TermKind};
use kalyx::{
    Context, ErrorKind, FaultKind, LimitAmount, LimitField, LimitId, LimitScope, Limits, Span,
    parse,
};
use support::{Sequence, case};

struct FixedClock(u64);

impl Clock for FixedClock {
    fn now(&mut self) -> u64 {
        self.0
    }

    fn fork(&self) -> Box<dyn Clock> {
        Box::new(Self(self.0))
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

fn observed(limits: Limits, probe: &CountingProbe) -> Context {
    Context::with_observers(limits, Box::new(FixedClock(0)), Box::new(probe.clone()))
}

#[derive(Clone, Copy, Debug)]
struct OrderedMonomial<'a>(&'a [u32], MonomialOrder);

impl PartialEq for OrderedMonomial<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0 && self.1 == other.1
    }
}

impl Eq for OrderedMonomial<'_> {}

impl PartialOrd for OrderedMonomial<'_> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for OrderedMonomial<'_> {
    fn cmp(&self, other: &Self) -> Ordering {
        assert_eq!(self.1, other.1);
        self.1.compare_exponents(self.0, other.0)
    }
}

fn context(limits: Limits) -> Context {
    Context::new(limits, CancelFlag::new())
}

fn default_context() -> Context {
    context(Limits::new())
}

fn rational(numerator: i64, denominator: i64) -> Rational {
    let mut c = default_context();
    Rational::new(Integer::from(numerator), Integer::from(denominator), &mut c).unwrap()
}

fn random_exponents(seq: &mut Sequence, arity: usize, max_exp: i64) -> Vec<u32> {
    let mut powers = Vec::with_capacity(arity);
    for _ in 0..arity {
        powers.push(u32::try_from(seq.next_in(0, max_exp)).unwrap());
    }
    powers
}

fn add_exponents(left: &[u32], right: &[u32]) -> Vec<u32> {
    left.iter().zip(right.iter()).map(|(a, b)| a + b).collect()
}

fn assert_canonical_rationals(
    poly: &MultivariatePolynomial<Rationals>,
    order: MonomialOrder,
    n: usize,
) {
    assert_eq!(poly.monomials().len(), poly.coefficients().len());
    assert_eq!(poly.is_zero(), poly.monomials().is_empty());
    let mut max_deg = None;
    for (idx, (powers, coeff)) in poly.terms().enumerate() {
        assert_eq!(powers.len(), n);
        assert_ne!(*coeff, Rational::from(0_i64));
        let deg: u32 = powers.iter().copied().sum();
        max_deg = Some(match max_deg {
            Some(prev) if prev >= deg => prev,
            _ => deg,
        });
        if idx > 0 {
            let prev = &poly.monomials()[idx - 1];
            assert_eq!(order.compare_exponents(prev, powers), Ordering::Less);
        }
    }
    assert_eq!(poly.total_degree(), max_deg);
    if poly.is_zero() {
        assert_eq!(poly.leading_term(), None);
    } else {
        let last = poly.monomials().len() - 1;
        assert_eq!(
            poly.leading_term(),
            Some((
                poly.monomials()[last].as_slice(),
                &poly.coefficients()[last]
            ))
        );
    }
}

fn assert_strict_total_order_triple(a: &[u32], b: &[u32], c: &[u32], order: MonomialOrder) {
    let ma = OrderedMonomial(a, order);
    let mb = OrderedMonomial(b, order);
    let mc = OrderedMonomial(c, order);

    // Irreflexivity and Eq/PartialOrd/Ord consistency.
    for slice in [a, b, c] {
        let copy = slice.to_vec();
        let x = OrderedMonomial(slice, order);
        let y = OrderedMonomial(&copy, order);
        assert!(!(x < y));
        assert!(!(x > y));
        assert!(x <= y);
        assert!(x >= y);
        assert_eq!(x.cmp(&y), Ordering::Equal);
        assert_eq!(x.partial_cmp(&y), Some(Ordering::Equal));
    }

    // Trichotomy and asymmetry for every ordered pair.
    for (left, right) in [(ma, mb), (mb, mc), (ma, mc)] {
        let ord = left.cmp(&right);
        assert_eq!(left.partial_cmp(&right), Some(ord));
        assert_eq!(right.cmp(&left), ord.reverse());
        assert_eq!(ord == Ordering::Equal, left == right);
        let lt = left < right;
        let eq = left == right;
        let gt = left > right;
        assert_eq!(u8::from(lt) + u8::from(eq) + u8::from(gt), 1);
        assert_eq!(lt, ord == Ordering::Less);
        assert_eq!(gt, ord == Ordering::Greater);
        if lt {
            assert!(!(right < left));
        }
        if gt {
            assert!(!(right > left));
        }
    }

    // Transitivity across all permutations of (ma, mb, mc).
    let items = [ma, mb, mc];
    for i in 0..3 {
        for j in 0..3 {
            for k in 0..3 {
                if items[i] < items[j] && items[j] < items[k] {
                    assert!(items[i] < items[k]);
                }
                if items[i] <= items[j] && items[j] <= items[k] {
                    assert!(items[i] <= items[k]);
                }
            }
        }
    }
}

#[derive(Clone, Copy)]
enum OrderCase {
    Fixed(MonomialOrder),
    BlockAtArity,
}

#[test]
fn monomial_orders_satisfy_total_order_compatibility_least_and_elimination() {
    // Structural Eq / PartialOrd / Ord consistency on MonomialOrder itself:
    // Block(0) and Block(n) are structurally distinct from GradedReverseLex.
    let distinct_orders = [
        MonomialOrder::Lex,
        MonomialOrder::GradedLex,
        MonomialOrder::GradedReverseLex,
        MonomialOrder::block(0),
        MonomialOrder::block(1),
        MonomialOrder::block(2),
        MonomialOrder::block(5),
    ];
    for (i, &left) in distinct_orders.iter().enumerate() {
        for (j, &right) in distinct_orders.iter().enumerate() {
            assert_eq!(left == right, i == j);
            assert_eq!(left.partial_cmp(&right), Some(left.cmp(&right)));
            assert_eq!(left.cmp(&right) == Ordering::Equal, i == j);
            assert_eq!(left.cmp(&right), right.cmp(&left).reverse());
        }
    }
    assert_ne!(MonomialOrder::block(0), MonomialOrder::GradedReverseLex);
    assert_ne!(MonomialOrder::block(3), MonomialOrder::GradedReverseLex);

    let mut seq = Sequence::new(0x5EED_A110_0000_0001);
    let cases = [
        ("lex", OrderCase::Fixed(MonomialOrder::Lex), 0_i64),
        ("grlex", OrderCase::Fixed(MonomialOrder::GradedLex), 0),
        (
            "grevlex",
            OrderCase::Fixed(MonomialOrder::GradedReverseLex),
            0,
        ),
        ("block(0)", OrderCase::Fixed(MonomialOrder::block(0)), 0),
        ("block(1)", OrderCase::Fixed(MonomialOrder::block(1)), 1),
        ("block(2)", OrderCase::Fixed(MonomialOrder::block(2)), 2),
        ("block(n)", OrderCase::BlockAtArity, 0),
    ];

    for (label, order_case, min_arity) in cases {
        for index in 0..1_000 {
            let arity = usize::try_from(seq.next_in(min_arity, 5)).unwrap();
            let order = match order_case {
                OrderCase::Fixed(order) => order,
                OrderCase::BlockAtArity => MonomialOrder::block(arity),
            };
            let a = random_exponents(&mut seq, arity, 12);
            let b = random_exponents(&mut seq, arity, 12);
            let c = random_exponents(&mut seq, arity, 12);
            let zero = vec![0_u32; arity];

            case(format!("{label} n={arity} case {index}"), || {
                // Strict total order: irreflexivity, asymmetry, transitivity, trichotomy,
                // and Eq / PartialOrd / Ord consistency.
                assert_strict_total_order_triple(&a, &b, &c, order);

                // Compatibility with multiplication: m1 < m2 => m1 + m3 < m2 + m3.
                let ab = order.compare_exponents(&a, &b);
                let ac_mul = add_exponents(&a, &c);
                let bc_mul = add_exponents(&b, &c);
                let mul_ord = order.compare_exponents(&ac_mul, &bc_mul);
                assert_eq!(mul_ord, ab);
                if ab == Ordering::Less {
                    assert!(OrderedMonomial(&ac_mul, order) < OrderedMonomial(&bc_mul, order));
                }

                // Constant monomial is least: zero <= m, and strict zero < m when nonzero.
                for m in [&a, &b, &c] {
                    let ord_zero = order.compare_exponents(&zero, m);
                    if *m == zero {
                        assert_eq!(ord_zero, Ordering::Equal);
                        assert!(OrderedMonomial(&zero, order) <= OrderedMonomial(m, order));
                    } else {
                        assert_eq!(ord_zero, Ordering::Less);
                        assert!(OrderedMonomial(&zero, order) < OrderedMonomial(m, order));
                    }
                }

                // Block elimination and agreement of block(0) / block(n) with grevlex.
                if let MonomialOrder::Block { first, .. } = order {
                    let a_has_first = a[..first].iter().any(|&e| e > 0);
                    let b_has_first = b[..first].iter().any(|&e| e > 0);
                    if a_has_first && !b_has_first {
                        assert!(OrderedMonomial(&b, order) < OrderedMonomial(&a, order));
                    }
                    if b_has_first && !a_has_first {
                        assert!(OrderedMonomial(&a, order) < OrderedMonomial(&b, order));
                    }
                    if first > 0 {
                        let mut hi = random_exponents(&mut seq, arity, 8);
                        if hi[..first].iter().all(|&e| e == 0) {
                            let pos = seq.index(first);
                            hi[pos] = 1;
                        }
                        let mut lo = random_exponents(&mut seq, arity, 20);
                        for slot in &mut lo[..first] {
                            *slot = 0;
                        }
                        assert!(OrderedMonomial(&lo, order) < OrderedMonomial(&hi, order));
                    }
                    assert_eq!(
                        MonomialOrder::block(0).compare_exponents(&a, &b),
                        MonomialOrder::GradedReverseLex.compare_exponents(&a, &b)
                    );
                    assert_eq!(
                        MonomialOrder::block(arity).compare_exponents(&a, &b),
                        MonomialOrder::GradedReverseLex.compare_exponents(&a, &b)
                    );
                }
            });
        }
    }

    // Ring normalization orders monomials consistently with `compare_exponents` across orders.
    let mut c = default_context();
    for (order, vars) in [
        (MonomialOrder::Lex, &["x", "y", "z"][..]),
        (MonomialOrder::GradedLex, &["x", "y", "z"][..]),
        (MonomialOrder::GradedReverseLex, &["x", "y", "z"][..]),
        (MonomialOrder::block(0), &["x", "y", "z"][..]),
        (MonomialOrder::block(1), &["x", "y", "z"][..]),
        (MonomialOrder::block(3), &["x", "y", "z"][..]),
    ] {
        let ring = MultivariateRing::new(Rationals, vars, order, &mut c).unwrap();
        let poly = ring
            .from_terms(
                &[
                    (&[0, 3, 0], Rational::from(1_i64)),
                    (&[1, 0, 2], Rational::from(1_i64)),
                    (&[0, 2, 1], Rational::from(1_i64)),
                    (&[2, 0, 0], Rational::from(1_i64)),
                ],
                &mut c,
            )
            .unwrap();
        assert_canonical_rationals(&poly, order, 3);
    }

    // Large exponents whose sum exceeds u32::MAX compare without overflowing.
    let large_a = [u32::MAX, 0];
    let large_b = [u32::MAX - 1, 1];
    assert_eq!(
        MonomialOrder::GradedLex.compare_exponents(&large_a, &large_b),
        Ordering::Greater
    );
    assert_eq!(
        MonomialOrder::GradedReverseLex.compare_exponents(&large_a, &large_b),
        Ordering::Greater
    );
    let bigger = [u32::MAX, 2];
    assert_eq!(
        MonomialOrder::GradedLex.compare_exponents(&large_a, &bigger),
        Ordering::Less
    );
    assert_eq!(
        MonomialOrder::GradedReverseLex.compare_exponents(&large_a, &bigger),
        Ordering::Less
    );
}

#[test]
fn fld_r06_leading_term_examples_match_expected() {
    let mut c = default_context();
    let one = Rational::from(1_i64);
    let x2: &[u32] = &[2, 0, 0];
    let xz2: &[u32] = &[1, 0, 2];
    let y2z: &[u32] = &[0, 2, 1];

    // x^2 + x z^2 + y^2 z in Q[x, y, z]: leading term is x^2 (lex), x z^2 (grlex), y^2 z (grevlex).
    for (order, expected_lead, expected_monomials) in [
        (MonomialOrder::Lex, x2, [y2z, xz2, x2]),
        (MonomialOrder::GradedLex, xz2, [x2, y2z, xz2]),
        (MonomialOrder::GradedReverseLex, y2z, [x2, xz2, y2z]),
    ] {
        let ring = MultivariateRing::new(Rationals, &["x", "y", "z"], order, &mut c).unwrap();
        let poly = ring
            .from_terms(
                &[(x2, one.clone()), (xz2, one.clone()), (y2z, one.clone())],
                &mut c,
            )
            .unwrap();
        assert_canonical_rationals(&poly, order, 3);
        assert_eq!(poly.leading_term(), Some((expected_lead, &one)));
        assert_eq!(poly.total_degree(), Some(3));
        let got_monomials: Vec<&[u32]> = poly.terms().map(|(m, _)| m).collect();
        assert_eq!(got_monomials, expected_monomials);
        let reversed: Vec<&[u32]> = poly.terms().rev().map(|(m, _)| m).collect();
        assert_eq!(
            reversed,
            [
                expected_monomials[2],
                expected_monomials[1],
                expected_monomials[0]
            ]
        );
    }

    // x y + x z^2 + y^4 in Q[x, y, z] under block(1): leading term is x z^2.
    let xy: &[u32] = &[1, 1, 0];
    let y4: &[u32] = &[0, 4, 0];
    let block1 = MonomialOrder::block(1);
    let ring = MultivariateRing::new(Rationals, &["x", "y", "z"], block1, &mut c).unwrap();
    let poly = ring
        .from_terms(
            &[(xy, one.clone()), (xz2, one.clone()), (y4, one.clone())],
            &mut c,
        )
        .unwrap();
    assert_canonical_rationals(&poly, block1, 3);
    assert_eq!(poly.leading_term(), Some((xz2, &one)));
    assert_eq!(poly.total_degree(), Some(4));
    let got_monomials: Vec<&[u32]> = poly.terms().map(|(m, _)| m).collect();
    assert_eq!(got_monomials, [y4, xy, xz2]);

    // Ordering determines leading term and `is_monic`: x - 2y^2 is monic under Lex
    // (leading term x), NOT monic under GradedLex (leading term -2y^2).
    let minus_two = Rational::from(-2_i64);
    for (order, expected_lead_powers, expected_lead_coeff, expected_monic) in [
        (MonomialOrder::Lex, &[1_u32, 0][..], &one, true),
        (MonomialOrder::GradedLex, &[0_u32, 2][..], &minus_two, false),
    ] {
        let ring = MultivariateRing::new(Rationals, &["x", "y"], order, &mut c).unwrap();
        let poly = ring
            .from_terms(
                &[(&[1, 0], one.clone()), (&[0, 2], minus_two.clone())],
                &mut c,
            )
            .unwrap();
        assert_canonical_rationals(&poly, order, 2);
        assert_eq!(
            poly.leading_term(),
            Some((expected_lead_powers, expected_lead_coeff))
        );
        assert_eq!(ring.is_monic(&poly, &mut c).unwrap(), expected_monic);
    }
}

#[test]
fn multivariate_ring_and_dimension_faults_report_expected_kinds() {
    let mut c = default_context();

    // Block split > n fails with Fault(OutsideDomain) without span and without charging work,
    // even when a variable name is invalid (block check precedes name validation).
    let work_before = c.work_used();
    let err =
        MultivariateRing::new(Rationals, &["x", "y"], MonomialOrder::block(3), &mut c).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
    assert_eq!(err.span(), None);
    assert_eq!(c.work_used(), work_before);

    let err = MultivariateRing::new(Rationals, &[], MonomialOrder::block(1), &mut c).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
    assert_eq!(err.span(), None);

    let err =
        MultivariateRing::new(Rationals, &["1x"], MonomialOrder::block(2), &mut c).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
    assert_eq!(err.span(), None);
    assert_eq!(c.work_used(), work_before);

    // Block split == n and 0 variables succeed.
    assert!(MultivariateRing::new(Rationals, &[], MonomialOrder::block(0), &mut c).is_ok());
    assert!(MultivariateRing::new(Rationals, &["x", "y"], MonomialOrder::block(2), &mut c).is_ok());

    // Malformed names fail with Fault(Syntax) and exact span.
    for (bad, expected_span) in [
        ("", Span::new(0, 0)),
        ("1x", Span::new(0, 1)),
        ("x y", Span::new(1, 2)),
        ("x-y", Span::new(1, 2)),
        ("é", Span::new(0, 2)),
    ] {
        let err =
            MultivariateRing::new(Rationals, &["x", bad], MonomialOrder::Lex, &mut c).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::Syntax), "{bad:?}");
        assert_eq!(err.span(), expected_span, "{bad:?}");
    }

    // Reserved names fail with Fault(Unsupported) and exact span.
    for (reserved, expected_span) in [
        ("pi", Span::new(0, 2)),
        ("i", Span::new(0, 1)),
        ("undefined", Span::new(0, 9)),
    ] {
        let err = MultivariateRing::new(Rationals, &["x", reserved], MonomialOrder::Lex, &mut c)
            .unwrap_err();
        assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::Unsupported));
        assert_eq!(err.span(), expected_span);
    }

    // Repeated names fail with Fault(Syntax) without a span; in ["x", "x", "pi"]
    // the repeated "x" fails before the reserved "pi", whereas in ["x", "pi", "x"]
    // the reserved "pi" fails first with Fault(Unsupported) and its span.
    let err = MultivariateRing::new(Rationals, &["x", "x", "pi"], MonomialOrder::Lex, &mut c)
        .unwrap_err();
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::Syntax));
    assert_eq!(err.span(), None);

    let err = MultivariateRing::new(Rationals, &["x", "pi", "x"], MonomialOrder::Lex, &mut c)
        .unwrap_err();
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::Unsupported));
    assert_eq!(err.span(), Span::new(0, 2));

    // Variable names are case-sensitive.
    let case_ring =
        MultivariateRing::new(Rationals, &["x", "X"], MonomialOrder::Lex, &mut c).unwrap();
    assert_eq!(case_ring.variables(), &["x", "X"]);

    // Wrong exponent vector length in `from_terms` fails with Fault(OutsideDomain).
    let ring = MultivariateRing::new(Rationals, &["x", "y"], MonomialOrder::Lex, &mut c).unwrap();
    for bad_powers in [&[1_u32][..], &[1_u32, 2, 3][..], &[][..]] {
        let err = ring
            .from_terms(&[(bad_powers, Rational::from(1_i64))], &mut c)
            .unwrap_err();
        assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
        assert_eq!(err.span(), None);
    }
    let zero_var = MultivariateRing::new(Rationals, &[], MonomialOrder::Lex, &mut c).unwrap();
    let err = zero_var
        .from_terms(&[(&[0_u32], Rational::from(1_i64))], &mut c)
        .unwrap_err();
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
    assert_eq!(err.span(), None);

    // `generator` index >= n fails with Fault(OutsideDomain).
    let err = ring.generator(2, &mut c).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
    assert_eq!(err.span(), None);
    let err = zero_var.generator(0, &mut c).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
    assert_eq!(err.span(), None);

    // `evaluate` value count != n fails with Fault(OutsideDomain) before any charge.
    let poly_xy = ring
        .from_terms(&[(&[1, 1], Rational::from(2_i64))], &mut c)
        .unwrap();
    let poly_const = zero_var.constant(&Rational::from(5_i64), &mut c).unwrap();
    for (bad_ring, bad_poly, bad_values) in [
        (&ring, &poly_xy, &[Rational::from(1_i64)][..]),
        (&ring, &poly_xy, &[][..]),
        (
            &ring,
            &poly_xy,
            &[
                Rational::from(1_i64),
                Rational::from(2_i64),
                Rational::from(3_i64),
            ][..],
        ),
        (&zero_var, &poly_const, &[Rational::from(1_i64)][..]),
    ] {
        let mut c_zero_work = context(Limits::new().with_max_work(0));
        let err = bad_ring
            .evaluate(bad_poly, bad_values, &mut c_zero_work)
            .unwrap_err();
        assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
        assert_eq!(err.span(), None);
        assert_eq!(c_zero_work.work_used(), 0);
    }

    // Ring limit checks: exact vs one-below for max_nodes, max_input_bytes, and max_work,
    // leaving Context::retained() unchanged on failure.
    let held = Storage::new(2, 11);

    let mut c_nodes_ok = context(Limits::new().with_max_nodes(2));
    assert!(
        MultivariateRing::new(Rationals, &["x", "y"], MonomialOrder::Lex, &mut c_nodes_ok).is_ok()
    );

    let mut c_nodes = context(Limits::new().with_max_nodes(2));
    let token = c_nodes.reserve(Storage::new(1, 3)).unwrap();
    let retained_before = c_nodes.retained();
    let err = MultivariateRing::new(Rationals, &["x", "y"], MonomialOrder::Lex, &mut c_nodes)
        .unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ResourceLimit);
    let exceeded = err.exceeded().unwrap();
    assert_eq!(exceeded.id(), &LimitId::Field(LimitField::Nodes));
    assert_eq!(exceeded.allowed(), 2);
    assert_eq!(exceeded.amount(), LimitAmount::Required(3));
    assert_eq!(c_nodes.work_used(), 0);
    assert_eq!(c_nodes.retained(), retained_before);
    c_nodes.release(token);

    let mut c_bytes_ok = context(Limits::new().with_max_input_bytes(4));
    assert!(
        MultivariateRing::new(
            Rationals,
            &["ab", "cd"],
            MonomialOrder::Lex,
            &mut c_bytes_ok
        )
        .is_ok()
    );

    let mut c_bytes = context(Limits::new().with_max_input_bytes(3));
    let token = c_bytes.reserve(held).unwrap();
    let retained_before = c_bytes.retained();
    let err = MultivariateRing::new(Rationals, &["ab", "cd"], MonomialOrder::Lex, &mut c_bytes)
        .unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ResourceLimit);
    let exceeded = err.exceeded().unwrap();
    assert_eq!(exceeded.id(), &LimitId::Field(LimitField::InputBytes));
    assert_eq!(exceeded.allowed(), 3);
    assert_eq!(exceeded.amount(), LimitAmount::Required(4));
    assert_eq!(c_bytes.retained(), retained_before);
    c_bytes.release(token);

    // Empty ring charges 1 + 0 = 1 work unit.
    let mut c_empty_ok = context(Limits::new().with_max_work(1));
    assert!(MultivariateRing::new(Rationals, &[], MonomialOrder::Lex, &mut c_empty_ok).is_ok());
    assert_eq!(c_empty_ok.work_used(), 1);
    let mut c_empty_short = context(Limits::new().with_max_work(0));
    let err =
        MultivariateRing::new(Rationals, &[], MonomialOrder::Lex, &mut c_empty_short).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        err.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::Work)
    );

    // ["ab", "c"] charges 1 + (2 + 1) + (1 + 1) = 6 work units.
    let mut c_exact = context(Limits::new().with_max_work(6));
    assert!(
        MultivariateRing::new(Rationals, &["ab", "c"], MonomialOrder::Lex, &mut c_exact).is_ok()
    );
    assert_eq!(c_exact.work_used(), 6);
    let mut c_short = context(Limits::new().with_max_work(5));
    let token = c_short.reserve(held).unwrap();
    let retained_before = c_short.retained();
    let err = MultivariateRing::new(Rationals, &["ab", "c"], MonomialOrder::Lex, &mut c_short)
        .unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        err.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::Work)
    );
    assert_eq!(c_short.retained(), retained_before);
    c_short.release(token);

    // Total degree at exact max_exponent passes; one above fails with ResourceLimit(Exponent).
    let mut c_exp_ok = context(Limits::new().with_max_exponent(6));
    assert!(
        ring.from_terms(&[(&[3, 3], Rational::from(1_i64))], &mut c_exp_ok)
            .is_ok()
    );
    let mut c_exp = context(Limits::new().with_max_exponent(5));
    let err = ring
        .from_terms(&[(&[3, 3], Rational::from(1_i64))], &mut c_exp)
        .unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ResourceLimit);
    let exceeded = err.exceeded().unwrap();
    assert_eq!(exceeded.id(), &LimitId::Field(LimitField::Exponent));
    assert_eq!(exceeded.allowed(), 5);
    assert_eq!(exceeded.amount(), LimitAmount::Required(6));

    // When max_exponent > u32::MAX, effective allowed bound is u32::MAX.
    let mut c_u32 = context(Limits::new().with_max_exponent(u64::from(u32::MAX) + 10));
    let err = ring
        .from_terms(&[(&[u32::MAX, 1], Rational::from(1_i64))], &mut c_u32)
        .unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ResourceLimit);
    let exceeded = err.exceeded().unwrap();
    assert_eq!(exceeded.id(), &LimitId::Field(LimitField::Exponent));
    assert_eq!(exceeded.allowed(), u64::from(u32::MAX));
    assert_eq!(
        exceeded.amount(),
        LimitAmount::Required(u64::from(u32::MAX) + 1)
    );

    // `from_terms` exact limits (work, nodes, storage bytes), one-below failures, and
    // cancellation at every charge point leave `Context::retained()` unchanged.
    let sample_terms = [
        (&[2_u32, 0][..], Rational::from(3_i64)),
        (&[0_u32, 1][..], Rational::from(1_i64)),
        (&[1_u32, 1][..], Rational::from(2_i64)),
        (&[1_u32, 1][..], Rational::from(-2_i64)),
        (&[2_u32, 0][..], Rational::from(4_i64)),
    ];
    let probe = CountingProbe::never();
    let mut measure_ctx = observed(Limits::new(), &probe);
    let token = measure_ctx.reserve(held).unwrap();
    let retained_before = measure_ctx.retained();
    let sample_poly = ring.from_terms(&sample_terms, &mut measure_ctx).unwrap();
    assert_eq!(measure_ctx.retained(), retained_before);
    measure_ctx.release(token);
    let needed_work = measure_ctx.work_used();
    let points = probe.polls();
    assert!(points > 0);

    // Exact work and storage limits succeed while holding `held`, and one below each fails
    // without changing `Context::retained()`.
    let poly_storage = ring.storage(&sample_poly);
    let exact_nodes = held.nodes + poly_storage.nodes.max(sample_terms.len() as u64);
    let exact_bytes = held.bytes + poly_storage.bytes;
    let exact_limits = Limits::new()
        .with_max_work(needed_work)
        .with_max_nodes(exact_nodes)
        .with_max_storage_bytes(exact_bytes);

    let mut c_exact_terms = context(exact_limits);
    let token = c_exact_terms.reserve(held).unwrap();
    let ok_poly = ring.from_terms(&sample_terms, &mut c_exact_terms).unwrap();
    assert_eq!(ok_poly.monomials(), sample_poly.monomials());
    assert_eq!(ok_poly.coefficients(), sample_poly.coefficients());
    assert_eq!(c_exact_terms.work_used(), needed_work);
    assert_eq!(c_exact_terms.retained(), held);
    c_exact_terms.release(token);

    for (tight_limits, expected_field) in [
        (
            exact_limits.with_max_work(needed_work - 1),
            LimitField::Work,
        ),
        (
            exact_limits.with_max_nodes(exact_nodes - 1),
            LimitField::Nodes,
        ),
        (
            exact_limits.with_max_storage_bytes(exact_bytes - 1),
            LimitField::StorageBytes,
        ),
    ] {
        let mut c_tight = context(tight_limits);
        let token = c_tight.reserve(held).unwrap();
        let retained_before = c_tight.retained();
        let err = ring.from_terms(&sample_terms, &mut c_tight).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::ResourceLimit);
        assert_eq!(
            err.exceeded().unwrap().id(),
            &LimitId::Field(expected_field)
        );
        assert_eq!(c_tight.retained(), retained_before);
        c_tight.release(token);
    }

    // Cancellation via `CancelFlag` and via `CountingProbe` at every charge point `1..=K`.
    let flag = CancelFlag::new();
    flag.cancel();
    let mut c_flagged = Context::new(Limits::new(), flag);
    let token = c_flagged.reserve(held).unwrap();
    let retained_before = c_flagged.retained();
    let err = ring.from_terms(&sample_terms, &mut c_flagged).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::Cancelled);
    assert_eq!(c_flagged.retained(), retained_before);
    c_flagged.release(token);

    for k in 1..=points {
        let point_probe = CountingProbe::after(k - 1);
        let mut c_point = observed(Limits::new(), &point_probe);
        let token = c_point.reserve(held).unwrap();
        let retained_before = c_point.retained();
        let err = ring.from_terms(&sample_terms, &mut c_point).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::Cancelled, "charge point {k}");
        assert_eq!(point_probe.polls(), k, "charge point {k}");
        assert_eq!(c_point.retained(), retained_before, "charge point {k}");
        assert!(c_point.work_used() < needed_work, "charge point {k}");
        c_point.release(token);
    }
}

#[test]
fn multivariate_canonical_forms_normalization_is_monic_and_storage_hold() {
    let mut c = default_context();

    // Builders and normalization over Q.
    let ring =
        MultivariateRing::new(Rationals, &["x", "y", "z"], MonomialOrder::Lex, &mut c).unwrap();
    assert_eq!(ring.order(), MonomialOrder::Lex);
    assert_eq!(ring.variables(), &["x", "y", "z"]);

    let zero = ring.zero(&mut c).unwrap();
    assert!(zero.is_zero());
    assert_eq!(zero.total_degree(), None);
    assert_eq!(zero.leading_term(), None);
    assert!(!ring.is_monic(&zero, &mut c).unwrap());

    let zero_const = ring.constant(&Rational::from(0_i64), &mut c).unwrap();
    assert!(zero_const.is_zero());

    let one = ring.one(&mut c).unwrap();
    assert!(!one.is_zero());
    assert_eq!(one.total_degree(), Some(0));
    assert_eq!(
        one.leading_term(),
        Some(([0_u32, 0, 0].as_slice(), &Rational::from(1_i64)))
    );
    assert!(ring.is_monic(&one, &mut c).unwrap());

    let y = ring.generator(1, &mut c).unwrap();
    assert_eq!(
        y.leading_term(),
        Some(([0_u32, 1, 0].as_slice(), &Rational::from(1_i64)))
    );
    assert!(ring.is_monic(&y, &mut c).unwrap());

    // MVP-R03 normalization example under lex: x z^2, x^2, y^2 z, x^2 -> y^2 z, x z^2, 2 x^2.
    let norm = ring
        .from_terms(
            &[
                (&[1, 0, 2], Rational::from(1_i64)),
                (&[2, 0, 0], Rational::from(1_i64)),
                (&[0, 2, 1], Rational::from(1_i64)),
                (&[2, 0, 0], Rational::from(1_i64)),
            ],
            &mut c,
        )
        .unwrap();
    assert_canonical_rationals(&norm, MonomialOrder::Lex, 3);
    assert_eq!(
        norm.monomials(),
        &[vec![0, 2, 1], vec![1, 0, 2], vec![2, 0, 0]]
    );
    assert_eq!(
        norm.coefficients(),
        &[
            Rational::from(1_i64),
            Rational::from(1_i64),
            Rational::from(2_i64),
        ]
    );
    assert!(!ring.is_monic(&norm, &mut c).unwrap());

    // Cancelling terms leave the zero polynomial.
    let cancelled = ring
        .from_terms(
            &[
                (&[1, 1, 0], Rational::from(3_i64)),
                (&[1, 1, 0], Rational::from(-3_i64)),
            ],
            &mut c,
        )
        .unwrap();
    assert!(cancelled.is_zero());

    // Monic depends on the order: x - 2y^2 is monic under lex, not under grlex.
    let ring_lex =
        MultivariateRing::new(Rationals, &["x", "y"], MonomialOrder::Lex, &mut c).unwrap();
    let ring_grlex =
        MultivariateRing::new(Rationals, &["x", "y"], MonomialOrder::GradedLex, &mut c).unwrap();
    let p_lex = ring_lex
        .from_terms(
            &[
                (&[1, 0], Rational::from(1_i64)),
                (&[0, 2], Rational::from(-2_i64)),
            ],
            &mut c,
        )
        .unwrap();
    let p_grlex = ring_grlex
        .from_terms(
            &[
                (&[1, 0], Rational::from(1_i64)),
                (&[0, 2], Rational::from(-2_i64)),
            ],
            &mut c,
        )
        .unwrap();
    assert!(ring_lex.is_monic(&p_lex, &mut c).unwrap());
    assert!(!ring_grlex.is_monic(&p_grlex, &mut c).unwrap());

    // MVP-R04 over F_5: 3xy + 2xy vanishes mod 5.
    let f5 = PrimeField::new(5, &mut c).unwrap();
    let ring_f5 = MultivariateRing::new(f5, &["x", "y"], MonomialOrder::Lex, &mut c).unwrap();
    let three = f5.from_integer(&Integer::from(3_i64), &mut c).unwrap();
    let two = f5.from_integer(&Integer::from(2_i64), &mut c).unwrap();
    let vanished = ring_f5
        .from_terms(&[(&[1, 1], three), (&[1, 1], two)], &mut c)
        .unwrap();
    assert!(vanished.is_zero());

    // Zero polynomial is not monic even over the zero ring Z/1.
    let z1 = ResidueRing::new(&Integer::from(1_i64), &mut c).unwrap();
    let ring_z1 = MultivariateRing::new(z1, &["x"], MonomialOrder::Lex, &mut c).unwrap();
    let one_z1 = ring_z1.one(&mut c).unwrap();
    assert!(one_z1.is_zero());
    assert!(!ring_z1.is_monic(&one_z1, &mut c).unwrap());

    // Storage formula checks:
    // 1) n = 0: zero is (1, 4), nonzero constant c is measure(c).
    let ring0 = MultivariateRing::new(Rationals, &[], MonomialOrder::Lex, &mut c).unwrap();
    assert_eq!(
        ring0.storage(&ring0.zero(&mut c).unwrap()),
        Storage::new(1, 4)
    );
    let half = rational(1, 2);
    // rb(1/2) = |1| + |2| + 3 = 1 + 2 + 3 = 6.
    assert_eq!(
        ring0.storage(&ring0.constant(&half, &mut c).unwrap()),
        Storage::new(1, 6)
    );

    // 2) n = 1: matches PolynomialRing::storage term for term.
    let uni = PolynomialRing::new(Rationals, "alpha", &mut c).unwrap();
    let multi1 = MultivariateRing::new(Rationals, &["alpha"], MonomialOrder::Lex, &mut c).unwrap();
    assert_eq!(
        multi1.storage(&multi1.zero(&mut c).unwrap()),
        uni.storage(&uni.zero(&mut c).unwrap())
    );
    assert_eq!(
        multi1.storage(&multi1.constant(&half, &mut c).unwrap()),
        uni.storage(&uni.constant(&half, &mut c).unwrap())
    );
    let uni_x = uni.generator(&mut c).unwrap();
    let uni_x3 = uni.power(&uni_x, 3, &mut c).unwrap();
    let uni_c = uni.constant(&half, &mut c).unwrap();
    let uni_sum = uni.add(&uni_c, &uni_x3, &mut c).unwrap();
    let multi_sum = multi1
        .from_terms(
            &[(&[0], half.clone()), (&[3], Rational::from(1_i64))],
            &mut c,
        )
        .unwrap();
    assert_eq!(multi1.storage(&multi_sum), uni.storage(&uni_sum));

    // 3) Multivariate storage with distinct variable name lengths:
    // ring in ["alpha" (5), "b" (1)].
    let ring2 =
        MultivariateRing::new(Rationals, &["alpha", "b"], MonomialOrder::Lex, &mut c).unwrap();
    // Constant 1/2: (1, 6) + (0, 5 + 1) = (1, 12).
    assert_eq!(
        ring2.storage(&ring2.constant(&half, &mut c).unwrap()),
        Storage::new(1, 12)
    );
    // Term (1/2) * alpha^2 * b:
    // coeff (1, 6) + alpha^2 (4, 5 + |2| + 12 = 19) + b^1 (2, 1 + 4 = 5) = (7, 30).
    let term_poly = ring2
        .from_terms(&[(&[2, 1], half.clone())], &mut c)
        .unwrap();
    assert_eq!(ring2.storage(&term_poly), Storage::new(7, 30));

    // Admission against storage limits at scope Value.
    let mut c_nodes = context(Limits::new().with_max_nodes(6));
    let err = ring2
        .from_terms(&[(&[2, 1], half.clone())], &mut c_nodes)
        .unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ResourceLimit);
    let exceeded = err.exceeded().unwrap();
    assert_eq!(exceeded.id(), &LimitId::Field(LimitField::Nodes));
    assert_eq!(exceeded.scope(), Some(LimitScope::Value));
    assert_eq!(exceeded.amount(), LimitAmount::Required(7));

    let mut c_bytes = context(Limits::new().with_max_storage_bytes(29));
    let err = ring2
        .from_terms(&[(&[2, 1], half)], &mut c_bytes)
        .unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ResourceLimit);
    let exceeded = err.exceeded().unwrap();
    assert_eq!(exceeded.id(), &LimitId::Field(LimitField::StorageBytes));
    assert_eq!(exceeded.scope(), Some(LimitScope::Value));
    assert_eq!(exceeded.amount(), LimitAmount::Required(30));
}

fn check_generic_ring_ops<K>(ring: &MultivariateRing<K>, c: &mut Context)
where
    K: CoefficientRing<Undecided = std::convert::Infallible>,
{
    let zero = ring.zero(c).unwrap();
    let one = ring.one(c).unwrap();
    let x = ring.generator(0, c).unwrap();
    let y = ring.generator(1, c).unwrap();
    let sum = ring.add(&x, &y, c).unwrap();
    let diff = ring.subtract(&x, &y, c).unwrap();
    let prod = ring.multiply(&sum, &diff, c).unwrap();
    let x2 = ring.multiply(&x, &x, c).unwrap();
    let y2 = ring.multiply(&y, &y, c).unwrap();
    let expected = ring.subtract(&x2, &y2, c).unwrap();
    assert_eq!(prod.monomials(), expected.monomials());

    // 0^0 = 1 and 0^k = 0 for k >= 1.
    let zero_pow_zero = ring.power(&zero, 0, c).unwrap();
    assert_eq!(zero_pow_zero.monomials(), one.monomials());
    let zero_pow_five = ring.power(&zero, 5, c).unwrap();
    assert!(zero_pow_five.is_zero());

    // Negation cancellation: a + (-a) = 0.
    let neg = ring.negate(&prod, c).unwrap();
    assert!(ring.add(&prod, &neg, c).unwrap().is_zero());
}

fn parse_rational(text: &str, c: &mut Context) -> Rational {
    if let Some((num, den)) = text.split_once('/') {
        let num = Integer::from(num.parse::<i64>().unwrap());
        let den = Integer::from(den.parse::<i64>().unwrap());
        Rational::new(num, den, c).unwrap()
    } else {
        Rational::from(text.parse::<i64>().unwrap())
    }
}

fn decode_fixture_poly(
    encoded: &str,
    ring: &MultivariateRing<Rationals>,
    c: &mut Context,
) -> MultivariatePolynomial<Rationals> {
    if encoded == "-" {
        return ring.zero(c).unwrap();
    }
    let mut pairs = Vec::new();
    for entry in encoded.split(';') {
        let (mono_str, coeff_str) = entry.split_once(':').unwrap();
        let powers: Vec<u32> = mono_str.split(',').map(|s| s.parse().unwrap()).collect();
        pairs.push((powers, parse_rational(coeff_str, c)));
    }
    let refs: Vec<(&[u32], Rational)> = pairs
        .iter()
        .map(|(powers, coeff)| (powers.as_slice(), coeff.clone()))
        .collect();
    ring.from_terms(&refs, c).unwrap()
}

#[test]
fn multivariate_operations_conversions_and_single_impl_hold() {
    let mut c = default_context();

    // Single generic implementation verified over Q, F_2, F_5, and Z/6.
    let q_ring = MultivariateRing::new(Rationals, &["x", "y"], MonomialOrder::Lex, &mut c).unwrap();
    check_generic_ring_ops(&q_ring, &mut c);

    // (x + y)(x - y) = x^2 - y^2 stored in lex as [-y^2, x^2].
    let x = q_ring.generator(0, &mut c).unwrap();
    let y = q_ring.generator(1, &mut c).unwrap();
    let x_plus_y = q_ring.add(&x, &y, &mut c).unwrap();
    let x_minus_y = q_ring.subtract(&x, &y, &mut c).unwrap();
    let prod = q_ring.multiply(&x_plus_y, &x_minus_y, &mut c).unwrap();
    assert_eq!(prod.monomials(), &[vec![0, 2], vec![2, 0]]);
    assert_eq!(
        prod.coefficients(),
        &[Rational::from(-1_i64), Rational::from(1_i64)]
    );
    assert!(q_ring.subtract(&x, &x, &mut c).unwrap().is_zero());

    // F_2: (x + y)^2 = x^2 + y^2 and d/dx(x^2) = 0.
    let f2 = PrimeField::new(2, &mut c).unwrap();
    let f2_ring = MultivariateRing::new(f2, &["x", "y"], MonomialOrder::Lex, &mut c).unwrap();
    check_generic_ring_ops(&f2_ring, &mut c);
    let f2_x = f2_ring.generator(0, &mut c).unwrap();
    let f2_y = f2_ring.generator(1, &mut c).unwrap();
    let f2_sum = f2_ring.add(&f2_x, &f2_y, &mut c).unwrap();
    let f2_sq = f2_ring.power(&f2_sum, 2, &mut c).unwrap();
    assert_eq!(f2_sq.monomials(), &[vec![0, 2], vec![2, 0]]);
    assert!(f2_ring.derivative(&f2_sq, "x", &mut c).unwrap().is_zero());

    // F_5: d/dx(x^5 + 3*x*y^2) = 3*y^2.
    let f5 = PrimeField::new(5, &mut c).unwrap();
    let f5_ring = MultivariateRing::new(f5, &["x", "y"], MonomialOrder::Lex, &mut c).unwrap();
    check_generic_ring_ops(&f5_ring, &mut c);
    let f5_three = f5.from_integer(&Integer::from(3_i64), &mut c).unwrap();
    let f5_one = f5.one(&mut c).unwrap();
    let f5_poly = f5_ring
        .from_terms(&[(&[5, 0], f5_one), (&[1, 2], f5_three)], &mut c)
        .unwrap();
    let f5_deriv = f5_ring.derivative(&f5_poly, "x", &mut c).unwrap();
    assert_eq!(f5_deriv.monomials(), &[vec![0, 2]]);
    assert_eq!(f5_deriv.coefficients()[0].value(), 3);

    // Z/6 zero divisors: (2x) * (3y) = 0 and (2x)^2 = 4x^2, (2x)^3 = 2x^3.
    let z6 = ResidueRing::new(&Integer::from(6_i64), &mut c).unwrap();
    let z6_ring = MultivariateRing::new(z6, &["x", "y"], MonomialOrder::Lex, &mut c).unwrap();
    check_generic_ring_ops(&z6_ring, &mut c);
    let two_mod_6 = z6_ring
        .coefficient_ring()
        .from_integer(&Integer::from(2_i64), &mut c)
        .unwrap();
    let three_mod_6 = z6_ring
        .coefficient_ring()
        .from_integer(&Integer::from(3_i64), &mut c)
        .unwrap();
    let two_x = z6_ring.from_terms(&[(&[1, 0], two_mod_6)], &mut c).unwrap();
    let three_y = z6_ring
        .from_terms(&[(&[0, 1], three_mod_6)], &mut c)
        .unwrap();
    assert!(
        z6_ring
            .multiply(&two_x, &three_y, &mut c)
            .unwrap()
            .is_zero()
    );

    // Derivative unknown variable -> Fault(UnknownSymbol), including n = 0 ring.
    let err = q_ring.derivative(&prod, "z", &mut c).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::UnknownSymbol));
    assert_eq!(err.span(), None);
    let zero_var_ring = MultivariateRing::new(Rationals, &[], MonomialOrder::Lex, &mut c).unwrap();
    let zero_var_one = zero_var_ring.one(&mut c).unwrap();
    let err = zero_var_ring
        .derivative(&zero_var_one, "x", &mut c)
        .unwrap_err();
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::UnknownSymbol));
    assert_eq!(err.span(), None);

    // Evaluate: 0^0 = 1 at zero assignment, and n = 0 ring with empty slice.
    let c_poly = q_ring
        .from_terms(
            &[
                (&[0, 0], Rational::from(7_i64)),
                (&[2, 1], Rational::from(3_i64)),
            ],
            &mut c,
        )
        .unwrap();
    assert_eq!(
        q_ring
            .evaluate(
                &c_poly,
                &[Rational::from(0_i64), Rational::from(0_i64)],
                &mut c
            )
            .unwrap(),
        Rational::from(7_i64)
    );
    assert_eq!(
        q_ring
            .evaluate(
                &c_poly,
                &[Rational::from(2_i64), Rational::from(5_i64)],
                &mut c
            )
            .unwrap(),
        Rational::from(67_i64)
    );
    assert_eq!(
        zero_var_ring.evaluate(&zero_var_one, &[], &mut c).unwrap(),
        Rational::from(1_i64)
    );

    // Substitute: simultaneous swap, unbound variables remain generators, unknown key rejected
    // even when polynomial is zero or omits that variable.
    let ring3 = MultivariateRing::new(
        Rationals,
        &["x", "y", "z"],
        MonomialOrder::GradedReverseLex,
        &mut c,
    )
    .unwrap();
    let rx = ring3.generator(0, &mut c).unwrap();
    let ry = ring3.generator(1, &mut c).unwrap();
    let rz = ring3.generator(2, &mut c).unwrap();
    let term_in = parse("2*x*z + 3*y", &mut c).unwrap();
    let poly_in = ring3.expand(&term_in, &mut c).unwrap();
    let swap = BTreeMap::from([("x".to_owned(), ry.clone()), ("y".to_owned(), rx.clone())]);
    let swapped = ring3.substitute(&poly_in, &swap, &mut c).unwrap();
    let expected_swap = ring3
        .expand(&parse("2*y*z + 3*x", &mut c).unwrap(), &mut c)
        .unwrap();
    assert_eq!(swapped.monomials(), expected_swap.monomials());
    assert_eq!(swapped.coefficients(), expected_swap.coefficients());

    let bad_bindings = BTreeMap::from([("w".to_owned(), rx.clone())]);
    let zero3 = ring3.zero(&mut c).unwrap();
    let err = ring3.substitute(&zero3, &bad_bindings, &mut c).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::UnknownSymbol));
    assert_eq!(err.span(), None);
    let err = ring3.substitute(&rz, &bad_bindings, &mut c).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::UnknownSymbol));

    // Expand and to_term over Q: zero -> 0, 3*x*y is TermKind::Product (not Sum),
    // ring variable order preserved, (x + y)^2 round-trip, and failure ordering.
    let zero_term = q_ring
        .to_term(&q_ring.zero(&mut c).unwrap(), &mut c)
        .unwrap();
    assert_eq!(zero_term.display(&mut c).unwrap(), "0");
    let three_xy = q_ring
        .from_terms(&[(&[1, 1], Rational::from(3_i64))], &mut c)
        .unwrap();
    let three_xy_term = q_ring.to_term(&three_xy, &mut c).unwrap();
    assert_eq!(three_xy_term.kind(), TermKind::Product);
    assert_eq!(three_xy_term.display(&mut c).unwrap(), "3*x*y");

    let sq_term = parse("(x + y)^2", &mut c).unwrap();
    let sq_poly = q_ring.expand(&sq_term, &mut c).unwrap();
    let sq_back = q_ring.to_term(&sq_poly, &mut c).unwrap();
    let sq_reexpanded = q_ring.expand(&sq_back, &mut c).unwrap();
    assert_eq!(sq_reexpanded.monomials(), sq_poly.monomials());
    assert_eq!(sq_reexpanded.coefficients(), sq_poly.coefficients());

    // Failure order in expand: z^-1 in Q[x, y] fails UnknownSymbol before NotPolynomial.
    let z_inv = parse("z^(-1)", &mut c).unwrap();
    let err = q_ring.expand(&z_inv, &mut c).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::UnknownSymbol));
    let x_div_y = parse("x / y", &mut c).unwrap();
    let err = q_ring.expand(&x_div_y, &mut c).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::NotPolynomial));
    let pi_term = Term::constant("pi", &mut c).unwrap();
    let err = q_ring.expand(&pi_term, &mut c).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::NotPolynomial));
    let sqrt_x = Term::call("sqrt", &[Term::symbol("x", &mut c).unwrap()], &mut c).unwrap();
    let err = q_ring.expand(&sqrt_x, &mut c).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::NotPolynomial));

    // Depth checked before any charge in expand.
    let nested = parse("((x + y)^2)", &mut c).unwrap();
    let mut c_depth = context(
        Limits::new()
            .with_max_depth(nested.depth() - 1)
            .with_max_work(0),
    );
    let err = q_ring.expand(&nested, &mut c_depth).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        err.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::Depth)
    );
    assert_eq!(c_depth.work_used(), 0);

    // Exponent bounds in multiply and power checked before any charge.
    let p_deg3 = q_ring
        .from_terms(&[(&[2, 1], Rational::from(1_i64))], &mut c)
        .unwrap();
    let mut c_mul_exp = context(Limits::new().with_max_exponent(5).with_max_work(0));
    let err = q_ring
        .multiply(&p_deg3, &p_deg3, &mut c_mul_exp)
        .unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        err.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::Exponent)
    );
    assert_eq!(c_mul_exp.work_used(), 0);

    let mut c_pow_exp = context(Limits::new().with_max_exponent(5).with_max_work(0));
    let err = q_ring.power(&p_deg3, 2, &mut c_pow_exp).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        err.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::Exponent)
    );
    assert_eq!(c_pow_exp.work_used(), 0);

    // Step-by-step charging: max_work 0..needed fails, exact needed succeeds.
    let needed = {
        let mut measure = default_context();
        let _ = q_ring
            .multiply(&x_plus_y, &x_minus_y, &mut measure)
            .unwrap();
        measure.work_used()
    };
    assert!(needed > 0);
    for budget in 0..needed {
        let mut c_budget = context(Limits::new().with_max_work(budget));
        let err = q_ring
            .multiply(&x_plus_y, &x_minus_y, &mut c_budget)
            .unwrap_err();
        assert_eq!(err.kind(), ErrorKind::ResourceLimit);
        assert_eq!(
            err.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::Work)
        );
    }
    let mut c_exact = context(Limits::new().with_max_work(needed));
    assert!(q_ring.multiply(&x_plus_y, &x_minus_y, &mut c_exact).is_ok());
    assert_eq!(c_exact.work_used(), needed);
}

#[test]
fn multivariate_measure_matches_frozen_storage_formula() {
    let mut c = default_context();
    let half = rational(1, 2);
    // rb(1/2) = |1| + |2| + 3 = 6; measure(1/2) = (1, 6).
    let coeff_cost = Rationals.measure(&half);
    assert_eq!(coeff_cost, Storage::new(1, 6));

    // 1) n = 0: zero is (1, 4), nonzero constant is K::measure(c).
    let r0 = MultivariateRing::new(Rationals, &[], MonomialOrder::Lex, &mut c).unwrap();
    let z0 = r0.zero(&mut c).unwrap();
    let c0 = r0.constant(&half, &mut c).unwrap();
    assert_eq!(r0.storage(&z0), Storage::new(1, 4));
    assert_eq!(r0.measure(&z0), Storage::new(1, 4));
    assert_eq!(r0.storage(&c0), coeff_cost);
    assert_eq!(r0.measure(&c0), coeff_cost);

    // 2) n = 1: matches PolynomialRing::storage and CoefficientRing::measure identically.
    let uni_q = PolynomialRing::new(Rationals, "alpha", &mut c).unwrap();
    let mul_q = MultivariateRing::new(Rationals, &["alpha"], MonomialOrder::Lex, &mut c).unwrap();
    let uni_zero = uni_q.zero(&mut c).unwrap();
    let mul_zero = mul_q.zero(&mut c).unwrap();
    assert_eq!(mul_q.measure(&mul_zero), uni_q.measure(&uni_zero));

    let uni_const = uni_q.constant(&half, &mut c).unwrap();
    let mul_const = mul_q.constant(&half, &mut c).unwrap();
    assert_eq!(mul_q.measure(&mul_const), uni_q.measure(&uni_const));
    assert_eq!(mul_q.measure(&mul_const), Storage::new(1, 6 + 5));

    let uni_sum = uni_q
        .add(
            &uni_const,
            &uni_q
                .power(&uni_q.generator(&mut c).unwrap(), 4, &mut c)
                .unwrap(),
            &mut c,
        )
        .unwrap();
    let mul_sum = mul_q
        .from_terms(
            &[(&[0], half.clone()), (&[4], Rational::from(1_i64))],
            &mut c,
        )
        .unwrap();
    assert_eq!(mul_q.storage(&mul_sum), uni_q.storage(&uni_sum));
    assert_eq!(mul_q.measure(&mul_sum), uni_q.measure(&uni_sum));

    // Also n = 1 over PrimeField(7).
    let f7 = PrimeField::new(7, &mut c).unwrap();
    let r5 = f7.from_integer(&Integer::from(5_i64), &mut c).unwrap();
    let uni_f7 = PolynomialRing::new(f7, "beta", &mut c).unwrap();
    let mul_f7 = MultivariateRing::new(f7, &["beta"], MonomialOrder::Lex, &mut c).unwrap();
    let u_f7_p = uni_f7.constant(&r5, &mut c).unwrap();
    let m_f7_p = mul_f7.constant(&r5, &mut c).unwrap();
    assert_eq!(mul_f7.measure(&m_f7_p), uni_f7.measure(&u_f7_p));

    // 3) Multi-variable multi-term formula:
    // ["alpha" (5), "bb" (2), "c" (1)]:
    // Constant: (1, 6) + (0, 5 + 2 + 1) = (1, 14).
    // Term 1: (1/2)*alpha -> coeff (1, 6) + alpha^1 (2, 5 + 4) = (3, 15).
    // Term 2: 3*bb^2*c -> coeff (1, |3| + |1| + 3 = 6) + bb^2 (4, 2 + |2| + 12 = 16) + c^1 (2, 1 + 4) = (7, 27).
    // Sum: (3, 15) + (7, 27) + addition (1, 4) = (11, 46).
    let r3 = MultivariateRing::new(
        Rationals,
        &["alpha", "bb", "c"],
        MonomialOrder::GradedReverseLex,
        &mut c,
    )
    .unwrap();
    assert_eq!(
        r3.measure(&r3.constant(&half, &mut c).unwrap()),
        Storage::new(1, 14)
    );
    let two_terms = r3
        .from_terms(
            &[(&[1, 0, 0], half), (&[0, 2, 1], Rational::from(3_i64))],
            &mut c,
        )
        .unwrap();
    assert_eq!(r3.storage(&two_terms), Storage::new(11, 46));
    assert_eq!(r3.measure(&two_terms), Storage::new(11, 46));

    // 4) Nested MultivariateRing<MultivariateRing<Rationals>> uses inner `measure`:
    let outer = MultivariateRing::new(r3.clone(), &["t"], MonomialOrder::Lex, &mut c).unwrap();
    let inner_const = r3.one(&mut c).unwrap();
    // measure(inner_const) = (1, |1|+|1|+3=5) + (0, 8) = (1, 13).
    // outer term inner_const * t^1: (1 + 2, 13 + 1 + 4) = (3, 18).
    let outer_poly = outer.from_terms(&[(&[1], inner_const)], &mut c).unwrap();
    assert_eq!(outer.storage(&outer_poly), Storage::new(3, 18));
    assert_eq!(outer.measure(&outer_poly), Storage::new(3, 18));
}

#[test]
fn multivariate_fixture_ninety_six_rows_match_library() {
    let fixture = include_str!("fixtures/multivariate.tsv");
    let mut lines = fixture.lines();
    assert_eq!(
        lines.next(),
        Some("source\texpanded\tderivative_x\tintegral_y\tevaluated\tsubstituted")
    );
    let rows: Vec<&str> = lines.collect();
    assert_eq!(rows.len(), 96);

    for order in [
        MonomialOrder::Lex,
        MonomialOrder::GradedLex,
        MonomialOrder::GradedReverseLex,
    ] {
        let mut setup = default_context();
        let ring = MultivariateRing::new(Rationals, &["x", "y", "z"], order, &mut setup).unwrap();
        let eval_point = [
            parse_rational("1/2", &mut setup),
            parse_rational("-2/3", &mut setup),
            parse_rational("3/5", &mut setup),
        ];
        let swap = BTreeMap::from([
            ("x".to_owned(), ring.generator(1, &mut setup).unwrap()),
            ("y".to_owned(), ring.generator(0, &mut setup).unwrap()),
        ]);

        for (idx, row) in rows.iter().enumerate() {
            let mut c = default_context();
            assert!(!row.is_empty(), "row {idx} empty");
            assert!(!row.starts_with('#'), "row {idx} comment");
            let cols: Vec<&str> = row.split('\t').collect();
            assert_eq!(cols.len(), 6, "row {idx} column count");

            let term = parse(cols[0], &mut c).unwrap();
            let poly = ring.expand(&term, &mut c).unwrap();
            let expected_expand = decode_fixture_poly(cols[1], &ring, &mut c);
            assert_eq!(
                poly.monomials(),
                expected_expand.monomials(),
                "row {idx} {order} expand monomials"
            );
            assert_eq!(
                poly.coefficients(),
                expected_expand.coefficients(),
                "row {idx} {order} expand coefficients"
            );

            let deriv = ring.derivative(&poly, "x", &mut c).unwrap();
            let expected_deriv = decode_fixture_poly(cols[2], &ring, &mut c);
            assert_eq!(
                deriv.monomials(),
                expected_deriv.monomials(),
                "row {idx} {order} derivative monomials"
            );
            assert_eq!(
                deriv.coefficients(),
                expected_deriv.coefficients(),
                "row {idx} {order} derivative coefficients"
            );

            let evaluated = ring.evaluate(&poly, &eval_point, &mut c).unwrap();
            let expected_eval = parse_rational(cols[4], &mut c);
            assert_eq!(evaluated, expected_eval, "row {idx} {order} evaluate");

            let substituted = ring.substitute(&poly, &swap, &mut c).unwrap();
            let expected_sub = decode_fixture_poly(cols[5], &ring, &mut c);
            assert_eq!(
                substituted.monomials(),
                expected_sub.monomials(),
                "row {idx} {order} substitute monomials"
            );
            assert_eq!(
                substituted.coefficients(),
                expected_sub.coefficients(),
                "row {idx} {order} substitute coefficients"
            );
        }
    }
}
