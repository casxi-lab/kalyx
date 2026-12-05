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
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering as AtomicOrdering};

use kalyx::coefficient::{CoefficientRing, PrimeField, Rationals, ResidueRing};
use kalyx::context::{CancelFlag, CancelProbe, Clock, Storage};
use kalyx::multivariate::{MonomialOrder, MultivariatePolynomial, MultivariateRing};
use kalyx::number::{Integer, Rational};
use kalyx::polynomial::PolynomialRing;
use kalyx::{
    Context, ErrorKind, FaultKind, LimitAmount, LimitField, LimitId, LimitScope, Limits, Span,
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
