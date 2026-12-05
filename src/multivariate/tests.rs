//! Unit tests of the multivariate polynomials and monomial orders that access
//! crate-internal / module-private items: `Monomial::cmp`, `PartialOrd` for
//! `Monomial`, the six comparison helper functions, `MonomialOrder::Display`,
//! `#[non_exhaustive]` on `MonomialOrder` and `Block`, and `u64` saturation on
//! `MultivariateTerms` storage bounds.

use std::cmp::Ordering;

use super::order::{
    Monomial, compare_blocks, compare_graded_reverse, compare_lex, compare_reverse,
    compare_reverse_range, partial_degree,
};
use super::terms::{self, MultivariateTerms};
use super::{MonomialOrder, MultivariateRing};
use crate::coefficient::Rationals;
use crate::context::{CancelFlag, Storage};
use crate::number::Rational;
use crate::{Context, ErrorKind, LimitAmount, LimitField, LimitId, LimitScope, Limits};

fn context(limits: Limits) -> Context {
    Context::new(limits, CancelFlag::new())
}

fn monomial(powers: &[u32], order: MonomialOrder) -> Monomial {
    let degree = powers.iter().copied().sum();
    Monomial::new(powers.to_vec(), degree, order)
}

#[test]
fn monomial_order_cmp_and_six_helpers_match_ported_spec() {
    // `MonomialOrder` and `Block` display names and `#[non_exhaustive]` matching.
    assert_eq!(MonomialOrder::Lex.to_string(), "lex");
    assert_eq!(MonomialOrder::GradedLex.to_string(), "grlex");
    assert_eq!(MonomialOrder::GradedReverseLex.to_string(), "grevlex");
    assert_eq!(MonomialOrder::block(0).to_string(), "block(0)");
    assert_eq!(MonomialOrder::block(2).to_string(), "block(2)");

    let order = MonomialOrder::block(1);
    let first = match order {
        MonomialOrder::Block { first, .. } => first,
        _ => panic!("expected Block variant"),
    };
    assert_eq!(first, 1);

    // Order tag ordering: Lex < GradedLex < GradedReverseLex < Block { first }.
    let m_lex = monomial(&[0, 0, 1], MonomialOrder::Lex);
    let m_grlex = monomial(&[0, 0, 1], MonomialOrder::GradedLex);
    let m_grevlex = monomial(&[0, 0, 1], MonomialOrder::GradedReverseLex);
    let m_block0 = monomial(&[0, 0, 1], MonomialOrder::block(0));
    let m_block1 = monomial(&[0, 0, 1], MonomialOrder::block(1));
    assert_eq!(m_lex.order(), MonomialOrder::Lex);
    assert_eq!(m_lex.degree(), 1);
    assert_eq!(m_lex.powers(), &[0, 0, 1]);
    assert!(m_lex < m_grlex);
    assert!(m_grlex < m_grevlex);
    assert!(m_grevlex < m_block0);
    assert!(m_block0 < m_block1);

    // `Monomial::cmp` and `PartialOrd` on FLD-R06 example monomials: x^2, xz^2, y^2z.
    for order in [
        MonomialOrder::Lex,
        MonomialOrder::GradedLex,
        MonomialOrder::GradedReverseLex,
    ] {
        let x2 = monomial(&[2, 0, 0], order);
        let xz2 = monomial(&[1, 0, 2], order);
        let y2z = monomial(&[0, 2, 1], order);
        assert_eq!(x2.partial_cmp(&xz2), Some(x2.cmp(&xz2)));
        match order {
            MonomialOrder::Lex => {
                assert!(y2z < xz2);
                assert!(xz2 < x2);
            }
            MonomialOrder::GradedLex => {
                assert!(x2 < y2z);
                assert!(y2z < xz2);
            }
            MonomialOrder::GradedReverseLex => {
                assert!(x2 < xz2);
                assert!(xz2 < y2z);
            }
            _ => panic!("unexpected order"),
        }
    }

    // `compare_lex` on equal lengths and prefixes.
    assert_eq!(compare_lex(&[1, 2, 0], &[1, 1, 9]), Ordering::Greater);
    assert_eq!(compare_lex(&[1, 2], &[1, 2, 0]), Ordering::Less);
    assert_eq!(compare_lex(&[1, 2], &[1, 2]), Ordering::Equal);

    // `compare_reverse` aligns at the last exponent; smaller last exponent is greater.
    assert_eq!(compare_reverse(&[1, 0, 2], &[0, 2, 1]), Ordering::Less);
    assert_eq!(compare_reverse(&[0, 2, 1], &[1, 0, 2]), Ordering::Greater);
    assert_eq!(compare_reverse(&[2, 1], &[0, 2, 1]), Ordering::Greater);
    assert_eq!(compare_reverse(&[2, 1], &[2, 1]), Ordering::Equal);

    // `partial_degree` and `compare_reverse_range` and `compare_graded_reverse`.
    let a = [1_u32, 2, 3, 4];
    let b = [1_u32, 3, 2, 4];
    assert_eq!(partial_degree(&a, 1, 3), 5);
    assert_eq!(
        partial_degree(&[u32::MAX, u32::MAX], 0, 2),
        2 * u64::from(u32::MAX)
    );
    assert_eq!(compare_reverse_range(&a, &b, 1, 3), Ordering::Less);
    assert_eq!(compare_graded_reverse(&a, &b, 1, 3), Ordering::Less);
    assert_eq!(
        compare_graded_reverse(&[2, 0, 0], &[0, 3, 0], 0, 3),
        Ordering::Less
    );

    // `compare_blocks` on equal lengths, different lengths, and split >= len.
    assert_eq!(compare_blocks(&[1, 1, 0], &[0, 4, 0], 1), Ordering::Greater);
    assert_eq!(compare_blocks(&[1, 1, 0], &[1, 0, 2], 1), Ordering::Less);
    assert_eq!(compare_blocks(&[1, 2], &[0, 0, 0], 1), Ordering::Less);
    assert_eq!(
        compare_blocks(&[1, 0, 2], &[0, 2, 1], 5),
        compare_graded_reverse(&[1, 0, 2], &[0, 2, 1], 0, 3)
    );
    assert_eq!(
        Monomial::cmp(
            &monomial(&[1, 0, 2], MonomialOrder::block(1)),
            &monomial(&[0, 4, 0], MonomialOrder::block(1))
        ),
        Ordering::Greater
    );

    // `compare_exponents` agrees with `Monomial::cmp` and does not overflow `u32`.
    let big_a = [u32::MAX, 1];
    let big_b = [u32::MAX, 2];
    assert_eq!(
        MonomialOrder::GradedLex.compare_exponents(&big_a, &big_b),
        Ordering::Less
    );
    assert_eq!(
        MonomialOrder::GradedReverseLex.compare_exponents(&big_a, &big_b),
        Ordering::Less
    );
}

#[test]
fn storage_overflow_saturates_and_exceeds_every_limit() {
    let mut c = context(Limits::new());
    let ring = MultivariateRing::new(Rationals, &["x", "y"], MonomialOrder::Lex, &mut c).unwrap();

    // Nodes overflow -> `LimitField::Nodes` with `Bound(u64::MAX)` in `admit`.
    let mut node_overflow = MultivariateTerms::new();
    node_overflow
        .push_with_cost(
            ring.variables(),
            ring.order(),
            vec![0, 0],
            0,
            Rational::from(1_i64),
            Storage::new(u64::MAX, 10),
        )
        .unwrap();
    node_overflow
        .push_with_cost(
            ring.variables(),
            ring.order(),
            vec![1, 0],
            1,
            Rational::from(1_i64),
            Storage::new(5, 10),
        )
        .unwrap();
    let (nodes, bytes) = node_overflow.cost(ring.variables());
    assert_eq!(nodes, None);
    assert!(bytes.is_some());
    let err = terms::check(&node_overflow, ring.variables(), &c).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ResourceLimit);
    let exceeded = err.exceeded().unwrap();
    assert_eq!(exceeded.id(), &LimitId::Field(LimitField::Nodes));
    assert_eq!(exceeded.scope(), Some(LimitScope::Value));
    assert_eq!(exceeded.amount(), LimitAmount::Bound(u64::MAX));

    // Bytes overflow (nodes within limits) -> `LimitField::StorageBytes` with `Bound(u64::MAX)`.
    let mut byte_overflow = MultivariateTerms::new();
    byte_overflow
        .push_with_cost(
            ring.variables(),
            ring.order(),
            vec![0, 0],
            0,
            Rational::from(1_i64),
            Storage::new(1, u64::MAX),
        )
        .unwrap();
    let (nodes, bytes) = byte_overflow.cost(ring.variables());
    assert_eq!(nodes, Some(1));
    assert_eq!(bytes, None);
    let wide = context(
        Limits::new()
            .with_max_nodes(1 << 20)
            .with_max_storage_bytes(u64::MAX),
    );
    let err = terms::check(&byte_overflow, ring.variables(), &wide).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ResourceLimit);
    let exceeded = err.exceeded().unwrap();
    assert_eq!(exceeded.id(), &LimitId::Field(LimitField::StorageBytes));
    assert_eq!(exceeded.scope(), Some(LimitScope::Value));
    assert_eq!(exceeded.amount(), LimitAmount::Bound(u64::MAX));
}
