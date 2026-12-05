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

/// Every exponent vector of `arity` entries in `0..=bound`, counting up from
/// the last entry.
fn vectors(arity: usize, bound: u32) -> Vec<Vec<u32>> {
    let mut all = Vec::new();
    let mut current = vec![0; arity];
    loop {
        all.push(current.clone());
        let mut position = arity;
        loop {
            if position == 0 {
                return all;
            }
            position -= 1;
            if current[position] < bound {
                current[position] += 1;
                break;
            }
            current[position] = 0;
        }
    }
}

fn sum_u64(powers: &[u32]) -> u64 {
    powers.iter().map(|&e| u64::from(e)).sum()
}

fn spec_lex(a: &[u32], b: &[u32]) -> Ordering {
    a.cmp(b)
}

fn spec_reverse(a: &[u32], b: &[u32]) -> Ordering {
    b.iter().rev().cmp(a.iter().rev())
}

/// Independent specification of same-length reverse lexicographic strict order:
/// at the rightmost position where `a` and `b` differ, `b` has the smaller exponent.
fn spec_reverse_lex_less(a: &[u32], b: &[u32]) -> bool {
    (0..a.len()).any(|j| b[j] < a[j] && (j + 1..a.len()).all(|d| a[d] == b[d]))
}

/// Independent specification of same-length `grevlex` strict order.
fn spec_grevlex_same_len_less(a: &[u32], b: &[u32]) -> bool {
    let (da, db) = (sum_u64(a), sum_u64(b));
    da < db || (da == db && spec_reverse_lex_less(a, b))
}

/// Independent specification of same-length two-block `grevlex` strict order,
/// clamping `first` at the vector length.
fn spec_block_same_len_less(a: &[u32], b: &[u32], first: usize) -> bool {
    let split = first.min(a.len());
    let (a_first, a_rest) = a.split_at(split);
    let (b_first, b_rest) = b.split_at(split);
    spec_grevlex_same_len_less(a_first, b_first)
        || (a_first == b_first && spec_grevlex_same_len_less(a_rest, b_rest))
}

fn spec_compare(a: &[u32], b: &[u32], order: MonomialOrder) -> Ordering {
    match order {
        MonomialOrder::Lex => spec_lex(a, b),
        MonomialOrder::GradedLex => sum_u64(a).cmp(&sum_u64(b)).then_with(|| spec_lex(a, b)),
        MonomialOrder::GradedReverseLex => {
            sum_u64(a).cmp(&sum_u64(b)).then_with(|| spec_reverse(a, b))
        }
        MonomialOrder::Block { first, .. } => a.len().cmp(&b.len()).then_with(|| {
            if spec_block_same_len_less(a, b, first) {
                Ordering::Less
            } else if spec_block_same_len_less(b, a, first) {
                Ordering::Greater
            } else {
                Ordering::Equal
            }
        }),
    }
}

struct SplitMix64(u64);

impl SplitMix64 {
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn next_u32_bounded(&mut self, bound_inclusive: u32) -> u32 {
        let span = u64::from(bound_inclusive) + 1;
        (self.next_u64() % span) as u32
    }

    fn next_usize(&mut self, bound_exclusive: usize) -> usize {
        (self.next_u64() % (bound_exclusive as u64)) as usize
    }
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

    // Exhaustive small-exponent grid across arities 0..=4 (entries 0..=3),
    // including unequal vector lengths, for Lex, GradedLex, GradedReverseLex
    // and the helpers `compare_lex` and `compare_reverse`.
    let all_grid: Vec<Vec<u32>> = (0..=4).flat_map(|arity| vectors(arity, 3)).collect();
    for a in &all_grid {
        for b in &all_grid {
            assert_eq!(compare_lex(a, b), spec_lex(a, b), "{a:?} {b:?}");
            assert_eq!(compare_reverse(a, b), spec_reverse(a, b), "{a:?} {b:?}");
            for order in [
                MonomialOrder::Lex,
                MonomialOrder::GradedLex,
                MonomialOrder::GradedReverseLex,
            ] {
                let ma = monomial(a, order);
                let mb = monomial(b, order);
                let expected = spec_compare(a, b, order);
                assert_eq!(ma.cmp(&mb), expected, "{order:?} {a:?} {b:?}");
                assert_eq!(ma.partial_cmp(&mb), Some(expected), "{order:?} {a:?} {b:?}");
                assert_eq!(
                    order.compare_exponents(a, b),
                    expected,
                    "{order:?} {a:?} {b:?}"
                );
            }
        }
    }

    // Cross-order tag comparisons decide by order tag before exponents.
    let all_orders = [
        MonomialOrder::Lex,
        MonomialOrder::GradedLex,
        MonomialOrder::GradedReverseLex,
        MonomialOrder::block(0),
        MonomialOrder::block(1),
        MonomialOrder::block(2),
    ];
    let small_grid: Vec<Vec<u32>> = (0..=2).flat_map(|arity| vectors(arity, 2)).collect();
    for left in all_orders {
        for right in all_orders {
            if left == right {
                continue;
            }
            for a in &small_grid {
                for b in &small_grid {
                    let ma = monomial(a, left);
                    let mb = monomial(b, right);
                    assert_eq!(ma.cmp(&mb), left.cmp(&right), "{left:?} {right:?}");
                    assert_eq!(
                        ma.partial_cmp(&mb),
                        Some(left.cmp(&right)),
                        "{left:?} {right:?}"
                    );
                }
            }
        }
    }

    // Exhaustive block orders on same-length grids (arity 0..=4, bound 2) for every
    // k = 0..=arity and k > arity, testing `Monomial::cmp` and `compare_blocks`.
    for arity in 0..=4 {
        let same_len = vectors(arity, 2);
        for k in 0..=arity + 1 {
            let block_order = MonomialOrder::block(k);
            for a in &same_len {
                for b in &same_len {
                    let expected = spec_compare(a, b, block_order);
                    assert_eq!(compare_blocks(a, b, k), expected, "k={k} {a:?} {b:?}");
                    let ma = monomial(a, block_order);
                    let mb = monomial(b, block_order);
                    assert_eq!(ma.cmp(&mb), expected, "k={k} {a:?} {b:?}");
                    assert_eq!(ma.partial_cmp(&mb), Some(expected), "k={k} {a:?} {b:?}");
                    assert_eq!(
                        block_order.compare_exponents(a, b),
                        expected,
                        "k={k} {a:?} {b:?}"
                    );
                }
            }
        }
    }

    // Exhaustive subrange helper checks: `partial_degree`, `compare_reverse_range`,
    // and `compare_graded_reverse` over every slice range `start..=end`.
    for arity in 0..=3 {
        let same_len = vectors(arity, 2);
        for start in 0..=arity {
            for end in start..=arity {
                for a in &same_len {
                    assert_eq!(
                        partial_degree(a, start, end),
                        sum_u64(&a[start..end]),
                        "{a:?} {start}..{end}"
                    );
                    for b in &same_len {
                        assert_eq!(
                            compare_reverse_range(a, b, start, end),
                            spec_reverse(&a[start..end], &b[start..end]),
                            "{a:?} {b:?} {start}..{end}"
                        );
                        let expected_grevlex =
                            if spec_grevlex_same_len_less(&a[start..end], &b[start..end]) {
                                Ordering::Less
                            } else if spec_grevlex_same_len_less(&b[start..end], &a[start..end]) {
                                Ordering::Greater
                            } else {
                                Ordering::Equal
                            };
                        assert_eq!(
                            compare_graded_reverse(a, b, start, end),
                            expected_grevlex,
                            "{a:?} {b:?} {start}..{end}"
                        );
                    }
                }
            }
        }
    }

    // Unequal-length vectors for `compare_blocks` and `Monomial::cmp` with `Block`,
    // including splits k > len: shorter vector is less, and total order holds.
    let mixed_len: Vec<Vec<u32>> = (0..=3).flat_map(|arity| vectors(arity, 2)).collect();
    for k in 0..=4 {
        let block_order = MonomialOrder::block(k);
        let mut less = vec![vec![false; mixed_len.len()]; mixed_len.len()];
        for (i, a) in mixed_len.iter().enumerate() {
            for (j, b) in mixed_len.iter().enumerate() {
                let expected = spec_compare(a, b, block_order);
                let result = compare_blocks(a, b, k);
                assert_eq!(result, expected, "k={k} {a:?} {b:?}");
                assert_eq!(
                    monomial(a, block_order).cmp(&monomial(b, block_order)),
                    expected,
                    "k={k} {a:?} {b:?}"
                );
                assert_eq!(result == Ordering::Equal, a == b, "k={k} {a:?} {b:?}");
                assert_eq!(
                    compare_blocks(b, a, k),
                    result.reverse(),
                    "k={k} {a:?} {b:?}"
                );
                less[i][j] = result == Ordering::Less;
            }
        }
        for i in 0..mixed_len.len() {
            for j in 0..mixed_len.len() {
                if !less[i][j] {
                    continue;
                }
                for l in 0..mixed_len.len() {
                    if less[j][l] {
                        assert!(
                            less[i][l],
                            "k={k} {:?} {:?} {:?}",
                            mixed_len[i], mixed_len[j], mixed_len[l]
                        );
                    }
                }
            }
        }
    }

    // Fixed-seed generated large exponents and long vectors (including degree-preserving
    // exponent transfers that reach later positions).
    let mut rng = SplitMix64(0x6d6f_6e6f_6d69_616c);
    for _ in 0..4_000 {
        let arity = rng.next_usize(9);
        let mut a = Vec::with_capacity(arity);
        let mut b = Vec::with_capacity(arity);
        for _ in 0..arity {
            let x = rng.next_u32_bounded(1 << 20);
            let y = if rng.next_u32_bounded(3) != 0 {
                x
            } else {
                rng.next_u32_bounded(1 << 20)
            };
            a.push(x);
            b.push(y);
        }
        if arity > 0 && rng.next_u32_bounded(1) == 0 {
            b = a.clone();
            let from = rng.next_usize(arity);
            let to = rng.next_usize(arity);
            let moved = rng.next_u32_bounded(b[from]);
            b[from] -= moved;
            b[to] += moved;
        }
        let orders = [
            MonomialOrder::Lex,
            MonomialOrder::GradedLex,
            MonomialOrder::GradedReverseLex,
            MonomialOrder::block(rng.next_usize(arity + 2)),
        ];
        let order = orders[rng.next_usize(orders.len())];
        let expected = spec_compare(&a, &b, order);
        assert_eq!(
            monomial(&a, order).cmp(&monomial(&b, order)),
            expected,
            "{order:?} {a:?} {b:?}"
        );
        assert_eq!(
            order.compare_exponents(&a, &b),
            expected,
            "{order:?} {a:?} {b:?}"
        );
    }

    // `partial_degree` and `compare_exponents` do not overflow `u32` when
    // summing large exponents.
    assert_eq!(
        partial_degree(&[u32::MAX, u32::MAX], 0, 2),
        2 * u64::from(u32::MAX)
    );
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
