//! Integration, property, fixture-replay, resource-bound, cancellation-rollback,
//! and bounded-stack tests for `kalyx::real_sets`.

#![forbid(unsafe_code)]
#![deny(clippy::float_arithmetic)]
#![allow(
    clippy::panic,
    clippy::unwrap_used,
    clippy::expect_used,
    reason = "integration tests panic with diagnostic context on failed invariants"
)]

use std::cmp::Ordering;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering as AtomicOrdering};

use kalyx::algebra::RationalFunction;
use kalyx::coefficient::Rationals;
use kalyx::command::Answer;
use kalyx::context::{CancelFlag, CancelProbe, Clock, Storage};
use kalyx::number::Rational;
use kalyx::polynomial::PolynomialRing;
use kalyx::real_roots::{RealAlgebraic, evaluate_rational_function};
use kalyx::real_sets::{Endpoint, RealRelation, RealSet, solve_condition, solve_inequality};
use kalyx::syntax::parse_condition;
use kalyx::term::{Relation, Term};
use kalyx::{
    Completeness, Context, ErrorKind, FaultKind, LimitField, LimitId, Limits, Request, Settled,
    execute, parse,
};

const REAL_RELATIONS_FIXTURE: &str = include_str!("fixtures/real_relations.tsv");
const REAL_RELATIONS_HEADER: &str = "# seed=212145664; id\tsource\toperator\tsolutions\tdomain";
const REAL_RELATIONS_SHA256: &str =
    "7fee3267ee0923742644e53a4efa6cf2de8ef180872ef3b296c1aa732f1102ac";

fn roomy_limits() -> Limits {
    Limits::new()
        .with_max_work(u64::MAX)
        .with_max_output_bytes(u64::MAX)
        .with_max_input_bytes(1 << 20)
        .with_max_depth(1 << 12)
        .with_max_nodes(1 << 32)
        .with_max_storage_bytes(1 << 40)
        .with_max_integer_bits(1 << 18)
        .with_max_exponent(1 << 20)
}

fn roomy_context() -> Context {
    Context::new(roomy_limits(), CancelFlag::new())
}

fn rat_alg(num: i64, den: i64, ctx: &mut Context) -> RealAlgebraic {
    let q = Rational::new(num.into(), den.into(), ctx).unwrap();
    RealAlgebraic::from_rational(&q, ctx).unwrap()
}

fn root_alg(poly_src: &str, index: u64, ctx: &mut Context) -> RealAlgebraic {
    let ring = PolynomialRing::new(Rationals, "x", ctx).unwrap();
    let term = parse(poly_src, ctx).unwrap();
    let poly = ring.expand(&term, ctx).unwrap();
    RealAlgebraic::from_root(&poly, index, ctx).unwrap()
}

/// Deterministic SplitMix64 PRNG for fixed-seed property tests.
struct SplitMix64(u64);

impl SplitMix64 {
    const fn new(seed: u64) -> Self {
        Self(seed)
    }

    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn next_usize(&mut self, bound: usize) -> usize {
        (self.next_u64() as usize) % bound
    }

    fn next_bool(&mut self) -> bool {
        (self.next_u64() & 1) == 1
    }
}

/// Pure-Rust SHA-256 digest used to lock fixture integrity byte for byte.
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
    let mut msg = data.to_vec();
    msg.push(0x80);
    while (msg.len() % 64) != 56 {
        msg.push(0);
    }
    msg.extend_from_slice(&bit_len.to_be_bytes());

    for chunk in msg.as_chunks::<64>().0 {
        let mut w = [0_u32; 64];
        for (i, word) in chunk.as_chunks::<4>().0.iter().enumerate() {
            w[i] = u32::from_be_bytes(*word);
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
        for (slot, delta) in h.iter_mut().zip([a, b, c, d, e, f, g, hh]) {
            *slot = slot.wrapping_add(delta);
        }
    }
    let mut out = String::with_capacity(64);
    for word in h {
        use std::fmt::Write as _;
        let _ = write!(out, "{word:08x}");
    }
    out
}

/// Countdown cancellation probe triggering on the `target`-th poll (1-indexed).
#[derive(Clone)]
struct CountdownProbe {
    polls: Arc<AtomicU64>,
    trigger_at: u64,
}

impl CountdownProbe {
    fn new(trigger_at: u64) -> Self {
        Self {
            polls: Arc::new(AtomicU64::new(0)),
            trigger_at,
        }
    }

    fn poll_count(&self) -> u64 {
        self.polls.load(AtomicOrdering::Relaxed)
    }
}

impl CancelProbe for CountdownProbe {
    fn is_cancelled(&mut self) -> bool {
        let count = self.polls.fetch_add(1, AtomicOrdering::Relaxed) + 1;
        self.trigger_at > 0 && count >= self.trigger_at
    }

    fn fork(&self) -> Box<dyn CancelProbe> {
        Box::new(self.clone())
    }
}

#[derive(Clone)]
struct StaticClock;

impl Clock for StaticClock {
    fn now(&mut self) -> u64 {
        0
    }

    fn fork(&self) -> Box<dyn Clock> {
        Box::new(self.clone())
    }
}

fn parse_frozen_set(text: &str, ctx: &mut Context) -> RealSet {
    let trimmed = text.trim();
    if trimmed == "empty set" || trimmed == "empty" {
        return RealSet::empty(ctx).unwrap();
    }
    let mut acc = RealSet::empty(ctx).unwrap();
    for part in trimmed.split(" union ") {
        let piece = part.trim();
        let bytes = piece.as_bytes();
        assert!(bytes.len() >= 5, "malformed frozen interval: {piece}");
        let lower_closed = match bytes[0] {
            b'[' => true,
            b'(' => false,
            other => panic!("unexpected left delimiter {other} in {piece}"),
        };
        let upper_closed = match bytes[bytes.len() - 1] {
            b']' => true,
            b')' => false,
            other => panic!("unexpected right delimiter {other} in {piece}"),
        };
        let inner = &piece[1..piece.len() - 1];
        let (lo_str, hi_str) = inner
            .split_once(',')
            .unwrap_or_else(|| panic!("missing comma in frozen interval: {piece}"));
        let lo = parse_frozen_endpoint(lo_str.trim(), ctx);
        let hi = parse_frozen_endpoint(hi_str.trim(), ctx);
        let single = RealSet::interval(lo, hi, lower_closed, upper_closed, ctx).unwrap();
        acc = acc.union(&single, ctx).unwrap();
    }
    acc
}

fn parse_frozen_endpoint(text: &str, ctx: &mut Context) -> Endpoint {
    match text {
        "-inf" => Endpoint::NegativeInfinity,
        "inf" | "+inf" => Endpoint::PositiveInfinity,
        other => {
            let term = parse(other, ctx).unwrap();
            let q = term
                .as_number()
                .unwrap_or_else(|| panic!("expected rational endpoint, got {other}"));
            Endpoint::Finite(RealAlgebraic::from_rational(q, ctx).unwrap())
        }
    }
}

fn build_random_set(rng: &mut SplitMix64, points: &[RealAlgebraic], ctx: &mut Context) -> RealSet {
    let count = rng.next_usize(5);
    let mut acc = RealSet::empty(ctx).unwrap();
    for _ in 0..count {
        let mode = rng.next_usize(6);
        let piece = match mode {
            0 => RealSet::empty(ctx).unwrap(),
            1 => {
                let p = points[rng.next_usize(points.len())].clone();
                RealSet::point(p, ctx).unwrap()
            }
            2 => {
                let hi = points[rng.next_usize(points.len())].clone();
                let hi_c = rng.next_bool();
                RealSet::interval(
                    Endpoint::NegativeInfinity,
                    Endpoint::Finite(hi),
                    false,
                    hi_c,
                    ctx,
                )
                .unwrap()
            }
            3 => {
                let lo = points[rng.next_usize(points.len())].clone();
                let lo_c = rng.next_bool();
                RealSet::interval(
                    Endpoint::Finite(lo),
                    Endpoint::PositiveInfinity,
                    lo_c,
                    false,
                    ctx,
                )
                .unwrap()
            }
            _ => {
                let i = rng.next_usize(points.len());
                let j = rng.next_usize(points.len());
                let (lo_idx, hi_idx) = if i <= j { (i, j) } else { (j, i) };
                let lo_c = rng.next_bool();
                let hi_c = rng.next_bool();
                RealSet::interval(
                    Endpoint::Finite(points[lo_idx].clone()),
                    Endpoint::Finite(points[hi_idx].clone()),
                    lo_c,
                    hi_c,
                    ctx,
                )
                .unwrap()
            }
        };
        acc = acc.union(&piece, ctx).unwrap();
    }
    acc
}

#[test]
fn real_set_canonical_merge_and_boolean_operations() {
    let mut ctx = roomy_context();
    let m1 = rat_alg(-1, 1, &mut ctx);
    let zero = rat_alg(0, 1, &mut ctx);
    let one = rat_alg(1, 1, &mut ctx);
    let two = rat_alg(2, 1, &mut ctx);
    let half = rat_alg(1, 2, &mut ctx);

    // Empty and reals.
    let empty = RealSet::empty(&mut ctx).unwrap();
    let reals = RealSet::reals(&mut ctx).unwrap();
    assert!(empty.is_empty());
    assert!(!empty.is_reals());
    assert!(!reals.is_empty());
    assert!(reals.is_reals());
    assert_eq!(empty.format_display(&mut ctx).unwrap(), "union()");
    assert_eq!(reals.format_display(&mut ctx).unwrap(), "reals()");
    assert!(!empty.contains(&zero, &mut ctx).unwrap());
    assert!(reals.contains(&zero, &mut ctx).unwrap());

    // Degenerate equal-endpoint intervals.
    let pt = RealSet::interval(
        Endpoint::Finite(one.clone()),
        Endpoint::Finite(one.clone()),
        true,
        true,
        &mut ctx,
    )
    .unwrap();
    assert_eq!(pt.intervals().len(), 1);
    assert!(pt.intervals()[0].is_point(&mut ctx).unwrap());
    assert_eq!(pt.format_display(&mut ctx).unwrap(), "Icc(1, 1)");
    assert!(pt.contains(&one, &mut ctx).unwrap());
    assert!(!pt.contains(&zero, &mut ctx).unwrap());

    for (lc, uc) in [(true, false), (false, true), (false, false)] {
        let degen = RealSet::interval(
            Endpoint::Finite(one.clone()),
            Endpoint::Finite(one.clone()),
            lc,
            uc,
            &mut ctx,
        )
        .unwrap();
        assert!(degen.is_empty());
        assert!(degen.equals(&empty, &mut ctx).unwrap());
    }

    // Adjacent closed/open interval merges: [-1, 1] U (1, 2) == [-1, 2).
    let a = RealSet::interval(
        Endpoint::Finite(m1.clone()),
        Endpoint::Finite(one.clone()),
        true,
        true,
        &mut ctx,
    )
    .unwrap();
    let b = RealSet::interval(
        Endpoint::Finite(one.clone()),
        Endpoint::Finite(two.clone()),
        false,
        false,
        &mut ctx,
    )
    .unwrap();
    let merged_ab = a.union(&b, &mut ctx).unwrap();
    let merged_ba = b.union(&a, &mut ctx).unwrap();
    assert!(merged_ab.equals(&merged_ba, &mut ctx).unwrap());
    assert_eq!(merged_ab.intervals().len(), 1);
    assert_eq!(merged_ab.format_display(&mut ctx).unwrap(), "Ico(-1, 2)");
    assert_eq!(merged_ba.format_display(&mut ctx).unwrap(), "Ico(-1, 2)");

    // Open-open touching intervals do NOT merge: (-inf, 0) U (0, inf).
    let neg = RealSet::interval(
        Endpoint::NegativeInfinity,
        Endpoint::Finite(zero.clone()),
        false,
        false,
        &mut ctx,
    )
    .unwrap();
    let pos = RealSet::interval(
        Endpoint::Finite(zero.clone()),
        Endpoint::PositiveInfinity,
        false,
        false,
        &mut ctx,
    )
    .unwrap();
    let punctured = neg.union(&pos, &mut ctx).unwrap();
    assert_eq!(punctured.intervals().len(), 2);
    assert_eq!(
        punctured.format_display(&mut ctx).unwrap(),
        "union(Iio(0), Ioi(0))"
    );
    assert!(!punctured.contains(&zero, &mut ctx).unwrap());
    assert!(punctured.contains(&m1, &mut ctx).unwrap());
    assert!(punctured.contains(&one, &mut ctx).unwrap());

    // Complement of punctured line is singleton [0, 0], and complement of [0, 0] is punctured line.
    let comp_punc = punctured.complement(&mut ctx).unwrap();
    let zero_pt = RealSet::point(zero.clone(), &mut ctx).unwrap();
    assert!(comp_punc.equals(&zero_pt, &mut ctx).unwrap());
    assert!(
        zero_pt
            .complement(&mut ctx)
            .unwrap()
            .equals(&punctured, &mut ctx)
            .unwrap()
    );

    // Difference removing an interior point: [-1, 1] \ [0, 0] == [-1, 0) U (0, 1].
    let diff = a.difference(&zero_pt, &mut ctx).unwrap();
    assert_eq!(
        diff.format_display(&mut ctx).unwrap(),
        "union(Ico(-1, 0), Ioc(0, 1))"
    );
    assert!(diff.contains(&m1, &mut ctx).unwrap());
    assert!(!diff.contains(&zero, &mut ctx).unwrap());
    assert!(diff.contains(&half, &mut ctx).unwrap());
    assert!(diff.contains(&one, &mut ctx).unwrap());

    // Intersection yielding a single point: [-1, 1] ∩ [1, 2) == [1, 1].
    let c = RealSet::interval(
        Endpoint::Finite(one.clone()),
        Endpoint::Finite(two),
        true,
        false,
        &mut ctx,
    )
    .unwrap();
    let inter = a.intersection(&c, &mut ctx).unwrap();
    assert!(inter.equals(&pt, &mut ctx).unwrap());

    // Endpoint accessors and comparisons.
    assert!(!Endpoint::NegativeInfinity.is_finite());
    assert!(Endpoint::NegativeInfinity.as_finite().is_none());
    let ep_zero = Endpoint::Finite(zero);
    let ep_one = Endpoint::Finite(one);
    assert!(ep_zero.is_finite());
    assert_eq!(
        Endpoint::NegativeInfinity
            .compare(&ep_zero, &mut ctx)
            .unwrap(),
        Ordering::Less
    );
    assert_eq!(ep_zero.compare(&ep_one, &mut ctx).unwrap(), Ordering::Less);
    assert_eq!(
        ep_one
            .compare(&Endpoint::PositiveInfinity, &mut ctx)
            .unwrap(),
        Ordering::Less
    );
    assert!(ep_zero.equals(&ep_zero, &mut ctx).unwrap());
    assert!(!ep_zero.equals(&ep_one, &mut ctx).unwrap());
}

#[test]
fn seeded_1000_real_set_de_morgan_and_idempotence() {
    let mut ctx = roomy_context();
    // Strictly ordered pool mixing rationals and irrational algebraic endpoints.
    let points = vec![
        rat_alg(-3, 1, &mut ctx),
        root_alg("x^2 - 3", 0, &mut ctx), // -sqrt(3)
        root_alg("x^2 - 2", 0, &mut ctx), // -sqrt(2)
        rat_alg(-1, 1, &mut ctx),
        rat_alg(-1, 2, &mut ctx),
        rat_alg(0, 1, &mut ctx),
        rat_alg(1, 3, &mut ctx),
        rat_alg(1, 1, &mut ctx),
        root_alg("x^3 - 2", 0, &mut ctx),       // cbrt(2) ~ 1.2599
        root_alg("x^2 - 2", 1, &mut ctx),       // sqrt(2) ~ 1.4142
        root_alg("x^3 - 3*x + 1", 2, &mut ctx), // ~ 1.5321
        root_alg("x^2 - 3", 1, &mut ctx),       // sqrt(3) ~ 1.7320
        rat_alg(2, 1, &mut ctx),
    ];
    for pair in points.windows(2) {
        assert_eq!(pair[0].compare(&pair[1], &mut ctx).unwrap(), Ordering::Less);
    }

    // Extra sample points between endpoints and beyond ends for pointwise checks.
    let probes = vec![
        rat_alg(-4, 1, &mut ctx),
        points[1].clone(),
        rat_alg(-3, 2, &mut ctx),
        points[2].clone(),
        rat_alg(0, 1, &mut ctx),
        points[8].clone(),
        points[9].clone(),
        rat_alg(3, 2, &mut ctx),
        points[11].clone(),
        rat_alg(3, 1, &mut ctx),
    ];

    let mut rng = SplitMix64::new(0xF07_0001_2026);
    for case_idx in 0..1000 {
        let a = build_random_set(&mut rng, &points, &mut ctx);
        let b = build_random_set(&mut rng, &points, &mut ctx);

        let a_union_b = a.union(&b, &mut ctx).unwrap();
        let b_union_a = b.union(&a, &mut ctx).unwrap();
        let a_inter_b = a.intersection(&b, &mut ctx).unwrap();
        let b_inter_a = b.intersection(&a, &mut ctx).unwrap();
        let comp_a = a.complement(&mut ctx).unwrap();
        let comp_b = b.complement(&mut ctx).unwrap();

        // Commutativity.
        assert!(
            a_union_b.equals(&b_union_a, &mut ctx).unwrap(),
            "case {case_idx}: union commutativity failed"
        );
        assert!(
            a_inter_b.equals(&b_inter_a, &mut ctx).unwrap(),
            "case {case_idx}: intersection commutativity failed"
        );

        // Idempotence and involution.
        assert!(
            a.union(&a, &mut ctx).unwrap().equals(&a, &mut ctx).unwrap(),
            "case {case_idx}: union idempotence failed"
        );
        assert!(
            a.intersection(&a, &mut ctx)
                .unwrap()
                .equals(&a, &mut ctx)
                .unwrap(),
            "case {case_idx}: intersection idempotence failed"
        );
        assert!(
            comp_a
                .complement(&mut ctx)
                .unwrap()
                .equals(&a, &mut ctx)
                .unwrap(),
            "case {case_idx}: double complement failed"
        );

        // De Morgan's laws: ~(A U B) == ~A ∩ ~B and ~(A ∩ B) == ~A U ~B.
        let dm1_lhs = a_union_b.complement(&mut ctx).unwrap();
        let dm1_rhs = comp_a.intersection(&comp_b, &mut ctx).unwrap();
        assert!(
            dm1_lhs.equals(&dm1_rhs, &mut ctx).unwrap(),
            "case {case_idx}: De Morgan ~(A U B) == ~A ∩ ~B failed"
        );

        let dm2_lhs = a_inter_b.complement(&mut ctx).unwrap();
        let dm2_rhs = comp_a.union(&comp_b, &mut ctx).unwrap();
        assert!(
            dm2_lhs.equals(&dm2_rhs, &mut ctx).unwrap(),
            "case {case_idx}: De Morgan ~(A ∩ B) == ~A U ~B failed"
        );

        // Set difference identity: A \ B == A ∩ ~B.
        let diff_ab = a.difference(&b, &mut ctx).unwrap();
        let inter_comp = a.intersection(&comp_b, &mut ctx).unwrap();
        assert!(
            diff_ab.equals(&inter_comp, &mut ctx).unwrap(),
            "case {case_idx}: A \\ B == A ∩ ~B failed"
        );

        // Pointwise consistency.
        for pt in &probes {
            let in_a = a.contains(pt, &mut ctx).unwrap();
            let in_b = b.contains(pt, &mut ctx).unwrap();
            assert_eq!(a_union_b.contains(pt, &mut ctx).unwrap(), in_a || in_b);
            assert_eq!(a_inter_b.contains(pt, &mut ctx).unwrap(), in_a && in_b);
            assert_eq!(comp_a.contains(pt, &mut ctx).unwrap(), !in_a);
            assert_eq!(diff_ab.contains(pt, &mut ctx).unwrap(), in_a && !in_b);
        }
    }
}

#[test]
fn algebraic_endpoint_comparison_charges_work() {
    let mut setup = roomy_context();
    let sqrt2 = root_alg("x^2 - 2", 1, &mut setup);
    let near_sqrt2 = root_alg("100*x^2 - 201", 1, &mut setup);
    let sqrt3 = root_alg("x^2 - 3", 1, &mut setup);
    let cubic = root_alg("x^3 - 3*x + 1", 1, &mut setup);

    let set_a = RealSet::interval(
        Endpoint::Finite(cubic),
        Endpoint::Finite(near_sqrt2.clone()),
        true,
        false,
        &mut setup,
    )
    .unwrap();
    let set_b = RealSet::interval(
        Endpoint::Finite(sqrt2.clone()),
        Endpoint::Finite(sqrt3),
        false,
        true,
        &mut setup,
    )
    .unwrap();

    let mut measure = roomy_context();
    let w0 = measure.work_used();
    let inter = set_a.intersection(&set_b, &mut measure).unwrap();
    let w1 = measure.work_used();
    assert!(
        w1 > w0,
        "intersection with algebraic endpoints must charge work"
    );

    let has = inter.contains(&near_sqrt2, &mut measure).unwrap();
    let w2 = measure.work_used();
    assert!(!has);
    assert!(
        w2 > w1,
        "contains with algebraic endpoints must charge work"
    );

    let eq = set_a.equals(&set_b, &mut measure).unwrap();
    let w3 = measure.work_used();
    assert!(!eq);
    assert!(w3 > w2, "equals with algebraic endpoints must charge work");

    // Low max_work fails with ResourceLimit(Work).
    let mut tight = Context::new(roomy_limits().with_max_work(1), CancelFlag::new());
    let err = set_a.intersection(&set_b, &mut tight).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        err.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::Work)
    );
}

#[test]
fn seeded_1000_rational_inequalities_match_pointwise_oracle() {
    let mut ctx = roomy_context();
    let ring = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();
    let zero_term = Term::number(Rational::from(0_i64), &mut ctx).unwrap();

    // Factor pool with rational roots, repeated factors, and irrational roots.
    let factor_sources = [
        "x + 2",
        "x + 1",
        "x",
        "x - 1/2",
        "x - 1",
        "x - 2",
        "x^2 - 2",
        "x^2 - 3",
        "x^2 + 1",
        "x^2 - 2*x - 1",
    ];
    let factor_terms: Vec<Term> = factor_sources
        .iter()
        .map(|src| parse(src, &mut ctx).unwrap())
        .collect();

    let rels = [
        Relation::Lt,
        Relation::Le,
        Relation::Gt,
        Relation::Ge,
        Relation::Eq,
        Relation::Ne,
    ];

    // Exact test points covering negative, interior, rational, and irrational points.
    let test_points = vec![
        rat_alg(-5, 1, &mut ctx),
        rat_alg(-2, 1, &mut ctx),
        root_alg("x^2 - 3", 0, &mut ctx),
        rat_alg(-3, 2, &mut ctx),
        root_alg("x^2 - 2", 0, &mut ctx),
        rat_alg(-1, 1, &mut ctx),
        root_alg("x^2 - 2*x - 1", 0, &mut ctx), // 1 - sqrt(2)
        rat_alg(-1, 4, &mut ctx),
        rat_alg(0, 1, &mut ctx),
        rat_alg(1, 4, &mut ctx),
        rat_alg(1, 2, &mut ctx),
        rat_alg(3, 4, &mut ctx),
        rat_alg(1, 1, &mut ctx),
        root_alg("x^2 - 2", 1, &mut ctx),
        root_alg("x^2 - 3", 1, &mut ctx),
        rat_alg(2, 1, &mut ctx),
        root_alg("x^2 - 2*x - 1", 1, &mut ctx), // 1 + sqrt(2)
        rat_alg(3, 1, &mut ctx),
    ];

    let mut rng = SplitMix64::new(0xF07_0002_2026);
    for case_idx in 0..1000 {
        let sign = match rng.next_usize(3) {
            0 => -1_i64,
            1 => 0_i64,
            _ => 1_i64,
        };
        let scale = Term::number(Rational::from(sign), &mut ctx).unwrap();
        let num_count = rng.next_usize(3);
        let den_count = rng.next_usize(3);

        let mut num_factors = vec![scale];
        for _ in 0..num_count {
            let f = factor_terms[rng.next_usize(factor_terms.len())].clone();
            let pow = (rng.next_usize(2) + 1) as i64;
            num_factors.push(f.power(pow, &mut ctx).unwrap());
        }
        let num_term = Term::product(&num_factors, &mut ctx).unwrap();

        let expr = if den_count == 0 {
            num_term
        } else {
            let mut den_factors = Vec::with_capacity(den_count);
            for _ in 0..den_count {
                let f = factor_terms[rng.next_usize(factor_terms.len())].clone();
                let pow = (rng.next_usize(2) + 1) as i64;
                den_factors.push(f.power(pow, &mut ctx).unwrap());
            }
            let den_term = Term::product(&den_factors, &mut ctx).unwrap();
            num_term.divide(&den_term, &mut ctx).unwrap()
        };

        let rel_op = rels[rng.next_usize(rels.len())];
        let cond = Term::comparison(rel_op, &expr, &zero_term, &mut ctx).unwrap();
        let solved = solve_inequality(&cond, "x", &mut ctx).unwrap();

        assert_eq!(solved.completeness(), Completeness::Complete);
        assert!(solved.residual().is_none());
        assert!(
            solved
                .solutions()
                .difference(solved.domain(), &mut ctx)
                .unwrap()
                .is_empty(),
            "case {case_idx}: solutions must be a subset of domain"
        );

        let rf = RationalFunction::from_term(&ring, &expr, &mut ctx).unwrap();
        let zero_alg = rat_alg(0, 1, &mut ctx);
        for pt in &test_points {
            let in_domain = solved.domain().contains(pt, &mut ctx).unwrap();
            let in_solutions = solved.solutions().contains(pt, &mut ctx).unwrap();
            match evaluate_rational_function(&rf, pt, &mut ctx) {
                Err(err) if err.kind() == ErrorKind::Fault(FaultKind::OutsideDomain) => {
                    assert!(
                        !in_domain,
                        "case {case_idx}: pole/hole must be excluded from domain"
                    );
                    assert!(
                        !in_solutions,
                        "case {case_idx}: pole/hole must be excluded from solutions"
                    );
                }
                Ok(val) => {
                    assert!(
                        in_domain,
                        "case {case_idx}: defined point must lie in domain"
                    );
                    let ord = val.compare(&zero_alg, &mut ctx).unwrap();
                    let expected = match rel_op {
                        Relation::Lt => ord == Ordering::Less,
                        Relation::Le => ord != Ordering::Greater,
                        Relation::Gt => ord == Ordering::Greater,
                        Relation::Ge => ord != Ordering::Less,
                        Relation::Eq => ord == Ordering::Equal,
                        Relation::Ne => ord != Ordering::Equal,
                        other => panic!("unexpected relation {other:?}"),
                    };
                    assert_eq!(
                        in_solutions, expected,
                        "case {case_idx}: pointwise mismatch for {rel_op:?}"
                    );
                }
                Err(other) => panic!("unexpected evaluation error: {other}"),
            }
        }
    }
}

#[test]
fn relation_boolean_combinations_and_domain_intersection() {
    let mut ctx = roomy_context();
    let x = Term::symbol("x", &mut ctx).unwrap();
    let y = Term::symbol("y", &mut ctx).unwrap();
    let t = Term::symbol("t", &mut ctx).unwrap();
    let zero = Term::number(Rational::from(0_i64), &mut ctx).unwrap();
    let one = Term::number(Rational::from(1_i64), &mut ctx).unwrap();
    let two = Term::number(Rational::from(2_i64), &mut ctx).unwrap();

    // 1/x > 0 and x <= 2 => solutions (0, 2], domain (-inf, 0) U (0, inf).
    let inv_x = one.divide(&x, &mut ctx).unwrap();
    let r1 = solve_condition(
        &Term::comparison(Relation::Gt, &inv_x, &zero, &mut ctx).unwrap(),
        "x",
        &mut ctx,
    )
    .unwrap();
    let r2 = solve_condition(
        &Term::comparison(Relation::Le, &x, &two, &mut ctx).unwrap(),
        "x",
        &mut ctx,
    )
    .unwrap();
    let both = r1.and(&r2, &mut ctx).unwrap();
    assert_eq!(both.completeness(), Completeness::Complete);
    assert_eq!(
        both.solutions().format_display(&mut ctx).unwrap(),
        "Ioc(0, 2)"
    );
    assert_eq!(
        both.domain().format_display(&mut ctx).unwrap(),
        "union(Iio(0), Ioi(0))"
    );

    // Removable hole preserved in domain: (x - 1)/(x - 1) == 1.
    let xm1 = x.subtract(&one, &mut ctx).unwrap();
    let hole_expr = xm1.divide(&xm1, &mut ctx).unwrap();
    let r_hole = solve_condition(
        &Term::comparison(Relation::Eq, &hole_expr, &one, &mut ctx).unwrap(),
        "x",
        &mut ctx,
    )
    .unwrap();
    assert_eq!(
        r_hole.domain().format_display(&mut ctx).unwrap(),
        "union(Iio(1), Ioi(1))"
    );
    assert_eq!(
        r_hole.solutions().format_display(&mut ctx).unwrap(),
        "union(Iio(1), Ioi(1))"
    );

    // Domain intersection across two relations: 1/x > 0 OR (x - 1)/(x - 1) == 1.
    let joined = r1.or(&r_hole, &mut ctx).unwrap();
    assert_eq!(
        joined.domain().format_display(&mut ctx).unwrap(),
        "union(Iio(0), Ioo(0, 1), Ioi(1))"
    );
    assert_eq!(
        joined.solutions().format_display(&mut ctx).unwrap(),
        "union(Iio(0), Ioo(0, 1), Ioi(1))"
    );

    // Negation keeps domain: not(1/x > 0) => solutions (-inf, 0), domain (-inf, 0) U (0, inf).
    let neg_r1 = r1.not(&mut ctx).unwrap();
    assert_eq!(
        neg_r1.solutions().format_display(&mut ctx).unwrap(),
        "Iio(0)"
    );
    assert_eq!(
        neg_r1.domain().format_display(&mut ctx).unwrap(),
        "union(Iio(0), Ioi(0))"
    );

    // Compound boolean condition via solve_condition matches RealRelation::or.
    let t2 = t.power(2, &mut ctx).unwrap();
    let c_t1 = Term::comparison(Relation::Lt, &t2, &one, &mut ctx).unwrap();
    let c_t2 = Term::comparison(Relation::Ge, &t, &one, &mut ctx).unwrap();
    let or_cond = Term::or(&[c_t1, c_t2], &mut ctx).unwrap();
    let rel_t = solve_condition(&or_cond, "t", &mut ctx).unwrap();
    assert_eq!(rel_t.variable(), "t");
    assert_eq!(
        rel_t.solutions().format_display(&mut ctx).unwrap(),
        "Ioi(-1)"
    );
    assert_eq!(rel_t.domain().format_display(&mut ctx).unwrap(), "reals()");

    // VariableMismatch negative.
    let err_var = r1.and(&rel_t, &mut ctx).unwrap_err();
    assert_eq!(
        err_var.kind(),
        ErrorKind::Fault(FaultKind::VariableMismatch)
    );
    let err_var_or = r1.or(&rel_t, &mut ctx).unwrap_err();
    assert_eq!(
        err_var_or.kind(),
        ErrorKind::Fault(FaultKind::VariableMismatch)
    );

    // UnknownSymbol negative: x < y under variable x.
    let foreign = Term::comparison(Relation::Lt, &x, &y, &mut ctx).unwrap();
    let err_sym = solve_condition(&foreign, "x", &mut ctx).unwrap_err();
    assert_eq!(err_sym.kind(), ErrorKind::Fault(FaultKind::UnknownSymbol));

    // DivisionByZero negative: denominator collapses to zero polynomial (x - x)^(-1)
    // fails at Term construction; test RationalFunction zero-denominator via (x + 1)/(x + 1 - x - 1)
    // is caught by Term, while a nested polynomial cancellation (x^2 - 1)/(x*(x-1) + x - x^2 - 1 + 1)
    // is caught in RationalFunction::from_term.
    let poly_zero_den = parse("(x - 1)*(x + 1) - (x^2 - 1)", &mut ctx).unwrap();
    let bad_div = one.divide(&poly_zero_den, &mut ctx).unwrap();
    let bad_cond = Term::comparison(Relation::Gt, &bad_div, &zero, &mut ctx).unwrap();
    let err_div = solve_condition(&bad_cond, "x", &mut ctx).unwrap_err();
    assert_eq!(err_div.kind(), ErrorKind::Fault(FaultKind::DivisionByZero));
}

#[test]
fn transcendental_relations_return_unsolved_and_partial_with_residual() {
    let mut ctx = roomy_context();
    let x = Term::symbol("x", &mut ctx).unwrap();
    let zero = Term::number(Rational::from(0_i64), &mut ctx).unwrap();
    let sin_x = Term::call("sin", std::slice::from_ref(&x), &mut ctx).unwrap();

    // Pure transcendental atom => Unsolved.
    let c_sin = Term::comparison(Relation::Gt, &sin_x, &zero, &mut ctx).unwrap();
    let r_sin = solve_condition(&c_sin, "x", &mut ctx).unwrap();
    assert_eq!(r_sin.completeness(), Completeness::Unsolved);
    assert!(r_sin.solutions().is_empty());
    assert!(r_sin.domain().is_reals());
    assert!(r_sin.residual().unwrap().equals(&c_sin, &mut ctx).unwrap());
    let sin_text = r_sin.format_display(&mut ctx).unwrap();
    assert_eq!(
        sin_text,
        "completeness=unsolved; solutions=union(); domain=reals(); residual=sin(x) > 0"
    );

    // Mixed conjunction and(x > 0, sin(x) > 0) => PartialWithResidual.
    let c_pos = Term::comparison(Relation::Gt, &x, &zero, &mut ctx).unwrap();
    let c_and = Term::and(&[c_pos.clone(), c_sin.clone()], &mut ctx).unwrap();
    let r_and = solve_condition(&c_and, "x", &mut ctx).unwrap();
    assert_eq!(r_and.completeness(), Completeness::PartialWithResidual);
    assert!(r_and.solutions().is_empty());
    assert!(r_and.residual().unwrap().equals(&c_sin, &mut ctx).unwrap());

    // Mixed disjunction or(x > 0, sin(x) > 0) => PartialWithResidual with solved part Ioi(0).
    let c_or = Term::or(&[c_pos, c_sin.clone()], &mut ctx).unwrap();
    let r_or = solve_condition(&c_or, "x", &mut ctx).unwrap();
    assert_eq!(r_or.completeness(), Completeness::PartialWithResidual);
    assert_eq!(r_or.solutions().format_display(&mut ctx).unwrap(), "Ioi(0)");
    assert!(r_or.residual().unwrap().equals(&c_sin, &mut ctx).unwrap());
    let or_text = r_or.format_display(&mut ctx).unwrap();
    assert_eq!(
        or_text,
        "completeness=partial; solutions=Ioi(0); domain=reals(); residual=sin(x) > 0"
    );

    // Conservative completeness rule: Complete(empty) ∩ Unsolved => PartialWithResidual
    // (residual is never dropped).
    let x2 = x.power(2, &mut ctx).unwrap();
    let c_impossible = Term::comparison(Relation::Lt, &x2, &zero, &mut ctx).unwrap();
    let r_impossible = solve_condition(&c_impossible, "x", &mut ctx).unwrap();
    assert_eq!(r_impossible.completeness(), Completeness::Complete);
    assert!(r_impossible.solutions().is_empty());
    let r_conservative = r_impossible.and(&r_sin, &mut ctx).unwrap();
    assert_eq!(
        r_conservative.completeness(),
        Completeness::PartialWithResidual
    );
    assert!(r_conservative.solutions().is_empty());
    assert!(
        r_conservative
            .residual()
            .unwrap()
            .equals(&c_sin, &mut ctx)
            .unwrap()
    );

    // Negation of Unsolved stays conservative (empty solutions, negated residual).
    let r_not_sin = r_sin.not(&mut ctx).unwrap();
    assert_eq!(r_not_sin.completeness(), Completeness::Unsolved);
    assert!(r_not_sin.solutions().is_empty());
    let expected_not = Term::not(&c_sin, &mut ctx).unwrap();
    assert!(
        r_not_sin
            .residual()
            .unwrap()
            .equals(&expected_not, &mut ctx)
            .unwrap()
    );

    // RealRelation display output bounds: exact succeeds, -1 fails with OutputBytes.
    let mut exact_ctx = Context::new(
        roomy_limits().with_max_output_bytes(or_text.len() as u64),
        CancelFlag::new(),
    );
    assert_eq!(r_or.format_display(&mut exact_ctx).unwrap(), or_text);
    assert_eq!(exact_ctx.output_used(), or_text.len() as u64);

    let mut below_ctx = Context::new(
        roomy_limits().with_max_output_bytes((or_text.len() as u64) - 1),
        CancelFlag::new(),
    );
    let err = r_or.format_display(&mut below_ctx).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        err.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::OutputBytes)
    );
    assert_eq!(below_ctx.retained(), Storage::ZERO);
}

#[test]
fn invalid_interval_rejected_with_existing_fault_kind() {
    let mut ctx = roomy_context();
    let one = rat_alg(1, 1, &mut ctx);
    let two = rat_alg(2, 1, &mut ctx);
    let sqrt2 = root_alg("x^2 - 2", 1, &mut ctx);
    let sqrt3 = root_alg("x^2 - 3", 1, &mut ctx);

    let invalid_cases = [
        (Endpoint::Finite(two), Endpoint::Finite(one), true, true),
        (
            Endpoint::Finite(sqrt3),
            Endpoint::Finite(sqrt2),
            false,
            false,
        ),
        (
            Endpoint::NegativeInfinity,
            Endpoint::Finite(rat_alg(0, 1, &mut ctx)),
            true,
            true,
        ),
        (
            Endpoint::Finite(rat_alg(0, 1, &mut ctx)),
            Endpoint::PositiveInfinity,
            true,
            true,
        ),
        (
            Endpoint::PositiveInfinity,
            Endpoint::Finite(rat_alg(0, 1, &mut ctx)),
            false,
            false,
        ),
        (
            Endpoint::Finite(rat_alg(0, 1, &mut ctx)),
            Endpoint::NegativeInfinity,
            false,
            false,
        ),
        (
            Endpoint::PositiveInfinity,
            Endpoint::NegativeInfinity,
            false,
            false,
        ),
        (
            Endpoint::PositiveInfinity,
            Endpoint::PositiveInfinity,
            false,
            false,
        ),
        (
            Endpoint::NegativeInfinity,
            Endpoint::NegativeInfinity,
            false,
            false,
        ),
    ];

    for (lo, hi, lc, uc) in invalid_cases {
        let err = RealSet::interval(lo, hi, lc, uc, &mut ctx).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::InvalidInterval));
    }
}

#[test]
fn real_relations_fixture_288_rows_match_expected() {
    assert_eq!(REAL_RELATIONS_FIXTURE.len(), 24_570);
    assert_eq!(
        sha256_hex(REAL_RELATIONS_FIXTURE.as_bytes()),
        REAL_RELATIONS_SHA256
    );

    let mut lines = REAL_RELATIONS_FIXTURE.lines();
    assert_eq!(lines.next(), Some(REAL_RELATIONS_HEADER));

    let mut ctx = roomy_context();
    let zero = Term::number(Rational::from(0_i64), &mut ctx).unwrap();
    let mut row_count = 0_usize;
    let mut op_counts = [0_usize; 6];

    for (line_idx, line) in lines.enumerate() {
        assert!(!line.is_empty(), "blank line at row {}", line_idx + 2);
        assert!(
            !line.starts_with('#'),
            "comment line at row {}",
            line_idx + 2
        );
        let cols: Vec<&str> = line.split('\t').collect();
        assert_eq!(cols.len(), 5, "expected 5 columns at row {}", line_idx + 2);

        let id = cols[0];
        let source = cols[1];
        let op_str = cols[2];
        let expected_sol_str = cols[3];
        let expected_dom_str = cols[4];

        let (rel_op, op_slot) = match op_str {
            "<" => (Relation::Lt, 0),
            "<=" => (Relation::Le, 1),
            ">" => (Relation::Gt, 2),
            ">=" => (Relation::Ge, 3),
            "==" => (Relation::Eq, 4),
            "!=" => (Relation::Ne, 5),
            other => panic!("unknown operator {other} at id {id}"),
        };
        op_counts[op_slot] += 1;

        let lhs = parse(source, &mut ctx).unwrap();
        let cond = Term::comparison(rel_op, &lhs, &zero, &mut ctx).unwrap();
        let solved = solve_condition(&cond, "x", &mut ctx).unwrap();

        let expected_sol = parse_frozen_set(expected_sol_str, &mut ctx);
        let expected_dom = parse_frozen_set(expected_dom_str, &mut ctx);

        assert_eq!(
            solved.completeness(),
            Completeness::Complete,
            "row {id} ({op_str}) must be Complete"
        );
        assert!(solved.residual().is_none());
        assert!(
            solved.domain().equals(&expected_dom, &mut ctx).unwrap(),
            "row {id} ({source} {op_str} 0): domain mismatch: got {}, expected {}",
            solved.domain().format_display(&mut ctx).unwrap(),
            expected_dom.format_display(&mut ctx).unwrap()
        );
        assert!(
            solved.solutions().equals(&expected_sol, &mut ctx).unwrap(),
            "row {id} ({source} {op_str} 0): solutions mismatch: got {}, expected {}",
            solved.solutions().format_display(&mut ctx).unwrap(),
            expected_sol.format_display(&mut ctx).unwrap()
        );
        row_count += 1;
    }

    assert_eq!(row_count, 288);
    assert_eq!(op_counts, [48, 48, 48, 48, 48, 48]);
}

#[test]
fn real_sets_representative_inputs_exact_limits_and_one_below() {
    let mut setup = roomy_context();
    let sqrt2 = root_alg("x^2 - 2", 1, &mut setup);
    let sqrt3 = root_alg("x^2 - 3", 1, &mut setup);
    let zero = rat_alg(0, 1, &mut setup);
    let two = rat_alg(2, 1, &mut setup);

    let set_a = RealSet::interval(
        Endpoint::Finite(zero),
        Endpoint::Finite(sqrt2.clone()),
        true,
        true,
        &mut setup,
    )
    .unwrap();
    let set_b = RealSet::interval(
        Endpoint::Finite(sqrt2.clone()),
        Endpoint::Finite(sqrt3),
        false,
        true,
        &mut setup,
    )
    .unwrap();
    let set_c = RealSet::interval(
        Endpoint::NegativeInfinity,
        Endpoint::Finite(two),
        false,
        false,
        &mut setup,
    )
    .unwrap();

    let x = Term::symbol("x", &mut setup).unwrap();
    let zero_term = Term::number(Rational::from(0_i64), &mut setup).unwrap();
    let rational_expr = parse("(x^2 - 2)/(x - 1)", &mut setup).unwrap();
    let rational_cond =
        Term::comparison(Relation::Ge, &rational_expr, &zero_term, &mut setup).unwrap();
    let sin_x = Term::call("sin", std::slice::from_ref(&x), &mut setup).unwrap();
    let mixed_cond = Term::or(
        &[
            Term::comparison(Relation::Gt, &x, &zero_term, &mut setup).unwrap(),
            Term::comparison(Relation::Gt, &sin_x, &zero_term, &mut setup).unwrap(),
        ],
        &mut setup,
    )
    .unwrap();
    let solved_rat = solve_condition(&rational_cond, "x", &mut setup).unwrap();
    let solved_mixed = solve_condition(&mixed_cond, "x", &mut setup).unwrap();

    type OpRunner<'a> = (
        &'a str,
        Box<dyn Fn(&mut Context) -> kalyx::Result<(Storage, Option<u64>)> + 'a>,
    );
    let ops: Vec<OpRunner<'_>> = vec![
        (
            "set_union_alg",
            Box::new(|ctx| set_a.union(&set_b, ctx).map(|v| (v.storage(), None))),
        ),
        (
            "set_intersection_alg",
            Box::new(|ctx| set_a.intersection(&set_c, ctx).map(|v| (v.storage(), None))),
        ),
        (
            "set_difference_alg",
            Box::new(|ctx| set_c.difference(&set_a, ctx).map(|v| (v.storage(), None))),
        ),
        (
            "set_complement_alg",
            Box::new(|ctx| set_a.complement(ctx).map(|v| (v.storage(), None))),
        ),
        (
            "set_contains_alg",
            Box::new(|ctx| {
                let _ = set_a.contains(&sqrt2, ctx)?;
                Ok((Storage::ZERO, None))
            }),
        ),
        (
            "set_display_alg",
            Box::new(|ctx| {
                let text = set_a.format_display(ctx)?;
                Ok((Storage::ZERO, Some(text.len() as u64)))
            }),
        ),
        (
            "solve_rational_ineq",
            Box::new(|ctx| solve_condition(&rational_cond, "x", ctx).map(|v| (v.storage(), None))),
        ),
        (
            "solve_mixed_transcendental",
            Box::new(|ctx| solve_condition(&mixed_cond, "x", ctx).map(|v| (v.storage(), None))),
        ),
        (
            "relation_and",
            Box::new(|ctx| {
                solved_rat
                    .and(&solved_mixed, ctx)
                    .map(|v| (v.storage(), None))
            }),
        ),
        (
            "relation_display",
            Box::new(|ctx| {
                let text = solved_mixed.format_display(ctx)?;
                Ok((Storage::ZERO, Some(text.len() as u64)))
            }),
        ),
    ];

    let sentinel = Storage::new(7, 42);
    for (label, run) in &ops {
        let mut measure = roomy_context();
        let (val_storage, out_bytes) = run(&mut measure).unwrap();
        let exact_work = measure.work_used();
        assert!(exact_work > 0, "{label} must charge positive work");
        assert_eq!(measure.retained(), Storage::ZERO);

        // Exact max_work succeeds and preserves non-zero retained sentinel.
        let mut exact_ctx =
            Context::new(roomy_limits().with_max_work(exact_work), CancelFlag::new());
        let _token = exact_ctx.reserve(sentinel).unwrap();
        assert!(
            run(&mut exact_ctx).is_ok(),
            "{label} should succeed at exact max_work={exact_work}"
        );
        assert_eq!(exact_ctx.retained(), sentinel);

        // One below max_work fails with ResourceLimit(Work) and preserves sentinel.
        let mut below_work = Context::new(
            roomy_limits().with_max_work(exact_work - 1),
            CancelFlag::new(),
        );
        let _token = below_work.reserve(sentinel).unwrap();
        let err = run(&mut below_work).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::ResourceLimit, "{label} work - 1");
        assert_eq!(
            err.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::Work)
        );
        assert_eq!(below_work.retained(), sentinel);

        // Value storage bounds (nodes and storage_bytes) fail cleanly at storage - 1.
        if val_storage.nodes > 1 {
            let mut node_ctx = Context::new(
                roomy_limits().with_max_nodes(sentinel.nodes + val_storage.nodes - 1),
                CancelFlag::new(),
            );
            let _token = node_ctx.reserve(sentinel).unwrap();
            let err = run(&mut node_ctx).unwrap_err();
            assert_eq!(err.kind(), ErrorKind::ResourceLimit, "{label} nodes - 1");
            assert_eq!(
                err.exceeded().unwrap().id(),
                &LimitId::Field(LimitField::Nodes)
            );
            assert_eq!(node_ctx.retained(), sentinel);
        }
        if val_storage.bytes > 1 {
            let mut byte_ctx = Context::new(
                roomy_limits().with_max_storage_bytes(sentinel.bytes + val_storage.bytes - 1),
                CancelFlag::new(),
            );
            let _token = byte_ctx.reserve(sentinel).unwrap();
            let err = run(&mut byte_ctx).unwrap_err();
            assert_eq!(err.kind(), ErrorKind::ResourceLimit, "{label} bytes - 1");
            assert_eq!(
                err.exceeded().unwrap().id(),
                &LimitId::Field(LimitField::StorageBytes)
            );
            assert_eq!(byte_ctx.retained(), sentinel);
        }

        // Output byte bounds for display operations.
        if let Some(exact_out) = out_bytes {
            let mut exact_out_ctx = Context::new(
                roomy_limits().with_max_output_bytes(exact_out),
                CancelFlag::new(),
            );
            let _token = exact_out_ctx.reserve(sentinel).unwrap();
            assert!(run(&mut exact_out_ctx).is_ok());
            assert_eq!(exact_out_ctx.retained(), sentinel);

            let mut below_out_ctx = Context::new(
                roomy_limits().with_max_output_bytes(exact_out - 1),
                CancelFlag::new(),
            );
            let _token = below_out_ctx.reserve(sentinel).unwrap();
            let err = run(&mut below_out_ctx).unwrap_err();
            assert_eq!(err.kind(), ErrorKind::ResourceLimit, "{label} output - 1");
            assert_eq!(
                err.exceeded().unwrap().id(),
                &LimitId::Field(LimitField::OutputBytes)
            );
            assert_eq!(below_out_ctx.retained(), sentinel);
        }
    }
}

#[test]
fn real_sets_representative_inputs_cancelled_at_every_charge_point() {
    let mut setup = roomy_context();
    let sqrt2 = root_alg("x^2 - 2", 1, &mut setup);
    let sqrt3 = root_alg("x^2 - 3", 1, &mut setup);
    let zero = rat_alg(0, 1, &mut setup);

    let set_a = RealSet::interval(
        Endpoint::Finite(zero),
        Endpoint::Finite(sqrt2.clone()),
        true,
        true,
        &mut setup,
    )
    .unwrap();
    let set_b = RealSet::interval(
        Endpoint::Finite(sqrt2.clone()),
        Endpoint::Finite(sqrt3),
        false,
        true,
        &mut setup,
    )
    .unwrap();
    let set_a_snapshot = set_a.clone();
    let set_b_snapshot = set_b.clone();

    let rational_expr = parse("(x - 1)/(x + 1)", &mut setup).unwrap();
    let zero_term = Term::number(Rational::from(0_i64), &mut setup).unwrap();
    let cond = Term::comparison(Relation::Gt, &rational_expr, &zero_term, &mut setup).unwrap();
    let rel = solve_condition(&cond, "x", &mut setup).unwrap();
    let rel_snapshot = rel.clone();

    type Runner<'a> = (&'a str, Box<dyn Fn(&mut Context) -> kalyx::Result<()> + 'a>);
    let ops: Vec<Runner<'_>> = vec![
        (
            "union",
            Box::new(|ctx| set_a.union(&set_b, ctx).map(|_| ())),
        ),
        (
            "difference",
            Box::new(|ctx| set_a.difference(&set_b, ctx).map(|_| ())),
        ),
        (
            "contains",
            Box::new(|ctx| set_a.contains(&sqrt2, ctx).map(|_| ())),
        ),
        (
            "set_display",
            Box::new(|ctx| set_a.format_display(ctx).map(|_| ())),
        ),
        (
            "solve_rational",
            Box::new(|ctx| solve_condition(&cond, "x", ctx).map(|_| ())),
        ),
        ("relation_not", Box::new(|ctx| rel.not(ctx).map(|_| ()))),
        (
            "relation_display",
            Box::new(|ctx| rel.format_display(ctx).map(|_| ())),
        ),
    ];

    let sentinel = Storage::new(7, 42);
    for (label, run) in &ops {
        let probe = CountdownProbe::new(0);
        let mut measure = Context::with_observers(
            roomy_limits(),
            Box::new(StaticClock),
            Box::new(probe.clone()),
        );
        run(&mut measure).unwrap();
        let total_polls = probe.poll_count();
        assert!(total_polls > 0, "{label} must poll cancellation");

        for k in 1..=total_polls {
            let cancel_probe = CountdownProbe::new(k);
            let mut ctx = Context::with_observers(
                roomy_limits(),
                Box::new(StaticClock),
                Box::new(cancel_probe),
            );
            let _token = ctx.reserve(sentinel).unwrap();
            let err = run(&mut ctx).unwrap_err();
            assert_eq!(
                err.kind(),
                ErrorKind::Cancelled,
                "{label} poll {k}/{total_polls} must return Cancelled"
            );
            assert_eq!(
                ctx.retained(),
                sentinel,
                "{label} poll {k}/{total_polls} must preserve retained storage"
            );
        }
    }

    // Inputs remained untouched across all cancellations.
    assert!(set_a.equals(&set_a_snapshot, &mut setup).unwrap());
    assert!(set_b.equals(&set_b_snapshot, &mut setup).unwrap());
    assert!(rel.equals(&rel_snapshot, &mut setup).unwrap());
}

#[test]
fn real_sets_deep_input_passes_on_2mib_stack() {
    let handle = std::thread::Builder::new()
        .name("real-sets-2mib".to_string())
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            let mut ctx = roomy_context();

            // Deeply nested boolean condition (500 alternating not / and levels).
            let x = Term::symbol("x", &mut ctx).unwrap();
            let zero = Term::number(Rational::from(0_i64), &mut ctx).unwrap();
            let base = Term::comparison(Relation::Gt, &x, &zero, &mut ctx).unwrap();
            let mut nested = base;
            for step in 0..500_usize {
                if step % 2 == 0 {
                    nested = Term::not(&nested, &mut ctx).unwrap();
                } else {
                    let t = Term::truth(true, &mut ctx).unwrap();
                    nested = Term::and(&[nested, t], &mut ctx).unwrap();
                }
            }
            let rel: RealRelation = solve_condition(&nested, "x", &mut ctx).unwrap();
            assert_eq!(rel.completeness(), Completeness::Complete);
            // 250 negations (even count) preserves x > 0.
            assert_eq!(rel.solutions().format_display(&mut ctx).unwrap(), "Ioi(0)");

            // Multi-interval RealSet with 200 disjoint closed intervals [2k, 2k+1].
            let mut multi = RealSet::empty(&mut ctx).unwrap();
            for k in 0..200_i64 {
                let lo = rat_alg(2 * k, 1, &mut ctx);
                let hi = rat_alg(2 * k + 1, 1, &mut ctx);
                let piece = RealSet::interval(
                    Endpoint::Finite(lo),
                    Endpoint::Finite(hi),
                    true,
                    true,
                    &mut ctx,
                )
                .unwrap();
                multi = multi.union(&piece, &mut ctx).unwrap();
            }
            assert_eq!(multi.intervals().len(), 200);
            let comp = multi.complement(&mut ctx).unwrap();
            assert_eq!(comp.intervals().len(), 201);
            assert!(
                comp.complement(&mut ctx)
                    .unwrap()
                    .equals(&multi, &mut ctx)
                    .unwrap()
            );
            let probe = rat_alg(399, 1, &mut ctx);
            assert!(multi.contains(&probe, &mut ctx).unwrap());
            assert!(!comp.contains(&probe, &mut ctx).unwrap());
            let displayed = multi.format_display(&mut ctx).unwrap();
            assert!(displayed.starts_with("union(Icc(0, 1), "));
            assert!(displayed.ends_with("Icc(398, 399))"));
        })
        .unwrap();
    handle.join().unwrap();
}

#[test]
fn ineq_and_real_relation_witness_completeness() {
    let mut ctx = roomy_context();

    // Complete rational inequality via both `execute("ineq", ...)` and `solve_condition`.
    let out_complete = execute(&Request::new("ineq", "x", "1/x > 0"), &mut ctx);
    let Ok(Settled::Value(Answer::RealRelation(cmd_complete))) = out_complete.into_result() else {
        panic!("expected Answer::RealRelation for complete inequality");
    };
    assert_eq!(cmd_complete.completeness(), Completeness::Complete);
    assert!(cmd_complete.residual().is_none());
    let cond_complete = parse_condition("1/x > 0", &mut ctx).unwrap();
    let lib_complete = solve_condition(&cond_complete, "x", &mut ctx).unwrap();
    assert!(cmd_complete.equals(&lib_complete, &mut ctx).unwrap());

    // PartialWithResidual from mixed rational + transcendental conjunction.
    let out_partial = execute(
        &Request::new("ineq", "x", "and(x > 0, sin(x) > 0)"),
        &mut ctx,
    );
    let Ok(Settled::Value(Answer::RealRelation(cmd_partial))) = out_partial.into_result() else {
        panic!("expected Answer::RealRelation for partial inequality");
    };
    assert_eq!(
        cmd_partial.completeness(),
        Completeness::PartialWithResidual
    );
    assert!(cmd_partial.residual().is_some());
    let cond_partial = parse_condition("and(x > 0, sin(x) > 0)", &mut ctx).unwrap();
    let lib_partial = solve_condition(&cond_partial, "x", &mut ctx).unwrap();
    assert!(cmd_partial.equals(&lib_partial, &mut ctx).unwrap());

    // Unsolved from pure transcendental comparison.
    let out_unsolved = execute(&Request::new("ineq", "x", "sin(x) > 0"), &mut ctx);
    let Ok(Settled::Value(Answer::RealRelation(cmd_unsolved))) = out_unsolved.into_result() else {
        panic!("expected Answer::RealRelation for unsolved inequality");
    };
    assert_eq!(cmd_unsolved.completeness(), Completeness::Unsolved);
    assert!(cmd_unsolved.residual().is_some());
    let cond_unsolved = parse_condition("sin(x) > 0", &mut ctx).unwrap();
    let lib_unsolved = solve_condition(&cond_unsolved, "x", &mut ctx).unwrap();
    assert!(cmd_unsolved.equals(&lib_unsolved, &mut ctx).unwrap());

    // Architecture component table records RealSet / RealRelation as production
    // callers of `Completeness` and links the real-sets contract.
    let architecture = include_str!("../docs/architecture.md");
    assert!(architecture.contains("`RealSet` / `RealRelation` (`Completeness`, implemented"));
    assert!(architecture.contains("components/real-sets/contract.md"));
}
