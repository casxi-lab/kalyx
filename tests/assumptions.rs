//! Integration tests for `kalyx::assumptions`: symbol properties, explicit
//! scopes, name validation, storage metering, query decisions, registered
//! function inference, and contradiction faults.

#![forbid(unsafe_code)]
#![deny(clippy::float_arithmetic)]
#![allow(
    clippy::panic,
    clippy::unwrap_used,
    clippy::expect_used,
    reason = "integration tests unwrap setup values and panic with context on failed assertions"
)]

#[allow(
    dead_code,
    reason = "the test support module also serves other integration test files"
)]
mod support;

use std::collections::HashSet;
use std::panic::catch_unwind;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering as AtomicOrdering};

use kalyx::assumptions::{Assumptions, Property};
use kalyx::context::{CancelFlag, CancelProbe, Clock, Storage, StorageCost};
use kalyx::number::{Integer, Rational};
use kalyx::term::Term;
use kalyx::{
    Context, Error, ErrorClass, ErrorKind, Evidence, FaultKind, LimitAmount, LimitField, LimitId,
    LimitScope, Limits, Span, Truth,
};
use support::Sequence;

fn default_context() -> Context {
    Context::new(Limits::new(), CancelFlag::new())
}

fn rational(num: i64, den: i64, ctx: &mut Context) -> Rational {
    Rational::new(Integer::from(num), Integer::from(den), ctx).unwrap()
}

fn assert_decision(actual: (Truth, Evidence), expected: (Truth, Evidence), label: &str) {
    assert_eq!(actual, expected, "{label}");
    assert_eq!(actual.1.truth(), actual.0, "truth mismatch for {label}");
    assert_ne!(
        actual.1,
        Evidence::NumericEvidence,
        "unexpected numeric evidence for {label}"
    );
}

#[test]
fn property_from_str_and_display_round_trip_and_non_exhaustive() {
    let expected = [
        (Property::Complex, "complex"),
        (Property::Real, "real"),
        (Property::Integer, "integer"),
        (Property::Positive, "positive"),
        (Property::Negative, "negative"),
        (Property::Nonnegative, "nonnegative"),
        (Property::Nonpositive, "nonpositive"),
        (Property::Zero, "zero"),
        (Property::Nonzero, "nonzero"),
    ];

    assert_eq!(Property::ALL.len(), expected.len());

    let mut seen = HashSet::new();
    for (idx, (variant, name)) in expected.into_iter().enumerate() {
        assert_eq!(Property::ALL[idx], variant);
        assert_eq!(variant.to_string(), name);
        let parsed: Property = name.parse().unwrap();
        assert_eq!(parsed, variant);
        assert!(seen.insert(variant), "duplicate variant {variant:?}");
    }
    assert_eq!(seen.len(), 9);

    for (i, left) in Property::ALL.iter().enumerate() {
        for (j, right) in Property::ALL.iter().enumerate() {
            assert_eq!(left == right, i == j);
        }
    }

    // `Property` is `#[non_exhaustive]`, so callers outside the crate require a wildcard arm.
    let label = match Property::Real {
        Property::Complex => "complex",
        _ => "subset",
    };
    assert_eq!(label, "subset");
}

#[test]
fn property_from_str_rejects_unknown_and_non_lowercase_names() {
    for bad in [
        "",
        "Real",
        "POSITIVE",
        "NonNegative",
        "is_real",
        "nonnegative ",
        " positive",
        "real\n",
        "rational",
        "even",
        "prime",
    ] {
        let err = bad.parse::<Property>().unwrap_err();
        assert_eq!(
            err.kind(),
            ErrorKind::Fault(FaultKind::Syntax),
            "input: {bad:?}"
        );
        assert_eq!(err.kind().class(), ErrorClass::Input, "input: {bad:?}");
        assert_eq!(err.span(), None, "input: {bad:?}");
    }
}

#[test]
fn explicit_scopes_are_independent_values_without_global_state() {
    let mut ctx = default_context();
    let empty = Assumptions::new();
    assert_eq!(empty, Assumptions::default());
    assert!(empty.is_empty());
    assert_eq!(empty.len(), 0);
    assert!(!empty.contains_symbol("x"));

    let scope_a = empty.with("x", Property::Positive, true, &mut ctx).unwrap();
    let scope_b = empty.with("y", Property::Negative, true, &mut ctx).unwrap();

    // Original scopes and fresh scopes remain independent.
    assert!(empty.is_empty());
    assert!(Assumptions::new().is_empty());
    assert!(scope_a.contains_symbol("x"));
    assert!(!scope_a.contains_symbol("y"));
    assert!(scope_b.contains_symbol("y"));
    assert!(!scope_b.contains_symbol("x"));
    assert_eq!(
        scope_a
            .ask_symbol("y", Property::Negative, &mut ctx)
            .unwrap(),
        (Truth::Unknown, Evidence::Unknown)
    );
    assert_eq!(
        scope_b
            .ask_symbol("x", Property::Positive, &mut ctx)
            .unwrap(),
        (Truth::Unknown, Evidence::Unknown)
    );

    // Canonical omission of `Complex` and idempotence on same or wider properties.
    assert_eq!(
        empty.with("x", Property::Complex, true, &mut ctx).unwrap(),
        empty
    );
    assert_eq!(
        scope_a
            .with("x", Property::Positive, true, &mut ctx)
            .unwrap(),
        scope_a
    );
    assert_eq!(
        scope_a.with("x", Property::Real, true, &mut ctx).unwrap(),
        scope_a
    );
    assert_eq!(
        scope_a
            .with("x", Property::Nonzero, true, &mut ctx)
            .unwrap(),
        scope_a
    );
    assert_eq!(
        empty
            .with("x", Property::Nonnegative, true, &mut ctx)
            .unwrap()
            .with("x", Property::Zero, false, &mut ctx)
            .unwrap(),
        scope_a
    );

    // Commutativity and associativity of `merge`.
    let scope_c = empty
        .with("x", Property::Integer, true, &mut ctx)
        .unwrap()
        .with("z", Property::Nonzero, true, &mut ctx)
        .unwrap();

    let ab = scope_a.merge(&scope_b, &mut ctx).unwrap();
    let ba = scope_b.merge(&scope_a, &mut ctx).unwrap();
    assert_eq!(ab, ba);

    let ac = scope_a.merge(&scope_c, &mut ctx).unwrap();
    let ca = scope_c.merge(&scope_a, &mut ctx).unwrap();
    assert_eq!(ac, ca);

    let ab_c = ab.merge(&scope_c, &mut ctx).unwrap();
    let bc = scope_b.merge(&scope_c, &mut ctx).unwrap();
    let a_bc = scope_a.merge(&bc, &mut ctx).unwrap();
    assert_eq!(ab_c, a_bc);
    assert_decision(
        ab_c.ask_symbol("x", Property::Positive, &mut ctx).unwrap(),
        (Truth::True, Evidence::Proved),
        "x positive after merge",
    );
    assert_decision(
        ab_c.ask_symbol("x", Property::Integer, &mut ctx).unwrap(),
        (Truth::True, Evidence::Proved),
        "x integer after merge",
    );
    assert_decision(
        ab_c.ask_symbol("y", Property::Negative, &mut ctx).unwrap(),
        (Truth::True, Evidence::Proved),
        "y negative after merge",
    );
    assert_decision(
        ab_c.ask_symbol("z", Property::Nonzero, &mut ctx).unwrap(),
        (Truth::True, Evidence::Proved),
        "z nonzero after merge",
    );
}

#[test]
fn reserved_name_pi_is_rejected_as_assumption_name() {
    let mut ctx = default_context();
    let frame = ctx.enter_frame().unwrap();
    ctx.set_frame_cost(&frame, Storage::new(2, 16)).unwrap();
    let base = Assumptions::new()
        .with("x", Property::Real, true, &mut ctx)
        .unwrap();
    let retained_before = ctx.retained();

    for holds in [true, false] {
        let before = base.clone();
        let err = base
            .with("pi", Property::Real, holds, &mut ctx)
            .unwrap_err();
        assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::Unsupported));
        assert_eq!(err.kind().class(), ErrorClass::Input);
        assert_eq!(err.span(), Span::new(0, 2));
        assert_eq!(base, before);
        assert_eq!(ctx.retained(), retained_before);
    }

    let err = base
        .ask_symbol("pi", Property::Positive, &mut ctx)
        .unwrap_err();
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::Unsupported));
    assert_eq!(err.kind().class(), ErrorClass::Input);
    assert_eq!(err.span(), Span::new(0, 2));
    assert_eq!(ctx.retained(), retained_before);
}

#[test]
fn reserved_name_i_is_rejected_as_assumption_name() {
    let mut ctx = default_context();
    let _temp = ctx.reserve(Storage::new(1, 8)).unwrap();
    let base = Assumptions::new()
        .with("x", Property::Real, true, &mut ctx)
        .unwrap();
    let retained_before = ctx.retained();

    for holds in [true, false] {
        let before = base.clone();
        let err = base
            .with("i", Property::Complex, holds, &mut ctx)
            .unwrap_err();
        assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::Unsupported));
        assert_eq!(err.kind().class(), ErrorClass::Input);
        assert_eq!(err.span(), Span::new(0, 1));
        assert_eq!(base, before);
        assert_eq!(ctx.retained(), retained_before);
    }

    let err = base
        .ask_symbol("i", Property::Nonzero, &mut ctx)
        .unwrap_err();
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::Unsupported));
    assert_eq!(err.kind().class(), ErrorClass::Input);
    assert_eq!(err.span(), Span::new(0, 1));
    assert_eq!(ctx.retained(), retained_before);
}

#[test]
fn reserved_name_undefined_is_rejected_as_assumption_name() {
    let mut ctx = default_context();
    let base = Assumptions::new()
        .with("x", Property::Integer, true, &mut ctx)
        .unwrap();
    let retained_before = ctx.retained();

    for holds in [true, false] {
        let before = base.clone();
        let err = base
            .with("undefined", Property::Real, holds, &mut ctx)
            .unwrap_err();
        assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::Unsupported));
        assert_eq!(err.kind().class(), ErrorClass::Input);
        assert_eq!(err.span(), Span::new(0, 9));
        assert_eq!(base, before);
        assert_eq!(ctx.retained(), retained_before);
    }

    let err = base
        .ask_symbol("undefined", Property::Zero, &mut ctx)
        .unwrap_err();
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::Unsupported));
    assert_eq!(err.kind().class(), ErrorClass::Input);
    assert_eq!(err.span(), Span::new(0, 9));
    assert_eq!(ctx.retained(), retained_before);

    for (bad, span_start, span_end) in [("", 0, 0), ("1x", 0, 1), ("x-y", 1, 2), ("a b", 1, 2)] {
        let err_with = base.with(bad, Property::Real, true, &mut ctx).unwrap_err();
        assert_eq!(
            err_with.kind(),
            ErrorKind::Fault(FaultKind::Syntax),
            "{bad}"
        );
        assert_eq!(err_with.span(), Span::new(span_start, span_end), "{bad}");
        assert_eq!(ctx.retained(), retained_before);

        let err_ask = base.ask_symbol(bad, Property::Real, &mut ctx).unwrap_err();
        assert_eq!(err_ask.kind(), ErrorKind::Fault(FaultKind::Syntax), "{bad}");
        assert_eq!(err_ask.span(), Span::new(span_start, span_end), "{bad}");
        assert_eq!(ctx.retained(), retained_before);
    }
}

#[test]
fn assumptions_construction_meters_storage_cost() {
    let mut ctx = default_context();
    let empty = Assumptions::new();
    assert_eq!(empty.storage(), Storage::new(1, 8));

    let one = empty.with("x", Property::Real, true, &mut ctx).unwrap();
    assert_eq!(one.len(), 1);
    assert_eq!(one.storage(), Storage::new(2, 10));

    // Narrowing an existing symbol keeps the same storage cost.
    let narrowed = one.with("x", Property::Positive, true, &mut ctx).unwrap();
    assert_eq!(narrowed.storage(), Storage::new(2, 10));

    let many = one
        .with("alpha", Property::Integer, true, &mut ctx)
        .unwrap()
        .with("zeta", Property::Nonzero, true, &mut ctx)
        .unwrap();
    // 3 symbols => nodes = 3 + 1 = 4; bytes = 8 + (1+1) + (5+1) + (4+1) = 21.
    assert_eq!(many.len(), 3);
    assert_eq!(many.storage(), Storage::new(4, 21));

    // Exact nodes limit passes; one below fails with LimitField::Nodes at LimitScope::Value.
    let mut exact_nodes = Context::new(
        Limits::new().with_max_nodes(2).with_max_storage_bytes(64),
        CancelFlag::new(),
    );
    let built = empty
        .with("x", Property::Real, true, &mut exact_nodes)
        .unwrap();
    assert_eq!(built.storage(), Storage::new(2, 10));

    let mut tight_nodes = Context::new(
        Limits::new().with_max_nodes(1).with_max_storage_bytes(64),
        CancelFlag::new(),
    );
    let err_nodes = empty
        .with("x", Property::Real, true, &mut tight_nodes)
        .unwrap_err();
    assert_eq!(err_nodes.kind(), ErrorKind::ResourceLimit);
    let exceeded = err_nodes.exceeded().unwrap();
    assert_eq!(exceeded.id(), &LimitId::Field(LimitField::Nodes));
    assert_eq!(exceeded.scope(), Some(LimitScope::Value));
    assert_eq!(tight_nodes.retained(), Storage::ZERO);

    // Exact bytes limit passes; one below fails with LimitField::StorageBytes at LimitScope::Value.
    let mut exact_bytes = Context::new(
        Limits::new().with_max_nodes(8).with_max_storage_bytes(10),
        CancelFlag::new(),
    );
    assert_eq!(
        empty
            .with("x", Property::Real, true, &mut exact_bytes)
            .unwrap()
            .storage(),
        Storage::new(2, 10)
    );

    let mut tight_bytes = Context::new(
        Limits::new().with_max_nodes(8).with_max_storage_bytes(9),
        CancelFlag::new(),
    );
    let err_bytes = empty
        .with("x", Property::Real, true, &mut tight_bytes)
        .unwrap_err();
    assert_eq!(err_bytes.kind(), ErrorKind::ResourceLimit);
    let exceeded = err_bytes.exceeded().unwrap();
    assert_eq!(exceeded.id(), &LimitId::Field(LimitField::StorageBytes));
    assert_eq!(exceeded.scope(), Some(LimitScope::Value));
    assert_eq!(tight_bytes.retained(), Storage::ZERO);

    // Retained frame + temporary headroom is accounted for in both `with` and `merge`.
    let scope_a = empty.with("a", Property::Real, true, &mut ctx).unwrap();
    let scope_b = empty
        .with("bc", Property::Positive, true, &mut ctx)
        .unwrap();
    // Merged storage: nodes = 3, bytes = 8 + (1+1) + (2+1) = 13.
    let mut retained_ctx = Context::new(
        Limits::new().with_max_nodes(6).with_max_storage_bytes(23),
        CancelFlag::new(),
    );
    let frame = retained_ctx.enter_frame().unwrap();
    retained_ctx
        .set_frame_cost(&frame, Storage::new(2, 6))
        .unwrap();
    let _temp = retained_ctx.reserve(Storage::new(1, 4)).unwrap();
    // Retained = (3, 10); headroom = (3, 13), exact fit for `with` and `merge`.
    let extended = scope_a
        .with("bc", Property::Positive, true, &mut retained_ctx)
        .unwrap();
    assert_eq!(extended.storage(), Storage::new(3, 13));
    let merged = scope_a.merge(&scope_b, &mut retained_ctx).unwrap();
    assert_eq!(merged.storage(), Storage::new(3, 13));

    // One node or one byte tighter fails `with` and `merge` without modifying inputs or `retained()`.
    let mut short_ctx = Context::new(
        Limits::new().with_max_nodes(6).with_max_storage_bytes(22),
        CancelFlag::new(),
    );
    let frame_s = short_ctx.enter_frame().unwrap();
    short_ctx
        .set_frame_cost(&frame_s, Storage::new(2, 6))
        .unwrap();
    let _temp_s = short_ctx.reserve(Storage::new(1, 4)).unwrap();
    let retained_before = short_ctx.retained();
    let err_with = scope_a
        .with("bc", Property::Positive, true, &mut short_ctx)
        .unwrap_err();
    assert_eq!(err_with.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        err_with.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::StorageBytes)
    );
    assert_eq!(
        err_with.exceeded().unwrap().scope(),
        Some(LimitScope::Value)
    );
    assert_eq!(short_ctx.retained(), retained_before);

    let err_merge = scope_a.merge(&scope_b, &mut short_ctx).unwrap_err();
    assert_eq!(err_merge.kind(), ErrorKind::ResourceLimit);
    let exceeded = err_merge.exceeded().unwrap();
    assert_eq!(exceeded.id(), &LimitId::Field(LimitField::StorageBytes));
    assert_eq!(exceeded.scope(), Some(LimitScope::Value));
    assert_eq!(short_ctx.retained(), retained_before);
    assert_eq!(scope_a.len(), 1);
    assert_eq!(scope_b.len(), 1);
}

#[test]
fn queries_return_proved_refuted_and_unknown_with_matching_truth() {
    let mut ctx = default_context();
    let scope = Assumptions::new()
        .with("p", Property::Positive, true, &mut ctx)
        .unwrap()
        .with("n", Property::Negative, true, &mut ctx)
        .unwrap()
        .with("z", Property::Zero, true, &mut ctx)
        .unwrap()
        .with("r", Property::Real, true, &mut ctx)
        .unwrap()
        .with("nz_int", Property::Integer, true, &mut ctx)
        .unwrap()
        .with("nz_int", Property::Nonzero, true, &mut ctx)
        .unwrap()
        .with("nn", Property::Nonnegative, true, &mut ctx)
        .unwrap()
        .with("np", Property::Nonpositive, true, &mut ctx)
        .unwrap();

    // Unconstrained symbol: only `Complex` is proved.
    for prop in Property::ALL {
        let expected = if prop == Property::Complex {
            (Truth::True, Evidence::Proved)
        } else {
            (Truth::Unknown, Evidence::Unknown)
        };
        assert_decision(
            scope.ask_symbol("u", prop, &mut ctx).unwrap(),
            expected,
            &format!("unconstrained {prop}"),
        );
    }

    // Direct symbol checks across all 9 properties.
    let zero_proved = [
        Property::Complex,
        Property::Real,
        Property::Integer,
        Property::Nonnegative,
        Property::Nonpositive,
        Property::Zero,
    ];
    for prop in Property::ALL {
        let expected = if zero_proved.contains(&prop) {
            (Truth::True, Evidence::Proved)
        } else {
            (Truth::False, Evidence::Refuted)
        };
        assert_decision(
            scope.ask_symbol("z", prop, &mut ctx).unwrap(),
            expected,
            &format!("z as {prop}"),
        );
    }

    assert_decision(
        scope.ask_symbol("p", Property::Positive, &mut ctx).unwrap(),
        (Truth::True, Evidence::Proved),
        "p positive",
    );
    assert_decision(
        scope
            .ask_symbol("p", Property::Nonpositive, &mut ctx)
            .unwrap(),
        (Truth::False, Evidence::Refuted),
        "p nonpositive",
    );
    assert_decision(
        scope.ask_symbol("p", Property::Integer, &mut ctx).unwrap(),
        (Truth::Unknown, Evidence::Unknown),
        "p integer",
    );
    assert_decision(
        scope.ask_symbol("n", Property::Negative, &mut ctx).unwrap(),
        (Truth::True, Evidence::Proved),
        "n negative",
    );
    assert_decision(
        scope
            .ask_symbol("n", Property::Nonnegative, &mut ctx)
            .unwrap(),
        (Truth::False, Evidence::Refuted),
        "n nonnegative",
    );
    assert_decision(
        scope
            .ask_symbol("nz_int", Property::Integer, &mut ctx)
            .unwrap(),
        (Truth::True, Evidence::Proved),
        "nz_int integer",
    );
    assert_decision(
        scope
            .ask_symbol("nz_int", Property::Zero, &mut ctx)
            .unwrap(),
        (Truth::False, Evidence::Refuted),
        "nz_int zero",
    );
    assert_decision(
        scope
            .ask_symbol("nz_int", Property::Positive, &mut ctx)
            .unwrap(),
        (Truth::Unknown, Evidence::Unknown),
        "nz_int positive",
    );
    assert_decision(
        scope
            .ask_symbol("nn", Property::Negative, &mut ctx)
            .unwrap(),
        (Truth::False, Evidence::Refuted),
        "nn negative",
    );
    assert_decision(
        scope
            .ask_symbol("np", Property::Positive, &mut ctx)
            .unwrap(),
        (Truth::False, Evidence::Refuted),
        "np positive",
    );

    // Compound term queries: numbers, constants `pi` and `i`, powers, products, sums.
    let pi = Term::constant("pi", &mut ctx).unwrap();
    let i_unit = Term::constant("i", &mut ctx).unwrap();
    let half = Term::number(rational(1, 2, &mut ctx), &mut ctx).unwrap();
    let neg_three = Term::number(Rational::from(-3_i64), &mut ctx).unwrap();
    let r = Term::symbol("r", &mut ctx).unwrap();
    let p = Term::symbol("p", &mut ctx).unwrap();
    let n = Term::symbol("n", &mut ctx).unwrap();
    let one = Term::number(Rational::from(1_i64), &mut ctx).unwrap();
    let two = Term::number(Rational::from(2_i64), &mut ctx).unwrap();

    assert_decision(
        scope.query(&half, Property::Positive, &mut ctx).unwrap(),
        (Truth::True, Evidence::Proved),
        "1/2 positive",
    );
    assert_decision(
        scope.query(&half, Property::Integer, &mut ctx).unwrap(),
        (Truth::False, Evidence::Refuted),
        "1/2 integer",
    );
    assert_decision(
        scope
            .query(&neg_three, Property::Integer, &mut ctx)
            .unwrap(),
        (Truth::True, Evidence::Proved),
        "-3 integer",
    );
    assert_decision(
        scope.query(&pi, Property::Positive, &mut ctx).unwrap(),
        (Truth::True, Evidence::Proved),
        "pi positive",
    );
    assert_decision(
        scope.query(&pi, Property::Integer, &mut ctx).unwrap(),
        (Truth::False, Evidence::Refuted),
        "pi integer",
    );
    assert_decision(
        scope.query(&i_unit, Property::Nonzero, &mut ctx).unwrap(),
        (Truth::True, Evidence::Proved),
        "i nonzero",
    );
    assert_decision(
        scope.query(&i_unit, Property::Real, &mut ctx).unwrap(),
        (Truth::False, Evidence::Refuted),
        "i real",
    );

    let r_sq = r.power(2, &mut ctx).unwrap();
    assert_decision(
        scope.query(&r_sq, Property::Nonnegative, &mut ctx).unwrap(),
        (Truth::True, Evidence::Proved),
        "r^2 nonnegative",
    );
    assert_decision(
        scope.query(&r_sq, Property::Negative, &mut ctx).unwrap(),
        (Truth::False, Evidence::Refuted),
        "r^2 negative",
    );
    assert_decision(
        scope.query(&r_sq, Property::Positive, &mut ctx).unwrap(),
        (Truth::Unknown, Evidence::Unknown),
        "r^2 positive",
    );

    let r_inv = r.power(-1, &mut ctx).unwrap();
    assert_decision(
        scope.query(&r_inv, Property::Nonzero, &mut ctx).unwrap(),
        (Truth::True, Evidence::Proved),
        "r^-1 nonzero",
    );
    assert_decision(
        scope.query(&r_inv, Property::Positive, &mut ctx).unwrap(),
        (Truth::Unknown, Evidence::Unknown),
        "r^-1 positive",
    );

    let r_inv_sq = r.power(-2, &mut ctx).unwrap();
    assert_decision(
        scope
            .query(&r_inv_sq, Property::Positive, &mut ctx)
            .unwrap(),
        (Truth::True, Evidence::Proved),
        "r^-2 positive",
    );

    let z_sym = Term::symbol("z", &mut ctx).unwrap();
    let z_inv = z_sym.power(-1, &mut ctx).unwrap();
    assert_decision(
        scope.query(&z_inv, Property::Zero, &mut ctx).unwrap(),
        (Truth::Unknown, Evidence::Unknown),
        "0^-1 zero unknown",
    );
    assert_decision(
        scope.query(&z_inv, Property::Nonzero, &mut ctx).unwrap(),
        (Truth::Unknown, Evidence::Unknown),
        "0^-1 nonzero unknown",
    );

    let r_sq_plus_one = Term::sum(&[r_sq, one], &mut ctx).unwrap();
    assert_decision(
        scope
            .query(&r_sq_plus_one, Property::Positive, &mut ctx)
            .unwrap(),
        (Truth::True, Evidence::Proved),
        "r^2 + 1 positive",
    );

    let n_times_n = Term::product(&[n.clone(), n.clone()], &mut ctx).unwrap();
    assert_decision(
        scope
            .query(&n_times_n, Property::Positive, &mut ctx)
            .unwrap(),
        (Truth::True, Evidence::Proved),
        "n * n positive",
    );

    let p_times_n = Term::product(&[p.clone(), n], &mut ctx).unwrap();
    assert_decision(
        scope
            .query(&p_times_n, Property::Negative, &mut ctx)
            .unwrap(),
        (Truth::True, Evidence::Proved),
        "p * n negative",
    );

    let r_plus_i = Term::sum(&[r, i_unit], &mut ctx).unwrap();
    assert_decision(
        scope.query(&r_plus_i, Property::Nonzero, &mut ctx).unwrap(),
        (Truth::True, Evidence::Proved),
        "r + i nonzero",
    );
    assert_decision(
        scope.query(&r_plus_i, Property::Real, &mut ctx).unwrap(),
        (Truth::False, Evidence::Refuted),
        "r + i real",
    );

    let pi_plus_two = Term::sum(&[pi, two], &mut ctx).unwrap();
    assert_decision(
        scope
            .query(&pi_plus_two, Property::Positive, &mut ctx)
            .unwrap(),
        (Truth::True, Evidence::Proved),
        "pi + 2 positive",
    );
    assert_decision(
        scope
            .query(&pi_plus_two, Property::Integer, &mut ctx)
            .unwrap(),
        (Truth::Unknown, Evidence::Unknown),
        "pi + 2 integer",
    );
}

#[test]
fn assumption_queries_never_produce_or_upgrade_numeric_evidence() {
    let mut ctx = default_context();
    let scope = Assumptions::new()
        .with("p", Property::Positive, true, &mut ctx)
        .unwrap()
        .with("n", Property::Negative, true, &mut ctx)
        .unwrap()
        .with("r", Property::Real, true, &mut ctx)
        .unwrap()
        .with("s", Property::Real, true, &mut ctx)
        .unwrap();

    let p = Term::symbol("p", &mut ctx).unwrap();
    let n = Term::symbol("n", &mut ctx).unwrap();
    let r = Term::symbol("r", &mut ctx).unwrap();
    let s = Term::symbol("s", &mut ctx).unwrap();
    let u = Term::symbol("u", &mut ctx).unwrap();
    let v = Term::symbol("v", &mut ctx).unwrap();
    let pi = Term::constant("pi", &mut ctx).unwrap();
    let one = Term::number(Rational::from(1_i64), &mut ctx).unwrap();

    let p_plus_n = Term::sum(&[p, n], &mut ctx).unwrap();
    let r2_minus_s2 = r
        .power(2, &mut ctx)
        .unwrap()
        .subtract(&s.power(2, &mut ctx).unwrap(), &mut ctx)
        .unwrap();
    let sin_plus_cos = Term::sum(
        &[
            Term::call("sin", std::slice::from_ref(&r), &mut ctx).unwrap(),
            Term::call("cos", std::slice::from_ref(&r), &mut ctx).unwrap(),
        ],
        &mut ctx,
    )
    .unwrap();
    let r_minus_pi = r.subtract(&pi, &mut ctx).unwrap();
    let exp_minus_one = Term::call("exp", std::slice::from_ref(&r), &mut ctx)
        .unwrap()
        .subtract(&one, &mut ctx)
        .unwrap();
    let u2_plus_v2 = Term::sum(
        &[u.power(2, &mut ctx).unwrap(), v.power(2, &mut ctx).unwrap()],
        &mut ctx,
    )
    .unwrap();

    let cases: [(&str, &Term, &[Property]); 6] = [
        (
            "p + n",
            &p_plus_n,
            &[
                Property::Zero,
                Property::Positive,
                Property::Negative,
                Property::Nonnegative,
                Property::Nonpositive,
                Property::Nonzero,
                Property::Integer,
            ],
        ),
        (
            "r^2 - s^2",
            &r2_minus_s2,
            &[
                Property::Zero,
                Property::Positive,
                Property::Negative,
                Property::Nonnegative,
                Property::Nonzero,
            ],
        ),
        (
            "sin(r) + cos(r)",
            &sin_plus_cos,
            &[
                Property::Zero,
                Property::Positive,
                Property::Negative,
                Property::Nonzero,
                Property::Integer,
            ],
        ),
        (
            "r - pi",
            &r_minus_pi,
            &[Property::Zero, Property::Positive, Property::Integer],
        ),
        (
            "exp(r) - 1",
            &exp_minus_one,
            &[Property::Zero, Property::Positive, Property::Negative],
        ),
        (
            "u^2 + v^2",
            &u2_plus_v2,
            &[Property::Real, Property::Nonnegative, Property::Zero],
        ),
    ];

    for (label, term, props) in cases {
        for &prop in props {
            let result = scope.query(term, prop, &mut ctx).unwrap();
            assert_decision(
                result,
                (Truth::Unknown, Evidence::Unknown),
                &format!("{label} as {prop}"),
            );
        }
    }
}

#[test]
fn inference_covers_all_eleven_registered_functions() {
    let mut ctx = default_context();
    let empty = Assumptions::new();
    let real = empty.with("x", Property::Real, true, &mut ctx).unwrap();
    let pos = empty.with("x", Property::Positive, true, &mut ctx).unwrap();
    let neg = empty.with("x", Property::Negative, true, &mut ctx).unwrap();
    let nonneg = empty
        .with("x", Property::Nonnegative, true, &mut ctx)
        .unwrap();
    let nonzero = empty.with("x", Property::Nonzero, true, &mut ctx).unwrap();
    let zero = empty.with("x", Property::Zero, true, &mut ctx).unwrap();

    let x = Term::symbol("x", &mut ctx).unwrap();
    let n = Term::symbol("n", &mut ctx).unwrap();
    let three = Term::number(Rational::from(3_i64), &mut ctx).unwrap();

    // sin, cos, tan: RealOnReals
    for (fname, unknown_prop) in [
        ("sin", Property::Positive),
        ("cos", Property::Integer),
        ("tan", Property::Zero),
    ] {
        let call = Term::call(fname, std::slice::from_ref(&x), &mut ctx).unwrap();
        assert_decision(
            real.query(&call, Property::Real, &mut ctx).unwrap(),
            (Truth::True, Evidence::Proved),
            &format!("{fname}(real) real"),
        );
        assert_decision(
            empty.query(&call, Property::Real, &mut ctx).unwrap(),
            (Truth::Unknown, Evidence::Unknown),
            &format!("{fname}(complex) real"),
        );
        assert_decision(
            real.query(&call, unknown_prop, &mut ctx).unwrap(),
            (Truth::Unknown, Evidence::Unknown),
            &format!("{fname}(real) {unknown_prop}"),
        );
    }

    // asin, acos, atan: RealValued
    for (fname, unknown_props) in [
        ("asin", [Property::Positive, Property::Integer]),
        ("acos", [Property::Nonnegative, Property::Zero]),
        ("atan", [Property::Positive, Property::Integer]),
    ] {
        let call = Term::call(fname, std::slice::from_ref(&x), &mut ctx).unwrap();
        assert_decision(
            empty.query(&call, Property::Real, &mut ctx).unwrap(),
            (Truth::True, Evidence::Proved),
            &format!("{fname}(unconstrained) real"),
        );
        assert_decision(
            real.query(&call, Property::Real, &mut ctx).unwrap(),
            (Truth::True, Evidence::Proved),
            &format!("{fname}(real) real"),
        );
        for prop in unknown_props {
            assert_decision(
                empty.query(&call, prop, &mut ctx).unwrap(),
                (Truth::Unknown, Evidence::Unknown),
                &format!("{fname}(unconstrained) {prop}"),
            );
        }
    }

    // exp: Exponential
    let exp_x = Term::call("exp", std::slice::from_ref(&x), &mut ctx).unwrap();
    assert_decision(
        real.query(&exp_x, Property::Positive, &mut ctx).unwrap(),
        (Truth::True, Evidence::Proved),
        "exp(real) positive",
    );
    assert_decision(
        real.query(&exp_x, Property::Nonpositive, &mut ctx).unwrap(),
        (Truth::False, Evidence::Refuted),
        "exp(real) nonpositive",
    );
    assert_decision(
        empty.query(&exp_x, Property::Nonzero, &mut ctx).unwrap(),
        (Truth::True, Evidence::Proved),
        "exp(unconstrained) nonzero",
    );
    assert_decision(
        empty.query(&exp_x, Property::Zero, &mut ctx).unwrap(),
        (Truth::False, Evidence::Refuted),
        "exp(unconstrained) zero",
    );
    assert_decision(
        empty.query(&exp_x, Property::Positive, &mut ctx).unwrap(),
        (Truth::Unknown, Evidence::Unknown),
        "exp(unconstrained) positive",
    );
    assert_decision(
        empty.query(&exp_x, Property::Real, &mut ctx).unwrap(),
        (Truth::Unknown, Evidence::Unknown),
        "exp(unconstrained) real",
    );

    // log: Logarithm
    let log_x = Term::call("log", std::slice::from_ref(&x), &mut ctx).unwrap();
    assert_decision(
        pos.query(&log_x, Property::Real, &mut ctx).unwrap(),
        (Truth::True, Evidence::Proved),
        "log(positive) real",
    );
    assert_decision(
        pos.query(&log_x, Property::Positive, &mut ctx).unwrap(),
        (Truth::Unknown, Evidence::Unknown),
        "log(positive) positive",
    );
    assert_decision(
        real.query(&log_x, Property::Real, &mut ctx).unwrap(),
        (Truth::Unknown, Evidence::Unknown),
        "log(real) real",
    );
    assert_decision(
        nonneg.query(&log_x, Property::Real, &mut ctx).unwrap(),
        (Truth::Unknown, Evidence::Unknown),
        "log(nonnegative) real",
    );

    // sqrt: Root
    let sqrt_x = Term::call("sqrt", std::slice::from_ref(&x), &mut ctx).unwrap();
    assert_decision(
        pos.query(&sqrt_x, Property::Positive, &mut ctx).unwrap(),
        (Truth::True, Evidence::Proved),
        "sqrt(positive) positive",
    );
    assert_decision(
        pos.query(&sqrt_x, Property::Nonpositive, &mut ctx).unwrap(),
        (Truth::False, Evidence::Refuted),
        "sqrt(positive) nonpositive",
    );
    assert_decision(
        nonneg
            .query(&sqrt_x, Property::Nonnegative, &mut ctx)
            .unwrap(),
        (Truth::True, Evidence::Proved),
        "sqrt(nonnegative) nonnegative",
    );
    assert_decision(
        nonneg.query(&sqrt_x, Property::Positive, &mut ctx).unwrap(),
        (Truth::Unknown, Evidence::Unknown),
        "sqrt(nonnegative) positive",
    );
    assert_decision(
        nonzero.query(&sqrt_x, Property::Nonzero, &mut ctx).unwrap(),
        (Truth::True, Evidence::Proved),
        "sqrt(nonzero) nonzero",
    );
    assert_decision(
        neg.query(&sqrt_x, Property::Real, &mut ctx).unwrap(),
        (Truth::False, Evidence::Refuted),
        "sqrt(negative) real",
    );
    assert_decision(
        real.query(&sqrt_x, Property::Real, &mut ctx).unwrap(),
        (Truth::Unknown, Evidence::Unknown),
        "sqrt(real) real",
    );

    // rootn: Root
    let rootn_lit = Term::call("rootn", &[x.clone(), three], &mut ctx).unwrap();
    assert_decision(
        pos.query(&rootn_lit, Property::Positive, &mut ctx).unwrap(),
        (Truth::True, Evidence::Proved),
        "rootn(positive, 3) positive",
    );
    assert_decision(
        neg.query(&rootn_lit, Property::Nonzero, &mut ctx).unwrap(),
        (Truth::True, Evidence::Proved),
        "rootn(negative, 3) nonzero",
    );
    assert_decision(
        neg.query(&rootn_lit, Property::Real, &mut ctx).unwrap(),
        (Truth::False, Evidence::Refuted),
        "rootn(negative, 3) real",
    );
    assert_decision(
        real.query(&rootn_lit, Property::Real, &mut ctx).unwrap(),
        (Truth::Unknown, Evidence::Unknown),
        "rootn(real, 3) real",
    );

    let rootn_sym = Term::call("rootn", &[x.clone(), n], &mut ctx).unwrap();
    assert_decision(
        neg.query(&rootn_sym, Property::Real, &mut ctx).unwrap(),
        (Truth::Unknown, Evidence::Unknown),
        "rootn(negative, n) real",
    );
    assert_decision(
        neg.query(&rootn_sym, Property::Nonzero, &mut ctx).unwrap(),
        (Truth::True, Evidence::Proved),
        "rootn(negative, n) nonzero",
    );

    // abs: Modulus
    let abs_x = Term::call("abs", std::slice::from_ref(&x), &mut ctx).unwrap();
    assert_decision(
        empty
            .query(&abs_x, Property::Nonnegative, &mut ctx)
            .unwrap(),
        (Truth::True, Evidence::Proved),
        "abs(unconstrained) nonnegative",
    );
    assert_decision(
        empty.query(&abs_x, Property::Negative, &mut ctx).unwrap(),
        (Truth::False, Evidence::Refuted),
        "abs(unconstrained) negative",
    );
    assert_decision(
        empty.query(&abs_x, Property::Positive, &mut ctx).unwrap(),
        (Truth::Unknown, Evidence::Unknown),
        "abs(unconstrained) positive",
    );
    assert_decision(
        empty.query(&abs_x, Property::Zero, &mut ctx).unwrap(),
        (Truth::Unknown, Evidence::Unknown),
        "abs(unconstrained) zero",
    );
    assert_decision(
        nonzero.query(&abs_x, Property::Positive, &mut ctx).unwrap(),
        (Truth::True, Evidence::Proved),
        "abs(nonzero) positive",
    );
    assert_decision(
        nonzero.query(&abs_x, Property::Zero, &mut ctx).unwrap(),
        (Truth::False, Evidence::Refuted),
        "abs(nonzero) zero",
    );
    assert_decision(
        zero.query(&abs_x, Property::Zero, &mut ctx).unwrap(),
        (Truth::True, Evidence::Proved),
        "abs(zero) zero",
    );
}

#[test]
fn consistent_narrowing_and_compatible_merge_succeed() {
    let mut ctx = default_context();
    let narrowed = Assumptions::new()
        .with("x", Property::Real, true, &mut ctx)
        .unwrap()
        .with("x", Property::Nonnegative, true, &mut ctx)
        .unwrap()
        .with("x", Property::Nonzero, true, &mut ctx)
        .unwrap();
    assert_decision(
        narrowed
            .ask_symbol("x", Property::Positive, &mut ctx)
            .unwrap(),
        (Truth::True, Evidence::Proved),
        "narrowed x positive",
    );
    assert_decision(
        narrowed.ask_symbol("x", Property::Zero, &mut ctx).unwrap(),
        (Truth::False, Evidence::Refuted),
        "narrowed x zero",
    );

    let negated = Assumptions::new()
        .with("x", Property::Real, true, &mut ctx)
        .unwrap()
        .with("x", Property::Zero, false, &mut ctx)
        .unwrap()
        .with("x", Property::Negative, false, &mut ctx)
        .unwrap();
    assert_eq!(negated, narrowed);

    let left = Assumptions::new()
        .with("x", Property::Real, true, &mut ctx)
        .unwrap()
        .with("y", Property::Integer, true, &mut ctx)
        .unwrap()
        .with("w", Property::Nonnegative, true, &mut ctx)
        .unwrap();
    let right = Assumptions::new()
        .with("x", Property::Positive, true, &mut ctx)
        .unwrap()
        .with("z", Property::Nonzero, true, &mut ctx)
        .unwrap()
        .with("w", Property::Nonpositive, true, &mut ctx)
        .unwrap();

    let merged = left.merge(&right, &mut ctx).unwrap();
    assert_eq!(merged.len(), 4);
    assert_decision(
        merged
            .ask_symbol("x", Property::Positive, &mut ctx)
            .unwrap(),
        (Truth::True, Evidence::Proved),
        "merged x positive",
    );
    assert_decision(
        merged.ask_symbol("y", Property::Integer, &mut ctx).unwrap(),
        (Truth::True, Evidence::Proved),
        "merged y integer",
    );
    assert_decision(
        merged.ask_symbol("z", Property::Nonzero, &mut ctx).unwrap(),
        (Truth::True, Evidence::Proved),
        "merged z nonzero",
    );
    assert_decision(
        merged.ask_symbol("w", Property::Zero, &mut ctx).unwrap(),
        (Truth::True, Evidence::Proved),
        "merged w zero",
    );
}

#[test]
fn contradictory_single_symbol_facts_report_contradictory_assumptions() {
    let mut ctx = default_context();
    let _temp = ctx.reserve(Storage::new(2, 12)).unwrap();
    let retained_before = ctx.retained();

    let pos = Assumptions::new()
        .with("x", Property::Positive, true, &mut ctx)
        .unwrap();
    let pos_before = pos.clone();
    let err = pos
        .with("x", Property::Negative, true, &mut ctx)
        .unwrap_err();
    assert_eq!(
        err.kind(),
        ErrorKind::Fault(FaultKind::ContradictoryAssumptions)
    );
    assert_eq!(err.kind().class(), ErrorClass::Input);
    assert_eq!(err.span(), None);
    assert_eq!(pos, pos_before);
    assert_eq!(ctx.retained(), retained_before);

    let empty = Assumptions::new();
    let err_not_complex = empty
        .with("x", Property::Complex, false, &mut ctx)
        .unwrap_err();
    assert_eq!(
        err_not_complex.kind(),
        ErrorKind::Fault(FaultKind::ContradictoryAssumptions)
    );
    assert_eq!(err_not_complex.kind().class(), ErrorClass::Input);
    assert_eq!(err_not_complex.span(), None);
    assert!(empty.is_empty());
    assert_eq!(ctx.retained(), retained_before);

    let zero = empty.with("x", Property::Zero, true, &mut ctx).unwrap();
    let zero_before = zero.clone();
    let err_zero = zero.with("x", Property::Zero, false, &mut ctx).unwrap_err();
    assert_eq!(
        err_zero.kind(),
        ErrorKind::Fault(FaultKind::ContradictoryAssumptions)
    );
    assert_eq!(err_zero.kind().class(), ErrorClass::Input);
    assert_eq!(err_zero.span(), None);
    assert_eq!(zero, zero_before);
    assert_eq!(ctx.retained(), retained_before);
}

#[test]
fn contradictory_scope_merge_reports_contradictory_assumptions() {
    let mut ctx = default_context();
    let frame = ctx.enter_frame().unwrap();
    ctx.set_frame_cost(&frame, Storage::new(1, 8)).unwrap();
    let retained_before = ctx.retained();

    let left = Assumptions::new()
        .with("a", Property::Real, true, &mut ctx)
        .unwrap()
        .with("x", Property::Positive, true, &mut ctx)
        .unwrap()
        .with("z", Property::Nonzero, true, &mut ctx)
        .unwrap();
    let right = Assumptions::new()
        .with("b", Property::Integer, true, &mut ctx)
        .unwrap()
        .with("x", Property::Nonpositive, true, &mut ctx)
        .unwrap();

    let left_before = left.clone();
    let right_before = right.clone();

    let err = left.merge(&right, &mut ctx).unwrap_err();
    assert_eq!(
        err.kind(),
        ErrorKind::Fault(FaultKind::ContradictoryAssumptions)
    );
    assert_eq!(err.kind().class(), ErrorClass::Input);
    assert_eq!(err.span(), None);
    assert!(err.exceeded().is_none());
    assert!(err.frames().is_empty());
    assert!(!err.message().is_empty());
    assert_eq!(err.to_string(), err.message());

    assert_eq!(left, left_before);
    assert_eq!(right, right_before);
    assert_eq!(ctx.retained(), retained_before);
}

// ---------------------------------------------------------------------------
// Resource bounds, cancellation, rollback, deep traversal, and random calls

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

fn assert_resource_limit(
    err: &Error,
    expected_field: LimitField,
    expected_scope: Option<LimitScope>,
    expected_allowed: u64,
    expected_required: u64,
    label: &str,
) {
    assert_eq!(err.kind(), ErrorKind::ResourceLimit, "{label}: {err}");
    let exceeded = err.exceeded().unwrap();
    assert_eq!(exceeded.id(), &LimitId::Field(expected_field), "{label}");
    assert_eq!(exceeded.scope(), expected_scope, "{label}");
    assert_eq!(exceeded.allowed(), expected_allowed, "{label}");
    assert_eq!(
        exceeded.amount(),
        LimitAmount::Required(expected_required),
        "{label}"
    );
}

fn run_scope_construction_and_merge(ctx: &mut Context) -> kalyx::Result<Assumptions> {
    let empty = Assumptions::new();
    let s1 =
        empty
            .with("x", Property::Positive, true, ctx)?
            .with("y", Property::Real, true, ctx)?;
    let s2 =
        empty
            .with("y", Property::Nonzero, true, ctx)?
            .with("z", Property::Integer, true, ctx)?;
    s1.merge(&s2, ctx)
}

fn verify_merged_scope(merged: &Assumptions) {
    assert_eq!(merged.storage(), Storage::new(4, 14));
    let mut check_ctx = default_context();
    assert_decision(
        merged
            .ask_symbol("x", Property::Positive, &mut check_ctx)
            .unwrap(),
        (Truth::True, Evidence::Proved),
        "merged x positive",
    );
    assert_decision(
        merged
            .ask_symbol("y", Property::Real, &mut check_ctx)
            .unwrap(),
        (Truth::True, Evidence::Proved),
        "merged y real",
    );
    assert_decision(
        merged
            .ask_symbol("y", Property::Nonzero, &mut check_ctx)
            .unwrap(),
        (Truth::True, Evidence::Proved),
        "merged y nonzero",
    );
    assert_decision(
        merged
            .ask_symbol("y", Property::Positive, &mut check_ctx)
            .unwrap(),
        (Truth::Unknown, Evidence::Unknown),
        "merged y positive",
    );
    assert_decision(
        merged
            .ask_symbol("z", Property::Integer, &mut check_ctx)
            .unwrap(),
        (Truth::True, Evidence::Proved),
        "merged z integer",
    );
}

struct QueryFixture {
    scope: Assumptions,
    term_query: (Term, Property, (Truth, Evidence), &'static str),
}

fn build_symbol_and_term_fixture() -> QueryFixture {
    let mut build = default_context();
    let scope = Assumptions::new()
        .with("x", Property::Positive, true, &mut build)
        .unwrap()
        .with("y", Property::Real, true, &mut build)
        .unwrap();
    let x = Term::symbol("x", &mut build).unwrap();
    let y = Term::symbol("y", &mut build).unwrap();
    let y_sq = y.power(2, &mut build).unwrap();
    let x_mul_y_sq = Term::product(&[x, y_sq], &mut build).unwrap();
    QueryFixture {
        scope,
        term_query: (
            x_mul_y_sq,
            Property::Nonnegative,
            (Truth::True, Evidence::Proved),
            "x * y^2 nonnegative",
        ),
    }
}

fn run_symbol_and_term_queries(
    fixture: &QueryFixture,
    ctx: &mut Context,
) -> kalyx::Result<Vec<(Truth, Evidence)>> {
    Ok(vec![
        fixture.scope.ask_symbol("x", Property::Positive, ctx)?,
        fixture.scope.ask_symbol("x", Property::Negative, ctx)?,
        fixture.scope.ask_symbol("y", Property::Positive, ctx)?,
        fixture
            .scope
            .query(&fixture.term_query.0, fixture.term_query.1, ctx)?,
    ])
}

fn verify_symbol_and_term_results(results: &[(Truth, Evidence)]) {
    let expected = [
        (Truth::True, Evidence::Proved),
        (Truth::False, Evidence::Refuted),
        (Truth::Unknown, Evidence::Unknown),
        (Truth::True, Evidence::Proved),
    ];
    assert_eq!(results.len(), expected.len());
    for (idx, (&actual, &want)) in results.iter().zip(expected.iter()).enumerate() {
        assert_decision(actual, want, &format!("symbol and term query #{idx}"));
    }
}

struct InferenceFixture {
    scope: Assumptions,
    queries: Vec<(&'static str, Term, Property, (Truth, Evidence))>,
}

fn build_eleven_function_fixture() -> InferenceFixture {
    let mut build = default_context();
    let scope = Assumptions::new()
        .with("r", Property::Real, true, &mut build)
        .unwrap()
        .with("p", Property::Positive, true, &mut build)
        .unwrap()
        .with("n", Property::Negative, true, &mut build)
        .unwrap()
        .with("nz", Property::Nonzero, true, &mut build)
        .unwrap();
    let r = Term::symbol("r", &mut build).unwrap();
    let p = Term::symbol("p", &mut build).unwrap();
    let n = Term::symbol("n", &mut build).unwrap();
    let nz = Term::symbol("nz", &mut build).unwrap();
    let three = Term::number(Rational::from(3_i64), &mut build).unwrap();

    let queries = vec![
        (
            "sin(r) real",
            Term::call("sin", std::slice::from_ref(&r), &mut build).unwrap(),
            Property::Real,
            (Truth::True, Evidence::Proved),
        ),
        (
            "cos(r) real",
            Term::call("cos", std::slice::from_ref(&r), &mut build).unwrap(),
            Property::Real,
            (Truth::True, Evidence::Proved),
        ),
        (
            "tan(r) real",
            Term::call("tan", std::slice::from_ref(&r), &mut build).unwrap(),
            Property::Real,
            (Truth::True, Evidence::Proved),
        ),
        (
            "asin(r) real",
            Term::call("asin", std::slice::from_ref(&r), &mut build).unwrap(),
            Property::Real,
            (Truth::True, Evidence::Proved),
        ),
        (
            "acos(r) real",
            Term::call("acos", std::slice::from_ref(&r), &mut build).unwrap(),
            Property::Real,
            (Truth::True, Evidence::Proved),
        ),
        (
            "atan(r) real",
            Term::call("atan", std::slice::from_ref(&r), &mut build).unwrap(),
            Property::Real,
            (Truth::True, Evidence::Proved),
        ),
        (
            "exp(r) positive",
            Term::call("exp", std::slice::from_ref(&r), &mut build).unwrap(),
            Property::Positive,
            (Truth::True, Evidence::Proved),
        ),
        (
            "log(p) real",
            Term::call("log", std::slice::from_ref(&p), &mut build).unwrap(),
            Property::Real,
            (Truth::True, Evidence::Proved),
        ),
        (
            "sqrt(n) real",
            Term::call("sqrt", std::slice::from_ref(&n), &mut build).unwrap(),
            Property::Real,
            (Truth::False, Evidence::Refuted),
        ),
        (
            "rootn(p, 3) positive",
            Term::call("rootn", &[p, three], &mut build).unwrap(),
            Property::Positive,
            (Truth::True, Evidence::Proved),
        ),
        (
            "abs(nz) positive",
            Term::call("abs", std::slice::from_ref(&nz), &mut build).unwrap(),
            Property::Positive,
            (Truth::True, Evidence::Proved),
        ),
    ];

    InferenceFixture { scope, queries }
}

fn run_eleven_function_queries(
    fixture: &InferenceFixture,
    ctx: &mut Context,
) -> kalyx::Result<Vec<(Truth, Evidence)>> {
    let mut results = Vec::with_capacity(fixture.queries.len());
    for (_, term, prop, _) in &fixture.queries {
        results.push(fixture.scope.query(term, *prop, ctx)?);
    }
    Ok(results)
}

fn verify_eleven_function_results(fixture: &InferenceFixture, results: &[(Truth, Evidence)]) {
    assert_eq!(results.len(), fixture.queries.len());
    for ((label, _, _, expected), &actual) in fixture.queries.iter().zip(results.iter()) {
        assert_decision(actual, *expected, label);
    }
}

fn run_with_held_storage<T>(
    limits: Limits,
    frame_cost: Storage,
    temp_cost: Storage,
    op: impl FnOnce(&mut Context) -> kalyx::Result<T>,
) -> (kalyx::Result<T>, u64, bool) {
    let mut ctx = Context::new(limits, CancelFlag::new());
    let frame = ctx.enter_frame().unwrap();
    ctx.set_frame_cost(&frame, frame_cost).unwrap();
    let temp = ctx.reserve(temp_cost).unwrap();
    let retained_before = ctx.retained();
    let outcome = op(&mut ctx);
    let retained_unchanged = ctx.retained() == retained_before;
    let work = ctx.work_used();
    ctx.release(temp);
    ctx.leave_frame(frame);
    (outcome, work, retained_unchanged)
}

#[test]
fn representative_assumptions_inputs_succeed_at_exact_limits_and_fail_one_below() {
    // 1. Scope construction and merge.
    let mut measure_ctx = default_context();
    let merged = run_scope_construction_and_merge(&mut measure_ctx).unwrap();
    let total_work = measure_ctx.work_used();
    assert_eq!(total_work, 12);
    verify_merged_scope(&merged);

    let exact_limits = Limits::new()
        .with_max_work(total_work)
        .with_max_nodes(4)
        .with_max_storage_bytes(14);
    let mut exact_ctx = Context::new(exact_limits, CancelFlag::new());
    let exact_merged = run_scope_construction_and_merge(&mut exact_ctx).unwrap();
    assert_eq!(exact_ctx.work_used(), total_work);
    assert_eq!(exact_merged, merged);

    for (label, tight_limits, field, scope, allowed, required) in [
        (
            "scope construction work - 1",
            exact_limits.with_max_work(total_work - 1),
            LimitField::Work,
            None,
            total_work - 1,
            total_work,
        ),
        (
            "scope construction nodes - 1",
            exact_limits.with_max_nodes(3),
            LimitField::Nodes,
            Some(LimitScope::Value),
            3,
            4,
        ),
        (
            "scope construction storage_bytes - 1",
            exact_limits.with_max_storage_bytes(13),
            LimitField::StorageBytes,
            Some(LimitScope::Value),
            13,
            14,
        ),
    ] {
        let mut tight_ctx = Context::new(tight_limits, CancelFlag::new());
        let err = run_scope_construction_and_merge(&mut tight_ctx).unwrap_err();
        assert_resource_limit(&err, field, scope, allowed, required, label);
        assert_eq!(tight_ctx.retained(), Storage::ZERO, "{label}");
    }

    // Standalone merge with an open frame and reserved temporary checks rollback of inputs and retained storage.
    let mut build = default_context();
    let s1 = Assumptions::new()
        .with("x", Property::Positive, true, &mut build)
        .unwrap()
        .with("y", Property::Real, true, &mut build)
        .unwrap();
    let s2 = Assumptions::new()
        .with("y", Property::Nonzero, true, &mut build)
        .unwrap()
        .with("z", Property::Integer, true, &mut build)
        .unwrap();
    let s1_before = s1.clone();
    let s2_before = s2.clone();

    let mut merge_measure = default_context();
    let standalone_merged = s1.merge(&s2, &mut merge_measure).unwrap();
    let merge_work = merge_measure.work_used();
    assert_eq!(merge_work, 4);
    assert_eq!(standalone_merged, merged);

    let frame_cost = Storage::new(1, 5);
    let temp_cost = Storage::new(1, 6);
    let held_retained = Storage::new(2, 11);
    let setup_work = 2_u64; // enter_frame + set_frame_cost

    let exact_held_limits = Limits::new()
        .with_max_work(setup_work + merge_work)
        .with_max_nodes(held_retained.nodes + 4)
        .with_max_storage_bytes(held_retained.bytes + 14);
    let (held_merged, held_work, retained_ok) =
        run_with_held_storage(exact_held_limits, frame_cost, temp_cost, |ctx| {
            s1.merge(&s2, ctx)
        });
    assert!(retained_ok);
    assert_eq!(held_merged.unwrap(), merged);
    assert_eq!(held_work, setup_work + merge_work);

    for (label, tight_limits, field, scope, allowed, required) in [
        (
            "standalone merge work - 1",
            exact_held_limits.with_max_work(setup_work + merge_work - 1),
            LimitField::Work,
            None,
            setup_work + merge_work - 1,
            setup_work + merge_work,
        ),
        (
            "standalone merge nodes - 1",
            exact_held_limits.with_max_nodes(held_retained.nodes + 3),
            LimitField::Nodes,
            Some(LimitScope::Value),
            held_retained.nodes + 3,
            held_retained.nodes + 4,
        ),
        (
            "standalone merge storage_bytes - 1",
            exact_held_limits.with_max_storage_bytes(held_retained.bytes + 13),
            LimitField::StorageBytes,
            Some(LimitScope::Value),
            held_retained.bytes + 13,
            held_retained.bytes + 14,
        ),
    ] {
        let (outcome, _, retained_ok) =
            run_with_held_storage(tight_limits, frame_cost, temp_cost, |ctx| {
                s1.merge(&s2, ctx)
            });
        let err = outcome.unwrap_err();
        assert_resource_limit(&err, field, scope, allowed, required, label);
        assert!(retained_ok, "{label}");
        assert_eq!(s1, s1_before, "{label}");
        assert_eq!(s2, s2_before, "{label}");
    }

    // 2. Direct symbol and algebraic term queries.
    let query_fixture = build_symbol_and_term_fixture();
    let scope_before = query_fixture.scope.clone();
    let mut query_measure = default_context();
    let query_results = run_symbol_and_term_queries(&query_fixture, &mut query_measure).unwrap();
    let query_work = query_measure.work_used();
    assert_eq!(query_work, 10);
    verify_symbol_and_term_results(&query_results);

    let (exact_query_results, exact_query_work, retained_ok) = run_with_held_storage(
        Limits::new().with_max_work(setup_work + query_work),
        frame_cost,
        temp_cost,
        |ctx| run_symbol_and_term_queries(&query_fixture, ctx),
    );
    assert!(retained_ok);
    verify_symbol_and_term_results(&exact_query_results.unwrap());
    assert_eq!(exact_query_work, setup_work + query_work);

    let (tight_query_res, _, retained_ok) = run_with_held_storage(
        Limits::new().with_max_work(setup_work + query_work - 1),
        frame_cost,
        temp_cost,
        |ctx| run_symbol_and_term_queries(&query_fixture, ctx),
    );
    assert!(retained_ok);
    assert_resource_limit(
        &tight_query_res.unwrap_err(),
        LimitField::Work,
        None,
        setup_work + query_work - 1,
        setup_work + query_work,
        "symbol and term queries work - 1",
    );
    assert_eq!(query_fixture.scope, scope_before);

    // 3. Eleven registered function inferences.
    let infer_fixture = build_eleven_function_fixture();
    let infer_scope_before = infer_fixture.scope.clone();
    let mut infer_measure = default_context();
    let infer_results = run_eleven_function_queries(&infer_fixture, &mut infer_measure).unwrap();
    let infer_work = infer_measure.work_used();
    assert_eq!(infer_work, 23);
    verify_eleven_function_results(&infer_fixture, &infer_results);

    let (exact_infer_results, exact_infer_work, retained_ok) = run_with_held_storage(
        Limits::new().with_max_work(setup_work + infer_work),
        frame_cost,
        temp_cost,
        |ctx| run_eleven_function_queries(&infer_fixture, ctx),
    );
    assert!(retained_ok);
    verify_eleven_function_results(&infer_fixture, &exact_infer_results.unwrap());
    assert_eq!(exact_infer_work, setup_work + infer_work);

    let (tight_infer_res, _, retained_ok) = run_with_held_storage(
        Limits::new().with_max_work(setup_work + infer_work - 1),
        frame_cost,
        temp_cost,
        |ctx| run_eleven_function_queries(&infer_fixture, ctx),
    );
    assert!(retained_ok);
    assert_resource_limit(
        &tight_infer_res.unwrap_err(),
        LimitField::Work,
        None,
        setup_work + infer_work - 1,
        setup_work + infer_work,
        "eleven-function inference work - 1",
    );
    assert_eq!(infer_fixture.scope, infer_scope_before);
}

#[test]
fn cancellation_at_every_charge_point_of_assumptions_operations() {
    let query_fixture = build_symbol_and_term_fixture();
    let infer_fixture = build_eleven_function_fixture();
    let held = Storage::new(2, 11);

    let check_case = |label: &str,
                      expected_polls: u64,
                      expected_work: u64,
                      run: &dyn Fn(&mut Context) -> kalyx::Result<()>,
                      verify_inputs: &dyn Fn()| {
        let probe = CountingProbe::never();
        let mut ctx = observed(Limits::new(), &probe);
        let temp = ctx.reserve(held).unwrap();
        run(&mut ctx).unwrap();
        assert_eq!(probe.polls(), expected_polls, "{label}: polls");
        assert_eq!(ctx.work_used(), expected_work, "{label}: work");
        assert_eq!(ctx.retained(), held, "{label}: retained");
        verify_inputs();
        ctx.release(temp);

        // Immediate cancellation before any work is charged.
        let immediate_probe = CountingProbe::after(0);
        let mut immediate_ctx = observed(Limits::new(), &immediate_probe);
        let temp = immediate_ctx.reserve(held).unwrap();
        let err = run(&mut immediate_ctx).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::Cancelled, "{label}: immediate");
        assert_eq!(immediate_probe.polls(), 1, "{label}: immediate polls");
        assert_eq!(immediate_ctx.work_used(), 0, "{label}: immediate work");
        assert_eq!(
            immediate_ctx.retained(),
            held,
            "{label}: immediate retained"
        );
        verify_inputs();
        immediate_ctx.release(temp);

        // Step-by-step cancellation at every charge point 1..=K.
        for k in 1..=expected_polls {
            let point_probe = CountingProbe::after(k - 1);
            let mut point_ctx = observed(Limits::new(), &point_probe);
            let temp = point_ctx.reserve(held).unwrap();
            let err = run(&mut point_ctx).unwrap_err();
            assert_eq!(err.kind(), ErrorKind::Cancelled, "{label}: point {k}");
            assert_eq!(point_probe.polls(), k, "{label}: point {k} polls");
            if k == 1 {
                assert_eq!(point_ctx.work_used(), 0, "{label}: point 1 work");
            }
            assert!(
                point_ctx.work_used() < expected_work,
                "{label}: point {k} work"
            );
            assert_eq!(point_ctx.retained(), held, "{label}: point {k} retained");
            verify_inputs();
            point_ctx.release(temp);
        }

        // Exact charge-count allowance succeeds.
        let pass_probe = CountingProbe::after(expected_polls);
        let mut pass_ctx = observed(Limits::new(), &pass_probe);
        let temp = pass_ctx.reserve(held).unwrap();
        run(&mut pass_ctx).unwrap();
        assert_eq!(pass_probe.polls(), expected_polls, "{label}: pass polls");
        assert_eq!(pass_ctx.work_used(), expected_work, "{label}: pass work");
        assert_eq!(pass_ctx.retained(), held, "{label}: pass retained");
        verify_inputs();
        pass_ctx.release(temp);
    };

    check_case(
        "scope construction and merge",
        8,
        12,
        &|ctx| {
            let merged = run_scope_construction_and_merge(ctx)?;
            verify_merged_scope(&merged);
            Ok(())
        },
        &|| {},
    );

    let mut setup_ctx = default_context();
    let merge_left = Assumptions::new()
        .with("x", Property::Positive, true, &mut setup_ctx)
        .unwrap()
        .with("y", Property::Real, true, &mut setup_ctx)
        .unwrap();
    let merge_right = Assumptions::new()
        .with("y", Property::Nonzero, true, &mut setup_ctx)
        .unwrap()
        .with("z", Property::Integer, true, &mut setup_ctx)
        .unwrap();
    let merge_left_snapshot = merge_left.clone();
    let merge_right_snapshot = merge_right.clone();
    check_case(
        "standalone scope merge",
        4,
        4,
        &|ctx| {
            let merged = merge_left.merge(&merge_right, ctx)?;
            verify_merged_scope(&merged);
            Ok(())
        },
        &|| {
            assert_eq!(merge_left, merge_left_snapshot);
            assert_eq!(merge_right, merge_right_snapshot);
        },
    );

    let query_scope_snapshot = query_fixture.scope.clone();
    check_case(
        "symbol and term queries",
        7,
        10,
        &|ctx| {
            let results = run_symbol_and_term_queries(&query_fixture, ctx)?;
            verify_symbol_and_term_results(&results);
            Ok(())
        },
        &|| {
            assert_eq!(query_fixture.scope, query_scope_snapshot);
        },
    );

    let infer_scope_snapshot = infer_fixture.scope.clone();
    check_case(
        "eleven-function inference",
        23,
        23,
        &|ctx| {
            let results = run_eleven_function_queries(&infer_fixture, ctx)?;
            verify_eleven_function_results(&infer_fixture, &results);
            Ok(())
        },
        &|| {
            assert_eq!(infer_fixture.scope, infer_scope_snapshot);
        },
    );
}

const RANDOM_ASSUMPTIONS_SEED: u64 = 0x5EED_0000_0000_0104;

#[derive(Clone, Debug, PartialEq, Eq)]
enum RandomAssumptionsOutcome {
    Scope { storage: Storage, len: usize },
    Decision(Truth, Evidence),
}

type RandomAssumptionsResult =
    std::result::Result<RandomAssumptionsOutcome, (ErrorKind, Option<FaultKind>, Option<LimitId>)>;

fn build_random_assumptions_term(
    seq: &mut Sequence,
    symbols: &[&str],
    depth: usize,
    ctx: &mut Context,
) -> Term {
    if depth == 0 {
        return match seq.index(5) {
            0 => Term::number(rational(seq.next_in(-4, 4), seq.next_in(1, 3), ctx), ctx).unwrap(),
            1 => Term::constant(seq.pick(&["pi", "i"]), ctx).unwrap(),
            _ => Term::symbol(seq.pick(symbols), ctx).unwrap(),
        };
    }

    match seq.index(6) {
        0 => {
            let base = build_random_assumptions_term(seq, symbols, depth - 1, ctx);
            let exp = *seq.pick(&[-2_i64, -1, 0, 1, 2, 3]);
            base.power(exp, ctx).unwrap_or(base)
        }
        1 => {
            let left = build_random_assumptions_term(seq, symbols, depth - 1, ctx);
            let right = build_random_assumptions_term(seq, symbols, depth - 1, ctx);
            Term::product(&[left, right], ctx).unwrap()
        }
        2 => {
            let left = build_random_assumptions_term(seq, symbols, depth - 1, ctx);
            let right = build_random_assumptions_term(seq, symbols, depth - 1, ctx);
            Term::sum(&[left, right], ctx).unwrap()
        }
        _ => {
            let fn_name = *seq.pick(&[
                "sin", "cos", "tan", "asin", "acos", "atan", "exp", "log", "sqrt", "rootn", "abs",
            ]);
            let arg = build_random_assumptions_term(seq, symbols, depth - 1, ctx);
            if fn_name == "rootn" {
                let deg = match seq.index(3) {
                    0 => Term::number(Rational::from(2_i64), ctx).unwrap(),
                    1 => Term::number(Rational::from(3_i64), ctx).unwrap(),
                    _ => Term::symbol(seq.pick(symbols), ctx).unwrap(),
                };
                Term::call("rootn", &[arg.clone(), deg], ctx).unwrap_or(arg)
            } else {
                Term::call(fn_name, std::slice::from_ref(&arg), ctx).unwrap_or(arg)
            }
        }
    }
}

fn build_random_scope(seq: &mut Sequence, symbols: &[&str], ctx: &mut Context) -> Assumptions {
    let mut scope = Assumptions::new();
    let count = seq.index(5);
    for _ in 0..count {
        let name = *seq.pick(symbols);
        let prop = *seq.pick(&Property::ALL);
        let holds = seq.index(2) == 0;
        if let Ok(next) = scope.with(name, prop, holds, ctx) {
            scope = next;
        }
    }
    scope
}

fn run_random_assumptions_case(index: u64) -> (RandomAssumptionsResult, bool, u64) {
    let mut seq = Sequence::new(RANDOM_ASSUMPTIONS_SEED + index);
    let mut build = default_context();
    let valid_symbols = ["x", "y", "z", "r", "p", "n", "nz", "w"];
    let all_names = [
        "x",
        "y",
        "z",
        "r",
        "p",
        "n",
        "nz",
        "w",
        "pi",
        "i",
        "undefined",
        "",
        "1bad",
        "a b",
    ];

    let scope_a = build_random_scope(&mut seq, &valid_symbols, &mut build);
    let scope_b = build_random_scope(&mut seq, &valid_symbols, &mut build);
    let term = build_random_assumptions_term(&mut seq, &valid_symbols, 2, &mut build);
    let name = *seq.pick(&all_names);
    let name_2 = *seq.pick(&valid_symbols);
    let prop = *seq.pick(&Property::ALL);
    let prop_2 = *seq.pick(&Property::ALL);
    let holds = seq.index(2) == 0;
    let holds_2 = seq.index(2) == 0;
    let op = seq.index(5);

    let limits = match seq.index(7) {
        0 => Limits::new().with_max_work(u64::try_from(seq.next_in(0, 12)).unwrap()),
        1 => Limits::new().with_max_nodes(u64::try_from(seq.next_in(1, 6)).unwrap()),
        2 => Limits::new().with_max_storage_bytes(u64::try_from(seq.next_in(8, 30)).unwrap()),
        3 => Limits::new()
            .with_max_work(u64::try_from(seq.next_in(1, 16)).unwrap())
            .with_max_nodes(u64::try_from(seq.next_in(2, 8)).unwrap())
            .with_max_storage_bytes(u64::try_from(seq.next_in(10, 40)).unwrap()),
        _ => Limits::new(),
    };

    let mut ctx = Context::new(limits, CancelFlag::new());
    let held_frame =
        if limits.max_work >= 2 && limits.max_nodes >= 1 && limits.max_storage_bytes >= 5 {
            let frame = ctx.enter_frame().unwrap();
            ctx.set_frame_cost(&frame, Storage::new(1, 5)).unwrap();
            Some(frame)
        } else {
            None
        };
    let held_temp = ctx.reserve(Storage::new(1, 4)).ok();
    let retained_before = ctx.retained();
    let scope_a_before = scope_a.clone();
    let scope_b_before = scope_b.clone();

    let result: kalyx::Result<RandomAssumptionsOutcome> =
        match op {
            0 => scope_a.with(name, prop, holds, &mut ctx).map(|scope| {
                RandomAssumptionsOutcome::Scope {
                    storage: scope.storage(),
                    len: scope.len(),
                }
            }),
            1 => scope_a
                .merge(&scope_b, &mut ctx)
                .map(|scope| RandomAssumptionsOutcome::Scope {
                    storage: scope.storage(),
                    len: scope.len(),
                }),
            2 => scope_a
                .ask_symbol(name, prop, &mut ctx)
                .map(|(truth, evidence)| RandomAssumptionsOutcome::Decision(truth, evidence)),
            3 => scope_a
                .query(&term, prop, &mut ctx)
                .map(|(truth, evidence)| RandomAssumptionsOutcome::Decision(truth, evidence)),
            _ => scope_a
                .with(name, prop, holds, &mut ctx)
                .and_then(|mid| mid.with(name_2, prop_2, holds_2, &mut ctx))
                .map(|scope| RandomAssumptionsOutcome::Scope {
                    storage: scope.storage(),
                    len: scope.len(),
                }),
        };

    let unchanged =
        ctx.retained() == retained_before && scope_a == scope_a_before && scope_b == scope_b_before;
    let work = ctx.work_used();
    if let Some(temp) = held_temp {
        ctx.release(temp);
    }
    if let Some(frame) = held_frame {
        ctx.leave_frame(frame);
    }

    let summary = match result {
        Ok(RandomAssumptionsOutcome::Scope { storage, len }) => {
            assert_eq!(storage.nodes, len as u64 + 1);
            assert!(storage.bytes >= 8);
            Ok(RandomAssumptionsOutcome::Scope { storage, len })
        }
        Ok(RandomAssumptionsOutcome::Decision(truth, evidence)) => {
            assert_eq!(evidence.truth(), truth);
            assert_ne!(evidence, Evidence::NumericEvidence);
            Ok(RandomAssumptionsOutcome::Decision(truth, evidence))
        }
        Err(err) => {
            let fault = match err.kind() {
                ErrorKind::Fault(kind) => Some(kind),
                _ => None,
            };
            let limit = err.exceeded().map(|e| e.id().clone());
            Err((err.kind(), fault, limit))
        }
    };

    (summary, unchanged, work)
}

#[test]
fn seeded_random_assumptions_operations_and_deep_query_never_panic() {
    let mut ok_scope_count = 0_u64;
    let mut ok_decision_count = 0_u64;
    let mut contradictory_errs = 0_u64;
    let mut unsupported_errs = 0_u64;
    let mut syntax_errs = 0_u64;
    let mut work_errs = 0_u64;
    let mut node_errs = 0_u64;
    let mut byte_errs = 0_u64;

    for index in 0..1_000_u64 {
        let attempt = catch_unwind(|| run_random_assumptions_case(index));
        assert!(attempt.is_ok(), "random assumptions case {index} panicked");
        let (outcome, unchanged, work) = attempt.unwrap();
        assert!(
            unchanged,
            "case {index}: inputs or retained storage changed"
        );
        let (replay_outcome, _, replay_work) = run_random_assumptions_case(index);
        assert_eq!(
            replay_outcome, outcome,
            "case {index}: deterministic outcome"
        );
        assert_eq!(replay_work, work, "case {index}: deterministic work");

        match outcome {
            Ok(RandomAssumptionsOutcome::Scope { .. }) => ok_scope_count += 1,
            Ok(RandomAssumptionsOutcome::Decision(..)) => ok_decision_count += 1,
            Err((_, Some(FaultKind::ContradictoryAssumptions), None)) => contradictory_errs += 1,
            Err((_, Some(FaultKind::Unsupported), None)) => unsupported_errs += 1,
            Err((_, Some(FaultKind::Syntax), None)) => syntax_errs += 1,
            Err((ErrorKind::ResourceLimit, None, Some(LimitId::Field(LimitField::Work)))) => {
                work_errs += 1
            }
            Err((ErrorKind::ResourceLimit, None, Some(LimitId::Field(LimitField::Nodes)))) => {
                node_errs += 1
            }
            Err((
                ErrorKind::ResourceLimit,
                None,
                Some(LimitId::Field(LimitField::StorageBytes)),
            )) => byte_errs += 1,
            Err(other) => panic!("case {index}: unexpected error {other:?}"),
        }
    }

    assert!(ok_scope_count > 0);
    assert!(ok_decision_count > 0);
    assert!(contradictory_errs > 0);
    assert!(unsupported_errs > 0);
    assert!(syntax_errs > 0);
    assert!(work_errs > 0);
    assert!(node_errs > 0);
    assert!(byte_errs > 0);

    // Deeply nested call query on a 2 MiB thread stack without stack overflow.
    std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            let wide = Limits::new()
                .with_max_depth(3_000)
                .with_max_work(100_000)
                .with_max_nodes(100_000)
                .with_max_storage_bytes(16 << 20);
            let mut build = Context::new(wide, CancelFlag::new());
            let scope = Assumptions::new()
                .with("x", Property::Real, true, &mut build)
                .unwrap();

            let mut deep_term = Term::symbol("x", &mut build).unwrap();
            let fns = ["sin", "cos"];
            for idx in 0..2_499 {
                let fname = fns[idx % fns.len()];
                deep_term =
                    Term::call(fname, std::slice::from_ref(&deep_term), &mut build).unwrap();
            }
            assert_eq!(deep_term.depth(), 2_500);

            let mut query_ctx = Context::new(wide, CancelFlag::new());
            let decision = scope
                .query(&deep_term, Property::Real, &mut query_ctx)
                .unwrap();
            assert_decision(
                decision,
                (Truth::True, Evidence::Proved),
                "deep nested real query on 2 MiB stack",
            );
            assert_eq!(query_ctx.work_used(), 2_500);

            let unconstrained_decision = Assumptions::new()
                .query(&deep_term, Property::Real, &mut query_ctx)
                .unwrap();
            assert_decision(
                unconstrained_decision,
                (Truth::Unknown, Evidence::Unknown),
                "deep nested real query without assumption on 2 MiB stack",
            );
        })
        .unwrap()
        .join()
        .unwrap();
}
