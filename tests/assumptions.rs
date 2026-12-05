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

use std::collections::HashSet;

use kalyx::assumptions::{Assumptions, Property};
use kalyx::context::{CancelFlag, Storage, StorageCost};
use kalyx::number::{Integer, Rational};
use kalyx::term::Term;
use kalyx::{
    Context, ErrorClass, ErrorKind, Evidence, FaultKind, LimitField, LimitId, LimitScope, Limits,
    Span, Truth,
};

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
