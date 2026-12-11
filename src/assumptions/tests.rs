use super::infer::{ALL_CLASSES, group_masks, infer_call, infer_slot, power_mask};
use super::*;
use crate::context::CancelFlag;
use crate::number::Rational;
use crate::registry::{self, FunctionId, FunctionInference};
use crate::term::Term;
use crate::{Context, ErrorClass, ErrorKind, Evidence, FaultKind, Limits, Span, Truth};

fn ctx() -> Context {
    Context::new(Limits::new(), CancelFlag::new())
}

#[test]
fn property_all_masks_display_and_from_str_round_trip() {
    let expected = [
        (Property::Complex, "complex", 63_u8),
        (Property::Real, "real", 31),
        (Property::Integer, "integer", 7),
        (Property::Positive, "positive", 10),
        (Property::Negative, "negative", 20),
        (Property::Nonnegative, "nonnegative", 11),
        (Property::Nonpositive, "nonpositive", 21),
        (Property::Zero, "zero", 1),
        (Property::Nonzero, "nonzero", 62),
    ];
    assert_eq!(Property::ALL.len(), expected.len());
    for (idx, (prop, name, mask)) in expected.into_iter().enumerate() {
        assert_eq!(Property::ALL[idx], prop);
        assert_eq!(prop.mask(), mask);
        assert_eq!(prop.to_string(), name);
        assert_eq!(name.parse::<Property>().unwrap(), prop);
    }
    for bad in ["", "Real", "is_real", "nonnegative ", " positive"] {
        let err = bad.parse::<Property>().unwrap_err();
        assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::Syntax));
        assert_eq!(err.span(), None);
    }
}

#[test]
fn inference_dispatches_exclusively_through_registry_inference_slot() {
    let all_ids = [
        FunctionId::Sin,
        FunctionId::Cos,
        FunctionId::Tan,
        FunctionId::Asin,
        FunctionId::Acos,
        FunctionId::Atan,
        FunctionId::Exp,
        FunctionId::Log,
        FunctionId::Sqrt,
        FunctionId::Rootn,
        FunctionId::Abs,
    ];
    for id in all_ids {
        let slot = registry::items(id).inference;
        assert_ne!(slot, FunctionInference::Empty, "missing inference slot");
        for arg_mask in 1..=ALL_CLASSES {
            for degree in [None, Some(1_i64), Some(2), Some(3)] {
                assert_eq!(
                    infer_call(id, arg_mask, degree),
                    infer_slot(slot, arg_mask, degree),
                    "function {id:?} must dispatch solely via registry inference slot"
                );
            }
        }
    }

    let mut c = ctx();
    let x = Term::symbol("x", &mut c).unwrap();
    let three = Term::number(Rational::from(3_i64), &mut c).unwrap();
    let n = Term::symbol("n", &mut c).unwrap();

    let real_scope = Assumptions::new()
        .with("x", Property::Real, true, &mut c)
        .unwrap();
    let pos_scope = Assumptions::new()
        .with("x", Property::Positive, true, &mut c)
        .unwrap();
    let neg_scope = Assumptions::new()
        .with("x", Property::Negative, true, &mut c)
        .unwrap();
    let empty = Assumptions::new();

    for name in ["sin", "cos", "tan"] {
        let call = Term::call(name, std::slice::from_ref(&x), &mut c).unwrap();
        assert_eq!(
            real_scope.query(&call, Property::Real, &mut c).unwrap(),
            (Truth::True, Evidence::Proved)
        );
        assert_eq!(
            empty.query(&call, Property::Real, &mut c).unwrap(),
            (Truth::Unknown, Evidence::Unknown)
        );
    }
    for name in ["asin", "acos", "atan"] {
        let call = Term::call(name, std::slice::from_ref(&x), &mut c).unwrap();
        assert_eq!(
            empty.query(&call, Property::Real, &mut c).unwrap(),
            (Truth::True, Evidence::Proved)
        );
    }
    let exp_x = Term::call("exp", std::slice::from_ref(&x), &mut c).unwrap();
    assert_eq!(
        real_scope
            .query(&exp_x, Property::Positive, &mut c)
            .unwrap(),
        (Truth::True, Evidence::Proved)
    );
    assert_eq!(
        empty.query(&exp_x, Property::Nonzero, &mut c).unwrap(),
        (Truth::True, Evidence::Proved)
    );
    let log_x = Term::call("log", std::slice::from_ref(&x), &mut c).unwrap();
    assert_eq!(
        pos_scope.query(&log_x, Property::Real, &mut c).unwrap(),
        (Truth::True, Evidence::Proved)
    );
    assert_eq!(
        real_scope.query(&log_x, Property::Real, &mut c).unwrap(),
        (Truth::Unknown, Evidence::Unknown)
    );
    let sqrt_x = Term::call("sqrt", std::slice::from_ref(&x), &mut c).unwrap();
    assert_eq!(
        neg_scope.query(&sqrt_x, Property::Real, &mut c).unwrap(),
        (Truth::False, Evidence::Refuted)
    );
    let rootn_lit = Term::call("rootn", &[x.clone(), three], &mut c).unwrap();
    assert_eq!(
        neg_scope.query(&rootn_lit, Property::Real, &mut c).unwrap(),
        (Truth::False, Evidence::Refuted)
    );
    let rootn_sym = Term::call("rootn", &[x.clone(), n], &mut c).unwrap();
    assert_eq!(
        neg_scope.query(&rootn_sym, Property::Real, &mut c).unwrap(),
        (Truth::Unknown, Evidence::Unknown)
    );
    assert_eq!(
        neg_scope
            .query(&rootn_sym, Property::Nonzero, &mut c)
            .unwrap(),
        (Truth::True, Evidence::Proved)
    );
    let abs_x = Term::call("abs", std::slice::from_ref(&x), &mut c).unwrap();
    assert_eq!(
        empty.query(&abs_x, Property::Nonnegative, &mut c).unwrap(),
        (Truth::True, Evidence::Proved)
    );
}

#[test]
fn canonical_omission_and_contradictions() {
    let mut c = ctx();
    let empty = Assumptions::new();
    let with_complex = empty.with("x", Property::Complex, true, &mut c).unwrap();
    assert_eq!(with_complex, empty);
    assert!(with_complex.is_empty());
    assert_eq!(with_complex.len(), 0);
    assert!(!with_complex.contains_symbol("x"));
    assert_eq!(with_complex.storage(), Storage::new(1, 8));

    let err = empty
        .with("x", Property::Complex, false, &mut c)
        .unwrap_err();
    assert_eq!(
        err.kind(),
        ErrorKind::Fault(FaultKind::ContradictoryAssumptions)
    );
    assert_eq!(err.kind().class(), ErrorClass::Input);

    for (reserved, expected_end) in [("pi", 2), ("i", 1), ("undefined", 9)] {
        let err_with = empty
            .with(reserved, Property::Real, true, &mut c)
            .unwrap_err();
        assert_eq!(err_with.kind(), ErrorKind::Fault(FaultKind::Unsupported));
        assert_eq!(err_with.span(), Span::new(0, expected_end));

        let err_ask = empty
            .ask_symbol(reserved, Property::Real, &mut c)
            .unwrap_err();
        assert_eq!(err_ask.kind(), ErrorKind::Fault(FaultKind::Unsupported));
        assert_eq!(err_ask.span(), Span::new(0, expected_end));
    }

    let err_syntax = empty.with("1x", Property::Real, true, &mut c).unwrap_err();
    assert_eq!(err_syntax.kind(), ErrorKind::Fault(FaultKind::Syntax));
    assert_eq!(err_syntax.span(), Span::new(0, 1));
}

#[test]
fn power_and_group_mask_rules_and_iterative_deep_query() {
    assert_eq!(power_mask(1, 2), 1);
    assert_eq!(power_mask(1, 0), 2);
    assert_eq!(power_mask(1, -1), 63);
    assert_eq!(power_mask(1, -2), 63);
    assert_eq!(power_mask(4, 2), 2);
    assert_eq!(power_mask(4, 3), 4);
    assert_eq!(power_mask(4, -2), 10);
    assert_eq!(power_mask(31, 2), 11);
    assert_eq!(power_mask(31, -1), 30);
    assert_eq!(power_mask(31, -2), 10);
    assert_eq!(power_mask(11, -1), 10);
    assert_eq!(power_mask(30, 2), 10);
    assert_eq!(group_masks(&[2, 32], true), 32);
    assert_eq!(group_masks(&[1, 32], true), 1);
    assert_eq!(group_masks(&[2, 32], false), 32);
    assert_eq!(group_masks(&[10, 11], false), 10);
    assert_eq!(decide(10, 10), (Truth::True, Evidence::Proved));
    assert_eq!(decide(10, 1), (Truth::False, Evidence::Refuted));
    assert_eq!(decide(10, 7), (Truth::Unknown, Evidence::Unknown));

    let depth = 500_u64;
    let mut c = Context::new(Limits::new().with_max_depth(depth + 10), CancelFlag::new());
    let mut term = Term::symbol("x", &mut c).unwrap();
    for _ in 0..depth {
        term = Term::call("sin", &[term], &mut c).unwrap();
    }
    let scope = Assumptions::new()
        .with("x", Property::Real, true, &mut c)
        .unwrap();
    assert_eq!(
        scope.query(&term, Property::Real, &mut c).unwrap(),
        (Truth::True, Evidence::Proved)
    );
}

#[test]
fn format_scope_covers_all_fourteen_masks_and_output_charging() {
    let mut c = ctx();
    assert_eq!(Assumptions::new().format_scope(&mut c).unwrap(), "");
    assert_eq!(c.output_used(), 0);

    let cases: &[(&[Property], &str)] = &[
        (&[Property::Zero], "x: zero"),
        (
            &[Property::Positive, Property::Integer],
            "x: integer, x: positive",
        ),
        (
            &[Property::Nonnegative, Property::Integer],
            "x: integer, x: nonnegative",
        ),
        (
            &[Property::Negative, Property::Integer],
            "x: integer, x: negative",
        ),
        (
            &[Property::Nonpositive, Property::Integer],
            "x: integer, x: nonpositive",
        ),
        (
            &[Property::Nonzero, Property::Integer],
            "x: integer, x: nonzero",
        ),
        (&[Property::Integer], "x: integer"),
        (&[Property::Positive], "x: positive"),
        (&[Property::Nonnegative], "x: nonnegative"),
        (&[Property::Negative], "x: negative"),
        (&[Property::Nonpositive], "x: nonpositive"),
        (&[Property::Nonzero, Property::Real], "x: real, x: nonzero"),
        (&[Property::Real], "x: real"),
        (&[Property::Nonzero], "x: nonzero"),
    ];
    for (props, expected) in cases {
        let mut scope = Assumptions::new();
        for &prop in *props {
            scope = scope.with("x", prop, true, &mut c).unwrap();
        }
        let mut out_ctx = ctx();
        let text = scope.format_scope(&mut out_ctx).unwrap();
        assert_eq!(text, *expected);
        assert_eq!(out_ctx.output_used(), text.len() as u64);
        let parsed = crate::syntax::parse_scope(&text, &mut c).unwrap();
        assert_eq!(parsed, scope);
    }

    // Multi-symbol deterministic byte order, exact output limit, and one-below failure.
    let multi = Assumptions::new()
        .with("z", Property::Positive, true, &mut c)
        .unwrap()
        .with("a", Property::Integer, true, &mut c)
        .unwrap()
        .with("a", Property::Nonzero, true, &mut c)
        .unwrap();
    let mut exact = Context::new(Limits::new().with_max_output_bytes(35), CancelFlag::new());
    let text = multi.format_scope(&mut exact).unwrap();
    assert_eq!(text, "a: integer, a: nonzero, z: positive");
    assert_eq!(exact.output_used(), 35);

    let mut short = Context::new(Limits::new().with_max_output_bytes(34), CancelFlag::new());
    let err = multi.format_scope(&mut short).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ResourceLimit);

    let non_real = Assumptions::new()
        .with("x", Property::Real, false, &mut c)
        .unwrap();
    let err = non_real.format_scope(&mut ctx()).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::Internal));
}

#[test]
fn without_drops_selected_symbols_and_respects_limits() {
    use std::collections::BTreeSet;

    let mut c = ctx();
    let scope = Assumptions::new()
        .with("a", Property::Positive, true, &mut c)
        .unwrap()
        .with("b", Property::Integer, false, &mut c)
        .unwrap()
        .with("c", Property::Real, true, &mut c)
        .unwrap();

    let mut removed = BTreeSet::new();
    removed.insert(String::from("a"));
    removed.insert(String::from("missing"));
    let trimmed = scope.without(&removed, &mut c).unwrap();
    assert!(!trimmed.contains_symbol("a"));
    assert_eq!(trimmed.symbol_mask("a"), 63);
    assert_eq!(trimmed.symbol_mask("b"), 63 ^ Property::Integer.mask());
    assert_eq!(trimmed.symbol_mask("c"), Property::Real.mask());
    assert_eq!(trimmed.len(), 2);

    let mut all_removed = BTreeSet::new();
    all_removed.insert(String::from("a"));
    all_removed.insert(String::from("b"));
    all_removed.insert(String::from("c"));
    let empty = scope.without(&all_removed, &mut c).unwrap();
    assert!(empty.is_empty());

    // Exact work limit and one-below failure.
    let mut probe = ctx();
    let _ = scope.without(&removed, &mut probe).unwrap();
    let exact_work = probe.work_used();
    let mut exact = Context::new(Limits::new().with_max_work(exact_work), CancelFlag::new());
    let _ = scope.without(&removed, &mut exact).unwrap();
    let mut short = Context::new(
        Limits::new().with_max_work(exact_work - 1),
        CancelFlag::new(),
    );
    let err = scope.without(&removed, &mut short).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ResourceLimit);
}

#[test]
fn mask_basis_covers_every_constructible_six_class_mask_exactly() {
    use std::collections::BTreeSet;

    let mut c = ctx();
    let mut reachable: BTreeSet<u8> = BTreeSet::new();
    reachable.insert(ALL_CLASSES);
    loop {
        let current: Vec<u8> = reachable.iter().copied().collect();
        let mut added = false;
        for mask in current {
            for prop in Property::ALL {
                for holds in [true, false] {
                    let sel = if holds {
                        prop.mask()
                    } else {
                        ALL_CLASSES ^ prop.mask()
                    };
                    let next = mask & sel;
                    if next != 0 && reachable.insert(next) {
                        added = true;
                    }
                }
            }
        }
        if !added {
            break;
        }
    }
    reachable.remove(&ALL_CLASSES);
    assert_eq!(reachable.len(), 26);

    for mask in 0_u8..=63 {
        if reachable.contains(&mask) {
            let basis = Assumptions::mask_basis(mask).expect("reachable mask must have a basis");
            assert!(!basis.is_empty() && basis.len() <= 2);
            let mut reconstructed = ALL_CLASSES;
            let mut scope = Assumptions::new();
            for &(prop, holds) in basis {
                let sel = if holds {
                    prop.mask()
                } else {
                    ALL_CLASSES ^ prop.mask()
                };
                reconstructed &= sel;
                scope = scope.with("x", prop, holds, &mut c).unwrap();
            }
            assert_eq!(reconstructed, mask, "mask mismatch for {mask}");
            assert_eq!(scope.symbol_mask("x"), mask);
            if basis.iter().all(|&(_, holds)| holds) {
                let formatted = scope.format_scope(&mut c).unwrap();
                let parsed = crate::syntax::parse_scope(&formatted, &mut c).unwrap();
                assert_eq!(parsed.symbol_mask("x"), mask);
            }
        } else {
            assert!(
                Assumptions::mask_basis(mask).is_none(),
                "unreachable mask {mask} should not have a conjunction basis"
            );
        }
    }
}
