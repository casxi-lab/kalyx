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
    assert_eq!(non_real.format_scope(&mut ctx()).unwrap(), "x: !real");
}

/// The scope of `x` with each `(property, holds)` of `literals` in order.
fn scope_of_x(literals: &[(Property, bool)]) -> Result<Assumptions> {
    let c = &mut ctx();
    let mut scope = Assumptions::new();
    for &(property, holds) in literals {
        scope = scope.with("x", property, holds, c)?;
    }
    Ok(scope)
}

/// The text of the scope of `x` with `literals`, as one fact for each with
/// `", "` between them, or as one fact that joins them with `&`.
fn text_of_x(literals: &[(Property, bool)], joined: bool) -> String {
    let literals: Vec<String> = literals
        .iter()
        .map(|&(property, holds)| format!("{}{property}", if holds { "" } else { "!" }))
        .collect();
    format!("x: {}", literals.join(if joined { "&" } else { ", x: " }))
}

// The 12 masks with a negated property have a fixed text too: the positive
// property first, then the negated ones in the order of `Property::ALL`, one
// fact each. The text costs its bytes, and reads back.
#[test]
fn format_scope_writes_the_twelve_masks_with_a_negated_property() {
    for (mask, expected) in [
        (8, "x: positive, x: !integer"),
        (16, "x: negative, x: !integer"),
        (24, "x: real, x: !integer"),
        (32, "x: !real"),
        (33, "x: !positive, x: !negative"),
        (40, "x: !integer, x: !negative"),
        (42, "x: !nonpositive"),
        (43, "x: !negative"),
        (48, "x: !integer, x: !positive"),
        (52, "x: !nonnegative"),
        (53, "x: !positive"),
        (56, "x: !integer"),
    ] {
        let scope = scope_of_x(Assumptions::mask_basis(mask).unwrap()).unwrap();
        assert_eq!(scope.symbol_mask("x"), mask);
        let c = &mut ctx();
        let text = scope.format_scope(c).unwrap();
        assert_eq!(text, expected, "mask {mask}");
        assert_eq!(c.output_used(), text.len() as u64, "mask {mask}");
        let limits = Limits::new().with_max_output_bytes(text.len() as u64 - 1);
        let short = &mut Context::new(limits, CancelFlag::new());
        let err = scope.format_scope(short).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::ResourceLimit, "mask {mask}");
        assert_eq!(crate::syntax::parse_scope(&text, c).unwrap(), scope);
    }
    // A mask that no scope holds breaks an invariant.
    let broken = Assumptions {
        masks: BTreeMap::from([(String::from("x"), 9)]),
    };
    let err = broken.format_scope(&mut ctx()).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::Internal));
}

// The names come in byte order and the properties of a name as its mask has
// them, whatever the order and the signs of the input.
#[test]
fn format_scope_orders_names_and_signs() {
    let c = &mut ctx();
    let scope = crate::syntax::parse_scope("b: !real, a: positive&!integer", c).unwrap();
    let text = scope.format_scope(c).unwrap();
    assert_eq!(text, "a: positive, a: !integer, b: !real");
    assert_eq!(crate::syntax::parse_scope(&text, c).unwrap(), scope);
}

// A value of its own is never empty text: without facts it is `-`, which the
// grammar does not read, and with facts it is the text of the scope.
#[test]
fn format_display_writes_a_hyphen_for_a_scope_without_facts() {
    let c = &mut ctx();
    let unconstrained = crate::syntax::parse_scope("x: complex", c).unwrap();
    for scope in [Assumptions::new(), unconstrained] {
        let exact = &mut Context::new(Limits::new().with_max_output_bytes(1), CancelFlag::new());
        assert_eq!(scope.format_display(exact).unwrap(), "-");
        assert_eq!(exact.output_used(), 1);
        let none = &mut Context::new(Limits::new().with_max_output_bytes(0), CancelFlag::new());
        let err = scope.format_display(none).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::ResourceLimit);
    }
    let err = crate::syntax::parse_scope("-", c).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::Syntax));

    let scope = crate::syntax::parse_scope("b: !real, a: positive", c).unwrap();
    let used = c.output_used();
    let text = scope.format_display(c).unwrap();
    assert_eq!(c.output_used() - used, text.len() as u64);
    assert_eq!(text, scope.format_scope(c).unwrap());
}

// Repeated properties, properties that others imply, and negations of the
// properties that have a name for their negation.
#[test]
fn signed_properties_narrow_the_mask_of_a_symbol() {
    for (source, mask) in [
        ("x: real&real", 31),
        ("x: !real&!real", 32),
        ("x: !real, x: complex", 32),
        ("x: integer&positive&!zero", 2),
        ("x: !zero", 62),
        ("x: !nonzero", 1),
    ] {
        let scope = crate::syntax::parse_scope(source, &mut ctx()).unwrap();
        assert_eq!(scope.symbol_mask("x"), mask, "{source}");
        assert_eq!(scope.len(), 1, "{source}");
    }
}

// Every ordered pair of the 18 signed properties, joined with `&` and as two
// facts: 225 pairs give the intersection of their masks, and 99 contradict
// each other, at the property that leaves nothing.
#[test]
fn every_pair_of_signed_properties_reads_as_its_intersection() {
    let signed: Vec<(Property, bool)> = [true, false]
        .into_iter()
        .flat_map(|holds| Property::ALL.map(|property| (property, holds)))
        .collect();
    let mask = |(property, holds): (Property, bool)| {
        if holds {
            property.mask()
        } else {
            ALL_CLASSES ^ property.mask()
        }
    };
    let (mut legal, mut contradictory) = (0, 0);
    for first in &signed {
        for second in &signed {
            let pair = [*first, *second];
            let common = mask(*first) & mask(*second);
            let joined = text_of_x(&pair, true);
            let apart = text_of_x(&pair, false);
            let c = &mut ctx();
            let results = [&joined, &apart].map(|text| crate::syntax::parse_scope(text, c));
            if common != 0 {
                legal += 1;
                for result in results {
                    assert_eq!(result.unwrap().symbol_mask("x"), common, "{joined}");
                }
                continue;
            }
            contradictory += 1;
            // The first property leaves nothing by itself in `!complex` alone.
            let one = text_of_x(&pair[..1], true).len();
            let spans = if mask(*first) == 0 {
                [Span::new(0, one), Span::new(0, one)]
            } else {
                [Span::new(0, joined.len()), Span::new(one + 2, apart.len())]
            };
            for (result, span) in results.into_iter().zip(spans) {
                let err = result.unwrap_err();
                let kind = ErrorKind::Fault(FaultKind::ContradictoryAssumptions);
                assert_eq!(err.kind(), kind, "{joined}");
                assert_eq!(err.span(), span, "{joined}");
            }
        }
    }
    assert_eq!((legal, contradictory), (225, 99));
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
            let formatted = scope.format_scope(&mut c).unwrap();
            assert_eq!(formatted, text_of_x(basis, false));
            for text in [formatted, text_of_x(basis, true)] {
                let parsed = crate::syntax::parse_scope(&text, &mut c).unwrap();
                assert_eq!(parsed.symbol_mask("x"), mask, "{text}");
            }
        } else {
            assert!(
                Assumptions::mask_basis(mask).is_none(),
                "unreachable mask {mask} should not have a conjunction basis"
            );
        }
    }
}
