//! Crate-internal unit tests for `kalyx::functions`.

use crate::assumptions::{Assumptions, Property};
use crate::context::CancelFlag;
use crate::number::{Integer, Rational};
use crate::registry::{self, FunctionId};
use crate::syntax::{parse, parse_condition};
use crate::term::Term;
use crate::{Context, ErrorKind, FaultKind, Limits};

use super::FunctionValue;
use super::domain::{call_domain, is_truth, strict_neg_base_conds};
use super::witness::{remove_negative_exponents, sort_and_dedup_terms, strict_negative_bases};

fn ctx() -> Context {
    Context::new(Limits::new(), CancelFlag::new())
}

#[test]
fn call_domain_covers_all_eleven_registry_functions() {
    let mut context = ctx();
    let x = Term::symbol("x", &mut context).unwrap();
    let n = Term::symbol("n", &mut context).unwrap();

    // Total functions: sin, cos, exp, sqrt, abs -> true.
    for id in [
        FunctionId::Sin,
        FunctionId::Cos,
        FunctionId::Exp,
        FunctionId::Sqrt,
        FunctionId::Abs,
    ] {
        let record = registry::record(id);
        let cond = call_domain(id, &record, std::slice::from_ref(&x), &mut context).unwrap();
        assert_eq!(is_truth(&cond), Some(true), "expected true for {id:?}");
    }

    // log(x) -> x != 0; log(pi), log(i), log(2*i), log(-1) -> true; log(0) -> false.
    let log_rec = registry::record(FunctionId::Log);
    let cond = call_domain(
        FunctionId::Log,
        &log_rec,
        std::slice::from_ref(&x),
        &mut context,
    )
    .unwrap();
    assert_eq!(cond.display(&mut context).unwrap(), "x != 0");
    for src in ["2", "-1", "pi", "i", "3*pi", "2*i"] {
        let arg = parse(src, &mut context).unwrap();
        let c = call_domain(
            FunctionId::Log,
            &log_rec,
            std::slice::from_ref(&arg),
            &mut context,
        )
        .unwrap();
        assert_eq!(is_truth(&c), Some(true), "expected log({src}) domain true");
    }
    let zero = Term::number(Rational::from(0_i64), &mut context).unwrap();
    let log_zero = call_domain(
        FunctionId::Log,
        &log_rec,
        std::slice::from_ref(&zero),
        &mut context,
    )
    .unwrap();
    assert_eq!(is_truth(&log_zero), Some(false));

    // tan(x) -> cos(x) != 0; tan(0), tan(pi) -> true; tan(pi/2) -> false.
    let tan_rec = registry::record(FunctionId::Tan);
    let cond = call_domain(
        FunctionId::Tan,
        &tan_rec,
        std::slice::from_ref(&x),
        &mut context,
    )
    .unwrap();
    assert_eq!(cond.display(&mut context).unwrap(), "cos(x) != 0");
    let pi = parse("pi", &mut context).unwrap();
    let tan_pi = call_domain(
        FunctionId::Tan,
        &tan_rec,
        std::slice::from_ref(&pi),
        &mut context,
    )
    .unwrap();
    assert_eq!(is_truth(&tan_pi), Some(true));
    let half_pi = parse("pi/2", &mut context).unwrap();
    let tan_half_pi = call_domain(
        FunctionId::Tan,
        &tan_rec,
        std::slice::from_ref(&half_pi),
        &mut context,
    )
    .unwrap();
    assert_eq!(is_truth(&tan_half_pi), Some(false));

    // atan(x) -> is_real(x); atan(pi), atan(2*pi), atan(3/2) -> true; atan(i), atan(2*i) -> false.
    let atan_rec = registry::record(FunctionId::Atan);
    let cond = call_domain(
        FunctionId::Atan,
        &atan_rec,
        std::slice::from_ref(&x),
        &mut context,
    )
    .unwrap();
    assert_eq!(cond.display(&mut context).unwrap(), "is_real(x)");
    for src in ["0", "3/2", "pi", "-2*pi"] {
        let arg = parse(src, &mut context).unwrap();
        let c = call_domain(
            FunctionId::Atan,
            &atan_rec,
            std::slice::from_ref(&arg),
            &mut context,
        )
        .unwrap();
        assert_eq!(is_truth(&c), Some(true), "expected atan({src}) domain true");
    }
    for src in ["i", "-2*i"] {
        let arg = parse(src, &mut context).unwrap();
        let c = call_domain(
            FunctionId::Atan,
            &atan_rec,
            std::slice::from_ref(&arg),
            &mut context,
        )
        .unwrap();
        assert_eq!(
            is_truth(&c),
            Some(false),
            "expected atan({src}) domain false"
        );
    }

    // asin & acos: symbolic, rational, non-real, and pi-multiple bounds (3 < pi < 4).
    for id in [FunctionId::Asin, FunctionId::Acos] {
        let rec = registry::record(id);
        let sym_c = call_domain(id, &rec, std::slice::from_ref(&x), &mut context).unwrap();
        assert_eq!(
            sym_c.display(&mut context).unwrap(),
            "and(x <= 1, x >= -1, is_real(x))"
        );

        for src in ["-1", "0", "1/2", "1", "pi/4", "-pi/4", "pi/5"] {
            let arg = parse(src, &mut context).unwrap();
            let c = call_domain(id, &rec, std::slice::from_ref(&arg), &mut context).unwrap();
            assert_eq!(is_truth(&c), Some(true), "expected {id:?}({src}) true");
        }
        for src in [
            "2", "-3/2", "i", "2*i", "pi", "-pi", "pi/2", "pi/3", "-pi/3",
        ] {
            let arg = parse(src, &mut context).unwrap();
            let c = call_domain(id, &rec, std::slice::from_ref(&arg), &mut context).unwrap();
            assert_eq!(is_truth(&c), Some(false), "expected {id:?}({src}) false");
        }
        // Strictly between 1/4 and 1/3: e.g. 3*pi/10 is real, keeps numeric interval bounds.
        let mid_pi = parse("3*pi/10", &mut context).unwrap();
        let mid_c = call_domain(id, &rec, std::slice::from_ref(&mid_pi), &mut context).unwrap();
        assert_eq!(
            mid_c.display(&mut context).unwrap(),
            "and(3/10*pi <= 1, 3/10*pi >= -1)"
        );
    }

    // rootn(x, n): positive integer -> true; 0, -1, 1/2, pi, i -> false; symbolic -> is_integer(n) && n >= 1.
    let rootn_rec = registry::record(FunctionId::Rootn);
    let sym_rootn =
        call_domain(FunctionId::Rootn, &rootn_rec, &[x.clone(), n], &mut context).unwrap();
    assert_eq!(
        sym_rootn.display(&mut context).unwrap(),
        "and(n >= 1, is_integer(n))"
    );
    for deg in ["1", "2", "3", "1 + 2"] {
        let d = parse(deg, &mut context).unwrap();
        let c = call_domain(FunctionId::Rootn, &rootn_rec, &[x.clone(), d], &mut context).unwrap();
        assert_eq!(is_truth(&c), Some(true), "expected rootn(x, {deg}) true");
    }
    for deg in ["0", "-2", "1/2", "pi", "i"] {
        let d = parse(deg, &mut context).unwrap();
        let c = call_domain(FunctionId::Rootn, &rootn_rec, &[x.clone(), d], &mut context).unwrap();
        assert_eq!(is_truth(&c), Some(false), "expected rootn(x, {deg}) false");
    }
}

#[test]
fn strict_neg_base_conds_respects_connective_boundaries() {
    let mut context = ctx();

    let cmp = parse_condition("1/x > 0", &mut context).unwrap();
    let conds = strict_neg_base_conds(&cmp, &mut context).unwrap();
    assert_eq!(conds.len(), 1);
    assert_eq!(conds[0].display(&mut context).unwrap(), "x != 0");

    let neg = parse_condition("not(1/x > 0)", &mut context).unwrap();
    let conds = strict_neg_base_conds(&neg, &mut context).unwrap();
    assert_eq!(conds.len(), 1);
    assert_eq!(conds[0].display(&mut context).unwrap(), "x != 0");

    let pred = parse_condition("is_real(1/y)", &mut context).unwrap();
    let conds = strict_neg_base_conds(&pred, &mut context).unwrap();
    assert_eq!(conds.len(), 1);
    assert_eq!(conds[0].display(&mut context).unwrap(), "y != 0");

    // Non-strict connectives & defined & truth emit no strict-base guards.
    for src in [
        "and(1/x > 0, y > 0)",
        "or(1/x > 0, y > 0)",
        "defined(1/x)",
        "true",
        "false",
    ] {
        let c = parse_condition(src, &mut context).unwrap();
        let out = strict_neg_base_conds(&c, &mut context).unwrap();
        assert!(out.is_empty(), "expected empty for {src}");
    }
}

#[test]
fn witness_helpers_handle_strict_positions_content_and_roots() {
    let mut context = ctx();

    // Uncancelled 1/x stays x^(-1) with condition true.
    let inv = parse("1/x", &mut context).unwrap();
    let (clean, cond) = remove_negative_exponents(&inv, &mut context).unwrap();
    assert_eq!(clean.display(&mut context).unwrap(), "x^(-1)");
    assert_eq!(is_truth(&cond), Some(true));

    // Sum content extraction: (2*x + 2*y) / (x + y) -> 2 with x + y != 0.
    let sum_ratio = parse("(2*x + 2*y) / (x + y)", &mut context).unwrap();
    let (clean, cond) = remove_negative_exponents(&sum_ratio, &mut context).unwrap();
    assert_eq!(clean.display(&mut context).unwrap(), "2");
    assert_eq!(cond.display(&mut context).unwrap(), "x + y != 0");

    // Root lowering multi-round product: sqrt(x)^3 * sqrt(x)^(-1) * x^(-1) -> 1.
    let root_prod = parse("sqrt(x)^3 * sqrt(x)^(-1) * x^(-1)", &mut context).unwrap();
    let (clean, cond) = remove_negative_exponents(&root_prod, &mut context).unwrap();
    assert_eq!(clean.display(&mut context).unwrap(), "1");
    assert_eq!(
        cond.display(&mut context).unwrap(),
        "and(x != 0, sqrt(x) != 0)"
    );
    // Idempotence: second pass leaves clean unchanged with true.
    let (clean2, cond2) = remove_negative_exponents(&clean, &mut context).unwrap();
    assert!(clean2.equals(&clean, &mut context).unwrap());
    assert_eq!(is_truth(&cond2), Some(true));

    // Double-negative power respects max_exponent: (x^(-3))^(-3) = x^9 under default,
    // stays unmerged under max_exponent = 5.
    let dbl = parse("(x^(-3))^(-3)", &mut context).unwrap();
    let (merged, cond) = remove_negative_exponents(&dbl, &mut context).unwrap();
    assert_eq!(merged.display(&mut context).unwrap(), "x^9");
    assert_eq!(cond.display(&mut context).unwrap(), "x != 0");

    let mut tight = Context::new(Limits::new().with_max_exponent(5), CancelFlag::new());
    let dbl_tight = parse("(x^(-3))^(-3)", &mut tight).unwrap();
    let (kept, cond_tight) = remove_negative_exponents(&dbl_tight, &mut tight).unwrap();
    assert_eq!(kept.display(&mut tight).unwrap(), "(x^(-3))^(-3)");
    assert_eq!(is_truth(&cond_tight), Some(true));

    // strict_negative_bases skips piecewise branches and formal derivative/substitute.
    let pw = parse("piecewise(x > 0, 1/y, 1/z)", &mut context).unwrap();
    assert!(
        strict_negative_bases(&[pw], &mut context)
            .unwrap()
            .is_empty()
    );
    let deriv = parse("derivative(1/x, x, 1)", &mut context).unwrap();
    assert!(
        strict_negative_bases(&[deriv], &mut context)
            .unwrap()
            .is_empty()
    );
    let subst = parse("substitute(1/x, x = 1/y)", &mut context).unwrap();
    assert!(
        strict_negative_bases(&[subst], &mut context)
            .unwrap()
            .is_empty()
    );

    // sort_and_dedup_terms sorts and deduplicates in canonical term order.
    let x = Term::symbol("x", &mut context).unwrap();
    let y = Term::symbol("y", &mut context).unwrap();
    let one = Term::number(
        Rational::new(Integer::from(1_i64), Integer::from(1_i64), &mut context).unwrap(),
        &mut context,
    )
    .unwrap();
    let sorted =
        sort_and_dedup_terms(&[y.clone(), x.clone(), one.clone(), y, x], &mut context).unwrap();
    assert_eq!(sorted.len(), 3);
    assert_eq!(sorted[0].display(&mut context).unwrap(), "1");
    assert_eq!(sorted[1].display(&mut context).unwrap(), "x");
    assert_eq!(sorted[2].display(&mut context).unwrap(), "y");
}

// A removed witness that keeps a call as a whole leaves the domain of the
// call: that of a `piecewise` by its branches, and `defined(...)` around a
// `substitute` or a `derivative`. The witnesses are zero products, ones, and
// zero monomials whose core is the call or a product. A condition that two
// witnesses leave stands once, and nothing is left to remove a second time.
#[test]
fn a_removed_witness_of_a_call_leaves_the_domain_of_the_call() {
    let mut context = ctx();
    let with_calls = |text: &str| {
        text.replace('Q', "or(x > 0, and(x != 0, not(x > 0)))")
            .replace('D', "derivative(P, x, 1)")
            .replace('P', "piecewise(x > 0, 1, x^(-1))")
            .replace('S', "substitute(t^(-1), t = x)")
    };
    for (input, term, condition) in [
        ("0*P", "0", "Q"),
        ("0*S", "0", "defined(S)"),
        ("0*D", "0", "defined(D)"),
        ("y*P^0", "y", "Q"),
        ("y*S^0", "y", "defined(S)"),
        ("y*D^0", "y", "defined(D)"),
        ("y + P - P", "y", "Q"),
        ("y + S - S", "y", "defined(S)"),
        ("y + D - D", "y", "defined(D)"),
        ("y + P*S - P*S", "y", "and(defined(S), Q)"),
        ("y + D/z - D/z", "y", "and(z != 0, defined(D))"),
        ("0*D/z", "0", "and(z != 0, defined(D))"),
        ("P^0*S^0*(1/z)^0", "1", "and(z != 0, defined(S), Q)"),
        ("y*P^0 + z*P^0", "y + z", "Q"),
        ("y*S^0 + z*S^0 + 0*S", "y + z", "defined(S)"),
        ("y*D^0 + z*(1 + D - D)", "y + z", "defined(D)"),
        ("0*P^(-1)", "0", "P != 0"),
        ("sin(y*S^0)", "sin(y)", "defined(S)"),
        (
            "piecewise(0*S > y, 1, 2)",
            "piecewise(0 > y, 1, 2)",
            "defined(S)",
        ),
        (
            "piecewise(y > 0, 0*S, 2)",
            "piecewise(y > 0, 0, 2)",
            "or(not(y > 0), and(y > 0, defined(S)))",
        ),
        ("x*P^0*S", "x*S", "Q"),
        ("P + S + D", "D + P + S", "true"),
        (
            "derivative(0*P + x, x, 1)",
            "derivative(x + 0*P, x, 1)",
            "true",
        ),
    ] {
        let parsed = parse(&with_calls(input), &mut context).unwrap();
        let (clean, left) = remove_negative_exponents(&parsed, &mut context).unwrap();
        assert_eq!(
            (
                clean.display(&mut context).unwrap(),
                left.display(&mut context).unwrap()
            ),
            (with_calls(term), with_calls(condition)),
            "{input}"
        );
        let (again, left) = remove_negative_exponents(&clean, &mut context).unwrap();
        assert!(again.equals(&clean, &mut context).unwrap(), "{input}");
        assert_eq!(is_truth(&left), Some(true), "{input}");
    }
}

// A `piecewise` whose branches become equal is replaced by their common value.
// When a removed witness kept that call, it leaves the domain of the value too,
// also where a call that is not defined everywhere is only a part of the value.
#[test]
fn a_removed_witness_leaves_the_domain_of_the_common_value_of_two_branches() {
    let mut context = ctx();
    let choice = "or(not(z > 0), and(x != 0, z > 0))";
    for (value, domain) in [
        ("log(y)", "y != 0"),
        ("1 + log(y)", "y != 0"),
        ("2*log(y)", "y != 0"),
        ("log(y)^2", "y != 0"),
        (
            "1 + derivative(abs(y), y, 1)",
            "defined(derivative(abs(y), y, 1))",
        ),
    ] {
        let call = format!("piecewise(z > 0, {value} + 0/x, {value})");
        for (input, term) in [
            (format!("0*{call}"), "0"),
            (format!("{call}^0"), "1"),
            (format!("t + {call} - {call}"), "t"),
            (format!("sin(y + 0*{call})"), "sin(y)"),
        ] {
            let parsed = parse(&input, &mut context).unwrap();
            let (clean, left) = remove_negative_exponents(&parsed, &mut context).unwrap();
            assert_eq!(
                (
                    clean.display(&mut context).unwrap(),
                    left.display(&mut context).unwrap()
                ),
                (term.to_owned(), format!("and({domain}, {choice})")),
                "{input}"
            );
        }
    }
}

// Inside a call that a removed witness kept, or beside a call that stays, the
// rewriting drops other parts. Each counts with its whole domain, wherever it
// lies, whether the witness is removed from the whole term or, as `refine` does, from
// one operand of a condition at a time.
#[test]
fn a_part_dropped_inside_a_kept_call_leaves_its_whole_domain() {
    let mut context = ctx();
    let truth = Term::truth(true, &mut context).unwrap();
    let empty = Assumptions::new();
    let positive = Assumptions::new()
        .with("w", Property::Positive, true, &mut context)
        .unwrap();
    let one = FunctionValue::parse("1", empty.clone(), &mut context).unwrap();
    let zero = FunctionValue::parse("0", empty.clone(), &mut context).unwrap();
    let mut wrong = Vec::new();
    // Each term is undefined at `y = 0`, where `x = 1` and `z` is as given, and
    // defined at `y = 1`.
    for (source, z) in [
        ("0*piecewise(z > 0, 1/y, sin(0/x)*log(y))", &zero),
        ("piecewise(z > 0, 1/y, sin(0/x)*log(y))^0", &zero),
        ("0*piecewise(z > 0, 1/y, sin(0/x)*(1 + log(y)))", &zero),
        (
            "0*piecewise(z > 0, 1/y, sin(0/x)*substitute(t^2, t = 1/y))",
            &zero,
        ),
        ("0*piecewise(sin(0/x)*log(y) > z, 1/y, 1)", &zero),
        ("0*piecewise(is_real(sin(0/x)*log(y)), 1/x, 1)", &zero),
        ("x + 0*piecewise(z > 0, 1/y, sin(0/x)*log(y))", &zero),
        ("0*piecewise(z > 0, 1/y, log(y + 0/x) - log(y))", &zero),
        (
            "0*piecewise(z > 0, 1/y, piecewise(w > 0, log(y) + w + v, log(y) + w + v + 0/x) - log(y))",
            &zero,
        ),
        ("0*piecewise(z + 2*log(y) > 2*log(y + 0/x), 1/y, 1)", &zero),
        ("0*piecewise(z > sin(0/x)*log(y), 1/y, 1)", &zero),
        ("piecewise(z > 0, 1/x, 1) + log(y + 0/x) - log(y)", &one),
        (
            "piecewise(z > 1, 1/x, log(y) + 0/x) - piecewise(z > 1, 1/x, log(y))",
            &zero,
        ),
        (
            "x + piecewise(z > 1, 1/x, log(y) + 0/x) - piecewise(z > 1, 1/x, log(y))",
            &zero,
        ),
        (
            "piecewise(w > 0, sin((sqrt(w^2) - w)/x)*log(y), 1/y)",
            &zero,
        ),
        (
            "sin(0/x)*substitute(t^2, t = piecewise(z > 0, 1/y, 1))",
            &one,
        ),
        (
            "(sqrt(w^2) - w)*piecewise(sin((sqrt(w^2) - w)/x)*log(y) > z, 1/y, 1)",
            &zero,
        ),
    ] {
        let raw = parse(source, &mut context).unwrap();
        let below = parse_condition(&format!("{source} < 2"), &mut context).unwrap();
        let (clean, left) = remove_negative_exponents(&raw, &mut context).unwrap();
        let removed = FunctionValue::new(clean, left, empty.clone(), &mut context).unwrap();
        let mut values = vec![("removed", removed)];
        for (step, term, condition) in [
            ("refined", raw, truth.clone()),
            ("refined condition", one.term().clone(), below),
        ] {
            let made = FunctionValue::new(term, condition, empty.clone(), &mut context).unwrap();
            values.push((step, made.refine(&positive, &mut context).unwrap()));
        }
        if source.starts_with("(sqrt") {
            // Only the refinement finds that this product is 0.
            values.remove(0);
        }
        for (step, value) in values {
            for (y, defined) in [(&zero, false), (&one, true)] {
                let point = [("x", &one), ("y", y), ("z", z)]
                    .map(|(name, number)| (name.to_owned(), number.clone()));
                if value.substitute(&point, &mut context).is_ok() != defined {
                    wrong.push(format!("{source}, {step}, at y = {}", i32::from(defined)));
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

// The condition of a value that its caller made can leave out what the term needs.
// An operation keeps then what release 0.2 kept, and in a value that holds a
// scoped call all that the parts that it drops need.
#[test]
fn an_operation_keeps_the_domain_that_the_condition_of_its_value_leaves_out() {
    let mut context = ctx();
    let call = "or(z > 0, piecewise(z == 1, 1/z, 1) > 0)";
    for (term, condition, scope, variable, expected) in [
        (
            "sin(0/y)*tan(x)",
            "true",
            "",
            "x",
            ("0", "and(y != 0, cos(x) != 0)"),
        ),
        (
            "log(y + 0/x) - log(y)",
            "true",
            "y",
            "y",
            ("0", "and(x != 0, y != 0)"),
        ),
        (
            "sin(0/y)*tan(x)",
            call,
            "",
            "x",
            (
                "0",
                "and(y != 0, cos(x) != 0, or(z > 0, piecewise(z == 1, z^(-1), 1) > 0))",
            ),
        ),
        ("sin(0/x)*log(y)", "true", "", "", ("0", "x != 0")),
        (
            "0*piecewise(x == 0, log(y), 1/y)",
            "true",
            "x",
            "",
            ("0", "y != 0"),
        ),
        (
            "x",
            "is_real(0*piecewise(y == 0, log(x), 1/x))",
            "y",
            "",
            ("x", "x != 0"),
        ),
    ] {
        let raw = parse(term, &mut context).unwrap();
        let given = parse_condition(condition, &mut context).unwrap();
        let property = if variable.is_empty() {
            Property::Zero
        } else {
            Property::Real
        };
        let mut facts = Assumptions::new();
        if !scope.is_empty() {
            facts = facts.with(scope, property, true, &mut context).unwrap();
        }
        let value = if variable.is_empty() {
            let made = FunctionValue::new(raw, given, Assumptions::new(), &mut context).unwrap();
            made.refine(&facts, &mut context).unwrap()
        } else {
            let made = FunctionValue::new(raw, given, facts, &mut context).unwrap();
            made.differentiate(variable, 1, &mut context).unwrap()
        };
        let left = value.condition().display(&mut context).unwrap();
        assert_eq!(
            (value.display(&mut context).unwrap().as_str(), left.as_str()),
            expected,
            "{term} where {condition}"
        );
    }
}

// A second pass finds no witness. It can merge powers that the first pass left
// side by side, and records their base then; a third pass changes nothing here.
#[test]
fn a_second_pass_can_merge_the_powers_that_the_first_one_left() {
    let mut context = ctx();
    let mut term = parse("((0/z + x/y)^2)^(-1)*(0/z + x/y)", &mut context).unwrap();
    for (expected, condition) in [
        ("x^(-1)*y^(-1)*(y^(-1))^(-2)", "z != 0"),
        ("x^(-1)*y", "y != 0"),
        ("x^(-1)*y", "true"),
    ] {
        let (clean, left) = remove_negative_exponents(&term, &mut context).unwrap();
        assert_eq!(clean.display(&mut context).unwrap(), expected);
        assert_eq!(left.display(&mut context).unwrap(), condition);
        term = clean;
    }
}

#[test]
fn asin_pi_rejected_in_both_parse_and_from_term() {
    let mut context = ctx();
    let err = FunctionValue::parse("asin(pi)", Assumptions::new(), &mut context).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));

    let raw = parse("asin(pi)", &mut context).unwrap();
    let err = FunctionValue::from_term(&raw, Assumptions::new(), &mut context).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
}

#[test]
fn call_registry_counters_track_fexpr_calls_constants_and_registry_records() {
    let mut context = ctx();
    super::build::reset_call_registry_counters();
    let req = crate::Request::new("fexpr", "", "tan(x) + pi + i");
    let outcome = crate::execute(&req, &mut context);
    assert!(outcome.result().is_ok());
    assert_eq!(super::build::term_constant_count(), 2);
    assert_eq!(super::build::registry_record_count(), 1);
    assert_eq!(super::build::term_call_count(), 2);
}

#[test]
fn fexpr_calls_pass_through_term_call_constructor_and_registry() {
    use crate::registry::FunctionRole;

    let mut context = ctx();
    let single_calls = [
        ("sin(x)", 1_u64, 0_u64, 1_u64),
        ("cos(x)", 1, 0, 1),
        ("tan(x)", 2, 0, 1),
        ("asin(x)", 1, 0, 1),
        ("acos(x)", 1, 0, 1),
        ("atan(x)", 1, 0, 1),
        ("exp(x)", 1, 0, 1),
        ("log(x)", 1, 0, 1),
        ("sqrt(x)", 1, 0, 1),
        ("rootn(x, 3)", 1, 0, 1),
        ("abs(x)", 1, 0, 1),
        ("pi", 0, 1, 0),
        ("i", 0, 1, 0),
        ("pi + i", 0, 2, 0),
        ("sin(pi/6) + cos(i) + tan(x) + rootn(x, 3)", 5, 2, 4),
    ];
    for (src, expected_calls, expected_consts, expected_records) in single_calls {
        super::build::reset_call_registry_counters();
        let req = crate::Request::new("fexpr", "", src);
        let outcome = crate::execute(&req, &mut context);
        assert!(outcome.result().is_ok(), "fexpr failed for `{src}`");
        assert_eq!(
            super::build::term_call_count(),
            expected_calls,
            "term_call_count mismatch for `{src}`"
        );
        assert_eq!(
            super::build::term_constant_count(),
            expected_consts,
            "term_constant_count mismatch for `{src}`"
        );
        assert_eq!(
            super::build::registry_record_count(),
            expected_records,
            "registry_record_count mismatch for `{src}`"
        );
    }

    // Verify `rootn` registry metadata matches name, arity, and roles.
    let rootn = registry::record(FunctionId::Rootn);
    assert_eq!(&rootn.name[..rootn.length], b"rootn");
    assert_eq!(rootn.arity, 2);
    assert_eq!(
        &rootn.roles[..rootn.arity],
        &[FunctionRole::Operand, FunctionRole::Degree]
    );
}

#[test]
fn refine_smoke_covers_termination_checklist_and_counters() {
    use crate::assumptions::Property;

    let mut context = ctx();
    let empty = Assumptions::new();
    let x_real = empty.with("x", Property::Real, true, &mut context).unwrap();
    let x_pos = empty
        .with("x", Property::Positive, true, &mut context)
        .unwrap();
    let x_neg = empty
        .with("x", Property::Negative, true, &mut context)
        .unwrap();
    let x_nonneg = empty
        .with("x", Property::Nonnegative, true, &mut context)
        .unwrap();
    let x_nonpos = empty
        .with("x", Property::Nonpositive, true, &mut context)
        .unwrap();
    let x_zero = empty.with("x", Property::Zero, true, &mut context).unwrap();
    let xy_real = x_real
        .with("y", Property::Real, true, &mut context)
        .unwrap();
    let xy_pos = x_pos
        .with("y", Property::Positive, true, &mut context)
        .unwrap();

    let cases: [(&Assumptions, &str, &str, &str); 39] = [
        (&x_real, "sqrt(x^2)", "abs(x)", "true"),
        (&empty, "sqrt(x^2)", "sqrt(x^2)", "true"),
        (&x_real, "sqrt(x^4)", "sqrt(x^4)", "true"),
        (&x_pos, "rootn(x^2, 2)", "x", "true"),
        (&x_neg, "sqrt(x^2)", "-x", "true"),
        (&x_nonneg, "abs(x)", "x", "true"),
        (&x_nonpos, "abs(x)", "-x", "true"),
        (&x_real, "abs(exp(x))", "exp(x)", "true"),
        (&x_real, "log(exp(x))", "x", "true"),
        (&x_real, "log(exp(x + i*pi))", "x + i*pi", "true"),
        (&empty, "log(exp(pi*i))", "i*pi", "true"),
        (&empty, "log(exp(-pi*i))", "i*pi", "true"),
        (&empty, "log(exp(2*pi*i))", "0", "true"),
        (&empty, "log(exp(4*i))", "log(exp(4*i))", "true"),
        (&empty, "log(exp(x))", "log(exp(x))", "true"),
        (&xy_real, "log(exp(x + i*y))", "log(exp(x + i*y))", "true"),
        (&empty, "sin(-x + 2*pi)", "-sin(x)", "true"),
        (&empty, "sin(-x + 3*pi/2)", "-sin(1/2*pi + x)", "true"),
        (&empty, "sin(-x + pi)", "sin(pi - x)", "true"),
        (&empty, "sin(-x - pi)", "-sin(pi + x)", "true"),
        (&empty, "cos(-x - 3*pi)", "cos(pi + x)", "true"),
        (&empty, "sin(-4*pi/3)", "sin(2/3*pi)", "true"),
        (
            &empty,
            "tan(-x + pi/2)",
            "tan(1/2*pi - x)",
            "cos(1/2*pi - x) != 0",
        ),
        (
            &empty,
            "tan(-x + 3*pi/2)",
            "tan(1/2*pi - x)",
            "cos(1/2*pi + x) != 0",
        ),
        (&empty, "exp(-x + 2*pi*i)", "exp(-x)", "true"),
        (&empty, "exp(x - 3*pi*i)", "exp(x + i*pi)", "true"),
        (&empty, "exp(log(x))", "x", "x != 0"),
        (&x_pos, "exp(log(x))", "x", "true"),
        (
            &empty,
            "sin(asin(x))",
            "x",
            "and(x <= 1, x >= -1, is_real(x))",
        ),
        (&x_real, "cos(acos(x))", "x", "and(x <= 1, x >= -1)"),
        (&x_real, "tan(atan(x))", "x", "true"),
        (
            &x_real,
            "asin(sin(x))",
            "asin(sin(x))",
            "and(sin(x) <= 1, sin(x) >= -1)",
        ),
        (
            &x_real,
            "acos(cos(x))",
            "acos(cos(x))",
            "and(cos(x) <= 1, cos(x) >= -1)",
        ),
        (&x_real, "atan(tan(x))", "atan(tan(x))", "cos(x) != 0"),
        (&xy_real, "exp(x)*exp(y)", "exp(x)*exp(y)", "true"),
        (&x_pos, "sin(2*pi + exp(log(sqrt(x^2))))", "sin(x)", "true"),
        (&x_pos, "piecewise(x > 0, sqrt(x^2), abs(x))", "x", "true"),
        (
            &x_real,
            "piecewise(x > 0, sqrt(x^2), abs(x))",
            "abs(x)",
            "true",
        ),
        (
            &xy_pos,
            "derivative(sin(x + 2*pi), x, 1) + substitute(sqrt(x^2), x = y)",
            "derivative(sin(2*pi + x), x, 1) + substitute(sqrt(x^2), x = y)",
            "and(defined(derivative(sin(2*pi + x), x, 1)), defined(substitute(sqrt(x^2), x = y)))",
        ),
    ];

    super::reset_refine_counters();
    for (idx, (scope, input, want_term, want_cond)) in cases.iter().enumerate() {
        let fv = FunctionValue::parse(input, empty.clone(), &mut context).unwrap();
        let refined = fv.refine(scope, &mut context).unwrap();
        let term_text = refined.display(&mut context).unwrap();
        assert!(
            term_text == *want_term,
            "term mismatch at case={} len={}",
            idx + 1,
            term_text.len()
        );
        let cond_text = refined.condition().display(&mut context).unwrap();
        assert!(
            cond_text == *want_cond,
            "condition mismatch at case={} len={}",
            idx + 1,
            cond_text.len()
        );
        // Verify idempotence on every checklist case.
        let refined_again = refined.refine(&empty, &mut context).unwrap();
        assert!(
            refined_again.equals(&refined, &mut context).unwrap(),
            "not idempotent at case={}",
            idx + 1
        );
    }
    assert!(super::refine_registry_items_count() > 0);
    assert!(super::refine_registry_identity_count() > 0);
    assert!(super::refine_assumptions_query_count() > 0);

    // Case 40: refuted domain condition fails with OutsideDomain.
    let fv_log = FunctionValue::parse("log(x)", empty.clone(), &mut context).unwrap();
    let err = fv_log.refine(&x_zero, &mut context).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));

    // Additional parity x period and odd-parity inverse-composition edge checks.
    for (edge_idx, (scope, input, want_term, want_cond)) in [
        (&empty, "tan(atan(x))", "x", "is_real(x)"),
        (&empty, "sin(-i + pi)", "-sin(i + pi)", "true"),
        (&empty, "sin(i - 3*pi)", "sin(i + pi)", "true"),
        (
            &empty,
            "tan(-i + pi/2)",
            "-tan(i + 1/2*pi)",
            "cos(i - 1/2*pi) != 0",
        ),
        (
            &x_real,
            "sin(-asin(x) + 2*pi)",
            "-x",
            "and(x <= 1, x >= -1)",
        ),
        (
            &x_real,
            "tan(-atan(x) + pi)",
            "-x",
            "cos(pi - atan(x)) != 0",
        ),
    ]
    .iter()
    .enumerate()
    {
        let fv = FunctionValue::parse(input, empty.clone(), &mut context).unwrap();
        let refined = fv.refine(scope, &mut context).unwrap();
        let term_text = refined.display(&mut context).unwrap();
        assert!(
            term_text == *want_term,
            "edge term mismatch at idx={} len={}",
            edge_idx + 1,
            term_text.len()
        );
        let cond_text = refined.condition().display(&mut context).unwrap();
        assert!(
            cond_text == *want_cond,
            "edge condition mismatch at idx={} len={}",
            edge_idx + 1,
            cond_text.len()
        );
        let again = refined.refine(&empty, &mut context).unwrap();
        assert!(
            again.equals(&refined, &mut context).unwrap(),
            "edge not idempotent at idx={}",
            edge_idx + 1
        );
    }
}

#[test]
fn refinement_reads_only_registry_slots_for_all_eleven_functions() {
    use crate::assumptions::Property;

    let mut context = ctx();
    let empty = Assumptions::new();
    let x_real = empty.with("x", Property::Real, true, &mut context).unwrap();
    let x_pos = empty
        .with("x", Property::Positive, true, &mut context)
        .unwrap();
    let x_nonneg = empty
        .with("x", Property::Nonnegative, true, &mut context)
        .unwrap();
    let n_pos_int = empty
        .with("n", Property::Positive, true, &mut context)
        .unwrap()
        .with("n", Property::Integer, true, &mut context)
        .unwrap();

    // Exercise every one of the 11 registered functions through `FunctionValue::refine`,
    // verifying each reads `registry::items(id)` at runtime.
    let eleven_cases: [(&Assumptions, &str, &str, &str); 11] = [
        (&empty, "sin(x + 2*pi)", "sin(x)", "true"),
        (&empty, "cos(x + 2*pi)", "cos(x)", "true"),
        (&empty, "tan(x + 2*pi)", "tan(x)", "cos(x) != 0"),
        (&x_pos, "asin(x)", "asin(x)", "x <= 1"),
        (&x_pos, "acos(x)", "acos(x)", "x <= 1"),
        (&x_real, "atan(x)", "atan(x)", "true"),
        (&empty, "exp(x + 2*pi*i)", "exp(x)", "true"),
        (&x_real, "log(exp(x))", "x", "true"),
        (&x_real, "sqrt(x^2)", "abs(x)", "true"),
        (&n_pos_int, "rootn(x, n)", "rootn(x, n)", "true"),
        (&x_nonneg, "abs(x)", "x", "true"),
    ];

    let mut total_items = 0_u64;
    let mut total_identities = 0_u64;
    let mut total_queries = 0_u64;

    for (idx, (scope, input, want_term, want_cond)) in eleven_cases.iter().enumerate() {
        super::reset_refine_counters();
        let fv = FunctionValue::parse(input, empty.clone(), &mut context).unwrap();
        let refined = fv.refine(scope, &mut context).unwrap();
        let expected_term = parse(want_term, &mut context).unwrap();
        let expected_cond = parse_condition(want_cond, &mut context).unwrap();
        assert!(
            refined.term().equals(&expected_term, &mut context).unwrap(),
            "term mismatch at idx={idx}"
        );
        assert!(
            refined
                .condition()
                .equals(&expected_cond, &mut context)
                .unwrap(),
            "condition mismatch at idx={idx}"
        );
        let items_hits = super::refine_registry_items_count();
        assert!(items_hits > 0, "expected registry items hit at idx={idx}");
        total_items = total_items.saturating_add(items_hits);
        total_identities = total_identities.saturating_add(super::refine_registry_identity_count());
        total_queries = total_queries.saturating_add(super::refine_assumptions_query_count());
    }

    // Also exercise all four domain-preserving inverse compositions so every
    // scoped registry identity entry is visited.
    super::reset_refine_counters();
    for (idx, (scope, input)) in [
        (&empty, "exp(log(x))"),
        (&empty, "sin(asin(x))"),
        (&empty, "cos(acos(x))"),
        (&empty, "tan(atan(x))"),
    ]
    .iter()
    .enumerate()
    {
        let fv = FunctionValue::parse(input, empty.clone(), &mut context).unwrap();
        let refined = fv.refine(scope, &mut context).unwrap();
        let expected_x = parse("x", &mut context).unwrap();
        assert!(
            refined.term().equals(&expected_x, &mut context).unwrap(),
            "inverse identity mismatch at idx={idx}"
        );
    }
    total_items = total_items.saturating_add(super::refine_registry_items_count());
    total_identities = total_identities.saturating_add(super::refine_registry_identity_count());
    total_queries = total_queries.saturating_add(super::refine_assumptions_query_count());

    assert!(total_items >= 11, "items_count={total_items}");
    assert!(total_identities > 0, "identity_count={total_identities}");
    assert!(total_queries > 0, "query_count={total_queries}");

    // Static check: `src/functions/refine.rs` must contain zero hardcoded
    // `FunctionId::` variants and zero quoted registered function names.
    let refine_src = include_str!("refine.rs");
    assert!(
        !refine_src.contains("FunctionId::"),
        "refine.rs must not hardcode FunctionId variants"
    );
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
    for (idx, id) in all_ids.iter().enumerate() {
        let rec = registry::record(*id);
        let name = std::str::from_utf8(&rec.name[..rec.length]).unwrap();
        let quoted = format!("\"{name}\"");
        assert!(
            !refine_src.contains(&quoted),
            "refine.rs must not hardcode function name literal at idx={idx}"
        );
    }
}

#[test]
fn ask_f_ask_and_f_refine_call_assumptions_query_truth_and_evidence() {
    use crate::command::Answer;
    use crate::{Evidence, Request, Settled, Truth, execute};

    let mut context = ctx();

    // 1. Public `ask` calls `Assumptions::query` and returns `(Truth, Evidence)`.
    crate::assumptions::reset_query_call_count();
    let before_ask = crate::assumptions::query_call_count();
    let ask_req = Request::new("ask", "", "exp(x) + 1")
        .with_operand("property", "positive")
        .with_operand("scope", "x: real");
    let ask_out = execute(&ask_req, &mut context);
    let after_ask = crate::assumptions::query_call_count();
    assert!(
        after_ask.saturating_sub(before_ask) >= 1,
        "expected Assumptions::query call from ask, delta={}",
        after_ask.saturating_sub(before_ask)
    );
    let Ok(Settled::Value(Answer::Query(ask_ans))) = ask_out.result() else {
        panic!("expected Answer::Query for ask");
    };
    assert!(ask_ans.truth() == Truth::True);
    assert!(ask_ans.evidence() == Evidence::Proved);
    assert!(ask_ans.evidence().truth() == ask_ans.truth());
    assert!(ask_ans.condition().is_none());

    // 2. Public `f-ask` calls `Assumptions::query`, returns `(Truth, Evidence)`, and keeps domain condition.
    crate::assumptions::reset_query_call_count();
    let before_f_ask = crate::assumptions::query_call_count();
    let f_ask_req = Request::new("f-ask", "", "log(x)")
        .with_operand("property", "real")
        .with_operand("scope", "x: positive");
    let f_ask_out = execute(&f_ask_req, &mut context);
    let after_f_ask = crate::assumptions::query_call_count();
    assert!(
        after_f_ask.saturating_sub(before_f_ask) >= 1,
        "expected Assumptions::query call from f-ask, delta={}",
        after_f_ask.saturating_sub(before_f_ask)
    );
    let Ok(Settled::Value(Answer::Query(f_ask_ans))) = f_ask_out.result() else {
        panic!("expected Answer::Query for f-ask");
    };
    assert!(f_ask_ans.truth() == Truth::True);
    assert!(f_ask_ans.evidence() == Evidence::Proved);
    assert!(f_ask_ans.evidence().truth() == f_ask_ans.truth());
    let f_ask_cond = f_ask_ans.condition().expect("f-ask preserves condition");
    let expected_cond = parse_condition("x != 0", &mut context).unwrap();
    assert!(f_ask_cond.equals(&expected_cond, &mut context).unwrap());

    // 3. Public `f-refine` calls `Assumptions::query` during scoped local normalization.
    crate::assumptions::reset_query_call_count();
    let before_refine = crate::assumptions::query_call_count();
    let refine_req = Request::new("f-refine", "", "sqrt(x^2)").with_operand("scope", "x: positive");
    let refine_out = execute(&refine_req, &mut context);
    let after_refine = crate::assumptions::query_call_count();
    assert!(
        after_refine.saturating_sub(before_refine) >= 1,
        "expected Assumptions::query call from f-refine, delta={}",
        after_refine.saturating_sub(before_refine)
    );
    let Ok(Settled::Value(Answer::FunctionValue(fv))) = refine_out.result() else {
        panic!("expected Answer::FunctionValue for f-refine");
    };
    let expected_term = parse("x", &mut context).unwrap();
    assert!(fv.term().equals(&expected_term, &mut context).unwrap());
    assert!(is_truth(fv.condition()) == Some(true));
}

#[test]
fn differentiation_reads_only_registry_derivative_and_region_slots() {
    use crate::assumptions::Property;

    let mut context = ctx();
    let empty = Assumptions::new();
    let x_real = empty.with("x", Property::Real, true, &mut context).unwrap();
    let x_pos = empty
        .with("x", Property::Positive, true, &mut context)
        .unwrap();

    let cases: [(&Assumptions, &str, &str); 11] = [
        (&empty, "sin(x)", "cos(x)"),
        (&empty, "cos(x)", "-sin(x)"),
        (&empty, "tan(x)", "cos(x)^(-2)"),
        (
            &x_real,
            "asin(x)",
            "piecewise(and(x < 1, x > -1), sqrt(1 - x^2)^(-1), derivative(asin(x), x, 1))",
        ),
        (
            &x_real,
            "acos(x)",
            "piecewise(and(x < 1, x > -1), -sqrt(1 - x^2)^(-1), derivative(acos(x), x, 1))",
        ),
        (&x_real, "atan(x)", "(1 + x^2)^(-1)"),
        (&empty, "exp(x)", "exp(x)"),
        (&x_pos, "log(x)", "x^(-1)"),
        (&x_pos, "sqrt(x)", "1/2*sqrt(x)^(-1)"),
        (&x_pos, "rootn(x, 3)", "1/3*rootn(x, 3)^(-2)"),
        (&x_pos, "abs(x)", "1"),
    ];

    super::reset_differentiate_counters();
    super::reset_refine_counters();
    for (idx, (scope, src, want_term)) in cases.iter().enumerate() {
        let fv = FunctionValue::parse(src, (*scope).clone(), &mut context).unwrap();
        let diff = fv.differentiate("x", 1, &mut context).unwrap();
        let expected = parse(want_term, &mut context).unwrap();
        assert!(
            diff.term().equals(&expected, &mut context).unwrap(),
            "term mismatch at idx={idx}: got {}",
            diff.display(&mut context).unwrap()
        );
    }

    let counts = super::differentiate_registry_slot_counts();
    for (slot, &hits) in counts.iter().enumerate() {
        assert!(
            hits >= 1,
            "expected at least one derivative/region slot read for slot={slot}, counts={counts:?}"
        );
    }
    // Condition-only simplification inside differentiate never touches refine counters.
    assert_eq!(super::refine_registry_items_count(), 0);
    assert_eq!(super::refine_registry_identity_count(), 0);
    assert_eq!(super::refine_assumptions_query_count(), 0);
}

#[test]
fn simplify_condition_only_skips_refine_value_rewrites_and_counters() {
    use crate::assumptions::Property;

    let mut context = ctx();
    let empty = Assumptions::new();
    let x_real = empty.with("x", Property::Real, true, &mut context).unwrap();
    let x_pos = empty
        .with("x", Property::Positive, true, &mut context)
        .unwrap();

    super::reset_refine_counters();

    // Value operands inside comparisons are never rewritten by `refine` rules.
    let c_sqrt = parse_condition("sqrt(x^2) > 0", &mut context).unwrap();
    let s_sqrt = super::refine::simplify_condition_only(&c_sqrt, &x_real, &mut context).unwrap();
    assert_eq!(s_sqrt.display(&mut context).unwrap(), "sqrt(x^2) > 0");

    let c_per = parse_condition("sin(x + 2*pi) != 0", &mut context).unwrap();
    let s_per = super::refine::simplify_condition_only(&c_per, &empty, &mut context).unwrap();
    assert_eq!(s_per.display(&mut context).unwrap(), "sin(2*pi + x) != 0");

    // Scope-decided predicates and comparisons still fold cleanly.
    let c_pos = parse_condition("and(x > 0, is_real(x))", &mut context).unwrap();
    let s_pos = super::refine::simplify_condition_only(&c_pos, &x_pos, &mut context).unwrap();
    assert_eq!(is_truth(&s_pos), Some(true));

    // Folding an atom preserves erased value operand domain obligations.
    let c_erased = parse_condition("is_complex(log(x))", &mut context).unwrap();
    let s_erased = super::refine::simplify_condition_only(&c_erased, &empty, &mut context).unwrap();
    assert_eq!(s_erased.display(&mut context).unwrap(), "x != 0");
    let c_compared = parse_condition("abs(log(x)) >= 0", &mut context).unwrap();
    let s_compared =
        super::refine::simplify_condition_only(&c_compared, &empty, &mut context).unwrap();
    assert_eq!(s_compared.display(&mut context).unwrap(), "x != 0");
    // A true part decides an `or` where another part has no truth value.
    let c_or = parse_condition("or(is_complex(log(x)), z > 0)", &mut context).unwrap();
    let s_or = super::refine::simplify_condition_only(&c_or, &empty, &mut context).unwrap();
    assert_eq!(s_or.display(&mut context).unwrap(), "or(x != 0, z > 0)");

    // Strictly zero mutations on refine counters.
    assert_eq!(super::refine_registry_items_count(), 0);
    assert_eq!(super::refine_registry_identity_count(), 0);
    assert_eq!(super::refine_assumptions_query_count(), 0);

    // End-to-end FEX-R09 separation: differentiate never rewrites `sqrt(x^2)` or `sin(x + 2*pi)`.
    let fv_per = FunctionValue::parse("sin(x + 2*pi)", empty.clone(), &mut context).unwrap();
    let d_per = fv_per.differentiate("x", 1, &mut context).unwrap();
    assert_eq!(d_per.display(&mut context).unwrap(), "cos(2*pi + x)");

    let fv_sq = FunctionValue::parse("sqrt(x^2)", x_real, &mut context).unwrap();
    let d_sq = fv_sq.differentiate("x", 1, &mut context).unwrap();
    assert_eq!(
        d_sq.display(&mut context).unwrap(),
        "piecewise(x^2 != 0, x*sqrt(x^2)^(-1), derivative(sqrt(x^2), x, 1))"
    );
}

#[test]
fn formal_derivative_increments_order_and_enforces_max_exponent() {
    use crate::{LimitField, LimitId};

    let mut context = ctx();
    let abs_x = parse("abs(x)", &mut context).unwrap();

    let d1 = super::differentiate::formal_derivative(&abs_x, "x", &mut context).unwrap();
    assert_eq!(
        d1.display(&mut context).unwrap(),
        "derivative(abs(x), x, 1)"
    );

    let d2 = super::differentiate::formal_derivative(&d1, "x", &mut context).unwrap();
    assert_eq!(
        d2.display(&mut context).unwrap(),
        "derivative(abs(x), x, 2)"
    );

    // Differentiating with respect to a different variable wraps rather than incrementing.
    let dy = super::differentiate::formal_derivative(&d2, "y", &mut context).unwrap();
    assert_eq!(
        dy.display(&mut context).unwrap(),
        "derivative(derivative(abs(x), x, 2), y, 1)"
    );

    // Order increment beyond max_exponent fails with ResourceLimit(Exponent).
    let mut tight = Context::new(Limits::new().with_max_exponent(2), CancelFlag::new());
    let err = super::differentiate::formal_derivative(&d2, "x", &mut tight).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        err.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::Exponent)
    );
}

#[test]
fn assumption_interior_domain_interior_and_piecewise_stability_rules() {
    use crate::assumptions::Property;

    use super::differentiate::Levels;

    let mut context = ctx();
    let empty = Assumptions::new();
    let x = Term::symbol("x", &mut context).unwrap();
    let x_real = empty.with("x", Property::Real, true, &mut context).unwrap();
    let x_int = empty
        .with("x", Property::Integer, true, &mut context)
        .unwrap();
    let x_zero = empty.with("x", Property::Zero, true, &mut context).unwrap();
    let x_nonneg = empty
        .with("x", Property::Nonnegative, true, &mut context)
        .unwrap();
    let x_nonpos = empty
        .with("x", Property::Nonpositive, true, &mut context)
        .unwrap();
    let x_pos = empty
        .with("x", Property::Positive, true, &mut context)
        .unwrap();
    let x_neg = empty
        .with("x", Property::Negative, true, &mut context)
        .unwrap();

    // assumption_interior cases
    assert_eq!(
        is_truth(&super::differentiate::assumption_interior(&x_int, &x, &mut context).unwrap()),
        Some(false)
    );
    assert_eq!(
        is_truth(&super::differentiate::assumption_interior(&x_zero, &x, &mut context).unwrap()),
        Some(false)
    );
    assert_eq!(
        super::differentiate::assumption_interior(&x_nonneg, &x, &mut context)
            .unwrap()
            .display(&mut context)
            .unwrap(),
        "x > 0"
    );
    assert_eq!(
        super::differentiate::assumption_interior(&x_nonpos, &x, &mut context)
            .unwrap()
            .display(&mut context)
            .unwrap(),
        "x < 0"
    );
    for scope in [&x_pos, &x_neg, &x_real, &empty] {
        assert_eq!(
            is_truth(&super::differentiate::assumption_interior(scope, &x, &mut context).unwrap()),
            Some(true)
        );
    }

    // domain_interior cases
    let c_ge = parse_condition("x >= 0", &mut context).unwrap();
    assert_eq!(
        super::differentiate::domain_interior(&c_ge, "x", &x, &x_real, &mut context)
            .unwrap()
            .display(&mut context)
            .unwrap(),
        "x > 0"
    );
    let c_eq = parse_condition("x == 0", &mut context).unwrap();
    assert_eq!(
        is_truth(
            &super::differentiate::domain_interior(&c_eq, "x", &x, &x_real, &mut context).unwrap()
        ),
        Some(false)
    );
    let c_ne = parse_condition("x != 0", &mut context).unwrap();
    assert_eq!(
        is_truth(
            &super::differentiate::domain_interior(&c_ne, "x", &x, &empty, &mut context).unwrap()
        ),
        Some(true)
    );
    let c_real = parse_condition("is_real(x)", &mut context).unwrap();
    assert_eq!(
        is_truth(
            &super::differentiate::domain_interior(&c_real, "x", &x, &empty, &mut context).unwrap()
        ),
        Some(false)
    );
    assert_eq!(
        is_truth(
            &super::differentiate::domain_interior(&c_real, "x", &x, &x_real, &mut context)
                .unwrap()
        ),
        Some(true)
    );

    // piecewise stability cases
    let g_gt = parse_condition("x > 0", &mut context).unwrap();
    assert_eq!(
        super::differentiate::stability(
            &g_gt,
            (&mut Levels::default(), None),
            "x",
            &x,
            &x_real,
            &mut context
        )
        .unwrap()
        .display(&mut context)
        .unwrap(),
        "x != 0"
    );
    let g_le = parse_condition("x <= 1", &mut context).unwrap();
    assert_eq!(
        super::differentiate::stability(
            &g_le,
            (&mut Levels::default(), None),
            "x",
            &x,
            &x_real,
            &mut context
        )
        .unwrap()
        .display(&mut context)
        .unwrap(),
        "-1 + x != 0"
    );
    let g_int = parse_condition("is_integer(x)", &mut context).unwrap();
    assert_eq!(
        is_truth(
            &super::differentiate::stability(
                &g_int,
                (&mut Levels::default(), None),
                "x",
                &x,
                &x_real,
                &mut context
            )
            .unwrap()
        ),
        Some(false)
    );
    let g_indep = parse_condition("y > 0", &mut context).unwrap();
    assert_eq!(
        is_truth(
            &super::differentiate::stability(
                &g_indep,
                (&mut Levels::default(), None),
                "x",
                &x,
                &x_real,
                &mut context
            )
            .unwrap()
        ),
        Some(true)
    );
}

// An operand of an `and` or an `or` can have no truth value where the whole has one.
// The two guards of a differentiation step have a truth value there all the same.
#[test]
fn guards_of_a_step_have_a_truth_value_where_the_condition_has_one() {
    use super::differentiate::{Levels, domain_interior, stability};

    let c = &mut ctx();
    let y = Term::symbol("y", c).unwrap();
    let empty = Assumptions::new();
    let real = empty.with("y", Property::Real, true, c).unwrap();
    let undecided = "and(y != 0, -1 + y != 0, -1 + y^(-1) != 0)";
    for (scope, condition, interior, constant) in [
        // One comparison has a truth value wherever the condition has one.
        (&real, "1/y != 1", "true", "-1 + y^(-1) != 0"),
        // At `x = 0` and at `y = 0`, the first operand alone decides.
        (
            &real,
            "or(y <= 1, 1/x != 1)",
            "or(and(x != 0, x^(-1) != 1), and(y < 1, y <= 1))",
            "-1 + y != 0",
        ),
        (
            &empty,
            "or(y <= 1, 1/x < 1)",
            "and(x != 0, x^(-1) < 1, is_real(x^(-1)))",
            "false",
        ),
        (
            &real,
            "or(y <= 1, not(and(1/x != 1, x > 1)))",
            "or(and(x != 0, not(x^(-1) != 1)), and(y < 1, y <= 1), and(is_real(x), not(x > 1)))",
            "-1 + y != 0",
        ),
        (
            &real,
            "or(y <= 1, is_zero(1/x - 1))",
            "or(and(x != 0, is_zero(-1 + x^(-1))), and(y < 1, y <= 1))",
            "-1 + y != 0",
        ),
        (
            &real,
            "or(y <= 1, piecewise(x > 1, 1/x, 2) != 1)",
            "or(and(piecewise(x > 1, x^(-1), 2) != 1, defined(piecewise(x > 1, x^(-1), 2))), and(y < 1, y <= 1))",
            "-1 + y != 0",
        ),
        (
            &real,
            "or(y <= 1, x < 1)",
            "or(and(x < 1, is_real(x)), and(y < 1, y <= 1))",
            "-1 + y != 0",
        ),
        // Either operand is true on an open set, and the guard is, too.
        (
            &real,
            "or(y < 1, 1/y != 1)",
            "or(y^(-1) != 1, y < 1)",
            undecided,
        ),
        (&real, "and(y > 1, 1/y != 1)", "true", undecided),
        (&real, "not(or(y < 1, 1/y != 1))", "false", undecided),
        // A predicate with the variable has to have a truth value beside the point, too.
        (
            &real,
            "or(y <= 1, is_nonzero(1/y - 1))",
            "or(and(y != 0, is_nonzero(-1 + y^(-1))), and(y < 1, y <= 1))",
            undecided,
        ),
        // The second operand is only true where `1/x` has a real value.
        (
            &real,
            "or(1/x <= 1, and(y <= 1, 1/x < 2))",
            "or(x^(-1) <= 1, and(y < 1, x^(-1) < 2, y <= 1))",
            "-1 + y != 0",
        ),
        // It is also true where the value is not real, or where there is none.
        (
            &real,
            "or(1/x <= 1, and(y <= 1, 1/x != 3))",
            "or(and(x != 0, x^(-1) <= 1, is_real(x^(-1))), and(x^(-1) != 3, y < 1, y <= 1))",
            "-1 + y != 0",
        ),
        (
            &real,
            "or(1/x != 1, and(y <= 1, or(1/x != 2, x > 3)))",
            "or(and(x != 0, x^(-1) != 1), and(y < 1, y <= 1, or(x^(-1) != 2, x > 3)))",
            "-1 + y != 0",
        ),
        // Of operands that refute each other, only one can be true.
        (
            &real,
            "or(and(y <= 1, 1/x != 1), not(1/x != 1))",
            "or(not(x^(-1) != 1), and(x^(-1) != 1, y < 1, y <= 1))",
            "-1 + y != 0",
        ),
        (
            &real,
            "or(y <= 1, 1/x != 1, not(or(y <= 1, 1/x != 1)))",
            "or(not(or(x^(-1) != 1, y <= 1)), and(x != 0, x^(-1) != 1), and(y < 1, y <= 1))",
            "-1 + y != 0",
        ),
        (
            &real,
            "or(and(y <= 1, 1/x != 1), not(and(y <= 1, 1/x != 1)))",
            "or(and(x^(-1) != 1, y < 1, y <= 1), and(not(and(x^(-1) != 1, y <= 1)), or(not(x^(-1) != 1), not(y <= 1))))",
            "-1 + y != 0",
        ),
        (
            &real,
            "or(y <= 1, not(and(y <= 1, 1/x != 1)))",
            "or(and(y < 1, y <= 1), and(or(not(x^(-1) != 1), not(y <= 1)), or(not(y <= 1), and(x != 0, not(x^(-1) != 1)))))",
            "-1 + y != 0",
        ),
        (
            &real,
            "or(1/x <= 1, and(y <= 1, 1/x < 2), not(or(1/x <= 1, and(y <= 1, 1/x < 2))))",
            "or(x^(-1) <= 1, and(y < 1, x^(-1) < 2, y <= 1), and(not(or(x^(-1) <= 1, and(x^(-1) < 2, y <= 1))), or(not(x^(-1) < 2), not(y <= 1))))",
            "-1 + y != 0",
        ),
        (
            &real,
            "or(1/t != 3, and(y <= 1, 1/x != 1), not(or(1/t != 3, and(y <= 1, 1/x != 1))))",
            "or(and(t != 0, t^(-1) != 3), and(x^(-1) != 1, y < 1, y <= 1), and(not(or(t^(-1) != 3, and(x^(-1) != 1, y <= 1))), or(not(x^(-1) != 1), not(y <= 1))))",
            "-1 + y != 0",
        ),
        // An operand that contradicts itself is true nowhere.
        (
            &real,
            "or(y <= 1, and(1/x != 1, not(1/x != 1)))",
            "and(y < 1, y <= 1)",
            "-1 + y != 0",
        ),
        // The part that has to be true asks for the value of the operand in the other.
        (
            &real,
            "or(y <= 1, and(1/x != 1, or(1/x != 2, 1/t != 3)))",
            "or(and(x != 0, x^(-1) != 1, or(x^(-1) != 2, and(t != 0, t^(-1) != 3))), and(y < 1, y <= 1))",
            "-1 + y != 0",
        ),
        (
            &real,
            "or(y <= 1, and(1/x != 1, or(1/x < 2, y != 3)))",
            "or(and(x != 0, x^(-1) != 1, or(y != 3, x^(-1) < 2), or(y != 3, and(x != 0, x^(-1) < 2, is_real(x^(-1))))), and(y < 1, y <= 1))",
            "and(-3 + y != 0, -1 + y != 0)",
        ),
        // A negated `or` is an `and`: each of its parts has to be true.
        (
            &real,
            "or(y <= 1, not(or(1/x != 1, x > 3)))",
            "or(and(x != 0, is_real(x), not(x^(-1) != 1), not(x > 3)), and(y < 1, y <= 1))",
            "-1 + y != 0",
        ),
        // The operand on the right can have no value, too.
        (
            &real,
            "or(y <= 1, x != 1/t)",
            "or(and(t != 0, x != t^(-1)), and(y < 1, y <= 1))",
            "-1 + y != 0",
        ),
        // An `and` in an `or` is still a part of the `or`.
        (
            &real,
            "or(y <= 1, and(1/x != 1, or(t != 3, and(1/x != 2, t != 4))))",
            "or(and(x != 0, x^(-1) != 1, or(t != 3, and(t != 4, x^(-1) != 2))), and(y < 1, y <= 1))",
            "-1 + y != 0",
        ),
        // Each of many operands gives the value of `1/y`.
        (
            &real,
            "or(1/y <= 1, 1/y <= 2, 1/y <= 3, 1/y <= 4, 1/y <= 5)",
            "or(and(y^(-1) < 1, y^(-1) <= 1), and(y^(-1) < 2, y^(-1) <= 2), and(y^(-1) < 3, y^(-1) <= 3), and(y^(-1) < 4, y^(-1) <= 4), and(y^(-1) < 5, y^(-1) <= 5))",
            "and(y != 0, -5 + y^(-1) != 0, -4 + y^(-1) != 0, -3 + y^(-1) != 0, -2 + y^(-1) != 0, -1 + y^(-1) != 0)",
        ),
        (
            &real,
            "or(and(y <= 1, 1/x <= 1), and(y <= 2, 1/x <= 2), and(y <= 3, 1/x <= 3), and(y <= 4, 1/x <= 4), and(y <= 5, 1/x != 5))",
            "or(and(x != 0, y < 1, y <= 1, x^(-1) <= 1, is_real(x^(-1))), and(x != 0, y < 2, y <= 2, x^(-1) <= 2, is_real(x^(-1))), and(x != 0, y < 3, y <= 3, x^(-1) <= 3, is_real(x^(-1))), and(x != 0, y < 4, y <= 4, x^(-1) <= 4, is_real(x^(-1))), and(x^(-1) != 5, y < 5, y <= 5))",
            "and(-5 + y != 0, -4 + y != 0, -3 + y != 0, -2 + y != 0, -1 + y != 0)",
        ),
        (
            &real,
            "or(and(y <= 1, 1/x != 1), and(y <= 2, 1/x != 2), and(y <= 3, 1/x != 3), and(y <= 4, 1/x != 4), and(y <= 5, 1/t != 5))",
            "or(and(t != 0, t^(-1) != 5, y < 5, y <= 5), and(x != 0, x^(-1) != 1, y < 1, y <= 1), and(x != 0, x^(-1) != 2, y < 2, y <= 2), and(x != 0, x^(-1) != 3, y < 3, y <= 3), and(x != 0, x^(-1) != 4, y < 4, y <= 4))",
            "and(-5 + y != 0, -4 + y != 0, -3 + y != 0, -2 + y != 0, -1 + y != 0)",
        ),
        // The part of a negation can have no truth value, either.
        (
            &real,
            "or(y < 1, not(1/y != 1))",
            "y < 1",
            "and(y != 0, -1 + y != 0, -1 + y^(-1) != 0)",
        ),
        // The operand of the `and` around an `or` gives the value of `1/x`, a real one if
        // it is an order comparison, or the condition that there is one.
        (
            &real,
            "and(1/x < 3, or(y <= 1, 1/x < 2))",
            "or(x^(-1) < 2, and(y < 1, y <= 1))",
            "-1 + y != 0",
        ),
        (
            &real,
            "and(1/x != 3, or(y <= 1, 1/x < 2))",
            "or(and(x != 0, x^(-1) < 2, is_real(x^(-1))), and(y < 1, y <= 1))",
            "-1 + y != 0",
        ),
        (
            &real,
            "and(1/x != 3, or(y <= 1, 1/x != 1))",
            "or(x^(-1) != 1, and(y < 1, y <= 1))",
            "-1 + y != 0",
        ),
        (
            &real,
            "and(x != 0, or(y <= 1, 1/x != 1))",
            "or(x^(-1) != 1, and(y < 1, y <= 1))",
            "-1 + y != 0",
        ),
        (
            &real,
            "not(or(1/x >= 3, and(y > 1, 1/x != 2)))",
            "or(not(x^(-1) != 2), and(y < 1, not(y > 1)))",
            "-1 + y != 0",
        ),
        // What one operand of an `or` gives does not hold in another one.
        (
            &real,
            "or(and(1/x < 3, y <= 2), and(t > 1, or(y <= 1, 1/x < 2)))",
            "or(and(x != 0, y < 2, x^(-1) < 3, y <= 2, is_real(x^(-1))), and(t > 1, is_real(t), or(y <= 1, and(x != 0, x^(-1) < 2, is_real(x^(-1)))), or(and(x != 0, x^(-1) < 2, is_real(x^(-1))), and(y < 1, y <= 1))))",
            "and(-2 + y != 0, -1 + y != 0)",
        ),
    ] {
        let parsed = parse_condition(condition, c).unwrap();
        let guard = domain_interior(&parsed, "y", &y, scope, c).unwrap();
        assert_eq!(guard.display(c).unwrap(), interior, "{condition}");
        let guard = stability(&parsed, (&mut Levels::default(), None), "y", &y, scope, c).unwrap();
        assert_eq!(guard.display(c).unwrap(), constant, "{condition}");
    }
}

// A step does not write again what its own guards already ask for.
#[test]
fn a_step_uses_what_holds_around_a_piecewise() {
    let c = &mut ctx();
    let empty = Assumptions::new();
    let y_real = empty.with("y", Property::Real, true, c).unwrap();
    let x_real = empty.with("x", Property::Real, true, c).unwrap();
    for (scope, input, order, term, condition) in [
        (
            &empty,
            "piecewise(x > 1, piecewise(x > 1, y, 5), 2)",
            1,
            "piecewise(x > 1, 1, 0)",
            "or(x > 1, not(x > 1))",
        ),
        (
            &empty,
            "piecewise(x > 1, piecewise(or(x > 1, t > 1), y, 5), 2)",
            1,
            "piecewise(x > 1, 1, 0)",
            "or(x > 1, not(x > 1))",
        ),
        (
            &empty,
            "piecewise(x > 1, y, piecewise(x > 1, 5, y^2))",
            1,
            "piecewise(x > 1, 1, 2*y)",
            "or(x > 1, not(x > 1))",
        ),
        (
            &y_real,
            "piecewise(y > 1, piecewise(y > 1, y, 5), 2)",
            1,
            "piecewise(-1 + y != 0, piecewise(y > 1, 1, 0), derivative(piecewise(y > 1, piecewise(y > 1, y, 5), 2), y, 1))",
            "or(-1 + y != 0, and(defined(derivative(piecewise(y > 1, piecewise(y > 1, y, 5), 2), y, 1)), not(-1 + y != 0)))",
        ),
        // Only one of the two operands is known.
        (
            &empty,
            "piecewise(x > 1, piecewise(and(x > 1, t > 1), y, 5), 2)",
            1,
            "piecewise(x > 1, piecewise(and(t > 1, x > 1), 1, 0), 0)",
            "or(not(x > 1), and(x > 1, or(not(and(t > 1, x > 1)), and(t > 1, x > 1))))",
        ),
        // At `y = 3` the branch has no derivative, which nothing around it says.
        (
            &y_real,
            "piecewise(y > 1, abs(y - 3), 2)",
            1,
            "piecewise(-1 + y != 0, piecewise(y > 1, piecewise(-3 + y > 0, 1, piecewise(-3 + y < 0, -1, derivative(abs(-3 + y), y, 1))), 0), derivative(piecewise(y > 1, abs(-3 + y), 2), y, 1))",
            "or(and(-1 + y != 0, or(not(y > 1), and(y > 1, or(-3 + y > 0, and(not(-3 + y > 0), or(-3 + y < 0, and(defined(derivative(abs(-3 + y), y, 1)), not(-3 + y < 0)))))))), and(defined(derivative(piecewise(y > 1, abs(-3 + y), 2), y, 1)), not(-1 + y != 0)))",
        ),
        (
            &y_real,
            "piecewise(y > 1, 2, piecewise(y > 1, 5, y))",
            1,
            "piecewise(-1 + y != 0, piecewise(y > 1, 0, 1), derivative(piecewise(y > 1, 2, piecewise(y > 1, 5, y)), y, 1))",
            "or(-1 + y != 0, and(defined(derivative(piecewise(y > 1, 2, piecewise(y > 1, 5, y)), y, 1)), not(-1 + y != 0)))",
        ),
        // The guards of the first derivative hold around the second one.
        (
            &y_real,
            "piecewise(or(x > 1, 1/(y - 1) != 1), y, 5)",
            2,
            "piecewise(or((-1 + y)^(-1) != 1, x > 1), 0, derivative(piecewise(or((-1 + y)^(-1) != 1, x > 1), 1, derivative(piecewise(or((-1 + y)^(-1) != 1, x > 1), y, 5), y, 1)), y, 1))",
            "and(or((-1 + y)^(-1) != 1, x > 1, not(or((-1 + y)^(-1) != 1, x > 1))), or((-1 + y)^(-1) != 1, x > 1, and(defined(derivative(piecewise(or((-1 + y)^(-1) != 1, x > 1), 1, derivative(piecewise(or((-1 + y)^(-1) != 1, x > 1), y, 5), y, 1)), y, 1)), not(or((-1 + y)^(-1) != 1, x > 1)))), or((-1 + y)^(-1) != 1, x > 1, and(defined(derivative(piecewise(or((-1 + y)^(-1) != 1, x > 1), y, 5), y, 1)), not(or((-1 + y)^(-1) != 1, x > 1)))))",
        ),
        // At `y = 0` the guard is known, too, and the derivative is 0. `abs(y)` has none
        // there, so that only the formal derivative of the whole says so.
        (
            &x_real,
            "piecewise(or(-x < 2, 1/(y^2) != 0), y^2*abs(y), -1)",
            1,
            "piecewise(y != 0, 2*y*abs(y) + y^2*derivative(abs(y), y, 1), derivative(piecewise(or(y^(-2) != 0, -x < 2), y^2*abs(y), -1), y, 1))",
            "and(or(y != 0, -x < 2), or(and(y != 0, defined(derivative(abs(y), y, 1))), and(defined(derivative(piecewise(or(y^(-2) != 0, -x < 2), y^2*abs(y), -1), y, 1)), not(y != 0))))",
        ),
    ] {
        let value = FunctionValue::parse(input, scope.clone(), c).unwrap();
        let value = value.differentiate("y", order, c).unwrap();
        assert_eq!(value.term().display(c).unwrap(), term, "{input}");
        assert_eq!(value.condition().display(c).unwrap(), condition, "{input}");
    }
}

// Without `y: real` the guard `y > 0` can switch anywhere, so only the part with `x <= 0`
// has a derivative that is written out. The formal derivative of the whole term stands
// for that part, too: each further step would write both of them again.
#[test]
fn a_step_keeps_the_formal_derivative_of_a_whole_term() {
    let c = &mut ctx();
    for (input, order, term, condition) in [
        (
            "piecewise(and(x > 0, y > 0), x*y, 0)",
            2,
            "derivative(piecewise(and(x > 0, y > 0), x*y, 0), y, 2)",
            "and(defined(derivative(piecewise(and(x > 0, y > 0), x*y, 0), y, 1)), defined(derivative(piecewise(and(x > 0, y > 0), x*y, 0), y, 2)), or(not(and(x > 0, y > 0)), and(x > 0, y > 0)))",
        ),
        // Only of the whole term: the sum or the product around an inner one is written out.
        (
            "2*piecewise(and(x > 0, y > 0), x*y, 0)",
            1,
            "piecewise(and(is_real(x), not(x > 0), not(and(x > 0, y > 0))), 0, derivative(2*piecewise(and(x > 0, y > 0), x*y, 0), y, 1))",
            "and(or(not(and(x > 0, y > 0)), and(x > 0, y > 0)), or(and(is_real(x), not(x > 0), not(and(x > 0, y > 0))), and(defined(derivative(2*piecewise(and(x > 0, y > 0), x*y, 0), y, 1)), not(and(is_real(x), not(x > 0), not(and(x > 0, y > 0)))))))",
        ),
        // Nothing is left out where the condition of the value decides the guard.
        (
            "piecewise(x > 0, piecewise(or(x > 0, y > 1), y, 5), undefined)",
            1,
            "1",
            "x > 0",
        ),
        // The guard can only switch at `y = 2`.
        (
            "piecewise(or(x > 1, y != 2), y, 5)",
            1,
            "piecewise(or(y != 2, x > 1), 1, derivative(piecewise(or(y != 2, x > 1), y, 5), y, 1))",
            "and(or(y != 2, x > 1, not(or(y != 2, x > 1))), or(y != 2, x > 1, and(defined(derivative(piecewise(or(y != 2, x > 1), y, 5), y, 1)), not(or(y != 2, x > 1)))))",
        ),
    ] {
        let value = FunctionValue::parse(input, Assumptions::new(), c).unwrap();
        let value = value.differentiate("y", order, c).unwrap();
        assert_eq!(value.term().display(c).unwrap(), term, "{input}");
        assert_eq!(value.condition().display(c).unwrap(), condition, "{input}");
    }
}

// `asin(y)` has a value at `y = 1` and none to the right of it. That it has one says
// nothing about the values of a guard beside the point, where the input jumps.
#[test]
fn the_end_of_a_domain_selects_no_branch() {
    let c = &mut ctx();
    let y_real = Assumptions::new()
        .with("y", Property::Real, true, c)
        .unwrap();
    for (input, inner) in [
        (
            "piecewise(and(x > 0, asin(y) < 1/2), 3, piecewise(y <= 1, y, 5*y))",
            "piecewise(-1 + y != 0, piecewise(y <= 1, 1, 5), derivative(piecewise(y <= 1, y, 5*y), y, 1))",
        ),
        (
            "piecewise(or(x > 0, asin(y) < 1/2), piecewise(y >= -1, y, 5*y), 3)",
            "piecewise(1 + y != 0, piecewise(y >= -1, 1, 5), derivative(piecewise(y >= -1, y, 5*y), y, 1))",
        ),
        (
            "piecewise(or(y > 0, acos(y) < 1/2), piecewise(y <= 1, 1, 2), 3)",
            "piecewise(-1 + y != 0, 0, derivative(piecewise(y <= 1, 1, 2), y, 1))",
        ),
    ] {
        let value = FunctionValue::parse(input, y_real.clone(), c).unwrap();
        let value = value.differentiate("y", 1, c).unwrap();
        let text = value.term().display(c).unwrap();
        assert!(text.contains(inner), "{text}");
    }
}

#[test]
fn a_step_leaves_out_an_or_that_another_one_makes_true() {
    let c = &mut ctx();
    for (input, order, guard) in [
        // The guard of the first order, and nothing of the condition of its branches.
        (
            "piecewise(and(x != 1, y != 2), 1, 0)",
            2,
            "and(-2 + y != 0, or(and(x != 1, y != 2), and(not(x != 1), not(and(x != 1, y != 2)))))",
        ),
        // `not(y == 2)` and the negation of the whole `or` make each other true: only an
        // `or` is left out for another part, so that one of them stays.
        (
            "x + piecewise(or(y == 2, and(y == 2, y^2 >= -1)), 1/y, 3)",
            1,
            "and(not(y == 2), not(or(y == 2, and(y == 2, y^2 >= -1))))",
        ),
    ] {
        let value = FunctionValue::parse(input, Assumptions::new(), c).unwrap();
        let value = value.differentiate("y", order, c).unwrap();
        let text = value.term().display(c).unwrap();
        let start = format!("piecewise({guard}, 0, derivative(");
        assert!(text.starts_with(&start), "{text}");
    }
}

#[test]
fn jet_order_propagation_for_inverse_multiply_and_composition() {
    use std::collections::BTreeMap;

    use super::series::{EXACT, Jet, JetEnv, JetOutcome, exp_jet, sin_cos_jets};

    let mut context = ctx();
    let empty = Assumptions::new();
    let mut env = JetEnv::new(&empty);
    let one = Term::number(Rational::from(1_i64), &mut context).unwrap();
    let a_sym = Term::symbol("a", &mut context).unwrap();

    // 1. `Jet::inverse` order propagation: M - 2*v.
    // g = t^2 + O(t^6) => 1/g = t^(-2) + O(t^2) (order = 6 - 2*2 = 2).
    let g = Jet {
        terms: BTreeMap::from([(2, one.clone())]),
        order: 6,
    };
    let JetOutcome::Ready(inv_g) = g.inverse(10, &mut env, &mut context).unwrap() else {
        panic!("expected Ready for inverse of t^2 + O(t^6)");
    };
    assert_eq!(inv_g.order, 2);
    assert_eq!(inv_g.terms.len(), 1);
    assert!(
        inv_g
            .terms
            .get(&-2)
            .unwrap()
            .equals(&one, &mut context)
            .unwrap()
    );

    // 0 + O(t^4) => NeedMoreOrder; exact 0 => Unevaluated; hidden-zero a + t => Unevaluated.
    let zero_trunc = Jet {
        terms: BTreeMap::new(),
        order: 4,
    };
    assert!(matches!(
        zero_trunc.inverse(10, &mut env, &mut context).unwrap(),
        JetOutcome::NeedMoreOrder
    ));
    let zero_exact = Jet {
        terms: BTreeMap::new(),
        order: EXACT,
    };
    assert!(matches!(
        zero_exact.inverse(10, &mut env, &mut context).unwrap(),
        JetOutcome::Unevaluated
    ));
    let hidden_zero = Jet {
        terms: BTreeMap::from([(0, a_sym), (1, one.clone())]),
        order: 4,
    };
    assert!(matches!(
        hidden_zero.inverse(10, &mut env, &mut context).unwrap(),
        JetOutcome::Unevaluated
    ));

    // 2. `Jet::multiply` order propagation: min(a.order + vb, b.order + va).
    // a = t^(-1) + O(t^3), b = t^2 + O(t^5) => order = min(3 + 2, 5 + (-1)) = 4.
    let a = Jet {
        terms: BTreeMap::from([(-1, one.clone())]),
        order: 3,
    };
    let b = Jet {
        terms: BTreeMap::from([(2, one.clone())]),
        order: 5,
    };
    let prod = a.multiply(&b, 10, &mut env, &mut context).unwrap();
    assert_eq!(prod.order, 4);
    assert_eq!(prod.terms.len(), 1);
    assert!(
        prod.terms
            .get(&1)
            .unwrap()
            .equals(&one, &mut context)
            .unwrap()
    );

    // 3. Composition on truncated `u = t^2 + O(t^4)` must stop at order 4
    // without fabricating a `t^4` term.
    let u = Jet {
        terms: BTreeMap::from([(2, one.clone())]),
        order: 4,
    };
    let exp_u = exp_jet(&u, 10, &mut env, &mut context).unwrap();
    assert_eq!(exp_u.order, 4);
    assert!(
        exp_u
            .terms
            .get(&0)
            .unwrap()
            .equals(&one, &mut context)
            .unwrap()
    );
    assert!(
        exp_u
            .terms
            .get(&2)
            .unwrap()
            .equals(&one, &mut context)
            .unwrap()
    );
    assert!(!exp_u.terms.contains_key(&4));

    let (sin_u, cos_u) = sin_cos_jets(&u, 10, &mut env, &mut context).unwrap();
    assert_eq!(sin_u.order, 4);
    assert_eq!(cos_u.order, 4);
    assert!(
        sin_u
            .terms
            .get(&2)
            .unwrap()
            .equals(&one, &mut context)
            .unwrap()
    );
    assert!(!sin_u.terms.contains_key(&4));
    assert!(
        cos_u
            .terms
            .get(&0)
            .unwrap()
            .equals(&one, &mut context)
            .unwrap()
    );
    assert!(!cos_u.terms.contains_key(&4));
}

#[test]
fn series_reads_all_eleven_expansion_slots_and_tangent_pole_slot() {
    use crate::assumptions::Property;

    let mut context = ctx();
    let empty = Assumptions::new();
    let x_real = empty.with("x", Property::Real, true, &mut context).unwrap();

    type SeriesCase<'a> = (&'a Assumptions, &'a str, &'a str, u64, &'a [(i64, &'a str)]);
    let cases: [SeriesCase<'_>; 13] = [
        (&empty, "sin(x)", "0", 4, &[(1, "1"), (3, "-1/6")]),
        (&empty, "cos(x)", "0", 4, &[(0, "1"), (2, "-1/2")]),
        (&empty, "tan(x)", "0", 4, &[(1, "1"), (3, "1/3")]),
        (
            &empty,
            "tan(x)",
            "pi/2",
            4,
            &[(-1, "-1"), (1, "1/3"), (3, "1/45")],
        ),
        (
            &x_real,
            "asin(x)",
            "0",
            6,
            &[(1, "1"), (3, "1/6"), (5, "3/40")],
        ),
        (
            &x_real,
            "acos(x)",
            "0",
            6,
            &[(0, "1/2*pi"), (1, "-1"), (3, "-1/6"), (5, "-3/40")],
        ),
        (
            &x_real,
            "atan(x)",
            "0",
            6,
            &[(1, "1"), (3, "-1/3"), (5, "1/5")],
        ),
        (
            &empty,
            "exp(x)",
            "0",
            4,
            &[(0, "1"), (1, "1"), (2, "1/2"), (3, "1/6")],
        ),
        (
            &empty,
            "log(x)",
            "1",
            4,
            &[(1, "1"), (2, "-1/2"), (3, "1/3")],
        ),
        (
            &empty,
            "sqrt(x)",
            "4",
            3,
            &[(0, "2"), (1, "1/4"), (2, "-1/64")],
        ),
        (
            &empty,
            "rootn(x, 3)",
            "8",
            3,
            &[(0, "2"), (1, "1/12"), (2, "-1/288")],
        ),
        (&x_real, "abs(x)", "1", 3, &[(0, "1"), (1, "1")]),
        (&x_real, "abs(x)", "-2", 3, &[(0, "2"), (1, "-1")]),
    ];

    super::reset_series_counters();
    super::reset_refine_counters();
    for (idx, (scope, expr_src, center_src, order, want)) in cases.iter().enumerate() {
        let fv = FunctionValue::parse(expr_src, (*scope).clone(), &mut context).unwrap();
        let center = parse(center_src, &mut context).unwrap();
        let s = fv.series("x", &center, *order, &mut context).unwrap();
        assert!(s.is_evaluated(), "expected evaluated at idx={idx}");
        let coeffs = s.coefficients().unwrap();
        assert_eq!(
            coeffs.len(),
            want.len(),
            "coeff count mismatch at idx={idx}: got {}",
            s.display(&mut context).unwrap()
        );
        for ((got_k, got_t), (want_k, want_src)) in coeffs.iter().zip(want.iter()) {
            assert_eq!(got_k, want_k, "exponent mismatch at idx={idx}");
            let want_t = parse(want_src, &mut context).unwrap();
            assert!(
                got_t.equals(&want_t, &mut context).unwrap(),
                "coeff mismatch at idx={idx} k={got_k}: got {}",
                got_t.display(&mut context).unwrap()
            );
        }
    }

    let exp_counts = super::series_registry_expansion_counts();
    for (slot, &hits) in exp_counts.iter().enumerate() {
        assert!(
            hits >= 1,
            "expected at least one expansion slot read for slot={slot}, counts={exp_counts:?}"
        );
    }
    let pole_counts = super::series_registry_pole_counts();
    assert!(
        pole_counts[2] >= 1,
        "expected tan pole_expansion hit, counts={pole_counts:?}"
    );
    for (slot, &hits) in pole_counts.iter().enumerate() {
        if slot != 2 {
            assert_eq!(
                hits, 0,
                "unexpected pole_expansion hit for slot={slot}, counts={pole_counts:?}"
            );
        }
    }
    // Series expansion must never invoke `FunctionValue::refine`.
    assert_eq!(super::refine_registry_items_count(), 0);
    assert_eq!(super::refine_registry_identity_count(), 0);
    assert_eq!(super::refine_assumptions_query_count(), 0);
}

#[test]
fn series_handles_nonzero_centers_cuts_hidden_zeros_and_display() {
    use crate::assumptions::Property;
    use crate::context::StorageCost;
    use crate::{LimitField, LimitId};

    let mut context = ctx();
    let empty = Assumptions::new();
    let x_real = empty.with("x", Property::Real, true, &mut context).unwrap();
    let x_zero = empty.with("x", Property::Zero, true, &mut context).unwrap();
    let a_pos = empty
        .with("a", Property::Positive, true, &mut context)
        .unwrap();

    // Non-zero center for asin(x) at 1/2: clean cancellation of sqrt(3) witnesses.
    let fv_asin = FunctionValue::parse("asin(x)", x_real.clone(), &mut context).unwrap();
    let half = parse("1/2", &mut context).unwrap();
    let s_asin = fv_asin.series("x", &half, 3, &mut context).unwrap();
    assert!(s_asin.is_evaluated());
    let coeffs = s_asin.coefficients().unwrap();
    assert_eq!(coeffs.len(), 3);
    assert_eq!(coeffs[0].0, 0);
    assert!(
        coeffs[0]
            .1
            .equals(&parse("asin(1/2)", &mut context).unwrap(), &mut context)
            .unwrap()
    );
    assert_eq!(coeffs[1].0, 1);
    assert!(
        coeffs[1]
            .1
            .equals(
                &parse("sqrt(3/4)^(-1)", &mut context).unwrap(),
                &mut context
            )
            .unwrap()
    );
    assert_eq!(coeffs[2].0, 2);
    assert!(
        coeffs[2]
            .1
            .equals(
                &parse("1/3*sqrt(3/4)^(-1)", &mut context).unwrap(),
                &mut context
            )
            .unwrap()
    );

    // Off-cut complex center `i` succeeds for both `log(x)` and `sqrt(x)`.
    let imag = parse("i", &mut context).unwrap();
    let fv_log = FunctionValue::parse("log(x)", empty.clone(), &mut context).unwrap();
    let s_log_i = fv_log.series("x", &imag, 3, &mut context).unwrap();
    assert!(s_log_i.is_evaluated());
    assert_eq!(
        s_log_i.display(&mut context).unwrap(),
        "series(x, center: i, order: 3; coefficients: [0: log(i), 1: -i, 2: 1/2]; O((x-(i))^3))"
    );
    let fv_sqrt = FunctionValue::parse("sqrt(x)", empty.clone(), &mut context).unwrap();
    let s_sqrt_i = fv_sqrt.series("x", &imag, 2, &mut context).unwrap();
    assert!(s_sqrt_i.is_evaluated());
    assert_eq!(s_sqrt_i.coefficients().unwrap()[0].0, 0);

    // Branch cuts, branch points, cusps, missing real-path, hidden zeros,
    // essential singularities, and formal calls return unevaluated expansions.
    let uneval_cases: [(&Assumptions, &str, &str); 11] = [
        (&empty, "log(x)", "0"),
        (&empty, "log(x)", "-1"),
        (&empty, "sqrt(x)", "0"),
        (&empty, "rootn(x, 3)", "-1"),
        (&x_real, "abs(x)", "0"),
        (&empty, "abs(x)", "1"),
        (&x_real, "asin(x)", "1"),
        (&empty, "asin(x)", "0"),
        (&empty, "tan(x)", "1"),
        (&empty, "exp(1/x)", "0"),
        (&x_real, "piecewise(x > 0, x, -x)", "0"),
    ];
    for (idx, (scope, expr_src, center_src)) in uneval_cases.iter().enumerate() {
        let fv = FunctionValue::parse(expr_src, (*scope).clone(), &mut context).unwrap();
        let center = parse(center_src, &mut context).unwrap();
        let s = fv.series("x", &center, 3, &mut context).unwrap();
        assert!(
            !s.is_evaluated(),
            "expected unevaluated at idx={idx}, got {}",
            s.display(&mut context).unwrap()
        );
        assert!(s.coefficients().is_none());
        let expected_text = format!("series(x, center: {center_src}, order: 3; unevaluated)");
        assert_eq!(s.display(&mut context).unwrap(), expected_text);
    }

    // Order 0 at pole vs regular point, and precision lifting across a triple pole.
    let zero = parse("0", &mut context).unwrap();
    let fv_inv = FunctionValue::parse("1/x", empty.clone(), &mut context).unwrap();
    let s_inv0 = fv_inv.series("x", &zero, 0, &mut context).unwrap();
    assert_eq!(
        s_inv0.display(&mut context).unwrap(),
        "series(x, center: 0, order: 0; coefficients: [-1: 1]; O((x-(0))^0))"
    );
    let fv_sin = FunctionValue::parse("sin(x)", empty.clone(), &mut context).unwrap();
    let s_sin0 = fv_sin.series("x", &zero, 0, &mut context).unwrap();
    assert_eq!(
        s_sin0.display(&mut context).unwrap(),
        "series(x, center: 0, order: 0; coefficients: []; O((x-(0))^0))"
    );
    let fv_triple = FunctionValue::parse("1/(x^2 * sin(x))", empty.clone(), &mut context).unwrap();
    let s_triple = fv_triple.series("x", &zero, 2, &mut context).unwrap();
    assert!(s_triple.is_evaluated());
    assert_eq!(
        s_triple.display(&mut context).unwrap(),
        "series(x, center: 0, order: 2; coefficients: [-3: 1, -1: 1/6, 1: 7/360]; O((x-(0))^2))"
    );

    // FEX-R09 separation: constant `sqrt(a^2)` under `a: positive` is NOT refined to `a`.
    let fv_const = FunctionValue::parse("sqrt(a^2)", a_pos, &mut context).unwrap();
    let s_const = fv_const.series("x", &zero, 2, &mut context).unwrap();
    assert!(s_const.is_evaluated());
    assert_eq!(
        s_const.coefficients().unwrap()[0]
            .1
            .display(&mut context)
            .unwrap(),
        "sqrt(a^2)"
    );

    // Accessors, `equals`, `StorageCost`, and exact `output_used` byte accounting.
    let s_dup = fv_sin.series("x", &zero, 4, &mut context).unwrap();
    let s_dup2 = fv_sin.series("x", &zero, 4, &mut context).unwrap();
    assert_eq!(s_dup.variable(), "x");
    assert_eq!(s_dup.order(), 4);
    assert!(s_dup.center().equals(&zero, &mut context).unwrap());
    assert!(s_dup.source().equals(&fv_sin, &mut context).unwrap());
    assert!(s_dup.equals(&s_dup2, &mut context).unwrap());
    assert!(!s_dup.equals(&s_sin0, &mut context).unwrap());
    assert!(s_dup.storage().nodes > 0 && s_dup.storage().bytes > 0);

    let out_before = context.output_used();
    let text = s_dup.display(&mut context).unwrap();
    assert_eq!(
        context.output_used() - out_before,
        text.len() as u64,
        "display output accounting must match exact string length"
    );
    let mut tight_out = Context::new(
        Limits::new().with_max_output_bytes((text.len() - 1) as u64),
        CancelFlag::new(),
    );
    let err_out = s_dup.display(&mut tight_out).unwrap_err();
    assert_eq!(err_out.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        err_out.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::OutputBytes)
    );

    // Input validation errors.
    let err_bad_var = fv_sin.series("1x", &zero, 2, &mut context).unwrap_err();
    assert_eq!(err_bad_var.kind(), ErrorKind::Fault(FaultKind::Syntax));
    let err_res_var = fv_sin.series("pi", &zero, 2, &mut context).unwrap_err();
    assert_eq!(err_res_var.kind(), ErrorKind::Fault(FaultKind::Unsupported));
    let cond = parse_condition("x > 0", &mut context).unwrap();
    let err_cond_center = fv_sin.series("x", &cond, 2, &mut context).unwrap_err();
    assert_eq!(err_cond_center.kind(), ErrorKind::Fault(FaultKind::Syntax));
    let sym_c = parse("y + 1", &mut context).unwrap();
    let err_sym_center = fv_sin.series("x", &sym_c, 2, &mut context).unwrap_err();
    assert_eq!(
        err_sym_center.kind(),
        ErrorKind::Fault(FaultKind::UnknownSymbol)
    );
    let fv_false_dom = FunctionValue::parse("log(x)", x_zero, &mut context).unwrap();
    let err_dom = fv_false_dom
        .series("x", &zero, 2, &mut context)
        .unwrap_err();
    assert_eq!(err_dom.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
    let mut tight_exp = Context::new(Limits::new().with_max_exponent(3), CancelFlag::new());
    let err_ord = fv_sin.series("x", &zero, 4, &mut tight_exp).unwrap_err();
    assert_eq!(err_ord.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        err_ord.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::Exponent)
    );
}

#[test]
fn a_series_coefficient_is_the_stored_term_or_zero_below_the_order() {
    let mut context = ctx();
    let context = &mut context;
    let zero = parse("0", context).unwrap();
    let scope = crate::syntax::parse_scope("x: real, y: nonzero", context).unwrap();
    let source = FunctionValue::parse("1/(x^2*sin(x)) + 0/y", scope.clone(), context).unwrap();
    let series = source.series("x", &zero, 2, context).unwrap();
    let powers: Vec<i64> = series
        .coefficients()
        .unwrap()
        .iter()
        .map(|(power, _)| *power)
        .collect();
    assert_eq!(powers, [-3, -1, 1]);
    for (power, expected) in [
        (i64::MIN, "0"),
        (-4, "0"),
        (-3, "1"),
        (-2, "0"),
        (-1, "1/6"),
        (0, "0"),
        (1, "7/360"),
    ] {
        let before = context.work_used();
        let value = series.coefficient(power, context).unwrap();
        // The search, the 3 coefficients that are read, the zero that is built when
        // no term is there, the copy of the scope with its 3 nodes and 12 bytes,
        // and the value.
        let built = u64::from(expected == "0");
        let work = context.work_used() - before;
        assert_eq!(work, 2 + 3 + built + 3 + 12, "{power}");
        assert_eq!(value.term().display(context).unwrap(), expected);
        let condition = series.condition();
        assert!(value.condition().equals(condition, context).unwrap());
        assert_eq!(value.assumptions(), &scope);
    }
    let unevaluated = FunctionValue::parse("log(x)", Assumptions::new(), context)
        .unwrap()
        .series("x", &zero, 2, context)
        .unwrap();
    // The order is compared first.
    let mut messages = Vec::new();
    for (series, power) in [
        (&series, 2),
        (&series, i64::MAX),
        (&unevaluated, 2),
        (&unevaluated, 1),
        (&unevaluated, -1),
    ] {
        let error = series.coefficient(power, context).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::Unsupported));
        assert_eq!((error.span(), error.frames().len()), (None, 0));
        messages.push(error.message().to_owned());
    }
    assert_eq!(messages[0], messages[1]);
    assert_eq!(messages[0], messages[2]);
    assert_eq!(messages[3], messages[4]);
    assert_ne!(messages[0], messages[3]);
}

#[test]
fn function_substitute_converts_all_26_constructible_masks_and_skips_refine() {
    use crate::assumptions::Property;
    use std::collections::BTreeSet;

    let mut context = ctx();
    // Collect all 26 constructible non-trivial assumption masks via `with`.
    let mut masks: BTreeSet<u8> = BTreeSet::new();
    let mut frontier: Vec<Assumptions> = vec![Assumptions::new()];
    while let Some(scope) = frontier.pop() {
        for prop in Property::ALL {
            for holds in [true, false] {
                if let Ok(next) = scope.with("x", prop, holds, &mut context) {
                    let m = next.symbol_mask("x");
                    if m != 63 && masks.insert(m) {
                        frontier.push(next);
                    }
                }
            }
        }
    }
    assert_eq!(masks.len(), 26);

    let repl = FunctionValue::parse("y + 1", Assumptions::new(), &mut context).unwrap();
    for mask in masks {
        let basis = Assumptions::mask_basis(mask).unwrap();
        let mut scope = Assumptions::new();
        for &(prop, holds) in basis {
            scope = scope.with("x", prop, holds, &mut context).unwrap();
        }
        let fv = FunctionValue::parse("sqrt(x^2)", scope, &mut context).unwrap();
        super::reset_refine_counters();
        let out = fv
            .substitute(&[(String::from("x"), repl.clone())], &mut context)
            .unwrap();
        // `FEX-R09`: substitution must never invoke `FunctionValue::refine`.
        assert_eq!(super::refine_registry_items_count(), 0);
        assert_eq!(super::refine_registry_identity_count(), 0);
        assert_eq!(super::refine_assumptions_query_count(), 0);
        assert_eq!(out.display(&mut context).unwrap(), "sqrt((1 + y)^2)");
        assert!(out.assumptions().is_empty());

        // Every basis literal must appear in the resulting condition.
        let cond_text = out.condition().display(&mut context).unwrap();
        for &(prop, holds) in basis {
            let expected_atom = if holds {
                format!("is_{}(1 + y)", prop)
            } else {
                format!("not(is_{}(1 + y))", prop)
            };
            assert!(
                cond_text.contains(&expected_atom),
                "mask={mask} missing {expected_atom} in {cond_text}"
            );
        }
    }
}

#[test]
fn substitution_preserves_nonzero_sentinel_retained_storage_on_error_and_cancel() {
    use crate::assumptions::Property;
    use crate::context::{CancelProbe, MonotonicClock, Storage};
    use std::sync::Arc;
    use std::sync::atomic::{AtomicU64, Ordering};

    #[derive(Clone)]
    struct CancelAt {
        target: u64,
        count: Arc<AtomicU64>,
    }
    impl CancelProbe for CancelAt {
        fn is_cancelled(&mut self) -> bool {
            let next = self.count.fetch_add(1, Ordering::SeqCst) + 1;
            next >= self.target
        }

        fn fork(&self) -> Box<dyn CancelProbe> {
            Box::new(self.clone())
        }
    }

    let mut base_ctx = ctx();
    let sentinel_storage = Storage::new(7, 123);
    let pos_x = Assumptions::new()
        .with("x", Property::Positive, true, &mut base_ctx)
        .unwrap();
    let fv = FunctionValue::parse("sqrt(x^2) + log(y)", pos_x, &mut base_ctx).unwrap();
    let repl_x = FunctionValue::parse("a + 1", Assumptions::new(), &mut base_ctx).unwrap();
    let repl_bad = FunctionValue::parse("-3", Assumptions::new(), &mut base_ctx).unwrap();

    // Error rollback (`OutsideDomain`) leaves sentinel retained storage untouched.
    let mut err_ctx = ctx();
    let token = err_ctx.reserve(sentinel_storage).unwrap();
    let before = err_ctx.retained();
    assert_eq!(before, sentinel_storage);
    let err = fv
        .substitute(&[(String::from("x"), repl_bad)], &mut err_ctx)
        .unwrap_err();
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
    assert_eq!(err_ctx.retained(), before);
    err_ctx.release(token);
    assert_eq!(err_ctx.retained(), Storage::ZERO);

    // Cancellation rollback at multiple probe points preserves sentinel retained storage.
    let mut probe_ctx = ctx();
    let _ = fv
        .substitute(&[(String::from("x"), repl_x.clone())], &mut probe_ctx)
        .unwrap();
    let work_needed = probe_ctx.work_used();
    assert!(work_needed > 2);
    for step in [1_u64, work_needed / 2, work_needed] {
        let mut cancel_ctx = Context::with_observers(
            Limits::new(),
            Box::new(MonotonicClock::new()),
            Box::new(CancelAt {
                target: step,
                count: Arc::new(AtomicU64::new(0)),
            }),
        );
        let tok = cancel_ctx.reserve(sentinel_storage).unwrap();
        let before_ret = cancel_ctx.retained();
        let res = fv.substitute(&[(String::from("x"), repl_x.clone())], &mut cancel_ctx);
        if let Err(e) = res {
            assert_eq!(e.kind(), ErrorKind::Cancelled);
        }
        assert_eq!(cancel_ctx.retained(), before_ret);
        cancel_ctx.release(tok);
    }
}
