//! Integration tests for `kalyx::functions`: function-value construction,
//! registry-driven domain accumulation, lazy and strict `piecewise` branch
//! evaluation, strong Kleene connectives, formal `derivative`/`substitute`/
//! `defined` scoping, negative-exponent witness removal, bounded display,
//! structural equality, resource limits, cancellation, rollback, and deep
//! iterative traversal on a 2 MiB stack.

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

use std::collections::BTreeMap;
use std::panic::catch_unwind;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering as AtomicOrdering};

use kalyx::assumptions::{Assumptions, Property};
use kalyx::command::{Answer, serialize};
use kalyx::context::{CancelFlag, CancelProbe, Clock, Storage, StorageCost};
use kalyx::functions::{
    FunctionValue, SeriesExpansion, remove_negative_exponents, substitute_term,
};
use kalyx::number::{Integer, Rational};
use kalyx::syntax::{parse, parse_condition, parse_scope};
use kalyx::term::{CallClass, CondShape, Term, TermKind};
use kalyx::{
    Context, Error, ErrorKind, Evidence, FaultKind, LimitField, LimitId, LimitScope, Limits,
    Request, Settled, Span, Truth, execute,
};
use support::Sequence;

// ---------------------------------------------------------------------------
// Helpers

fn context(limits: Limits) -> Context {
    Context::new(limits, CancelFlag::new())
}

fn default_context() -> Context {
    context(Limits::new())
}

fn span(start: usize, end: usize) -> Option<Span> {
    Some(Span::new(start, end).unwrap())
}

fn parse_fv(source: &str, scope: Assumptions, ctx: &mut Context) -> FunctionValue {
    FunctionValue::parse(source, scope, ctx)
        .unwrap_or_else(|err| panic!("expected `{source}` to parse as a function value, got {err}"))
}

fn assert_term_eq(actual: &Term, expected_src: &str, ctx: &mut Context) {
    let expected = parse(expected_src, ctx)
        .unwrap_or_else(|err| panic!("failed to parse expected term `{expected_src}`: {err}"));
    assert!(
        actual.equals(&expected, ctx).unwrap(),
        "term mismatch: actual `{}` != expected `{}`",
        actual.display(ctx).unwrap(),
        expected.display(ctx).unwrap()
    );
}

fn assert_cond_eq(actual: &Term, expected_src: &str, ctx: &mut Context) {
    let expected = parse_condition(expected_src, ctx)
        .unwrap_or_else(|err| panic!("failed to parse expected condition `{expected_src}`: {err}"));
    assert!(
        actual.equals(&expected, ctx).unwrap(),
        "condition mismatch: actual `{}` != expected `{}`",
        actual.display(ctx).unwrap(),
        expected.display(ctx).unwrap()
    );
}

fn assert_fv_parts(
    fv: &FunctionValue,
    expected_term: &str,
    expected_cond: &str,
    ctx: &mut Context,
) {
    assert_term_eq(fv.term(), expected_term, ctx);
    assert_cond_eq(fv.condition(), expected_cond, ctx);
}

fn is_truth(term: &Term) -> Option<bool> {
    match term.as_condition() {
        Some((CondShape::Truth(value), _)) => Some(*value),
        _ => None,
    }
}

/// Returns the top-level conjunct slice of `cond`: the children of `and(...)`,
/// or a single-element slice containing `cond` itself otherwise.
fn top_level_conjuncts(cond: &Term) -> &[Term] {
    match cond.as_condition() {
        Some((CondShape::And, operands)) => operands,
        _ => std::slice::from_ref(cond),
    }
}

fn has_top_level_conjunct(cond: &Term, target_src: &str, ctx: &mut Context) -> bool {
    let target = parse_condition(target_src, ctx).unwrap();
    top_level_conjuncts(cond)
        .iter()
        .any(|item| item.equals(&target, ctx).unwrap())
}

fn assert_fault(err: &Error, fault: FaultKind) {
    assert_eq!(err.kind(), ErrorKind::Fault(fault), "{err}");
}

fn assert_fault_at(err: &Error, fault: FaultKind, start: usize, end: usize) {
    assert_eq!(err.kind(), ErrorKind::Fault(fault), "{err}");
    assert_eq!(err.span(), span(start, end), "{err}");
}

fn assert_limit(err: &Error, field: LimitField) {
    assert_eq!(err.kind(), ErrorKind::ResourceLimit, "{err}");
    assert_eq!(
        err.exceeded().unwrap().id(),
        &LimitId::Field(field),
        "{err}"
    );
}

fn on_small_stack(test: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(test)
        .unwrap()
        .join()
        .unwrap();
}

#[derive(Clone, Copy)]
struct FixedClock(u64);

impl Clock for FixedClock {
    fn now(&mut self) -> u64 {
        self.0
    }

    fn fork(&self) -> Box<dyn Clock> {
        Box::new(FixedClock(self.0))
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

fn observed_context(limits: Limits, probe: &CountingProbe) -> Context {
    Context::with_observers(limits, Box::new(FixedClock(0)), Box::new(probe.clone()))
}

// ---------------------------------------------------------------------------
// 1. Strict evaluation, lazy piecewise branches, undefined, and strong Kleene

#[test]
fn strict_evaluation_and_lazy_piecewise_branches() {
    let c = &mut default_context();
    let empty = Assumptions::new();

    // Lazy selection: unselected branch is never built or charged.
    for src in [
        "piecewise(true, 7, 1/0)",
        "piecewise(false, 1/0, 7)",
        "piecewise(not(false), 7, 1/0)",
        "piecewise(and(false, 1/x > 0), 1/0, 7)",
        "piecewise(true, 7, asin(pi))",
        "piecewise(false, log(0), 7)",
        "piecewise(or(true, log(x) > 0), 7, 1/0)",
    ] {
        let fv = parse_fv(src, empty.clone(), c);
        assert_fv_parts(&fv, "7", "true", c);
    }

    // Strict division by zero outside an unselected branch.
    let err = FunctionValue::parse("1/0", empty.clone(), c).unwrap_err();
    assert_fault(&err, FaultKind::DivisionByZero);
    assert!(err.span().is_some());

    // Undecided condition evaluates both branches strictly.
    for src in [
        "piecewise(x > 0, log(0), 3)",
        "piecewise(x > 0, 3, log(0))",
        "piecewise(x > 0, asin(pi), 3)",
        "piecewise(x > 0, 3, asin(pi))",
    ] {
        let err = FunctionValue::parse(src, empty.clone(), c).unwrap_err();
        assert_fault(&err, FaultKind::OutsideDomain);
        assert!(err.span().is_some(), "{src}");
    }

    // Single-branch `undefined` (bare and parenthesized).
    let fv = parse_fv("piecewise(x > 0, x, undefined)", empty.clone(), c);
    assert_fv_parts(&fv, "x", "x > 0", c);

    let fv = parse_fv("piecewise(x > 0, (undefined), 3)", empty.clone(), c);
    assert_fv_parts(&fv, "3", "not(x > 0)", c);

    let fv = parse_fv("piecewise(x > 0, 3, ((undefined)))", empty.clone(), c);
    assert_fv_parts(&fv, "3", "x > 0", c);

    // Selected vs unselected `undefined` and both-`undefined`.
    let err = FunctionValue::parse("piecewise(x > 0, undefined, undefined)", empty.clone(), c)
        .unwrap_err();
    assert_fault_at(&err, FaultKind::OutsideDomain, 0, 38);

    let err = FunctionValue::parse("piecewise(true, undefined, 3)", empty.clone(), c).unwrap_err();
    assert_fault(&err, FaultKind::OutsideDomain);

    let fv = parse_fv("piecewise(false, undefined, 3)", empty.clone(), c);
    assert_fv_parts(&fv, "3", "true", c);

    // `undefined` outside a single-branch `piecewise` fails at its span.
    let err = FunctionValue::parse("undefined", empty.clone(), c).unwrap_err();
    assert_fault_at(&err, FaultKind::OutsideDomain, 0, 9);

    let err = FunctionValue::parse("1 + undefined", empty.clone(), c).unwrap_err();
    assert_fault_at(&err, FaultKind::OutsideDomain, 4, 13);

    // Equal branches collapse to the branch value while preserving strict
    // negative-exponent bases of the condition as a top-level conjunct.
    let eq_branch = parse_fv("piecewise(1/x > 0, 1, 1)", empty.clone(), c);
    assert_term_eq(eq_branch.term(), "1", c);
    assert!(
        has_top_level_conjunct(eq_branch.condition(), "x != 0", c),
        "expected top-level `x != 0` in `{}`",
        eq_branch.condition().display(c).unwrap()
    );

    // Strong Kleene nested domain inside a selected branch.
    let nested = parse_fv("piecewise(x != 0, log(log(x)), 0)", empty.clone(), c);
    assert_fv_parts(
        &nested,
        "piecewise(x != 0, log(log(x)), 0)",
        "or(and(x != 0, log(x) != 0), not(x != 0))",
        c,
    );

    // Strong Kleene disjunction and conjunction in the condition do not hoist
    // bare `x != 0` to the top level, so `x = 0` is not forced false.
    let disj = parse_fv("piecewise(or(x == 0, log(x) > 0), 1, 2)", empty.clone(), c);
    assert_term_eq(disj.term(), "piecewise(or(x == 0, log(x) > 0), 1, 2)", c);
    assert!(
        !has_top_level_conjunct(disj.condition(), "x != 0", c),
        "disjunction must not hoist bare `x != 0`, got `{}`",
        disj.condition().display(c).unwrap()
    );

    let conj = parse_fv("piecewise(and(x == 0, log(x) > 0), 1, 2)", empty.clone(), c);
    assert_term_eq(conj.term(), "piecewise(and(x == 0, log(x) > 0), 1, 2)", c);
    assert!(
        !has_top_level_conjunct(conj.condition(), "x != 0", c),
        "conjunction must not hoist bare `x != 0`, got `{}`",
        conj.condition().display(c).unwrap()
    );
}

// ---------------------------------------------------------------------------
// 2. Registry-driven call domains, premise scope, and formal node scoping

#[test]
fn function_value_accumulates_call_and_formal_domain_conditions() {
    let c = &mut default_context();
    let empty = Assumptions::new();
    let x_pos = parse_scope("x: positive", c).unwrap();
    let x_real = parse_scope("x: real", c).unwrap();

    // Triple (term, condition, assumptions): scope is strictly a premise and is
    // never read to rewrite terms or weaken call conditions.
    for scope in [&x_pos, &x_real] {
        let sq = parse_fv("sqrt(x^2)", scope.clone(), c);
        assert_fv_parts(&sq, "sqrt(x^2)", "true", c);
        assert_eq!(sq.assumptions(), scope);

        let lg = parse_fv("log(x)", scope.clone(), c);
        assert_fv_parts(&lg, "log(x)", "x != 0", c);
        assert_eq!(lg.assumptions(), scope);
    }

    // All 5 total registered functions emit condition `true`.
    for src in ["sin(x)", "cos(x)", "exp(x)", "sqrt(x)", "abs(x)"] {
        let fv = parse_fv(src, empty.clone(), c);
        assert_fv_parts(&fv, src, "true", c);
    }

    // All 6 restricted registered functions emit their exact symbolic domains.
    for (src, expected_cond) in [
        ("tan(x)", "cos(x) != 0"),
        ("asin(x)", "and(is_real(x), x >= -1, x <= 1)"),
        ("acos(x)", "and(is_real(x), x >= -1, x <= 1)"),
        ("atan(x)", "is_real(x)"),
        ("log(x)", "x != 0"),
        ("rootn(x, n)", "and(is_integer(n), n >= 1)"),
    ] {
        let fv = parse_fv(src, empty.clone(), c);
        assert_fv_parts(&fv, src, expected_cond, c);
    }

    // Exact in-domain literals reduce their condition to `true`.
    for src in [
        "log(1)",
        "log(2)",
        "tan(0)",
        "asin(1)",
        "acos(0)",
        "atan(1)",
        "rootn(x, 1)",
        "rootn(x, 2)",
        "rootn(x, 3)",
        "rootn(x, 1 + 2)",
        "asin(pi/4)",
        "acos(-pi/4)",
    ] {
        let fv = parse_fv(src, empty.clone(), c);
        assert_cond_eq(fv.condition(), "true", c);
    }

    // Rational multiples of pi strictly between 1/4 and 1/3 know reality and
    // retain interval bounds.
    let mid = parse_fv("asin(3*pi/10)", empty.clone(), c);
    assert_cond_eq(mid.condition(), "and(3/10*pi >= -1, 3/10*pi <= 1)", c);

    // Exact out-of-domain pi multiples fail with `OutsideDomain`.
    for src in ["asin(pi)", "acos(pi)", "asin(-pi)", "asin(pi/3)"] {
        let err = FunctionValue::parse(src, empty.clone(), c).unwrap_err();
        assert_fault(&err, FaultKind::OutsideDomain);
        assert!(err.span().is_some(), "{src}");
    }

    // Annihilating sums and products preserve bottom-up call domains.
    let zero_log = parse_fv("0 * log(x)", empty.clone(), c);
    assert_fv_parts(&zero_log, "0", "x != 0", c);

    let cancel_log = parse_fv("log(x) - log(x)", empty.clone(), c);
    assert_fv_parts(&cancel_log, "0", "x != 0", c);

    let zero_tan = parse_fv("0 * tan(x)", empty.clone(), c);
    assert_fv_parts(&zero_tan, "0", "cos(x) != 0", c);

    // Formal derivative and substitute scoping.
    let d2 = parse_fv("derivative(sin(x), x, 2)", empty.clone(), c);
    assert_fv_parts(
        &d2,
        "derivative(sin(x), x, 2)",
        "defined(derivative(sin(x), x, 2))",
        c,
    );

    let d0 = parse_fv("derivative(log(x), x, 0)", empty.clone(), c);
    assert_fv_parts(&d0, "log(x)", "x != 0", c);

    let d1_log = parse_fv("derivative(log(x), x, 1)", empty.clone(), c);
    assert_fv_parts(
        &d1_log,
        "derivative(log(x), x, 1)",
        "defined(derivative(log(x), x, 1))",
        c,
    );

    let sub_bound = parse_fv("substitute(log(x), x = 2)", empty.clone(), c);
    assert_fv_parts(
        &sub_bound,
        "substitute(log(x), x = 2)",
        "defined(substitute(log(x), x = 2))",
        c,
    );

    let sub_rhs = parse_fv("substitute(x^2, x = log(y))", empty.clone(), c);
    assert_fv_parts(
        &sub_rhs,
        "substitute(x^2, x = log(y))",
        "and(y != 0, defined(substitute(x^2, x = log(y))))",
        c,
    );

    // Erased `undefined` branches inside formal nodes fail with `OutsideDomain`.
    for src in [
        "derivative(piecewise(x > 0, x, undefined), x, 1)",
        "substitute(piecewise(x > 0, x, undefined), x = 2)",
        "piecewise(defined(piecewise(x > 0, x, undefined)), 1, 2)",
    ] {
        let err = FunctionValue::parse(src, empty.clone(), c).unwrap_err();
        assert_fault(&err, FaultKind::OutsideDomain);
        assert!(err.span().is_some(), "{src}");
    }

    // Zero-order derivative wrapping an existing formal derivative must follow
    // the order-0 reduction rule, preserving inner conditions and propagating
    // erased `undefined` branch guards.
    let nested_d0 = parse_fv(
        "derivative(derivative(x, x, 1 + 0*log(y)), x, 0)",
        empty.clone(),
        c,
    );
    assert_fv_parts(
        &nested_d0,
        "derivative(x, x, 1)",
        "and(y != 0, defined(derivative(x, x, 1)))",
        c,
    );
    let nested_d0_undef = parse_fv(
        "derivative(piecewise(y > 0, derivative(x, x, 1), undefined), z, 0)",
        empty.clone(),
        c,
    );
    assert_fv_parts(
        &nested_d0_undef,
        "derivative(x, x, 1)",
        "and(y > 0, defined(derivative(x, x, 1)))",
        c,
    );
    let wrapped_d1_err = FunctionValue::parse(
        "derivative(derivative(piecewise(y > 0, derivative(x, x, 1), undefined), z, 0), z, 1)",
        empty.clone(),
        c,
    )
    .unwrap_err();
    assert_fault(&wrapped_d1_err, FaultKind::OutsideDomain);

    // Equal-branch `piecewise` collapse is deferred inside opaque formal
    // operands (`defined`, `substitute` target, `derivative` operand) so $D_c$
    // is never silently discarded; when `derivative` has order 0, the final
    // strict witness-removal pass still collapses the exposed `piecewise`
    // while preserving `y != 0`.
    let def_eq_pw = parse_fv(
        "piecewise(defined(piecewise(1/y > 0, 1, 1)), 1, 2)",
        empty.clone(),
        c,
    );
    assert_term_eq(
        def_eq_pw.term(),
        "piecewise(defined(piecewise(1/y > 0, 1, 1)), 1, 2)",
        c,
    );
    let def_eq_pw_term = parse("piecewise(defined(piecewise(1/y > 0, 1, 1)), 1, 2)", c).unwrap();
    let def_eq_pw_from = FunctionValue::from_term(&def_eq_pw_term, empty.clone(), c).unwrap();
    assert!(def_eq_pw_from.equals(&def_eq_pw, c).unwrap());

    let sub_eq_pw = parse_fv(
        "substitute(piecewise(1/y > 0, x, x), x = 2)",
        empty.clone(),
        c,
    );
    assert_fv_parts(
        &sub_eq_pw,
        "substitute(piecewise(1/y > 0, x, x), x = 2)",
        "defined(substitute(piecewise(1/y > 0, x, x), x = 2))",
        c,
    );
    let sub_eq_pw_term = parse("substitute(piecewise(1/y > 0, x, x), x = 2)", c).unwrap();
    let sub_eq_pw_from = FunctionValue::from_term(&sub_eq_pw_term, empty.clone(), c).unwrap();
    assert!(sub_eq_pw_from.equals(&sub_eq_pw, c).unwrap());

    let deriv1_eq_pw = parse_fv(
        "derivative(piecewise(1/y > 0, x, x), x, 1)",
        empty.clone(),
        c,
    );
    assert_fv_parts(
        &deriv1_eq_pw,
        "derivative(piecewise(1/y > 0, x, x), x, 1)",
        "defined(derivative(piecewise(1/y > 0, x, x), x, 1))",
        c,
    );
    let deriv1_eq_pw_term = parse("derivative(piecewise(1/y > 0, x, x), x, 1)", c).unwrap();
    let deriv1_eq_pw_from = FunctionValue::from_term(&deriv1_eq_pw_term, empty.clone(), c).unwrap();
    assert!(deriv1_eq_pw_from.equals(&deriv1_eq_pw, c).unwrap());

    let deriv0_eq_pw = parse_fv(
        "derivative(piecewise(1/y > 0, x, x), x, 0)",
        empty.clone(),
        c,
    );
    assert_term_eq(deriv0_eq_pw.term(), "x", c);
    assert!(has_top_level_conjunct(
        deriv0_eq_pw.condition(),
        "y != 0",
        c
    ));

    let deriv0_nested_eq_pw = parse_fv(
        "derivative(piecewise(1/y > 0, derivative(x, x, 1), derivative(x, x, 1)), z, 0)",
        empty.clone(),
        c,
    );
    assert_term_eq(deriv0_nested_eq_pw.term(), "derivative(x, x, 1)", c);
    assert_cond_eq(
        deriv0_nested_eq_pw.condition(),
        "and(y != 0, or(1/y > 0, not(1/y > 0)), or(and(1/y > 0, defined(derivative(x, x, 1))), and(not(1/y > 0), defined(derivative(x, x, 1)))))",
        c,
    );

    // `defined(log(x))` does not hoist bare `x != 0` out of `piecewise`.
    let def_pw = parse_fv("piecewise(defined(log(x)), log(x), 0)", empty.clone(), c);
    assert_term_eq(def_pw.term(), "piecewise(defined(log(x)), log(x), 0)", c);
    assert!(
        !has_top_level_conjunct(def_pw.condition(), "x != 0", c),
        "`defined(log(x))` must not hoist bare `x != 0`, got `{}`",
        def_pw.condition().display(c).unwrap()
    );
}

// ---------------------------------------------------------------------------
// 3. Explicit negative-exponent removal vs term-core canonical form

#[test]
fn explicit_negative_exponent_removal_preserves_term_constructor_canonical_form() {
    let c = &mut default_context();
    let empty = Assumptions::new();

    // Contrast `Term::product` and `syntax::parse` against
    // `remove_negative_exponents` and `FunctionValue::parse`.
    let x = Term::symbol("x", c).unwrap();
    let x_sq = x.power(2, c).unwrap();
    let x_inv = x.power(-1, c).unwrap();
    let raw_prod = Term::product(&[x_sq, x_inv], c).unwrap();
    let raw_parsed = parse("x^2 * x^(-1)", c).unwrap();
    assert!(raw_prod.equals(&raw_parsed, c).unwrap());
    assert!(raw_prod.has_negative_power());
    assert!(raw_parsed.has_negative_power());
    assert_eq!(raw_prod.as_product().unwrap().1.len(), 2);

    let (clean_prod, cond_prod) = remove_negative_exponents(&raw_prod, c).unwrap();
    assert!(!clean_prod.has_negative_power());
    assert_term_eq(&clean_prod, "x", c);
    assert_cond_eq(&cond_prod, "x != 0", c);

    let fv_prod = parse_fv("x^2 * x^(-1)", empty.clone(), c);
    assert!(!fv_prod.term().has_negative_power());
    assert_fv_parts(&fv_prod, "x", "x != 0", c);

    // Three witness shapes, double-negative powers, newly-formed zero witnesses,
    // root-power multi-round lowering, sum primitive-part extraction, nested
    // bases, and covered bases that remain.
    let cases = [
        ("0 * x^(-1)", "0", "x != 0"),
        ("(1/x)^0", "1", "x != 0"),
        ("x + 1/x - 1/x", "x", "x != 0"),
        ("1/x", "x^(-1)", "true"),
        ("(x^(-1))^(-1)", "x", "x != 0"),
        ("(x^(-4000))^(-4000)", "(x^(-4000))^(-4000)", "true"),
        (
            "((x^(-4000))^(-4000))^(-1)",
            "((x^(-4000))^(-4000))^(-1)",
            "true",
        ),
        ("((x/x)*y^(-1)) - y^(-1)", "0", "and(x != 0, y != 0)"),
        ("1 + ((x/x)*y^(-1)) - y^(-1)", "1", "and(x != 0, y != 0)"),
        ("(x/x - 1)*y^(-1)", "0", "and(x != 0, y != 0)"),
        (
            "sqrt(x)^3 * sqrt(x)^(-1) * x^(-1)",
            "1",
            "and(x != 0, sqrt(x) != 0)",
        ),
        ("(2*x + 2*y) * (x + y)^(-1)", "2", "x + y != 0"),
        (
            "(1 + x^2*x^(-1))^(-1) * (1 + x)",
            "1",
            "and(x != 0, 1 + x != 0)",
        ),
        (
            "(1 + x^(-1))^(-1) * (1 + x^(-1))",
            "1",
            "and(x != 0, 1 + x^(-1) != 0)",
        ),
        ("x*x^(-1) + 1/x", "1 + x^(-1)", "true"),
    ];

    for (src, expected_term, expected_cond) in cases {
        let raw = parse(src, c).unwrap_or_else(|err| panic!("parse `{src}` failed: {err}"));
        let (clean, cond) = remove_negative_exponents(&raw, c)
            .unwrap_or_else(|err| panic!("remove_negative_exponents `{src}` failed: {err}"));
        assert_term_eq(&clean, expected_term, c);
        assert_cond_eq(&cond, expected_cond, c);

        let fv = parse_fv(src, empty.clone(), c);
        assert_fv_parts(&fv, expected_term, expected_cond, c);
    }

    // Tight `max_exponent`: nested double-negative power whose inner product
    // exceeds `max_exponent` must stay unmerged even when the outer product fits.
    let mut small_exp = Context::new(Limits::new().with_max_exponent(5), CancelFlag::new());
    let nested_neg_src = "((x^(-2))^(-3))^(-1)";
    let raw_nested_neg = parse(nested_neg_src, &mut small_exp).unwrap();
    let (clean_nested_neg, cond_nested_neg) =
        remove_negative_exponents(&raw_nested_neg, &mut small_exp).unwrap();
    assert!(
        clean_nested_neg
            .equals(&raw_nested_neg, &mut small_exp)
            .unwrap()
    );
    assert_cond_eq(&cond_nested_neg, "true", &mut small_exp);
    let (clean_nested_neg2, cond_nested_neg2) =
        remove_negative_exponents(&clean_nested_neg, &mut small_exp).unwrap();
    assert!(
        clean_nested_neg2
            .equals(&clean_nested_neg, &mut small_exp)
            .unwrap()
    );
    assert_cond_eq(&cond_nested_neg2, "true", &mut small_exp);
    let fv_nested_neg =
        FunctionValue::parse(nested_neg_src, empty.clone(), &mut small_exp).unwrap();
    assert!(
        fv_nested_neg
            .term()
            .equals(&raw_nested_neg, &mut small_exp)
            .unwrap()
    );
    assert_cond_eq(fv_nested_neg.condition(), "true", &mut small_exp);

    // Non-primitive sum containing a `piecewise` subterm: witness removal emits
    // only the cancelled base guard, while `FunctionValue::parse` also retains
    // the `piecewise` branch condition.
    let pw_sum_src = "(2*piecewise(z > 0, x, y) + 2*w) * (piecewise(z > 0, x, y) + w)^(-1)";
    let raw_pw_sum = parse(pw_sum_src, c).unwrap();
    let (clean_pw_sum, cond_pw_sum) = remove_negative_exponents(&raw_pw_sum, c).unwrap();
    assert_term_eq(&clean_pw_sum, "2", c);
    assert_cond_eq(&cond_pw_sum, "w + piecewise(z > 0, x, y) != 0", c);
    let fv_pw_sum = parse_fv(pw_sum_src, empty.clone(), c);
    assert_fv_parts(
        &fv_pw_sum,
        "2",
        "and(w + piecewise(z > 0, x, y) != 0, or(z > 0, not(z > 0)))",
        c,
    );

    // Induced domain and division-by-zero errors revealed by witness removal.
    let raw_log_zero = parse("log(x/x - 1)", c).unwrap();
    let err = remove_negative_exponents(&raw_log_zero, c).unwrap_err();
    assert_fault(&err, FaultKind::OutsideDomain);
    let err = FunctionValue::parse("log(x/x - 1)", empty.clone(), c).unwrap_err();
    assert_fault(&err, FaultKind::OutsideDomain);

    let raw_div_zero = parse("1/(x/x - 1)", c).unwrap();
    let err = remove_negative_exponents(&raw_div_zero, c).unwrap_err();
    assert_fault(&err, FaultKind::DivisionByZero);
    let err = FunctionValue::parse("1/(x/x - 1)", empty.clone(), c).unwrap_err();
    assert_fault(&err, FaultKind::DivisionByZero);

    // Piecewise branch handling: `x/x` inside the else branch collapses equal
    // branches to `1` without hoisting bare `x != 0`.
    let raw_pw = parse("piecewise(x == 0, 1, x/x)", c).unwrap();
    let (pw_clean, pw_cond) = remove_negative_exponents(&raw_pw, c).unwrap();
    assert_term_eq(&pw_clean, "1", c);
    assert!(
        !has_top_level_conjunct(&pw_cond, "x != 0", c),
        "piecewise branch must not hoist bare `x != 0`, got `{}`",
        pw_cond.display(c).unwrap()
    );
    assert_cond_eq(&pw_cond, "or(x == 0, and(x != 0, not(x == 0)))", c);

    // Condition atom under `not`: `x != 0` is hoisted to the outer condition
    // and never folded inside `not(...)`.
    let raw_not_eq = parse("piecewise(not(x/x == 1), 1, 2)", c).unwrap();
    let (not_eq_clean, not_eq_cond) = remove_negative_exponents(&raw_not_eq, c).unwrap();
    assert_term_eq(&not_eq_clean, "piecewise(not(1 == 1), 1, 2)", c);
    assert_cond_eq(&not_eq_cond, "x != 0", c);

    let raw_not_sym = parse("piecewise(not(x/x == y), 1, 2)", c).unwrap();
    let (not_sym_clean, not_sym_cond) = remove_negative_exponents(&raw_not_sym, c).unwrap();
    assert_term_eq(&not_sym_clean, "piecewise(not(1 == y), 1, 2)", c);
    assert_cond_eq(&not_sym_cond, "x != 0", c);

    // Opaque formal atoms remain unchanged with condition `true`.
    for src in [
        "derivative(x^2*x^(-1), x, 1)",
        "substitute(x^2*x^(-1), x = 2)",
    ] {
        let raw = parse(src, c).unwrap();
        let (clean, cond) = remove_negative_exponents(&raw, c).unwrap();
        assert!(clean.equals(&raw, c).unwrap(), "{src}");
        assert_cond_eq(&cond, "true", c);
    }

    // Condition terms are rejected with `Fault(Syntax)`.
    let cond_term = parse_condition("x > 0", c).unwrap();
    let err = remove_negative_exponents(&cond_term, c).unwrap_err();
    assert_fault(&err, FaultKind::Syntax);

    // Idempotence across a diverse corpus of 19 terms.
    let corpus = [
        "x^2 * x^(-1)",
        "0 * x^(-1)",
        "(1/x)^0",
        "x + 1/x - 1/x",
        "1/x",
        "(x^(-1))^(-1)",
        "(x^(-4000))^(-4000)",
        "((x^(-4000))^(-4000))^(-1)",
        "((x/x)*y^(-1)) - y^(-1)",
        "1 + ((x/x)*y^(-1)) - y^(-1)",
        "(x/x - 1)*y^(-1)",
        "sqrt(x)^3 * sqrt(x)^(-1) * x^(-1)",
        "(2*x + 2*y) * (x + y)^(-1)",
        "(1 + x^2*x^(-1))^(-1) * (1 + x)",
        "(1 + x^(-1))^(-1) * (1 + x^(-1))",
        "x*x^(-1) + 1/x",
        "piecewise(x == 0, 1, x/x)",
        "piecewise(not(x/x == y), 1/z, z/z)",
        "derivative(x^2*x^(-1), x, 1) + substitute(y/y, y = 2)",
    ];
    for src in corpus {
        let raw = parse(src, c).unwrap();
        let (t1, _c1) = remove_negative_exponents(&raw, c).unwrap();
        let (t2, c2) = remove_negative_exponents(&t1, c).unwrap();
        assert!(
            t2.equals(&t1, c).unwrap(),
            "idempotence term mismatch for `{src}`"
        );
        assert_eq!(
            is_truth(&c2),
            Some(true),
            "idempotence second condition was not `true` for `{src}`, got `{}`",
            c2.display(c).unwrap()
        );
    }
}

// ---------------------------------------------------------------------------
// 4. Library domain & arity negatives and syntax-before-build ordering

#[test]
fn function_value_library_domains_arity_and_syntax_ordering() {
    let c = &mut default_context();
    let empty = Assumptions::new();

    // All 6 restricted functions reject exact out-of-domain points.
    for src in [
        "tan(pi/2)",
        "asin(2)",
        "acos(-2)",
        "atan(i)",
        "log(0)",
        "rootn(x, 0)",
    ] {
        let err = FunctionValue::parse(src, empty.clone(), c).unwrap_err();
        assert_fault(&err, FaultKind::OutsideDomain);
        assert!(err.span().is_some(), "{src}");
    }

    // `rootn` excluded degree classes fail with `OutsideDomain`; exceeding
    // `max_exponent` fails with `ResourceLimit(Exponent)`.
    for deg in ["0", "-2", "1/2", "pi", "i"] {
        let src = format!("rootn(x, {deg})");
        let err = FunctionValue::parse(&src, empty.clone(), c).unwrap_err();
        assert_fault(&err, FaultKind::OutsideDomain);
        assert!(err.span().is_some(), "{src}");
    }
    let err = FunctionValue::parse("rootn(x, 4097)", empty.clone(), c).unwrap_err();
    assert_limit(&err, LimitField::Exponent);
    assert!(err.span().is_some());

    // All 5 total functions reject wrong arity with `Fault(Syntax)`.
    for src in ["sin(x, y)", "cos()", "exp(1, 2)", "sqrt(x, 2)", "abs(x, y)"] {
        let err = FunctionValue::parse(src, empty.clone(), c).unwrap_err();
        assert_fault(&err, FaultKind::Syntax);
        assert!(err.span().is_some(), "{src}");
    }

    // Syntax errors take precedence over semantic/domain errors during build,
    // reporting the span of the unknown function name.
    let err = FunctionValue::parse("log(0) + foo(x)", empty.clone(), c).unwrap_err();
    assert_fault_at(&err, FaultKind::Syntax, 9, 12);

    let err = FunctionValue::parse("rootn(x, 0) + foo(y)", empty, c).unwrap_err();
    assert_fault_at(&err, FaultKind::Syntax, 14, 17);
}

// ---------------------------------------------------------------------------
// 5. Representative compound expressions

#[test]
fn function_value_representative_compound_expressions() {
    let c = &mut default_context();
    let empty = Assumptions::new();
    let x_pos = parse_scope("x: positive", c).unwrap();

    // Compound registered calls with explicit premise scope.
    let compound = parse_fv("log(x) + sin(pi/6) + rootn(x, 3)", x_pos.clone(), c);
    assert_fv_parts(&compound, "rootn(x, 3) + log(x) + sin(1/6*pi)", "x != 0", c);
    assert_eq!(compound.assumptions(), &x_pos);

    // Guarded `piecewise` with `undefined` branch and witness cancellation.
    let guarded = parse_fv(
        "piecewise(and(x >= 0, x != 1), (x^2*x^-1)/(x - 1), undefined)",
        empty.clone(),
        c,
    );
    assert_fv_parts(&guarded, "x*(x - 1)^(-1)", "and(x != 0, x != 1, x >= 0)", c);

    // Combined formal derivative and substitute nodes.
    let formal = parse_fv(
        "derivative(sin(x), x, 2) + substitute(x^2 + y, x = 2, y = pi)",
        empty,
        c,
    );
    assert_fv_parts(
        &formal,
        "derivative(sin(x), x, 2) + substitute(x^2 + y, x = 2, y = pi)",
        "and(defined(derivative(sin(x), x, 2)), defined(substitute(x^2 + y, x = 2, y = pi)))",
        c,
    );
}

// ---------------------------------------------------------------------------
// 6. Constructor validation, from_term, equals, bounded display, and StorageCost

#[test]
fn function_value_constructor_from_term_equals_display_and_storage() {
    let c = &mut default_context();
    let empty = Assumptions::new();
    let x = parse("x", c).unwrap();
    let y = parse("y", c).unwrap();
    let cond_true = parse_condition("true", c).unwrap();
    let cond_false = parse_condition("false", c).unwrap();
    let cond_nz = parse_condition("x != 0", c).unwrap();

    // `FunctionValue::new` class checks and literal `false` rejection.
    let err =
        FunctionValue::new(cond_true.clone(), cond_true.clone(), empty.clone(), c).unwrap_err();
    assert_fault(&err, FaultKind::Syntax);

    let err = FunctionValue::new(x.clone(), x.clone(), empty.clone(), c).unwrap_err();
    assert_fault(&err, FaultKind::Syntax);

    let err = FunctionValue::new(x.clone(), cond_false, empty.clone(), c).unwrap_err();
    assert_fault(&err, FaultKind::OutsideDomain);

    // Zero-charge accessors and exact three-part `StorageCost`.
    let scope_pos = parse_scope("x: positive, y: real", c).unwrap();
    let constructed = FunctionValue::new(x.clone(), cond_nz.clone(), scope_pos.clone(), c).unwrap();
    let work_before = c.work_used();
    let _ = constructed.term();
    let _ = constructed.condition();
    let _ = constructed.assumptions();
    assert_eq!(c.work_used(), work_before);

    let expected_storage = constructed
        .term()
        .storage()
        .saturating_add(constructed.condition().storage())
        .saturating_add(constructed.assumptions().storage());
    assert_eq!(constructed.storage(), expected_storage);

    // `FunctionValue::new` enforces combined storage against `LimitScope::Value`.
    let tight_nodes = expected_storage.nodes - 1;
    let err = FunctionValue::new(
        x.clone(),
        cond_nz.clone(),
        scope_pos.clone(),
        &mut context(Limits::new().with_max_nodes(tight_nodes)),
    )
    .unwrap_err();
    assert_limit(&err, LimitField::Nodes);
    assert_eq!(err.exceeded().unwrap().scope(), Some(LimitScope::Value));

    let tight_bytes = expected_storage.bytes - 1;
    let err = FunctionValue::new(
        x.clone(),
        cond_nz.clone(),
        scope_pos.clone(),
        &mut context(Limits::new().with_max_storage_bytes(tight_bytes)),
    )
    .unwrap_err();
    assert_limit(&err, LimitField::StorageBytes);
    assert_eq!(err.exceeded().unwrap().scope(), Some(LimitScope::Value));

    // `FunctionValue::from_term` rejects conditions and agrees with `parse` on
    // non-annihilated terms.
    let err = FunctionValue::from_term(&cond_nz, empty.clone(), c).unwrap_err();
    assert_fault(&err, FaultKind::Syntax);

    for src in [
        "log(x)",
        "tan(x) + rootn(y, n)",
        "x^2 * x^(-1)",
        "piecewise(1/x > 0, 1, 1)",
        "derivative(sin(x), x, 2)",
        "substitute(x^2, x = log(y))",
        "piecewise(x != 0, log(log(x)), 0)",
    ] {
        let raw = parse(src, c).unwrap();
        let from_t = FunctionValue::from_term(&raw, scope_pos.clone(), c).unwrap();
        let from_s = FunctionValue::parse(src, scope_pos.clone(), c).unwrap();
        assert!(
            from_t.equals(&from_s, c).unwrap(),
            "`from_term` disagreed with `parse` on `{src}`"
        );
    }

    // Bare-term limitation: `Term::product` collapses `0 * log(x)` to `0` before
    // `from_term` sees it, whereas `FunctionValue::parse` preserves `x != 0`.
    let bare_zero = parse("0 * log(x)", c).unwrap();
    let from_bare = FunctionValue::from_term(&bare_zero, empty.clone(), c).unwrap();
    let from_parse = FunctionValue::parse("0 * log(x)", empty.clone(), c).unwrap();
    assert_fv_parts(&from_bare, "0", "true", c);
    assert_fv_parts(&from_parse, "0", "x != 0", c);
    assert!(!from_bare.equals(&from_parse, c).unwrap());

    // `FunctionValue::equals` distinguishes term, condition, and assumptions.
    let a = FunctionValue::new(x.clone(), cond_true.clone(), empty.clone(), c).unwrap();
    let a_copy = FunctionValue::new(x.clone(), cond_true.clone(), empty.clone(), c).unwrap();
    let diff_term = FunctionValue::new(y, cond_true.clone(), empty.clone(), c).unwrap();
    let diff_cond = FunctionValue::new(x.clone(), cond_nz, empty.clone(), c).unwrap();
    let scope_real = parse_scope("x: real", c).unwrap();
    let scope_pos_only = parse_scope("x: positive", c).unwrap();
    let diff_scope_len =
        FunctionValue::new(x.clone(), cond_true.clone(), scope_real.clone(), c).unwrap();
    let diff_scope_val = FunctionValue::new(x, cond_true, scope_pos_only, c).unwrap();

    assert!(a.equals(&a_copy, c).unwrap());
    assert!(!a.equals(&diff_term, c).unwrap());
    assert!(!a.equals(&diff_cond, c).unwrap());
    assert!(!a.equals(&diff_scope_len, c).unwrap());
    assert!(!diff_scope_len.equals(&diff_scope_val, c).unwrap());

    // `FunctionValue::display`: deterministic, independent of assumptions, and
    // bounded by `max_output_bytes`.
    let expr = "log(x) + sin(pi/6) + rootn(x, 3)";
    let fv_empty = parse_fv(expr, empty, c);
    let fv_scoped = parse_fv(expr, scope_real, c);
    let text_1 = fv_empty.display(c).unwrap();
    let text_2 = fv_scoped.display(c).unwrap();
    assert_eq!(text_1, text_2);
    assert_eq!(text_1, fv_empty.term().display(c).unwrap());

    let exact_bytes = text_1.len() as u64;
    let exact_ctx = &mut context(Limits::new().with_max_output_bytes(exact_bytes));
    assert_eq!(fv_empty.display(exact_ctx).unwrap(), text_1);

    let short_ctx = &mut context(Limits::new().with_max_output_bytes(exact_bytes - 1));
    let err = fv_empty.display(short_ctx).unwrap_err();
    assert_limit(&err, LimitField::OutputBytes);
}

// ---------------------------------------------------------------------------
// 7. Resource boundaries, 1..=K cancellation, and rollback

#[test]
fn function_value_limits_cancellation_and_rollback() {
    let mut setup = default_context();
    let scope = parse_scope("x: real, y: positive", &mut setup).unwrap();
    let parse_src = "piecewise(x != 0, x^2*x^(-1) + log(x) + sin(y), 0)";
    let from_term_raw = parse("piecewise(1/x > 0, log(x) + y/y, 1)", &mut setup).unwrap();
    let witness_raw = parse(
        "sqrt(x)^3 * sqrt(x)^(-1) * x^(-1) + (2*a + 2*b) * (a + b)^(-1)",
        &mut setup,
    )
    .unwrap();
    let display_fv = parse_fv(
        "piecewise(x != 0, log(x) + rootn(y, 3), sin(x))",
        scope.clone(),
        &mut setup,
    );
    let equals_other = display_fv.clone();

    let scope_snapshot = scope.clone();
    let from_term_snapshot = from_term_raw.clone();
    let witness_snapshot = witness_raw.clone();
    let display_snapshot = display_fv.clone();
    let held = Storage::new(2, 16);

    #[derive(Clone, Copy)]
    enum Op {
        Parse,
        FromTerm,
        Witness,
        Display,
        Equals,
    }

    let run_op = |op: Op, ctx: &mut Context| -> Result<(), Error> {
        match op {
            Op::Parse => FunctionValue::parse(parse_src, scope.clone(), ctx).map(|_| ()),
            Op::FromTerm => {
                FunctionValue::from_term(&from_term_raw, scope.clone(), ctx).map(|_| ())
            }
            Op::Witness => remove_negative_exponents(&witness_raw, ctx).map(|_| ()),
            Op::Display => display_fv.display(ctx).map(|_| ()),
            Op::Equals => {
                let eq = display_fv.equals(&equals_other, ctx)?;
                assert!(eq);
                Ok(())
            }
        }
    };

    let verify_inputs = |verify_ctx: &mut Context| {
        assert_eq!(scope, scope_snapshot);
        assert!(
            from_term_raw
                .equals(&from_term_snapshot, verify_ctx)
                .unwrap()
        );
        assert!(witness_raw.equals(&witness_snapshot, verify_ctx).unwrap());
        assert!(display_fv.equals(&display_snapshot, verify_ctx).unwrap());
    };

    for (label, op, check_storage_limits, expect_parse_span) in [
        ("FunctionValue::parse", Op::Parse, true, true),
        ("FunctionValue::from_term", Op::FromTerm, true, false),
        ("remove_negative_exponents", Op::Witness, true, false),
        ("FunctionValue::display", Op::Display, false, false),
        ("FunctionValue::equals", Op::Equals, false, false),
    ] {
        // Measure baseline polls and exact work.
        let baseline_probe = CountingProbe::never();
        let mut baseline_ctx = observed_context(Limits::new(), &baseline_probe);
        run_op(op, &mut baseline_ctx).unwrap_or_else(|err| panic!("{label}: {err}"));
        let exact_work = baseline_ctx.work_used();
        let total_polls = baseline_probe.polls();
        assert!(exact_work > 0, "{label}: expected positive work");
        assert!(total_polls > 0, "{label}: expected positive polls");

        // Work limit: exact passes, exact - 1 fails with ResourceLimit(Work).
        let mut ok_ctx = context(Limits::new().with_max_work(exact_work));
        let guard = ok_ctx.reserve(held).unwrap();
        run_op(op, &mut ok_ctx).unwrap_or_else(|err| panic!("{label}: exact work failed: {err}"));
        assert_eq!(ok_ctx.retained(), held, "{label}: exact work retained");
        ok_ctx.release(guard);

        let mut fail_ctx = context(Limits::new().with_max_work(exact_work - 1));
        let guard = fail_ctx.reserve(held).unwrap();
        let err = run_op(op, &mut fail_ctx).unwrap_err();
        assert_limit(&err, LimitField::Work);
        assert_eq!(fail_ctx.retained(), held, "{label}: work fail retained");
        fail_ctx.release(guard);
        verify_inputs(&mut setup);

        // Tight node and storage byte limits for allocating operations.
        if check_storage_limits {
            let mut node_ctx = context(Limits::new().with_max_nodes(3));
            let guard = node_ctx.reserve(Storage::new(1, 4)).unwrap();
            let err = run_op(op, &mut node_ctx).unwrap_err();
            assert_limit(&err, LimitField::Nodes);
            assert_eq!(
                node_ctx.retained(),
                Storage::new(1, 4),
                "{label}: node fail retained"
            );
            node_ctx.release(guard);

            let mut byte_ctx = context(Limits::new().with_max_storage_bytes(32));
            let guard = byte_ctx.reserve(Storage::new(1, 4)).unwrap();
            let err = run_op(op, &mut byte_ctx).unwrap_err();
            assert_limit(&err, LimitField::StorageBytes);
            assert_eq!(
                byte_ctx.retained(),
                Storage::new(1, 4),
                "{label}: storage bytes fail retained"
            );
            byte_ctx.release(guard);
            verify_inputs(&mut setup);
        }

        // Immediate cancellation via CancelFlag.
        let flag = CancelFlag::new();
        flag.cancel();
        let mut flag_ctx = Context::new(Limits::new(), flag);
        let guard = flag_ctx.reserve(held).unwrap();
        let err = run_op(op, &mut flag_ctx).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::Cancelled, "{label}: CancelFlag");
        assert_eq!(flag_ctx.retained(), held, "{label}: CancelFlag retained");
        flag_ctx.release(guard);

        // Inject cancellation at EVERY charge point `1..=total_polls`.
        for k in 1..=total_polls {
            let probe = CountingProbe::after(k - 1);
            let mut cancel_ctx = observed_context(Limits::new(), &probe);
            let guard = cancel_ctx.reserve(held).unwrap();
            let err = run_op(op, &mut cancel_ctx).unwrap_err();
            assert_eq!(err.kind(), ErrorKind::Cancelled, "{label}: poll {k}");
            assert_eq!(probe.polls(), k, "{label}: poll count at {k}");
            assert_eq!(
                cancel_ctx.retained(),
                held,
                "{label}: retained after cancel at {k}"
            );
            if expect_parse_span {
                let sp = err
                    .span()
                    .expect("cancelled FunctionValue::parse error must carry a span");
                assert!(
                    sp.end() <= parse_src.len()
                        && parse_src.is_char_boundary(sp.start())
                        && parse_src.is_char_boundary(sp.end()),
                    "{label}: invalid span {sp:?} at poll {k}"
                );
            }
            cancel_ctx.release(guard);
        }

        // Allowing exactly `total_polls` succeeds with exact work.
        let pass_probe = CountingProbe::after(total_polls);
        let mut pass_ctx = observed_context(Limits::new(), &pass_probe);
        let guard = pass_ctx.reserve(held).unwrap();
        run_op(op, &mut pass_ctx)
            .unwrap_or_else(|err| panic!("{label}: exact polls failed: {err}"));
        assert_eq!(pass_probe.polls(), total_polls, "{label}: pass polls");
        assert_eq!(pass_ctx.work_used(), exact_work, "{label}: pass work");
        assert_eq!(pass_ctx.retained(), held, "{label}: pass retained");
        pass_ctx.release(guard);
        verify_inputs(&mut setup);
    }
}

// ---------------------------------------------------------------------------
// 8. Deep iterative traversals on a 2 MiB thread stack

#[test]
fn deep_function_values_and_witness_removal_on_a_2_mib_stack() {
    on_small_stack(|| {
        let wide = Limits::new()
            .with_max_depth(2_000)
            .with_max_work(50_000_000)
            .with_max_nodes(500_000)
            .with_max_storage_bytes(64 << 20)
            .with_max_input_bytes(1 << 20)
            .with_max_output_bytes(1 << 20);
        let empty = Assumptions::new();

        // Deep nested `piecewise` chain (depth 420) via `FunctionValue::parse`
        // and `FunctionValue::from_term`.
        let pw_depth = 420_usize;
        let mut pw_src = String::from("0");
        for _ in 0..pw_depth {
            pw_src = format!("piecewise(x > 0, {pw_src}, 1)");
        }
        let mut c = context(wide);
        let fv_pw = FunctionValue::parse(&pw_src, empty.clone(), &mut c).unwrap();
        assert!(fv_pw.term().depth() > 400);
        assert!(fv_pw.condition().depth() > 400);

        let raw_pw = parse(&pw_src, &mut c).unwrap();
        let fv_pw_from_term = FunctionValue::from_term(&raw_pw, empty.clone(), &mut c).unwrap();
        assert!(fv_pw.equals(&fv_pw_from_term, &mut c).unwrap());

        let (pw_clean, pw_cond) = remove_negative_exponents(&raw_pw, &mut c).unwrap();
        assert!(pw_clean.equals(&raw_pw, &mut c).unwrap());
        assert_eq!(is_truth(&pw_cond), Some(true));

        // Tight `max_depth` fails cleanly with `ResourceLimit(Depth)` and
        // preserves retained storage.
        let mut tight = context(wide.with_max_depth(100));
        let guard = tight.reserve(Storage::new(1, 8)).unwrap();
        let err = FunctionValue::parse(&pw_src, empty.clone(), &mut tight).unwrap_err();
        assert_limit(&err, LimitField::Depth);
        assert_eq!(tight.retained(), Storage::new(1, 8));
        tight.release(guard);

        // Deep nested `sin`/`cos` around `log(x)` (depth 500) via
        // `FunctionValue::parse` and `FunctionValue::from_term`.
        let call_depth = 500_usize;
        let mut call_src = String::from("log(x)");
        for idx in 0..(call_depth - 1) {
            let head = if idx % 2 == 0 { "sin" } else { "cos" };
            call_src = format!("{head}({call_src})");
        }
        let mut c = context(wide);
        let fv_call = FunctionValue::parse(&call_src, empty.clone(), &mut c).unwrap();
        assert_cond_eq(fv_call.condition(), "x != 0", &mut c);
        let raw_call = parse(&call_src, &mut c).unwrap();
        let fv_call_from_term = FunctionValue::from_term(&raw_call, empty.clone(), &mut c).unwrap();
        assert!(fv_call.equals(&fv_call_from_term, &mut c).unwrap());

        // Multi-level nested `sin`/`log` calls accumulate every inner domain
        // condition cleanly on the 2 MiB stack.
        let mut nested_log_src = String::from("x");
        for idx in 0..50_usize {
            let head = if idx % 2 == 0 { "log" } else { "sin" };
            nested_log_src = format!("{head}({nested_log_src})");
        }
        let fv_nested_log = FunctionValue::parse(&nested_log_src, empty.clone(), &mut c).unwrap();
        let raw_nested_log = parse(&nested_log_src, &mut c).unwrap();
        let fv_nested_log_from_term =
            FunctionValue::from_term(&raw_nested_log, empty.clone(), &mut c).unwrap();
        assert!(
            fv_nested_log
                .equals(&fv_nested_log_from_term, &mut c)
                .unwrap()
        );
        assert_eq!(top_level_conjuncts(fv_nested_log.condition()).len(), 25);

        let mut tight_call = context(wide.with_max_depth(120));
        let err = FunctionValue::parse(&call_src, empty.clone(), &mut tight_call).unwrap_err();
        assert_limit(&err, LimitField::Depth);

        // Deep `remove_negative_exponents` (depth 500 nested `sin(...(x/x)...)`):
        // strips `x/x` at the bottom to `1` and hoists `x != 0`.
        let mut witness_src = String::from("x/x");
        let mut expected_src = String::from("1");
        for _ in 0..500_usize {
            witness_src = format!("sin({witness_src})");
            expected_src = format!("sin({expected_src})");
        }
        let mut c = context(wide);
        let raw_deep = parse(&witness_src, &mut c).unwrap();
        let (clean, cond) = remove_negative_exponents(&raw_deep, &mut c).unwrap();
        assert_term_eq(&clean, &expected_src, &mut c);
        assert_cond_eq(&cond, "x != 0", &mut c);

        // Idempotence at depth 500.
        let (clean2, cond2) = remove_negative_exponents(&clean, &mut c).unwrap();
        assert!(clean2.equals(&clean, &mut c).unwrap());
        assert_eq!(is_truth(&cond2), Some(true));
    });
}

// ---------------------------------------------------------------------------
// 9. Seeded deterministic random runs: no panics, idempotence, rollback

const RANDOM_FUNCTIONS_SEED: u64 = 0x5EED_0000_0000_0203;

fn build_random_expr_source(seq: &mut Sequence, depth: usize) -> String {
    let syms = ["x", "y", "z", "n"];
    if depth == 0 {
        return match seq.index(7) {
            0 => seq.next_in(-3, 3).to_string(),
            1 => String::from("pi"),
            2 => String::from("i"),
            3 => String::from("x/x"),
            4 => String::from("0*x^(-1)"),
            _ => String::from(*seq.pick(&syms)),
        };
    }

    match seq.index(8) {
        0 => {
            let a = build_random_expr_source(seq, depth - 1);
            let b = build_random_expr_source(seq, depth - 1);
            format!("({a}) + ({b})")
        }
        1 => {
            let a = build_random_expr_source(seq, depth - 1);
            let b = build_random_expr_source(seq, depth - 1);
            format!("({a}) * ({b})")
        }
        2 => {
            let base = build_random_expr_source(seq, depth - 1);
            let exp = *seq.pick(&[-2_i64, -1, 0, 1, 2]);
            format!("({base})^({exp})")
        }
        3 => {
            let fname = *seq.pick(&[
                "sin", "cos", "tan", "asin", "acos", "atan", "exp", "log", "sqrt", "abs",
            ]);
            let arg = build_random_expr_source(seq, depth - 1);
            format!("{fname}({arg})")
        }
        4 => {
            let arg = build_random_expr_source(seq, depth - 1);
            let deg = *seq.pick(&["1", "2", "3", "n", "0"]);
            format!("rootn({arg}, {deg})")
        }
        5 => {
            let cond = *seq.pick(&[
                "x > 0",
                "x == 0",
                "1/x > 0",
                "true",
                "false",
                "not(x/x == y)",
                "or(x == 0, log(x) > 0)",
            ]);
            let a = build_random_expr_source(seq, depth - 1);
            let b = if seq.index(4) == 0 {
                String::from("undefined")
            } else {
                build_random_expr_source(seq, depth - 1)
            };
            format!("piecewise({cond}, {a}, {b})")
        }
        6 => {
            let inner = build_random_expr_source(seq, depth - 1);
            let ord = *seq.pick(&["0", "1", "2"]);
            format!("derivative({inner}, x, {ord})")
        }
        _ => {
            let target = build_random_expr_source(seq, depth - 1);
            let rhs = build_random_expr_source(seq, depth - 1);
            format!("substitute({target}, x = {rhs})")
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum RandomOutcome {
    Ok {
        term: String,
        cond: String,
        storage: Storage,
    },
    Err(ErrorKind, Option<LimitId>),
}

fn run_random_function_case(index: u64) -> (RandomOutcome, bool, u64) {
    let mut seq = Sequence::new(RANDOM_FUNCTIONS_SEED + index);
    let src = build_random_expr_source(&mut seq, 2);

    let mut scope_ctx = default_context();
    let mut scope = Assumptions::new();
    for sym in ["x", "y"] {
        if seq.index(2) == 0 {
            let prop = *seq.pick(&[Property::Real, Property::Positive, Property::Nonzero]);
            if let Ok(next) = scope.with(sym, prop, true, &mut scope_ctx) {
                scope = next;
            }
        }
    }

    let limits = match seq.index(5) {
        0 => Limits::new().with_max_work(u64::try_from(seq.next_in(5, 80)).unwrap()),
        1 => Limits::new().with_max_nodes(u64::try_from(seq.next_in(4, 40)).unwrap()),
        _ => Limits::new(),
    };

    let held = Storage::new(1, 8);
    let mut ctx = context(limits);
    let temp = ctx.reserve(held).ok();
    let retained_before = ctx.retained();

    let res = FunctionValue::parse(&src, scope.clone(), &mut ctx);
    let retained_ok = ctx.retained() == retained_before;
    let work = ctx.work_used();
    if let Some(guard) = temp {
        ctx.release(guard);
    }

    let outcome = match res {
        Ok(fv) => {
            let mut check_ctx = default_context();
            let expected_storage = fv
                .term()
                .storage()
                .saturating_add(fv.condition().storage())
                .saturating_add(fv.assumptions().storage());
            assert_eq!(fv.storage(), expected_storage);
            assert!(fv.equals(&fv, &mut check_ctx).unwrap());

            // Output term is already witness-clean, so `remove_negative_exponents`
            // is idempotent with condition `true`.
            let (t2, c2) = remove_negative_exponents(fv.term(), &mut check_ctx).unwrap();
            assert!(t2.equals(fv.term(), &mut check_ctx).unwrap());
            assert_eq!(is_truth(&c2), Some(true));

            RandomOutcome::Ok {
                term: fv.display(&mut check_ctx).unwrap(),
                cond: fv.condition().display(&mut check_ctx).unwrap(),
                storage: fv.storage(),
            }
        }
        Err(err) => {
            assert_ne!(
                err.kind(),
                ErrorKind::Fault(FaultKind::Internal),
                "internal fault on case {index} (`{src}`): {err}"
            );
            RandomOutcome::Err(err.kind(), err.exceeded().map(|e| e.id().clone()))
        }
    };

    (outcome, retained_ok, work)
}

#[test]
fn seeded_random_function_values_and_witness_removal_never_panic() {
    let mut ok_count = 0_u64;
    let mut domain_errs = 0_u64;
    let mut div_zero_errs = 0_u64;
    let mut limit_errs = 0_u64;

    for index in 0..250_u64 {
        let attempt = catch_unwind(|| run_random_function_case(index));
        assert!(attempt.is_ok(), "random function case {index} panicked");
        let (outcome, retained_ok, work) = attempt.unwrap();
        assert!(retained_ok, "case {index}: retained storage drifted");

        // Deterministic replay produces identical outcome and work count.
        let (replay, _, replay_work) = run_random_function_case(index);
        assert_eq!(replay, outcome, "case {index}: non-deterministic outcome");
        assert_eq!(replay_work, work, "case {index}: non-deterministic work");

        match outcome {
            RandomOutcome::Ok { .. } => ok_count += 1,
            RandomOutcome::Err(ErrorKind::Fault(FaultKind::OutsideDomain), _) => domain_errs += 1,
            RandomOutcome::Err(ErrorKind::Fault(FaultKind::DivisionByZero), _) => {
                div_zero_errs += 1
            }
            RandomOutcome::Err(ErrorKind::ResourceLimit, _) => limit_errs += 1,
            RandomOutcome::Err(ErrorKind::Fault(FaultKind::NonIntegerExponent), _) => {}
            RandomOutcome::Err(kind, limit) => {
                panic!("case {index}: unexpected error {kind:?} ({limit:?})");
            }
        }
    }

    assert!(ok_count > 0);
    assert!(domain_errs > 0);
    assert!(div_zero_errs > 0);
    assert!(limit_errs > 0);
}

// ---------------------------------------------------------------------------
// 10. Call-constructor and registry verification via `fexpr`

#[test]
fn fexpr_calls_pass_through_term_call_constructor_and_registry() {
    let c = &mut default_context();

    let registered_cases = [
        ("sin(x)", "sin", 1_usize),
        ("cos(x)", "cos", 1),
        ("tan(x)", "tan", 1),
        ("asin(x)", "asin", 1),
        ("acos(x)", "acos", 1),
        ("atan(x)", "atan", 1),
        ("exp(x)", "exp", 1),
        ("log(x)", "log", 1),
        ("sqrt(x)", "sqrt", 1),
        ("rootn(x, 3)", "rootn", 2),
        ("abs(x)", "abs", 1),
    ];
    for (src, head, arity) in registered_cases {
        let outcome = execute(&Request::new("fexpr", "", src), c);
        let Ok(Settled::Value(Answer::FunctionValue(fv))) = outcome.result() else {
            panic!("expected FunctionValue for `{src}`");
        };
        assert_eq!(fv.term().kind(), TermKind::Call, "{src}");
        assert_eq!(fv.term().call_class(), Some(CallClass::Registered), "{src}");
        assert_eq!(fv.term().as_call(), Some(head), "{src}");
        assert_eq!(fv.term().children().len(), arity, "{src}");
    }

    for constant_name in ["pi", "i"] {
        let outcome = execute(&Request::new("fexpr", "", constant_name), c);
        let Ok(Settled::Value(Answer::FunctionValue(fv))) = outcome.result() else {
            panic!("expected FunctionValue for `{constant_name}`");
        };
        assert_eq!(fv.term().kind(), TermKind::Constant, "{constant_name}");
        assert_eq!(fv.term().as_constant(), Some(constant_name));
    }

    // Canonical call-constructor reductions through `fexpr`.
    for (src, expected_term) in [
        ("sin(pi/2)", "1"),
        ("sin(0)", "0"),
        ("cos(pi)", "-1"),
        ("rootn(x, 2)", "sqrt(x)"),
        ("rootn(x, 1)", "x"),
        ("abs(abs(x))", "abs(x)"),
        ("sin(-x)", "-sin(x)"),
        ("cos(-x)", "cos(x)"),
    ] {
        let outcome = execute(&Request::new("fexpr", "", src), c);
        let Ok(Settled::Value(Answer::FunctionValue(fv))) = outcome.result() else {
            panic!("expected FunctionValue for `{src}`");
        };
        assert_term_eq(fv.term(), expected_term, c);
        assert_cond_eq(fv.condition(), "true", c);
    }

    // `rootn(x, 2)` produces a registered `sqrt` call; `rootn(x, 1)` reduces to symbol `x`.
    let out_sqrt = execute(&Request::new("fexpr", "", "rootn(x, 2)"), c);
    let Ok(Settled::Value(Answer::FunctionValue(fv_sqrt))) = out_sqrt.result() else {
        panic!("expected FunctionValue");
    };
    assert_eq!(fv_sqrt.term().kind(), TermKind::Call);
    assert_eq!(fv_sqrt.term().call_class(), Some(CallClass::Registered));
    assert_eq!(fv_sqrt.term().as_call(), Some("sqrt"));

    let out_x = execute(&Request::new("fexpr", "", "rootn(x, 1)"), c);
    let Ok(Settled::Value(Answer::FunctionValue(fv_x))) = out_x.result() else {
        panic!("expected FunctionValue");
    };
    assert_eq!(fv_x.term().kind(), TermKind::Symbol);
}

// ---------------------------------------------------------------------------
// 11. Representative `fexpr`, `simplify`, and `eval` inputs: limits, cancellation, rollback

#[test]
fn representative_fexpr_and_simplify_inputs_limits_and_cancellation() {
    let find_min_limit = |req: &Request, mut hi: u64, make_limits: &dyn Fn(u64) -> Limits| -> u64 {
        let mut lo = 0_u64;
        while lo + 1 < hi {
            let mid = lo + (hi - lo) / 2;
            let mut c = context(make_limits(mid));
            if execute(req, &mut c).result().is_ok() {
                hi = mid;
            } else {
                lo = mid;
            }
        }
        hi
    };

    let b_cases = [
        (
            "fexpr-calls-scope",
            Request::new("fexpr", "", "log(x) + sin(pi/6) + rootn(x, 3)")
                .with_operand("scope", "x: positive"),
            "answer\t0\t0\t0\tfunction-value\tlog(x) + rootn(x, 3) + sin(1/6*pi)\tx != 0\tx: positive\n",
        ),
        (
            "fexpr-piecewise-witness",
            Request::new(
                "fexpr",
                "",
                "piecewise(and(x >= 0, x != 1), (x^2*x^-1)/(x - 1), undefined)",
            ),
            "answer\t0\t0\t0\tfunction-value\tx*(-1 + x)^(-1)\tand(x != 0, x != 1, x >= 0)\t-\n",
        ),
        (
            "fexpr-formal-nodes",
            Request::new(
                "fexpr",
                "",
                "derivative(sin(x), x, 2) + substitute(x^2 + y, x = 2, y = pi)",
            ),
            "answer\t0\t0\t0\tfunction-value\tderivative(sin(x), x, 2) + substitute(y + x^2, x = 2, y = pi)\tand(defined(derivative(sin(x), x, 2)), defined(substitute(y + x^2, x = 2, y = pi)))\t-\n",
        ),
        (
            "simplify-witness",
            Request::new("simplify", "", "2*sin(x + y) - sin(y + x) + x^2*x^-1 + i^3"),
            "value\t0\t0\t0\t-i + sin(x + y) + x^2*x^(-1)\n",
        ),
        (
            "eval-lazy-formal",
            Request::new(
                "eval",
                "",
                "piecewise(true, 7, 1/0) + substitute(x^2, x = 2) + i^2",
            ),
            "value\t0\t0\t0\t6 + substitute(x^2, x = 2)\n",
        ),
    ];

    let held = Storage::new(2, 16);

    for (id, req, expected_line) in b_cases {
        let req_snapshot = req.clone();

        // Baseline execution + serialization probes.
        let exec_probe = CountingProbe::never();
        let mut exec_ctx = observed_context(Limits::new(), &exec_probe);
        let outcome = execute(&req, &mut exec_ctx);
        assert!(outcome.result().is_ok(), "{id}: {:?}", outcome.result());
        let exact_work = exec_ctx.work_used();
        let k_exec = exec_probe.polls();
        assert!(exact_work > 0, "{id}: expected positive work");
        assert!(k_exec > 0 && k_exec <= 5_000, "{id}: k_exec={k_exec}");

        let ser_probe = CountingProbe::never();
        let mut ser_ctx = observed_context(Limits::new(), &ser_probe);
        let line_bytes = serialize(&outcome, &mut ser_ctx).unwrap();
        let line_text = String::from_utf8(line_bytes.clone()).unwrap();
        assert_eq!(line_text, expected_line, "{id}: serialized line mismatch");
        let exact_output_bytes = line_bytes.len() as u64;
        let k_ser = ser_probe.polls();
        assert_eq!(ser_ctx.output_used(), exact_output_bytes, "{id}");
        assert!(k_ser > 0 && k_ser <= 5_000, "{id}: k_ser={k_ser}");

        // Exact work boundary: exact passes, exact - 1 fails with `LimitField::Work`.
        let mut ok_work = context(Limits::new().with_max_work(exact_work));
        let g = ok_work.reserve(held).unwrap();
        assert!(
            execute(&req, &mut ok_work).result().is_ok(),
            "{id}: exact work"
        );
        assert_eq!(ok_work.retained(), held, "{id}");
        ok_work.release(g);

        let mut fail_work = context(Limits::new().with_max_work(exact_work - 1));
        let g = fail_work.reserve(held).unwrap();
        let fail_out = execute(&req, &mut fail_work);
        assert_limit(fail_out.result().as_ref().unwrap_err(), LimitField::Work);
        assert_eq!(fail_work.retained(), held, "{id}");
        assert_eq!(req, req_snapshot, "{id}");
        fail_work.release(g);

        // Exact peak nodes boundary: `min_nodes` passes, `min_nodes - 1` fails with `Nodes`.
        let min_nodes = find_min_limit(&req, Limits::new().max_nodes, &|n| {
            Limits::new().with_max_nodes(n)
        });
        assert!(min_nodes >= 2, "{id}: min_nodes={min_nodes}");
        let mut ok_nodes = context(Limits::new().with_max_nodes(min_nodes));
        assert!(
            execute(&req, &mut ok_nodes).result().is_ok(),
            "{id}: min_nodes"
        );
        let mut fail_nodes = context(Limits::new().with_max_nodes(min_nodes - 1));
        let fail_out = execute(&req, &mut fail_nodes);
        assert_limit(fail_out.result().as_ref().unwrap_err(), LimitField::Nodes);
        assert_eq!(fail_nodes.retained(), Storage::ZERO, "{id}");

        // Exact peak storage bytes boundary: `min_storage` passes, `min_storage - 1` fails.
        let min_storage = find_min_limit(&req, Limits::new().max_storage_bytes, &|b| {
            Limits::new().with_max_storage_bytes(b)
        });
        assert!(min_storage >= 2, "{id}: min_storage={min_storage}");
        let mut ok_storage = context(Limits::new().with_max_storage_bytes(min_storage));
        assert!(
            execute(&req, &mut ok_storage).result().is_ok(),
            "{id}: min_storage"
        );
        let mut fail_storage = context(Limits::new().with_max_storage_bytes(min_storage - 1));
        let fail_out = execute(&req, &mut fail_storage);
        assert_limit(
            fail_out.result().as_ref().unwrap_err(),
            LimitField::StorageBytes,
        );
        assert_eq!(fail_storage.retained(), Storage::ZERO, "{id}");

        // Exact output bytes boundary on `serialize`: exact passes, exact - 1 fails
        // with `OutputBytes` and zero partial output.
        let mut ok_out = context(Limits::new().with_max_output_bytes(exact_output_bytes));
        assert_eq!(serialize(&outcome, &mut ok_out).unwrap(), line_bytes);
        assert_eq!(ok_out.output_used(), exact_output_bytes);

        let mut fail_out_ctx = context(Limits::new().with_max_output_bytes(exact_output_bytes - 1));
        let err = serialize(&outcome, &mut fail_out_ctx).unwrap_err();
        assert_limit(&err, LimitField::OutputBytes);
        assert!(fail_out_ctx.output_used() < exact_output_bytes);

        // Inject cancellation at EVERY charge point `1..=k_exec` for `execute`.
        for k in 1..=k_exec {
            let probe = CountingProbe::after(k - 1);
            let mut cancel_ctx = observed_context(Limits::new(), &probe);
            let g = cancel_ctx.reserve(held).unwrap();
            let cancel_out = execute(&req, &mut cancel_ctx);
            let err = cancel_out.result().as_ref().unwrap_err();
            assert_eq!(err.kind(), ErrorKind::Cancelled, "{id}: exec cancel at {k}");
            assert_eq!(probe.polls(), k, "{id}: exec poll count at {k}");
            assert_eq!(cancel_ctx.retained(), held, "{id}: exec retained at {k}");
            assert_eq!(req, req_snapshot, "{id}: req mutated at {k}");
            cancel_ctx.release(g);
        }

        // Inject cancellation at EVERY charge point `1..=k_ser` for `serialize`.
        for k in 1..=k_ser {
            let probe = CountingProbe::after(k - 1);
            let mut cancel_ctx = observed_context(Limits::new(), &probe);
            let g = cancel_ctx.reserve(held).unwrap();
            let err = serialize(&outcome, &mut cancel_ctx).unwrap_err();
            assert_eq!(err.kind(), ErrorKind::Cancelled, "{id}: ser cancel at {k}");
            assert_eq!(probe.polls(), k, "{id}: ser poll count at {k}");
            assert_eq!(cancel_ctx.retained(), held, "{id}: ser retained at {k}");
            cancel_ctx.release(g);
        }
    }

    // Deep nested condition and deep call/`piecewise` on a 2 MiB thread stack.
    on_small_stack(|| {
        let wide = Limits::new()
            .with_max_depth(2_048)
            .with_max_work(50_000_000)
            .with_max_nodes(500_000)
            .with_max_storage_bytes(64 << 20)
            .with_max_input_bytes(1 << 20)
            .with_max_output_bytes(1 << 20);

        let deep_cond_req = Request::new(
            "fexpr",
            "",
            &format!(
                "piecewise({}x > 0{}, 1, 2)",
                "not(".repeat(1_000),
                ")".repeat(1_000)
            ),
        );
        let mut c = context(wide);
        let out = execute(&deep_cond_req, &mut c);
        assert!(
            out.result().is_ok(),
            "deep condition failed: {:?}",
            out.result()
        );
        let cond_bytes = serialize(&out, &mut context(wide)).unwrap();
        assert_eq!(cond_bytes.last(), Some(&b'\n'));

        // Exact depth boundary for the 1,000-level condition.
        let mut lo = 0_u64;
        let mut hi = 2_048_u64;
        while lo + 1 < hi {
            let mid = lo + (hi - lo) / 2;
            let mut probe_ctx = context(wide.with_max_depth(mid));
            if execute(&deep_cond_req, &mut probe_ctx).result().is_ok() {
                hi = mid;
            } else {
                lo = mid;
            }
        }
        let cond_min_depth = hi;
        assert!(cond_min_depth > 1_000, "cond_min_depth={cond_min_depth}");
        let mut tight_ctx = context(wide.with_max_depth(cond_min_depth - 1));
        let tight_out = execute(&deep_cond_req, &mut tight_ctx);
        let tight_err = tight_out.result().as_ref().unwrap_err();
        assert_limit(tight_err, LimitField::Depth);
        assert!(tight_err.frames().len().saturating_sub(1) <= 1);
        let fb = serialize(&tight_out, &mut default_context()).unwrap();
        assert_eq!(fb.last(), Some(&b'\n'));

        // Default `max_depth = 128` fails cleanly with `ResourceLimit(Depth)`.
        let mut def_ctx = default_context();
        let def_out = execute(&deep_cond_req, &mut def_ctx);
        let def_err = def_out.result().as_ref().unwrap_err();
        assert_limit(def_err, LimitField::Depth);
        assert!(def_err.frames().len().saturating_sub(1) <= 1);
        assert_eq!(def_ctx.retained(), Storage::ZERO);

        // Deep nested call + `piecewise` chain on the same 2 MiB stack.
        let mut deep_call = String::from("piecewise(x > 0, x, 1)");
        for idx in 0..400_usize {
            deep_call = if idx % 2 == 0 {
                format!("sin({deep_call})")
            } else {
                format!("cos({deep_call})")
            };
        }
        let deep_call_req = Request::new("fexpr", "", &deep_call);
        let mut c2 = context(wide);
        let out2 = execute(&deep_call_req, &mut c2);
        assert!(out2.result().is_ok(), "deep call failed");
        let call_bytes = serialize(&out2, &mut context(wide)).unwrap();
        assert_eq!(call_bytes.last(), Some(&b'\n'));

        let mut def_call_ctx = default_context();
        let def_call_out = execute(&deep_call_req, &mut def_call_ctx);
        let def_call_err = def_call_out.result().as_ref().unwrap_err();
        assert_limit(def_call_err, LimitField::Depth);
        assert!(def_call_err.frames().len().saturating_sub(1) <= 1);
        assert_eq!(def_call_ctx.retained(), Storage::ZERO);
    });
}

// ---------------------------------------------------------------------------
// 12. Scoped refinement (`FunctionValue::refine`), termination, and properties

fn scope_or_empty(spec: &str, ctx: &mut Context) -> Assumptions {
    if spec.is_empty() {
        Assumptions::new()
    } else {
        parse_scope(spec, ctx).unwrap()
    }
}

fn assert_refine_term(actual: &Term, expected_src: &str, ctx: &mut Context, case_index: usize) {
    let expected = parse(expected_src, ctx).unwrap();
    assert!(
        actual.equals(&expected, ctx).unwrap(),
        "refined term mismatch at case={case_index}"
    );
}

fn assert_refine_cond(actual: &Term, expected_src: &str, ctx: &mut Context, case_index: usize) {
    let expected = parse_condition(expected_src, ctx).unwrap();
    assert!(
        actual.equals(&expected, ctx).unwrap(),
        "refined condition mismatch at case={case_index}"
    );
}

fn assert_refine_value(
    fv: &FunctionValue,
    expected_term: &str,
    expected_cond: &str,
    ctx: &mut Context,
    case_index: usize,
) {
    assert_refine_term(fv.term(), expected_term, ctx, case_index);
    assert_refine_cond(fv.condition(), expected_cond, ctx, case_index);
}

fn assert_fault_kind(err: &Error, expected: FaultKind, case_index: usize) {
    assert!(
        err.kind() == ErrorKind::Fault(expected),
        "unexpected fault kind at case={case_index}"
    );
}

fn assert_limit_field(err: &Error, expected: LimitField, case_index: usize) {
    assert!(
        err.kind() == ErrorKind::ResourceLimit
            && err
                .exceeded()
                .is_some_and(|ex| *ex.id() == LimitId::Field(expected)),
        "unexpected resource limit at case={case_index}"
    );
}

fn parse_and_refine(
    source: &str,
    scope: &Assumptions,
    ctx: &mut Context,
) -> Result<FunctionValue, Error> {
    let fv = FunctionValue::parse(source, Assumptions::new(), ctx)?;
    fv.refine(scope, ctx)
}

#[test]
fn scoped_refinement_rules_positive_and_negative_examples() {
    let c = &mut default_context();

    // Positive and negative examples covering all 13 scoped refinement rules:
    // sqrt_sq, log_exp, abs_nonneg, abs_nonpos, period_twopi, period_pi,
    // period_twopii, exp_log, sin_asin, cos_acos, tan_atan, condition_simplify,
    // and piecewise_refine.
    let ok_cases: [(&str, &str, &str, &str); 37] = [
        // sqrt_sq (positive & negative)
        ("x: real", "sqrt(x^2)", "abs(x)", "true"),
        ("x: positive", "rootn(x^2, 2)", "x", "true"),
        ("", "sqrt(x^2)", "sqrt(x^2)", "true"),
        ("x: real", "sqrt(x^4)", "sqrt(x^4)", "true"),
        // log_exp (positive & negative)
        ("x: real", "log(exp(x))", "x", "true"),
        ("", "log(exp(pi*i))", "i*pi", "true"),
        ("", "log(exp(x))", "log(exp(x))", "true"),
        ("", "log(exp(4*i))", "log(exp(4*i))", "true"),
        // abs_nonneg (positive & negative)
        ("x: nonnegative", "abs(x)", "x", "true"),
        ("x: real", "abs(exp(x))", "exp(x)", "true"),
        ("x: real", "abs(x)", "abs(x)", "true"),
        ("", "abs(x)", "abs(x)", "true"),
        // abs_nonpos (positive & negative)
        ("x: nonpositive", "abs(x)", "-x", "true"),
        ("x: negative", "abs(x)", "-x", "true"),
        ("x: nonzero", "abs(x)", "abs(x)", "true"),
        // period_twopi (positive & negative)
        ("", "sin(x + 2*pi)", "sin(x)", "true"),
        ("", "cos(-x - 3*pi)", "cos(pi + x)", "true"),
        ("", "sin(x + pi)", "sin(pi + x)", "true"),
        ("", "cos(x + pi)", "cos(pi + x)", "true"),
        // period_pi (positive & negative)
        ("", "tan(x + pi)", "tan(x)", "cos(pi + x) != 0"),
        ("", "tan(x + 2*pi)", "tan(x)", "cos(x) != 0"),
        (
            "",
            "tan(-x + 3*pi/2)",
            "tan(1/2*pi - x)",
            "cos(1/2*pi + x) != 0",
        ),
        (
            "",
            "tan(x + pi/2)",
            "tan(1/2*pi + x)",
            "cos(1/2*pi + x) != 0",
        ),
        // period_twopii (positive & negative)
        ("", "exp(x + 2*pi*i)", "exp(x)", "true"),
        ("", "exp(2*pi*i)", "1", "true"),
        ("", "exp(x + pi*i)", "exp(x + i*pi)", "true"),
        // exp_log (positive)
        ("", "exp(log(x))", "x", "x != 0"),
        ("x: positive", "exp(log(x))", "x", "true"),
        // sin_asin (positive & negative)
        ("", "sin(asin(x))", "x", "and(x <= 1, x >= -1, is_real(x))"),
        ("x: real", "sin(asin(x))", "x", "and(x <= 1, x >= -1)"),
        // cos_acos (positive & negative)
        ("", "cos(acos(x))", "x", "and(x <= 1, x >= -1, is_real(x))"),
        ("x: real", "cos(acos(x))", "x", "and(x <= 1, x >= -1)"),
        // tan_atan (positive & negative)
        ("", "tan(atan(x))", "x", "is_real(x)"),
        ("x: real", "tan(atan(x))", "x", "true"),
        // condition_simplify (positive & negative)
        ("x: positive", "log(x)", "log(x)", "true"),
        ("x: positive", "asin(x)", "asin(x)", "x <= 1"),
        ("", "log(x)", "log(x)", "x != 0"),
    ];

    for (idx, (scope_src, input, want_term, want_cond)) in ok_cases.iter().enumerate() {
        let scope = scope_or_empty(scope_src, c);
        let refined = parse_and_refine(input, &scope, c).unwrap();
        assert_refine_value(&refined, want_term, want_cond, c, idx);
    }

    // Negative reverse compositions for sin_asin, cos_acos, tan_atan.
    let x_real = parse_scope("x: real", c).unwrap();
    for (idx, (input, want_term, want_cond)) in [
        (
            "asin(sin(x))",
            "asin(sin(x))",
            "and(sin(x) <= 1, sin(x) >= -1)",
        ),
        (
            "acos(cos(x))",
            "acos(cos(x))",
            "and(cos(x) <= 1, cos(x) >= -1)",
        ),
        ("atan(tan(x))", "atan(tan(x))", "cos(x) != 0"),
    ]
    .iter()
    .enumerate()
    {
        let refined = parse_and_refine(input, &x_real, c).unwrap();
        assert_refine_value(&refined, want_term, want_cond, c, 100 + idx);
    }

    // piecewise_refine (branch selection true/false, equal-branch collapse, and negative).
    for (idx, (scope_src, input, want_term, want_cond)) in [
        (
            "x: positive",
            "piecewise(x > 0, sqrt(x^2), abs(x))",
            "x",
            "true",
        ),
        ("x: negative", "piecewise(x > 0, x, abs(x))", "-x", "true"),
        (
            "x: real",
            "piecewise(x > 0, sqrt(x^2), abs(x))",
            "abs(x)",
            "true",
        ),
        (
            "x: real",
            "piecewise(x > 0, x, -x)",
            "piecewise(x > 0, x, -x)",
            "true",
        ),
    ]
    .iter()
    .enumerate()
    {
        let scope = scope_or_empty(scope_src, c);
        let refined = parse_and_refine(input, &scope, c).unwrap();
        assert_refine_value(&refined, want_term, want_cond, c, 200 + idx);
    }

    // Refuted conditions (exp_log and condition_simplify negative examples).
    let x_zero = parse_scope("x: zero", c).unwrap();
    for (idx, input) in ["exp(log(x))", "log(x)"].iter().enumerate() {
        let err = parse_and_refine(input, &x_zero, c).unwrap_err();
        assert_fault_kind(&err, FaultKind::OutsideDomain, 300 + idx);
    }
}

#[test]
fn term_call_and_fexpr_never_apply_scoped_or_domain_changing_rules() {
    let c = &mut default_context();

    // `Term::call` must never apply periodic shifts, sqrt_sq, log_exp, modulus
    // sign rules, or domain-preserving inverse compositions.
    let call_cases: [(&str, &str, &str); 13] = [
        ("sin", "x + 2*pi", "sin(2*pi + x)"),
        ("cos", "x + 2*pi", "cos(2*pi + x)"),
        ("tan", "x + pi", "tan(pi + x)"),
        ("exp", "x + 2*pi*i", "exp(2*i*pi + x)"),
        ("exp", "2*pi*i", "exp(2*i*pi)"),
        ("sqrt", "x^2", "sqrt(x^2)"),
        ("log", "exp(x)", "log(exp(x))"),
        ("log", "exp(pi*i)", "log(exp(i*pi))"),
        ("abs", "x", "abs(x)"),
        ("exp", "log(x)", "exp(log(x))"),
        ("sin", "asin(x)", "sin(asin(x))"),
        ("cos", "acos(x)", "cos(acos(x))"),
        ("tan", "atan(x)", "tan(atan(x))"),
    ];
    for (idx, (head, arg_src, expected_src)) in call_cases.iter().enumerate() {
        let arg = parse(arg_src, c).unwrap();
        let built = Term::call(head, &[arg], c).unwrap();
        assert_refine_term(&built, expected_src, c, idx);
        assert!(
            built.kind() == TermKind::Call && built.as_call() == Some(*head),
            "Term::call unexpectedly reduced at case={idx}"
        );
    }

    // `FunctionValue::parse`, `FunctionValue::from_term`, and `fexpr` never
    // apply any scoped or domain-changing rule, even with a non-empty scope.
    let fexpr_cases: [(&str, &str, &str); 14] = [
        ("sin(x + 2*pi)", "sin(2*pi + x)", "true"),
        ("cos(x + 2*pi)", "cos(2*pi + x)", "true"),
        ("tan(x + pi)", "tan(pi + x)", "cos(pi + x) != 0"),
        ("exp(x + 2*pi*i)", "exp(2*i*pi + x)", "true"),
        ("exp(2*pi*i)", "exp(2*i*pi)", "true"),
        ("sqrt(x^2)", "sqrt(x^2)", "true"),
        ("log(exp(x))", "log(exp(x))", "exp(x) != 0"),
        ("log(exp(pi*i))", "log(exp(i*pi))", "exp(i*pi) != 0"),
        ("abs(x)", "abs(x)", "true"),
        ("exp(log(x))", "exp(log(x))", "x != 0"),
        (
            "sin(asin(x))",
            "sin(asin(x))",
            "and(x <= 1, x >= -1, is_real(x))",
        ),
        (
            "cos(acos(x))",
            "cos(acos(x))",
            "and(x <= 1, x >= -1, is_real(x))",
        ),
        (
            "tan(atan(x))",
            "tan(atan(x))",
            "and(cos(atan(x)) != 0, is_real(x))",
        ),
        (
            "piecewise(x > 0, sqrt(x^2), abs(x))",
            "piecewise(x > 0, sqrt(x^2), abs(x))",
            "or(x > 0, not(x > 0))",
        ),
    ];

    for scope_src in ["x: positive", "x: negative", "x: real"] {
        let scope = parse_scope(scope_src, c).unwrap();
        for (idx, (src, expected_term, expected_cond)) in fexpr_cases.iter().enumerate() {
            let parsed = FunctionValue::parse(src, scope.clone(), c).unwrap();
            assert_refine_value(&parsed, expected_term, expected_cond, c, idx);
            assert!(parsed.assumptions() == &scope);

            let raw = parse(src, c).unwrap();
            let from_term = FunctionValue::from_term(&raw, scope.clone(), c).unwrap();
            assert!(
                from_term.equals(&parsed, c).unwrap(),
                "from_term disagreed with parse at case={idx}"
            );

            let req = Request::new("fexpr", "", src).with_operand("scope", scope_src);
            let outcome = execute(&req, c);
            let Ok(Settled::Value(Answer::FunctionValue(cmd_fv))) = outcome.result() else {
                panic!("fexpr failed at case={idx}");
            };
            assert!(
                cmd_fv.equals(&parsed, c).unwrap(),
                "fexpr disagreed with parse at case={idx}"
            );
        }
    }
}

#[test]
fn principal_strip_log_exp_handles_branch_cut_and_rejects_unproved() {
    let c = &mut default_context();

    let cases: [(&str, &str, &str); 13] = [
        // Exact principal strip `-pi < Im(u) <= pi`.
        ("x: real", "log(exp(x))", "x"),
        ("x: real", "log(exp(x + i*pi))", "x + i*pi"),
        ("", "log(exp(pi*i))", "i*pi"),
        // Lower branch cut `-pi*i` shifts by `+2*pi*i` to `+i*pi`, never `-i*pi`.
        ("", "log(exp(-pi*i))", "i*pi"),
        ("x: real", "log(exp(x - i*pi))", "x + i*pi"),
        // `2*pi*i` shifts to `0`, then `exp(0) = 1` and `log(1) = 0`.
        ("", "log(exp(2*pi*i))", "0"),
        // Interior negative imaginary part `-1/2*i*pi` in `(-pi, pi]`.
        ("x: real", "log(exp(x - 1/2*i*pi))", "x - 1/2*i*pi"),
        // `3/2*i*pi` shifts to `-1/2*i*pi` via `period_twopii`, then `log_exp`.
        ("", "log(exp(3/2*i*pi))", "-1/2*i*pi"),
        ("x: real", "log(exp(x + 3/2*i*pi))", "x - 1/2*i*pi"),
        // Unproved or non-pi-multiple imaginary parts stay unreduced.
        ("", "log(exp(4*i))", "log(exp(4*i))"),
        ("", "log(exp(x))", "log(exp(x))"),
        ("x: real, y: real", "log(exp(x + i*y))", "log(exp(x + i*y))"),
        ("", "log(exp(x + i*pi))", "log(exp(x + i*pi))"),
    ];

    for (idx, (scope_src, input, want_term)) in cases.iter().enumerate() {
        let scope = scope_or_empty(scope_src, c);
        let refined = parse_and_refine(input, &scope, c).unwrap();
        assert_refine_value(&refined, want_term, "true", c, idx);
    }

    // Explicitly verify `-pi*i` never yields `-i*pi` and `2*pi*i` never yields `2*i*pi`.
    let empty = Assumptions::new();
    let neg_cut = parse_and_refine("log(exp(-pi*i))", &empty, c).unwrap();
    let wrong_neg_cut = parse("-i*pi", c).unwrap();
    assert!(!neg_cut.term().equals(&wrong_neg_cut, c).unwrap());

    let two_pi_i = parse_and_refine("log(exp(2*pi*i))", &empty, c).unwrap();
    let wrong_two_pi_i = parse("2*i*pi", c).unwrap();
    assert!(!two_pi_i.term().equals(&wrong_two_pi_i, c).unwrap());
}

#[test]
fn keeps_left_domain_preserves_and_discharges_conditions_under_scope() {
    let c = &mut default_context();

    // All four domain-preserving inverse compositions across empty, real,
    // positive, and zero scopes.
    let ok_cases: [(&str, &str, &str, &str); 15] = [
        ("", "exp(log(x))", "x", "x != 0"),
        ("x: real", "exp(log(x))", "x", "x != 0"),
        ("x: positive", "exp(log(x))", "x", "true"),
        ("", "sin(asin(x))", "x", "and(x <= 1, x >= -1, is_real(x))"),
        ("x: real", "sin(asin(x))", "x", "and(x <= 1, x >= -1)"),
        ("x: positive", "sin(asin(x))", "x", "x <= 1"),
        ("x: zero", "sin(asin(x))", "x", "true"),
        ("", "cos(acos(x))", "x", "and(x <= 1, x >= -1, is_real(x))"),
        ("x: real", "cos(acos(x))", "x", "and(x <= 1, x >= -1)"),
        ("x: positive", "cos(acos(x))", "x", "x <= 1"),
        ("x: zero", "cos(acos(x))", "x", "true"),
        ("", "tan(atan(x))", "x", "is_real(x)"),
        ("x: real", "tan(atan(x))", "x", "true"),
        ("x: positive", "tan(atan(x))", "x", "true"),
        ("x: zero", "tan(atan(x))", "x", "true"),
    ];
    for (idx, (scope_src, input, want_term, want_cond)) in ok_cases.iter().enumerate() {
        let scope = scope_or_empty(scope_src, c);
        let refined = parse_and_refine(input, &scope, c).unwrap();
        assert_refine_value(&refined, want_term, want_cond, c, idx);
    }

    // `exp(log(x))` under `{x: zero}` refutes `x != 0` with `OutsideDomain`.
    let x_zero = parse_scope("x: zero", c).unwrap();
    let err = parse_and_refine("exp(log(x))", &x_zero, c).unwrap_err();
    assert_fault_kind(&err, FaultKind::OutsideDomain, 99);

    // Reverse compositions never fire under any of the four scopes.
    for (s_idx, scope_src) in ["", "x: real", "x: positive", "x: zero"].iter().enumerate() {
        let scope = scope_or_empty(scope_src, c);
        for (i_idx, input) in ["asin(sin(x))", "acos(cos(x))", "atan(tan(x))"]
            .iter()
            .enumerate()
        {
            let refined = parse_and_refine(input, &scope, c).unwrap();
            assert_refine_term(&refined.term().clone(), input, c, s_idx * 10 + i_idx);
        }
    }
}

const TERMINATION_CHECKLIST_OK: [(&str, &str, &str, &str); 39] = [
    ("x: real", "sqrt(x^2)", "abs(x)", "true"),
    ("", "sqrt(x^2)", "sqrt(x^2)", "true"),
    ("x: real", "sqrt(x^4)", "sqrt(x^4)", "true"),
    ("x: positive", "rootn(x^2, 2)", "x", "true"),
    ("x: negative", "sqrt(x^2)", "-x", "true"),
    ("x: nonnegative", "abs(x)", "x", "true"),
    ("x: nonpositive", "abs(x)", "-x", "true"),
    ("x: real", "abs(exp(x))", "exp(x)", "true"),
    ("x: real", "log(exp(x))", "x", "true"),
    ("x: real", "log(exp(x + i*pi))", "x + i*pi", "true"),
    ("", "log(exp(pi*i))", "i*pi", "true"),
    ("", "log(exp(-pi*i))", "i*pi", "true"),
    ("", "log(exp(2*pi*i))", "0", "true"),
    ("", "log(exp(4*i))", "log(exp(4*i))", "true"),
    ("", "log(exp(x))", "log(exp(x))", "true"),
    (
        "x: real, y: real",
        "log(exp(x + i*y))",
        "log(exp(x + i*y))",
        "true",
    ),
    ("", "sin(-x + 2*pi)", "-sin(x)", "true"),
    ("", "sin(-x + 3*pi/2)", "-sin(1/2*pi + x)", "true"),
    ("", "sin(-x + pi)", "sin(pi - x)", "true"),
    ("", "sin(-x - pi)", "-sin(pi + x)", "true"),
    ("", "cos(-x - 3*pi)", "cos(pi + x)", "true"),
    ("", "sin(-4*pi/3)", "sin(2/3*pi)", "true"),
    (
        "",
        "tan(-x + pi/2)",
        "tan(1/2*pi - x)",
        "cos(1/2*pi - x) != 0",
    ),
    (
        "",
        "tan(-x + 3*pi/2)",
        "tan(1/2*pi - x)",
        "cos(1/2*pi + x) != 0",
    ),
    ("", "exp(-x + 2*pi*i)", "exp(-x)", "true"),
    ("", "exp(x - 3*pi*i)", "exp(x + i*pi)", "true"),
    ("", "exp(log(x))", "x", "x != 0"),
    ("x: positive", "exp(log(x))", "x", "true"),
    ("", "sin(asin(x))", "x", "and(x <= 1, x >= -1, is_real(x))"),
    ("x: real", "cos(acos(x))", "x", "and(x <= 1, x >= -1)"),
    ("x: real", "tan(atan(x))", "x", "true"),
    (
        "x: real",
        "asin(sin(x))",
        "asin(sin(x))",
        "and(sin(x) <= 1, sin(x) >= -1)",
    ),
    (
        "x: real",
        "acos(cos(x))",
        "acos(cos(x))",
        "and(cos(x) <= 1, cos(x) >= -1)",
    ),
    ("x: real", "atan(tan(x))", "atan(tan(x))", "cos(x) != 0"),
    ("x: real, y: real", "exp(x)*exp(y)", "exp(x)*exp(y)", "true"),
    (
        "x: positive",
        "sin(2*pi + exp(log(sqrt(x^2))))",
        "sin(x)",
        "true",
    ),
    (
        "x: positive",
        "piecewise(x > 0, sqrt(x^2), abs(x))",
        "x",
        "true",
    ),
    (
        "x: real",
        "piecewise(x > 0, sqrt(x^2), abs(x))",
        "abs(x)",
        "true",
    ),
    (
        "x: positive, y: positive",
        "derivative(sin(x + 2*pi), x, 1) + substitute(sqrt(x^2), x = y)",
        "derivative(sin(2*pi + x), x, 1) + substitute(sqrt(x^2), x = y)",
        "and(defined(derivative(sin(2*pi + x), x, 1)), defined(substitute(sqrt(x^2), x = y)))",
    ),
];

#[test]
fn frozen_40_termination_inputs_terminate_with_expected_results() {
    let mut setup = default_context();

    for (idx, (scope_src, input, want_term, want_cond)) in
        TERMINATION_CHECKLIST_OK.iter().enumerate()
    {
        let scope = scope_or_empty(scope_src, &mut setup);
        let fv = FunctionValue::parse(input, Assumptions::new(), &mut setup).unwrap();
        let mut refine_ctx = default_context();
        let refined = fv.refine(&scope, &mut refine_ctx).unwrap();
        assert!(
            refine_ctx.work_used() > 0,
            "expected positive work at case={}",
            idx + 1
        );
        assert_refine_value(&refined, want_term, want_cond, &mut setup, idx + 1);

        let term_text = refined.display(&mut setup).unwrap();
        let cond_text = refined.condition().display(&mut setup).unwrap();
        assert!(
            term_text == *want_term,
            "canonical display mismatch at case={} len={}",
            idx + 1,
            term_text.len()
        );
        assert!(
            cond_text == *want_cond,
            "canonical condition mismatch at case={} len={}",
            idx + 1,
            cond_text.len()
        );
    }

    // Checklist item 40: refuted domain condition fails with `Fault(OutsideDomain)`.
    let x_zero = parse_scope("x: zero", &mut setup).unwrap();
    let fv_log = FunctionValue::parse("log(x)", Assumptions::new(), &mut setup).unwrap();
    let mut refine_ctx = default_context();
    let err = fv_log.refine(&x_zero, &mut refine_ctx).unwrap_err();
    assert_fault_kind(&err, FaultKind::OutsideDomain, 40);
}

const RANDOM_REFINE_SEED: u64 = 0x5EED_0000_0000_0209;

fn build_random_refine_source(seq: &mut Sequence, depth: usize) -> String {
    let leaves = [
        "x",
        "y",
        "-x",
        "x^2",
        "x + 2*pi",
        "-x + 3*pi/2",
        "x - pi",
        "x + 2*pi*i",
        "x - pi*i",
        "x + i*pi",
        "pi*i",
        "-pi*i",
        "2*pi*i",
        "1/2*pi",
        "4*i",
    ];
    if depth == 0 {
        return String::from(*seq.pick(&leaves));
    }

    match seq.index(10) {
        0 => {
            let a = build_random_refine_source(seq, depth - 1);
            let b = build_random_refine_source(seq, depth - 1);
            format!("({a}) + ({b})")
        }
        1 => {
            let a = build_random_refine_source(seq, depth - 1);
            let b = build_random_refine_source(seq, depth - 1);
            format!("({a}) * ({b})")
        }
        2 => {
            let fname = *seq.pick(&[
                "sin", "cos", "tan", "asin", "acos", "atan", "exp", "log", "sqrt", "abs",
            ]);
            let arg = build_random_refine_source(seq, depth - 1);
            format!("{fname}({arg})")
        }
        3 => {
            let arg = build_random_refine_source(seq, depth - 1);
            let deg = *seq.pick(&["1", "2", "3", "n"]);
            format!("rootn({arg}, {deg})")
        }
        4 => {
            // Inverse compositions and branch-cut patterns.
            let pair = *seq.pick(&[
                "exp(log(ARG))",
                "log(exp(ARG))",
                "sin(asin(ARG))",
                "cos(acos(ARG))",
                "tan(atan(ARG))",
                "asin(sin(ARG))",
                "sqrt((ARG)^2)",
                "abs(ARG)",
            ]);
            let arg = build_random_refine_source(seq, depth - 1);
            pair.replace("ARG", &arg)
        }
        5 => {
            // Periodic shifts with parity flips.
            let head = *seq.pick(&["sin", "cos", "tan", "exp"]);
            let shift = if head == "exp" {
                *seq.pick(&["2*pi*i", "-3*pi*i", "pi*i", "-pi*i"])
            } else {
                *seq.pick(&["2*pi", "-3*pi", "pi", "3*pi/2", "-pi/2"])
            };
            let arg = build_random_refine_source(seq, depth - 1);
            format!("{head}(({arg}) + ({shift}))")
        }
        6 => {
            let cond = *seq.pick(&["x > 0", "x >= 0", "x < 0", "y > 0", "is_real(x)", "x != 0"]);
            let then_b = build_random_refine_source(seq, depth - 1);
            let else_b = build_random_refine_source(seq, depth - 1);
            format!("piecewise({cond}, {then_b}, {else_b})")
        }
        7 => {
            let inner = build_random_refine_source(seq, depth - 1);
            let ord = *seq.pick(&["0", "1"]);
            format!("derivative({inner}, x, {ord})")
        }
        8 => {
            let target = build_random_refine_source(seq, depth - 1);
            let rhs = build_random_refine_source(seq, depth - 1);
            format!("substitute({target}, x = {rhs})")
        }
        _ => {
            let inner = build_random_refine_source(seq, depth - 1);
            format!("({inner})^2")
        }
    }
}

#[test]
fn refinement_is_deterministic_and_idempotent_across_double_runs() {
    let mut check_ctx = default_context();
    let empty = Assumptions::new();

    // Part 1: double-run determinism and idempotence on all 39 ok checklist cases.
    for (idx, (scope_src, input, _, _)) in TERMINATION_CHECKLIST_OK.iter().enumerate() {
        let scope = scope_or_empty(scope_src, &mut check_ctx);
        let fv = FunctionValue::parse(input, Assumptions::new(), &mut check_ctx).unwrap();

        let mut ctx_a = default_context();
        let run_a = fv.refine(&scope, &mut ctx_a).unwrap();
        let mut ctx_b = default_context();
        let run_b = fv.refine(&scope, &mut ctx_b).unwrap();

        assert!(
            run_a.equals(&run_b, &mut check_ctx).unwrap(),
            "double-run mismatch at checklist case={}",
            idx + 1
        );
        assert!(
            ctx_a.work_used() == ctx_b.work_used(),
            "double-run work mismatch at checklist case={}",
            idx + 1
        );

        let mut idem_empty_ctx = default_context();
        let idem_empty = run_a.refine(&empty, &mut idem_empty_ctx).unwrap();
        assert!(
            idem_empty.equals(&run_a, &mut check_ctx).unwrap(),
            "not idempotent under empty scope at checklist case={}",
            idx + 1
        );

        let mut idem_scope_ctx = default_context();
        let idem_scope = run_a.refine(&scope, &mut idem_scope_ctx).unwrap();
        assert!(
            idem_scope.equals(&run_a, &mut check_ctx).unwrap(),
            "not idempotent under active scope at checklist case={}",
            idx + 1
        );
    }

    // Part 2: 240 seeded deterministic compound expressions covering all 11
    // functions, signs, period shifts, piecewise, formal calls, and scopes.
    let scope_specs = [
        "",
        "x: real",
        "x: positive",
        "x: negative",
        "x: nonnegative",
        "x: nonpositive",
        "x: real, y: real",
        "x: positive, y: negative, n: positive, n: integer",
    ];
    let mut ok_cases = 0_u64;
    let mut err_cases = 0_u64;

    for index in 0..240_u64 {
        let attempt = catch_unwind(|| {
            let mut seq = Sequence::new(RANDOM_REFINE_SEED + index);
            let src = build_random_refine_source(&mut seq, 2);
            let scope_src = *seq.pick(&scope_specs);

            let mut setup = default_context();
            let scope = scope_or_empty(scope_src, &mut setup);
            let Ok(fv) = FunctionValue::parse(&src, Assumptions::new(), &mut setup) else {
                return (false, true);
            };

            let mut ctx_a = default_context();
            let res_a = fv.refine(&scope, &mut ctx_a);
            let mut ctx_b = default_context();
            let res_b = fv.refine(&scope, &mut ctx_b);

            assert!(
                ctx_a.work_used() == ctx_b.work_used(),
                "seeded work mismatch at index={index}"
            );

            match (res_a, res_b) {
                (Ok(a), Ok(b)) => {
                    assert!(
                        a.equals(&b, &mut setup).unwrap(),
                        "seeded double-run mismatch at index={index}"
                    );
                    let mut idem_ctx = default_context();
                    let idem = a.refine(&Assumptions::new(), &mut idem_ctx).unwrap();
                    assert!(
                        idem.equals(&a, &mut setup).unwrap(),
                        "seeded idempotence mismatch at index={index}"
                    );
                    let mut idem_s_ctx = default_context();
                    let idem_s = a.refine(&scope, &mut idem_s_ctx).unwrap();
                    assert!(
                        idem_s.equals(&a, &mut setup).unwrap(),
                        "seeded scoped idempotence mismatch at index={index}"
                    );
                    (true, false)
                }
                (Err(ea), Err(eb)) => {
                    assert!(
                        ea.kind() == eb.kind(),
                        "seeded error mismatch at index={index}"
                    );
                    assert!(
                        ea.kind() != ErrorKind::Fault(FaultKind::Internal),
                        "internal fault at index={index}"
                    );
                    (false, true)
                }
                _ => panic!("seeded ok/err disagreement at index={index}"),
            }
        });
        assert!(attempt.is_ok(), "seeded case panicked at index={index}");
        let (was_ok, was_err) = attempt.unwrap();
        if was_ok {
            ok_cases += 1;
        }
        if was_err {
            err_cases += 1;
        }
    }

    assert!(
        ok_cases >= 120,
        "expected >= 120 refined cases, got {ok_cases}"
    );
    assert!(ok_cases + err_cases == 240);
}

#[test]
fn refinement_preserves_domains_when_bypassing_parse_and_merging_scopes() {
    let c = &mut default_context();
    let empty = Assumptions::new();
    let x_real = parse_scope("x: real", c).unwrap();
    let x_pos = parse_scope("x: positive", c).unwrap();
    let x_neg = parse_scope("x: negative", c).unwrap();
    let y_neg = parse_scope("y: negative", c).unwrap();
    let n_pos_int = parse_scope("n: positive, n: integer", c).unwrap();
    let cond_true = parse_condition("true", c).unwrap();

    // 1. Bypassing `parse` via `FunctionValue::new` with a `true` condition
    //    must still emit and preserve left-side domain obligations.
    for (idx, (term_src, want_cond)) in [
        ("exp(log(x))", "x != 0"),
        ("sin(asin(x))", "and(x <= 1, x >= -1, is_real(x))"),
        ("cos(acos(x))", "and(x <= 1, x >= -1, is_real(x))"),
        ("tan(atan(x))", "is_real(x)"),
    ]
    .iter()
    .enumerate()
    {
        let raw_term = parse(term_src, c).unwrap();
        let fv = FunctionValue::new(raw_term, cond_true.clone(), empty.clone(), c).unwrap();
        let refined = fv.refine(&empty, c).unwrap();
        assert_refine_value(&refined, "x", want_cond, c, idx);
    }

    // 2. Non-total `or(1/x > 0, not(1/x > 0))` under `{x: real}` and
    //    `or(log(x) > 0, not(log(x) > 0))` under `{x: positive}` must NOT fold
    //    to `true` (domain-partial operands cannot be dropped by bivalent folding).
    let one = parse("1", c).unwrap();
    let non_total_inv = parse_condition("or(1/x > 0, not(1/x > 0))", c).unwrap();
    let fv_inv = FunctionValue::new(one.clone(), non_total_inv.clone(), x_real.clone(), c).unwrap();
    let ref_inv = fv_inv.refine(&empty, c).unwrap();
    assert!(
        ref_inv.condition().equals(&non_total_inv, c).unwrap(),
        "non-total 1/x bivalent condition must not fold to true"
    );
    assert!(is_truth(ref_inv.condition()).is_none());

    let non_total_log = parse_condition("or(log(x) > 0, not(log(x) > 0))", c).unwrap();
    let fv_log_or = FunctionValue::new(one, non_total_log.clone(), x_pos.clone(), c).unwrap();
    let ref_log_or = fv_log_or.refine(&empty, c).unwrap();
    assert!(
        ref_log_or.condition().equals(&non_total_log, c).unwrap(),
        "non-total log(x) bivalent condition must not fold to true"
    );

    // 3. `piecewise(x > 0, sqrt(x^2), abs(x))` and equal-branch collapse:
    //    preserves `or(x > 0, not(x > 0))` when `x` is unconstrained complex,
    //    and folds to `true` when `{x: real}`.
    let pw_parsed =
        FunctionValue::parse("piecewise(x > 0, sqrt(x^2), abs(x))", empty.clone(), c).unwrap();
    let pw_complex = pw_parsed.refine(&empty, c).unwrap();
    assert_refine_value(
        &pw_complex,
        "piecewise(x > 0, sqrt(x^2), abs(x))",
        "or(x > 0, not(x > 0))",
        c,
        10,
    );
    let pw_real = pw_parsed.refine(&x_real, c).unwrap();
    assert_refine_value(&pw_real, "abs(x)", "true", c, 11);

    let eq_pw_term = parse("piecewise(x > 0, abs(x), abs(x))", c).unwrap();
    let eq_pw_new = FunctionValue::new(eq_pw_term, cond_true.clone(), empty.clone(), c).unwrap();
    let eq_pw_complex = eq_pw_new.refine(&empty, c).unwrap();
    assert_refine_value(&eq_pw_complex, "abs(x)", "or(x > 0, not(x > 0))", c, 12);
    let eq_pw_real = eq_pw_new.refine(&x_real, c).unwrap();
    assert_refine_value(&eq_pw_real, "abs(x)", "true", c, 13);

    let raw_pw_term = parse("piecewise(x > 0, sqrt(x^2), abs(x))", c).unwrap();
    let raw_pw_new = FunctionValue::new(raw_pw_term, cond_true.clone(), empty.clone(), c).unwrap();
    let raw_pw_real = raw_pw_new.refine(&x_real, c).unwrap();
    assert_refine_value(&raw_pw_real, "abs(x)", "true", c, 14);

    // 4. `extra` scope merging: additive refinement, disjoint union, and
    //    contradiction detection.
    let fv_real_sq = FunctionValue::parse("sqrt(x^2)", x_real.clone(), c).unwrap();
    let merged_pos = fv_real_sq.refine(&x_pos, c).unwrap();
    assert_refine_value(&merged_pos, "x", "true", c, 20);
    assert!(merged_pos.assumptions() == &x_pos);

    let fv_two_vars = FunctionValue::parse("sqrt(x^2) + abs(y)", x_real.clone(), c).unwrap();
    let merged_two = fv_two_vars.refine(&y_neg, c).unwrap();
    assert_refine_value(&merged_two, "abs(x) - y", "true", c, 21);
    let expected_two_scope = parse_scope("x: real, y: negative", c).unwrap();
    assert!(merged_two.assumptions() == &expected_two_scope);

    let fv_pos = FunctionValue::parse("abs(x)", x_pos.clone(), c).unwrap();
    let err = fv_pos.refine(&x_neg, c).unwrap_err();
    assert_fault_kind(&err, FaultKind::ContradictoryAssumptions, 22);

    // 5. Sign-implied rational constant comparisons (direct and mirrored),
    //    positive integer `n >= 1`, and non-real `i > 0` preservation.
    let asin_pos = parse_and_refine("asin(x)", &x_pos, c).unwrap();
    assert_refine_value(&asin_pos, "asin(x)", "x <= 1", c, 30);

    let sin_asin_pos = parse_and_refine("sin(asin(x))", &x_pos, c).unwrap();
    assert_refine_value(&sin_asin_pos, "x", "x <= 1", c, 31);

    let x_sym = parse("x", c).unwrap();
    for (idx, (scope, cond_src, expected_cond)) in [
        (&x_pos, "-1 <= x", "true"),
        (&x_pos, "0 < x", "true"),
        (&x_neg, "1 >= x", "true"),
        (&n_pos_int, "n >= 1", "true"),
        (&n_pos_int, "1 <= n", "true"),
        (&n_pos_int, "n >= 2", "n >= 2"),
        (&empty, "i > 0", "i > 0"),
    ]
    .iter()
    .enumerate()
    {
        let cond = parse_condition(cond_src, c).unwrap();
        let fv = FunctionValue::new(x_sym.clone(), cond, (*scope).clone(), c).unwrap();
        let refined = fv.refine(&empty, c).unwrap();
        assert_refine_cond(refined.condition(), expected_cond, c, 40 + idx);
    }

    let rootn_pos_int = parse_and_refine("rootn(x, n)", &n_pos_int, c).unwrap();
    assert_refine_value(&rootn_pos_int, "rootn(x, n)", "true", c, 50);

    let imag_pw = parse_and_refine("piecewise(i > 0, 1, 2)", &empty, c).unwrap();
    assert_refine_value(
        &imag_pw,
        "piecewise(i > 0, 1, 2)",
        "or(i > 0, not(i > 0))",
        c,
        51,
    );

    // 6. Odd parity + inverse composition idempotence.
    for (idx, (scope, input, want_term, want_cond)) in [
        (
            &empty,
            "sin(-asin(x) + 2*pi)",
            "-x",
            "and(x <= 1, x >= -1, is_real(x))",
        ),
        (
            &x_real,
            "sin(-asin(x) + 2*pi)",
            "-x",
            "and(x <= 1, x >= -1)",
        ),
        (
            &empty,
            "tan(-atan(x) + pi)",
            "-x",
            "and(cos(pi - atan(x)) != 0, is_real(x))",
        ),
        (
            &x_real,
            "tan(-atan(x) + pi)",
            "-x",
            "cos(pi - atan(x)) != 0",
        ),
        (&empty, "tan(-atan(x) + 2*pi)", "-x", "is_real(x)"),
        (&x_real, "tan(-atan(x) + 2*pi)", "-x", "true"),
    ]
    .iter()
    .enumerate()
    {
        let refined = parse_and_refine(input, scope, c).unwrap();
        assert_refine_value(&refined, want_term, want_cond, c, 60 + idx);
        let again = refined.refine(&empty, c).unwrap();
        assert!(
            again.equals(&refined, c).unwrap(),
            "odd-parity inverse composition not idempotent at case={idx}"
        );
    }

    // 7. Newly exposed negative-exponent witness cancellation during refinement
    //    and strong-Kleene unselected-branch preservation under `{x: zero}`.
    let witness_pos = parse_and_refine("sqrt(x^2) * x^(-1)", &x_pos, c).unwrap();
    assert_refine_value(&witness_pos, "1", "true", c, 70);

    let witness_real = parse_and_refine("sqrt(x^2) * abs(x)^(-1)", &x_real, c).unwrap();
    assert_refine_value(&witness_real, "1", "abs(x) != 0", c, 71);

    let witness_exp_log = parse_and_refine("exp(log(x)) / x", &empty, c).unwrap();
    assert_refine_value(&witness_exp_log, "1", "x != 0", c, 72);

    let x_zero = parse_scope("x: zero", c).unwrap();
    let pw_unselected_log = parse_and_refine("piecewise(x > 0, log(x), 1)", &x_zero, c).unwrap();
    assert_refine_value(&pw_unselected_log, "1", "true", c, 73);

    let pw_selected_log_err =
        parse_and_refine("piecewise(x > 0, 1, log(x))", &x_zero, c).unwrap_err();
    assert_fault_kind(&pw_selected_log_err, FaultKind::OutsideDomain, 74);

    // 8. Negative-exponent comparison folding under sign scopes.
    let inv_gt_zero = parse_condition("1/x > 0", c).unwrap();
    let fv_inv_pos =
        FunctionValue::new(x_sym.clone(), inv_gt_zero.clone(), x_pos.clone(), c).unwrap();
    let ref_inv_pos = fv_inv_pos.refine(&empty, c).unwrap();
    assert_refine_value(&ref_inv_pos, "x", "true", c, 75);

    let fv_inv_neg = FunctionValue::new(x_sym.clone(), inv_gt_zero, x_neg, c).unwrap();
    let err_inv_neg = fv_inv_neg.refine(&empty, c).unwrap_err();
    assert_fault_kind(&err_inv_neg, FaultKind::OutsideDomain, 76);

    // 9. Erased-atom domain preservation (piecewise branch negative powers,
    //    partial registered calls, nested registry-range nonzero, formal calls).
    let pw_nested_div_abs = parse_and_refine(
        "piecewise(abs(piecewise(x > 0, 1, 1/y)) >= 0, 1, 2)",
        &x_real,
        c,
    )
    .unwrap();
    assert_refine_value(
        &pw_nested_div_abs,
        "1",
        "or(x > 0, and(y != 0, not(x > 0)))",
        c,
        77,
    );

    let pw_nested_div_complex = parse_and_refine(
        "piecewise(is_complex(piecewise(x > 0, 1, 1/y)), 1, 2)",
        &x_real,
        c,
    )
    .unwrap();
    assert_refine_value(
        &pw_nested_div_complex,
        "1",
        "or(x > 0, and(y != 0, not(x > 0)))",
        c,
        78,
    );

    let pw_nested_div_exp = parse_and_refine(
        "piecewise(exp(piecewise(x > 0, 1, 1/y)) != 0, 1, 2)",
        &x_real,
        c,
    )
    .unwrap();
    assert_refine_value(
        &pw_nested_div_exp,
        "1",
        "or(x > 0, and(y != 0, not(x > 0)))",
        c,
        79,
    );

    let one = parse("1", c).unwrap();
    let is_real_asin = parse_condition("is_real(asin(x))", c).unwrap();
    let ref_asin_dom = FunctionValue::new(one.clone(), is_real_asin, empty.clone(), c)
        .unwrap()
        .refine(&empty, c)
        .unwrap();
    assert_refine_value(
        &ref_asin_dom,
        "1",
        "and(x <= 1, x >= -1, is_real(x))",
        c,
        80,
    );

    let is_real_tan = parse_condition("is_real(tan(x))", c).unwrap();
    let ref_tan_dom = FunctionValue::new(one.clone(), is_real_tan, x_real.clone(), c)
        .unwrap()
        .refine(&empty, c)
        .unwrap();
    assert_refine_value(&ref_tan_dom, "1", "cos(x) != 0", c, 81);

    let cos_atan_tan = parse_condition("cos(atan(tan(x))) != 0", c).unwrap();
    let ref_cos_atan_tan = FunctionValue::new(one.clone(), cos_atan_tan, x_real.clone(), c)
        .unwrap()
        .refine(&empty, c)
        .unwrap();
    assert_refine_value(&ref_cos_atan_tan, "1", "cos(x) != 0", c, 82);

    let abs_log_ge = parse_condition("abs(log(x)) >= 0", c).unwrap();
    let ref_abs_log = FunctionValue::new(one.clone(), abs_log_ge, empty.clone(), c)
        .unwrap()
        .refine(&empty, c)
        .unwrap();
    assert_refine_value(&ref_abs_log, "1", "x != 0", c, 83);

    let is_complex_deriv = parse_condition("is_complex(derivative(x, x, 1))", c).unwrap();
    let ref_deriv_dom = FunctionValue::new(one.clone(), is_complex_deriv, empty.clone(), c)
        .unwrap()
        .refine(&empty, c)
        .unwrap();
    assert_refine_value(&ref_deriv_dom, "1", "defined(derivative(x, x, 1))", c, 84);

    // 10. Negative-exponent witness removal inside refined condition operands.
    let err_cond_witness_refuted =
        parse_and_refine("0 * log(sqrt(x^2) * x^(-1) - 1)", &x_pos, c).unwrap_err();
    assert_fault_kind(&err_cond_witness_refuted, FaultKind::OutsideDomain, 85);

    let pw_cond_witness =
        parse_and_refine("piecewise(sqrt(x^2) * x^(-1) == 1, 1, 2)", &x_pos, c).unwrap();
    assert_refine_value(&pw_cond_witness, "1", "true", c, 86);

    // 11. Strict negative-exponent survival on folded atoms under weak scopes,
    //     large-integer period shifts, negative pi/2 tangent boundary, non-rational
    //     pi multiples, and rootn/tan/piecewise non-totality in bivalent or.
    let is_real_inv = parse_condition("is_real(1/x)", c).unwrap();
    let ref_is_real_inv = FunctionValue::new(one.clone(), is_real_inv, x_real.clone(), c)
        .unwrap()
        .refine(&empty, c)
        .unwrap();
    assert_refine_value(&ref_is_real_inv, "1", "x != 0", c, 87);

    let inv_ne_zero = parse_condition("1/x != 0", c).unwrap();
    let ref_inv_ne_zero = FunctionValue::new(one.clone(), inv_ne_zero, empty.clone(), c)
        .unwrap()
        .refine(&empty, c)
        .unwrap();
    assert_refine_value(&ref_inv_ne_zero, "1", "x != 0", c, 88);

    let pw_inv_eq_zero = parse_and_refine("piecewise(1/x == 0, 1, 2)", &empty, c).unwrap();
    assert_refine_value(&pw_inv_eq_zero, "2", "x != 0", c, 89);

    let big_period =
        parse_and_refine("sin((100000000000000000000000000 + 1)/3 * pi)", &empty, c).unwrap();
    assert_refine_value(&big_period, "-sin(1/3*pi)", "true", c, 90);

    let tan_neg_half_pi = parse_and_refine("tan(x - pi/2)", &empty, c).unwrap();
    assert_refine_value(
        &tan_neg_half_pi,
        "-tan(1/2*pi - x)",
        "cos(1/2*pi - x) != 0",
        c,
        91,
    );

    let tan_i_neg_half_pi = parse_and_refine("tan(i - pi/2)", &empty, c).unwrap();
    assert_refine_value(
        &tan_i_neg_half_pi,
        "tan(i + 1/2*pi)",
        "cos(i - 1/2*pi) != 0",
        c,
        92,
    );

    let non_rat_sin = parse_and_refine("sin(x*pi)", &empty, c).unwrap();
    assert_refine_value(&non_rat_sin, "sin(pi*x)", "true", c, 93);

    let non_rat_exp = parse_and_refine("exp(x*i*pi)", &empty, c).unwrap();
    assert_refine_value(&non_rat_exp, "exp(i*pi*x)", "true", c, 94);

    for (biv_idx, cond_src) in [
        "or(rootn(x, n) > 0, not(rootn(x, n) > 0))",
        "or(tan(x) > 0, not(tan(x) > 0))",
        "or(piecewise(x > 0, x, -x) > 0, not(piecewise(x > 0, x, -x) > 0))",
    ]
    .iter()
    .enumerate()
    {
        let cond = parse_condition(cond_src, c).unwrap();
        let fv_biv = FunctionValue::new(x_sym.clone(), cond, x_real.clone(), c).unwrap();
        let ref_biv = fv_biv.refine(&empty, c).unwrap();
        assert!(
            is_truth(ref_biv.condition()).is_none(),
            "non-total bivalent or folded unexpectedly at idx={biv_idx}"
        );
    }

    // 12. Strong-Kleene connective domains inside erased `piecewise` guards
    //     and `substitute` binding RHS domains.
    let x_real_y_zero = parse_scope("x: real, y: zero", c).unwrap();
    let x_pos_y_zero = parse_scope("x: positive, y: zero", c).unwrap();
    let x_zero_y_zero = parse_scope("x: zero, y: zero", c).unwrap();
    let y_zero = parse_scope("y: zero", c).unwrap();

    let pw_or_log_src = "piecewise(abs(piecewise(or(x == 0, log(y) > 0), 1, 2)) >= 0, 1, 2)";
    let pw_or_log_rz = parse_and_refine(pw_or_log_src, &x_real_y_zero, c).unwrap();
    assert_refine_value(&pw_or_log_rz, "1", "x == 0", c, 95);

    let err_pw_or_log_pz = parse_and_refine(pw_or_log_src, &x_pos_y_zero, c).unwrap_err();
    assert_fault_kind(&err_pw_or_log_pz, FaultKind::OutsideDomain, 96);

    let pw_or_log_real = parse_and_refine(pw_or_log_src, &x_real, c).unwrap();
    let pw_or_log_real_term = pw_or_log_real.display(c).unwrap();
    assert!(
        pw_or_log_real_term == "1",
        "unexpected term at case=97 len={}",
        pw_or_log_real_term.len()
    );
    let pw_or_log_zz = pw_or_log_real.refine(&x_zero_y_zero, c).unwrap();
    assert_refine_value(&pw_or_log_zz, "1", "true", c, 97);

    let pw_or_div_src = "piecewise(abs(piecewise(or(x == 0, 1/y > 0), 1, 2)) >= 0, 1, 2)";
    let pw_or_div_rz = parse_and_refine(pw_or_div_src, &x_real_y_zero, c).unwrap();
    assert_refine_value(&pw_or_div_rz, "1", "x == 0", c, 98);

    let pw_or_div_zz = parse_and_refine(pw_or_div_src, &x_zero_y_zero, c).unwrap();
    assert_refine_value(&pw_or_div_zz, "1", "true", c, 99);

    let err_pw_or_div_pz = parse_and_refine(pw_or_div_src, &x_pos_y_zero, c).unwrap_err();
    assert_fault_kind(&err_pw_or_div_pz, FaultKind::OutsideDomain, 100);

    let pw_and_div_src = "piecewise(abs(piecewise(and(x == 0, 1/y > 0), 1, 2)) >= 0, 1, 2)";
    let pw_and_div_rz = parse_and_refine(pw_and_div_src, &x_real_y_zero, c).unwrap();
    let pw_and_div_term = pw_and_div_rz.display(c).unwrap();
    let pw_and_div_cond = pw_and_div_rz.condition().display(c).unwrap();
    assert!(
        pw_and_div_term == "1" && pw_and_div_cond.contains("not(x == 0)"),
        "unexpected and-connective refinement at case=101 len={}",
        pw_and_div_cond.len()
    );
    let pw_and_div_from_rz_pos = pw_and_div_rz.refine(&x_pos, c).unwrap();
    assert_refine_value(&pw_and_div_from_rz_pos, "1", "true", c, 101);
    let err_pw_and_div_from_rz_zero = pw_and_div_rz.refine(&x_zero, c).unwrap_err();
    assert_fault_kind(&err_pw_and_div_from_rz_zero, FaultKind::OutsideDomain, 101);

    let pw_and_div_pz = parse_and_refine(pw_and_div_src, &x_pos_y_zero, c).unwrap();
    assert_refine_value(&pw_and_div_pz, "1", "true", c, 102);

    let err_pw_and_div_zz = parse_and_refine(pw_and_div_src, &x_zero_y_zero, c).unwrap_err();
    assert_fault_kind(&err_pw_and_div_zz, FaultKind::OutsideDomain, 103);

    let sub_log_cond = parse_condition("is_complex(substitute(1, x = log(y)))", c).unwrap();
    let err_sub_log_zero = FunctionValue::new(one.clone(), sub_log_cond.clone(), y_zero, c)
        .unwrap()
        .refine(&empty, c)
        .unwrap_err();
    assert_fault_kind(&err_sub_log_zero, FaultKind::OutsideDomain, 104);

    let ref_sub_log = FunctionValue::new(one.clone(), sub_log_cond, empty.clone(), c)
        .unwrap()
        .refine(&empty, c)
        .unwrap();
    let ref_sub_log_term = ref_sub_log.display(c).unwrap();
    let ref_sub_log_cond = ref_sub_log.condition().display(c).unwrap();
    assert!(
        ref_sub_log_term == "1"
            && ref_sub_log_cond.contains("y != 0")
            && ref_sub_log_cond.contains("defined(substitute(1, x = log(y)))"),
        "missing substitute rhs or defined domain at case=105 len={}",
        ref_sub_log_cond.len()
    );

    let sub_opaque_target = parse_condition("is_complex(substitute(1/x, x = 1))", c).unwrap();
    let ref_sub_opaque = FunctionValue::new(one, sub_opaque_target, x_zero, c)
        .unwrap()
        .refine(&empty, c)
        .unwrap();
    assert_refine_value(
        &ref_sub_opaque,
        "1",
        "defined(substitute(x^(-1), x = 1))",
        c,
        106,
    );
}

#[test]
fn refinement_deep_nesting_on_a_2_mib_stack() {
    on_small_stack(|| {
        let wide = Limits::new()
            .with_max_depth(2_048)
            .with_max_work(50_000_000)
            .with_max_nodes(500_000)
            .with_max_storage_bytes(64 << 20)
            .with_max_input_bytes(1 << 20)
            .with_max_output_bytes(1 << 20);
        let mut c = context(wide);
        let empty = Assumptions::new();
        let x_pos = parse_scope("x: positive", &mut c).unwrap();
        let x_real = parse_scope("x: real", &mut c).unwrap();

        // 500-level nested alternating `abs(...)` / `sin(...)` chain.
        let mut alt_src = String::from("x + 2*pi");
        let mut alt_expected = String::from("x");
        for idx in 0..500_usize {
            let head = if idx % 2 == 0 { "sin" } else { "abs" };
            alt_src = format!("{head}({alt_src})");
            alt_expected = format!("{head}({alt_expected})");
        }
        let fv_alt = FunctionValue::parse(&alt_src, empty.clone(), &mut c).unwrap();
        assert!(fv_alt.term().depth() > 500);
        let ref_alt = fv_alt.refine(&empty, &mut c).unwrap();
        assert_refine_value(&ref_alt, &alt_expected, "true", &mut c, 1);

        // 500-level nested `sin(...)` around `abs(x)` under `{x: positive}`.
        let mut sin_src = String::from("abs(x)");
        let mut sin_expected = String::from("x");
        for _ in 0..500_usize {
            sin_src = format!("sin({sin_src})");
            sin_expected = format!("sin({sin_expected})");
        }
        let fv_sin = FunctionValue::parse(&sin_src, empty.clone(), &mut c).unwrap();
        assert!(fv_sin.term().depth() > 500);
        let ref_sin = fv_sin.refine(&x_pos, &mut c).unwrap();
        assert_refine_value(&ref_sin, &sin_expected, "true", &mut c, 2);

        // 500-level nested `piecewise(x > 0, ..., 1)`:
        // collapses completely under `{x: positive}` and refines iteratively
        // without stack overflow under `{x: real}`.
        let mut pw_src = String::from("sqrt(x^2)");
        for _ in 0..500_usize {
            pw_src = format!("piecewise(x > 0, {pw_src}, 1)");
        }
        let fv_pw = FunctionValue::parse(&pw_src, empty, &mut c).unwrap();
        assert!(fv_pw.term().depth() > 500);

        let ref_pw_pos = fv_pw.refine(&x_pos, &mut c).unwrap();
        assert_refine_value(&ref_pw_pos, "x", "true", &mut c, 3);

        let ref_pw_real = fv_pw.refine(&x_real, &mut c).unwrap();
        assert!(ref_pw_real.term().depth() > 500);
        assert!(is_truth(ref_pw_real.condition()) == Some(true));
    });
}

#[test]
fn refinement_limits_cancellation_and_rollback() {
    let mut setup = default_context();
    let empty = Assumptions::new();
    let held = Storage::new(2, 16);

    let cases = [
        ("x: positive", "sin(2*pi + exp(log(sqrt(x^2))))"),
        ("x: real", "piecewise(x > 0, sqrt(x^2), abs(x))"),
        ("", "tan(-x + 3*pi/2)"),
    ];

    for (idx, (scope_src, input)) in cases.iter().enumerate() {
        let scope = scope_or_empty(scope_src, &mut setup);
        let fv = FunctionValue::parse(input, empty.clone(), &mut setup).unwrap();
        let fv_snapshot = fv.clone();
        let scope_snapshot = scope.clone();

        // Baseline work and cancel-poll count.
        let baseline_probe = CountingProbe::never();
        let mut baseline_ctx = observed_context(Limits::new(), &baseline_probe);
        let baseline = fv.refine(&scope, &mut baseline_ctx).unwrap();
        let exact_work = baseline_ctx.work_used();
        let total_polls = baseline_probe.polls();
        assert!(exact_work > 0, "expected positive work at case={idx}");
        assert!(total_polls > 0, "expected positive polls at case={idx}");

        // Work limit: `exact_work` succeeds, `exact_work - 1` fails with
        // `ResourceLimit(Work)` and leaves `fv` and `context.retained()` intact.
        let mut ok_ctx = context(Limits::new().with_max_work(exact_work));
        let g = ok_ctx.reserve(held).unwrap();
        let ok_res = fv.refine(&scope, &mut ok_ctx).unwrap();
        assert!(ok_res.equals(&baseline, &mut setup).unwrap());
        assert!(ok_ctx.retained() == held);
        ok_ctx.release(g);

        let mut fail_ctx = context(Limits::new().with_max_work(exact_work - 1));
        let g = fail_ctx.reserve(held).unwrap();
        let err = fv.refine(&scope, &mut fail_ctx).unwrap_err();
        assert_limit_field(&err, LimitField::Work, idx);
        assert!(fail_ctx.retained() == held);
        assert!(fv.equals(&fv_snapshot, &mut setup).unwrap());
        assert!(scope == scope_snapshot);
        fail_ctx.release(g);

        // Tight node and storage byte limits also roll back retained storage.
        let mut node_ctx = context(Limits::new().with_max_nodes(2));
        let g = node_ctx.reserve(Storage::new(1, 4)).unwrap();
        let err = fv.refine(&scope, &mut node_ctx).unwrap_err();
        assert_limit_field(&err, LimitField::Nodes, 10 + idx);
        assert!(node_ctx.retained() == Storage::new(1, 4));
        node_ctx.release(g);

        let mut byte_ctx = context(Limits::new().with_max_storage_bytes(16));
        let g = byte_ctx.reserve(Storage::new(1, 4)).unwrap();
        let err = fv.refine(&scope, &mut byte_ctx).unwrap_err();
        assert_limit_field(&err, LimitField::StorageBytes, 20 + idx);
        assert!(byte_ctx.retained() == Storage::new(1, 4));
        byte_ctx.release(g);

        // Immediate cancellation via `CancelFlag`.
        let flag = CancelFlag::new();
        flag.cancel();
        let mut flag_ctx = Context::new(Limits::new(), flag);
        let g = flag_ctx.reserve(held).unwrap();
        let err = fv.refine(&scope, &mut flag_ctx).unwrap_err();
        assert!(err.kind() == ErrorKind::Cancelled);
        assert!(flag_ctx.retained() == held);
        assert!(fv.equals(&fv_snapshot, &mut setup).unwrap());
        flag_ctx.release(g);

        // Cancellation at every charge point `1..=total_polls`.
        for k in 1..=total_polls {
            let probe = CountingProbe::after(k - 1);
            let mut cancel_ctx = observed_context(Limits::new(), &probe);
            let g = cancel_ctx.reserve(held).unwrap();
            let err = fv.refine(&scope, &mut cancel_ctx).unwrap_err();
            assert!(
                err.kind() == ErrorKind::Cancelled,
                "expected cancellation at case={idx} poll={k}"
            );
            assert!(probe.polls() == k);
            assert!(cancel_ctx.retained() == held);
            assert!(fv.equals(&fv_snapshot, &mut setup).unwrap());
            cancel_ctx.release(g);
        }

        // Exact poll budget succeeds with identical work and result.
        let pass_probe = CountingProbe::after(total_polls);
        let mut pass_ctx = observed_context(Limits::new(), &pass_probe);
        let g = pass_ctx.reserve(held).unwrap();
        let pass_res = fv.refine(&scope, &mut pass_ctx).unwrap();
        assert!(pass_probe.polls() == total_polls);
        assert!(pass_ctx.work_used() == exact_work);
        assert!(pass_ctx.retained() == held);
        assert!(pass_res.equals(&baseline, &mut setup).unwrap());
        pass_ctx.release(g);
    }

    // Quadratic inner loop in `absorb_and_or` charges every comparison pair.
    let mut clauses = Vec::with_capacity(40);
    for idx in 0..40_usize {
        clauses.push(format!("or(a{idx} == 0, b{idx} == 0)"));
    }
    let big_and_src = format!("and({})", clauses.join(", "));
    let big_and_cond = parse_condition(&big_and_src, &mut setup).unwrap();
    let one = parse("1", &mut setup).unwrap();
    let big_and_fv = FunctionValue::new(one, big_and_cond, empty.clone(), &mut setup).unwrap();

    let mut quad_ctx = context(Limits::new().with_max_work(100_000));
    let _ = big_and_fv.refine(&empty, &mut quad_ctx).unwrap();
    let quad_work = quad_ctx.work_used();
    assert!(
        quad_work >= 40 * 40,
        "expected quadratic absorption work >= 1600, got {quad_work}"
    );

    let mut tight_ctx = context(Limits::new().with_max_work(40 * 40 - 1));
    let g = tight_ctx.reserve(held).unwrap();
    let err = big_and_fv.refine(&empty, &mut tight_ctx).unwrap_err();
    assert_limit_field(&err, LimitField::Work, 30);
    assert!(tight_ctx.retained() == held);
    tight_ctx.release(g);
}

#[test]
fn deep_refinement_and_query_pass_on_a_2_mib_stack() {
    on_small_stack(|| {
        let raised = Limits::new()
            .with_max_depth(2_048)
            .with_max_work(50_000_000)
            .with_max_nodes(500_000)
            .with_max_storage_bytes(64 << 20)
            .with_max_input_bytes(1 << 20)
            .with_max_output_bytes(1 << 20);
        let held = Storage::new(2, 16);

        // 1. 500-level nested `abs`/`sin` chain under `x: positive`.
        let mut alt_src = String::from("x + 2*pi");
        let mut alt_expected = String::from("x");
        for idx in 0..500_usize {
            let head = if idx % 2 == 0 { "sin" } else { "abs" };
            alt_src = format!("{head}({alt_src})");
            alt_expected = format!("{head}({alt_expected})");
        }

        // 2. 500-level nested `abs` chain under `x: positive` collapses to `x`.
        let mut abs_src = String::from("x");
        for _ in 0..500_usize {
            abs_src = format!("abs({abs_src})");
        }

        // 3. 500-level nested `sin` chain around `abs(x)` under `x: positive`.
        let mut sin_src = String::from("abs(x)");
        let mut sin_expected = String::from("x");
        for _ in 0..500_usize {
            sin_src = format!("sin({sin_src})");
            sin_expected = format!("sin({sin_expected})");
        }

        // 4. 500-level nested `piecewise` tree under `x: positive` collapses to `x`.
        let mut pw_src = String::from("sqrt(x^2)");
        for _ in 0..500_usize {
            pw_src = format!("piecewise(x > 0, {pw_src}, 1)");
        }

        let mut verify_ctx = context(raised);

        // Public `execute` for `f-refine` on all four 500-level shapes.
        let refine_cases = [
            (&alt_src, &alt_expected),
            (&abs_src, &String::from("x")),
            (&sin_src, &sin_expected),
            (&pw_src, &String::from("x")),
        ];
        for (idx, (src, want)) in refine_cases.iter().enumerate() {
            let req = Request::new("f-refine", "", src).with_operand("scope", "x: positive");
            let mut c = context(raised);
            let out = execute(&req, &mut c);
            let Ok(Settled::Value(Answer::FunctionValue(fv))) = out.result() else {
                panic!("deep f-refine failed at case={idx}");
            };
            let want_term = parse(want, &mut verify_ctx).unwrap();
            assert!(
                fv.term().equals(&want_term, &mut verify_ctx).unwrap(),
                "deep f-refine term mismatch at case={idx}"
            );
            assert!(
                is_truth(fv.condition()) == Some(true),
                "deep f-refine condition mismatch at case={idx}"
            );
            let line = serialize(&out, &mut context(raised)).unwrap();
            assert!(line.ends_with(b"\n"), "case={idx} line_len={}", line.len());

            // Tight `max_depth` fails cleanly with `ResourceLimit(Depth)` and preserves retained storage.
            let mut tight_depth = context(raised.with_max_depth(120));
            let g = tight_depth.reserve(held).unwrap();
            let depth_out = execute(&req, &mut tight_depth);
            let err = depth_out.result().as_ref().unwrap_err();
            assert_limit_field(err, LimitField::Depth, idx);
            assert!(tight_depth.retained() == held, "depth retained case={idx}");
            tight_depth.release(g);

            // Tight `max_work` fails cleanly with `ResourceLimit(Work)` and preserves retained storage.
            let mut tight_work = context(raised.with_max_work(50));
            let g = tight_work.reserve(held).unwrap();
            let work_out = execute(&req, &mut tight_work);
            let err = work_out.result().as_ref().unwrap_err();
            assert_limit_field(err, LimitField::Work, 10 + idx);
            assert!(tight_work.retained() == held, "work retained case={idx}");
            tight_work.release(g);
        }

        // Public `execute` for `f-ask` on all four 500-level shapes.
        let ask_cases = [
            (&alt_src, "real", Truth::True, Evidence::Proved),
            (&abs_src, "positive", Truth::True, Evidence::Proved),
            (&sin_src, "real", Truth::True, Evidence::Proved),
            (&pw_src, "real", Truth::Unknown, Evidence::Unknown),
        ];
        for (idx, (src, prop, want_truth, want_ev)) in ask_cases.iter().enumerate() {
            let req = Request::new("f-ask", "", src)
                .with_operand("property", prop)
                .with_operand("scope", "x: positive");
            let mut c = context(raised);
            let out = execute(&req, &mut c);
            let Ok(Settled::Value(Answer::Query(ans))) = out.result() else {
                panic!("deep f-ask failed at case={idx}");
            };
            assert!(
                ans.truth() == *want_truth && ans.evidence() == *want_ev,
                "deep f-ask answer mismatch at case={idx}"
            );
            assert!(ans.condition().is_some(), "missing condition at case={idx}");
            let line = serialize(&out, &mut context(raised)).unwrap();
            assert!(line.ends_with(b"\n"), "case={idx} line_len={}", line.len());

            // Tight `max_depth` fails cleanly with `ResourceLimit(Depth)`.
            let mut tight_depth = context(raised.with_max_depth(120));
            let g = tight_depth.reserve(held).unwrap();
            let depth_out = execute(&req, &mut tight_depth);
            let err = depth_out.result().as_ref().unwrap_err();
            assert_limit_field(err, LimitField::Depth, 20 + idx);
            assert!(
                tight_depth.retained() == held,
                "f-ask depth retained case={idx}"
            );
            tight_depth.release(g);

            // Tight `max_work` fails cleanly with `ResourceLimit(Work)`.
            let mut tight_work = context(raised.with_max_work(50));
            let g = tight_work.reserve(held).unwrap();
            let work_out = execute(&req, &mut tight_work);
            let err = work_out.result().as_ref().unwrap_err();
            assert_limit_field(err, LimitField::Work, 30 + idx);
            assert!(
                tight_work.retained() == held,
                "f-ask work retained case={idx}"
            );
            tight_work.release(g);
        }
    });
}

// ---------------------------------------------------------------------------
// 7. Symbolic differentiation (`FunctionValue::differentiate`)

const FUNCTIONS_FIXTURE_SHA256: &str =
    "9ad46d7f527259e6d23b71135f358e8d07c7167263d8ba6b3cefcad3c81ec50e";
const CALCULUS_RATIONAL_FIXTURE_SHA256: &str =
    "7355e65c305289f9d7710c0d01f62b6c36aab8e9fbcabd06fed15b9d5efed6ed";
const FUNCTIONS_FIXTURE_HEADER: &str = "source\torder\tderivative_at_zero";

/// Pure-Rust FIPS 180-4 SHA-256 hex digest helper for fixture verification.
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
    let mut padded = Vec::with_capacity(data.len() + 72);
    padded.extend_from_slice(data);
    padded.push(0x80);
    while padded.len() % 64 != 56 {
        padded.push(0);
    }
    padded.extend_from_slice(&bit_len.to_be_bytes());

    for chunk in padded.as_chunks::<64>().0 {
        let mut w = [0_u32; 64];
        for (idx, word) in chunk.as_chunks::<4>().0.iter().enumerate() {
            w[idx] = u32::from_be_bytes(*word);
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

        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }

    let mut out = String::with_capacity(64);
    for word in h {
        use std::fmt::Write as _;
        let _ = write!(&mut out, "{word:08x}");
    }
    out
}

fn parse_exact_rational(text: &str, ctx: &mut Context) -> Rational {
    if let Some((num_s, den_s)) = text.split_once('/') {
        let num = parse_signed_decimal(num_s, ctx);
        let den = parse_signed_decimal(den_s, ctx);
        num.divide(&den, ctx).unwrap()
    } else {
        parse_signed_decimal(text, ctx)
    }
}

fn parse_signed_decimal(text: &str, ctx: &mut Context) -> Rational {
    if let Some(rest) = text.strip_prefix('-') {
        let pos = Rational::parse_decimal(rest, ctx).unwrap();
        pos.negate(ctx).unwrap()
    } else {
        Rational::parse_decimal(text, ctx).unwrap()
    }
}

fn contains_formal_derivative_or_piecewise(root: &Term) -> bool {
    let mut stack = vec![root.clone()];
    while let Some(node) = stack.pop() {
        if node.call_class() == Some(CallClass::Formal)
            && matches!(node.as_call(), Some("derivative" | "piecewise"))
        {
            return true;
        }
        for child in node.children() {
            stack.push(child.clone());
        }
    }
    false
}

/// Evaluates an elementary `Term` in `x` at `x = 0` using exact `Rational`
/// arithmetic (for all canonical derivative terms generated from
/// `tests/fixtures/functions.tsv`).
fn eval_term_at_zero(root: &Term, ctx: &mut Context) -> Rational {
    enum Step {
        Visit(Term),
        Sum {
            constant: Rational,
            coeffs: Vec<Rational>,
        },
        Product {
            coeff: Rational,
            count: usize,
        },
        Power(i64),
        Call {
            head: String,
            arity: usize,
        },
    }

    let mut steps = vec![Step::Visit(root.clone())];
    let mut values: Vec<Rational> = Vec::new();
    let zero = Rational::from(0_i64);
    let one = Rational::from(1_i64);

    while let Some(step) = steps.pop() {
        match step {
            Step::Visit(node) => match node.kind() {
                TermKind::Number => values.push(node.as_number().unwrap().clone()),
                TermKind::Symbol => {
                    assert_eq!(node.as_symbol(), Some("x"), "unexpected symbol in fixture");
                    values.push(zero.clone());
                }
                TermKind::Sum => {
                    let (constant, coeffs, cores) = node.as_sum().unwrap();
                    steps.push(Step::Sum {
                        constant: constant.clone(),
                        coeffs: coeffs.to_vec(),
                    });
                    for core in cores.iter().rev() {
                        steps.push(Step::Visit(core.clone()));
                    }
                }
                TermKind::Product => {
                    let (coeff, factors) = node.as_product().unwrap();
                    steps.push(Step::Product {
                        coeff: coeff.clone(),
                        count: factors.len(),
                    });
                    for factor in factors.iter().rev() {
                        steps.push(Step::Visit(factor.clone()));
                    }
                }
                TermKind::Power => {
                    let (base, exp) = node.as_power().unwrap();
                    steps.push(Step::Power(exp));
                    steps.push(Step::Visit(base.clone()));
                }
                TermKind::Call => {
                    assert_eq!(
                        node.call_class(),
                        Some(CallClass::Registered),
                        "unexpected non-registered call in fixture derivative"
                    );
                    let head = node.as_call().unwrap().to_owned();
                    let children = node.children();
                    steps.push(Step::Call {
                        head,
                        arity: children.len(),
                    });
                    for child in children.iter().rev() {
                        steps.push(Step::Visit(child.clone()));
                    }
                }
                other => {
                    panic!("unexpected term kind {other:?} in fixture derivative");
                }
            },
            Step::Sum { constant, coeffs } => {
                let start = values.len() - coeffs.len();
                let evals: Vec<Rational> = values.drain(start..).collect();
                let mut acc = constant;
                for (coeff, val) in coeffs.iter().zip(evals.iter()) {
                    let prod = coeff.multiply(val, ctx).unwrap();
                    acc = acc.add(&prod, ctx).unwrap();
                }
                values.push(acc);
            }
            Step::Product { coeff, count } => {
                let start = values.len() - count;
                let evals: Vec<Rational> = values.drain(start..).collect();
                let mut acc = coeff;
                for val in evals {
                    acc = acc.multiply(&val, ctx).unwrap();
                }
                values.push(acc);
            }
            Step::Power(exp) => {
                let base = values.pop().unwrap();
                values.push(base.power(exp, ctx).unwrap());
            }
            Step::Call { head, arity } => {
                let start = values.len() - arity;
                let args: Vec<Rational> = values.drain(start..).collect();
                let val = match head.as_str() {
                    "exp" => {
                        assert_eq!(args.len(), 1);
                        assert_eq!(args[0], zero, "exp expects argument 0 at x=0");
                        one.clone()
                    }
                    "sin" => {
                        assert_eq!(args.len(), 1);
                        assert_eq!(args[0], zero, "sin expects argument 0 at x=0");
                        zero.clone()
                    }
                    "cos" => {
                        assert_eq!(args.len(), 1);
                        assert_eq!(args[0], zero, "cos expects argument 0 at x=0");
                        one.clone()
                    }
                    "log" => {
                        assert_eq!(args.len(), 1);
                        assert_eq!(args[0], one, "log expects argument 1 at x=0");
                        zero.clone()
                    }
                    "sqrt" => {
                        assert_eq!(args.len(), 1);
                        assert_eq!(args[0], one, "sqrt expects argument 1 at x=0");
                        one.clone()
                    }
                    "rootn" => {
                        assert_eq!(args.len(), 2);
                        assert_eq!(args[0], one, "rootn expects operand 1 at x=0");
                        assert!(
                            args[1].is_integer() && args[1].is_positive(),
                            "rootn expects positive integer degree"
                        );
                        one.clone()
                    }
                    other => panic!("unexpected call head `{other}` in fixture derivative"),
                };
                values.push(val);
            }
        }
    }
    assert_eq!(values.len(), 1);
    values.pop().unwrap()
}

/// Exact truncated Taylor polynomial of degree `<= 4` around `x = 0` over Q.
type Taylor4 = [Rational; 5];

fn taylor_zero() -> Taylor4 {
    [
        Rational::from(0_i64),
        Rational::from(0_i64),
        Rational::from(0_i64),
        Rational::from(0_i64),
        Rational::from(0_i64),
    ]
}

fn taylor_const(c: Rational) -> Taylor4 {
    [
        c,
        Rational::from(0_i64),
        Rational::from(0_i64),
        Rational::from(0_i64),
        Rational::from(0_i64),
    ]
}

fn taylor_x() -> Taylor4 {
    [
        Rational::from(0_i64),
        Rational::from(1_i64),
        Rational::from(0_i64),
        Rational::from(0_i64),
        Rational::from(0_i64),
    ]
}

fn taylor_add(a: &Taylor4, b: &Taylor4, ctx: &mut Context) -> Taylor4 {
    std::array::from_fn(|i| a[i].add(&b[i], ctx).unwrap())
}

fn taylor_neg(a: &Taylor4, ctx: &mut Context) -> Taylor4 {
    std::array::from_fn(|i| a[i].negate(ctx).unwrap())
}

fn taylor_mul(a: &Taylor4, b: &Taylor4, ctx: &mut Context) -> Taylor4 {
    let mut out = taylor_zero();
    for i in 0..5 {
        for j in 0..(5 - i) {
            let prod = a[i].multiply(&b[j], ctx).unwrap();
            out[i + j] = out[i + j].add(&prod, ctx).unwrap();
        }
    }
    out
}

fn taylor_compose_at_zero(outer_coeffs: &Taylor4, u: &Taylor4, ctx: &mut Context) -> Taylor4 {
    assert!(
        u[0].is_zero(),
        "Taylor composition requires inner series with u(0) = 0"
    );
    let mut acc = taylor_const(outer_coeffs[0].clone());
    let mut u_pow = taylor_const(Rational::from(1_i64));
    for coeff in outer_coeffs.iter().skip(1) {
        u_pow = taylor_mul(&u_pow, u, ctx);
        if !coeff.is_zero() {
            let scaled: Taylor4 = std::array::from_fn(|i| u_pow[i].multiply(coeff, ctx).unwrap());
            acc = taylor_add(&acc, &scaled, ctx);
        }
    }
    acc
}

fn rat_frac(n: i64, d: i64, ctx: &mut Context) -> Rational {
    Rational::new(Integer::from(n), Integer::from(d), ctx).unwrap()
}

fn taylor_exp(u: &Taylor4, ctx: &mut Context) -> Taylor4 {
    let coeffs = [
        Rational::from(1_i64),
        Rational::from(1_i64),
        rat_frac(1, 2, ctx),
        rat_frac(1, 6, ctx),
        rat_frac(1, 24, ctx),
    ];
    taylor_compose_at_zero(&coeffs, u, ctx)
}

fn taylor_sin(u: &Taylor4, ctx: &mut Context) -> Taylor4 {
    let coeffs = [
        Rational::from(0_i64),
        Rational::from(1_i64),
        Rational::from(0_i64),
        rat_frac(-1, 6, ctx),
        Rational::from(0_i64),
    ];
    taylor_compose_at_zero(&coeffs, u, ctx)
}

fn taylor_cos(u: &Taylor4, ctx: &mut Context) -> Taylor4 {
    let coeffs = [
        Rational::from(1_i64),
        Rational::from(0_i64),
        rat_frac(-1, 2, ctx),
        Rational::from(0_i64),
        rat_frac(1, 24, ctx),
    ];
    taylor_compose_at_zero(&coeffs, u, ctx)
}

fn taylor_log_one_plus(f: &Taylor4, ctx: &mut Context) -> Taylor4 {
    assert_eq!(f[0], Rational::from(1_i64), "log oracle requires f(0) = 1");
    let mut u = f.clone();
    u[0] = Rational::from(0_i64);
    let coeffs = [
        Rational::from(0_i64),
        Rational::from(1_i64),
        rat_frac(-1, 2, ctx),
        rat_frac(1, 3, ctx),
        rat_frac(-1, 4, ctx),
    ];
    taylor_compose_at_zero(&coeffs, &u, ctx)
}

fn taylor_one_plus_pow(f: &Taylor4, alpha: &Rational, ctx: &mut Context) -> Taylor4 {
    assert_eq!(
        f[0],
        Rational::from(1_i64),
        "binomial oracle requires f(0) = 1"
    );
    let mut u = f.clone();
    u[0] = Rational::from(0_i64);
    let one = Rational::from(1_i64);
    let mut coeffs = taylor_zero();
    coeffs[0] = one.clone();
    let mut binom = one.clone();
    for (k, slot) in coeffs.iter_mut().enumerate().skip(1) {
        let k_minus_1 = Rational::from(i64::try_from(k - 1).unwrap());
        let k_rat = Rational::from(i64::try_from(k).unwrap());
        let factor = alpha.subtract(&k_minus_1, ctx).unwrap();
        binom = binom
            .multiply(&factor, ctx)
            .unwrap()
            .divide(&k_rat, ctx)
            .unwrap();
        *slot = binom.clone();
    }
    taylor_compose_at_zero(&coeffs, &u, ctx)
}

/// Independent parser and truncated degree-4 Taylor oracle for raw
/// `tests/fixtures/functions.tsv` expressions (including `(inner)^(1/3)`).
struct TaylorParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> TaylorParser<'a> {
    fn new(src: &'a str) -> Self {
        Self {
            bytes: src.as_bytes(),
            pos: 0,
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn eat(&mut self, expected: u8) -> bool {
        if self.peek() == Some(expected) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn parse_expr(&mut self, ctx: &mut Context) -> Taylor4 {
        let mut lhs = self.parse_term(ctx);
        while let Some(op) = self.peek() {
            if op == b'+' {
                self.pos += 1;
                let rhs = self.parse_term(ctx);
                lhs = taylor_add(&lhs, &rhs, ctx);
            } else if op == b'-' {
                self.pos += 1;
                let rhs = self.parse_term(ctx);
                let neg = taylor_neg(&rhs, ctx);
                lhs = taylor_add(&lhs, &neg, ctx);
            } else {
                break;
            }
        }
        lhs
    }

    fn parse_term(&mut self, ctx: &mut Context) -> Taylor4 {
        let mut lhs = self.parse_unary(ctx);
        while self.eat(b'*') {
            let rhs = self.parse_unary(ctx);
            lhs = taylor_mul(&lhs, &rhs, ctx);
        }
        lhs
    }

    fn parse_unary(&mut self, ctx: &mut Context) -> Taylor4 {
        if self.eat(b'-') {
            let inner = self.parse_unary(ctx);
            taylor_neg(&inner, ctx)
        } else {
            self.parse_power(ctx)
        }
    }

    fn parse_power(&mut self, ctx: &mut Context) -> Taylor4 {
        let base = self.parse_primary(ctx);
        if !self.eat(b'^') {
            return base;
        }
        if self.bytes[self.pos..].starts_with(b"(1/3)") {
            self.pos += 5;
            let third = rat_frac(1, 3, ctx);
            return taylor_one_plus_pow(&base, &third, ctx);
        }
        let exp = self.parse_uint();
        let mut acc = taylor_const(Rational::from(1_i64));
        for _ in 0..exp {
            acc = taylor_mul(&acc, &base, ctx);
        }
        acc
    }

    fn parse_uint(&mut self) -> u64 {
        let start = self.pos;
        while matches!(self.peek(), Some(b'0'..=b'9')) {
            self.pos += 1;
        }
        assert!(self.pos > start, "expected integer in Taylor oracle");
        std::str::from_utf8(&self.bytes[start..self.pos])
            .unwrap()
            .parse::<u64>()
            .unwrap()
    }

    fn parse_primary(&mut self, ctx: &mut Context) -> Taylor4 {
        if self.eat(b'(') {
            let inner = self.parse_expr(ctx);
            assert!(self.eat(b')'), "unclosed parenthesis in Taylor oracle");
            return inner;
        }
        if matches!(self.peek(), Some(b'0'..=b'9')) {
            let n = self.parse_uint();
            return taylor_const(Rational::from(i64::try_from(n).unwrap()));
        }
        let start = self.pos;
        while matches!(self.peek(), Some(b'a'..=b'z')) {
            self.pos += 1;
        }
        let ident = std::str::from_utf8(&self.bytes[start..self.pos]).unwrap();
        if ident == "x" {
            return taylor_x();
        }
        assert!(
            self.eat(b'('),
            "expected `(` after `{ident}` in Taylor oracle"
        );
        let arg = self.parse_expr(ctx);
        assert!(self.eat(b')'), "expected `)` after `{ident}` argument");
        match ident {
            "exp" => taylor_exp(&arg, ctx),
            "sin" => taylor_sin(&arg, ctx),
            "cos" => taylor_cos(&arg, ctx),
            "log" => taylor_log_one_plus(&arg, ctx),
            "sqrt" => {
                let half = rat_frac(1, 2, ctx);
                taylor_one_plus_pow(&arg, &half, ctx)
            }
            other => panic!("unexpected identifier `{other}` in Taylor oracle"),
        }
    }
}

fn taylor_oracle_derivative_at_zero(source: &str, order: usize, ctx: &mut Context) -> Rational {
    let mut parser = TaylorParser::new(source);
    let series = parser.parse_expr(ctx);
    assert_eq!(
        parser.pos,
        source.len(),
        "Taylor oracle did not consume full source `{source}`"
    );
    let fact: i64 = match order {
        0 => 1,
        1 => 1,
        2 => 2,
        3 => 6,
        4 => 24,
        _ => panic!("unsupported order {order} in Taylor oracle"),
    };
    series[order].multiply(&Rational::from(fact), ctx).unwrap()
}

/// Translates `(<inner>)^(1/3)` fixture rows to `rootn(<inner>, 3)` without
/// altering the fixture file on disk.
fn translate_cube_root_syntax(source: &str) -> (String, bool) {
    if let Some(inner) = source
        .strip_prefix('(')
        .and_then(|rest| rest.strip_suffix(")^(1/3)"))
    {
        (format!("rootn({inner}, 3)"), true)
    } else {
        (source.to_owned(), false)
    }
}

#[test]
fn all_eleven_registered_functions_first_order_derivatives() {
    let c = &mut default_context();
    let empty = Assumptions::new();
    let x_real = parse_scope("x: real", c).unwrap();
    let x_pos = parse_scope("x: positive", c).unwrap();
    let x_neg = parse_scope("x: negative", c).unwrap();

    // Direct closed-form first-order derivatives and exact preserved conditions.
    let direct_cases: &[(&Assumptions, &str, &str, &str)] = &[
        (&empty, "sin(x)", "cos(x)", "true"),
        (&empty, "cos(x)", "-sin(x)", "true"),
        (&empty, "tan(x)", "cos(x)^(-2)", "cos(x) != 0"),
        (&empty, "exp(x)", "exp(x)", "true"),
        (&x_pos, "log(x)", "x^(-1)", "true"),
        (&x_real, "log(x)", "x^(-1)", "x != 0"),
        (&x_pos, "sqrt(x)", "1/2*sqrt(x)^(-1)", "true"),
        (&x_pos, "rootn(x, 3)", "1/3*rootn(x, 3)^(-2)", "true"),
        (&x_pos, "rootn(x, 2)", "1/2*sqrt(x)^(-1)", "true"),
        (&empty, "rootn(x, 1)", "1", "true"),
        (&x_real, "atan(x)", "(1 + x^2)^(-1)", "true"),
        (&x_pos, "abs(x)", "1", "true"),
        (&x_neg, "abs(x)", "-1", "true"),
    ];

    for &(scope, src, want_term, want_cond) in direct_cases {
        let fv = parse_fv(src, scope.clone(), c);
        let diff = fv.differentiate("x", 1, c).unwrap();
        assert_fv_parts(&diff, want_term, want_cond, c);
        assert_eq!(diff.assumptions(), scope);
    }

    // Real-path branch-point cases for `asin`, `acos`, and `abs`.
    let d_asin = parse_fv("asin(x)", x_real.clone(), c)
        .differentiate("x", 1, c)
        .unwrap();
    assert_term_eq(
        d_asin.term(),
        "piecewise(and(x < 1, x > -1), sqrt(1 - x^2)^(-1), derivative(asin(x), x, 1))",
        c,
    );
    assert!(has_top_level_conjunct(d_asin.condition(), "x <= 1", c));
    assert!(has_top_level_conjunct(d_asin.condition(), "x >= -1", c));
    assert!(
        d_asin
            .condition()
            .display(c)
            .unwrap()
            .contains("defined(derivative(asin(x), x, 1))")
    );
    assert_eq!(d_asin.assumptions(), &x_real);

    let d_acos = parse_fv("acos(x)", x_real.clone(), c)
        .differentiate("x", 1, c)
        .unwrap();
    assert_term_eq(
        d_acos.term(),
        "piecewise(and(x < 1, x > -1), -sqrt(1 - x^2)^(-1), derivative(acos(x), x, 1))",
        c,
    );
    assert!(has_top_level_conjunct(d_acos.condition(), "x <= 1", c));
    assert!(has_top_level_conjunct(d_acos.condition(), "x >= -1", c));
    assert!(
        d_acos
            .condition()
            .display(c)
            .unwrap()
            .contains("defined(derivative(acos(x), x, 1))")
    );
    assert_eq!(d_acos.assumptions(), &x_real);

    let d_abs = parse_fv("abs(x)", x_real.clone(), c)
        .differentiate("x", 1, c)
        .unwrap();
    assert_term_eq(
        d_abs.term(),
        "piecewise(x > 0, 1, piecewise(x < 0, -1, derivative(abs(x), x, 1)))",
        c,
    );
    assert!(
        d_abs
            .condition()
            .display(c)
            .unwrap()
            .contains("defined(derivative(abs(x), x, 1))")
    );
    assert_eq!(d_abs.assumptions(), &x_real);
}

#[test]
fn higher_order_partial_and_chain_rule_derivatives() {
    let c = &mut default_context();
    let empty = Assumptions::new();
    let x_real = parse_scope("x: real", c).unwrap();
    let x_pos = parse_scope("x: positive", c).unwrap();
    let x_neg = parse_scope("x: negative", c).unwrap();
    let x_nonneg = parse_scope("x: nonnegative", c).unwrap();
    let x_nonpos = parse_scope("x: nonpositive", c).unwrap();
    let x_int = parse_scope("x: integer", c).unwrap();

    // 1. `order == 0` returns `self` unchanged (preserving condition and scope)
    //    while still validating `variable`.
    let log_real = parse_fv("log(x)", x_real.clone(), c);
    let d0 = log_real.differentiate("x", 0, c).unwrap();
    assert!(d0.equals(&log_real, c).unwrap());
    assert_fault(
        &log_real.differentiate("1x", 0, c).unwrap_err(),
        FaultKind::Syntax,
    );
    assert_fault(
        &log_real.differentiate("pi", 0, c).unwrap_err(),
        FaultKind::Unsupported,
    );

    // 2. Higher-order (`order = 2, 3, 4`) on `sin`, `cos`, `exp`, `log`, `sqrt`,
    //    and polynomials.
    let higher_cases: &[(&Assumptions, &str, u64, &str)] = &[
        (&empty, "sin(x)", 2, "-sin(x)"),
        (&empty, "sin(x)", 3, "-cos(x)"),
        (&empty, "sin(x)", 4, "sin(x)"),
        (&empty, "cos(x)", 2, "-cos(x)"),
        (&empty, "cos(x)", 3, "sin(x)"),
        (&empty, "cos(x)", 4, "cos(x)"),
        (&empty, "exp(2*x)", 2, "4*exp(2*x)"),
        (&empty, "exp(2*x)", 3, "8*exp(2*x)"),
        (&empty, "exp(2*x)", 4, "16*exp(2*x)"),
        (&x_pos, "log(x)", 2, "-x^(-2)"),
        (&x_pos, "log(x)", 3, "2*x^(-3)"),
        (&x_pos, "log(x)", 4, "-6*x^(-4)"),
        (&x_pos, "sqrt(x)", 2, "-1/4*sqrt(x)^(-3)"),
        (&x_pos, "sqrt(x)", 3, "3/8*sqrt(x)^(-5)"),
        (&x_pos, "sqrt(x)", 4, "-15/16*sqrt(x)^(-7)"),
        (&empty, "x^4 - 3*x^2 + 5*x - 7", 2, "12*x^2 - 6"),
        (&empty, "x^4 - 3*x^2 + 5*x - 7", 3, "24*x"),
        (&empty, "x^4 - 3*x^2 + 5*x - 7", 4, "24"),
        (&empty, "x^4 - 3*x^2 + 5*x - 7", 5, "0"),
    ];
    for &(scope, src, order, want_term) in higher_cases {
        let fv = parse_fv(src, scope.clone(), c);
        let diff = fv.differentiate("x", order, c).unwrap();
        assert_fv_parts(&diff, want_term, "true", c);
    }

    // 3. Partial derivatives wrt `x` and `y` and equality of mixed partials.
    let mv = parse_fv("x^2 * sin(y) + y * exp(x)", empty.clone(), c);
    let mv_dx = mv.differentiate("x", 1, c).unwrap();
    let mv_dy = mv.differentiate("y", 1, c).unwrap();
    assert_fv_parts(&mv_dx, "2*x*sin(y) + y*exp(x)", "true", c);
    assert_fv_parts(&mv_dy, "x^2*cos(y) + exp(x)", "true", c);
    let mv_dxy = mv_dx.differentiate("y", 1, c).unwrap();
    let mv_dyx = mv_dy.differentiate("x", 1, c).unwrap();
    assert_fv_parts(&mv_dxy, "2*x*cos(y) + exp(x)", "true", c);
    assert!(mv_dxy.equals(&mv_dyx, c).unwrap());

    // 4. Chain rule on nested compositions.
    let comp_exp = parse_fv("exp(sin(2*x))", empty.clone(), c)
        .differentiate("x", 1, c)
        .unwrap();
    assert_fv_parts(&comp_exp, "2*cos(2*x)*exp(sin(2*x))", "true", c);

    let comp_log = parse_fv("log(1 + x^2)", x_real.clone(), c)
        .differentiate("x", 1, c)
        .unwrap();
    assert_fv_parts(&comp_log, "2*x*(1 + x^2)^(-1)", "true", c);

    // 5. `piecewise`: variable-independent guard, variable-dependent locally
    //    constant guard, and non-locally-constant guard.
    let pw_indep = parse_fv("piecewise(y > 0, x^2, 3*x)", empty.clone(), c)
        .differentiate("x", 1, c)
        .unwrap();
    assert_term_eq(pw_indep.term(), "piecewise(y > 0, 2*x, 3)", c);

    let pw_dep_real = parse_fv("piecewise(x > 0, x^2, -x^2)", x_real.clone(), c)
        .differentiate("x", 1, c)
        .unwrap();
    assert_term_eq(
        pw_dep_real.term(),
        "piecewise(x != 0, piecewise(x > 0, 2*x, -2*x), derivative(piecewise(x > 0, x^2, -x^2), x, 1))",
        c,
    );
    assert!(
        pw_dep_real
            .condition()
            .display(c)
            .unwrap()
            .contains("defined(derivative(piecewise(x > 0, x^2, -x^2), x, 1))")
    );

    let pw_dep_pos = parse_fv("piecewise(x > 0, x^2, -x^2)", x_pos.clone(), c)
        .differentiate("x", 1, c)
        .unwrap();
    assert_fv_parts(&pw_dep_pos, "2*x", "true", c);

    let pw_dep_neg = parse_fv("piecewise(x > 0, x^2, -x^2)", x_neg, c)
        .differentiate("x", 1, c)
        .unwrap();
    assert_fv_parts(&pw_dep_neg, "-2*x", "true", c);

    let pw_int_guard = parse_fv("piecewise(is_integer(x), 1, 0)", x_real.clone(), c)
        .differentiate("x", 1, c)
        .unwrap();
    assert_term_eq(
        pw_int_guard.term(),
        "derivative(piecewise(is_integer(x), 1, 0), x, 1)",
        c,
    );
    assert!(has_top_level_conjunct(
        pw_int_guard.condition(),
        "defined(derivative(piecewise(is_integer(x), 1, 0), x, 1))",
        c,
    ));

    // 6. `assumption_interior` (`nonnegative`, `nonpositive`, `integer`).
    let d_nonneg = parse_fv("x^2", x_nonneg, c)
        .differentiate("x", 1, c)
        .unwrap();
    assert_term_eq(
        d_nonneg.term(),
        "piecewise(x > 0, 2*x, derivative(x^2, x, 1))",
        c,
    );
    assert!(
        d_nonneg
            .condition()
            .display(c)
            .unwrap()
            .contains("defined(derivative(x^2, x, 1))")
    );

    let d_nonpos = parse_fv("x^2", x_nonpos, c)
        .differentiate("x", 1, c)
        .unwrap();
    assert_term_eq(
        d_nonpos.term(),
        "piecewise(x < 0, 2*x, derivative(x^2, x, 1))",
        c,
    );
    assert!(
        d_nonpos
            .condition()
            .display(c)
            .unwrap()
            .contains("defined(derivative(x^2, x, 1))")
    );

    let d_int = parse_fv("x^2", x_int, c).differentiate("x", 1, c).unwrap();
    assert_fv_parts(
        &d_int,
        "derivative(x^2, x, 1)",
        "defined(derivative(x^2, x, 1))",
        c,
    );

    // 7. `domain_interior` via custom `FunctionValue::new` with `x >= 0`,
    //    `x == 0`, and `x != 0`.
    let x_sq = parse("x^2", c).unwrap();

    let fv_ge = FunctionValue::new(
        x_sq.clone(),
        parse_condition("x >= 0", c).unwrap(),
        x_real.clone(),
        c,
    )
    .unwrap();
    let d_ge = fv_ge.differentiate("x", 1, c).unwrap();
    assert_term_eq(
        d_ge.term(),
        "piecewise(x > 0, 2*x, derivative(x^2, x, 1))",
        c,
    );
    assert!(has_top_level_conjunct(d_ge.condition(), "x >= 0", c));
    assert!(
        d_ge.condition()
            .display(c)
            .unwrap()
            .contains("defined(derivative(x^2, x, 1))")
    );

    let fv_eq = FunctionValue::new(
        x_sq.clone(),
        parse_condition("x == 0", c).unwrap(),
        x_real.clone(),
        c,
    )
    .unwrap();
    let d_eq = fv_eq.differentiate("x", 1, c).unwrap();
    assert_term_eq(d_eq.term(), "derivative(x^2, x, 1)", c);
    assert!(has_top_level_conjunct(d_eq.condition(), "x == 0", c));
    assert!(has_top_level_conjunct(
        d_eq.condition(),
        "defined(derivative(x^2, x, 1))",
        c,
    ));

    let fv_ne = FunctionValue::new(x_sq, parse_condition("x != 0", c).unwrap(), x_real, c).unwrap();
    let d_ne = fv_ne.differentiate("x", 1, c).unwrap();
    assert_fv_parts(&d_ne, "2*x", "x != 0", c);
}

#[test]
fn branch_cut_and_branch_point_preserve_formal_derivative_and_defined() {
    let c = &mut default_context();
    let empty = Assumptions::new();
    let x_real = parse_scope("x: real", c).unwrap();
    let x_int = parse_scope("x: integer", c).unwrap();

    // 1. Non-real path `{}` keeps formal derivatives + `defined(...)` + call domain.
    let non_real_cases: &[(&str, &str, &[&str])] = &[
        ("log(x)", "derivative(log(x), x, 1)", &["x != 0"]),
        ("sqrt(x)", "derivative(sqrt(x), x, 1)", &[]),
        ("rootn(x, 3)", "derivative(rootn(x, 3), x, 1)", &[]),
        ("atan(x)", "derivative(atan(x), x, 1)", &["is_real(x)"]),
        (
            "asin(x)",
            "derivative(asin(x), x, 1)",
            &["is_real(x)", "x >= -1", "x <= 1"],
        ),
        (
            "acos(x)",
            "derivative(acos(x), x, 1)",
            &["is_real(x)", "x >= -1", "x <= 1"],
        ),
        ("abs(x)", "derivative(abs(x), x, 1)", &[]),
    ];
    for &(src, want_formal, extra_conjuncts) in non_real_cases {
        let diff = parse_fv(src, empty.clone(), c)
            .differentiate("x", 1, c)
            .unwrap();
        assert_term_eq(diff.term(), want_formal, c);
        let want_def = format!("defined({want_formal})");
        assert!(
            has_top_level_conjunct(diff.condition(), &want_def, c),
            "missing `{want_def}` in `{}`",
            diff.condition().display(c).unwrap()
        );
        for &conj in extra_conjuncts {
            assert!(
                has_top_level_conjunct(diff.condition(), conj, c),
                "missing `{conj}` for `{src}` in `{}`",
                diff.condition().display(c).unwrap()
            );
        }
    }

    // 2. Non-literal `rootn(x, n)` under `{x: real}` stays formal and retains
    //    `and(is_integer(n), n >= 1)`.
    let d_rootn_n = parse_fv("rootn(x, n)", x_real.clone(), c)
        .differentiate("x", 1, c)
        .unwrap();
    assert_term_eq(d_rootn_n.term(), "derivative(rootn(x, n), x, 1)", c);
    assert!(has_top_level_conjunct(
        d_rootn_n.condition(),
        "defined(derivative(rootn(x, n), x, 1))",
        c,
    ));
    assert!(has_top_level_conjunct(
        d_rootn_n.condition(),
        "is_integer(n)",
        c,
    ));
    assert!(has_top_level_conjunct(d_rootn_n.condition(), "n >= 1", c));

    // 3. Real-path branch points `{x: real}` emit `piecewise` with formal
    //    derivative and `defined(...)` on the boundary branch.
    let real_branch_cases: &[(&str, &str, &str)] = &[
        (
            "sqrt(x)",
            "piecewise(x != 0, 1/2*sqrt(x)^(-1), derivative(sqrt(x), x, 1))",
            "defined(derivative(sqrt(x), x, 1))",
        ),
        (
            "rootn(x, 3)",
            "piecewise(x != 0, 1/3*rootn(x, 3)^(-2), derivative(rootn(x, 3), x, 1))",
            "defined(derivative(rootn(x, 3), x, 1))",
        ),
        (
            "asin(x)",
            "piecewise(and(x < 1, x > -1), sqrt(1 - x^2)^(-1), derivative(asin(x), x, 1))",
            "defined(derivative(asin(x), x, 1))",
        ),
        (
            "acos(x)",
            "piecewise(and(x < 1, x > -1), -sqrt(1 - x^2)^(-1), derivative(acos(x), x, 1))",
            "defined(derivative(acos(x), x, 1))",
        ),
        (
            "abs(x)",
            "piecewise(x > 0, 1, piecewise(x < 0, -1, derivative(abs(x), x, 1)))",
            "defined(derivative(abs(x), x, 1))",
        ),
    ];
    for &(src, want_term, want_defined_sub) in real_branch_cases {
        let diff = parse_fv(src, x_real.clone(), c)
            .differentiate("x", 1, c)
            .unwrap();
        assert_term_eq(diff.term(), want_term, c);
        let cond_text = diff.condition().display(c).unwrap();
        assert!(
            cond_text.contains(want_defined_sub),
            "expected `{want_defined_sub}` in `{cond_text}` for `{src}`"
        );
    }

    // 4. Higher-order on formal derivative increments order `1 -> 2` and keeps
    //    `defined(derivative(log(x), x, 2))`.
    let d2_log = parse_fv("log(x)", empty.clone(), c)
        .differentiate("x", 2, c)
        .unwrap();
    assert_term_eq(d2_log.term(), "derivative(log(x), x, 2)", c);
    assert!(has_top_level_conjunct(d2_log.condition(), "x != 0", c));
    assert!(has_top_level_conjunct(
        d2_log.condition(),
        "defined(derivative(log(x), x, 2))",
        c,
    ));

    // 5. Discrete `{x: integer}` keeps `sin(x)` formal with `defined(...)`.
    let d_sin_int = parse_fv("sin(x)", x_int, c)
        .differentiate("x", 1, c)
        .unwrap();
    assert_fv_parts(
        &d_sin_int,
        "derivative(sin(x), x, 1)",
        "defined(derivative(sin(x), x, 1))",
        c,
    );

    // 6. Order comparisons and sign predicates off the real path or on
    //    non-real operands have empty interior / unproved stability and stay formal.
    let order_complex = parse_fv("piecewise(x > 0, x^2, undefined)", empty.clone(), c)
        .differentiate("x", 1, c)
        .unwrap();
    assert_term_eq(order_complex.term(), "derivative(x^2, x, 1)", c);
    assert!(has_top_level_conjunct(
        order_complex.condition(),
        "defined(derivative(x^2, x, 1))",
        c,
    ));

    let pw_order_complex = parse_fv("piecewise(x > 0, x^2, -x^2)", empty.clone(), c)
        .differentiate("x", 1, c)
        .unwrap();
    assert_term_eq(
        pw_order_complex.term(),
        "derivative(piecewise(x > 0, x^2, -x^2), x, 1)",
        c,
    );

    let pw_refl_complex = parse_fv("piecewise(x <= x, x^2, 0)", empty.clone(), c)
        .differentiate("x", 1, c)
        .unwrap();
    assert_term_eq(
        pw_refl_complex.term(),
        "derivative(piecewise(x <= x, x^2, 0), x, 1)",
        c,
    );

    let complex_op_order = parse_fv("piecewise(1 + i*x > 0, x^2, undefined)", x_real.clone(), c)
        .differentiate("x", 1, c)
        .unwrap();
    assert_term_eq(complex_op_order.term(), "derivative(x^2, x, 1)", c);

    let complex_op_pred = FunctionValue::new(
        parse("x^2", c).unwrap(),
        parse_condition("is_positive(1 + i*x)", c).unwrap(),
        x_real.clone(),
        c,
    )
    .unwrap()
    .differentiate("x", 1, c)
    .unwrap();
    assert_term_eq(complex_op_pred.term(), "derivative(x^2, x, 1)", c);

    // 7. Identical non-total equality / negated inequality domains stay formal;
    //    identical domain-total `not(x != x)` matches `x == x`.
    for cond_src in ["asin(x) == asin(x)", "not(asin(x) != asin(x))"] {
        let non_total_eq = FunctionValue::new(
            parse("x^2", c).unwrap(),
            parse_condition(cond_src, c).unwrap(),
            x_real.clone(),
            c,
        )
        .unwrap()
        .differentiate("x", 1, c)
        .unwrap();
        assert_term_eq(non_total_eq.term(), "derivative(x^2, x, 1)", c);
    }
    let total_not_ne = FunctionValue::new(
        parse("x^2", c).unwrap(),
        parse_condition("not(x != x)", c).unwrap(),
        x_real,
        c,
    )
    .unwrap()
    .differentiate("x", 1, c)
    .unwrap();
    assert_term_eq(total_not_ne.term(), "2*x", c);
}

#[test]
fn zero_product_retains_existence_conditions() {
    let c = &mut default_context();
    let empty = Assumptions::new();

    let cases: &[(&str, &str, &str)] = &[
        ("0 * log(x)", "x", "x != 0"),
        ("y * log(x)", "z", "x != 0"),
        ("log(x) - log(x)", "x", "x != 0"),
        ("0 * (1/x)", "x", "x != 0"),
        ("y * tan(x)", "z", "cos(x) != 0"),
        ("1/y", "x", "y != 0"),
        ("y * (1/x)", "z", "x != 0"),
    ];
    for &(src, var, want_cond) in cases {
        let fv = parse_fv(src, empty.clone(), c);
        let diff = fv.differentiate(var, 1, c).unwrap();
        assert_fv_parts(&diff, "0", want_cond, c);
    }

    // Variable-independent negative power inside a sum, second-order product,
    // selected piecewise branch, and branch-scoped piecewise annihilation.
    let d_sum_inv = parse_fv("x + 1/y", empty.clone(), c)
        .differentiate("x", 1, c)
        .unwrap();
    assert_fv_parts(&d_sum_inv, "1", "y != 0", c);

    let d1_quot = parse_fv("x / y", empty.clone(), c)
        .differentiate("x", 1, c)
        .unwrap();
    assert_fv_parts(&d1_quot, "y^(-1)", "true", c);
    let d2_quot = parse_fv("x / y", empty.clone(), c)
        .differentiate("x", 2, c)
        .unwrap();
    assert_fv_parts(&d2_quot, "0", "y != 0", c);

    let x_pos = parse_scope("x: positive", c).unwrap();
    let d_pw_div = parse_fv("piecewise(x > 0, 1, 2) / y", x_pos.clone(), c)
        .differentiate("x", 1, c)
        .unwrap();
    assert_fv_parts(&d_pw_div, "0", "y != 0", c);

    let d_pw_sel = parse_fv("piecewise(x > 0, 1/y, 1/z)", x_pos, c)
        .differentiate("x", 1, c)
        .unwrap();
    assert_fv_parts(&d_pw_sel, "0", "y != 0", c);

    let y_real = parse_scope("y: real", c).unwrap();
    let d_pw_indep = parse_fv("piecewise(y > 0, 1/y, 1/z)", y_real.clone(), c)
        .differentiate("x", 1, c)
        .unwrap();
    assert_fv_parts(
        &d_pw_indep,
        "0",
        "or(and(y > 0, y != 0), and(not(y > 0), z != 0))",
        c,
    );

    let d_pw_indep_empty = parse_fv("piecewise(y > 0, 1/y, 1/z)", empty.clone(), c)
        .differentiate("x", 1, c)
        .unwrap();
    assert_term_eq(d_pw_indep_empty.term(), "0", c);
    assert!(has_top_level_conjunct(
        d_pw_indep_empty.condition(),
        "or(and(y > 0, y != 0), and(not(y > 0), z != 0))",
        c,
    ));

    let d_log_pw_indep = parse_fv("log(piecewise(y > 0, 1/y, 1/z))", empty.clone(), c)
        .differentiate("x", 1, c)
        .unwrap();
    assert_term_eq(d_log_pw_indep.term(), "0", c);
    assert!(has_top_level_conjunct(
        d_log_pw_indep.condition(),
        "or(and(y > 0, y != 0), and(not(y > 0), z != 0))",
        c,
    ));

    let d_pw_partial = parse_fv("piecewise(y > 0, 1/x, 1/z)", y_real, c)
        .differentiate("x", 1, c)
        .unwrap();
    assert_term_eq(d_pw_partial.term(), "piecewise(y > 0, -x^(-2), 0)", c);
    assert_cond_eq(
        d_pw_partial.condition(),
        "or(y > 0, and(not(y > 0), z != 0))",
        c,
    );

    // Unstripped `FunctionValue::new` holding raw witness terms (`0 * x^(-1)`
    // and `(x^(-1))^0`) preserves `x != 0` under differentiation wrt `x` and `y`.
    let raw_zero_prod = parse("0 * x^(-1)", c).unwrap();
    assert!(raw_zero_prod.has_negative_power());
    let true_cond = parse_condition("true", c).unwrap();
    let fv_unstripped =
        FunctionValue::new(raw_zero_prod, true_cond.clone(), empty.clone(), c).unwrap();
    let diff_unstripped_x = fv_unstripped.differentiate("x", 1, c).unwrap();
    assert_fv_parts(&diff_unstripped_x, "0", "x != 0", c);
    let diff_unstripped_y = fv_unstripped.differentiate("y", 1, c).unwrap();
    assert_fv_parts(&diff_unstripped_y, "0", "x != 0", c);

    let raw_pow_zero = parse("(x^(-1))^0", c).unwrap();
    assert!(raw_pow_zero.has_negative_power());
    let fv_pow_zero = FunctionValue::new(raw_pow_zero, true_cond, empty, c).unwrap();
    let diff_pow_zero = fv_pow_zero.differentiate("x", 1, c).unwrap();
    assert_fv_parts(&diff_pow_zero, "0", "x != 0", c);
}

/// The value of `value` and its condition at a point, as text; `None` where it is
/// undefined.
fn at_point(value: &FunctionValue, point: [&str; 3], c: &mut Context) -> Option<[String; 2]> {
    let bindings: Vec<_> = ["x", "y", "z"]
        .into_iter()
        .zip(point)
        .map(|(name, number)| (name.to_owned(), parse_fv(number, Assumptions::new(), c)))
        .collect();
    match value.substitute(&bindings, c) {
        Ok(result) => Some([
            result.term().display(c).unwrap(),
            result.condition().display(c).unwrap(),
        ]),
        Err(error) => {
            assert_fault(&error, FaultKind::OutsideDomain);
            None
        }
    }
}

/// The first coefficient of the series of `value`, or 0 when it has none, with
/// the condition of the series.
fn first_coefficient(
    value: &FunctionValue,
    variable: &str,
    center: &str,
    c: &mut Context,
) -> FunctionValue {
    let center = parse(center, c).unwrap();
    let series = value.series(variable, &center, 2, c).unwrap();
    let term = match series.coefficients().and_then(<[_]>::first) {
        Some((_, term)) => term.clone(),
        None => parse("0", c).unwrap(),
    };
    let condition = series.condition().clone();
    FunctionValue::new(term, condition, series.assumptions().clone(), c).unwrap()
}

/// A value that [`FunctionValue::new`] makes of a term with a witness of a whole
/// call keeps the domain of the call: at every point, each operation gives what it
/// gives for the value parsed from the same text.
#[test]
fn a_value_made_with_the_witness_of_a_whole_call_keeps_its_domain() {
    let limits = Limits::new().with_max_work(10_000_000);
    let c = &mut default_context();
    let truth = Term::truth(true, c).unwrap();
    let empty = Assumptions::new();
    let call = "piecewise(x < 1, 1, 1/(x - 5))";
    let mut different = Vec::new();
    for source in [
        format!("{call}^0"),
        format!("0*{call}"),
        format!("y + 0*{call}"),
        "0*substitute(1/t, t = x - 5)".to_owned(),
        "y + substitute(1/t, t = x - 5)^0".to_owned(),
        format!("1/(x - 7) + 0*{call}"),
        format!("sin(0*{call}) + x"),
        format!("0*derivative({call}, x, 1)"),
        format!("piecewise(y > 2, 0*{call}, 1/z)"),
        "0*piecewise(y > 4, 1 + log(x - 5) + 0/z, 1 + log(x - 5))".to_owned(),
    ] {
        let raw = parse(&source, c).unwrap();
        assert!(raw.has_negative_power(), "{source}");
        for scope in ["", "x: real"] {
            let c = &mut context(limits);
            let scope = if scope.is_empty() {
                empty.clone()
            } else {
                parse_scope(scope, c).unwrap()
            };
            let made = FunctionValue::new(raw.clone(), truth.clone(), scope.clone(), c).unwrap();
            let parsed = parse_fv(&source, scope, c);
            let mut pairs = Vec::new();
            for variable in ["x", "y", "z"] {
                for order in [1, 2] {
                    pairs.push((
                        format!("order {order} in {variable}"),
                        made.differentiate(variable, order, c).unwrap(),
                        parsed.differentiate(variable, order, c).unwrap(),
                    ));
                }
            }
            for (variable, center) in [("x", "4"), ("y", "3"), ("z", "1")] {
                pairs.push((
                    format!("series in {variable}"),
                    first_coefficient(&made, variable, center, c),
                    first_coefficient(&parsed, variable, center, c),
                ));
            }
            pairs.push((
                "refine".to_owned(),
                made.refine(&empty, c).unwrap(),
                parsed.refine(&empty, c).unwrap(),
            ));
            for (name, text) in [("z", "1"), ("y", "2"), ("x", "x + z")] {
                let bindings = [(name.to_owned(), parse_fv(text, empty.clone(), c))];
                pairs.push((
                    format!("{name} = {text}"),
                    made.substitute(&bindings, c).unwrap(),
                    parsed.substitute(&bindings, c).unwrap(),
                ));
            }
            for (operation, left, right) in pairs {
                let c = &mut context(limits);
                for point in [
                    ["0", "3", "0"],
                    ["5", "3", "0"],
                    ["4", "3", "1"],
                    ["7", "3", "0"],
                ] {
                    let (left, right) = (at_point(&left, point, c), at_point(&right, point, c));
                    if left != right {
                        different.push(format!(
                            "{source}, {operation}, at {point:?}: {left:?}, but {right:?}"
                        ));
                    }
                }
                let pole = at_point(&left, ["5", "3", "0"], c);
                if pole.is_some_and(|[_, condition]| condition == "true") {
                    different.push(format!("{source}, {operation}: defined at x = 5"));
                }
            }
        }
    }
    assert!(different.is_empty(), "{}", different.join("\n"));
}

#[test]
fn differentiation_rejects_bad_order_scope_variable_and_keeps_fex_r09() {
    let c = &mut default_context();
    let empty = Assumptions::new();
    let x_real = parse_scope("x: real", c).unwrap();
    let x_pos = parse_scope("x: positive", c).unwrap();
    let x_zero = parse_scope("x: zero", c).unwrap();

    let sin_x = parse_fv("sin(x)", empty.clone(), c);

    // 1. `order > max_exponent` -> `ResourceLimit(Exponent)`.
    let mut small_exp = context(Limits::new().with_max_exponent(3));
    let err = sin_x.differentiate("x", 4, &mut small_exp).unwrap_err();
    assert_limit(&err, LimitField::Exponent);
    assert_eq!(small_exp.retained(), Storage::ZERO);

    // 2. Invalid variable names -> `FaultKind::Syntax`.
    for bad in ["", "1x", "x-1"] {
        let err = sin_x.differentiate(bad, 1, c).unwrap_err();
        assert_fault(&err, FaultKind::Syntax);
    }

    // 3. Reserved variable names -> `FaultKind::Unsupported`.
    for reserved in ["pi", "i", "undefined"] {
        let err = sin_x.differentiate(reserved, 1, c).unwrap_err();
        assert_fault(&err, FaultKind::Unsupported);
    }

    // 4. Scope refuting domain condition fails with `FaultKind::OutsideDomain`.
    let log_zero_scope = parse_fv("log(x)", x_zero, c);
    let err = log_zero_scope.differentiate("x", 1, c).unwrap_err();
    assert_fault(&err, FaultKind::OutsideDomain);

    // 5. Strict FEX-R09 separation: differentiate never invokes `refine`
    //    value-rewriting rules.
    let d_per = parse_fv("sin(x + 2*pi)", empty, c)
        .differentiate("x", 1, c)
        .unwrap();
    assert_fv_parts(&d_per, "cos(2*pi + x)", "true", c);
    let cos_x = parse("cos(x)", c).unwrap();
    assert!(!d_per.term().equals(&cos_x, c).unwrap());

    let d_exp_log = parse_fv("exp(log(x))", x_pos.clone(), c)
        .differentiate("x", 1, c)
        .unwrap();
    assert_fv_parts(&d_exp_log, "exp(log(x))*x^(-1)", "true", c);
    let one = parse("1", c).unwrap();
    assert!(!d_exp_log.term().equals(&one, c).unwrap());

    let d_sqrt_sq = parse_fv("sqrt(x^2)", x_real.clone(), c)
        .differentiate("x", 1, c)
        .unwrap();
    assert_term_eq(
        d_sqrt_sq.term(),
        "piecewise(x^2 != 0, x*sqrt(x^2)^(-1), derivative(sqrt(x^2), x, 1))",
        c,
    );
    assert!(
        !d_sqrt_sq.display(c).unwrap().contains("abs("),
        "differentiate must not rewrite sqrt(x^2) to abs(x)"
    );

    // `log(exp(x))` yields `1` via witness cancellation of `exp(x)^(-1) * exp(x)`,
    // while `sin(exp(log(x)))` keeps `exp(log(x))` untouched inside `cos(...)`.
    let d_log_exp = parse_fv("log(exp(x))", x_real, c)
        .differentiate("x", 1, c)
        .unwrap();
    assert_fv_parts(&d_log_exp, "1", "true", c);

    let d_sin_exp_log = parse_fv("sin(exp(log(x)))", x_pos, c)
        .differentiate("x", 1, c)
        .unwrap();
    assert_fv_parts(
        &d_sin_exp_log,
        "x^(-1)*exp(log(x))*cos(exp(log(x)))",
        "true",
        c,
    );
    assert!(
        d_sin_exp_log
            .display(c)
            .unwrap()
            .contains("cos(exp(log(x)))"),
        "expected unrefined `exp(log(x))` inside `cos(...)`"
    );
}

#[test]
fn functions_tsv_96_rows_and_bare_fractional_power_negative() {
    let raw_bytes = include_bytes!("fixtures/functions.tsv");
    assert_eq!(
        sha256_hex(raw_bytes),
        FUNCTIONS_FIXTURE_SHA256,
        "tests/fixtures/functions.tsv SHA-256 mismatch"
    );

    let text = std::str::from_utf8(raw_bytes).expect("functions.tsv must be UTF-8");
    let mut lines = text.lines();
    assert_eq!(
        lines.next(),
        Some(FUNCTIONS_FIXTURE_HEADER),
        "line 1 of functions.tsv must be the header row"
    );

    let wide = Limits::new()
        .with_max_work(50_000_000)
        .with_max_nodes(500_000)
        .with_max_storage_bytes(64 << 20);
    let mut c = context(wide);
    let x_real = parse_scope("x: real", &mut c).unwrap();

    let mut row_count = 0_usize;
    let mut translated_count = 0_usize;

    for (idx, line) in lines.enumerate() {
        let line_no = idx + 2;
        assert!(
            !line.is_empty() && !line.starts_with('#'),
            "line {line_no}: unexpected empty or comment line in functions.tsv"
        );
        let cols: Vec<&str> = line.split('\t').collect();
        assert_eq!(
            cols.len(),
            3,
            "line {line_no}: expected 3 columns, got {}",
            cols.len()
        );
        let source = cols[0];
        let order: u64 = cols[1]
            .parse()
            .unwrap_or_else(|err| panic!("line {line_no}: bad order `{}`: {err}", cols[1]));
        let expected = parse_exact_rational(cols[2], &mut c);

        let (translated, was_translated) = translate_cube_root_syntax(source);
        if was_translated {
            translated_count += 1;
        }

        let fv = FunctionValue::parse(&translated, x_real.clone(), &mut c)
            .unwrap_or_else(|err| panic!("line {line_no}: parse `{translated}` failed: {err}"));
        let diff = fv.differentiate("x", order, &mut c).unwrap_or_else(|err| {
            panic!("line {line_no}: differentiate `{translated}` order {order} failed: {err}")
        });

        assert!(
            !contains_formal_derivative_or_piecewise(diff.term()),
            "line {line_no}: unexpected formal derivative or piecewise in `{}`",
            diff.display(&mut c).unwrap()
        );

        let actual = eval_term_at_zero(diff.term(), &mut c);
        let oracle =
            taylor_oracle_derivative_at_zero(source, usize::try_from(order).unwrap(), &mut c);
        assert_eq!(
            oracle, expected,
            "line {line_no}: Taylor oracle disagreed with fixture for `{source}` order {order}"
        );
        assert_eq!(
            actual, expected,
            "line {line_no}: differentiate disagreed with fixture for `{source}` order {order}"
        );
        assert_eq!(c.retained(), Storage::ZERO, "line {line_no}: retained");

        row_count += 1;
    }

    assert_eq!(
        row_count, 96,
        "expected exactly 96 data rows in functions.tsv"
    );
    assert_eq!(
        translated_count, 12,
        "expected exactly 12 translated cube-root rows in functions.tsv"
    );

    // Bare fractional-power syntax must fail with `FaultKind::NonIntegerExponent`.
    let err = FunctionValue::parse("(1+1*x^2)^(1/3)", x_real, &mut c).unwrap_err();
    assert_fault(&err, FaultKind::NonIntegerExponent);
}

#[test]
fn deep_function_differentiation_passes_on_a_2_mib_stack() {
    on_small_stack(|| {
        let limits = Limits::new()
            .with_max_depth(2_048)
            .with_max_work(u64::MAX)
            .with_max_nodes(5_000_000)
            .with_max_storage_bytes(512 << 20)
            .with_max_input_bytes(1 << 20)
            .with_max_output_bytes(1 << 20);
        let mut c = context(limits);
        let empty = Assumptions::new();

        let mut src = String::from("x");
        for _ in 0..500_usize {
            src = format!("sin({src})");
        }
        let fv = FunctionValue::parse(&src, empty, &mut c).unwrap();
        assert!(fv.term().depth() > 500);

        let diff = fv.differentiate("x", 1, &mut c).unwrap();
        assert!(diff.term().depth() > 500);
        assert_eq!(is_truth(diff.condition()), Some(true));
        assert_eq!(c.retained(), Storage::ZERO);
    });
}

#[test]
fn function_differentiation_obeys_exact_limits_and_cancellation() {
    let mut setup = default_context();

    let cases: &[(&str, &str)] = &[
        ("", "sin(2*x)"),
        ("x: real", "log(1 + x^2)"),
        ("x: real", "asin(x)"),
        ("x: real", "abs(x)"),
        (
            "x: real",
            "piecewise(or(x <= 1, 1/x != 1, 1/y != 1), piecewise(x <= 1, x, 5), 2)",
        ),
    ];

    for (idx, &(scope_src, input)) in cases.iter().enumerate() {
        let scope = scope_or_empty(scope_src, &mut setup);
        let fv = FunctionValue::parse(input, scope, &mut setup).unwrap();
        let fv_snapshot = fv.clone();

        // Baseline run: exact work and cancel-poll count.
        let baseline_probe = CountingProbe::never();
        let mut baseline_ctx = observed_context(Limits::new(), &baseline_probe);
        let baseline = fv.differentiate("x", 1, &mut baseline_ctx).unwrap();
        let exact_work = baseline_ctx.work_used();
        let total_polls = baseline_probe.polls();
        assert!(exact_work > 0, "expected positive work at case={idx}");
        assert!(total_polls > 0, "expected positive polls at case={idx}");
        assert_eq!(baseline_ctx.retained(), Storage::ZERO);

        // Exact `max_work` succeeds; `max_work - 1` fails with `ResourceLimit(Work)`.
        let mut ok_work_ctx = context(Limits::new().with_max_work(exact_work));
        let ok_work = fv.differentiate("x", 1, &mut ok_work_ctx).unwrap();
        assert!(ok_work.equals(&baseline, &mut setup).unwrap());
        assert_eq!(ok_work_ctx.retained(), Storage::ZERO);

        let mut fail_work_ctx = context(Limits::new().with_max_work(exact_work - 1));
        let err = fv.differentiate("x", 1, &mut fail_work_ctx).unwrap_err();
        assert_limit_field(&err, LimitField::Work, idx);
        assert_eq!(fail_work_ctx.retained(), Storage::ZERO);
        assert!(fv.equals(&fv_snapshot, &mut setup).unwrap());

        // Exact `max_nodes` boundary (binary search minimum admitting value) and `-1`.
        let mut lo_nodes = 1_u64;
        let mut hi_nodes = baseline.storage().nodes.max(1);
        while fv
            .differentiate("x", 1, &mut context(Limits::new().with_max_nodes(hi_nodes)))
            .is_err()
        {
            hi_nodes *= 2;
        }
        while lo_nodes < hi_nodes {
            let mid = lo_nodes + (hi_nodes - lo_nodes) / 2;
            if fv
                .differentiate("x", 1, &mut context(Limits::new().with_max_nodes(mid)))
                .is_ok()
            {
                hi_nodes = mid;
            } else {
                lo_nodes = mid + 1;
            }
        }
        let exact_nodes = lo_nodes;
        assert!(exact_nodes > 1, "expected exact_nodes > 1 at case={idx}");
        let mut ok_nodes_ctx = context(Limits::new().with_max_nodes(exact_nodes));
        let ok_nodes = fv.differentiate("x", 1, &mut ok_nodes_ctx).unwrap();
        assert!(ok_nodes.equals(&baseline, &mut setup).unwrap());
        assert_eq!(ok_nodes_ctx.retained(), Storage::ZERO);

        let mut fail_nodes_ctx = context(Limits::new().with_max_nodes(exact_nodes - 1));
        let err = fv.differentiate("x", 1, &mut fail_nodes_ctx).unwrap_err();
        assert_limit_field(&err, LimitField::Nodes, 10 + idx);
        assert_eq!(fail_nodes_ctx.retained(), Storage::ZERO);
        assert!(fv.equals(&fv_snapshot, &mut setup).unwrap());

        // Exact `max_storage_bytes` boundary and `-1`.
        let mut lo_bytes = 1_u64;
        let mut hi_bytes = baseline.storage().bytes.max(1);
        while fv
            .differentiate(
                "x",
                1,
                &mut context(Limits::new().with_max_storage_bytes(hi_bytes)),
            )
            .is_err()
        {
            hi_bytes *= 2;
        }
        while lo_bytes < hi_bytes {
            let mid = lo_bytes + (hi_bytes - lo_bytes) / 2;
            if fv
                .differentiate(
                    "x",
                    1,
                    &mut context(Limits::new().with_max_storage_bytes(mid)),
                )
                .is_ok()
            {
                hi_bytes = mid;
            } else {
                lo_bytes = mid + 1;
            }
        }
        let exact_bytes = lo_bytes;
        assert!(exact_bytes > 1, "expected exact_bytes > 1 at case={idx}");
        let mut ok_bytes_ctx = context(Limits::new().with_max_storage_bytes(exact_bytes));
        let ok_bytes = fv.differentiate("x", 1, &mut ok_bytes_ctx).unwrap();
        assert!(ok_bytes.equals(&baseline, &mut setup).unwrap());
        assert_eq!(ok_bytes_ctx.retained(), Storage::ZERO);

        let mut fail_bytes_ctx = context(Limits::new().with_max_storage_bytes(exact_bytes - 1));
        let err = fv.differentiate("x", 1, &mut fail_bytes_ctx).unwrap_err();
        assert_limit_field(&err, LimitField::StorageBytes, 20 + idx);
        assert_eq!(fail_bytes_ctx.retained(), Storage::ZERO);
        assert!(fv.equals(&fv_snapshot, &mut setup).unwrap());

        // Cancellation at every single charge point `1..=total_polls`.
        for k in 1..=total_polls {
            let probe = CountingProbe::after(k - 1);
            let mut cancel_ctx = observed_context(Limits::new(), &probe);
            let err = fv.differentiate("x", 1, &mut cancel_ctx).unwrap_err();
            assert_eq!(
                err.kind(),
                ErrorKind::Cancelled,
                "expected Cancelled at case={idx} poll={k}"
            );
            assert_eq!(probe.polls(), k);
            assert_eq!(cancel_ctx.retained(), Storage::ZERO);
            assert!(fv.equals(&fv_snapshot, &mut default_context()).unwrap());
        }

        // Exact poll budget succeeds identically.
        let pass_probe = CountingProbe::after(total_polls);
        let mut pass_ctx = observed_context(Limits::new(), &pass_probe);
        let pass_res = fv.differentiate("x", 1, &mut pass_ctx).unwrap();
        assert_eq!(pass_probe.polls(), total_polls);
        assert_eq!(pass_ctx.work_used(), exact_work);
        assert_eq!(pass_ctx.retained(), Storage::ZERO);
        assert!(pass_res.equals(&baseline, &mut setup).unwrap());
    }
}

#[test]
fn porting_and_fixtures_readme_match_copied_fixture_sha256() {
    let functions_bytes = include_bytes!("fixtures/functions.tsv");
    let calculus_bytes = include_bytes!("fixtures/calculus_rational.tsv");
    assert_eq!(sha256_hex(functions_bytes), FUNCTIONS_FIXTURE_SHA256);
    assert_eq!(sha256_hex(calculus_bytes), CALCULUS_RATIONAL_FIXTURE_SHA256);

    let porting = include_str!("../PORTING.md");
    let fixtures_readme = include_str!("fixtures/README.md");

    for (doc_name, doc) in [
        ("PORTING.md", porting),
        ("tests/fixtures/README.md", fixtures_readme),
    ] {
        for needle in [
            "functions.tsv",
            FUNCTIONS_FIXTURE_SHA256,
            "calculus_rational.tsv",
            CALCULUS_RATIONAL_FIXTURE_SHA256,
        ] {
            assert!(doc.contains(needle), "{doc_name} must record `{needle}`");
        }
    }

    // Zero frozen Rust source files were ported for symbolic or rational
    // differentiation.
    assert!(
        !porting.contains("| `src/functions/differentiate.rs`"),
        "PORTING.md must not list a ported Rust source row for src/functions/differentiate.rs"
    );
    assert!(
        !porting.contains("| `src/algebra/rational.rs`"),
        "PORTING.md must not list a ported Rust source row for src/algebra/rational.rs"
    );
}

// ---------------------------------------------------------------------------
// Taylor and Laurent series expansion integration tests

fn expand_series(
    expr_src: &str,
    scope: Assumptions,
    var: &str,
    center_src: &str,
    order: u64,
    ctx: &mut Context,
) -> SeriesExpansion {
    let fv = parse_fv(expr_src, scope, ctx);
    let center = parse(center_src, ctx)
        .unwrap_or_else(|err| panic!("failed to parse center `{center_src}`: {err}"));
    fv.series(var, &center, order, ctx).unwrap_or_else(|err| {
        panic!("expected series({expr_src}, {var}, {center_src}, {order}) to succeed, got {err}")
    })
}

fn assert_series_coeffs(series: &SeriesExpansion, want: &[(i64, &str)], ctx: &mut Context) {
    assert!(
        series.is_evaluated(),
        "expected evaluated series, got {}",
        series.display(ctx).unwrap()
    );
    let coeffs = series.coefficients().unwrap();
    let order_i64 = i64::try_from(series.order()).unwrap();
    for pair in coeffs.windows(2) {
        assert!(
            pair[0].0 < pair[1].0,
            "coefficients not strictly ascending: {}",
            series.display(ctx).unwrap()
        );
    }
    for (k, _) in coeffs {
        assert!(
            *k < order_i64,
            "coefficient exponent {k} >= order {order_i64} in {}",
            series.display(ctx).unwrap()
        );
    }
    assert_eq!(
        coeffs.len(),
        want.len(),
        "coefficient count mismatch: got {}",
        series.display(ctx).unwrap()
    );
    for ((got_k, got_t), (want_k, want_src)) in coeffs.iter().zip(want.iter()) {
        assert_eq!(
            got_k,
            want_k,
            "exponent mismatch in {}",
            series.display(ctx).unwrap()
        );
        assert_term_eq(got_t, want_src, ctx);
    }
}

fn assert_series_unevaluated(
    series: &SeriesExpansion,
    var: &str,
    center_src: &str,
    order: u64,
    ctx: &mut Context,
) {
    assert!(
        !series.is_evaluated(),
        "expected unevaluated series, got {}",
        series.display(ctx).unwrap()
    );
    assert!(series.coefficients().is_none());
    assert_eq!(series.variable(), var);
    assert_term_eq(series.center(), center_src, ctx);
    assert_eq!(series.order(), order);
    let expected_center = parse(center_src, ctx).unwrap().display(ctx).unwrap();
    let expected_text =
        format!("series({var}, center: {expected_center}, order: {order}; unevaluated)");
    assert_eq!(series.display(ctx).unwrap(), expected_text);
}

fn is_term_exact_zero(term: &Term) -> bool {
    if let Some(q) = term.as_number() {
        return q.is_zero();
    }
    if let Some((coeff, _)) = term.as_product() {
        return coeff.is_zero();
    }
    false
}

/// Independent truncated Cauchy product of two evaluated series coefficient lists.
fn cauchy_product_coeffs(
    left: &[(i64, Term)],
    right: &[(i64, Term)],
    order: i64,
    ctx: &mut Context,
) -> Vec<(i64, Term)> {
    let mut acc: BTreeMap<i64, Term> = BTreeMap::new();
    for (i, a) in left {
        for (j, b) in right {
            let k = i + j;
            if k >= order {
                continue;
            }
            let raw_prod = Term::product(&[a.clone(), b.clone()], ctx).unwrap();
            let (prod, _) = remove_negative_exponents(&raw_prod, ctx).unwrap();
            let next = match acc.remove(&k) {
                Some(prev) => {
                    let raw_sum = Term::sum(&[prev, prod], ctx).unwrap();
                    let (sum, _) = remove_negative_exponents(&raw_sum, ctx).unwrap();
                    sum
                }
                None => prod,
            };
            if !is_term_exact_zero(&next) {
                acc.insert(k, next);
            }
        }
    }
    acc.into_iter().collect()
}

fn binomial_coeff(n: u64, k: u64, ctx: &mut Context) -> Rational {
    let k = k.min(n - k);
    let mut acc = Rational::from(1_i64);
    for i in 1..=k {
        let num = Rational::from(i64::try_from(n - k + i).unwrap());
        let den = Rational::from(i64::try_from(i).unwrap());
        acc = acc.multiply(&num, ctx).unwrap().divide(&den, ctx).unwrap();
    }
    acc
}

fn factorial_rational(n: u64, ctx: &mut Context) -> Rational {
    let mut acc = Rational::from(1_i64);
    for i in 2..=n {
        let factor = Rational::from(i64::try_from(i).unwrap());
        acc = acc.multiply(&factor, ctx).unwrap();
    }
    acc
}

#[test]
fn series_expansion_reports_center_order_truncation_coefficients_and_condition() {
    let c = &mut default_context();
    let empty = Assumptions::new();
    let x_real = parse_scope("x: real", c).unwrap();
    let zero = parse("0", c).unwrap();

    // 1. Regular Taylor series retaining domain condition: `x/x` at 0.
    let fv_ratio = parse_fv("x / x", empty.clone(), c);
    let s_ratio = fv_ratio.series("x", &zero, 4, c).unwrap();
    assert!(s_ratio.is_evaluated());
    assert_eq!(s_ratio.variable(), "x");
    assert_term_eq(s_ratio.center(), "0", c);
    assert_eq!(s_ratio.order(), 4);
    assert_series_coeffs(&s_ratio, &[(0, "1")], c);
    assert_cond_eq(s_ratio.condition(), "x != 0", c);
    assert_eq!(s_ratio.assumptions(), &empty);
    assert!(s_ratio.source().equals(&fv_ratio, c).unwrap());
    assert_eq!(
        s_ratio.display(c).unwrap(),
        "series(x, center: 0, order: 4; coefficients: [0: 1]; O((x-(0))^4))"
    );

    // 2. Regular Taylor series retaining call domain condition and scope: `tan(x)` at 0.
    let fv_tan = parse_fv("tan(x)", x_real.clone(), c);
    let s_tan = fv_tan.series("x", &zero, 6, c).unwrap();
    assert!(s_tan.is_evaluated());
    assert_eq!(s_tan.variable(), "x");
    assert_term_eq(s_tan.center(), "0", c);
    assert_eq!(s_tan.order(), 6);
    assert_series_coeffs(&s_tan, &[(1, "1"), (3, "1/3"), (5, "2/15")], c);
    assert_cond_eq(s_tan.condition(), "cos(x) != 0", c);
    assert_eq!(s_tan.assumptions(), &x_real);
    assert!(s_tan.source().equals(&fv_tan, c).unwrap());
    assert_eq!(
        s_tan.display(c).unwrap(),
        "series(x, center: 0, order: 6; coefficients: [1: 1, 3: 1/3, 5: 2/15]; O((x-(0))^6))"
    );

    // Exact StorageCost accounting on an evaluated expansion.
    let mut expected_tan_storage = fv_tan
        .storage()
        .saturating_add(Storage::new(0, 1))
        .saturating_add(s_tan.center().storage())
        .saturating_add(s_tan.condition().storage())
        .saturating_add(s_tan.assumptions().storage());
    for (_, term) in s_tan.coefficients().unwrap() {
        expected_tan_storage = expected_tan_storage
            .saturating_add(term.storage())
            .saturating_add(Storage::new(1, 16));
    }
    assert_eq!(s_tan.storage(), expected_tan_storage);

    // 3. `order == 0` on a regular input (`sin(x)` at 0) yields empty coefficients and `O((x-(0))^0)`.
    let fv_sin = parse_fv("sin(x)", empty.clone(), c);
    let s_sin0 = fv_sin.series("x", &zero, 0, c).unwrap();
    assert!(s_sin0.is_evaluated());
    assert_eq!(s_sin0.order(), 0);
    assert_eq!(s_sin0.coefficients().map(<[_]>::len), Some(0));
    assert_cond_eq(s_sin0.condition(), "true", c);
    assert_eq!(
        s_sin0.display(c).unwrap(),
        "series(x, center: 0, order: 0; coefficients: []; O((x-(0))^0))"
    );

    // 4. `order == 0` on a pole input (`1/sin(x)` at 0) retains principal-part terms.
    let s_pole0 = expand_series("1 / sin(x)", empty.clone(), "x", "0", 0, c);
    assert!(s_pole0.is_evaluated());
    assert_eq!(s_pole0.order(), 0);
    assert_series_coeffs(&s_pole0, &[(-1, "1")], c);
    assert_eq!(
        s_pole0.display(c).unwrap(),
        "series(x, center: 0, order: 0; coefficients: [-1: 1]; O((x-(0))^0))"
    );

    // 5. Unevaluated series (`log(x)` at 0) preserves complete metadata and storage cost.
    let fv_log = parse_fv("log(x)", x_real.clone(), c);
    let s_log = fv_log.series("x", &zero, 4, c).unwrap();
    assert_series_unevaluated(&s_log, "x", "0", 4, c);
    assert_cond_eq(s_log.condition(), "x != 0", c);
    assert_eq!(s_log.assumptions(), &x_real);
    assert!(s_log.source().equals(&fv_log, c).unwrap());
    let expected_log_storage = fv_log
        .storage()
        .saturating_add(Storage::new(0, 1))
        .saturating_add(s_log.center().storage())
        .saturating_add(s_log.condition().storage())
        .saturating_add(s_log.assumptions().storage());
    assert_eq!(s_log.storage(), expected_log_storage);

    // 6. Structural `equals`: true on equal expansions; false when any field differs.
    let s_sin4_a = fv_sin.series("x", &zero, 4, c).unwrap();
    let s_sin4_b = parse_fv("sin(x)", empty.clone(), c)
        .series("x", &zero, 4, c)
        .unwrap();
    assert!(s_sin4_a.equals(&s_sin4_b, c).unwrap());
    let s_log_b = parse_fv("log(x)", x_real.clone(), c)
        .series("x", &zero, 4, c)
        .unwrap();
    assert!(s_log.equals(&s_log_b, c).unwrap());

    // Variable differs (`x` vs `y` on constant `1`).
    let s_const_x = expand_series("1", empty.clone(), "x", "0", 4, c);
    let s_const_y = expand_series("1", empty.clone(), "y", "0", 4, c);
    assert!(!s_const_x.equals(&s_const_y, c).unwrap());

    // Center differs (`0` vs `1`).
    let one = parse("1", c).unwrap();
    let s_sin4_c1 = fv_sin.series("x", &one, 4, c).unwrap();
    assert!(!s_sin4_a.equals(&s_sin4_c1, c).unwrap());

    // Order differs (`4` vs `6`).
    let s_sin6 = fv_sin.series("x", &zero, 6, c).unwrap();
    assert!(!s_sin4_a.equals(&s_sin6, c).unwrap());

    // Coefficients differ (`sin(x)` vs `cos(x)`), and evaluated vs unevaluated.
    let s_cos4 = expand_series("cos(x)", empty.clone(), "x", "0", 4, c);
    assert!(!s_sin4_a.equals(&s_cos4, c).unwrap());
    assert!(!s_sin4_a.equals(&s_log, c).unwrap());

    // Condition differs (`1` with `true` vs `1` with `x != 0`, identical coefficients `[0: 1]`).
    let fv_one_cond = FunctionValue::new(
        one.clone(),
        parse_condition("x != 0", c).unwrap(),
        empty.clone(),
        c,
    )
    .unwrap();
    let s_one_cond = fv_one_cond.series("x", &zero, 4, c).unwrap();
    assert!(!s_const_x.equals(&s_one_cond, c).unwrap());

    // Assumptions differ (`{}` vs `{x: real}`).
    let s_sin4_real = parse_fv("sin(x)", x_real, c)
        .series("x", &zero, 4, c)
        .unwrap();
    assert!(!s_sin4_a.equals(&s_sin4_real, c).unwrap());

    // Source differs despite matching coefficients (`sin(x)` vs `x` at order 2 both give `[1: 1]`).
    let s_sin2 = fv_sin.series("x", &zero, 2, c).unwrap();
    let s_x2 = expand_series("x", empty, "x", "0", 2, c);
    assert_series_coeffs(&s_sin2, &[(1, "1")], c);
    assert_series_coeffs(&s_x2, &[(1, "1")], c);
    assert!(!s_sin2.equals(&s_x2, c).unwrap());

    assert_eq!(c.retained(), Storage::ZERO);
}

#[test]
fn seeded_series_product_and_exp_log_roundtrip_properties() {
    let mut seq = Sequence::new(0x5EED_0000_0000_0A01);
    let wide = Limits::new()
        .with_max_work(50_000_000)
        .with_max_nodes(500_000)
        .with_max_storage_bytes(64 << 20);
    let c = &mut context(wide);
    let empty = Assumptions::new();
    let x_real = parse_scope("x: real", c).unwrap();

    // Part A: 36 seeded product pairs covering regular Taylor factors, Laurent poles,
    // and shifted centers.
    let zero_factors: &[&str] = &[
        "1 + 2*x - x^2",
        "exp(x)",
        "exp(-2*x)",
        "sin(x)",
        "cos(x)",
        "tan(x)",
        "log(1 + x)",
        "sqrt(1 + x)",
        "1 / (1 + x)",
        "1 / x",
        "1 / x^2",
        "1 / sin(x)",
        "1 / (1 - cos(x))",
        "tan(x + pi/2)",
        "x^(-1) + 2 + 3*x",
    ];
    let shifted_centers: &[(&str, &[&str])] = &[
        (
            "1",
            &[
                "x",
                "x^2 - 1",
                "exp(x - 1)",
                "sin(x - 1)",
                "cos(x - 1)",
                "log(x)",
                "sqrt(x)",
                "1 / (x - 1)",
                "1 / (x - 1)^2",
                "1 / sin(x - 1)",
            ],
        ),
        (
            "-1",
            &[
                "2 + x",
                "(x + 1)^2 + 1",
                "exp(x + 1)",
                "sin(x + 1)",
                "cos(x + 1)",
                "1 / (x + 1)",
                "1 / sin(x + 1)",
            ],
        ),
        (
            "1/2",
            &[
                "1 + x",
                "exp(2*x - 1)",
                "sin(2*x - 1)",
                "cos(2*x - 1)",
                "log(2*x)",
                "1 / (2*x - 1)",
            ],
        ),
    ];

    for case_idx in 0..36_usize {
        let (center_src, f_src, g_src) = if case_idx < 22 {
            let f = *seq.pick(zero_factors);
            let g = *seq.pick(zero_factors);
            ("0", f, g)
        } else {
            let (center_src, pool) = *seq.pick(shifted_centers);
            let f = *seq.pick(pool);
            let g = *seq.pick(pool);
            (center_src, f, g)
        };
        let order = u64::try_from(seq.next_in(0, 6)).unwrap();
        let prod_src = format!("({f_src}) * ({g_src})");

        let s_fg = expand_series(&prod_src, empty.clone(), "x", center_src, order, c);
        assert!(
            s_fg.is_evaluated(),
            "case {case_idx}: expected product `{prod_src}` at {center_src} order {order} to evaluate"
        );

        // Probe valuations to ensure each factor is expanded far enough for exact
        // Cauchy multiplication even when the partner has a Laurent pole.
        let probe_order = order + 4;
        let probe_f = expand_series(f_src, empty.clone(), "x", center_src, probe_order, c);
        let probe_g = expand_series(g_src, empty.clone(), "x", center_src, probe_order, c);
        assert!(
            probe_f.is_evaluated(),
            "case {case_idx}: factor f `{f_src}`"
        );
        assert!(
            probe_g.is_evaluated(),
            "case {case_idx}: factor g `{g_src}`"
        );

        let order_i64 = i64::try_from(order).unwrap();
        let probe_i64 = i64::try_from(probe_order).unwrap();
        let vf = probe_f
            .coefficients()
            .unwrap()
            .first()
            .map_or(probe_i64, |(k, _)| *k);
        let vg = probe_g
            .coefficients()
            .unwrap()
            .first()
            .map_or(probe_i64, |(k, _)| *k);

        let need_f = u64::try_from((order_i64 - vg).max(order_i64).max(0)).unwrap();
        let need_g = u64::try_from((order_i64 - vf).max(order_i64).max(0)).unwrap();

        let s_f = expand_series(f_src, empty.clone(), "x", center_src, need_f, c);
        let s_g = expand_series(g_src, empty.clone(), "x", center_src, need_g, c);
        let expected_coeffs = cauchy_product_coeffs(
            s_f.coefficients().unwrap(),
            s_g.coefficients().unwrap(),
            order_i64,
            c,
        );
        let got_coeffs = s_fg.coefficients().unwrap();

        assert_eq!(
            got_coeffs.len(),
            expected_coeffs.len(),
            "case {case_idx} (`{prod_src}` at {center_src}, order {order}): length mismatch: got {}",
            s_fg.display(c).unwrap()
        );
        for ((gk, gt), (ek, et)) in got_coeffs.iter().zip(expected_coeffs.iter()) {
            assert_eq!(
                gk, ek,
                "case {case_idx} (`{prod_src}` at {center_src}, order {order}): exponent mismatch"
            );
            assert!(
                gt.equals(et, c).unwrap(),
                "case {case_idx} (`{prod_src}` at {center_src}, order {order}) at k={gk}: got `{}` != cauchy `{}`",
                gt.display(c).unwrap(),
                et.display(c).unwrap()
            );
        }
        assert_eq!(s_fg.order(), order);
        let fv_fg = parse_fv(&prod_src, empty.clone(), c);
        assert!(
            s_fg.condition().equals(fv_fg.condition(), c).unwrap(),
            "case {case_idx} (`{prod_src}` at {center_src}, order {order}): condition mismatch: got `{}` != `{}`",
            s_fg.condition().display(c).unwrap(),
            fv_fg.condition().display(c).unwrap()
        );
    }

    // Part B: 28 seeded `exp(log(f))` roundtrip cases on proved-positive / off-cut regular inputs.
    // First 20 cases anchor at `f(c) = 1` so `exp(log(1)) = 1` yields directly identical
    // unrefined coefficients; the remaining 8 test off-cut anchors (`f(c) > 1` or `i`)
    // verifying both no-auto-refine raw terms and exact coefficient recovery after explicit refine.
    let unit_centers: &[&str] = &["0", "1", "-1", "1/2"];
    for case_idx in 0..20_usize {
        let center_src = *seq.pick(unit_centers);
        let order = u64::try_from(seq.next_in(0, 6)).unwrap();
        let a = seq.next_in(-3, 3);
        let b = seq.next_in(-2, 2);
        let shift = if center_src == "0" {
            String::from("x")
        } else {
            format!("(x - ({center_src}))")
        };
        let f_src = match case_idx % 5 {
            0 => format!("1 + ({a})*{shift} + ({b})*{shift}^2"),
            1 => format!("exp(({a})*{shift})"),
            2 => format!("cos(({a})*{shift}) + ({b})*{shift}"),
            3 => format!("1 + ({a})*sin({shift})"),
            _ => format!("sqrt(1 + ({a})*{shift})"),
        };
        let roundtrip_src = format!("exp(log({f_src}))");

        let s_f = expand_series(&f_src, x_real.clone(), "x", center_src, order, c);
        let s_rt = expand_series(&roundtrip_src, x_real.clone(), "x", center_src, order, c);
        assert!(
            s_f.is_evaluated() && s_rt.is_evaluated(),
            "roundtrip case {case_idx}: `{roundtrip_src}` at {center_src}"
        );
        assert_eq!(s_rt.order(), s_f.order());

        let f_coeffs = s_f.coefficients().unwrap();
        let rt_coeffs = s_rt.coefficients().unwrap();
        assert_eq!(
            rt_coeffs.len(),
            f_coeffs.len(),
            "roundtrip case {case_idx} (`{roundtrip_src}` at {center_src}, order {order}): got {} vs {}",
            s_rt.display(c).unwrap(),
            s_f.display(c).unwrap()
        );
        for ((rk, rt), (fk, ft)) in rt_coeffs.iter().zip(f_coeffs.iter()) {
            assert_eq!(rk, fk, "roundtrip case {case_idx}: exponent mismatch");
            assert!(
                rt.equals(ft, c).unwrap(),
                "roundtrip case {case_idx} (`{roundtrip_src}`) at k={rk}: got `{}` != `{}`",
                rt.display(c).unwrap(),
                ft.display(c).unwrap()
            );
        }

        // Domain condition preservation: `exp(log(f))` either simplifies `exp(...) != 0`
        // to `true` or retains the `f != 0` condition.
        if case_idx % 5 == 1 {
            assert_cond_eq(s_rt.condition(), "true", c);
        } else {
            let fv_f = parse_fv(&f_src, x_real.clone(), c);
            if fv_f.term().as_number().is_none() {
                let want_ne = Term::comparison(
                    kalyx::term::Relation::Ne,
                    fv_f.term(),
                    &parse("0", c).unwrap(),
                    c,
                )
                .unwrap();
                assert!(
                    s_rt.condition().equals(&want_ne, c).unwrap()
                        || is_term_exact_zero(fv_f.term()),
                    "roundtrip case {case_idx}: expected condition `{}` on `{roundtrip_src}`, got `{}`",
                    want_ne.display(c).unwrap(),
                    s_rt.condition().display(c).unwrap()
                );
            }
        }
    }

    // Additional 8 seeded off-cut cases with `f(0) != 1` (positive integers `>= 2` or `i`).
    for case_idx in 0..8_usize {
        let order = u64::try_from(seq.next_in(2, 5)).unwrap();
        let a = seq.next_in(-2, 2);
        let b = seq.next_in(-2, 2);
        let (scope, f_src) = match case_idx % 4 {
            0 => (x_real.clone(), format!("2 + ({a})*x + ({b})*x^2")),
            1 => (x_real.clone(), format!("2 + sin(x) + ({a})*x")),
            2 => (x_real.clone(), format!("cos(x) + 2 + ({a})*x")),
            _ => (empty.clone(), format!("i + ({a})*x")),
        };
        let roundtrip_src = format!("exp(log({f_src}))");

        let s_f = expand_series(&f_src, scope.clone(), "x", "0", order, c);
        let s_rt = expand_series(&roundtrip_src, scope.clone(), "x", "0", order, c);
        assert!(s_f.is_evaluated() && s_rt.is_evaluated());
        assert_eq!(s_rt.order(), order);

        let f_coeffs = s_f.coefficients().unwrap();
        let rt_coeffs = s_rt.coefficients().unwrap();
        assert_eq!(
            rt_coeffs.len(),
            f_coeffs.len(),
            "off-cut roundtrip case {case_idx} (`{roundtrip_src}` order {order}): rt={} vs f={}",
            s_rt.display(c).unwrap(),
            s_f.display(c).unwrap()
        );
        for ((rk, rt), (fk, ft)) in rt_coeffs.iter().zip(f_coeffs.iter()) {
            assert_eq!(rk, fk);
            let refined_rt = FunctionValue::from_term(rt, scope.clone(), c)
                .unwrap()
                .refine(&empty, c)
                .unwrap();
            assert!(
                refined_rt.term().equals(ft, c).unwrap(),
                "off-cut roundtrip case {case_idx} at k={rk}: refined `{}` != `{}`",
                refined_rt.display(c).unwrap(),
                ft.display(c).unwrap()
            );
        }
    }

    assert_eq!(c.retained(), Storage::ZERO);
}

#[test]
fn bernoulli_generating_function_coefficients_match_independent_oracle() {
    let wide = Limits::new()
        .with_max_work(50_000_000)
        .with_max_nodes(500_000)
        .with_max_storage_bytes(64 << 20);
    let c = &mut context(wide);
    let empty = Assumptions::new();

    // Independent exact rational Bernoulli recurrence oracle:
    // B_0 = 1, and for n >= 1: B_n = -(1/(n+1)) * sum_{k=0}^{n-1} C(n+1, k) * B_k.
    let mut bernoulli: Vec<Rational> = Vec::with_capacity(13);
    bernoulli.push(Rational::from(1_i64));
    for n in 1..=12_u64 {
        let mut sum = Rational::from(0_i64);
        for k in 0..n {
            let binom = binomial_coeff(n + 1, k, c);
            let term = binom
                .multiply(&bernoulli[usize::try_from(k).unwrap()], c)
                .unwrap();
            sum = sum.add(&term, c).unwrap();
        }
        let neg_sum = sum.negate(c).unwrap();
        let denom = Rational::from(i64::try_from(n + 1).unwrap());
        bernoulli.push(neg_sum.divide(&denom, c).unwrap());
    }

    // Cross-check the independent recurrence against exact canonical values through B_12.
    let known: &[(usize, i64, i64)] = &[
        (0, 1, 1),
        (1, -1, 2),
        (2, 1, 6),
        (3, 0, 1),
        (4, -1, 30),
        (5, 0, 1),
        (6, 1, 42),
        (7, 0, 1),
        (8, -1, 30),
        (9, 0, 1),
        (10, 5, 66),
        (11, 0, 1),
        (12, -691, 2730),
    ];
    for &(n, num, den) in known {
        let want = rat_frac(num, den, c);
        assert_eq!(bernoulli[n], want, "oracle sanity mismatch at B_{n}");
    }

    // Expand `x / (exp(x) - 1)` at `center = 0` to `order = 13` (covers n = 0..=12).
    let series = expand_series("x / (exp(x) - 1)", empty, "x", "0", 13, c);
    assert!(series.is_evaluated());
    assert_eq!(series.order(), 13);
    let coeffs = series.coefficients().unwrap();

    // Every exponent must lie in `0..=12` (removable singularity at 0 cancels the pole).
    let mut coeff_map: BTreeMap<i64, &Term> = BTreeMap::new();
    for (k, term) in coeffs {
        assert!((0..13).contains(k), "unexpected exponent {k}");
        coeff_map.insert(*k, term);
    }

    for n in 0..=12_u64 {
        let k = i64::try_from(n).unwrap();
        let expected_bn = &bernoulli[usize::try_from(n).unwrap()];
        if expected_bn.is_zero() {
            assert!(
                !coeff_map.contains_key(&k),
                "odd Bernoulli entry n={n} must be omitted, got {}",
                coeff_map[&k].display(c).unwrap()
            );
        } else {
            let term = coeff_map
                .get(&k)
                .unwrap_or_else(|| panic!("missing nonzero Bernoulli entry n={n}"));
            let coeff_rat = term.as_number().unwrap_or_else(|| {
                panic!(
                    "expected exact rational coefficient at n={n}, got {}",
                    term.display(c).unwrap()
                )
            });
            let scaled = coeff_rat.multiply(&factorial_rational(n, c), c).unwrap();
            assert_eq!(
                &scaled, expected_bn,
                "n! * c_{n} disagreed with Bernoulli oracle B_{n}"
            );
        }
    }

    assert_eq!(c.retained(), Storage::ZERO);
}

#[test]
fn hidden_zero_leading_coefficient_division_and_composition_order_negatives() {
    let wide = Limits::new()
        .with_max_work(50_000_000)
        .with_max_nodes(500_000)
        .with_max_storage_bytes(64 << 20);
    let c = &mut context(wide);
    let empty = Assumptions::new();

    // (a) Hidden-zero leading coefficients: must never divide by an unproved leading term.
    let hidden_zero_cases: &[(&str, &str)] = &[
        ("1 / ((sin(1)^2 + cos(1)^2 - 1) + x)", "0"),
        ("1 / ((exp(log(2)) - 2) + x)", "0"),
        ("1 / (sin(1) + x)", "0"),
        ("tan(x)", "1"),
    ];
    for &(expr_src, center_src) in hidden_zero_cases {
        let s = expand_series(expr_src, empty.clone(), "x", center_src, 4, c);
        assert_series_unevaluated(&s, "x", center_src, 4, c);
    }

    // (b) Order propagation through division with valuation-3 and simple poles.
    let s_div3 = expand_series("1 / (x - sin(x))", empty.clone(), "x", "0", 4, c);
    assert_series_coeffs(
        &s_div3,
        &[(-3, "6"), (-1, "3/10"), (1, "11/1400"), (3, "17/126000")],
        c,
    );

    let s_exp_sin_div = expand_series("exp(sin(x)) / (x * cos(x))", empty.clone(), "x", "0", 5, c);
    assert_series_coeffs(
        &s_exp_sin_div,
        &[
            (-1, "1"),
            (0, "1"),
            (1, "1"),
            (2, "1/2"),
            (3, "1/3"),
            (4, "17/120"),
        ],
        c,
    );

    // Tight `max_exponent` prevents precision lifting from reaching `order = 4` on
    // `1 / (x - sin(x))` (valuation 3 loses `2 * 3 = 6` orders during inversion,
    // so `max_exponent = 6` and `9` must fail with `ResourceLimit(Exponent)` rather
    // than silently truncating, while `max_exponent = 10` succeeds).
    let fv_div3 = parse_fv("1 / (x - sin(x))", empty.clone(), c);
    let zero = parse("0", c).unwrap();
    for cap in [6_u64, 9_u64] {
        let mut tight = context(Limits::new().with_max_exponent(cap));
        let err = fv_div3.series("x", &zero, 4, &mut tight).unwrap_err();
        assert_limit(&err, LimitField::Exponent);
        assert_eq!(tight.retained(), Storage::ZERO);
    }
    let mut exact_cap = context(Limits::new().with_max_exponent(10));
    let s_div3_exact = fv_div3.series("x", &zero, 4, &mut exact_cap).unwrap();
    assert_series_coeffs(
        &s_div3_exact,
        &[(-3, "6"), (-1, "3/10"), (1, "11/1400"), (3, "17/126000")],
        c,
    );

    // (c) Order propagation through high-valuation and pole-cancelling composition.
    let s_comp_exp = expand_series("exp(x^2 + sin(x) - x)", empty.clone(), "x", "0", 7, c);
    assert_series_coeffs(
        &s_comp_exp,
        &[
            (0, "1"),
            (2, "1"),
            (3, "-1/6"),
            (4, "1/2"),
            (5, "-19/120"),
            (6, "13/72"),
        ],
        c,
    );

    let s_comp_log = expand_series("log(1 + (x - sin(x)))", empty.clone(), "x", "0", 10, c);
    assert_series_coeffs(
        &s_comp_log,
        &[
            (3, "1/6"),
            (5, "-1/120"),
            (6, "-1/72"),
            (7, "1/5040"),
            (8, "1/720"),
            (9, "559/362880"),
        ],
        c,
    );

    let s_comp_sin = expand_series("sin(tan(x) - x)", empty.clone(), "x", "0", 10, c);
    assert_series_coeffs(
        &s_comp_sin,
        &[(3, "1/3"), (5, "2/15"), (7, "17/315"), (9, "89/5670")],
        c,
    );

    // Composition whose inner argument requires division precision lifting:
    // `(x - sin(x)) / x^2 = x/6 - x^3/120 + ...`; `max_exponent = 6` cannot reach
    // order 5 and must fail cleanly with `ResourceLimit(Exponent)`, while `7` succeeds.
    let fv_comp_div = parse_fv("exp((x - sin(x)) / x^2)", empty.clone(), c);
    let mut tight_comp = context(Limits::new().with_max_exponent(6));
    let err_comp = fv_comp_div
        .series("x", &zero, 5, &mut tight_comp)
        .unwrap_err();
    assert_limit(&err_comp, LimitField::Exponent);
    assert_eq!(tight_comp.retained(), Storage::ZERO);

    let mut exact_comp = context(Limits::new().with_max_exponent(7));
    let s_comp_div = fv_comp_div.series("x", &zero, 5, &mut exact_comp).unwrap();
    assert_series_coeffs(
        &s_comp_div,
        &[
            (0, "1"),
            (1, "1/6"),
            (2, "1/72"),
            (3, "-49/6480"),
            (4, "-211/155520"),
        ],
        c,
    );

    // Composing with a negative-valuation series produces an essential singularity -> unevaluated.
    let s_ess = expand_series("exp(1 / sin(x))", empty, "x", "0", 4, c);
    assert_series_unevaluated(&s_ess, "x", "0", 4, c);

    assert_eq!(c.retained(), Storage::ZERO);
}

#[test]
fn series_rejects_bad_variable_free_symbol_center_bad_order_and_keeps_no_auto_refine() {
    let c = &mut default_context();
    let empty = Assumptions::new();
    let x_real = parse_scope("x: real", c).unwrap();
    let x_pos = parse_scope("x: positive", c).unwrap();
    let x_zero = parse_scope("x: zero", c).unwrap();
    let a_pos = parse_scope("a: positive", c).unwrap();

    let fv_sin = parse_fv("sin(x)", empty.clone(), c);
    let zero = parse("0", c).unwrap();

    // 1. Malformed variable names -> `Fault(Syntax)`.
    for bad_var in ["", "1x", "x-1"] {
        let err = fv_sin.series(bad_var, &zero, 4, c).unwrap_err();
        assert_fault(&err, FaultKind::Syntax);
    }

    // 2. Reserved variable names -> `Fault(Unsupported)`.
    for reserved in ["pi", "i", "undefined"] {
        let err = fv_sin.series(reserved, &zero, 4, c).unwrap_err();
        assert_fault(&err, FaultKind::Unsupported);
    }

    // 3. Condition center -> `Fault(Syntax)`.
    for cond_src in ["x > 0", "true"] {
        let cond = parse_condition(cond_src, c).unwrap();
        let err = fv_sin.series("x", &cond, 4, c).unwrap_err();
        assert_fault(&err, FaultKind::Syntax);
    }

    // 4. Center containing any free symbol -> `Fault(UnknownSymbol)`.
    for sym_center in ["y", "1 + y", "sin(a)", "x"] {
        let center = parse(sym_center, c).unwrap();
        let err = fv_sin.series("x", &center, 4, c).unwrap_err();
        assert_fault(&err, FaultKind::UnknownSymbol);
    }

    // Bound symbol inside formal `substitute` is not a free symbol; expansion returns unevaluated.
    let formal_center = parse("substitute(y, y = 1)", c).unwrap();
    let s_formal_center = fv_sin.series("x", &formal_center, 3, c).unwrap();
    assert!(!s_formal_center.is_evaluated());
    assert!(s_formal_center.coefficients().is_none());

    // 5. Order exceeding `limits.max_exponent` or machine power bound -> `ResourceLimit(Exponent)`.
    let mut small_exp = context(Limits::new().with_max_exponent(3));
    let err_ord = fv_sin.series("x", &zero, 4, &mut small_exp).unwrap_err();
    assert_limit(&err_ord, LimitField::Exponent);
    assert_eq!(small_exp.retained(), Storage::ZERO);

    let mut huge_exp = context(Limits::new().with_max_exponent(u64::MAX));
    let err_huge = fv_sin
        .series("x", &zero, u64::MAX, &mut huge_exp)
        .unwrap_err();
    assert_limit(&err_huge, LimitField::Exponent);
    assert_eq!(huge_exp.retained(), Storage::ZERO);

    // 6. Contradictory domain condition refuted under scope -> `Fault(OutsideDomain)`.
    let fv_log_zero = parse_fv("log(x)", x_zero, c);
    let err_dom = fv_log_zero.series("x", &zero, 3, c).unwrap_err();
    assert_fault(&err_dom, FaultKind::OutsideDomain);

    // 7. No automatic refinement: value-rewriting rules of `FunctionValue::refine` never run.
    let s_log_exp = expand_series("log(exp(x))", x_real, "x", "1", 3, c);
    assert_series_coeffs(&s_log_exp, &[(0, "log(exp(1))"), (1, "1")], c);
    let one_term = parse("1", c).unwrap();
    assert!(
        !s_log_exp.coefficients().unwrap()[0]
            .1
            .equals(&one_term, c)
            .unwrap(),
        "log(exp(1)) must not be auto-refined to 1"
    );

    let s_exp_log_1 = expand_series("exp(log(x))", empty.clone(), "x", "1", 3, c);
    assert_series_coeffs(&s_exp_log_1, &[(0, "1"), (1, "1")], c);
    assert_cond_eq(s_exp_log_1.condition(), "x != 0", c);

    let s_exp_log_2 = expand_series("exp(log(x))", x_pos, "x", "2", 3, c);
    assert_series_coeffs(
        &s_exp_log_2,
        &[(0, "exp(log(2))"), (1, "1/2*exp(log(2))")],
        c,
    );

    let s_ratio = expand_series("x / x", empty.clone(), "x", "0", 3, c);
    assert_series_coeffs(&s_ratio, &[(0, "1")], c);
    assert_cond_eq(s_ratio.condition(), "x != 0", c);

    let s_sqrt_sq = expand_series("sqrt(a^2)", a_pos, "x", "0", 2, c);
    assert_series_coeffs(&s_sqrt_sq, &[(0, "sqrt(a^2)")], c);

    let s_period = expand_series("sin(2*pi + a)", empty, "x", "0", 2, c);
    assert_series_coeffs(&s_period, &[(0, "sin(2*pi + a)")], c);

    assert_eq!(c.retained(), Storage::ZERO);
}

#[test]
fn all_eleven_registered_functions_taylor_series_at_regular_points() {
    let c = &mut default_context();
    let empty = Assumptions::new();
    let x_real = parse_scope("x: real", c).unwrap();

    type TaylorCase<'a> = (&'a Assumptions, &'a str, &'a str, u64, &'a [(i64, &'a str)]);
    let cases: &[TaylorCase<'_>] = &[
        // 1. exp
        (
            &empty,
            "exp(x)",
            "0",
            5,
            &[(0, "1"), (1, "1"), (2, "1/2"), (3, "1/6"), (4, "1/24")],
        ),
        (
            &empty,
            "exp(x)",
            "1",
            4,
            &[
                (0, "exp(1)"),
                (1, "exp(1)"),
                (2, "1/2*exp(1)"),
                (3, "1/6*exp(1)"),
            ],
        ),
        // 2. log (positive real and off-cut non-real)
        (
            &empty,
            "log(1 + x)",
            "0",
            5,
            &[(1, "1"), (2, "-1/2"), (3, "1/3"), (4, "-1/4")],
        ),
        (
            &empty,
            "log(x)",
            "1",
            5,
            &[(1, "1"), (2, "-1/2"), (3, "1/3"), (4, "-1/4")],
        ),
        (
            &empty,
            "log(i + x)",
            "0",
            4,
            &[(0, "log(i)"), (1, "-i"), (2, "1/2"), (3, "1/3*i")],
        ),
        // 3. sin
        (
            &empty,
            "sin(x)",
            "0",
            6,
            &[(1, "1"), (3, "-1/6"), (5, "1/120")],
        ),
        (
            &empty,
            "sin(x)",
            "1",
            4,
            &[
                (0, "sin(1)"),
                (1, "cos(1)"),
                (2, "-1/2*sin(1)"),
                (3, "-1/6*cos(1)"),
            ],
        ),
        // 4. cos
        (
            &empty,
            "cos(x)",
            "0",
            6,
            &[(0, "1"), (2, "-1/2"), (4, "1/24")],
        ),
        (&empty, "cos(x)", "pi/2", 4, &[(1, "-1"), (3, "1/6")]),
        // 5. tan
        (
            &empty,
            "tan(x)",
            "0",
            6,
            &[(1, "1"), (3, "1/3"), (5, "2/15")],
        ),
        (
            &empty,
            "tan(x + pi)",
            "0",
            6,
            &[(1, "1"), (3, "1/3"), (5, "2/15")],
        ),
        // 6. asin (real path)
        (
            &x_real,
            "asin(x)",
            "0",
            6,
            &[(1, "1"), (3, "1/6"), (5, "3/40")],
        ),
        (
            &x_real,
            "asin(x)",
            "1/2",
            3,
            &[
                (0, "asin(1/2)"),
                (1, "sqrt(3/4)^(-1)"),
                (2, "1/3*sqrt(3/4)^(-1)"),
            ],
        ),
        // 7. acos (real path)
        (
            &x_real,
            "acos(x)",
            "0",
            6,
            &[(0, "1/2*pi"), (1, "-1"), (3, "-1/6"), (5, "-3/40")],
        ),
        (
            &x_real,
            "acos(x)",
            "1/2",
            3,
            &[
                (0, "acos(1/2)"),
                (1, "-sqrt(3/4)^(-1)"),
                (2, "-1/3*sqrt(3/4)^(-1)"),
            ],
        ),
        // 8. atan (real path)
        (
            &x_real,
            "atan(x)",
            "0",
            6,
            &[(1, "1"), (3, "-1/3"), (5, "1/5")],
        ),
        (
            &x_real,
            "atan(x)",
            "1",
            4,
            &[(0, "1/4*pi"), (1, "1/2"), (2, "-1/4"), (3, "1/12")],
        ),
        // 9. sqrt (anchored cleanly at exact root value)
        (
            &empty,
            "sqrt(1 + x)",
            "0",
            5,
            &[
                (0, "1"),
                (1, "1/2"),
                (2, "-1/8"),
                (3, "1/16"),
                (4, "-5/128"),
            ],
        ),
        (
            &empty,
            "sqrt(4 + x)",
            "0",
            4,
            &[(0, "2"), (1, "1/4"), (2, "-1/64"), (3, "1/512")],
        ),
        // 10. rootn (degree >= 2 off cut, and degree 1 with no cut)
        (
            &empty,
            "rootn(1 + x, 3)",
            "0",
            4,
            &[(0, "1"), (1, "1/3"), (2, "-1/9"), (3, "5/81")],
        ),
        (
            &empty,
            "rootn(8 + x, 3)",
            "0",
            3,
            &[(0, "2"), (1, "1/12"), (2, "-1/288")],
        ),
        (&empty, "rootn(x, 1)", "0", 3, &[(1, "1")]),
        // 11. abs (real path, positive and negative regular points)
        (&x_real, "abs(x)", "1", 3, &[(0, "1"), (1, "1")]),
        (&x_real, "abs(x)", "-2", 3, &[(0, "2"), (1, "-1")]),
        // Combined inverse trigonometric sum
        (
            &x_real,
            "asin(x) + acos(x/2) + atan(x)",
            "0",
            5,
            &[(0, "1/2*pi"), (1, "3/2"), (3, "-3/16")],
        ),
    ];

    for &(scope, expr_src, center_src, order, want) in cases {
        let s = expand_series(expr_src, scope.clone(), "x", center_src, order, c);
        assert_series_coeffs(&s, want, c);
        assert_eq!(s.order(), order);
    }

    // Explicitly verify `sqrt(4 + x)` produces clean exact anchor `2` without `exp(1/2*log(4))`.
    let s_sqrt4 = expand_series("sqrt(4 + x)", empty, "x", "0", 4, c);
    let text = s_sqrt4.display(c).unwrap();
    assert!(
        !text.contains("exp(") && !text.contains("log("),
        "got {text}"
    );

    assert_eq!(c.retained(), Storage::ZERO);
}

#[test]
fn laurent_series_at_poles_of_tan_and_reciprocals() {
    let c = &mut default_context();
    let empty = Assumptions::new();

    type LaurentCase<'a> = (&'a str, &'a str, u64, &'a [(i64, &'a str)]);
    let cases: &[LaurentCase<'_>] = &[
        ("tan(x)", "pi/2", 3, &[(-1, "-1"), (1, "1/3")]),
        ("tan(x)", "pi/2", 5, &[(-1, "-1"), (1, "1/3"), (3, "1/45")]),
        ("tan(x)", "-pi/2", 3, &[(-1, "-1"), (1, "1/3")]),
        ("tan(x)", "3*pi/2", 3, &[(-1, "-1"), (1, "1/3")]),
        ("1 / sin(x)", "0", 4, &[(-1, "1"), (1, "1/6"), (3, "7/360")]),
        (
            "1 / sin(x)^2",
            "0",
            3,
            &[(-2, "1"), (0, "1/3"), (2, "1/15")],
        ),
        (
            "1 / (1 - cos(x))",
            "0",
            3,
            &[(-2, "2"), (0, "1/6"), (2, "1/120")],
        ),
    ];

    for &(expr_src, center_src, order, want) in cases {
        let s = expand_series(expr_src, empty.clone(), "x", center_src, order, c);
        assert_series_coeffs(&s, want, c);
        assert_eq!(s.order(), order);
    }

    assert_eq!(c.retained(), Storage::ZERO);
}

#[test]
fn log_and_sqrt_at_zero_and_branch_cuts_stay_unevaluated_not_laurent() {
    let c = &mut default_context();
    let empty = Assumptions::new();
    let x_real = parse_scope("x: real", c).unwrap();

    let unevaluated_cases: &[(&Assumptions, &str, &str)] = &[
        // Branch points at 0 must stay unevaluated (both complex and real scopes), never Laurent.
        (&empty, "log(x)", "0"),
        (&x_real, "log(x)", "0"),
        (&empty, "sqrt(x)", "0"),
        (&x_real, "sqrt(x)", "0"),
        (&empty, "rootn(x, 3)", "0"),
        (&x_real, "rootn(x, 3)", "0"),
        // Principal negative-real branch cut points and endpoint branch points.
        (&empty, "log(-1 + x)", "0"),
        (&x_real, "log(-1 + x)", "0"),
        (&empty, "sqrt(-1 + x)", "0"),
        (&x_real, "sqrt(-1 + x)", "0"),
        (&empty, "rootn(-1 + x, 3)", "0"),
        (&empty, "sqrt(1 - x^2)", "1"),
        (&x_real, "sqrt(1 - x^2)", "1"),
        // Inverse-trig endpoints `1` and `-1` under real scope.
        (&x_real, "asin(x)", "1"),
        (&x_real, "asin(x)", "-1"),
        (&x_real, "acos(x)", "1"),
        (&x_real, "acos(x)", "-1"),
        // Modulus cusp at 0 under real scope.
        (&x_real, "abs(x)", "0"),
        // Real-only functions off the real path (empty scope or non-real operand).
        (&empty, "asin(x)", "0"),
        (&empty, "acos(x)", "0"),
        (&empty, "atan(x)", "0"),
        (&empty, "abs(x)", "1"),
        (&empty, "abs(x)", "-2"),
        (&x_real, "asin(i * x)", "0"),
        // Essential singularities from negative operand valuation.
        (&empty, "exp(1 / x)", "0"),
        (&empty, "sin(1 / x)", "0"),
        (&empty, "cos(1 / x)", "0"),
        (&empty, "tan(1 / x)", "0"),
        // Non-literal and variable-dependent root degrees.
        (&empty, "rootn(1 + x, n)", "0"),
        (&empty, "rootn(1 + x, x)", "2"),
        // Formal nodes (`piecewise`, `derivative`, `substitute`).
        (&x_real, "piecewise(x > 0, x, -x)", "0"),
        (&x_real, "piecewise(x > 0, x, -x)", "1"),
        (&empty, "derivative(sin(x), x, 1)", "0"),
        (&empty, "substitute(x, x = 1)", "0"),
        (&empty, "substitute(x + y, y = 1)", "0"),
    ];

    for &(scope, expr_src, center_src) in unevaluated_cases {
        let s = expand_series(expr_src, scope.clone(), "x", center_src, 4, c);
        assert_series_unevaluated(&s, "x", center_src, 4, c);
    }

    // Branch points at 0 must also stay unevaluated at order == 0 (never empty Taylor O(x^0)).
    for expr_src in ["log(x)", "sqrt(x)", "rootn(x, 3)"] {
        let s0 = expand_series(expr_src, empty.clone(), "x", "0", 0, c);
        assert_series_unevaluated(&s0, "x", "0", 0, c);
    }

    // Raw negative-exponent witnesses constructed via `FunctionValue::new` must retain their
    // nonzero base conditions, and the domain of a call kept as a whole, in
    // `SeriesExpansion::condition()`.
    let zero_center = parse("0", c).unwrap();
    let truth_true = Term::truth(true, c).unwrap();
    for (raw_src, expected_cond) in [
        ("0 * x^(-1)", "x != 0"),
        ("0 * y^(-1)", "y != 0"),
        (
            "0 * substitute(t^(-1), t = y)",
            "defined(substitute(t^(-1), t = y))",
        ),
    ] {
        let raw_term = parse(raw_src, c).unwrap();
        let raw_fv = FunctionValue::new(raw_term, truth_true.clone(), empty.clone(), c).unwrap();
        let s = raw_fv.series("x", &zero_center, 3, c).unwrap();
        assert!(s.is_evaluated());
        assert!(s.coefficients().unwrap().is_empty());
        assert_eq!(s.condition().display(c).unwrap(), expected_cond);
    }

    assert_eq!(c.retained(), Storage::ZERO);
}

// ---------------------------------------------------------------------------
// Simultaneous substitution (`substitute_term` and `FunctionValue::substitute`)

#[test]
fn simultaneous_substitution_swaps_replaces_once_and_respects_formal_nodes() {
    let mut c = default_context();

    // 1. Simultaneous swap: x - y with x = y, y = x -> -x + y.
    let swap_in = parse("x - y", &mut c).unwrap();
    let swap_out = substitute_term(
        &swap_in,
        &[
            (String::from("x"), parse("y", &mut c).unwrap()),
            (String::from("y"), parse("x", &mut c).unwrap()),
        ],
        &mut c,
    )
    .unwrap();
    assert_eq!(swap_out.display(&mut c).unwrap(), "-x + y");

    // 2. Non-recursive single-pass replacement: x with x = x + 1 -> x + 1.
    let once_in = parse("x", &mut c).unwrap();
    let once_out = substitute_term(
        &once_in,
        &[(String::from("x"), parse("x + 1", &mut c).unwrap())],
        &mut c,
    )
    .unwrap();
    assert_eq!(once_out.display(&mut c).unwrap(), "1 + x");

    // 3. Multi-symbol simultaneous substitution: x^2 + y*z with x = y + 1, y = x, z = 2.
    let multi_in = parse("x^2 + y*z", &mut c).unwrap();
    let multi_out = substitute_term(
        &multi_in,
        &[
            (String::from("x"), parse("y + 1", &mut c).unwrap()),
            (String::from("y"), parse("x", &mut c).unwrap()),
            (String::from("z"), parse("2", &mut c).unwrap()),
        ],
        &mut c,
    )
    .unwrap();
    let multi_want = parse("2*x + (1 + y)^2", &mut c).unwrap();
    assert!(multi_out.equals(&multi_want, &mut c).unwrap());

    // 4. Empty bindings leave the term unchanged.
    let noop = substitute_term(&swap_in, &[], &mut c).unwrap();
    assert!(noop.equals(&swap_in, &mut c).unwrap());

    // 5. Formal `substitute` bound-variable shadowing & outer RHS replacement.
    let empty = Assumptions::new();
    let neg8 = parse_fv("-8", empty.clone(), &mut c);
    let shadowed_1 = parse_fv("substitute(rootn(x, 3), x = 8)", empty.clone(), &mut c);
    let out_s1 = shadowed_1
        .substitute(&[(String::from("x"), neg8.clone())], &mut c)
        .unwrap();
    assert_eq!(
        out_s1.display(&mut c).unwrap(),
        "substitute(rootn(x, 3), x = 8)"
    );
    assert_eq!(
        out_s1.condition().display(&mut c).unwrap(),
        "defined(substitute(rootn(x, 3), x = 8))"
    );

    let shadowed_2 = parse_fv("substitute(rootn(x, 2), x = y)", empty.clone(), &mut c);
    let out_s2 = shadowed_2
        .substitute(&[(String::from("x"), neg8.clone())], &mut c)
        .unwrap();
    assert_eq!(
        out_s2.display(&mut c).unwrap(),
        "substitute(sqrt(x), x = y)"
    );
    let nine = parse_fv("9", empty.clone(), &mut c);
    let out_s2_rhs = shadowed_2
        .substitute(&[(String::from("y"), nine)], &mut c)
        .unwrap();
    assert_eq!(
        out_s2_rhs.display(&mut c).unwrap(),
        "substitute(sqrt(x), x = 9)"
    );

    // 6. Formal `substitute` capture avoidance: substituting z = x + 1 into
    //    `substitute(x + z, x = 8)` wraps outside rather than capturing `x`.
    let cap_sub = parse("substitute(x + z, x = 8)", &mut c).unwrap();
    let cap_sub_out = substitute_term(
        &cap_sub,
        &[(String::from("z"), parse("x + 1", &mut c).unwrap())],
        &mut c,
    )
    .unwrap();
    assert_eq!(
        cap_sub_out.display(&mut c).unwrap(),
        "substitute(substitute(x + z, x = 8), z = 1 + x)"
    );

    // 7. Formal `derivative` wrapping vs safe parameter push vs capture avoidance.
    let deriv_fv = parse_fv("derivative(rootn(x, 3), x, 2)", empty.clone(), &mut c);
    let out_deriv = deriv_fv
        .substitute(&[(String::from("x"), neg8.clone())], &mut c)
        .unwrap();
    assert_eq!(
        out_deriv.display(&mut c).unwrap(),
        "substitute(derivative(rootn(x, 3), x, 2), x = -8)"
    );
    assert_eq!(
        out_deriv.condition().display(&mut c).unwrap(),
        "defined(substitute(derivative(rootn(x, 3), x, 2), x = -8))"
    );

    let param_deriv = parse("derivative(y * x^2, x, 1)", &mut c).unwrap();
    let pushed = substitute_term(
        &param_deriv,
        &[(String::from("y"), parse("3", &mut c).unwrap())],
        &mut c,
    )
    .unwrap();
    assert_eq!(pushed.display(&mut c).unwrap(), "derivative(3*x^2, x, 1)");
    let cap_deriv = substitute_term(
        &param_deriv,
        &[(String::from("y"), parse("x + 1", &mut c).unwrap())],
        &mut c,
    )
    .unwrap();
    assert_eq!(
        cap_deriv.display(&mut c).unwrap(),
        "substitute(derivative(x^2*y, x, 1), y = 1 + x)"
    );

    // 8. Combined formal `substitute` + `derivative` keeps canonical Sum order
    //    and both `defined(...)` conjuncts.
    let combined_fv = parse_fv(
        "substitute(rootn(x, 3), x = 8) + derivative(rootn(x, 3), x, 2)",
        empty,
        &mut c,
    );
    let out_comb = combined_fv
        .substitute(&[(String::from("x"), neg8)], &mut c)
        .unwrap();
    assert_eq!(
        out_comb.display(&mut c).unwrap(),
        "substitute(derivative(rootn(x, 3), x, 2), x = -8) + substitute(rootn(x, 3), x = 8)"
    );
    assert_eq!(
        out_comb.condition().display(&mut c).unwrap(),
        "and(defined(substitute(derivative(rootn(x, 3), x, 2), x = -8)), defined(substitute(rootn(x, 3), x = 8)))"
    );

    // 9. Simultaneous substitution on formal `derivative` and `substitute`
    //    never partially pushes bindings when an outer wrapper is needed,
    //    preventing capture and sequential double substitution.
    let deriv_sum = parse("derivative(x*y + x*z, x, 1)", &mut c).unwrap();
    let out_d1 = substitute_term(
        &deriv_sum,
        &[
            (String::from("y"), parse("z", &mut c).unwrap()),
            (String::from("z"), parse("x", &mut c).unwrap()),
        ],
        &mut c,
    )
    .unwrap();
    assert_eq!(
        out_d1.display(&mut c).unwrap(),
        "substitute(derivative(x*y + x*z, x, 1), y = z, z = x)"
    );

    let deriv_var = parse("derivative(y*rootn(x, 3), x, 1)", &mut c).unwrap();
    let out_d2 = substitute_term(
        &deriv_var,
        &[
            (String::from("x"), parse("2", &mut c).unwrap()),
            (String::from("y"), parse("x", &mut c).unwrap()),
        ],
        &mut c,
    )
    .unwrap();
    assert_eq!(
        out_d2.display(&mut c).unwrap(),
        "substitute(derivative(y*rootn(x, 3), x, 1), x = 2, y = x)"
    );

    let out_d3 = substitute_term(
        &deriv_var,
        &[
            (String::from("x"), parse("2", &mut c).unwrap()),
            (String::from("y"), parse("z", &mut c).unwrap()),
        ],
        &mut c,
    )
    .unwrap();
    assert_eq!(
        out_d3.display(&mut c).unwrap(),
        "substitute(derivative(y*rootn(x, 3), x, 1), x = 2, y = z)"
    );

    let sub_sum = parse("substitute(x + y + z, x = 8)", &mut c).unwrap();
    let out_s1 = substitute_term(
        &sub_sum,
        &[
            (String::from("y"), parse("z", &mut c).unwrap()),
            (String::from("z"), parse("x", &mut c).unwrap()),
        ],
        &mut c,
    )
    .unwrap();
    assert_eq!(
        out_s1.display(&mut c).unwrap(),
        "substitute(substitute(x + y + z, x = 8), y = z, z = x)"
    );

    let sub_rhs = parse("substitute(x + y, x = z)", &mut c).unwrap();
    let out_s2 = substitute_term(
        &sub_rhs,
        &[
            (String::from("y"), parse("x", &mut c).unwrap()),
            (String::from("z"), parse("y", &mut c).unwrap()),
        ],
        &mut c,
    )
    .unwrap();
    assert_eq!(
        out_s2.display(&mut c).unwrap(),
        "substitute(substitute(x + y, x = z), y = x, z = y)"
    );

    let sub_rhs_fv = parse_fv("substitute(x + y, x = z)", Assumptions::new(), &mut c);
    let out_s2_fv = sub_rhs_fv
        .substitute(
            &[
                (String::from("y"), parse_fv("x", Assumptions::new(), &mut c)),
                (
                    String::from("z"),
                    parse_fv("log(y)", Assumptions::new(), &mut c),
                ),
            ],
            &mut c,
        )
        .unwrap();
    assert_eq!(
        out_s2_fv.display(&mut c).unwrap(),
        "substitute(substitute(x + y, x = z), y = x, z = log(y))"
    );
    assert_eq!(
        out_s2_fv.condition().display(&mut c).unwrap(),
        "and(y != 0, defined(substitute(substitute(x + y, x = z), y = x, z = log(y))))"
    );
    assert_eq!(c.retained(), Storage::ZERO);
}

// A scope that is read with `&` and `!` holds a function value to its facts.
#[test]
fn a_scope_read_with_negations_holds_for_a_function_value() {
    let c = &mut default_context();
    let scope = parse_scope("x: positive&!integer", c).unwrap();
    let value = parse_fv("x + 1", scope, c);
    let replaced = |source: &str, c: &mut Context| {
        let replacement = parse_fv(source, Assumptions::new(), c);
        value.substitute(&[(String::from("x"), replacement)], c)
    };
    let inside = replaced("3/2", c).unwrap();
    assert_eq!(inside.display(c).unwrap(), "5/2");
    for source in ["3", "-3/2"] {
        let error = replaced(source, c).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
    }
    let open = replaced("w", c).unwrap();
    assert_cond_eq(
        open.condition(),
        "and(is_positive(w), not(is_integer(w)))",
        c,
    );
}

#[test]
fn replaced_symbol_facts_convert_to_conditions_and_reject_invalid_bindings_and_conflicts() {
    let mut c = default_context();
    let empty = Assumptions::new();

    // 1. Positive fact-to-condition conversion (two symbols: x positive, y nonzero).
    let scope_xy = empty
        .with("x", Property::Positive, true, &mut c)
        .unwrap()
        .with("y", Property::Nonzero, true, &mut c)
        .unwrap();
    let fv_xy = parse_fv("sqrt(x^2) + log(y)", scope_xy, &mut c);
    let repl_a1 = parse_fv("a + 1", empty.clone(), &mut c);
    let repl_b = parse_fv("b", empty.clone(), &mut c);
    let out_xy = fv_xy
        .substitute(
            &[(String::from("x"), repl_a1), (String::from("y"), repl_b)],
            &mut c,
        )
        .unwrap();
    assert_eq!(out_xy.display(&mut c).unwrap(), "log(b) + sqrt((1 + a)^2)");
    assert_eq!(
        out_xy.condition().display(&mut c).unwrap(),
        "and(b != 0, is_nonzero(b), is_positive(1 + a))"
    );
    assert!(out_xy.assumptions().is_empty());

    // 2. Partial replacement retains untouched symbol in scope and discharges
    //    retained symbol's condition under remaining scope.
    let scope_ry = empty
        .with("x", Property::Real, true, &mut c)
        .unwrap()
        .with("y", Property::Positive, true, &mut c)
        .unwrap();
    let fv_ry = parse_fv("sin(x) + log(y)", scope_ry, &mut c);
    let repl_z = parse_fv("z", empty.clone(), &mut c);
    let out_ry = fv_ry
        .substitute(&[(String::from("x"), repl_z)], &mut c)
        .unwrap();
    assert_eq!(out_ry.display(&mut c).unwrap(), "log(y) + sin(z)");
    assert_eq!(out_ry.condition().display(&mut c).unwrap(), "is_real(z)");
    assert!(!out_ry.assumptions().contains_symbol("x"));
    assert!(out_ry.assumptions().contains_symbol("y"));

    // 3. Numeric satisfaction & refutation of converted facts (`OutsideDomain`).
    let pos_x = empty.with("x", Property::Positive, true, &mut c).unwrap();
    let fv_sq = parse_fv("sqrt(x^2)", pos_x, &mut c);
    let three = parse_fv("3", empty.clone(), &mut c);
    let out_3 = fv_sq
        .substitute(&[(String::from("x"), three)], &mut c)
        .unwrap();
    assert_eq!(out_3.display(&mut c).unwrap(), "3");
    assert_eq!(out_3.condition().display(&mut c).unwrap(), "true");
    let neg3 = parse_fv("-3", empty.clone(), &mut c);
    let err_neg3 = fv_sq
        .substitute(&[(String::from("x"), neg3)], &mut c)
        .unwrap_err();
    assert_eq!(err_neg3.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));

    // 4. Negated fact-to-condition (`not(is_integer(v))`) passes on 3/2,
    //    refutes on 3, and preserves `not(is_integer(w))` symbolically.
    let non_int = empty.with("x", Property::Integer, false, &mut c).unwrap();
    let fv_ni = parse_fv("x + 1", non_int, &mut c);
    let three_halves = parse_fv("3/2", empty.clone(), &mut c);
    let ok_ni = fv_ni
        .substitute(&[(String::from("x"), three_halves)], &mut c)
        .unwrap();
    assert_eq!(ok_ni.display(&mut c).unwrap(), "5/2");
    assert_eq!(ok_ni.condition().display(&mut c).unwrap(), "true");
    let int_three = parse_fv("3", empty.clone(), &mut c);
    let err_ni = fv_ni
        .substitute(&[(String::from("x"), int_three)], &mut c)
        .unwrap_err();
    assert_eq!(err_ni.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
    let sym_w = parse_fv("w", empty.clone(), &mut c);
    let sym_ni = fv_ni
        .substitute(&[(String::from("x"), sym_w)], &mut c)
        .unwrap();
    assert_eq!(
        sym_ni.condition().display(&mut c).unwrap(),
        "not(is_integer(w))"
    );

    // 5. Replacement scope merge & `ContradictoryAssumptions` on conflict.
    let y_pos = empty.with("y", Property::Positive, true, &mut c).unwrap();
    let y_neg = empty.with("y", Property::Negative, true, &mut c).unwrap();
    let fv_base = parse_fv("x + y", y_pos, &mut c);
    let repl_conflict = parse_fv("y + 1", y_neg, &mut c);
    let err_conflict = fv_base
        .substitute(&[(String::from("x"), repl_conflict)], &mut c)
        .unwrap_err();
    assert_eq!(
        err_conflict.kind(),
        ErrorKind::Fault(FaultKind::ContradictoryAssumptions)
    );

    // 6. Pole in `FunctionValue::substitute` reports `OutsideDomain`, whereas
    //    bare `substitute_term` reports strict `DivisionByZero`.
    let recip_fv = parse_fv("1/x", empty.clone(), &mut c);
    let zero_fv = parse_fv("0", empty.clone(), &mut c);
    let err_pole_fv = recip_fv
        .substitute(&[(String::from("x"), zero_fv.clone())], &mut c)
        .unwrap_err();
    assert_eq!(
        err_pole_fv.kind(),
        ErrorKind::Fault(FaultKind::OutsideDomain)
    );
    let recip_term = parse("1/x", &mut c).unwrap();
    let zero_term = parse("0", &mut c).unwrap();
    let err_pole_term = substitute_term(
        &recip_term,
        &[(String::from("x"), zero_term.clone())],
        &mut c,
    )
    .unwrap_err();
    assert_eq!(
        err_pole_term.kind(),
        ErrorKind::Fault(FaultKind::DivisionByZero)
    );

    // 7. Lazy `piecewise` skips a dead-branch pole.
    let pw = parse_fv("piecewise(x != 0, 1/x, 0)", empty.clone(), &mut c);
    let pw_zero = pw
        .substitute(&[(String::from("x"), zero_fv.clone())], &mut c)
        .unwrap();
    assert_eq!(pw_zero.display(&mut c).unwrap(), "0");
    assert_eq!(pw_zero.condition().display(&mut c).unwrap(), "true");

    // 8. `InvalidBinding` negatives (empty, malformed, reserved, duplicate)
    //    and condition-class `Syntax` rejection.
    let x_term = parse("x", &mut c).unwrap();
    let one_term = parse("1", &mut c).unwrap();
    let x_fv = parse_fv("x", empty.clone(), &mut c);
    let one_fv = parse_fv("1", empty.clone(), &mut c);
    for bad_name in ["", "2x", "x+1", "pi", "i", "undefined"] {
        let e1 = substitute_term(
            &x_term,
            &[(String::from(bad_name), one_term.clone())],
            &mut c,
        )
        .unwrap_err();
        assert_eq!(
            e1.kind(),
            ErrorKind::Fault(FaultKind::InvalidBinding),
            "substitute_term bad_name={bad_name}"
        );
        let e2 = x_fv
            .substitute(&[(String::from(bad_name), one_fv.clone())], &mut c)
            .unwrap_err();
        assert_eq!(
            e2.kind(),
            ErrorKind::Fault(FaultKind::InvalidBinding),
            "FunctionValue::substitute bad_name={bad_name}"
        );
    }
    let dup1 = substitute_term(
        &x_term,
        &[
            (String::from("x"), one_term.clone()),
            (String::from("x"), zero_term),
        ],
        &mut c,
    )
    .unwrap_err();
    assert_eq!(dup1.kind(), ErrorKind::Fault(FaultKind::InvalidBinding));
    let dup2 = x_fv
        .substitute(
            &[(String::from("x"), one_fv), (String::from("x"), zero_fv)],
            &mut c,
        )
        .unwrap_err();
    assert_eq!(dup2.kind(), ErrorKind::Fault(FaultKind::InvalidBinding));

    let cond = parse_condition("x > 0", &mut c).unwrap();
    let err_cond_target = substitute_term(&cond, &[], &mut c).unwrap_err();
    assert_eq!(err_cond_target.kind(), ErrorKind::Fault(FaultKind::Syntax));
    let err_cond_val = substitute_term(&x_term, &[(String::from("x"), cond)], &mut c).unwrap_err();
    assert_eq!(err_cond_val.kind(), ErrorKind::Fault(FaultKind::Syntax));
    assert_eq!(c.retained(), Storage::ZERO);
}

#[test]
fn symbolic_tsv_320_rows_match_simultaneous_substitution() {
    const HEADER: &str = "source\tx\ty\tz\texact result";
    const DATA_SHA256: &str = "93c55bb1c8b0007bfe26d2e771cc32d584d8e8853600556f18b936b579d8f405";

    let raw = include_str!("fixtures/symbolic.tsv");
    let first_nl = raw.find('\n').expect("symbolic.tsv header newline");
    assert_eq!(&raw[..first_nl], HEADER, "symbolic.tsv neutral header");
    let data_bytes = &raw.as_bytes()[first_nl + 1..];
    assert_eq!(
        sha256_hex(data_bytes),
        DATA_SHA256,
        "symbolic.tsv data rows must stay byte-identical to source"
    );

    let porting = include_str!("../PORTING.md");
    assert!(porting.contains("tests/fixtures/symbolic.tsv"));
    assert!(porting.contains(DATA_SHA256));
    let readme = include_str!("fixtures/README.md");
    assert!(readme.contains("symbolic.tsv"));
    assert!(readme.contains(DATA_SHA256));

    let mut c = default_context();
    let mut row_count = 0_usize;
    for (idx, line) in raw[first_nl + 1..].lines().enumerate() {
        let line_no = idx + 2;
        assert!(
            !line.is_empty() && !line.starts_with('#'),
            "symbolic.tsv line {line_no}: empty or comment line"
        );
        let cols: Vec<&str> = line.split('\t').collect();
        assert_eq!(
            cols.len(),
            5,
            "symbolic.tsv line {line_no}: expected 5 cols"
        );
        let source = parse(cols[0], &mut c)
            .unwrap_or_else(|e| panic!("symbolic.tsv line {line_no} parse source: {e}"));
        let bindings = vec![
            (
                String::from("x"),
                parse(cols[1], &mut c)
                    .unwrap_or_else(|e| panic!("symbolic.tsv line {line_no} parse x: {e}")),
            ),
            (
                String::from("y"),
                parse(cols[2], &mut c)
                    .unwrap_or_else(|e| panic!("symbolic.tsv line {line_no} parse y: {e}")),
            ),
            (
                String::from("z"),
                parse(cols[3], &mut c)
                    .unwrap_or_else(|e| panic!("symbolic.tsv line {line_no} parse z: {e}")),
            ),
        ];
        let expected = parse(cols[4], &mut c)
            .unwrap_or_else(|e| panic!("symbolic.tsv line {line_no} parse expected: {e}"));
        let actual = substitute_term(&source, &bindings, &mut c)
            .unwrap_or_else(|e| panic!("symbolic.tsv line {line_no} substitute_term: {e}"));
        assert!(
            actual.equals(&expected, &mut c).unwrap(),
            "symbolic.tsv line {line_no}: got {}, want {}",
            actual.display(&mut c).unwrap(),
            expected.display(&mut c).unwrap()
        );
        row_count += 1;
    }
    assert_eq!(row_count, 320);
    assert_eq!(c.retained(), Storage::ZERO);
}

#[test]
fn substitution_obeys_exact_limits_cancellation_and_2_mib_stack() {
    let mut base = default_context();
    let empty = Assumptions::new();
    let scope_xy = empty
        .with("x", Property::Positive, true, &mut base)
        .unwrap()
        .with("y", Property::Nonzero, true, &mut base)
        .unwrap();
    let fv = parse_fv("sqrt(x^2) + log(y)", scope_xy, &mut base);
    let bindings = vec![
        (
            String::from("x"),
            parse_fv("a + 1", empty.clone(), &mut base),
        ),
        (String::from("y"), parse_fv("b", empty, &mut base)),
    ];

    // Measure exact work and verify exact pass vs one-below `ResourceLimit(Work)`.
    let mut measure = default_context();
    let expected = fv.substitute(&bindings, &mut measure).unwrap();
    let exact_work = measure.work_used();
    assert!(exact_work > 5);

    let mut exact_ctx = context(Limits::new().with_max_work(exact_work));
    let ok = fv.substitute(&bindings, &mut exact_ctx).unwrap();
    assert!(ok.equals(&expected, &mut base).unwrap());
    assert_eq!(exact_ctx.retained(), Storage::ZERO);

    let mut short_ctx = context(Limits::new().with_max_work(exact_work - 1));
    let err = fv.substitute(&bindings, &mut short_ctx).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        err.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::Work)
    );
    assert_eq!(short_ctx.retained(), Storage::ZERO);

    // Exhaustive `1..=K` cancellation rollback check.
    let mut k = 0_u64;
    for cancel_after in 0..=exact_work.saturating_add(5) {
        let probe = CountingProbe::after(cancel_after);
        let mut cctx = observed_context(Limits::new(), &probe);
        match fv.substitute(&bindings, &mut cctx) {
            Err(e) => {
                assert_eq!(e.kind(), ErrorKind::Cancelled);
                assert_eq!(cctx.retained(), Storage::ZERO);
                k = cancel_after + 1;
            }
            Ok(out) => {
                assert!(out.equals(&expected, &mut base).unwrap());
                assert_eq!(cctx.retained(), Storage::ZERO);
                break;
            }
        }
    }
    assert!(
        k >= 5,
        "expected multiple cancellation charge points, got k={k}"
    );

    // Deep 500-layer nested `sin(sin(...(x)...))` on a 2 MiB thread stack.
    let handle = std::thread::Builder::new()
        .name("deep-substitution-2mib".to_owned())
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            let layers = 500_usize;
            let mut ctx = context(
                Limits::new()
                    .with_max_depth(layers as u64 + 32)
                    .with_max_work(5_000_000)
                    .with_max_nodes(500_000)
                    .with_max_storage_bytes(32 * 1024 * 1024),
            );
            let mut deep = Term::symbol("x", &mut ctx).unwrap();
            for _ in 0..layers {
                deep = Term::call("sin", std::slice::from_ref(&deep), &mut ctx).unwrap();
            }
            assert!(deep.depth() >= 500);

            let repl_t = parse("y + 1", &mut ctx).unwrap();
            let sub_t = substitute_term(&deep, &[(String::from("x"), repl_t)], &mut ctx).unwrap();
            assert!(sub_t.depth() >= 500);

            let real_x = Assumptions::new()
                .with("x", Property::Real, true, &mut ctx)
                .unwrap();
            let deep_fv = FunctionValue::from_term(&deep, real_x, &mut ctx).unwrap();
            let repl_fv = FunctionValue::parse("y + 1", Assumptions::new(), &mut ctx).unwrap();
            let sub_fv = deep_fv
                .substitute(&[(String::from("x"), repl_fv)], &mut ctx)
                .unwrap();
            assert!(sub_fv.term().equals(&sub_t, &mut ctx).unwrap());
            assert_eq!(
                sub_fv.condition().display(&mut ctx).unwrap(),
                "is_real(1 + y)"
            );
            assert_eq!(ctx.retained(), Storage::ZERO);
        })
        .expect("spawn 2 MiB stack thread");
    handle.join().expect("deep substitution thread panicked");
}

// ---------------------------------------------------------------------------
// Scoped calls beside a pole and in a witness

/// The displays of the term and the condition of `value`.
fn shown(value: &FunctionValue, ctx: &mut Context) -> [String; 2] {
    [value.term(), value.condition()].map(|term| term.display(ctx).unwrap())
}

/// `f-subs` of `source` at the point `bindings`.
fn substituted(
    source: &str,
    bindings: &[(&str, &str)],
    ctx: &mut Context,
) -> Result<FunctionValue, Error> {
    let bindings: Vec<_> = bindings
        .iter()
        .map(|(name, value)| {
            let value = parse_fv(value, Assumptions::new(), ctx);
            (String::from(*name), value)
        })
        .collect();
    parse_fv(source, Assumptions::new(), ctx).substitute(&bindings, ctx)
}

/// `0/(x - 1)` beside a `piecewise` with the same pole in a branch that is not
/// selected at 1: a sum without a value there.
const POLE_BESIDE_A_BRANCH: &str = "x + 0/(x - 1) + piecewise(x > 0, 1, 1/(x - 1))";

// A pole of the whole expression stays in the condition also where a branch or
// the condition of a `piecewise` beside it holds the same pole or its witness.
#[test]
fn a_pole_beside_a_piecewise_with_the_same_pole_stays_in_the_condition() {
    let c = &mut default_context();
    let value = parse_fv(POLE_BESIDE_A_BRANCH, Assumptions::new(), c);
    assert_eq!(
        shown(&value, c),
        [
            "x + piecewise(x > 0, 1, (-1 + x)^(-1))",
            "and(-1 + x != 0, or(x > 0, not(x > 0)))",
        ]
    );
    for (source, point) in [
        (POLE_BESIDE_A_BRANCH, "1"),
        ("0/(x - 1) + piecewise(defined(1/(x - 1)), 1, 2)", "1"),
        (
            "piecewise(x > 0, 1/(x - 2), 3)*piecewise(x > 0, 0/(x - 1), 0)",
            "2",
        ),
        ("(1/(x - 1))^0*piecewise(x > 2, 1/(x - 1), 1)", "1"),
    ] {
        let error = substituted(source, &[("x", point)], c).unwrap_err();
        assert_eq!(
            error.kind(),
            ErrorKind::Fault(FaultKind::OutsideDomain),
            "{source}"
        );
    }
}

// The `t` of `substitute(1/t, t = x)` is bound, so a cancelled call leaves no
// condition on a `t` outside, and a value for that `t` changes nothing: at
// `x = 3` the difference is defined, and what is left has the value 3.
#[test]
fn a_cancelled_substitute_leaves_its_bound_name_inside() {
    let c = &mut default_context();
    let value = parse_fv("0*substitute(1/t, t = x) + x", Assumptions::new(), c);
    assert_eq!(
        shown(&value, c),
        ["x", "defined(substitute(t^(-1), t = x))"]
    );
    let difference = "piecewise(defined(substitute(1/t, t = x) - substitute(1/t, t = x)), 3, 4)";
    for (bindings, value) in [(&[][..], "x"), (&[("x", "3"), ("t", "0")], "3")] {
        let found = if bindings.is_empty() {
            parse_fv(difference, Assumptions::new(), c)
        } else {
            substituted(difference, bindings, c).unwrap()
        };
        let defined = format!("defined(0*substitute(t^(-1), t = {value}))");
        assert_eq!(
            shown(&found, c),
            [
                format!("piecewise({defined}, 3, 4)"),
                format!("or({defined}, not({defined}))"),
            ]
        );
    }
}

// At 0 the `piecewise` selects 1, so 0 times it is defined and the result has
// the value 3: the pole of the other branch does not count.
#[test]
fn a_cancelled_piecewise_is_defined_where_the_selected_branch_is() {
    let c = &mut default_context();
    let source = "piecewise(defined(0*piecewise(x == 0, 1, 1/x)), 3, 4)";
    let found = substituted(source, &[("x", "0")], c).unwrap();
    assert_eq!(
        shown(&found, c),
        [
            "piecewise(defined(0), 3, 4)",
            "or(defined(0), not(defined(0)))",
        ]
    );
}

// The lines of more requests of these kinds: the condition of every operation on
// function values keeps the pole beside the `piecewise`, and that of `f-ask` and
// `f-series` also has the pole of the branch, which no term shows there. A
// `piecewise` that is cancelled in any of the three ways is defined at 0, and
// `simplify` keeps the factor of a pole that a branch holds too.
#[test]
fn operations_on_function_values_keep_the_poles_beside_a_piecewise() {
    let sum = "x + piecewise(x > 0, 1, (-1 + x)^(-1))";
    let kept = "and(-1 + x != 0, or(x > 0, not(x > 0)))";
    let by_branch = "and(-1 + x != 0, or(x > 0, not(x > 0)), \
                     or(x > 0, and(-1 + x != 0, not(x > 0))))";
    let request = |operation: &str, input: &str| Request::new(operation, "x", input);
    let at_zero = |input: &str| request("f-subs", input).with_operand("binding", "x = 0");
    let rows = [
        (
            request("f-refine", POLE_BESIDE_A_BRANCH),
            format!("function-value\t{sum}\t{kept}\t-"),
        ),
        (
            request("f-diff", POLE_BESIDE_A_BRANCH),
            format!(
                "function-value\tderivative({sum}, x, 1)\tand(-1 + x != 0, \
                 defined(derivative({sum}, x, 1)), or(x > 0, not(x > 0)))\t-"
            ),
        ),
        (
            request("f-ask", POLE_BESIDE_A_BRANCH)
                .with_operand("property", "real")
                .with_operand("scope", "x: positive"),
            format!("query\tunknown; evidence: unknown\t{by_branch}\tx: positive"),
        ),
        (
            request("f-series", POLE_BESIDE_A_BRANCH)
                .with_operand("center", "1")
                .with_operand("order", "3"),
            format!("series\tseries(x, center: 1, order: 3; unevaluated)\t{by_branch}\t-"),
        ),
        (
            at_zero("0*piecewise(x == 0, 1, 1/x)"),
            String::from("function-value\t0\ttrue\t-"),
        ),
        (
            at_zero("piecewise(defined(piecewise(x == 0, 1, 1/x)^0), 3, 4)"),
            String::from(
                "function-value\tpiecewise(defined(1), 3, 4)\t\
                 or(defined(1), not(defined(1)))\t-",
            ),
        ),
        (
            at_zero(
                "piecewise(defined(piecewise(x == 0, 1, 1/x) - piecewise(x == 0, 1, 1/x)), 3, 4)",
            ),
            String::from(
                "function-value\tpiecewise(defined(0), 3, 4)\t\
                 or(defined(0), not(defined(0)))\t-",
            ),
        ),
    ];
    for (request, expected) in rows {
        let line = request_line(&request);
        assert_eq!(line, format!("answer\t0\t0\t0\t{expected}\n"));
    }
    let request = request("simplify", "(1/(x - 1))^0*piecewise(x > 2, 1/(x - 1), 1)");
    assert_eq!(
        request_line(&request),
        "value\t0\t0\t0\tpiecewise(x > 2, (-1 + x)^(-1), 1)*((-1 + x)^(-1))^0\n"
    );
}

/// The line of `request` under the default limits.
fn request_line(request: &Request) -> String {
    let c = &mut default_context();
    let outcome = execute(request, c);
    String::from_utf8(serialize(&outcome, c).unwrap()).unwrap()
}
