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

use std::panic::catch_unwind;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering as AtomicOrdering};

use kalyx::assumptions::{Assumptions, Property};
use kalyx::command::{Answer, serialize};
use kalyx::context::{CancelFlag, CancelProbe, Clock, Storage, StorageCost};
use kalyx::functions::{FunctionValue, remove_negative_exponents};
use kalyx::syntax::{parse, parse_condition, parse_scope};
use kalyx::term::{CallClass, CondShape, Term, TermKind};
use kalyx::{
    Context, Error, ErrorKind, FaultKind, LimitField, LimitId, LimitScope, Limits, Request,
    Settled, Span, execute,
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
