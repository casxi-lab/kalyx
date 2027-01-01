//! Unit tests of user functions: what they capture, how they are called, in
//! programs and on their own, the calls in expressions, the frames and the limits.

use std::collections::BTreeMap;

use crate::assumptions::Assumptions;
use crate::command::values::value_of;
use crate::context::{Storage, StorageCost};
use crate::program::{define, run_call, with_step_peak};
use crate::session::NamedValues;
use crate::syntax::{UserCallTable, parse_call, parse_user_function};
use crate::value::Value;
use crate::{
    Context, ErrorKind, FaultKind, LimitField, LimitScope, Limits, Request, Result, Settled,
    execute,
};

use super::tests::{Outer, entry, exceeded, fresh, nothing, under, wide};
use super::{ProgramHost, definition};

// ---------------------------------------------------------------------------
// Helpers

impl Outer {
    /// Binds the function `source` with what it captures now.
    fn define(&mut self, source: &str) {
        let c = &mut under(wide());
        let definition = parse_user_function(source, &self.calls(), c).unwrap();
        let name = definition.name().to_owned();
        let value = define(definition, |name, _| Ok(self.names.get(name).cloned()), c).unwrap();
        self.names.insert(name, value);
    }

    /// The names, and then the functions, each of which sees those before it.
    pub(super) fn with(names: &[(&str, &str)], functions: &[&str]) -> Self {
        let mut outer = Self::new(names, "");
        for source in functions {
            outer.define(source);
        }
        outer
    }

    fn call(&self, source: &str, context: &mut Context) -> Result<Settled<Value>> {
        let call = parse_call(source, &self.calls(), &mut under(wide())).unwrap();
        let mut host = ProgramHost::new(NamedValues::new(&self.names, &self.facts));
        run_call(&call, &mut host, context)
    }

    fn called(&self, source: &str) -> String {
        match self.call(source, &mut under(wide())) {
            Ok(Settled::Value(value)) => value.display(&mut fresh()).unwrap(),
            other => panic!("{source}: {other:?}"),
        }
    }

    fn shown(&self, name: &str) -> String {
        self.names[name].display(&mut fresh()).unwrap()
    }
}

const FACTORIAL: &str =
    "fn fact(n) := { if n == 0 then { 1 } else { let r = call fact(n - 1); n*r } }";
const DOWN: &str = "fn down(n) := { if n == 0 then { 0 } else { call down(n - 1) } }";

// ---------------------------------------------------------------------------
// Captures

#[test]
fn a_function_keeps_the_values_that_it_has_captured() {
    let mut outer = Outer::with(&[("a", "3")], &["fn f(x) = a*x + 1"]);
    let shown = outer.shown("f");
    assert_eq!(shown, "fn f(x) = a*x + 1; captures: [a]");
    assert_eq!(outer.called("call f(2)"), "7");
    outer.names.insert("a".into(), entry("literal", "100", &[]));
    assert_eq!(outer.called("call f(2)"), "7");
    outer.names.remove("a");
    assert_eq!(outer.called("call f(2)"), "7");
    assert_eq!(outer.shown("f"), shown);
}

// A name without a value at the definition stays a symbol, whatever has it later.
#[test]
fn a_name_that_was_free_stays_a_symbol() {
    let mut outer = Outer::with(&[], &["fn f(x) = x + w", "fn g(x) := { let y = w; x + y }"]);
    outer.names.insert("w".into(), entry("literal", "5", &[]));
    assert_eq!(outer.called("call f(1)"), "1 + w");
    assert_eq!(outer.called("call g(1)"), "1 + w");
    outer.check(&[("{ let w = 7; f(1) + w }", "8 + w")]);
}

#[test]
fn a_delayed_function_calls_itself_and_an_immediate_one_what_was_there() {
    let mut outer = Outer::with(&[], &[FACTORIAL]);
    assert_eq!(outer.called("call fact(6)"), "720");
    let old = outer.names["fact"].clone();
    outer.names.insert("old".into(), old);
    outer.define("fn fact(n) := { 0 }");
    assert_eq!(outer.called("call old(8)"), "40320");
    assert_eq!(outer.called("call fact(8)"), "0");

    outer.define("fn f(x) = x + 1");
    outer.define("fn f(x) = f(x) + 10");
    assert_eq!(outer.called("call f(1)"), "12");
}

#[test]
fn a_local_function_captures_what_it_sees() {
    let mut outer = Outer::with(&[], &["fn make(a) := { fn add(x) = a + x; add }"]);
    let Ok(Settled::Value(plus2)) = outer.call("call make(2)", &mut fresh()) else {
        panic!("no function");
    };
    outer.names.insert("plus2".into(), plus2);
    assert_eq!(outer.called("call plus2(5)"), "7");
    assert_eq!(outer.shown("plus2"), "fn add(x) = a + x; captures: [a]");
    outer.check(&[
        ("{ let a = 1; fn f(x) = a + x; let a = 9; call f(0) }", "1"),
        (
            "{ let t = 0; for k in [1, 2] do { fn f(x) = k*x; let t = t + 0*k; f }; t }",
            "0",
        ),
        ("{ fn f(x) = x; f }", "fn f(x) = x; captures: []"),
        ("{ fn f(x) = x }", "fn f(x) = x; captures: []"),
        (
            "{ fn p(n) := { if n == 0 then { 1 } else { let r = call p(n - 1); 2*r } }; \
             call p(5) }",
            "32",
        ),
    ]);
}

// The `substitute` binds the symbol `x` in its target, not the function.
#[test]
fn a_function_that_is_called_under_a_binder_is_captured() {
    let mut outer = Outer::with(&[], &["fn x(u) = 3*u"]);
    outer.define("fn g(u) = substitute(x(u) + x, x = 2)");
    assert_eq!(
        outer.shown("g"),
        "fn g(u) = substitute(x(u) + x, x = 2); captures: [x]"
    );
    let expected = entry("literal", "substitute(15 + x, x = 2)", &[]);
    let expected = expected.display(&mut fresh()).unwrap();
    assert_eq!(outer.called("call g(5)"), expected);
}

// An immediate function is not evaluated when it is defined.
#[test]
fn a_body_that_fails_fails_when_it_is_called() {
    let outer = Outer::with(&[], &["fn bad(x) = 1/0"]);
    let error = outer.call("call bad(1)", &mut fresh()).unwrap_err();
    assert!(
        error.to_string().contains("zero") && error.span().is_none(),
        "{error}"
    );
}

// A captured quotient keeps the condition under which it has a value, and a value
// that no expression can hold is an error where the name stands in one.
#[test]
fn a_captured_value_stands_in_the_body_as_in_a_session() {
    let mut outer = Outer::new(&[], "");
    let request = Request::new("rat-diff", "x", "1/(x - 1)");
    let outcome = execute(&request, &mut fresh());
    let Ok(Settled::Value(quotient)) = outcome.result() else {
        panic!("{outcome:?}");
    };
    let quotient = value_of(quotient, &mut fresh()).unwrap();
    outer.names.insert("H".into(), quotient);
    outer
        .names
        .insert("s".into(), entry("literal", "\"s\"", &[]));
    outer.define("fn hole(t) = H + t");
    outer.define("fn wrong(t) = s + t");
    outer.define("fn whole(t) := { s }");
    let hole = outer.called("call hole(0)");
    let request = Request::new("f-subs", "x", &hole).with_operand("binding", "x = 1");
    let outcome = execute(&request, &mut fresh());
    let kind = outcome.result().as_ref().unwrap_err().kind();
    assert_eq!(kind, ErrorKind::Fault(FaultKind::OutsideDomain), "{hole}");
    assert_eq!(outer.called("call whole(0)"), "\"s\"");
    outer.define("fn through(t) := { call wrong(t) }");
    assert_eq!(outer.fault("{ call through(0) }"), FaultKind::Unsupported);
}

// ---------------------------------------------------------------------------
// Calls

// The body of an immediate function is no literal: `true` and `false` are symbols.
#[test]
fn a_truth_word_is_a_symbol_in_an_immediate_function() {
    let outer = Outer::with(
        &[],
        &[
            "fn whole(true) = true",
            "fn next(true) = true + 1",
            "fn free(x) = x + true",
            "fn inside(x) = sin(false)*x",
            "fn compared(x) = piecewise(x == true, 1, 2)",
            "fn derived(x) = x*derivative(true^2, true, 1)",
            "fn replaced(x) = substitute(true + x, true = 3)",
            "fn called(true) = next(true) + true",
        ],
    );
    for (source, expected) in [
        ("call whole(5)", "5"),
        ("call next(5)", "6"),
        ("call free(1)", "1 + true"),
        ("call inside(2)", "2*sin(false)"),
        ("call compared(2)", "piecewise(2 == true, 1, 2)"),
        ("call called(5)", "11"),
    ] {
        assert_eq!(outer.called(source), expected, "{source}");
    }
    let eval = |input| entry("simplify", input, &[]).display(&mut fresh()).unwrap();
    for (source, same) in [
        ("call derived(2)", "2*derivative(true^2, true, 1)"),
        ("call replaced(2)", "substitute(true + 2, true = 3)"),
    ] {
        assert_eq!(outer.called(source), eval(same), "{source}");
    }
    // In a block they are truth values, whatever a name is bound to.
    let error = "{ fn g(true) := { true + 1 }; call g(5) }";
    assert_eq!(outer.fault(error), FaultKind::Unsupported);
}

// Without these words the two modes give the same.
#[test]
fn the_two_modes_of_a_function_read_an_expression_alike() {
    let names = [
        ("n", "3"),
        ("l", "[1, 2]"),
        ("s", "sqrt(2)"),
        ("u", "x + 1"),
    ];
    let mut outer = Outer::with(&names, &["fn inc(t) = t + 1"]);
    for (name, value) in [
        ("r", entry("rat-diff", "3*x^2", &[])),
        ("a", entry("alg", "1/4", &[])),
    ] {
        outer.names.insert(name.to_owned(), value);
    }
    for body in [
        "y + n",
        "r + y",
        "a*y",
        "s^2 + u",
        "l + y",
        "(l) + 1",
        "1/(y - 2)",
        "inc(y) + inc(n)",
        "substitute(u + x*y, x = 7)",
        "derivative(x^2*y, x, 1)",
        "derivative(inc(x)*y, x, 1)",
        "piecewise(y > n, inc(y), r)",
        "root(t^2 - y, 0)",
        "0*(1/0) + y",
    ] {
        let run = |sign: &str, close: &str| {
            let source = format!("{{ fn f(y) {sign} {body}{close}; call f(2) }}");
            match outer.run(&source, &mut fresh()) {
                Ok(Settled::Value(value)) => Ok(value.display(&mut fresh()).unwrap()),
                Ok(Settled::State(state)) => Ok(format!("{state:?}")),
                Err(error) => Err(error.kind()),
            }
        };
        assert_eq!(run("=", ""), run(":= {", " }"), "{body}");
    }
}

// The names of the parts are short whatever names the expression has, so a long name
// and many calls stay within the default limits.
#[test]
fn many_calls_beside_a_long_name_fit_in_the_default_limits() {
    let outer = Outer::with(&[], &["fn c() = 1"]);
    let long = "w".repeat(1_000);
    let calls = vec!["c()"; 70].join("+");
    for name in [&long, "v0_7", "v1_7", "v", "v0_"] {
        let found = outer.text(&format!("{{ {calls}+{name}+v0_1 }}"));
        assert!(found.contains("70") && found.contains(name), "{found}");
    }
}

// What a call leaves behind does not grow with the statements after it.
#[test]
fn the_steps_that_wait_do_not_grow_with_a_block() {
    let peak = |statements: usize| {
        let rest = "1; ".repeat(statements);
        let source =
            format!("fn f(n) := {{ if n == 0 then {{ 0 }} else {{ call f(n - 1); {rest}2 }} }}");
        let outer = Outer::with(&[], &[&source]);
        let c = &mut under(wide());
        let (result, peak) = with_step_peak(|| outer.call("call f(200)", c));
        assert!(result.is_ok());
        peak
    };
    assert_eq!(peak(1), peak(100));
}

// The look-up of a free name is charged whether it has a value or not.
#[test]
fn the_look_up_of_a_free_name_is_charged() {
    let work = |names: usize| {
        let free: Vec<String> = (0..names).map(|index| format!("{index:b>100}")).collect();
        let body = [&["1".to_owned()][..], &free[..]].concat().join(" + ");
        let text = format!("fn f() = {body}");
        let c = &mut under(wide());
        definition(
            &text,
            NamedValues::new(&BTreeMap::new(), &Assumptions::new()),
            c,
        )
        .unwrap();
        let read = &mut under(wide());
        parse_user_function(&text, &UserCallTable::new(), read).unwrap();
        c.work_used() - read.work_used()
    };
    assert!(work(2) >= work(1) + 101 && work(3) >= work(2) + 101);
}

#[test]
fn a_call_needs_a_function_of_as_many_parameters() {
    let names = [("n", "3"), ("l", "[1, 2]"), ("t", "true")];
    let mut outer = Outer::with(&names, &["fn f(x) = x", "fn two(x, y) = x - y"]);
    outer.define("fn apply(g, x) := { call g(x) }");
    outer.define("fn pair(g, x) := { call g(x, x) }");
    outer.define("fn twice(x) := { if x == 0 then { 0 } else { call twice(x, x) } }");
    for (source, expected) in [
        ("{ call nope(1) }", FaultKind::UnknownSymbol),
        ("{ call n(1) }", FaultKind::Unsupported),
        ("{ let f = 1; call f(1) }", FaultKind::Unsupported),
        ("{ fn g(x, y) = x; call g(1) }", FaultKind::InvalidBinding),
        ("{ fn g(x) = x; call g(1, 2) }", FaultKind::InvalidBinding),
        ("{ call apply(two, 1) }", FaultKind::InvalidBinding),
        ("{ call pair(f, 1) }", FaultKind::InvalidBinding),
        ("{ call apply(q, 1) }", FaultKind::Unsupported),
        ("{ call twice(1) }", FaultKind::InvalidBinding),
        // The function and the number come before the arguments.
        ("{ call nope(1/0) }", FaultKind::UnknownSymbol),
        ("{ fn g(x) = x; call g(1/0, 2) }", FaultKind::InvalidBinding),
    ] {
        assert_eq!(outer.fault(source), expected, "{source}");
    }
    outer.check(&[
        ("{ call apply(f, [1, 2]) }", "list(1, 2)"),
        ("{ call two(5, 3) }", "2"),
        ("{ two(5, 3)*f(2) }", "4"),
        ("{ call f(\"a\") }", "\"a\""),
        (
            "{ [f(1), f(l), f(f)] }",
            "list(1, list(1, 2), fn f(x) = x; captures: [])",
        ),
        ("{ run col-len(call f([1, 2])) }", "2"),
        ("{ if f(2) > 1 then { 1 } else { 2 } }", "1"),
        ("{ if call f(t) then { 1 } else { 2 } }", "1"),
        (
            "{ let t = 0; for k in f(l) do { let t = t + f(k) }; t }",
            "3",
        ),
    ]);
}

#[test]
fn a_parameter_is_a_name_of_its_frame() {
    let outer = Outer::with(
        &[("x", "100")],
        &[
            "fn f(x) := { let x = x + 1; for k in [1, 2] do { let x = x + k }; x }",
            "fn g(y) := { f(y) + x }",
        ],
    );
    outer.check(&[
        ("{ call f(1) }", "5"),
        ("{ let y = 7; g(y) + y }", "118"),
        ("{ let x = 1; f(x) + x }", "6"),
    ]);
}

// ---------------------------------------------------------------------------
// Calls in expressions

// A call in the branch that the condition leaves out does not run. As everywhere,
// only the truth values and what `and`, `or` and `not` make of them are decided.
#[test]
fn a_call_in_a_branch_runs_when_the_branch_can_be_the_value() {
    let outer = Outer::with(&[("R", "x + 1")], &["fn bad(x) = 1/x", "fn f(x) = x^2"]);
    let literal = |text: &str| entry("literal", text, &[]).display(&mut fresh()).unwrap();
    let open = literal("piecewise(x > 0, 1, 1/2)");
    let inner = literal("3 + piecewise(x > 4, 1/5, 2)");
    outer.check(&[
        ("{ piecewise(false, bad(0), 5) }", "5"),
        ("{ piecewise(true, 5, bad(0)) }", "5"),
        ("{ 1 + 2*piecewise(false, bad(0), f(3)) }", "19"),
        ("{ piecewise(and(f(2) > 3, false), bad(0), f(5)) }", "25"),
        (
            "{ piecewise(false, bad(0), piecewise(or(x > 0, true), f(4), bad(0))) }",
            "16",
        ),
        ("{ piecewise(true, f(R), 0) }", &literal("(x + 1)^2")),
        // An `if` decides more, as a refinement does.
        ("{ if 0 > 1 then { call bad(0) } else { 5 } }", "5"),
        ("{ piecewise(x > 0, bad(1), bad(2)) }", &open),
        ("{ f(1) + piecewise(x > f(2), bad(5), 2) + 2 }", &inner),
        (
            "{ if piecewise(false, bad(0), 5) == 5 then { 1 } else { 2 } }",
            "1",
        ),
    ]);
    for source in [
        "{ piecewise(true, bad(0), 5) }",
        "{ piecewise(0 > 1, bad(0), 5) }",
        "{ piecewise(x > 0, bad(0), 5) }",
        "{ piecewise(x > 0, 5, bad(0)) }",
        "{ piecewise(bad(0) > 0, 1, f(2)) }",
    ] {
        let error = outer.error(source);
        assert!(error.to_string().contains("zero"), "{source}: {error}");
    }
    // The call that does not run opens no frame.
    let one = &mut under(Limits::new().with_max_frames(1));
    assert!(outer.run("{ piecewise(false, bad(0), 5) }", one).is_ok());
}

// The variable that a `derivative` or a `substitute` binds is a symbol in the
// arguments of a call in its first operand, as if the result were written there.
#[test]
fn a_binder_binds_the_symbols_that_a_call_makes_of_its_arguments() {
    let outer = Outer::with(
        &[("v", "3"), ("n", "0")],
        &["fn sq(x) = x^2", "fn k(u) = u + t", "fn both(a, b) = a*b"],
    );
    for (source, written) in [
        ("derivative(sq(t), t, 1)", "derivative(t^2, t, 1)"),
        ("substitute(sq(t) + t, t = 3)", "substitute(t^2 + t, t = 3)"),
        ("derivative(both(t, u), t, 2)", "derivative(t*u, t, 2)"),
        ("derivative(sq(t), t, 0)", "t^2"),
        ("derivative(sq(t), t, n)", "t^2"),
        ("derivative(sq(t), t, sq(1))", "derivative(t^2, t, 1)"),
        // The name has a value around the call.
        (
            "derivative(sq(v), v, 1)",
            "substitute(derivative(v^2, v, 1), v = 3)",
        ),
        ("derivative(sq(v), v, 0)", "9"),
        ("derivative(sq(2), v, 1)", "derivative(4, v, 1)"),
        ("substitute(sq(v), v = v + 1)", "substitute(v^2, v = 4)"),
        (
            "1 + derivative(derivative(sq(t)*sq(u), t, 1), u, 1)",
            "1 + derivative(derivative(t^2*u^2, t, 1), u, 1)",
        ),
        (
            "derivative(substitute(both(t, u), u = sq(t)), t, 1)",
            "derivative(substitute(t*u, u = t^2), t, 1)",
        ),
        (
            "derivative(piecewise(t > 0, sq(t), 0), t, 1)",
            "derivative(piecewise(t > 0, t^2, 0), t, 1)",
        ),
        // Where the call is no part of the first operand, the value is another.
        ("substitute(t, t = sq(t))", "substitute(t, t = t^2)"),
        (
            "k(1) + derivative(sq(u), u, 1)",
            "1 + t + derivative(u^2, u, 1)",
        ),
    ] {
        let written = entry("literal", written, &[]);
        let written = written.display(&mut fresh()).unwrap();
        assert_eq!(outer.text(&format!("{{ {source} }}")), written, "{source}");
    }
}

// A value with the bound symbol of its own cannot be told from the variable.
#[test]
fn a_symbol_from_elsewhere_under_a_binder_is_refused() {
    let mut outer = Outer::with(
        &[("y", "t + 1"), ("s", "[1, [t]]"), ("q", "[1, \"t\"]")],
        &["fn sq(x) = x^2", "fn k(u) = u + t", "fn first(l, x) = x"],
    );
    outer.define("fn deep(u) := { call k(u) }");
    for source in [
        "derivative(k(t), t, 1)",
        "derivative(deep(t), t, 1)",
        "derivative(sq(y), t, 1)",
        "derivative(sq(t) + y, t, 1)",
        "substitute(k(1), t = 2)",
        "substitute(first(s, t), t = 2)",
    ] {
        let fault = outer.fault(&format!("{{ {source} }}"));
        assert_eq!(fault, FaultKind::Unsupported, "{source}");
    }
    let literal = |text: &str| entry("literal", text, &[]).display(&mut fresh()).unwrap();
    outer.check(&[
        (
            "{ derivative(k(u), u, 1) }",
            &literal("derivative(u + t, u, 1)"),
        ),
        (
            "{ substitute(first(q, t), t = 2) }",
            &literal("substitute(t, t = 2)"),
        ),
        (
            "{ derivative(sq(t), t, 1) + y }",
            &literal("derivative(t^2, t, 1) + t + 1"),
        ),
    ]);
}

#[test]
fn the_polynomial_of_a_root_takes_no_call() {
    let outer = Outer::with(&[], &["fn sq(x) = x^2"]);
    let fault = outer.fault("{ root(sq(x) - 2, 1) }");
    assert_eq!(fault, FaultKind::Unsupported);
    outer.check(&[("{ root(x^2 - 2, sq(1)) }", "sqrt(2)")]);
}

// The name of a part is none that the expression has.
#[test]
fn the_name_of_a_part_is_no_name_of_the_expression() {
    let outer = Outer::with(&[], &["fn sq(x) = x^2"]);
    outer.check(&[
        ("{ v1 + v_1 + v__1 + sq(2) }", "4 + v1 + v_1 + v__1"),
        ("{ v0 + sq(2)*v2 + sq(v0) }", "v0 + 4*v2 + v0^2"),
    ]);
}

// ---------------------------------------------------------------------------
// Frames and limits

#[test]
fn every_call_opens_one_frame() {
    let outer = Outer::with(&[], &[FACTORIAL]);
    let call = |frames| {
        let c = &mut under(wide().with_max_frames(frames));
        let found = outer.call("call fact(6)", c);
        assert_eq!((c.open_frames(), c.retained()), (0, Storage::ZERO));
        found
    };
    assert!(call(7).is_ok());
    assert_eq!(exceeded(&call(6).unwrap_err()), Some(LimitField::Frames));
    // The program has one of its own.
    let c = &mut under(wide().with_max_frames(7));
    let error = outer.run("{ call fact(6) }", c).unwrap_err();
    assert_eq!(exceeded(&error), Some(LimitField::Frames));
}

// The same context goes on after a limit.
#[test]
fn a_context_is_as_before_after_an_error() {
    let outer = Outer::with(&[], &[FACTORIAL, "fn f(x) := { let y = [x, x]; 1/0 }"]);
    let c = &mut under(wide().with_max_frames(20));
    outer.call("call fact(30)", c).unwrap_err();
    assert_eq!((c.open_frames(), c.retained()), (0, Storage::ZERO));
    outer.call("call f(\"abc\")", c).unwrap_err();
    assert_eq!((c.open_frames(), c.retained()), (0, Storage::ZERO));
    assert!(outer.call("call fact(6)", c).is_ok());
}

// The parameters are counted with the frame, beside the result that waits.
#[test]
fn parameters_and_the_result_fit_exactly() {
    let outer = Outer::with(&[], &["fn same(text) = text"]);
    let text = entry("literal", "\"abcdefghijklmnopqrstuvwxyz\"", &[]);
    let needed = 2 * text.storage().bytes + 4;
    let run = |bytes| {
        let c = &mut under(wide().with_max_storage_bytes(bytes));
        let source = "call same(\"abcdefghijklmnopqrstuvwxyz\")";
        outer.call(source, c).map(|_| ())
    };
    run(needed).unwrap();
    let error = run(needed - 1).unwrap_err();
    assert_eq!(exceeded(&error), Some(LimitField::StorageBytes));
    let scope = error.exceeded().unwrap().scope();
    assert_eq!(scope, Some(LimitScope::Temporary));
}

// The text that the machine reads again keeps to `max_input_bytes` by itself.
#[test]
fn the_body_of_a_function_has_to_fit_in_the_input_limit() {
    let outer = Outer::with(&[], &["fn f(x) = x + 1111111111 + 2222222222"]);
    let run = |bytes| {
        let c = &mut under(Limits::new().with_max_input_bytes(bytes));
        outer.call("call f(1)", c).map(|_| ())
    };
    let text = "x + 1111111111 + 2222222222".len() as u64;
    run(text).unwrap();
    assert_eq!(
        exceeded(&run(text - 1).unwrap_err()),
        Some(LimitField::InputBytes)
    );
    // A definition under the default limit whose body is longer in its canonical text.
    let body = vec!["1"; 32_000].join("+");
    let mut outer = nothing();
    let c = &mut under(wide().with_max_input_bytes(65_536));
    let names = NamedValues::new(&outer.names, &outer.facts);
    let (name, value) = definition(&format!("fn f(x)=x+{body}"), names, c).unwrap();
    outer.names.insert(name, value);
    let error = outer.call("call f(1)", c).unwrap_err();
    assert_eq!(exceeded(&error), Some(LimitField::InputBytes));
}

// The order comes first, since the first operand binds nothing when it is 0.
#[test]
fn the_order_of_a_derivative_runs_before_its_operand() {
    let functions = &["fn zero(x) = 1/(x - x)", "fn text(x) := { \"a\" }"];
    let outer = Outer::with(&[], functions);
    for (source, kind) in [
        (
            "{ derivative(zero(t), t, text(1)) }",
            FaultKind::Unsupported,
        ),
        (
            "{ derivative(text(t), t, zero(1)) }",
            FaultKind::DivisionByZero,
        ),
        ("{ zero(t) + text(1) }", FaultKind::DivisionByZero),
    ] {
        assert_eq!(outer.fault(source), kind, "{source}");
    }
}

// The value of the variable replaces nothing where the calls leave no variable.
#[test]
fn a_derivative_without_its_variable_keeps_no_value() {
    let outer = Outer::with(&[("a", "3"), ("b", "0")], &["fn times(x, y) = x*y"]);
    outer.check(&[
        ("{ derivative(times(a, b), a, 2) }", "derivative(0, a, 2)"),
        (
            "{ derivative(times(a, 2), a, 2) }",
            "substitute(derivative(2*a, a, 2), a = 3)",
        ),
    ]);
}

#[test]
fn a_state_in_a_call_ends_the_program() {
    let precision = "run precision(40, nearest, 1/1000000000000, 0, 16, 16, 1)";
    let limited = format!("fn limited() := {{ run approx(exp(1), {precision}) }}");
    let outer = Outer::with(&[], &[&limited]);
    for source in ["{ call limited() }", "{ let y = call limited(); 1/0 }"] {
        assert_eq!(outer.text(source), "IterationLimit", "{source}");
    }
}

// Neither the steps nor the release of the frames recurse.
#[test]
fn a_recursion_of_100000_calls_runs_on_a_2_mib_stack() {
    let thread = std::thread::Builder::new().stack_size(2 * 1024 * 1024);
    let run = || {
        let outer = Outer::with(&[], &[DOWN]);
        assert_eq!(outer.called("call down(100000)"), "0");
        let c = &mut under(wide().with_max_frames(50_000));
        let error = outer.call("call down(100000)", c).unwrap_err();
        assert_eq!(exceeded(&error), Some(LimitField::Frames));
        assert_eq!(c.open_frames(), 0);
    };
    thread.spawn(run).unwrap().join().unwrap();
}

// The frames of an error do not grow with the calls, and name no function.
#[test]
fn an_error_does_not_tell_how_deep_it_came_up() {
    let mut outer = nothing();
    for name in ["alpha", "beta", "gamma"] {
        outer.define(&format!(
            "fn {name}(n) := {{ if n == 0 then {{ 1/0 }} else {{ call {name}(n - 1) }} }}"
        ));
    }
    let error = |name: &str, depth: u32| {
        let c = &mut under(wide());
        let error = outer.call(&format!("call {name}({depth})"), c).unwrap_err();
        assert_eq!((error.span(), error.frames().len()), (None, 0));
        error.to_string()
    };
    let first = error("alpha", 1);
    for name in ["alpha", "beta", "gamma"] {
        for depth in [1, 10, 1_000] {
            assert_eq!(error(name, depth), first, "{name} {depth}");
        }
    }
}
