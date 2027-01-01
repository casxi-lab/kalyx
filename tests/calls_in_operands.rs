//! Calls of user functions in the operands of a session, as code outside the library
//! sees them: which operands take one, what its value means there, when it runs, and
//! how it ends an operation in an error or in a state.

#![allow(
    clippy::unwrap_used,
    clippy::panic,
    reason = "integration tests unwrap setup values and panic with context on failed assertions"
)]

use std::collections::BTreeSet;

use kalyx::command::{operation, operations, serialize};
use kalyx::context::CancelFlag;
use kalyx::session::Session;
use kalyx::{
    Context, Error, ErrorKind, FaultKind, LimitField, LimitId, Limits, Outcome, Request, Settled,
    execute,
};

mod requests;

const SQ: &str = "fn sq(x) = x^2";
const ID: &str = "fn id(x) := { x }";
const PAIR: &str = "fn pair(x) := { [x, x + 1] }";
/// A function whose calls with a symbol end in the state `Undecided`.
const OPEN: &str = "fn open(x) := { if x > 0 then { 1 } else { 2 } }";
/// A function whose call with 0 is a division by zero.
const BAD: &str = "fn bad(x) = 1/x";

const DIVISION: ErrorKind = ErrorKind::Fault(FaultKind::DivisionByZero);
const SYNTAX: ErrorKind = ErrorKind::Fault(FaultKind::Syntax);
const UNSUPPORTED: ErrorKind = ErrorKind::Fault(FaultKind::Unsupported);

type Roles<'a> = &'a [(&'a str, &'a str)];

fn context(limits: Limits) -> Context {
    Context::new(limits, CancelFlag::new())
}

fn request(operation: &str, input: &str, roles: Roles) -> Request {
    let request = Request::new(operation, "x", input);
    roles.iter().fold(request, |request, (role, text)| {
        request.with_operand(role, text)
    })
}

/// The outcome of `request` in `session` at its version.
fn run(session: &mut Session, request: &Request, context: &mut Context) -> Outcome {
    let request = request.clone().with_context_version(session.version());
    session.execute(&request, context)
}

/// A session with these definitions.
fn with(definitions: &[&str]) -> Session {
    let mut session = Session::new();
    for definition in definitions {
        value(&mut session, "fn", definition, &[]);
    }
    session
}

fn bind(session: &mut Session, name: &str, request: Request) {
    let request = request.with_context_version(session.version());
    let outcome = session.define(name, &request, &mut context(Limits::new()));
    assert!(outcome.result().is_ok(), "{name}: {outcome:?}");
}

/// The fields of the line of `outcome` after the versions.
fn shown(outcome: &Outcome) -> String {
    let line = serialize(outcome, &mut context(Limits::new())).unwrap();
    let line = String::from_utf8(line).unwrap();
    line.trim_end().splitn(5, '\t').last().unwrap().to_owned()
}

/// What `operation` gives for `input`, as its line shows it.
fn value(session: &mut Session, operation: &str, input: &str, roles: Roles) -> String {
    let outcome = run(
        session,
        &request(operation, input, roles),
        &mut context(Limits::new()),
    );
    assert!(
        matches!(outcome.result(), Ok(Settled::Value(_))),
        "{operation} {input}: {outcome:?}"
    );
    shown(&outcome)
}

fn error(session: &mut Session, operation: &str, input: &str, roles: Roles) -> Error {
    let outcome = run(
        session,
        &request(operation, input, roles),
        &mut context(Limits::new()),
    );
    match outcome.result() {
        Err(error) => error.clone(),
        Ok(_) => panic!("{operation} {input}: {outcome:?}"),
    }
}

/// The cause frames of `error`, the outermost first.
fn frames(error: &Error) -> Vec<(&str, u64)> {
    let frames = error.frames().iter();
    frames
        .map(|frame| (frame.name(), frame.operand_index()))
        .collect()
}

// The values of calls in an expression, in a literal and in a container of one.
#[test]
fn an_operand_of_a_session_calls_its_functions() {
    let session = &mut with(&[SQ, PAIR, BAD]);
    bind(session, "a", request("eval", "3", &[]));
    for (operation, input, roles, expected) in [
        ("eval", "sq(3) + 1", &[][..], "10"),
        ("expand", "(sq(x) + 1)^2", &[], "1 + 2*x^2 + x^4"),
        ("literal", "[sq(3), 1]", &[], "list\tlist(9, 1)\t-\t-"),
        ("col-len", "[sq(1)]", &[], "1"),
        ("eval", "sq(sq(a)) - a", &[], "78"),
        ("eval", " ( sq(3) ) ", &[], "9"),
        ("diff", "sq(x)", &[], "2*x"),
        ("simplify", "x + sq(y)", &[], "x + y^2"),
        // A call as a whole is its value, of whatever kind, and so is an element.
        ("literal", "pair(1)", &[], "list\tlist(1, 2)\t-\t-"),
        (
            "literal",
            "[pair(1), {1: sq(a)}, \"sq(3)\"]",
            &[],
            "list\tlist(list(1, 2), map(1: 9), \"sq(3)\")\t-\t-",
        ),
        // What a call in it means for a `derivative`, a `substitute` and a `piecewise`
        // is what it means in a program.
        (
            "simplify",
            "derivative(sq(x), x, 1) + 1",
            &[],
            "1 + derivative(x^2, x, 1)",
        ),
        ("expand", "piecewise(true, sq(2), bad(0))", &[], "4"),
        // Every role that `input`, `literal_input` or `binding` reads.
        ("subs", "x + 1", &[("binding", "x = sq(4)")], "17"),
        ("at", "x + 1", &[("point", "sq(2)")], "5"),
        ("col-elem", "pair(4)", &[("position", "sq(1)")], "5"),
        (
            "iter-range",
            "sq(1)",
            &[("end", "sq(2)")],
            "iterator\titerator(range, next=1, end=4, step=1)\t-\t-",
        ),
    ] {
        assert_eq!(value(session, operation, input, roles), expected, "{input}");
    }
}

// A compiled expression keeps no parentheses around a value, as in a program, and the
// operations that take the name of a value as their whole input take no call so.
#[test]
fn a_call_as_a_whole_is_its_value_where_a_literal_is_read() {
    let session = &mut with(&[SQ, PAIR]);
    bind(session, "l", request("literal", "[5]", &[]));
    for (operation, input, expected) in [
        ("col-len", "pair(1)", "2"),
        ("literal", "(pair(1))", "list\tlist(1, 2)\t-\t-"),
        ("literal", "[(l), sq(1)]", "list\tlist(list(5), 1)\t-\t-"),
    ] {
        assert_eq!(value(session, operation, input, &[]), expected, "{input}");
    }
    for (operation, input) in [
        ("literal", "[(l), sin(1)]"),
        ("simplify", "pair(1)"),
        ("simplify", "(l)"),
    ] {
        let found = error(session, operation, input, &[]);
        assert_eq!(found.kind(), UNSUPPORTED, "{input}");
    }
    assert_eq!(value(session, "simplify", "l", &[]), "list\tlist(5)\t-\t-");
}

// A function decides by the assumptions of the session, and the facts that the request
// writes for its operation are not among them.
#[test]
fn a_function_runs_under_the_assumptions_of_the_session() {
    let session = &mut with(&[OPEN]);
    let scope = [("scope", "x: positive")];
    let undecided = |session: &mut Session, roles: Roles| {
        let c = &mut context(Limits::new());
        shown(&run(session, &request("fexpr", "open(x) + y", roles), c))
    };
    assert_eq!(undecided(session, &[]), "Undecided");
    assert_eq!(undecided(session, &scope), "Undecided");
    value(session, "assume", "x: positive", &[]);
    assert_eq!(undecided(session, &[]), undecided(session, &scope));
    for (operation, input, roles, expected) in [
        ("eval", "open(x) + 1", &[][..], "2"),
        ("col-len", "[open(x)]", &[], "1"),
        ("subs", "y", &[("binding", "y = open(x)")], "1"),
    ] {
        assert_eq!(value(session, operation, input, roles), expected, "{input}");
    }
}

// Without a session there is no function, and a call has as many arguments as the
// function has parameters.
#[test]
fn a_call_that_the_session_does_not_know_is_a_syntax_error() {
    let outcome = execute(
        &request("eval", "sq(3) + 1", &[]),
        &mut context(Limits::new()),
    );
    let error_outside = outcome.result().as_ref().unwrap_err();
    assert_eq!(error_outside.kind(), SYNTAX);
    let session = &mut with(&[SQ]);
    bind(session, "a", request("eval", "3", &[]));
    for (input, start, end) in [
        ("sq(1, 2)", 0, 8),
        ("1 + sq()", 4, 8),
        ("nosuch(3)", 0, 6),
        // A value that is no function is not called.
        ("a(3)", 0, 1),
        ("sq(3", 4, 4),
    ] {
        let found = error(session, "eval", input, &[]);
        assert_eq!(found.kind(), SYNTAX, "{input}: {found:?}");
        let span = found.span().unwrap();
        assert_eq!((span.start(), span.end()), (start, end), "{input}");
        assert_eq!(frames(&found), [("eval", 0)], "{input}");
    }
    // The name of a function that is not called is no expression, as ever.
    for input in ["sq", "sq + 1", "(sq)"] {
        assert_eq!(error(session, "eval", input, &[]).kind(), UNSUPPORTED);
    }
}

/// `text` of an operand with `open(x)` in place of its expression.
fn undecided(text: &str) -> String {
    match text.split_once('=') {
        Some((name, _)) => format!("{name}= open(x)"),
        None => String::from("open(x)"),
    }
}

// The input of each operation and every role are read with a call in them. Those that
// `input`, `literal_input` and `binding` read take it, and the others do not.
#[test]
fn the_operands_that_take_a_call_are_those_of_expressions_and_literals() {
    let session = &mut with(&[OPEN]);
    let series = [("center", "0"), ("order", "5")];
    bind(session, "e", request("f-series", "sin(x)", &series));
    let (mut roles, mut expressions) = (BTreeSet::new(), BTreeSet::new());
    let (mut taken, mut others) = (BTreeSet::new(), BTreeSet::new());
    for row in requests::forms().iter().chain(&requests::REQUESTS) {
        let (base, _) = requests::request(row);
        let Some(meta) = operation(&base.operation) else {
            continue;
        };
        for (position, operand) in base.operands.iter().enumerate() {
            let mut names = meta.roles().iter();
            let Some(role) = names.find(|role| role.name() == operand.role) else {
                continue;
            };
            let mut request = base.clone();
            request.operands[position].text = undecided(&operand.text);
            if meta.name() == "series-coeff" {
                request.input = String::from("e");
            }
            let outcome = run(session, &request, &mut context(Limits::new()));
            let is_state = matches!(outcome.result(), Ok(Settled::State(_)));
            let start = role.start_symbol();
            let is_expression = matches!(start, "input" | "literal_input" | "binding");
            // In some rows the base request fails at an operand before this one, but not in
            // all rows with the role.
            if is_expression {
                expressions.insert((meta.name(), role.name()));
            }
            if is_state {
                assert!(is_expression, "{request:?}: {outcome:?}");
                roles.insert((meta.name(), role.name()));
            }
        }
        let mut request = base.clone();
        request.input = undecided("");
        let outcome = run(session, &request, &mut context(Limits::new()));
        match outcome.result() {
            Ok(Settled::State(_)) => taken.insert(meta.name()),
            _ => others.insert(meta.name()),
        };
    }
    assert_eq!(roles, expressions);
    assert_eq!(roles.len(), 56);
    let others: Vec<_> = others.difference(&taken).copied().collect();
    assert_eq!(
        others,
        [
            "assume",
            "assumptions",
            "ball",
            "call",
            "contains",
            "deps",
            "field-element",
            "field-value",
            "fn",
            "ineq",
            "interval",
            "iter-product",
            "poly-ring",
            "precision",
            "program",
            "rel-and",
            "rel-not",
            "rel-or",
            "series-coeff",
            "session-clear",
            "session-get",
            "session-vars",
            "set",
            "set-complement",
            "set-difference",
            "set-intersect",
            "set-union",
        ]
    );
    assert_eq!(taken.len() + others.len(), operations().len());
}

// A condition, a set, a field, an element of one, a scope and the bits of a precision
// are read as before: a call there is a syntax error, at its name or behind it.
#[test]
fn a_call_in_another_operand_is_a_syntax_error() {
    let session = &mut with(&[SQ]);
    for (operation, input, roles, expected, start) in [
        ("ineq", "sq(x) > 1", &[][..], &[("ineq", 0)][..], Some(0)),
        // The condition is read by the operation `ineq` inside.
        (
            "rel-not",
            "sq(x) > 1",
            &[],
            &[("rel-not", 0), ("ineq", 0)],
            Some(0),
        ),
        (
            "rel-and",
            "x > 0",
            &[("right", "x < sq(2)")],
            &[("rel-and", 1), ("ineq", 0)],
            Some(4),
        ),
        ("set", "Icc(0, sq(2))", &[], &[("set", 0)], Some(7)),
        (
            "field-element",
            "sq(a)",
            &[("field", "field(x^2 + 1, 1)")],
            &[("field-element", 0)],
            Some(0),
        ),
        (
            "field-element",
            "a",
            &[("field", "field(sq(x) + 1, 1)")],
            &[("field-element", 1)],
            Some(6),
        ),
        (
            "fexpr",
            "x",
            &[("scope", "sq(x): positive")],
            &[("fexpr", 1)],
            Some(2),
        ),
        ("assume", "sq(x): positive", &[], &[("assume", 0)], Some(2)),
        (
            "precision",
            "sq(4)",
            &[("rounding", "nearest")],
            &[("precision", 0)],
            Some(0),
        ),
    ] {
        let found = error(session, operation, input, roles);
        assert_eq!(found.kind(), SYNTAX, "{operation} {input}: {found:?}");
        assert_eq!(frames(&found), expected, "{operation} {input}");
        let span = found.span().map(|span| span.start());
        assert_eq!(span, start, "{operation} {input}: {found:?}");
    }
}

/// A session with a value of every kind that an operand can name, and their names.
fn with_every_kind() -> (Session, Vec<&'static str>) {
    let mut session = with(&[ID]);
    let no = &[][..];
    let order = ("monomial_order", "lex");
    let values: [(&str, &str, &str, Roles); 25] = [
        ("a", "eval", "3", no),
        ("q", "simplify", "x^2 + 1", no),
        ("l", "literal", "[1, x]", no),
        ("r", "literal", "record(u: 1)", no),
        ("t", "literal", "true", no),
        ("w", "literal", "\"s\"", no),
        ("it", "iter-list", "[1, 2]", no),
        ("s", "set", "Icc(0, 1)", no),
        ("h", "ineq", "x^2 > 2", no),
        ("k", "number-field", "x^2 + 1", &[("embedding", "i")]),
        (
            "b",
            "ball",
            "16",
            &[("real_lower", "1"), ("real_upper", "2")],
        ),
        (
            "e",
            "f-series",
            "sin(x)",
            &[("center", "0"), ("order", "5")],
        ),
        ("f", "fexpr", "1/x", no),
        ("u", "roots", "x^2 - 2", no),
        ("v", "alg", "sqrt(2)", no),
        ("z", "complex-roots", "x^2 + 1", no),
        ("p", "mpoly", "x*y + 1", &[("variables", "x, y"), order]),
        (
            "n",
            "round",
            "1/3",
            &[("bits", "20"), ("rounding", "nearest")],
        ),
        (
            "m",
            "field-element",
            "a + 1",
            &[("field", "field(x^2 + 1, 1)")],
        ),
        ("c", "precision", "40", &[("rounding", "nearest")]),
        ("d", "divrem", "x^2", &[("divisor", "x")]),
        ("g", "factor", "x^2 - 1", no),
        ("o", "poly-ring", "", &[("variables", "x, y"), order]),
        ("j", "literal", "id", no),
        (
            "y0",
            "decode-value",
            "\"014d01000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f2d01ff02ffff07ff\"",
            no,
        ),
    ];
    for (name, operation, input, roles) in values {
        bind(&mut session, name, request(operation, input, roles));
    }
    (session, values.map(|value| value.0).to_vec())
}

// The value of a call means what that of a bound name does: with a function that returns
// its argument, every operation has the same result for `id(n)` as for `n`, in every
// operand that takes a call and for a value of every kind. Five operations take the
// value of a name that is their whole input from the session, and not that of a call.
#[test]
fn the_value_of_a_call_means_what_that_of_a_name_does() {
    let (mut session, names) = with_every_kind();
    let mut apart = BTreeSet::new();
    let (mut compared, mut values) = (0, 0);
    for row in &requests::forms() {
        let (base, _) = requests::request(row);
        let meta = operation(&base.operation).unwrap();
        if matches!(
            meta.name(),
            "session-set" | "session-clear" | "assume" | "fn" | "program" | "call" | "deps"
        ) {
            continue;
        }
        let places = base
            .operands
            .iter()
            .enumerate()
            .filter_map(|(index, operand)| {
                let role = meta
                    .roles()
                    .iter()
                    .find(|role| role.name() == operand.role)?;
                let is_expression =
                    matches!(role.start_symbol(), "input" | "literal_input" | "binding");
                is_expression.then_some(Some(index))
            });
        for place in places.chain([None]) {
            for name in &names {
                for shape in ["N", "N + 1", "[N, 1]"] {
                    let mut line = |expression: String| {
                        let mut request = base.clone();
                        let text = match place {
                            Some(index) => &mut request.operands[index].text,
                            None => &mut request.input,
                        };
                        *text = match text.split_once('=').filter(|_| place.is_some()) {
                            Some((variable, _)) => format!("{variable}={expression}"),
                            None => expression,
                        };
                        let limits = Limits::new().with_max_work(10_000_000);
                        let outcome = run(&mut session, &request, &mut context(limits));
                        let is_value = matches!(outcome.result(), Ok(Settled::Value(_)));
                        let kind = outcome.result().as_ref().err().map(Error::kind);
                        (is_value, kind, shown(&outcome))
                    };
                    let named = line(shape.replace('N', name));
                    let called = line(shape.replace('N', &format!("id({name})")));
                    compared += 1;
                    values += u64::from(named.0);
                    if named != called {
                        // Another operand does not take the call.
                        let is_input = place.is_none() && called.1 == Some(SYNTAX);
                        if !is_input {
                            assert_eq!(shape, "N", "{}: {named:?} {called:?}", meta.name());
                            apart.insert(meta.name());
                        }
                    }
                }
            }
        }
    }
    assert!(compared >= 9_000 && values >= 500, "{compared} {values}");
    let apart: Vec<_> = apart.into_iter().collect();
    assert_eq!(
        apart,
        [
            "alg-root",
            "complex-root",
            "complex-roots",
            "refine",
            "simplify"
        ]
    );
}

/// A session with functions and names of several kinds for the operands beside calls.
fn with_names() -> Session {
    let mut session = with(&[SQ, ID, OPEN, "fn two(s) = 2"]);
    let ring = [("variables", "x, y"), ("monomial_order", "lex")];
    let ends = [("real_lower", "1"), ("real_upper", "2")];
    for (name, request) in [
        ("k", request("fexpr", "0*log(x)", &[])),
        ("m", request("fexpr", "1 + 0*log(x)", &[])),
        ("b", request("ball", "16", &ends)),
        ("p", request("mpoly", "x*y + 1", &ring)),
        (
            "g",
            request("field-element", "a + 1", &[("field", "field(x^2 + 1, 1)")]),
        ),
        ("r", request("literal", "t + 1", &[])),
        ("u", request("literal", "3", &[])),
        ("zero", request("literal", "0", &[])),
    ] {
        bind(&mut session, name, request);
    }
    session
}

const APPROX: Roles = &[
    ("precision", "20"),
    ("scope", "-"),
    ("binding", "x = 0"),
    ("binding", "y = -1"),
    ("binding", "t = 2"),
];

// All that is not in a call means what it does without one: the domain of what stands
// beside a call, `undefined`, and the names of every kind that the operand takes.
#[test]
fn the_rest_of_an_operand_with_a_call_means_what_it_does_without_one() {
    let session = &mut with_names();
    let ring: Roles = &[("variables", "x, y"), ("monomial_order", "lex")];
    // By the operand with calls and the one with what they stand for.
    let functions = [
        (
            "piecewise(y > 0, sq(1), 0*log(x))",
            "piecewise(y > 0, 1, 0*log(x))",
        ),
        (
            "piecewise(y > 0, 7 + 0*log(x), sq(1))",
            "piecewise(y > 0, 7 + 0*log(x), 1)",
        ),
        (
            "piecewise(true, sq(1) + 0*log(x), 2)",
            "piecewise(true, 1 + 0*log(x), 2)",
        ),
        (
            "piecewise(0*log(x) == 0, sq(1), sq(2))",
            "piecewise(0*log(x) == 0, 1, 4)",
        ),
        (
            "piecewise(x > 0, sq(x), undefined)",
            "piecewise(x > 0, x^2, undefined)",
        ),
        (
            "piecewise(x > 0, undefined, sq(x))",
            "piecewise(x > 0, undefined, x^2)",
        ),
        ("piecewise(x > 0, sq(1), k)", "piecewise(x > 0, 1, k)"),
        (
            "piecewise(defined(k), sq(1), 2)",
            "piecewise(defined(k), 1, 2)",
        ),
        ("piecewise(k == 0, sq(y), 2)", "piecewise(k == 0, y^2, 2)"),
        ("piecewise(y > 0, sq(1), p)", "piecewise(y > 0, 1, p)"),
        ("piecewise(y > 0, sq(1), g)", "piecewise(y > 0, 1, g)"),
        (
            "derivative(sq(x) + 0*log(x), t, 0)",
            "derivative(x^2 + 0*log(x), t, 0)",
        ),
        (
            "derivative(sq(t), t, 1 + 0*log(x))",
            "derivative(t^2, t, 1 + 0*log(x))",
        ),
        (
            "derivative(sq(t), t, zero + 0*log(x))",
            "derivative(t^2, t, zero + 0*log(x))",
        ),
        ("derivative(sq(t)*k, t, 1)", "derivative(t^2*k, t, 1)"),
        ("derivative(sq(t)*k, t, sq(1))", "derivative(t^2*k, t, 1)"),
        ("derivative(sq(s)*r, s, 1)", "derivative(s^2*r, s, 1)"),
        ("derivative(sq(t)*p, t, 1)", "derivative(t^2*p, t, 1)"),
        (
            "derivative(derivative(sq(t), t, 1)*sq(t), t, 1)",
            "derivative(derivative(t^2, t, 1)*t^2, t, 1)",
        ),
        (
            "derivative(piecewise(t > 0, sq(t), t), t, 1)",
            "derivative(piecewise(t > 0, t^2, t), t, 1)",
        ),
        // The variable has a value, which the call does not show, also with a condition.
        ("derivative(sq(u), u, 1)", "derivative(u^2, u, 1)"),
        ("derivative(sq(m), m, 1)", "derivative(m^2, m, 1)"),
        ("derivative(sq(u), u, u - 1)", "derivative(u^2, u, u - 1)"),
        ("derivative(sq(u), u, zero)", "derivative(u^2, u, zero)"),
        (
            "derivative(derivative(sq(u), u, 1)*sq(u), u, 1)",
            "derivative(derivative(u^2, u, 1)*u^2, u, 1)",
        ),
        (
            "derivative(substitute(sq(u), u = 5), u, 1)",
            "derivative(substitute(u^2, u = 5), u, 1)",
        ),
        (
            "substitute(derivative(sq(u), u, 1), u = y)",
            "substitute(derivative(u^2, u, 1), u = y)",
        ),
        (
            "substitute(sq(t), t = 0*log(x))",
            "substitute(t^2, t = 0*log(x))",
        ),
        ("substitute(sq(t)*k, t = y)", "substitute(t^2*k, t = y)"),
        ("substitute(sq(t)*k, t = k)", "substitute(t^2*k, t = k)"),
        (
            "substitute(sq(t) + t*s, t = s, s = sq(t))",
            "substitute(t^2 + t*s, t = s, s = t^2)",
        ),
        (
            "piecewise(defined(piecewise(k == 0, sq(1), 2)), 1, 2)",
            "piecewise(defined(piecewise(k == 0, 1, 2)), 1, 2)",
        ),
    ];
    let binding: Roles = &[("binding", "x = 0")];
    let scope: Roles = &[("property", "real"), ("scope", "-")];
    let series: Roles = &[("center", "0"), ("order", "3")];
    let mut values = 0;
    let mut same = |operation: &str, roles: Roles, called: &str, written: &str| {
        let mut lines = [called, written].map(|input| {
            let limits = Limits::new().with_max_work(10_000_000);
            let request = request(operation, input, roles);
            let outcome = run(session, &request, &mut context(limits));
            values += u64::from(matches!(outcome.result(), Ok(Settled::Value(_))));
            match outcome.result() {
                Ok(_) => shown(&outcome),
                Err(error) => format!("{:?} {:?}", error.kind(), frames(error)),
            }
        });
        let [called_line, written_line] = &mut lines;
        assert_eq!(
            called_line, written_line,
            "{operation}: {called} and {written}"
        );
    };
    for (called, written) in functions {
        for (operation, roles) in [
            ("fexpr", &[][..]),
            ("approx", APPROX),
            ("f-subs", binding),
            ("f-ask", scope),
            ("f-diff", &[]),
            ("f-series", series),
        ] {
            same(operation, roles, called, written);
        }
    }
    for (called, written) in [
        ("piecewise(x == 0, sq(1), b)", "piecewise(x == 0, 1, b)"),
        ("piecewise(x > 0, sq(1), b)", "piecewise(x > 0, 1, b)"),
        ("derivative(sq(t)*b, t, 1)", "derivative(t^2*b, t, 1)"),
    ] {
        same("approx", APPROX, called, written);
    }
    for (called, written) in [
        ("piecewise(true, p, sq(1))", "p + 0"),
        ("piecewise(true, id(p), 1)", "p + 0"),
        ("piecewise(true, sq(x)*p, 1)", "x^2*p"),
    ] {
        same("mpoly", ring, called, written);
    }
    for (called, written) in [
        ("[piecewise(x > 0, sq(x), 1)]", "[piecewise(x > 0, x^2, 1)]"),
        (
            "[derivative(sq(u), u, 1), sq(u)]",
            "[derivative(u^2, u, 1), u^2]",
        ),
    ] {
        same("literal", &[], called, written);
    }
    assert!(values >= 250, "{values}");
}

// Where no value can be had without mistaking a symbol for a variable, there is none, and
// another name of the variable avoids it.
#[test]
fn a_variable_that_is_a_symbol_of_a_value_is_not_supported() {
    let session = &mut with_names();
    for (input, other) in [
        // The value of a name in the argument, and beside the call.
        ("derivative(sq(t*r), t, 1)", "derivative(sq(s*r), s, 1)"),
        ("derivative(sq(t)*r, t, 1)", "derivative(sq(s)*r, s, 1)"),
        ("substitute(sq(t)*r, t = 2)", "substitute(sq(s)*r, s = 2)"),
        // The value in a condition and in an order that decide which call runs.
        (
            "derivative(piecewise(r == 2, sq(t), 1), t, 1)",
            "derivative(piecewise(r == 2, sq(s), 1), s, 1)",
        ),
        (
            "substitute(derivative(sq(s), s, r - t), t = 2)",
            "substitute(derivative(sq(s), s, r - t), y = 2)",
        ),
    ] {
        for operation in ["fexpr", "simplify"] {
            let found = error(session, operation, input, &[]);
            assert_eq!(found.kind(), UNSUPPORTED, "{operation} {input}: {found:?}");
            assert_eq!(frames(&found), [(operation, 0)], "{input}");
            value(session, operation, other, &[]);
        }
    }
    // A variable that has a value has it in the order too, where `w` has its symbol.
    let later = &mut with(&[SQ]);
    bind(later, "w", request("fexpr", "0*log(u)", &[]));
    bind(later, "u", request("literal", "3", &[]));
    let found = error(later, "fexpr", "derivative(sq(u), u, 1 + w)", &[]);
    assert_eq!(found.kind(), UNSUPPORTED);
    for input in ["derivative(u^2, u, 1 + w)", "derivative(sq(t), t, 1 + w)"] {
        value(later, "fexpr", input, &[]);
    }
    // The symbols of a function value are not known in an argument there, whatever the
    // variable is.
    for input in ["derivative(id(k)*t, t, 1)", "derivative(id(k)*s, s, 1)"] {
        let found = error(session, "fexpr", input, &[]);
        assert_eq!(found.kind(), UNSUPPORTED, "{input}");
    }
    value(session, "fexpr", "derivative(k*id(s), s, 1)", &[]);
}

// A `derivative` and a `substitute` bind their variable in the calls of their first
// operand, so what the session assumes about the symbol of that name outside decides no
// `if` there: it ends as in a session without facts. All other facts are used, and so are
// those about this symbol in the values that it gets and in the order.
#[test]
fn a_fact_about_a_bound_variable_decides_nothing_in_a_call() {
    let sessions = [true, false].map(|has_facts| {
        let mut session = with(&[
            SQ,
            "fn a(u) := { if u > 0 then { u } else { 0 - u } }",
            "fn h(u) := { if u == 0 then { 0 } else { u } }",
            "fn b(u) := { let v = call a(u); v + 1 }",
            "fn own(u) := { let v = derivative(a(t), t, 1); v + u }",
            "fn mapped(u) := { let s = 0; for k in run iter-map(run iter-list([u, 1]), a) \
             do { let s = s + k }; s }",
            "fn above(u) := { if u > 0 then { true } else { false } }",
            "fn kept(u) := { let s = 0; for k in run iter-filter(run iter-list([u, 1]), \
             above) do { let s = s + k }; s }",
            "fn ball(u) := { run approx(piecewise(u > 0, 1, 2), 20) }",
        ]);
        bind(&mut session, "r", request("literal", "t + 1", &[]));
        bind(&mut session, "e", request("literal", "s + 1", &[]));
        bind(&mut session, "n", request("literal", "3", &[]));
        if has_facts {
            let facts = "t: positive, s: positive, n: positive, o: zero";
            value(&mut session, "assume", facts, &[]);
        }
        session
    });
    let [session, without] = &mut { sessions };
    for (operation, input) in [
        ("simplify", "substitute(a(t), t = 0 - 2)"),
        ("simplify", "derivative(a(t), t, 1)"),
        ("simplify", "derivative(h(o), o, 1)"),
        ("fexpr", "substitute(a(t), t = 0 - 2)"),
        ("fexpr", "derivative(h(o), o, 1)"),
        ("simplify", "substitute(b(t), t = 0 - 2)"),
        ("simplify", "substitute(mapped(t), t = 0 - 2)"),
        ("simplify", "substitute(kept(t), t = 0 - 2)"),
        // Two that bind, the facts about both of which are not used.
        ("simplify", "derivative(substitute(a(t)*s, t = s), s, 1)"),
        ("simplify", "derivative(substitute(sq(t), t = a(s)), s, 1)"),
        ("simplify", "derivative(substitute(a(s)*t, t = 2), s, 1)"),
        // A variable with a value, which its name does not stand for there.
        ("simplify", "substitute(a(n), n = 0 - 2)"),
        ("simplify", "derivative(a(n), n, 1)"),
        // The body of a function and a program bind in the same way.
        ("simplify", "own(1)"),
        ("call", "call own(1)"),
        ("program", "{ let v = substitute(a(t), t = 0 - 2); v }"),
        ("program", "{ let v = derivative(h(o), o, 1); v }"),
    ] {
        for session in [&mut *session, &mut *without] {
            let request = request(operation, input, &[]);
            let outcome = run(session, &request, &mut context(Limits::new()));
            assert_eq!(shown(&outcome), "Undecided", "{operation} {input}");
        }
    }
    for (operation, called, written) in [
        ("simplify", "a(t)", "t"),
        ("simplify", "mapped(t) + kept(t)", "2*t + 2"),
        ("simplify", "a(r)", "t + 1"),
        (
            "simplify",
            "substitute(a(e)*t, t = 2)",
            "substitute((s + 1)*t, t = 2)",
        ),
        (
            "simplify",
            "substitute(a(s)*t, t = a(t))",
            "substitute(s*t, t = t)",
        ),
        (
            "simplify",
            "derivative(sq(t), t, h(o) + 1)",
            "derivative(t^2, t, 1)",
        ),
        ("fexpr", "derivative(sq(t), t, a(t) - t)", "t^2"),
        ("fexpr", "derivative(a(t), t, h(o))", "t"),
        ("simplify", "a(n)", "3"),
        ("program", "{ a(t) }", "{ t }"),
    ] {
        let called = value(session, operation, called, &[]);
        assert_eq!(called, value(session, operation, written, &[]), "{written}");
    }
    let found = error(session, "simplify", "substitute(a(r), t = 2)", &[]);
    assert_eq!(found.kind(), UNSUPPORTED);
    // An `approx` in a function needs a number for every symbol, whatever is assumed.
    for session in [session, without] {
        for input in ["ball(t)", "substitute(ball(t), t = 2)"] {
            let found = error(session, "simplify", input, &[]);
            let unknown = ErrorKind::Fault(FaultKind::UnknownSymbol);
            assert_eq!(found.kind(), unknown, "{input}");
        }
    }
}

/// The symbols that the operation of `request` has a variable, a ring or a left side for.
fn symbols_of(request: &Request) -> Vec<String> {
    let meta = operation(&request.operation).unwrap();
    let mut symbols = Vec::new();
    if meta.reads_variable() {
        symbols.push(request.variable.clone());
    }
    for operand in &request.operands {
        let role = meta.roles().iter().find(|role| role.name() == operand.role);
        let names = match role.map(|role| role.start_symbol()) {
            Some("symbols") => operand.text.as_str(),
            Some("binding") => operand.text.split('=').next().unwrap(),
            _ => continue,
        };
        symbols.extend(names.split(',').map(|name| name.trim().to_owned()));
    }
    symbols
}

// An operation binds its variable, the variables of its ring or the left sides of a
// `subs` in the operands that are expressions in them. What the session assumes about the
// symbols of these names decides no `if` there, and everywhere else it does.
#[test]
fn an_operation_binds_its_own_symbols_in_the_calls_of_its_operands() {
    let (mut inputs, mut roles) = (BTreeSet::new(), BTreeSet::new());
    let (mut others, mut numbers) = (BTreeSet::new(), BTreeSet::new());
    for row in requests::forms().iter().chain(&requests::REQUESTS) {
        let (base, _) = requests::request(row);
        let Some(meta) = operation(&base.operation) else {
            continue;
        };
        for symbol in symbols_of(&base) {
            let session = &mut with(&[OPEN]);
            value(session, "assume", &format!("{symbol}: positive"), &[]);
            let call = format!("open({symbol})");
            let mut is_undecided = |request: &Request| {
                let outcome = run(session, request, &mut context(Limits::new()));
                matches!(outcome.result(), Ok(Settled::State(_)))
            };
            let mut request = base.clone();
            request.input.clone_from(&call);
            let found = if is_undecided(&request) {
                &mut inputs
            } else {
                &mut others
            };
            found.insert(meta.name());
            for (position, operand) in base.operands.iter().enumerate() {
                let role = meta.roles().iter().find(|role| role.name() == operand.role);
                if !role.is_some_and(|role| matches!(role.start_symbol(), "input" | "binding")) {
                    continue;
                }
                let mut request = base.clone();
                request.operands[position].text = match operand.text.split_once('=') {
                    Some((name, _)) => format!("{name}= {call}"),
                    None => call.clone(),
                };
                let found = if is_undecided(&request) {
                    &mut roles
                } else {
                    &mut numbers
                };
                found.insert((meta.name(), operand.role.clone()));
            }
        }
    }
    // In some rows the request fails at another operand.
    let others: Vec<_> = others.difference(&inputs).copied().collect();
    let numbers: BTreeSet<_> = numbers.difference(&roles).cloned().collect();
    let inputs: Vec<_> = inputs.into_iter().collect();
    assert_eq!(
        inputs,
        [
            "alg-at",
            "alg-root",
            "apart",
            "at",
            "complex-at",
            "complex-root",
            "complex-roots",
            "compose",
            "count-roots",
            "diff",
            "discriminant",
            "divrem",
            "expand",
            "f-diff",
            "f-series",
            "factor",
            "gcd",
            "gcdex",
            "mdiff",
            "mdiv",
            "mfactor",
            "mgcd",
            "mp-at",
            "mpoly",
            "msubs",
            "number-field",
            "rat-diff",
            "refine",
            "resultant",
            "roots",
            "squarefree",
            "subs",
        ]
    );
    // Those with a condition for input take no call, the input of a minimal polynomial is a
    // number, `f-subs` and `approx` check the facts with the values, and `session-set` runs
    // an operation without a variable here.
    assert_eq!(
        others,
        [
            "approx",
            "complex-minpoly",
            "f-subs",
            "ineq",
            "minpoly",
            "poly-ring",
            "rel-and",
            "rel-not",
            "rel-or",
            "session-set",
        ]
    );
    let pairs = |found: BTreeSet<(&'static str, String)>| {
        let pairs = found.into_iter();
        pairs
            .map(|(operation, role)| format!("{operation} {role}"))
            .collect::<Vec<_>>()
    };
    assert_eq!(
        pairs(roles),
        [
            "compose inner",
            "divrem divisor",
            "gcd right",
            "gcdex right",
            "mdiv divisor",
            "mgcd right",
            "msubs binding",
            "resultant right",
        ]
    );
    assert_eq!(
        pairs(numbers),
        [
            "alg-at point",
            "alg-root index",
            "approx binding",
            "at point",
            "complex-at point",
            "complex-root index",
            "count-roots lower",
            "count-roots upper",
            "f-diff order",
            "f-series center",
            "f-series order",
            "f-subs binding",
            "mp-at value",
            "number-field embedding",
            "refine width",
            "subs binding",
        ]
    );
}

// The names before the `=` are looked at before their entries are read. An entry without
// a name there binds none, and its error is the one that it has without a fact about `t`
// in an input without a call.
#[test]
fn a_binding_that_is_wrong_fails_when_it_is_read() {
    let session = &mut with(&[OPEN]);
    value(session, "assume", "t: positive, u: positive", &[]);
    let mut shown_for = |input: &str, bindings: &[&str]| {
        let roles: Vec<_> = bindings.iter().map(|text| ("binding", *text)).collect();
        let request = request("subs", input, &roles);
        shown(&run(session, &request, &mut context(Limits::new())))
    };
    for binding in [
        "t",
        "",
        "= 2",
        "t, u = 2",
        "t + u = 2",
        "2 = t",
        "pi = 2",
        "t < 2",
    ] {
        let written = shown_for("t", &[binding]);
        assert!(written.contains("InvalidBinding"), "{binding}: {written}");
        assert_eq!(shown_for("open(t)", &[binding]), written, "{binding}");
    }
    // With a name on the left the call is that of a symbol without a fact.
    for bindings in [
        &["t = 2"][..],
        &[" \t t\n= 2"],
        &["u = 2", "t = 2"],
        &["t = 2", "t = 3"],
        &["t = "],
        &["t == 2"],
    ] {
        assert_eq!(shown_for("open(t)", bindings), "Undecided", "{bindings:?}");
    }
}

// A right side can use the fact about a symbol that is replaced as well. This symbol in the
// answer is the one outside, so the answer has the fact, as with a stored function value.
#[test]
fn the_answer_names_the_facts_that_a_right_side_has_used() {
    let sign = "fn sg(u) := { if u > 0 then { 1 } else { 2 } }";
    let session = &mut with(&[SQ, sign]);
    value(session, "assume", "u: negative", &[]);
    bind(session, "p", request("fexpr", "sg(u)", &[]));
    bind(session, "q", request("fexpr", "0 - sg(u)", &[]));
    for (bindings, written) in [
        (["t = sg(u)", "u = 0 - sg(u)"], "4\ttrue\tu: negative"),
        (["t = p", "u = q"], "4\ttrue\tu: negative"),
        (["t = sg(u)", "u = 0 - 5"], "7\ttrue\tu: negative"),
        (["t = sg(w)", "u = 0 - 5"], "Undecided"),
        // Without a call nothing has used the fact.
        (["t = 2", "u = 0 - 2"], "4\ttrue\t-"),
        (["t = u", "u = 0 - 2"], "2 + u\ttrue\t-"),
    ] {
        let roles = bindings.map(|text| ("binding", text));
        let request = request("f-subs", "t - u", &roles);
        let found = shown(&run(session, &request, &mut context(Limits::new())));
        let found = found.trim_start_matches("function-value\t");
        assert_eq!(found, written, "{bindings:?}");
    }
    let absolute = "fn a(u) := { if u > 0 then { u } else { 0 - u } }";
    let session = &mut with(&[absolute]);
    value(session, "assume", "t: positive", &[]);
    let roles = [("binding", "w = a(t)"), ("binding", "t = 1")];
    let found = value(session, "f-subs", "w - t", &roles);
    assert_eq!(found, "function-value\t-1 + t\ttrue\tt: positive");
}

// What an operation gave with a fact about its own symbol was wrong at the values that the
// fact leaves out.
#[test]
fn a_fact_about_the_variable_of_an_operation_is_not_used() {
    let definitions = [
        SQ,
        "fn a(u) := { if u > 0 then { u } else { 0 - u } }",
        "fn h(u) := { if u == 0 then { 0 } else { u } }",
    ];
    let session = &mut with(&definitions);
    bind(session, "q", request("literal", "t + 1", &[]));
    let facts = "t: positive, s: zero, z: negative";
    value(session, "assume", facts, &[]);
    let ring = ("variables", "t, s");
    let order = ("monomial_order", "lex");
    for (operation, variable, input, roles) in [
        ("subs", "x", "a(t)", &[("binding", "t = 0 - 2")][..]),
        ("subs", "x", "a(q)", &[("binding", "t = 0 - 2")]),
        (
            "subs",
            "x",
            "w*h(s)",
            &[("binding", " w = 2"), ("binding", " s = 3")],
        ),
        (
            "msubs",
            "x",
            "a(t)",
            &[ring, order, ("binding", "t = 0 - 2")],
        ),
        ("at", "t", "a(t)", &[("point", "0 - 2")]),
        ("compose", "s", "s + 1", &[("inner", "h(s)")]),
        ("diff", "s", "h(s)", &[]),
        ("f-diff", "s", "h(s)", &[]),
        ("f-diff", "s", "h(s)", &[("scope", "s: real")]),
        ("f-series", "t", "a(t)", &[("center", "-2"), ("order", "2")]),
        ("roots", "s", "h(s) - 1", &[]),
        ("factor", "s", "h(s)^2 - 1", &[]),
        ("gcd", "s", "s^2 + s", &[("right", "h(s)")]),
        ("mfactor", "x", "h(s)^2 - t", &[ring, order]),
        (
            "session-set",
            "x",
            "a(t)",
            &[
                ("name", "n"),
                ("operation", "subs"),
                ("binding", "t = 0 - 2"),
            ],
        ),
        (
            "session-set",
            "s",
            "h(s)",
            &[("name", "n"), ("operation", "diff")],
        ),
    ] {
        let mut request = request(operation, input, roles);
        request.variable = variable.to_owned();
        let outcome = run(session, &request, &mut context(Limits::new()));
        assert_eq!(shown(&outcome), "Undecided", "{operation} {input}");
    }
    for (operation, called, roles, written) in [
        // The facts about other symbols, and about those of these names outside.
        ("subs", "a(t)*w", &[("binding", "w = a(z)")][..], "-t*z"),
        ("subs", "t + 1", &[("binding", "t = a(t)")], "1 + t"),
        ("subs", "t + h(s)", &[("binding", "t = 2")], "2"),
        ("simplify", "a(t) + h(s)", &[], "t"),
        // A call that asks for no fact.
        ("subs", "sq(t)", &[("binding", "t = 0 - 2")], "4"),
        ("diff", "sq(x)", &[], "2*x"),
        // Here a fact is checked with the value of the name.
        (
            "f-subs",
            "a(t)",
            &[("binding", "t = 2")],
            "function-value\t2\ttrue\ts: zero, z: negative",
        ),
        (
            "f-subs",
            "a(t)",
            &[("binding", "t = w")],
            "function-value\tw\tis_positive(w)\ts: zero, z: negative",
        ),
    ] {
        assert_eq!(value(session, operation, called, roles), written);
    }
    let binding = ("binding", "t = 0 - 2");
    for (operation, roles) in [
        ("f-subs", &[binding][..]),
        ("approx", &[("precision", "20"), ("scope", "-"), binding]),
    ] {
        let found = error(session, operation, "a(t)", roles);
        let outside = ErrorKind::Fault(FaultKind::OutsideDomain);
        assert_eq!(found.kind(), outside, "{operation}");
    }
    let closed = [("order", "a(t) - t + 1")];
    let request = request("f-diff", "sq(x)", &closed);
    let outcome = run(session, &request, &mut context(Limits::new()));
    assert!(shown(&outcome).starts_with("function-value\t2*x\t"));
}

// A call gives a value, and that of an argument has lost what its expression says of its
// domain, as the value of a name has.
#[test]
fn an_argument_and_a_body_keep_no_domain() {
    let session = &mut with(&[SQ, "fn nought(x) = 0*log(x)"]);
    bind(session, "n", request("literal", "0*log(x)", &[]));
    for (input, condition) in [
        ("sq(0*log(x))", "true"),
        ("n^2", "true"),
        ("nought(x)", "true"),
        ("(0*log(x))^2", "x != 0"),
        ("sq(0) + 0*log(x)", "x != 0"),
    ] {
        let expected = format!("function-value\t0\t{condition}\t-");
        assert_eq!(value(session, "fexpr", input, &[]), expected, "{input}");
    }
}

// The call of a branch that is not chosen does not run, and neither does one behind a
// condition that has a fault, which is that of the operand. So is the fault of an order.
#[test]
fn a_call_that_is_not_reached_does_not_run() {
    let session = &mut with(&[SQ, BAD, OPEN]);
    for operation in ["simplify", "fexpr"] {
        for (called, written) in [
            ("piecewise(true, 1, bad(0))", "1"),
            ("piecewise(false, open(x), sq(2))", "4"),
            ("piecewise(true, sq(3), root(open(x) - t^2, 1))", "9"),
            (
                "piecewise(true, piecewise(false, bad(0), 1), derivative(open(t), t, 1))",
                "1",
            ),
        ] {
            let called = value(session, operation, called, &[]);
            assert_eq!(called, value(session, operation, written, &[]));
        }
        for (input, kind) in [
            ("piecewise(1/0 > 0, open(x), 1)", FaultKind::DivisionByZero),
            ("derivative(sq(t), t, 1/0)", FaultKind::DivisionByZero),
            (
                "derivative(root(sq(t) - 2, 1), t, 1)",
                FaultKind::Unsupported,
            ),
        ] {
            let found = error(session, operation, input, &[]);
            assert_eq!(found.kind(), ErrorKind::Fault(kind), "{operation} {input}");
            assert_eq!(found.span(), None, "{operation} {input}");
        }
    }
}

// Where the input is a function value that an operation builds once it has read its
// operands, the calls in the input run then, so a fault of a later operand comes first.
// In every other operation they run where the operand is read.
#[test]
fn a_call_runs_when_the_value_of_its_operand_is_found() {
    let session = &mut with(&[BAD]);
    let cases: [(&str, Roles, Roles, u64); 8] = [
        ("fexpr", &[("scope", "x: positive")], &[("scope", "(")], 1),
        (
            "f-refine",
            &[("scope", "x: positive")],
            &[("scope", "(")],
            1,
        ),
        (
            "f-ask",
            &[("property", "real")],
            &[("property", "real"), ("scope", "(")],
            2,
        ),
        ("f-diff", &[("order", "1")], &[("order", "(")], 1),
        (
            "f-series",
            &[("center", "0"), ("order", "2")],
            &[("center", "0"), ("order", "(")],
            2,
        ),
        (
            "f-subs",
            &[("binding", "x = 1")],
            &[("binding", "x = (")],
            1,
        ),
        (
            "approx",
            &[("precision", "20"), ("scope", "-")],
            &[("precision", "20"), ("scope", "(")],
            2,
        ),
        // One that reads its operands in their order.
        ("gcd", &[("right", "x")], &[("right", "(")], 0),
    ];
    for (operation, roles, broken, index) in cases {
        let found = error(session, operation, "x + bad(0)", roles);
        assert_eq!(found.kind(), DIVISION, "{operation}: {found:?}");
        assert_eq!((found.span(), frames(&found)), (None, vec![(operation, 0)]));
        let found = error(session, operation, "x + bad(0)", broken);
        let kind = if index == 0 { DIVISION } else { SYNTAX };
        assert_eq!(found.kind(), kind, "{operation}: {found:?}");
        assert_eq!(frames(&found), [(operation, index)], "{operation}");
    }
}

// A fault in a call or of its value has the index of the operand and no span, also where
// a part of the text without a call is at fault.
#[test]
fn an_error_of_an_operand_with_a_call_has_no_span() {
    let session = &mut with(&[SQ, BAD, PAIR]);
    for (operation, input, roles, kind, index) in [
        ("eval", "1 + bad(0)", &[][..], DIVISION, 0),
        ("eval", "sq(2) + 1/0", &[], DIVISION, 0),
        ("eval", "1/(sq(3) - 9)", &[], DIVISION, 0),
        ("eval", "1 + pair(1)", &[], UNSUPPORTED, 0),
        ("gcd", "x", &[("right", "bad(0)")], DIVISION, 1),
        ("literal", "[1, bad(0)]", &[], DIVISION, 0),
        ("subs", "x", &[("binding", "x = bad(0)")], DIVISION, 1),
    ] {
        let found = error(session, operation, input, roles);
        assert_eq!(found.kind(), kind, "{input}: {found:?}");
        assert_eq!(found.span(), None, "{input}: {found:?}");
        assert_eq!(frames(&found), [(operation, index)], "{input}");
    }
}

// The seed, the label, the bounds and the number of integers can be calls, and so can the
// stream and the list. The name of the generator is a word and takes none.
#[test]
fn the_operands_of_random_streams_take_calls() {
    let session = &mut with(&[SQ, ID, PAIR, OPEN]);
    bind(session, "r", request("rand-stream", "9", &[]));
    bind(session, "l", request("literal", "[2, 3]", &[]));
    for (operation, called, written) in [
        ("rand-stream", ("sq(3)", &[][..]), ("9", &[][..])),
        (
            "rand-fork",
            ("id(r)", &[("label", "sq(2)")]),
            ("r", &[("label", "4")]),
        ),
        (
            "rand-int",
            (
                "id(r)",
                &[("low", "id(1)"), ("high", "sq(9)"), ("count", "sq(2) - 1")],
            ),
            ("r", &[("low", "1"), ("high", "81"), ("count", "3")]),
        ),
        (
            "rand-permute",
            ("pair(2)", &[("stream", "id(r)")]),
            ("l", &[("stream", "r")]),
        ),
    ] {
        let called = value(session, operation, called.0, called.1);
        let written = value(session, operation, written.0, written.1);
        assert_eq!(called, written, "{operation}");
    }
    for (operation, input, roles) in [
        ("rand-stream", "open(x)", &[][..]),
        ("rand-fork", "r", &[("label", "open(x)")]),
        ("rand-int", "r", &[("low", "open(x)"), ("high", "6")]),
        ("rand-int", "r", &[("low", "1"), ("high", "open(x)")]),
        (
            "rand-int",
            "r",
            &[("low", "1"), ("high", "6"), ("count", "open(x)")],
        ),
        ("rand-permute", "[1, open(x)]", &[("stream", "r")]),
        ("rand-permute", "[1, 2]", &[("stream", "open(x)")]),
    ] {
        let outcome = run(
            session,
            &request(operation, input, roles),
            &mut context(Limits::new()),
        );
        assert_eq!(
            shown(&outcome),
            "Undecided",
            "{operation} {input} {roles:?}"
        );
    }
    let algorithm = &[("algorithm", "id(chacha20)")];
    assert_eq!(error(session, "rand-stream", "9", algorithm).kind(), SYNTAX);
}

// A call that ends in a state ends the operation in it. The session is as before, also
// after `session-set`, and the operations that keep a value keep none.
#[test]
fn a_call_that_ends_in_a_state_ends_the_operation() {
    let session = &mut with(&[OPEN, SQ]);
    let version = session.version();
    for (operation, input, roles) in [
        ("eval", "1 + open(x)", &[][..]),
        ("literal", "[1, open(x)]", &[]),
        ("fexpr", "open(x)", &[("scope", "x: real")]),
        ("gcd", "x", &[("right", "x + open(y)")]),
        (
            "approx",
            "sq(open(x))",
            &[("precision", "20"), ("scope", "-")],
        ),
        (
            "session-set",
            "1 + open(x)",
            &[("name", "n"), ("operation", "eval")],
        ),
    ] {
        let c = &mut context(Limits::new());
        let outcome = run(session, &request(operation, input, roles), c);
        assert_eq!(shown(&outcome), "Undecided", "{operation}: {outcome:?}");
        assert_eq!(outcome.committed_context_version(), None, "{operation}");
        assert_eq!(c.retained(), kalyx::context::Storage::ZERO, "{operation}");
        assert_eq!(session.version(), version, "{operation}");
    }
    assert_eq!(
        error(session, "session-get", "", &[("name", "n")]).kind(),
        ErrorKind::Fault(FaultKind::UnknownSymbol)
    );
    // An error of an operand that is read before comes first, and the state before one
    // of an operand after it.
    assert_eq!(
        error(session, "gcd", "(", &[("right", "open(x)")]).kind(),
        SYNTAX
    );
    let gcd = request("gcd", "open(x)", &[("right", "(")]);
    let outcome = run(session, &gcd, &mut context(Limits::new()));
    assert_eq!(shown(&outcome), "Undecided");

    // `define` keeps the value that the name had.
    bind(session, "n", request("eval", "7", &[]));
    let version = session.version();
    let request = request("eval", "open(x)", &[]).with_context_version(version);
    let outcome = session.define("n", &request, &mut context(Limits::new()));
    assert_eq!(shown(&outcome), "Undecided");
    assert_eq!(outcome.committed_context_version(), None);
    assert_eq!(session.version(), version);
    assert_eq!(value(session, "simplify", "n", &[]), "7");
}

// The bounds of a ball and the tolerances of a precision are expressions, and can have a
// call, and so can the end points of a ball in a `binding`, but for one with a comma, and
// the tolerances in the whole text of the precision of `approx`.
#[test]
fn a_bound_and_a_tolerance_call_a_function() {
    let session = &mut with(&[SQ]);
    let bounds = |upper| vec![("real_lower", "1"), ("real_upper", upper)];
    let tolerance = |text| {
        vec![
            ("rounding", "nearest"),
            ("abs_tolerance", text),
            ("rel_tolerance", "0"),
        ]
    };
    for (operation, called, written) in [
        ("ball", bounds("sq(3)"), bounds("9")),
        ("precision", tolerance("1/sq(3)"), tolerance("1/9")),
    ] {
        let called = value(session, operation, "30", &called);
        let written = value(session, operation, "30", &written);
        assert_eq!(called, written, "{operation}");
    }
    let roles = |ball| [("precision", "20"), ("scope", "-"), ("binding", ball)];
    let written = value(session, "approx", "x + 1", &roles("x = [4, 4]"));
    let called = value(
        session,
        "approx",
        "x + 1",
        &roles("x = [sq(2), 2*sq(2) - 4]"),
    );
    assert_eq!(called, written);
    value(session, "fn", "fn add(x, y) = x + y", &[]);
    let found = error(session, "approx", "x", &roles("x = [add(1, 2), 9]"));
    assert_eq!(found.kind(), ErrorKind::Fault(FaultKind::InvalidBinding));

    let whole = |number| {
        format!(
            "bits: 40; rounding: nearest; abs: {number}; rel: 1; guards: 16..64; \
             iterations: 100"
        )
    };
    let mut line = |number| {
        let roles = [("precision", &*whole(number)), ("scope", "-")];
        value(session, "approx", "sqrt(2)", &roles)
    };
    assert_eq!(line("1/sq(3)"), line("1/9"));
}

// In an operand of a ring a call stands for its term, as a name in parentheses does, so
// its value can be of another ring.
#[test]
fn a_call_in_a_ring_is_an_expression() {
    let session = &mut with_names();
    let other = [("variables", "x, y, z"), ("monomial_order", "grevlex")];
    let found = error(session, "mpoly", "p", &other);
    assert_eq!(found.kind(), ErrorKind::Fault(FaultKind::VariableMismatch));
    let called = value(session, "mpoly", "id(p)", &other);
    assert_eq!(called, value(session, "mpoly", "(p)", &other));
}

// Where `input` reads an operand, `true` is a symbol, also as an argument, and a literal
// reads the truth value.
#[test]
fn the_word_true_is_what_the_operand_makes_of_it() {
    let session = &mut with(&[SQ, ID]);
    assert_eq!(value(session, "simplify", "sq(true)", &[]), "true^2");
    assert_eq!(
        value(session, "literal", "id(true)", &[]),
        "truth\ttrue\t-\t-"
    );
    assert_eq!(
        error(session, "literal", "sq(true)", &[]).kind(),
        UNSUPPORTED
    );
}

// The names that stand for the values of calls are none of the operand's own.
#[test]
fn a_name_of_the_operand_is_not_that_of_a_call() {
    let session = &mut with(&[SQ]);
    bind(session, "v0_1", request("eval", "5", &[]));
    for (input, expected) in [
        ("v0_1 + sq(2)", "9"),
        ("sq(v0_1) + v0_1", "30"),
        ("sq(2) + v1_1*0 + v0_1", "9"),
    ] {
        assert_eq!(value(session, "simplify", input, &[]), expected, "{input}");
    }
    assert_eq!(
        value(session, "simplify", "v0_3 + v1_3 + sq(z)", &[]),
        "v0_3 + v1_3 + z^2"
    );
}

/// The limits with one of them at a bound.
type At = fn(u64) -> Limits;

// Under every limit an operand with a call has its value or the error of the limit, also
// where the limit stops the finding of a condition or an order that decides what runs.
#[test]
fn a_limit_gives_an_error_and_no_other_value() {
    let session = &mut with_names();
    for input in [
        "derivative(sq(u) + u, u, id(zero) + (zero + 2 - 2)*y)",
        "derivative(sq(u) + u, u, id(zero) + 2)",
        "piecewise(id(zero) + 2 == 2, sq(u), undefined)",
        "derivative(piecewise(sq(u) > id(u)*u, 1, sq(u)*u), u, 1)",
    ] {
        let request = request("fexpr", input, &[]);
        let full = run(session, &request, &mut context(Limits::new()));
        assert!(
            matches!(full.result(), Ok(Settled::Value(_))),
            "{input}: {full:?}"
        );
        let full = shown(&full);
        let (mut values, mut errors) = (0, 0);
        let bounds: [(At, u64); 3] = [
            (|bound| Limits::new().with_max_nodes(bound), 400),
            (|bound| Limits::new().with_max_storage_bytes(bound), 6_000),
            (|bound| Limits::new().with_max_work(bound), 4_000),
        ];
        for (limits, end) in bounds {
            for bound in 0..end {
                let outcome = run(session, &request, &mut context(limits(bound)));
                if let Err(error) = outcome.result() {
                    let kind = error.kind();
                    assert_eq!(kind, ErrorKind::ResourceLimit, "{input} {bound}: {error:?}");
                    errors += 1;
                } else {
                    assert_eq!(shown(&outcome), full, "{input} {bound}");
                    values += 1;
                }
            }
        }
        assert!(values > 100 && errors > 100, "{input}: {values} {errors}");
    }
}

/// The work of `operation` on `input`.
fn work(session: &mut Session, operation: &str, input: &str) -> u64 {
    let c = &mut context(Limits::new());
    let outcome = run(session, &request(operation, input, &[]), c);
    assert!(outcome.result().is_ok(), "{input}: {outcome:?}");
    c.work_used()
}

// An operand costs more than in a session without a function only where its text has a
// `(`: one unit for each binding and the bytes of the names of the functions.
#[test]
fn an_operand_without_a_call_charges_the_names_at_most() {
    let bound = |definitions: &[&str]| {
        let mut session = Session::new();
        bind(&mut session, "a", request("eval", "3", &[]));
        for definition in definitions {
            value(&mut session, "fn", definition, &[]);
        }
        session
    };
    let (mut without, mut session) = (bound(&[]), bound(&[SQ, PAIR]));
    let fee = 3 + "sq".len() as u64 + "pair".len() as u64;
    for (operation, input, charged) in [
        ("simplify", "a + x^2", 0),
        ("simplify", "a", 0),
        ("literal", "[a, 1]", 0),
        ("simplify", "(a + x)^2", fee),
        ("literal", "[(a), sin(x)]", fee),
        ("fexpr", "sin(x)", fee),
        // A set is not read with the functions.
        ("set", "Icc(0, 1)", 0),
    ] {
        let before = work(&mut without, operation, input);
        assert_eq!(
            work(&mut session, operation, input),
            before + charged,
            "{input}"
        );
    }
    // Once no function is bound, nothing is charged.
    for name in ["sq", "pair"] {
        let outcome = run(
            &mut session,
            &request("session-clear", "", &[("name", name)]),
            &mut context(Limits::new()),
        );
        assert!(outcome.result().is_ok(), "{outcome:?}");
        assert_eq!(
            error(&mut session, "eval", &format!("{name}(3)"), &[]).kind(),
            SYNTAX
        );
    }
    let input = "(a + x)^2";
    assert_eq!(
        work(&mut session, "simplify", input),
        work(&mut without, "simplify", input)
    );
    // Nor once a name of a function is bound to another value.
    let mut session = bound(&[SQ]);
    bind(&mut session, "sq", request("eval", "4", &[]));
    bind(&mut without, "sq", request("eval", "4", &[]));
    assert_eq!(
        work(&mut session, "simplify", input),
        work(&mut without, "simplify", input)
    );
}

// Each call takes a frame, and the operand none.
#[test]
fn a_call_in_an_operand_takes_a_frame() {
    let session = &mut with(&[SQ, "fn two(x) = sq(x) + 1"]);
    for (input, frames) in [("(1 + 2)", 0), ("sq(1) + sq(2)", 1), ("two(sq(1))", 2)] {
        let limits = |frames| Limits::new().with_max_frames(frames);
        let request = request("eval", input, &[]);
        let outcome = run(session, &request, &mut context(limits(frames)));
        assert!(outcome.result().is_ok(), "{input}: {outcome:?}");
        if frames > 0 {
            let outcome = run(session, &request, &mut context(limits(frames - 1)));
            let found = outcome.result().as_ref().unwrap_err();
            let exceeded = found.exceeded().unwrap();
            assert_eq!(
                *exceeded.id(),
                LimitId::Field(LimitField::Frames),
                "{input}"
            );
        }
    }
}

// Nothing recurses with the nesting of calls, whose arguments are found before the frame
// of the function is opened.
#[test]
fn a_hundred_thousand_nested_calls_use_a_fixed_stack() {
    const LEVELS: usize = 100_000;
    let nested = || {
        let session = &mut with(&[ID, SQ]);
        let limits = Limits::new()
            .with_max_work(1 << 40)
            .with_max_input_bytes(1 << 24)
            .with_max_nodes(1 << 24)
            .with_max_storage_bytes(1 << 32)
            .with_max_depth(1 << 20)
            .with_max_frames(1);
        for (open, close) in [("id(", ")"), ("1 + id(", ")")] {
            let input = format!("{}x{}", open.repeat(LEVELS), close.repeat(LEVELS));
            let c = &mut context(limits);
            let outcome = run(session, &request("literal", &input, &[]), c);
            assert!(outcome.result().is_ok(), "{open}");
        }
    };
    let thread = std::thread::Builder::new().stack_size(512 * 1024);
    thread.spawn(nested).unwrap().join().unwrap();
}
