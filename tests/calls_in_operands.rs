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

// C48: the values of calls in an expression, in a literal and in a container of one.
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

// C49: without a session there is no function, and a call has as many arguments as the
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
    let (mut roles, mut taken, mut others) = (0, BTreeSet::new(), BTreeSet::new());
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
            let outcome = run(session, &request, &mut context(Limits::new()));
            let is_state = matches!(outcome.result(), Ok(Settled::State(_)));
            let start = role.start_symbol();
            let is_expression = matches!(start, "input" | "literal_input" | "binding");
            // In some rows the base request fails at an operand before this one.
            if is_state {
                assert!(is_expression, "{request:?}: {outcome:?}");
                roles += 1;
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
    assert!(roles >= 40, "{roles}");
    let others: Vec<_> = others.difference(&taken).copied().collect();
    assert_eq!(
        others,
        [
            "assume",
            "assumptions",
            "ball",
            "call",
            "contains",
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
// are read as before: a call there is a syntax error at its name.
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
    let values: [(&str, &str, &str, Roles); 24] = [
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
            "session-set" | "session-clear" | "assume" | "fn" | "program" | "call"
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
    let request = request("gcd", "open(x)", &[("right", "(")]);
    let outcome = run(session, &request, &mut context(Limits::new()));
    assert_eq!(shown(&outcome), "Undecided");
}

// The bounds of a ball and the tolerances of a precision are expressions, and can have a
// call, and so can the end points of a ball in a `binding`.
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
