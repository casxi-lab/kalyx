//! Unit tests of the operands that are, as a whole, the name of a stored value:
//! what each of them takes, what a name without a fitting value is there, how
//! the name is told from a text, and what is charged and checked for it. The last
//! two tests are of names inside a function expression: the storage of the balls
//! of `approx`, and stored function values next to their written texts.

use std::collections::BTreeSet;

use crate::assumptions::Assumptions;
use crate::coefficient::Rationals;
use crate::command::operands::terms::ball_of;
use crate::context::{Storage, StorageCost};
use crate::functions::FunctionValue;
use crate::polynomial::PolynomialRing;
use crate::real_roots::RealRoots;
use crate::session::Session;
use crate::session::tests::{
    RequestTexts, TYPED_VALUES, assert_fault, bind, context, copy_of, error, exceeded, fields_in,
    fields_outside, frames, fresh, line, refused, request, run, storage_of, store,
};
use crate::term::Term;
use crate::{
    Error, ErrorKind, FaultKind, LimitAmount, LimitField, LimitScope, Limits, Request, Span,
    execute, parse,
};

/// Stands in the texts of a request where [`put`] puts the text under test.
const NAME: &str = "NAME";

/// The request of `texts` with `text` in place of [`NAME`].
fn put(session: &Session, texts: RequestTexts, text: &str) -> Request {
    let (operation, input, operands) = texts;
    let at = |given| if given == NAME { text } else { given };
    let operands: Vec<_> = operands
        .iter()
        .map(|(role, given)| (*role, at(*given)))
        .collect();
    request(session, (operation, at(input), &operands))
}

/// The field of the elements under test, the Gaussian numbers.
const GAUSS: &str = "field(x^2 + 1, 1)";

/// A session with a value of each kind that is a whole operand, and with the
/// term `t` and the division `d`, which are none. Nothing is bound to `n`.
fn with_whole_values() -> Session {
    let mut session = Session::new();
    let values: [(&str, RequestTexts); 8] = [
        ("r", ("roots", "x^2 - 2", &[])),
        ("cr", ("complex-roots", "x^2 + 1", &[])),
        ("s", ("set", "Icc(0, 1)", &[])),
        ("q", ("ineq", "x > 0", &[])),
        ("K", ("number-field", "x^2 + 1", &[("embedding", "i")])),
        ("e", ("field-element", "a^(-1)", &[("field", GAUSS)])),
        ("t", ("simplify", "x + 1", &[])),
        ("d", ("divrem", "x^2", &[("divisor", "x")])),
    ];
    for (name, texts) in values {
        store(&mut session, name, texts);
    }
    session
}

/// The error of `request` in a copy of `session`.
fn error_in(session: &Session, request: &Request) -> Error {
    error(copy_of(session).execute(request, &mut fresh()))
}

/// The error of `request` outside a session.
fn error_outside(request: &Request) -> Error {
    error(execute(request, &mut fresh()))
}

/// Asserts that `found` and `expected` are the same error.
fn assert_same(found: &Error, expected: &Error) {
    assert_eq!(found.kind(), expected.kind(), "{found:?}");
    assert_eq!(found.span(), expected.span(), "{found:?}");
    assert_eq!(frames(found), frames(expected), "{found:?}");
    assert_eq!(found.message(), expected.message());
}

/// What an operand makes of a name without a value that it takes.
#[derive(Clone, Copy, PartialEq)]
enum Other {
    /// The expression that the name is.
    Expression,
    /// An error, inside the frame of `ineq` for a relation.
    Refused,
    /// The expression that the name is without a binding, and an error for a
    /// value of another kind: the input of the operations on field elements.
    Element,
}

/// The request with [`NAME`] for the operand under test, the index of the
/// operand, a stored name and the text that writes its value, a part of the
/// answer, and what another name is.
type Form = (
    RequestTexts<'static>,
    u64,
    &'static str,
    &'static str,
    &'static str,
    Other,
);

const FORMS: [Form; 24] = [
    (
        ("refine", NAME, &[("width", "1/100")]),
        0,
        "r",
        "x^2 - 2",
        "(181/128, 91/64)",
        Other::Expression,
    ),
    (
        ("alg-root", NAME, &[("index", "1")]),
        0,
        "r",
        "x^2 - 2",
        "\troot(-2 + x^2, 1)\t",
        Other::Expression,
    ),
    (
        ("complex-roots", NAME, &[]),
        0,
        "cr",
        "x^2 + 1",
        "croot(1 + x^2, 1)",
        Other::Expression,
    ),
    (
        ("complex-root", NAME, &[("index", "0")]),
        0,
        "cr",
        "x^2 + 1",
        "\tcroot(1 + x^2, 0)\t",
        Other::Expression,
    ),
    (
        ("set", NAME, &[]),
        0,
        "s",
        "Icc(0, 1)",
        "\tIcc(0, 1)\t",
        Other::Refused,
    ),
    (
        ("set", NAME, &[]),
        0,
        "q",
        "Ioi(0)",
        "\tIoi(0)\t",
        Other::Refused,
    ),
    (
        ("interval", NAME, &[]),
        0,
        "s",
        "Icc(0, 1)",
        "\tIcc(0, 1)\t",
        Other::Refused,
    ),
    (
        ("set-union", NAME, &[("right", "Icc(2, 3)")]),
        0,
        "s",
        "Icc(0, 1)",
        "\tunion(Icc(0, 1), Icc(2, 3))\t",
        Other::Refused,
    ),
    (
        ("set-union", "Icc(2, 3)", &[("right", NAME)]),
        1,
        "s",
        "Icc(0, 1)",
        "\tunion(Icc(0, 1), Icc(2, 3))\t",
        Other::Refused,
    ),
    (
        ("set-intersect", NAME, &[("right", "Ioi(0)")]),
        0,
        "s",
        "Icc(0, 1)",
        "\tIoc(0, 1)\t",
        Other::Refused,
    ),
    (
        ("set-intersect", "Icc(-1, 1)", &[("right", NAME)]),
        1,
        "q",
        "Ioi(0)",
        "\tIoc(0, 1)\t",
        Other::Refused,
    ),
    (
        ("set-difference", NAME, &[("right", "Ioi(0)")]),
        0,
        "s",
        "Icc(0, 1)",
        "\tIcc(0, 0)\t",
        Other::Refused,
    ),
    (
        ("set-difference", "Icc(0, 2)", &[("right", NAME)]),
        1,
        "s",
        "Icc(0, 1)",
        "\tIoc(1, 2)\t",
        Other::Refused,
    ),
    (
        ("set-complement", NAME, &[]),
        0,
        "s",
        "Icc(0, 1)",
        "\tunion(Iio(0), Ioi(1))\t",
        Other::Refused,
    ),
    (
        ("contains", NAME, &[("point", "1/2")]),
        0,
        "s",
        "Icc(0, 1)",
        "\ttrue; evidence: proved\t",
        Other::Refused,
    ),
    (
        ("rel-not", NAME, &[]),
        0,
        "q",
        "x > 0",
        "; solutions=Iic(0); ",
        Other::Refused,
    ),
    (
        ("rel-and", NAME, &[("right", "x < 1")]),
        0,
        "q",
        "x > 0",
        "; solutions=Ioo(0, 1); ",
        Other::Refused,
    ),
    (
        ("rel-and", "x < 1", &[("right", NAME)]),
        1,
        "q",
        "x > 0",
        "; solutions=Ioo(0, 1); ",
        Other::Refused,
    ),
    (
        ("rel-or", NAME, &[("right", "x < -1")]),
        0,
        "q",
        "x > 0",
        "; solutions=union(Iio(-1), Ioi(0)); ",
        Other::Refused,
    ),
    (
        ("rel-or", "x < -1", &[("right", NAME)]),
        1,
        "q",
        "x > 0",
        "; solutions=union(Iio(-1), Ioi(0)); ",
        Other::Refused,
    ),
    (
        ("field-element", "a^(-1)", &[("field", NAME)]),
        1,
        "K",
        GAUSS,
        "field_element(field(1 + x^2, 1), -a)",
        Other::Refused,
    ),
    (
        ("field-value", "a", &[("field", NAME)]),
        1,
        "K",
        GAUSS,
        "\tcroot(1 + x^2, 1)\t",
        Other::Refused,
    ),
    (
        ("field-element", NAME, &[("field", GAUSS)]),
        0,
        "e",
        "-a",
        "field_element(field(1 + x^2, 1), -a)",
        Other::Element,
    ),
    (
        ("field-value", NAME, &[("field", GAUSS)]),
        0,
        "e",
        "-a",
        "\tcroot(1 + x^2, 0)\t",
        Other::Element,
    ),
];

// The name gives what the text that writes its value gives, also with white
// space around it.
#[test]
fn a_whole_name_gives_what_its_written_value_gives() {
    let session = with_whole_values();
    for (texts, _, name, written, part, _) in FORMS {
        let expected = run(&mut copy_of(&session), &put(&session, texts, written));
        assert!(expected.contains(part), "{texts:?}: {expected}");
        for text in [String::from(name), format!(" {name}\r\n")] {
            let found = run(&mut copy_of(&session), &put(&session, texts, &text));
            assert_eq!(found, expected, "{texts:?}");
        }
    }
}

// A name without a binding and one with a value of another kind: an error
// without a span at the index of the operand, whose message tells the two
// apart, or what the expression is that the name writes. Each of the three
// messages is the same at every operand.
#[test]
fn a_whole_name_without_a_fitting_value_is_refused_or_is_an_expression() {
    let mut session = with_whole_values();
    let get = refused(&mut session, ("session-get", "", &[("name", "n")]));
    let mut unbound = BTreeSet::from([String::from(get.message())]);
    let inside = refused(&mut session, ("eval", "d + 1", &[]));
    assert_fault(&inside, FaultKind::Unsupported, &[("eval", 0)]);
    let mut no_expression = BTreeSet::from([String::from(inside.message())]);
    let mut other_kind = BTreeSet::new();
    for (texts, index, _, _, _, other) in FORMS {
        let mut at = vec![(texts.0, index)];
        if texts.0.starts_with("rel-") {
            at.push(("ineq", 0));
        }
        let free = put(&session, texts, "n");
        let found = error_in(&session, &free);
        if other == Other::Refused {
            assert_fault(&found, FaultKind::UnknownSymbol, &at);
            unbound.insert(String::from(found.message()));
        } else {
            assert_eq!(found.kind(), ErrorKind::Fault(FaultKind::UnknownSymbol));
            assert_same(&found, &error_outside(&free));
        }

        let found = error_in(&session, &put(&session, texts, "d"));
        assert_fault(&found, FaultKind::Unsupported, &at);
        if other == Other::Expression {
            no_expression.insert(String::from(found.message()));
            continue;
        }
        other_kind.insert(String::from(found.message()));
        // An expression bound to the name is of another kind as well.
        let found = error_in(&session, &put(&session, texts, "t"));
        assert_fault(&found, FaultKind::Unsupported, &at);
        other_kind.insert(String::from(found.message()));
    }
    assert_eq!(unbound.len(), 1, "{unbound:?}");
    assert_eq!(no_expression.len(), 1, "{no_expression:?}");
    assert_eq!(other_kind.len(), 1, "{other_kind:?}");
    let messages: BTreeSet<_> = (unbound.iter())
        .chain(&no_expression)
        .chain(&other_kind)
        .collect();
    assert_eq!(messages.len(), 3, "{messages:?}");

    // Inside `session-set` the frames are those of the operation of the
    // request.
    let texts: RequestTexts = ("rel-not", "d", &[]);
    let found = error(session.define("v", &request(&session, texts), &mut fresh()));
    let at = [("session-set", 0), ("ineq", 0)];
    assert_fault(&found, FaultKind::Unsupported, &at);
}

#[test]
fn what_a_whole_name_is_read_as() {
    // A condition reads `true` and `false` as truth values, whatever they are
    // bound to.
    let mut session = with_whole_values();
    store(&mut session, "true", ("ineq", "x > 0", &[]));
    store(&mut session, "false", ("ineq", "x > 0", &[]));
    for text in ["true", " false "] {
        let texts: RequestTexts = ("rel-not", text, &[]);
        assert_eq!(fields_in(&mut session, texts), fields_outside(texts));
    }

    // `a` is the generator of the field, whatever it is bound to.
    bind(&mut session, "a", "alg", "root(x^2 - 2, 1)");
    for input in ["a", " a "] {
        assert_eq!(
            fields_in(&mut session, ("field-element", input, &[("field", "K")])),
            fields_outside(("field-element", "a", &[("field", GAUSS)]))
        );
    }

    // In a larger text there no name is looked up: with its value, `a + n` would be
    // an element.
    bind(&mut session, "n", "eval", "2");
    for operation in ["field-element", "field-value"] {
        let field = [("field", "K")];
        let found = refused(&mut session, (operation, "a + n", &field));
        assert_fault(&found, FaultKind::UnknownSymbol, &[(operation, 0)]);
    }

    // A name in parentheses is an expression.
    let width = ("width", "1/4");
    let found = refused(&mut session, ("refine", "(r)", &[width]));
    assert_fault(&found, FaultKind::Unsupported, &[("refine", 0)]);
    let inside = refused(&mut session, ("eval", "r + 1", &[]));
    assert_eq!(found.message(), inside.message());

    // White space around a name costs nothing.
    let cost = |text: &str| {
        let c = &mut fresh();
        let texts: RequestTexts = ("refine", text, &[width]);
        let outcome = copy_of(&session).execute(&request(&session, texts), c);
        assert!(outcome.result().is_ok(), "{outcome:?}");
        c.work_used()
    };
    assert_eq!(cost("r"), cost(" r\n"));

    // A name of a stored list is the list also when it is the variable of the
    // request, and without a binding it is that variable.
    let mut named = request(&session, ("refine", "r", &[width]));
    let expected = run(&mut session, &named);
    named.variable = String::from("r");
    assert_eq!(run(&mut session, &named), expected);
    let texts: RequestTexts = ("refine", "x", &[width]);
    assert_eq!(fields_in(&mut session, texts), fields_outside(texts));
}

// A relation in another variable, an element of another field and a polynomial
// in another monomial order do not fit the request, at the index of the operand;
// two embeddings of one polynomial are two fields.
#[test]
fn a_stored_value_of_another_variable_or_field_does_not_fit() {
    let mut session = with_whole_values();
    let ring = |order| [("variables", "x, y"), ("monomial_order", order)];
    store(&mut session, "p", ("mpoly", "x + y", &ring("grlex")));
    for text in ["p", " p\n"] {
        let found = refused(&mut session, ("mpoly", text, &ring("lex")));
        assert_fault(&found, FaultKind::VariableMismatch, &[("mpoly", 0)]);
    }
    let relations: [(RequestTexts, u64); 5] = [
        (("rel-not", "q", &[]), 0),
        (("rel-and", "q", &[("right", "y > 0")]), 0),
        (("rel-and", "y > 0", &[("right", "q")]), 1),
        (("rel-or", "q", &[("right", "y > 0")]), 0),
        (("rel-or", "y > 0", &[("right", "q")]), 1),
    ];
    for (texts, index) in relations {
        let mut request = request(&session, texts);
        request.variable = String::from("y");
        let found = error_in(&session, &request);
        let at = [(texts.0, index), ("ineq", 0)];
        assert_fault(&found, FaultKind::VariableMismatch, &at);
    }
    for operation in ["field-element", "field-value"] {
        for field in ["field(x^2 - 2, 1)", "field(x^2 + 1, 0)"] {
            let texts: RequestTexts = (operation, "e", &[("field", field)]);
            let found = error_in(&session, &request(&session, texts));
            assert_fault(&found, FaultKind::VariableMismatch, &[(operation, 0)]);
        }
    }
    // The kind of the value is judged before the field is read.
    let texts: RequestTexts = ("field-element", "d", &[("field", "n")]);
    let found = error_in(&session, &request(&session, texts));
    assert_fault(&found, FaultKind::Unsupported, &[("field-element", 0)]);
}

// A set has no variable, so a relation stands for its solutions in a request in
// another one as well.
#[test]
fn a_relation_in_another_variable_stands_for_its_solutions() {
    let session = with_whole_values();
    let sets: [RequestTexts; 4] = [
        ("set", NAME, &[]),
        ("set-complement", NAME, &[]),
        ("contains", NAME, &[("point", "1")]),
        ("set-intersect", "Icc(-1, 1)", &[("right", NAME)]),
    ];
    for texts in sets {
        let answer = |text| {
            let mut request = put(&session, texts, text);
            request.variable = String::from("y");
            let outcome = copy_of(&session).execute(&request, &mut fresh());
            assert!(outcome.result().is_ok(), "{texts:?}: {outcome:?}");
            run(&mut copy_of(&session), &request)
        };
        assert_eq!(answer("q"), answer("Ioi(0)"), "{texts:?}");
    }
}

// The solutions that a relation holds are all of them only when it is solved
// completely, so another one is no set. The operations on relations take it.
#[test]
fn a_relation_that_is_not_solved_is_no_set() {
    let mut session = with_whole_values();
    store(&mut session, "o", ("ineq", "sin(x) > 0", &[]));
    let mut messages = BTreeSet::new();
    let sets: [(RequestTexts, u64); 3] = [
        (("set", "o", &[]), 0),
        (("contains", "o", &[("point", "0")]), 0),
        (("set-union", "Icc(0, 1)", &[("right", "o")]), 1),
    ];
    for (texts, index) in sets {
        let found = refused(&mut session, texts);
        assert_fault(&found, FaultKind::Unsupported, &[(texts.0, index)]);
        messages.insert(String::from(found.message()));
    }
    assert_eq!(messages.len(), 1, "{messages:?}");
    let of_a_kind = refused(&mut session, ("set", "d", &[]));
    assert!(!messages.contains(of_a_kind.message()));
    let found = fields_in(&mut session, ("rel-not", "o", &[]));
    assert!(found.contains("completeness=unsolved"), "{found}");
    assert_eq!(found, fields_outside(("rel-not", "sin(x) > 0", &[])));
}

#[test]
fn an_interval_takes_no_stored_set_of_two() {
    let mut session = Session::new();
    store(&mut session, "u", ("set-complement", "Icc(0, 1)", &[]));
    let found = refused(&mut session, ("interval", "u", &[]));
    assert_fault(&found, FaultKind::InvalidInterval, &[("interval", 0)]);
}

// The number of a stored root is that of the root of the same index of the
// polynomial, in whatever variable the list was isolated, and there is none
// past the last.
#[test]
fn a_root_of_a_stored_list_is_that_of_its_polynomial() {
    let mut session = Session::new();
    let mut in_z = |name: &str, operation: &str, input: &str| {
        let mut request = request(&session, (operation, input, &[]));
        request.variable = String::from("z");
        let outcome = session.define(name, &request, &mut fresh());
        assert!(outcome.result().is_ok(), "{outcome:?}");
    };
    in_z("r", "roots", "(z^2 - 2)*(z^2 - 3)*(2*z - 1)^2");
    in_z("cr", "complex-roots", "(z^2 + 1)*(z^2 - 2)*z^2");
    let cases = [
        ("alg-root", "r", "(x^2 - 2)*(x^2 - 3)*(2*x - 1)^2"),
        ("complex-root", "cr", "(x^2 + 1)*(x^2 - 2)*x^2"),
    ];
    for (operation, name, polynomial) in cases {
        for index in ["0", "1", "2", "3", "4"] {
            let index = [("index", index)];
            assert_eq!(
                fields_in(&mut session, (operation, name, &index)),
                fields_outside((operation, polynomial, &index)),
            );
        }
        for index in ["5", "-1"] {
            let index = [("index", index)];
            let found = refused(&mut session, (operation, name, &index));
            assert_eq!(found.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
            let written = request(&Session::new(), (operation, polynomial, &index));
            assert_same(&found, &error_outside(&written));
        }
    }
    // A list keeps the variable that it was isolated in.
    let refined = fields_in(&mut session, ("refine", "r", &[("width", "1/4")]));
    assert!(refined.contains("root(6 - 5*z^2 + z^4, "), "{refined}");
    let copied = fields_in(&mut session, ("complex-roots", "cr", &[]));
    let stored = fields_in(&mut session, ("session-get", "", &[("name", "cr")]));
    assert_eq!(copied, stored);
}

// `simplify` returns a value of every kind but four as `session-get` does. The
// value of the others is read as the term that stands for it.
#[test]
fn simplify_returns_a_stored_value_as_it_is() {
    let mut returned = 0;
    for (kind, texts) in TYPED_VALUES {
        if matches!(kind, "rational-function" | "factorization" | "squarefree") {
            continue;
        }
        let mut session = Session::new();
        store(&mut session, "v", texts);
        let expected = fields_in(&mut session, ("session-get", "", &[("name", "v")]));
        assert!(expected.starts_with(kind), "{expected}");
        for text in ["v", " v\t"] {
            assert_eq!(fields_in(&mut session, ("simplify", text, &[])), expected);
        }
        returned += 1;
    }
    assert_eq!(returned, 24);

    let mut session = with_whole_values();
    store(&mut session, "names", ("session-vars", "", &[]));
    let names = fields_in(&mut session, ("simplify", "names", &[]));
    assert!(names.starts_with("list\t"), "{names}");
    assert_eq!(fields_in(&mut session, ("simplify", "n", &[])), "n");
    let found = refused(&mut session, ("simplify", "r + 1", &[]));
    assert_fault(&found, FaultKind::Unsupported, &[("simplify", 0)]);
}

// The values of four kinds are read as the terms that stand for them, and the
// term of a rational function keeps its condition.
#[test]
fn simplify_reads_a_stored_value_of_four_kinds_as_a_term() {
    let values: [(&str, RequestTexts, &str); 4] = [
        ("term", ("simplify", "x + 1", &[]), "1 + x"),
        (
            "rational-function",
            ("rat-diff", "((x^2 - 1)/(x - 1))^2/2", &[]),
            "1 + x + 0*(-1 + x)^(-1)",
        ),
        (
            "factorization",
            ("factor", "x^2 - 1", &[]),
            "(-1 + x)*(1 + x)",
        ),
        (
            "squarefree",
            ("squarefree", "2*(x - 1)*(x + 3)^2", &[]),
            "2*(-1 + x)*(3 + x)^2",
        ),
    ];
    let mut session = Session::new();
    for (kind, texts, expected) in values {
        store(&mut session, "v", texts);
        let version = session.version();
        let value = session.get("v", version, &mut fresh()).unwrap().unwrap();
        assert_eq!(value.kind_name(), kind);
        for text in ["v", " v\t"] {
            let found = run(
                &mut copy_of(&session),
                &request(&session, ("simplify", text, &[])),
            );
            let line = format!("value\t0\t{version}\t0\t{expected}");
            assert_eq!(found.trim_end(), line, "{kind}");
        }
        store(&mut session, "term", ("simplify", "v", &[]));
        let at_one: RequestTexts = ("at", "term", &[("point", "1")]);
        if kind == "rational-function" {
            let found = refused(&mut session, at_one);
            assert_fault(&found, FaultKind::OutsideDomain, &[("at", 0)]);
        } else {
            let expected = if kind == "term" { "2" } else { "0" };
            assert_eq!(fields_in(&mut session, at_one), expected);
        }
    }
}

// An operation without a role checks the bytes of its input when it reads it.
// A name is checked as every other text is, before it is looked up, and its
// white space counts.
#[test]
fn a_whole_name_is_checked_against_max_input_bytes() {
    let cases: [(&str, RequestTexts); 6] = [
        ("complex-roots", ("complex-roots", "x^2 + 1", &[])),
        ("simplify", ("roots", "x^2 - 2", &[])),
        ("set", ("set", "Icc(0, 1)", &[])),
        ("interval", ("set", "Icc(0, 1)", &[])),
        ("set-complement", ("set", "Icc(0, 1)", &[])),
        ("rel-not", ("ineq", "x > 0", &[])),
    ];
    for (operation, value) in cases {
        let mut session = Session::new();
        store(&mut session, "bound", value);
        store(&mut session, "b", value);
        for text in ["bound", "  b  ", "other"] {
            let request = request(&session, (operation, text, &[]));
            let short = || context(Limits::new().with_max_input_bytes(4));
            let found = error(copy_of(&session).execute(&request, &mut short()));
            assert_same(&found, &error(execute(&request, &mut short())));
            let (field, _, amount) = exceeded(&found);
            assert_eq!(field, LimitField::InputBytes);
            assert_eq!(amount, LimitAmount::Required(5));
            assert_eq!(found.span(), Span::new(0, 5));
            if text != "other" {
                let exact = &mut context(Limits::new().with_max_input_bytes(5));
                let outcome = copy_of(&session).execute(&request, exact);
                assert!(outcome.result().is_ok(), "{operation}: {outcome:?}");
            }
        }
    }
}

// A session charges one unit for its version. A name costs its bytes and one
// unit, and a copy its nodes and bytes. Of a relation that is a set only the
// solutions are copied, and of a list of roots only the one that is asked for.
#[test]
fn a_whole_name_charges_its_bytes_and_the_copy() {
    let mut session = with_whole_values();
    let values: [(&str, RequestTexts); 5] = [
        ("abc", ("set", "Icc(0, 1)", &[])),
        ("rts", ("roots", "x^2 - 2", &[])),
        ("crs", ("complex-roots", "x^2 + 1", &[])),
        ("one", ("complex-root", "crs", &[("index", "1")])),
        ("lst", ("session-vars", "", &[])),
    ];
    for (name, texts) in values {
        store(&mut session, name, texts);
    }
    let work = |session: &Session, texts: RequestTexts| {
        let c = &mut fresh();
        let _ = copy_of(session).execute(&request(session, texts), c);
        c.work_used()
    };
    let storage = |name: &str| {
        let cost = storage_of(&session, name);
        cost.nodes + cost.bytes
    };
    assert_eq!(work(&session, ("set", "abc", &[])), 1 + 4 + storage("abc"));
    let c = &mut fresh();
    let relation = copy_of(&session).execute(&request(&session, ("set", "q", &[])), c);
    let mut solutions = copy_of(&session);
    store(&mut solutions, "abc", ("set", "Ioi(0)", &[]));
    assert!(relation.result().is_ok());
    let of_the_set = work(&solutions, ("set", "abc", &[]));
    assert_eq!(c.work_used() + 2, of_the_set);
    assert!(c.work_used() < 1 + 2 + storage("q"));

    // `simplify` clones a value for one unit before it copies it, and shares a
    // list. It does not read the variable, whose ring charges 2.
    for name in ["abc", "rts", "crs", "one"] {
        let found = work(&session, ("simplify", name, &[]));
        assert_eq!(found, 1 + 4 + 1 + storage(name), "{name}");
    }
    assert_eq!(work(&session, ("simplify", "lst", &[])), 1 + 4 + 1);
    // The other operand charges one unit for its entry, one for its required role,
    // and its reading. All the roots are copied or the one that is asked for;
    // `alg-root` and `refine` compute from the list in its place and copy nothing.
    let other = |text: &str| {
        let c = &mut fresh();
        parse(text, c).unwrap();
        1 + 1 + c.work_used()
    };
    let version = session.version();
    let list = session.get("rts", version, &mut fresh()).unwrap().unwrap();
    let list = list.downcast_atom::<RealRoots>().unwrap();
    let c = &mut fresh();
    let ring = PolynomialRing::new(Rationals, "x", c).unwrap();
    assert_eq!(c.work_used(), 2);
    let c = &mut fresh();
    list.number(&ring, 1, c).unwrap();
    let number = c.work_used();
    let widest = parse("1/100", &mut fresh()).unwrap();
    let c = &mut fresh();
    list.refine(widest.as_number().unwrap(), c).unwrap();
    let refinement = c.work_used();
    let index: &[_] = &[("index", "1")];
    let width: &[_] = &[("width", "1/100")];
    for (texts, expected) in [
        (("complex-roots", "crs", &[] as &[_]), storage("crs")),
        (("complex-root", "crs", index), other("1") + storage("one")),
        (("alg-root", "rts", index), other("1") + number),
        (("refine", "rts", width), other("1/100") + refinement),
    ] {
        assert_eq!(work(&session, texts), 1 + 2 + 4 + expected, "{texts:?}");
    }

    // A name without a value costs the same where only a name can stand, also
    // in a session without bindings.
    let empty = Session::new();
    for session in [&empty, &session] {
        assert_eq!(work(session, ("set", "xyz", &[])), 1 + 4);
        assert_eq!(work(session, ("rel-not", "xyz", &[])), 1 + 2 + 4);
    }
    // A name that is no element is an expression, which costs nothing more in a
    // session without bindings.
    let texts: RequestTexts = ("field-element", "xyz", &[("field", GAUSS)]);
    let c = &mut fresh();
    let _ = execute(&request(&empty, texts), c);
    assert_eq!(work(&empty, texts), c.work_used() + 1);
    assert_eq!(work(&session, texts), c.work_used() + 1 + 4);
}

/// Asserts that the request of `texts` in `session` needs exactly the storage of
/// the bindings of the session and `value`: it succeeds under that, and under one
/// node or one byte less it fails at its operand 0.
fn assert_least_storage(session: &Session, texts: RequestTexts, value: Storage) {
    let needed = session.list_names(session.version(), &mut fresh()).unwrap();
    let needed = needed.iter().fold(value, |sum, name| {
        let name_bytes = Storage::new(0, name.len() as u64);
        sum.saturating_add(storage_of(session, name))
            .saturating_add(name_bytes)
    });
    let request = request(session, texts);
    let under = |limits| copy_of(session).execute(&request, &mut context(limits));
    let limits = |nodes, bytes| {
        Limits::new()
            .with_max_nodes(nodes)
            .with_max_storage_bytes(bytes)
    };
    let outcome = under(limits(needed.nodes, needed.bytes));
    assert!(outcome.result().is_ok(), "{texts:?}: {outcome:?}");
    for (limits, field, amount) in [
        (
            limits(needed.nodes - 1, needed.bytes),
            LimitField::Nodes,
            needed.nodes,
        ),
        (
            limits(needed.nodes, needed.bytes - 1),
            LimitField::StorageBytes,
            needed.bytes,
        ),
    ] {
        let found = error(under(limits));
        let amount = LimitAmount::Required(amount);
        let expected = (field, Some(LimitScope::Value), amount);
        assert_eq!(exceeded(&found), expected, "{texts:?}");
        assert_eq!(frames(&found), [(texts.0, 0)], "{texts:?}");
    }
}

// The copy of a list of roots counts beside the bindings of the session, which
// hold the list as well, and so does the term that a name alone is.
#[test]
fn a_value_that_is_the_whole_operand_is_checked_against_the_storage_limits() {
    for texts in [
        ("complex-roots", "x^2 + 1", &[] as &[_]),
        ("simplify", "x^3 + 5*x + 1", &[]),
    ] {
        let mut session = Session::new();
        store(&mut session, "abc", texts);
        let value = storage_of(&session, "abc");
        assert_least_storage(&session, (texts.0, "abc", &[]), value);
    }
}

// Before `approx` computes, it checks the storage of the function and of all its
// inputs together. An input counts its name, its term, its condition, and the
// stored balls in it with the symbols that stand for them, `B_` for `B`. The
// function here is long enough that this sum is the most that the request needs:
// the result takes less.
#[test]
fn approx_checks_the_storage_of_the_balls_in_a_binding() {
    let mut session = Session::new();
    let bounds = &[("real_lower", "1"), ("real_upper", "1")];
    store(&mut session, "B", ("ball", "16", bounds));
    let c = &mut fresh();
    let version = session.version();
    let ball = session.get("B", version, c).unwrap().unwrap();
    let ball = ball_of(&ball, c).unwrap().unwrap();
    let text = "x^3 + 5*x + 1";
    let mut function = |text| {
        let term = parse(text, c).unwrap();
        let condition = Term::truth(true, c).unwrap();
        FunctionValue::new(term, condition, Assumptions::new(), c)
            .unwrap()
            .storage()
    };
    let value = function(text)
        .saturating_add(function("B_ + 1"))
        .saturating_add(ball.storage())
        .saturating_add(Storage::new(0, ("x".len() + "B_".len()) as u64));
    let operands = &[
        ("precision", "24"),
        ("scope", "-"),
        ("binding", "x = B + 1"),
    ];
    assert_least_storage(&session, ("approx", text, operands), value);
}

/// What the request of `texts` in `session` answers, without the notes on the
/// precision that follow a ball, or the fault that it ends with.
fn answer_or_fault(session: &Session, texts: RequestTexts) -> Result<String, FaultKind> {
    let request = request(session, texts);
    let outcome = copy_of(session).execute(&request, &mut fresh());
    if outcome.result().is_ok() {
        let line = line(&outcome);
        let value = line.split('\t').nth(5).unwrap();
        return Ok(String::from(value.split(';').next().unwrap()));
    }
    let found = error(outcome);
    assert_eq!(frames(&found), [(texts.0, 0)], "{texts:?}");
    match found.kind() {
        ErrorKind::Fault(kind) => Err(kind),
        kind => panic!("{texts:?}: {kind:?}"),
    }
}

// The condition of a stored function value stands at the place of its name. A
// written text keeps the pole in its term instead, and so does a stored rational
// function: from a branch that is not decided the condition of the pole is one of
// the whole expression, and it is dropped where the same pole stands elsewhere as
// well. So at a pole a name and its written value can differ, in the kind of the
// error and in whether there is a value at all, in both directions. In the last
// row it is the order in which `approx` decides the conditions that differs.
#[test]
fn a_stored_function_can_differ_from_its_written_text_at_a_pole() {
    use FaultKind::{DivisionByZero, OutsideDomain};

    const WRITTEN: [(&str, &str); 4] = [
        ("kk", "(x + 1 + 0/(x - 1))"),
        ("ff", "(x + 1 + 0/(x - 1))"),
        ("yy", "(1/(x - 1))"),
        ("ql", "log(1/x)"),
    ];
    let mut session = Session::new();
    let values: [(&str, RequestTexts); 4] = [
        ("kk", ("fexpr", "x + 1 + 0/(x - 1)", &[])),
        ("ff", ("rat-diff", "((x^2 - 1)/(x - 1))^2/2", &[])),
        ("yy", ("simplify", "1/(x - 1)", &[])),
        ("ql", ("fexpr", "log(1/x)", &[])),
    ];
    for (name, texts) in values {
        store(&mut session, name, texts);
    }
    let subs = |text, named, written| ("f-subs", text, "x = 1", named, written);
    let rows = [
        subs("0*piecewise(x > 0, 0, kk)", Ok("0"), Err(OutsideDomain)),
        subs(
            "0*piecewise(x > 0, 0, ff)",
            Err(OutsideDomain),
            Err(OutsideDomain),
        ),
        subs("kk + piecewise(x > 0, 1, yy)", Err(OutsideDomain), Ok("3")),
        subs("ff + piecewise(x > 0, 1, yy)", Ok("3"), Ok("3")),
        (
            "approx",
            "kk + yy",
            "x = 1",
            Err(OutsideDomain),
            Err(DivisionByZero),
        ),
        (
            "approx",
            "piecewise(x > 1, ql, kk)",
            "x = 0",
            Err(DivisionByZero),
            Ok("[1, 1]"),
        ),
    ];
    for (operation, text, binding, named, written) in rows {
        let all = [("precision", "24"), ("scope", "-"), ("binding", binding)];
        let operands = if operation == "approx" {
            &all[..]
        } else {
            &all[2..]
        };
        let out = WRITTEN
            .iter()
            .fold(String::from(text), |text, (name, value)| {
                text.replace(name, value)
            });
        for (text, expected) in [(text, named), (&out, written)] {
            let found = answer_or_fault(&session, (operation, text, operands));
            assert_eq!(found, expected.map(String::from), "{operation} {text}");
        }
    }
}
