//! The conditions on the domain that a substitution and the results of
//! `f-ask`, `f-series` and `series-coeff` have: the sections FEX-R12, FEX-R13
//! and `f-ask` of `docs/components/functions/contract.md` state the rules, and
//! `docs/components/session/contract.md` states that of `series-coeff`.
//!
//! The rows of `tests/fixtures/domain_conditions.tsv` are single requests with
//! their answers. The other tests measure nested requests: the work of each
//! grows at most like a fourth power of the layers.

#![allow(
    clippy::panic,
    clippy::unwrap_used,
    reason = "integration tests unwrap setup values and panic with context on failed assertions"
)]

use kalyx::assumptions::Assumptions;
use kalyx::command::serialize;
use kalyx::context::CancelFlag;
use kalyx::functions::FunctionValue;
use kalyx::session::Session;
use kalyx::syntax::parse;
use kalyx::term::Term;
use kalyx::{Context, ErrorKind, FaultKind, Limits, Outcome, Request};

fn context() -> Context {
    Context::new(Limits::new(), CancelFlag::new())
}

// ---------------------------------------------------------------------------
// Single requests

const HEADER: &str = "case\tstored\toperation\tvariable\tinput\toperands\tanswer\tvalues";

/// A row of the fixture; a column without content is `-` there.
struct Row {
    case: &'static str,
    /// The name and the request whose result a session stores before.
    stored: Option<(&'static str, Request)>,
    request: Request,
    answer: &'static str,
    /// Points and the value that the answer has there, `none` where it has
    /// none.
    values: &'static str,
}

/// The request `operation` on `input`, with `operands` separated by ` ; `.
fn request(operation: &str, variable: &str, input: &str, operands: &str) -> Request {
    let request = Request::new(operation, variable.trim_matches('-'), input);
    let entries = operands.split(" ; ").filter(|entry| *entry != "-");
    entries.fold(request, |request, entry| {
        let (role, text) = entry.split_once('=').unwrap();
        request.with_operand(role, text)
    })
}

fn rows() -> Vec<Row> {
    let mut lines = include_str!("fixtures/domain_conditions.tsv").lines();
    assert_eq!(lines.next(), Some(HEADER));
    let read = |line: &'static str| {
        let columns: Vec<&str> = line.split('\t').collect();
        let [
            case,
            stored,
            operation,
            variable,
            input,
            operands,
            answer,
            values,
        ] = columns[..]
        else {
            panic!("another number of columns: {line}");
        };
        let stored = (stored != "-").then(|| {
            let parts: Vec<&str> = stored.split('|').collect();
            let operands = match &parts[4..] {
                [] => String::from("-"),
                operands => operands.join(" ; "),
            };
            (parts[0], request(parts[1], parts[2], parts[3], &operands))
        });
        Row {
            case,
            stored,
            request: request(operation, variable, input, operands),
            answer,
            values,
        }
    };
    lines.map(read).collect()
}

/// The fields of the line of `outcome` that say what it is: for an answer its
/// kind, its value, its condition and its assumptions, for a value its text,
/// for an error its kind.
fn answer(outcome: &Outcome) -> String {
    let line = String::from_utf8(serialize(outcome, &mut context()).unwrap()).unwrap();
    let fields: Vec<&str> = line.trim_end_matches('\n').split('\t').collect();
    match fields[0] {
        "answer" => fields[4..8].join(" | "),
        "value" => format!("term | {}", fields[4]),
        "state" => format!("state | {}", fields[4]),
        _ => format!("error | {}", fields[4]),
    }
}

/// The answer of a row, in a session when it needs a stored name.
fn answer_of(row: &Row) -> String {
    let c = &mut context();
    let Some((name, stored)) = &row.stored else {
        return answer(&kalyx::execute(&row.request, c));
    };
    let mut session = Session::new();
    let defined = session.define(name, stored, c);
    assert!(defined.result().is_ok(), "{}: {defined:?}", row.case);
    let request = row.request.clone().with_context_version(session.version());
    answer(&session.execute(&request, &mut context()))
}

#[test]
fn the_requests_of_the_fixture_have_their_answers() {
    let rows = rows();
    assert_eq!(rows.len(), 281);
    for row in rows {
        assert_eq!(answer_of(&row), row.answer, "{}", row.case);
    }
}

/// `approx` of `input` at `point`: the text of its ball, `none` where it has no
/// value, and nothing where `approx` does not decide it.
fn approximate(input: &str, point: &str) -> Option<String> {
    let request = Request::new("approx", "", input)
        .with_operand("precision", "53")
        .with_operand("scope", "-");
    let bindings = point.split(',').filter(|binding| !binding.is_empty());
    let request = bindings.fold(request, |request, binding| {
        request.with_operand("binding", binding)
    });
    let line = answer(&kalyx::execute(&request, &mut context()));
    let fields: Vec<&str> = line.split(" | ").collect();
    match fields[..] {
        ["real-ball", value, ..] => value.split(';').next().map(String::from),
        ["error", "OutsideDomain" | "DivisionByZero"] => Some(String::from("none")),
        ["state", "Undecided"] | ["error", "ResourceLimit"] => None,
        _ => panic!("approx {input} at {point}: {line}"),
    }
}

/// The value at `point` of the answer with the fields `fields`: that of its
/// term where its condition holds.
fn value_at(fields: &[&str], point: &str) -> Option<String> {
    match *fields {
        ["term", term] => approximate(term, point),
        ["function-value", term, condition, _] => {
            match approximate(&format!("piecewise({condition}, 1, 0)"), point)?.as_str() {
                "[1, 1]" => approximate(term, point),
                _ => Some(String::from("none")),
            }
        }
        ["real-ball", value, ..] => value.split(';').next().map(String::from),
        _ => panic!("an answer without a value: {fields:?}"),
    }
}

// The values were derived by hand from the rules. `approx` evaluates no
// `substitute` and no `derivative`, and it cannot tell that
// `log(4) - 2*log(2)` is 0, so it leaves some points undecided:
// `tests/fixtures/README.md` says how those were checked.
#[test]
fn the_answers_of_the_fixture_have_the_derived_values() {
    let (mut checked, mut undecided) = (0, 0);
    for row in rows().iter().filter(|row| row.values != "-") {
        let fields: Vec<&str> = row.answer.split(" | ").collect();
        for entry in row.values.split("; ") {
            let (point, expected) = entry.split_once(": ").unwrap();
            let expected = match expected {
                "none" => String::from("none"),
                value => format!("[{value}, {value}]"),
            };
            match value_at(&fields, point.trim()) {
                Some(found) => {
                    assert_eq!(found, expected, "{} at {point}", row.case);
                    checked += 1;
                }
                None => undecided += 1,
            }
        }
    }
    assert_eq!((checked, undecided), (127, 111));
}

// The condition that a caller gives need not say where the term has a value. A
// substitution leaves a condition in the term alone then, unless it can tell
// what the condition is everywhere. An empty substitution and `refine` before it
// do not complete the condition.
#[test]
fn a_substitution_keeps_a_condition_that_the_given_condition_does_not_cover() {
    let c = &mut context();
    let zero = FunctionValue::from_term(&parse("0", c).unwrap(), Assumptions::new(), c).unwrap();
    for (input, expected) in [
        ("0*piecewise(1/y != w, 2, 1)", "[0, 0]"),
        ("piecewise(1/y == w, 1, 2)", "[2, 2]"),
    ] {
        let everywhere = Term::truth(true, c).unwrap();
        let term = parse(input, c).unwrap();
        let given = FunctionValue::new(term, everywhere, Assumptions::new(), c).unwrap();
        let same = given.substitute(&[], c).unwrap();
        let refined = given.refine(&Assumptions::new(), c).unwrap();
        for value in [given, same, refined] {
            let bindings = [(String::from("w"), zero.clone())];
            let value = value.substitute(&bindings, c).unwrap();
            let term = value.term().display(c).unwrap();
            let condition = value.condition().display(c).unwrap();
            let fields = ["function-value", &term, &condition, "-"];
            assert_eq!(value_at(&fields, "y = 0").as_deref(), Some("none"));
            assert_eq!(value_at(&fields, "y = 1").as_deref(), Some(expected));
        }
    }
}

// More conditions stay in such a value, and a branch without a value fails the
// substitution where the condition of its `piecewise` stays.
#[test]
fn a_branch_without_a_value_fails_where_a_given_value_keeps_the_condition() {
    let c = &mut context();
    let zero = FunctionValue::from_term(&parse("0", c).unwrap(), Assumptions::new(), c).unwrap();
    let bindings = [(String::from("t"), zero)];
    let term = parse("piecewise(0/u == 0, x, 1/t)", c).unwrap();
    let built = FunctionValue::from_term(&term, Assumptions::new(), c).unwrap();
    let value = built.substitute(&bindings, c).unwrap();
    assert_eq!(value.term().display(c).unwrap(), "x");
    assert_eq!(value.condition().display(c).unwrap(), "u != 0");
    let everywhere = Term::truth(true, c).unwrap();
    let given = FunctionValue::new(term, everywhere, Assumptions::new(), c).unwrap();
    let error = given.substitute(&bindings, c).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
}

// ---------------------------------------------------------------------------
// Nested requests

/// The text of `layers` layers around `core`; a layer has its number from 0.
fn nest(core: &str, layers: usize, layer: impl Fn(&str, usize) -> String) -> String {
    (0..layers).fold(String::from(core), |inner, i| layer(&inner, i))
}

/// A text for each number of layers.
type Text = Box<dyn Fn(usize) -> String>;

/// `layers` layers around `core`.
fn nested(core: impl Into<String>, layer: impl Fn(&str, usize) -> String + 'static) -> Text {
    let core = core.into();
    Box::new(move |layers| nest(&core, layers, &layer))
}

/// `shape` below a `defined`, which is the outermost layer.
fn defined(shape: Text) -> Text {
    Box::new(move |layers| format!("piecewise(defined({}), 3, 4)", shape(layers - 1)))
}

fn relaxed() -> Context {
    const RELAXED: u64 = 1 << 40;
    let limits = Limits::new()
        .with_max_work(RELAXED)
        .with_max_input_bytes(RELAXED)
        .with_max_output_bytes(RELAXED)
        .with_max_depth(RELAXED)
        .with_max_nodes(RELAXED)
        .with_max_storage_bytes(RELAXED)
        .with_max_frames(RELAXED);
    Context::new(limits, CancelFlag::new())
}

/// The work of `request` with every limit relaxed.
fn work(request: &Request) -> u64 {
    let c = &mut relaxed();
    let outcome = kalyx::execute(request, c);
    assert!(outcome.result().is_ok(), "{request:?}: {outcome:?}");
    c.work_used()
}

/// Asserts that the work grows at most 16-fold, that of a fourth power, whenever
/// the layers double, and returns the number of these pairs.
fn assert_doublings(name: &str, measured: &[(usize, u64)]) -> usize {
    let mut pairs = 0;
    for &(layers, before) in measured {
        for &(_, after) in measured.iter().filter(|(more, _)| *more == 2 * layers) {
            assert!(
                after <= 16 * before,
                "{name}: {before} for {layers} layers and {after} for {}",
                2 * layers
            );
            pairs += 1;
        }
    }
    pairs
}

/// Asserts that the work of the request grows at most 16-fold when its layers
/// double.
fn assert_growth(name: &str, layers: &[usize], request: impl Fn(usize) -> Request) {
    let measured: Vec<(usize, u64)> = layers.iter().map(|&n| (n, work(&request(n)))).collect();
    let pairs = assert_doublings(name, &measured);
    assert!(pairs > 3, "{name}: {pairs}");
}

/// The nested shapes of a substitution, with its binding and its assumptions.
/// `pole` has no value at `x = 0`.
fn substitutions(pole: &'static str) -> [(&'static str, Text, &'static str, &'static str); 11] {
    let start = format!("piecewise(t != 0, {pole}, 5)");
    let some = move |i| format!("piecewise(t != {}, {pole}, {i})", i + 1);
    [
        (
            "below `defined`",
            defined(nested(start.clone(), move |q, i| {
                format!("piecewise(defined({q}), t + {i}, {})", some(i))
            })),
            "x = 0",
            "",
        ),
        (
            "in the first operand of `substitute`",
            nested("1/x", |q, i| {
                format!("substitute({q} + 1/(x - {}), x = y + {i})", i + 1)
            }),
            "y = 1/2",
            "",
        ),
        (
            "in the first operand of `derivative`",
            nested("piecewise(x > 0, 1/y, x)", |q, i| {
                format!(
                    "derivative(piecewise(x > {i}, {q}, 1/(y - {})), x, 1)",
                    i + 1
                )
            }),
            "y = 1/2",
            "",
        ),
        (
            "in a branch",
            nested("1/x", |q, i| {
                format!("piecewise(x > {i}, {q} + 1/(y - {}), 1/(y - {i}))", i + 1)
            }),
            "y = 1/2",
            "",
        ),
        (
            "in a condition",
            nested("1/x", |q, i| {
                format!("piecewise({q} > {i}, 1/(x - {}), 1/(y - {i}))", i + 1)
            }),
            "y = 1/2",
            "",
        ),
        (
            "beside branches without a value",
            defined(nested(start.clone(), move |q, i| {
                let next = i + 1;
                format!("piecewise(t != {next}, {q}, {pole}) + piecewise(y != {next}, {pole}, {i})")
            })),
            "x = 0",
            "",
        ),
        (
            "below a bound symbol with an assumption",
            nested("piecewise(x > 0, 1/y, x)", |q, i| match i % 2 {
                0 => format!(
                    "substitute(piecewise(x > 0, {q} + 1/(y - {i}), {i}), x = x - {})",
                    i + 1
                ),
                _ => format!("derivative(piecewise(x > 0, x*({q}), {i}*x), x, 1)"),
            }),
            "y = 1/2",
            "x: positive",
        ),
        (
            "in turn in each of these places",
            defined(nested(start, move |q, i| match i % 6 {
                0 => format!("piecewise(defined({q}), t + {i}, {})", some(i)),
                1 => format!("piecewise(t > {i}, {q}, {} + 1/(y - {i}))", some(i)),
                2 => format!("piecewise({q} > {i}, t, {})", some(i)),
                3 => format!("substitute({q} + 1/(t - {i}), t = y + {i})"),
                4 => format!("substitute(1/(s - {i}) + {}, s = {q})", some(i)),
                _ => format!("derivative(t*({q}), t, 1)"),
            })),
            "x = 0",
            "t: positive",
        ),
        (
            "in a comparison without a solution, in `derivative`",
            Box::new(|layers| {
                let shape = nest("x", layers, |q, i| {
                    format!("piecewise(1/({q}) == 0, x*{}, 1/(y - {i}))", i + 2)
                });
                format!("derivative({shape}, x, 1)")
            }),
            "z = 1",
            "",
        ),
        (
            "in a comparison without a solution, below `defined`",
            defined(nested("x", |q, i| {
                format!("piecewise(1/log(1/({q})) != 0, x*{}, 1/(y - {i}))", i + 2)
            })),
            "z = 1",
            "",
        ),
        (
            "in a comparison that the assumptions decide, in `derivative`",
            Box::new(|layers| {
                let shape = nest("x", layers, |q, i| {
                    format!("piecewise({q} > 0, x*{}, 1/(y - {i}))", i + 2)
                });
                format!("derivative({shape}, x, 1)")
            }),
            "y = 1/2",
            "x: positive",
        ),
    ]
}

/// Asserts the growth of `operation` on each shape of a substitution that
/// `chosen` picks by its binding.
fn assert_substitutions(operation: &str, pole: &'static str, chosen: fn(&str) -> bool) {
    let shapes = substitutions(pole);
    for (name, shape, binding, scope) in shapes.iter().filter(|(_, _, b, _)| chosen(b)) {
        assert_growth(name, &[2, 3, 4, 6, 8, 12, 16, 24], |layers| {
            let request = Request::new(operation, "", &shape(layers));
            let request = request.with_operand("binding", binding);
            match (operation, *scope) {
                ("subs", _) | (_, "") => request,
                _ => request.with_operand("scope", scope),
            }
        });
    }
}

#[test]
fn the_work_of_f_subs_on_nested_calls_grows_at_most_like_a_fourth_power() {
    assert_substitutions("f-subs", "1/x", |_| true);
    let name = "beside a condition that is kept inside `defined`";
    assert_growth(name, &[2, 3, 4, 6, 8, 12, 16, 24], |layers| {
        let none = "1/(2*y - 1)";
        let shape = nest("x", layers, |q, i| {
            format!("piecewise(defined(piecewise(1/u == 0, 1, {none})), {none}, {q} + {i})")
        });
        Request::new("f-subs", "", &shape).with_operand("binding", "y = 1/2")
    });
}

// The three shapes that bind `x = 0` stand below `defined`, where `subs` meets
// `log(0)` and `1/0` in different ways. The other shapes do not use `pole`.
#[test]
fn the_work_of_subs_on_nested_calls_grows_at_most_like_a_fourth_power() {
    assert_substitutions("subs", "log(x)", |_| true);
    assert_substitutions("subs", "1/x", |binding| binding == "x = 0");
}

/// `count` reciprocals of different sums with `x`, joined by `sign`.
fn reciprocals(count: usize, sign: &str) -> String {
    let parts: Vec<String> = (1..=count).map(|i| format!("1/(x - {i})")).collect();
    parts.join(sign)
}

/// Terms with poles in every layer and without a `piecewise`.
fn poles() -> Vec<(&'static str, Text)> {
    let of = |name: &'static str| -> (&'static str, Text) {
        let layer = move |q: &str, _| format!("{name}(1/({q} - 1))");
        (name, nested("1/x", layer))
    };
    vec![
        of("exp"),
        of("sqrt"),
        of("abs"),
        of("tan"),
        of("log"),
        of("asin"),
        ("quotients", nested("1/x", |q, _| format!("1/({q} + 1)"))),
        (
            "quotients of `exp`",
            nested("1/x", |q, _| format!("1/(exp({q}) + y)")),
        ),
        ("a sum", Box::new(|layers| reciprocals(8 * layers, " + "))),
        ("a product", Box::new(|layers| reciprocals(8 * layers, "*"))),
    ]
}

/// Terms with a `piecewise` in every layer.
fn branches() -> Vec<(&'static str, Text)> {
    vec![
        (
            "the second branch",
            nested("1/x", |q, i| {
                format!("piecewise(x > {i}, 1/(x - {}), {q})", i + 1)
            }),
        ),
        (
            "a divisor in the first branch",
            nested("1/x", |q, i| format!("piecewise(x > {i}, 1/({q} + 1), y)")),
        ),
        (
            "a comparison",
            nested("1/x", |q, i| {
                format!("piecewise({q} > {i}, 1/(x - {}), 1/(y - {i}))", i + 1)
            }),
        ),
        (
            "a comparison below `not`",
            nested("1/x", |q, i| {
                format!("piecewise(not({q} > {i}), 1/(x - {}), 2)", i + 1)
            }),
        ),
    ]
}

/// Terms with `and` or `or` in every layer. The conditions of the layers are
/// those of one `piecewise`, or each layer is a `piecewise`.
fn connectives() -> Vec<(&'static str, Text)> {
    let below = |shape: Text| -> Text {
        Box::new(move |layers| format!("piecewise({}, 1, 2)", shape(layers)))
    };
    vec![
        (
            "`or` below `and`",
            below(nested("x > 0", |q, i| {
                let next = i + 1;
                format!("and(or({q}, 1/(x - {next}) > y), 1/(y - {next}) > x)")
            })),
        ),
        (
            "`or` below `not`",
            below(nested("x > 0", |q, i| {
                format!("not(or({q}, 1/(x - {}) > y))", i + 1)
            })),
        ),
        (
            "`and` in every condition",
            nested("1/x", |q, i| {
                let next = i + 1;
                format!("piecewise(and({q} > {i}, 1/(x - {i}) > y), 1/(x - {next}), 2)")
            }),
        ),
        (
            "`or` in every condition",
            nested("1/x", |q, i| {
                let next = i + 1;
                format!("piecewise(or({q} > {i}, 1/(x - {i}) > y), 1/(x - {next}), 2)")
            }),
        ),
        (
            "`and` below `or` in every condition",
            nested("1/x", |q, i| {
                let next = i + 1;
                format!(
                    "piecewise(or(and({q} > {i}, x > {i}), 1/(x - {i}) > y), 1/(x - {next}), 2)"
                )
            }),
        ),
    ]
}

// The poles of all bound values are joined to the condition at once: one after
// the other, 26 of these bindings run out of the default limits.
#[test]
fn the_work_of_f_subs_on_many_bound_poles_grows_at_most_like_a_square() {
    let kinds: [(&str, Text); 3] = [
        ("1/t", Box::new(|i| format!("1/t{i}"))),
        ("1/(t - i)", Box::new(|i| format!("1/(t - {i})"))),
        (
            "a branch",
            Box::new(|i| format!("piecewise(y > {i}, 1/t{i}, 1)")),
        ),
    ];
    for (name, value) in kinds {
        let request = |bindings: usize| {
            (0..bindings).fold(Request::new("f-subs", "", "y"), |request, i| {
                request.with_operand("binding", &format!("x{i} = {}", value(i)))
            })
        };
        for bindings in [10, 20, 40, 80] {
            let (before, after) = (work(&request(bindings)), work(&request(2 * bindings)));
            assert!(after <= 4 * before, "{name}, {bindings}: {before}, {after}");
        }
        let outcome = kalyx::execute(&request(80), &mut context());
        assert!(outcome.result().is_ok(), "{name}: {outcome:?}");
    }
}

/// The numbers of layers for the questions and the series.
const LAYERS: [usize; 5] = [2, 4, 8, 16, 32];

#[test]
fn the_work_of_f_ask_on_nested_poles_grows_at_most_like_a_fourth_power() {
    let shapes = poles().into_iter().chain(branches()).chain(connectives());
    for (name, shape) in shapes {
        // The condition itself is too long for 32 layers of these.
        let layers = match name {
            "`and` in every condition" | "`or` in every condition" => &[2, 4, 8, 16, 1, 3, 6][..],
            "`and` below `or` in every condition" => &[1, 2, 3, 4, 6, 8],
            _ => &LAYERS,
        };
        assert_growth(name, layers, |layers| {
            Request::new("f-ask", "", &shape(layers))
                .with_operand("property", "real")
                .with_operand("scope", "x: real, y: real")
        });
    }
}

/// The request of the series of `input` in `z` about 0 with the order 1.
fn series(input: &str) -> Request {
    Request::new("f-series", "z", input)
        .with_operand("center", "0")
        .with_operand("order", "1")
}

// Each layer of `log` or `asin` multiplies the length of the condition that the
// series had before the poles were added to it, and so do the connectives in
// every condition: they are not among these shapes.
#[test]
fn the_work_of_f_series_on_nested_poles_grows_at_most_like_a_fourth_power() {
    let kept = |(name, _): &(&str, Text)| !matches!(*name, "log" | "asin");
    let unevaluated = poles().into_iter().filter(kept).chain(branches());
    for (name, shape) in unevaluated.chain(connectives().into_iter().take(2)) {
        assert_growth(name, &LAYERS, |layers| {
            series(&format!("abs(z)*({})", shape(layers)))
        });
    }
    for (name, shape) in poles().into_iter().filter(kept) {
        assert_growth(name, &LAYERS, |layers| series(&shape(layers)));
        assert_growth(name, &LAYERS, |layers| {
            series(&format!("z^2*({}) + z", shape(layers)))
        });
        assert_growth(name, &LAYERS, |layers| {
            series(&format!("(z*(z + 1) - z^2 - z)*({}) + z", shape(layers)))
        });
    }
}

// A coefficient reads the poles of all the others. Its work also grows at most
// 16-fold whenever the layers double.
#[test]
fn the_work_of_a_coefficient_is_at_most_that_of_its_series() {
    for (name, shape) in poles() {
        let mut measured = Vec::new();
        for layers in LAYERS {
            if layers > 4 && matches!(name, "log" | "asin") {
                continue; // the condition of the series is too long
            }
            let request = series(&shape(layers));
            let c = &mut relaxed();
            let mut session = Session::new();
            let stored = session.define("s", &request, c);
            assert!(stored.result().is_ok(), "{name}, {layers}: {stored:?}");
            let coefficient = Request::new("series-coeff", "", "s")
                .with_operand("power", "-1")
                .with_context_version(session.version());
            let c = &mut relaxed();
            let outcome = session.execute(&coefficient, c);
            assert!(outcome.result().is_ok(), "{name}, {layers}: {outcome:?}");
            let bound = work(&request);
            assert!(c.work_used() <= bound, "{name}, {layers}: {bound}");
            measured.push((layers, c.work_used()));
        }
        let pairs = assert_doublings(name, &measured);
        assert_eq!(pairs, measured.len() - 1, "{name}");
    }
}
