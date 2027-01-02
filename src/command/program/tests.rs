//! Unit tests of programs without functions: the commands give what the command
//! entry gives, the local names and the values of the statements, the conditions,
//! the states, the frames and the limits.

use std::collections::BTreeMap;

use crate::assumptions::Assumptions;
use crate::command::values::value_of;
use crate::command::{RoleMeta, RolePresence, operation};
use crate::context::{CancelFlag, Storage, StorageCost};
use crate::program::run_program;
use crate::session::NamedValues;
use crate::syntax::commands::{PROGRAM_COMMANDS, ProgramOperandKind};
use crate::syntax::{UserCallTable, parse_program, parse_scope};
use crate::value::Value;
use crate::{
    Context, Error, ErrorKind, FaultKind, LimitField, LimitId, LimitScope, Limits, MathState,
    Request, Result, Settled, execute,
};

use super::ProgramHost;

// ---------------------------------------------------------------------------
// Helpers

pub(super) fn under(limits: Limits) -> Context {
    Context::new(limits, CancelFlag::new())
}

pub(super) fn fresh() -> Context {
    under(Limits::new())
}

/// Limits that no test reaches unless it lowers one.
pub(super) fn wide() -> Limits {
    Limits::new()
        .with_max_work(u64::MAX)
        .with_max_nodes(1 << 32)
        .with_max_storage_bytes(1 << 40)
        .with_max_frames(1 << 20)
        .with_max_input_bytes(1 << 30)
}

/// The value of `operation` at the command entry without a session.
pub(super) fn entry(operation: &str, input: &str, operands: &[(&str, &str)]) -> Value {
    let request = Request::new(operation, "x", input);
    let request = operands.iter().fold(request, |request, (role, text)| {
        request.with_operand(role, text)
    });
    let outcome = execute(&request, &mut fresh());
    match outcome.result() {
        Ok(Settled::Value(answer)) => value_of(answer, &mut fresh()).unwrap(),
        other => panic!("{operation} {input}: {other:?}"),
    }
}

/// The names of `names`, each with the value of its literal, and the facts.
pub(super) struct Outer {
    pub(super) names: BTreeMap<String, Value>,
    pub(super) facts: Assumptions,
}

impl Outer {
    pub(super) fn new(names: &[(&str, &str)], facts: &str) -> Self {
        let names = names
            .iter()
            .map(|(name, text)| ((*name).to_owned(), entry("literal", text, &[])));
        let facts = match facts {
            "" => Assumptions::new(),
            facts => parse_scope(facts, &mut fresh()).unwrap(),
        };
        Self {
            names: names.collect(),
            facts,
        }
    }

    /// The functions among the names.
    pub(super) fn calls(&self) -> UserCallTable {
        let mut calls = UserCallTable::new();
        for (name, value) in &self.names {
            if let Some(function) = value.as_user_function() {
                calls.insert(name, function.definition().params().len());
            }
        }
        calls
    }

    pub(super) fn run(&self, source: &str, context: &mut Context) -> Result<Settled<Value>> {
        let program = parse_program(source, &self.calls(), &mut under(wide())).unwrap();
        let mut host = ProgramHost::new(NamedValues::new(&self.names, &self.facts));
        run_program(&program, &mut host, context)
    }

    /// The display of the value of `source`, or its state.
    pub(super) fn text(&self, source: &str) -> String {
        match self.run(source, &mut fresh()) {
            Ok(Settled::Value(value)) => value.display(&mut fresh()).unwrap(),
            Ok(Settled::State(state)) => format!("{state:?}"),
            Err(error) => panic!("{source}: {error}"),
        }
    }

    pub(super) fn check(&self, cases: &[(&str, &str)]) {
        for (source, expected) in cases {
            assert_eq!(self.text(source), *expected, "{source}");
        }
    }

    /// The error of `source`, which has neither a span nor a frame.
    pub(super) fn error(&self, source: &str) -> Error {
        let error = self.run(source, &mut fresh()).unwrap_err();
        assert_eq!((error.span(), error.frames().len()), (None, 0), "{source}");
        error
    }

    pub(super) fn fault(&self, source: &str) -> FaultKind {
        match self.error(source).kind() {
            ErrorKind::Fault(kind) => kind,
            other => panic!("{source}: {other:?}"),
        }
    }
}

pub(super) fn nothing() -> Outer {
    Outer::new(&[], "")
}

pub(super) fn exceeded(error: &Error) -> Option<LimitField> {
    match error.exceeded()?.id() {
        LimitId::Field(field) => Some(*field),
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// Commands

/// A command in a program, and its operation, input and operands by role at the command
/// entry.
type Case = (
    &'static str,
    &'static str,
    &'static str,
    &'static [(&'static str, &'static str)],
);

#[test]
fn a_command_gives_what_the_command_entry_gives() {
    let cases: [Case; 18] = [
        ("iter-range(0, 3)", "iter-range", "0", &[("end", "3")]),
        (
            "iter-range(0, 6, 2)",
            "iter-range",
            "0",
            &[("end", "6"), ("step", "2")],
        ),
        ("iter-counter(5, 2)", "iter-counter", "5", &[("step", "2")]),
        ("iter-counter(5)", "iter-counter", "5", &[]),
        ("iter-repeat(\"a\")", "iter-repeat", "\"a\"", &[]),
        ("iter-repeat(x)", "iter-repeat", "x", &[]),
        ("iter-list([1, 2])", "iter-list", "[1, 2]", &[]),
        ("iter-product()", "iter-product", "", &[]),
        (
            "iter-permutations([1, 2, 3], 2)",
            "iter-permutations",
            "[1, 2, 3]",
            &[("count", "2")],
        ),
        (
            "iter-combinations([1, 2, 3], 2)",
            "iter-combinations",
            "[1, 2, 3]",
            &[("count", "2")],
        ),
        ("col-len([1, 2, 3])", "col-len", "[1, 2, 3]", &[]),
        (
            "col-elem(\"abc\", 1)",
            "col-elem",
            "\"abc\"",
            &[("position", "1")],
        ),
        (
            "col-slice([1, 2, 3, 4], 1, 3)",
            "col-slice",
            "[1, 2, 3, 4]",
            &[("start", "1"), ("end", "3")],
        ),
        (
            "col-concat(\"a\", \"b\")",
            "col-concat",
            "\"a\"",
            &[("right", "\"b\"")],
        ),
        (
            "col-equal([x], [1])",
            "col-equal",
            "[x]",
            &[("right", "[1]")],
        ),
        (
            "col-lookup(map(\"k\": 7), \"k\")",
            "col-lookup",
            "map(\"k\": 7)",
            &[("key", "\"k\"")],
        ),
        (
            "col-contains(map(1: 2), 1)",
            "col-contains",
            "map(1: 2)",
            &[("key", "1")],
        ),
        (
            "col-field(record(then: 5), then)",
            "col-field",
            "record(then: 5)",
            &[("field", "then")],
        ),
    ];
    for (command, operation, input, operands) in cases {
        let found = nothing().text(&format!("{{ run {command} }}"));
        let expected = entry(operation, input, operands);
        assert_eq!(found, expected.display(&mut fresh()).unwrap(), "{command}");
    }
}

// Each of the 22 commands is an operation of the dispatch table, and may have as many
// values as that reads: the input, if it has one, and its roles in their order. A word is
// where the operation reads an identifier or a rounding mode. `approx` alone leaves roles
// out: a program writes neither its scope nor its bindings.
#[test]
fn every_command_is_an_operation_with_these_operands() {
    for command in PROGRAM_COMMANDS {
        let name = command.name;
        let meta = operation(name).unwrap_or_else(|| panic!("{name}"));
        assert!(!meta.requires_session() && !meta.reads_variable(), "{name}");
        let input = usize::from(meta.reads_input());
        let required = |role: &&RoleMeta| role.presence() == RolePresence::Required;
        let least = input + meta.roles().iter().filter(required).count();
        let most = input + meta.roles().len();
        match (name, command.counts) {
            ("approx", counts) => {
                let roles: Vec<&str> = meta.roles().iter().map(RoleMeta::name).collect();
                assert_eq!(roles, ["precision", "scope", "binding"]);
                assert_eq!(counts, Some(&[2][..]));
            }
            (_, Some(counts)) => {
                assert_eq!(counts.first(), Some(&least), "{name}");
                assert_eq!(counts.last(), Some(&most), "{name}");
            }
            (_, None) => {
                let repeats = |role: &RoleMeta| role.presence() == RolePresence::Repeatable;
                assert!(input == 0 && meta.roles().iter().all(repeats), "{name}");
            }
        }
        let second = meta.roles().get(1 - input).map(RoleMeta::start_symbol);
        let is_word = matches!(second, Some("identifier" | "rounding"));
        let words = !matches!(command.second, ProgramOperandKind::Value);
        assert_eq!(words, is_word, "{name}: {second:?}");
    }
}

#[test]
fn a_precision_and_a_ball_are_those_of_the_command_entry() {
    for (command, operands) in [
        ("precision(40, nearest)", &[("rounding", "nearest")][..]),
        (
            "precision(40, up, 1/8, 0)",
            &[
                ("rounding", "up"),
                ("abs_tolerance", "1/8"),
                ("rel_tolerance", "0"),
            ],
        ),
        (
            "precision(40, nearest, 1/8, 0, 16, 64, 9)",
            &[
                ("rounding", "nearest"),
                ("abs_tolerance", "1/8"),
                ("rel_tolerance", "0"),
                ("initial_guard_bits", "16"),
                ("max_guard_bits", "64"),
                ("max_iterations", "9"),
            ],
        ),
    ] {
        let found = nothing().text(&format!("{{ run {command} }}"));
        let expected = entry("precision", "40", operands);
        assert_eq!(found, expected.display(&mut fresh()).unwrap(), "{command}");
    }
    let expected = entry("approx", "sqrt(2)", &[("precision", "40"), ("scope", "-")]);
    let expected = expected.display(&mut fresh()).unwrap();
    for source in [
        "{ run approx(sqrt(2), run precision(40, nearest)) }",
        "{ run approx(sqrt(2), 40) }",
        "{ let P = run precision(40, nearest); let s = sqrt(2); run approx(s, P) }",
    ] {
        assert_eq!(nothing().text(source), expected, "{source}");
    }
}

// A tolerance is an expression at the command entry, so a name of another kind can
// stand for its number.
#[test]
fn a_tolerance_is_the_number_for_which_a_name_stands() {
    let mut outer = nothing();
    for (name, value) in [
        ("three", entry("rat-diff", "3*x", &[])),
        ("quarter", entry("alg", "1/4", &[])),
        ("l", entry("literal", "[1]", &[])),
    ] {
        outer.names.insert(name.to_owned(), value);
    }
    let named = outer.text("{ run precision(40, nearest, three, quarter) }");
    let written = outer.text("{ run precision(40, nearest, 3, 1/4) }");
    assert_eq!(named, written);
    assert!(named.contains("abs: 3; rel: 1/4"), "{named}");
    for (tolerance, kind) in [
        ("x", FaultKind::UnknownSymbol),
        ("pi", FaultKind::UnknownSymbol),
        ("l", FaultKind::Unsupported),
    ] {
        let source = format!("{{ run precision(40, nearest, {tolerance}, 1/4) }}");
        assert_eq!(outer.fault(&source), kind, "{source}");
    }
    // The number of bits comes first, as at the command entry.
    let source = "{ run precision(l, nearest, x, 1/4) }";
    assert_eq!(outer.fault(source), FaultKind::Unsupported);
}

// The compiled form keeps no parentheses, in which `literal` takes expressions alone.
#[test]
fn a_name_in_parentheses_is_the_name() {
    let outer = Outer::new(&[("l", "[1, 2]")], "");
    outer.check(&[
        ("{ (l) }", "list(1, 2)"),
        ("{ [(l)] }", "list(list(1, 2))"),
        ("{ run col-len((l)) }", "2"),
    ]);
}

// A function value has the facts of its own, which `approx` checks beside those of the
// session.
#[test]
fn approx_in_a_program_checks_the_facts_that_it_should() {
    let value = entry("fexpr", "2", &[("scope", "w: positive")]);
    let run = |facts: &str| {
        let mut outer = Outer::new(&[], facts);
        outer.names.insert("f".to_owned(), value.clone());
        outer.fault("{ run approx(f, 20) }")
    };
    assert_eq!(run("w: negative"), FaultKind::ContradictoryAssumptions);
    assert_eq!(run(""), FaultKind::UnknownSymbol);
    assert_eq!(run("v: positive"), FaultKind::UnknownSymbol);
}

#[test]
fn commands_take_the_results_of_commands() {
    nothing().check(&[
        ("{ run iter-collect(run iter-range(0, 3)) }", "list(0, 1, 2)"),
        ("{ run iter-collect(run iter-range(0, 6, 2)) }", "list(0, 2, 4)"),
        (
            "{ run iter-collect(run iter-zip(run iter-range(0, 2), run iter-list([\"a\", \"b\"]))) }",
            "list(tuple(0, \"a\"), tuple(1, \"b\"))",
        ),
        ("{ run col-field(run iter-step(run iter-counter(5, 2)), value) }", "5"),
        ("{ run col-len(run iter-collect(run iter-product())) }", "1"),
    ]);
}

#[test]
fn an_error_of_a_command_names_no_operand() {
    for (source, kind) in [
        ("{ run col-elem([1], 5) }", FaultKind::Unsupported),
        ("{ run col-len(1) }", FaultKind::Unsupported),
        ("{ run iter-range(0, 3, 0) }", FaultKind::InvalidInterval),
        ("{ run iter-collect([1]) }", FaultKind::Unsupported),
        ("{ run approx(1, \"a\") }", FaultKind::Unsupported),
        ("{ run precision(x, up) }", FaultKind::Unsupported),
        ("{ 1/0 }", FaultKind::DivisionByZero),
        ("{ [1] + 1 }", FaultKind::Unsupported),
    ] {
        assert_eq!(nothing().fault(source), kind, "{source}");
    }
}

// Every command that a program can write, with every number of operands, every word and
// values of every kind: none of them reaches a fault of the library.
#[test]
fn no_command_ends_in_an_internal_error() {
    let names = [
        ("n", "2"),
        ("z", "0"),
        ("h", "1/2"),
        ("s", "\"ab\""),
        ("l", "[1, x]"),
        ("t", "tuple(1, 2)"),
        ("r", "record(x: 1)"),
        ("m", "map(1: 2)"),
        ("u", "x + 1"),
    ];
    let mut outer = Outer::new(&names, "x: real");
    let with_operations = [
        ("i", entry("iter-list", "[1, 2]", &[])),
        ("c", entry("iter-counter", "0", &[])),
        ("p", entry("precision", "32", &[("rounding", "nearest")])),
        (
            "b",
            entry("ball", "8", &[("real_lower", "0"), ("real_upper", "1")]),
        ),
    ];
    for (name, value) in with_operations {
        outer.names.insert(name.to_owned(), value);
    }
    let values: Vec<String> = outer.names.keys().cloned().collect();
    let mut runs = 0;
    for command in PROGRAM_COMMANDS {
        let words: &[&str] = match command.second {
            ProgramOperandKind::Value => &[""],
            ProgramOperandKind::AnyWord => &["x", "pi", "true"],
            ProgramOperandKind::Word(words) => words,
        };
        for &count in command.counts.unwrap_or(&[0, 1, 2, 3]) {
            for word in words {
                // Two values in turn, which gives every pair of them.
                for (first, second) in values
                    .iter()
                    .flat_map(|first| values.iter().map(move |second| (first, second)))
                {
                    let mut operands: Vec<&str> = [first, second]
                        .into_iter()
                        .cycle()
                        .take(count)
                        .map(String::as_str)
                        .collect();
                    if let (Some(second), false) = (operands.get_mut(1), word.is_empty()) {
                        *second = word;
                    }
                    let source = format!("{{ run {}({}) }}", command.name, operands.join(", "));
                    if let Err(error) = outer.run(&source, &mut fresh()) {
                        let internal = ErrorKind::Fault(FaultKind::Internal);
                        assert_ne!(error.kind(), internal, "{source}");
                    }
                    runs += 1;
                }
            }
        }
    }
    assert!(runs > 5_000, "{runs}");
}

#[test]
fn a_state_of_a_command_ends_the_program() {
    let precision = "run precision(40, nearest, 1/1000000000000, 0, 16, 16, 1)";
    for source in [
        format!("{{ run approx(exp(1), {precision}) }}"),
        format!("{{ for k in [1, 2] do {{ run approx(exp(1), {precision}) }}; 1/0 }}"),
    ] {
        let state = MathState::IterationLimit;
        assert_eq!(nothing().text(&source), format!("{state:?}"), "{source}");
    }
}

// ---------------------------------------------------------------------------
// Names and the values of statements

#[test]
fn a_loop_changes_the_names_of_its_frame_alone() {
    Outer::new(&[("a", "100")], "").check(&[
        (
            "{ let t = 0; for x in run iter-range(0, 4) do { let t = t + x }; t }",
            "6",
        ),
        ("{ for x in [1, 2] do { let a = a + x }; a }", "100"),
        ("{ for x in [1, 2] do { let a = a + x; a } }", "tuple()"),
        ("{ let a = a + 1; a }", "101"),
        (
            "{ let x = 0; for x in [1, 2] do { let x = x + 1 }; x }",
            "0",
        ),
        // The loops of a branch change names of the branch.
        (
            "{ let t = 1; if true then { for x in [1, 2] do { let t = t + x }; t } else { 0 } }",
            "4",
        ),
        (
            "{ let t = 1; for k in [1, 2] do { if k > 0 then { let t = 7 } else { 0 } }; t }",
            "1",
        ),
        // Such a branch keeps its names also where a loop in it changes them.
        (
            "{ let t = 1; for k in [1] do { if true then \
             { for x in [1, 2] do { let t = t + x }; t } else { 0 } }; t }",
            "1",
        ),
        // An inner loop changes the name of the round around it, and that of the
        // body of the program.
        (
            "{ let t = 0; for j in [1, 2] do { let u = 0; \
             for k in [1, 2] do { let u = u + k; let t = t + u } }; t }",
            "8",
        ),
        ("{ for k in [1, 2] do { k }; k }", "k"),
    ]);
}

#[test]
fn a_block_has_the_value_of_its_last_statement() {
    nothing().check(&[
        ("{ 1; 2 }", "2"),
        ("{ 1; let a = 3 }", "3"),
        ("{ for k in [] do { k } }", "tuple()"),
        (
            "{ let t = 0; for k in [1, 2] do { let t = t + k; return 9 }; t }",
            "3",
        ),
        ("{ if 1 < 2 then { return \"a\" } else { 2 } }", "\"a\""),
    ]);
}

#[test]
fn a_loop_goes_through_an_iterator_a_list_or_a_tuple() {
    let sum =
        |source: &str| format!("{{ let t = 0; for k in {source} do {{ let t = t + k }}; t }}");
    for source in ["run iter-range(1, 4)", "[1, 2, 3]", "(1, 2, 3)"] {
        assert_eq!(nothing().text(&sum(source)), "6", "{source}");
    }
    for source in ["3", "\"abc\"", "record(a: 1)", "map(1: 2)", "true"] {
        let kind = nothing().fault(&sum(source));
        assert_eq!(kind, FaultKind::Unsupported, "{source}");
    }
}

// One name as a whole is its value; in an expression, the symbols of the value
// are none that the expression binds.
#[test]
fn a_name_stands_for_its_value() {
    Outer::new(&[("R", "x + 2"), ("l", "[1, x]")], "").check(&[
        ("{ R }", "2 + x"),
        ("{ l }", "list(1, x)"),
        ("{ q }", "q"),
        ("{ let x = 5; R }", "2 + x"),
        ("{ let x = 5; R + x }", "7 + x"),
        ("{ [R, l] }", "list(2 + x, list(1, x))"),
        (
            "{ let s = \"q\\\"\\n\"; [s, \"\\t\"] }",
            "list(\"q\\\"\\n\", \"\\t\")",
        ),
        ("{ 1.25 + 1/4 }", "3/2"),
    ]);
    let kept = Outer::new(&[("R", "x + 2")], "").text("{ substitute(R, x = 7) }");
    assert!(kept.contains('x'), "{kept}");
}

// ---------------------------------------------------------------------------
// Conditions

#[test]
fn an_if_runs_the_chosen_branch_alone() {
    let positive = Outer::new(&[("t", "true"), ("n", "3")], "y: positive");
    positive.check(&[
        ("{ if n == 3 then { 1 } else { 1/0 } }", "1"),
        ("{ if n < 3 then { 1/0 } else { 2 } }", "2"),
        ("{ if t then { 1 } else { 1/0 } }", "1"),
        ("{ if (false) then { 1/0 } else { 2 } }", "2"),
        ("{ if run col-equal([n], [3]) then { 1 } else { 2 } }", "1"),
        ("{ if and(n > 1, not(n > 5)) then { 1 } else { 2 } }", "1"),
        ("{ if y > 0 then { 1 } else { 2 } }", "1"),
        ("{ if is_positive(y) then { 1 } else { 2 } }", "1"),
        ("{ if z > 0 then { 1 } else { 2 } }", "Undecided"),
        (
            "{ if run col-equal(z, 1) then { 1 } else { 2 } }",
            "Undecided",
        ),
        (
            "{ for k in [1] do { if z > 0 then { 1 } else { 2 } }; 3 }",
            "Undecided",
        ),
    ]);
    for source in [
        "{ if n then { 1 } else { 2 } }",
        "{ if \"a\" then { 1 } else { 2 } }",
        "{ if [1] == [1] then { 1 } else { 2 } }",
    ] {
        assert_eq!(positive.fault(source), FaultKind::Unsupported, "{source}");
    }
}

// An expression is what `literal` gives for it, a `substitute` and a
// `derivative` kept as written.
#[test]
fn an_expression_is_that_of_literal() {
    for text in [
        "substitute(x + 2, x = 7)",
        "derivative(t^2, t, 1)",
        "(1 + 2)*x - x",
        "0/z",
        "{ \"k\": (1, 2), 3: sqrt(8) }",
        "{ a: -2^2, b: 2^-1 }",
        "root(t^2 - 2, 1)",
        "pi",
    ] {
        let expected = entry("literal", text, &[]).display(&mut fresh()).unwrap();
        assert_eq!(
            nothing().text(&format!("{{ ({text}) }}")),
            expected,
            "{text}"
        );
    }
}

// A condition on a part that may have no value is open until the assumptions
// give it one.
#[test]
fn a_condition_without_a_value_decides_nothing() {
    for (facts, expected) in [("", "Undecided"), ("z: positive", "1")] {
        let outer = Outer::new(&[], facts);
        assert_eq!(
            outer.text("{ if 0/z == 0 then { 1 } else { 2 } }"),
            expected,
            "{facts}"
        );
    }
    nothing().check(&[("{ if 1/z == 1/z then { 1 } else { 2 } }", "Undecided")]);
}

// ---------------------------------------------------------------------------
// Frames and limits

#[test]
fn a_program_opens_one_frame_and_gives_everything_back() {
    let source = "{ let t = 0; for k in run iter-range(0, 2000) do { let t = t + k }; t }";
    let wide = Limits::new().with_max_work(1_000_000);
    let c = &mut under(wide.with_max_frames(1));
    let found = nothing().run(source, c).unwrap();
    let Settled::Value(value) = found else {
        panic!("{found:?}");
    };
    assert_eq!(value.display(c).unwrap(), "1999000");
    assert_eq!((c.open_frames(), c.retained()), (0, Storage::ZERO));

    let error = nothing()
        .run("{ 1 }", &mut under(Limits::new().with_max_frames(0)))
        .unwrap_err();
    assert_eq!(exceeded(&error), Some(LimitField::Frames));
    for (source, limits, field) in [
        (source, Limits::new().with_max_work(5_000), LimitField::Work),
        (
            "{ let a = \"abcdefgh\"; let b = [a, a]; 1/0 }",
            Limits::new().with_max_nodes(3),
            LimitField::Nodes,
        ),
    ] {
        let c = &mut under(limits);
        let error = nothing().run(source, c).unwrap_err();
        assert_eq!(exceeded(&error), Some(field), "{source}");
        assert_eq!((c.open_frames(), c.retained()), (0, Storage::ZERO));
    }
}

// The binding of the name and the value that waits are counted together.
#[test]
fn local_names_and_waiting_values_fit_exactly() {
    let text = entry("literal", "\"abcdefghijklmnopqrstuvwxyz\"", &[]);
    let source = "{ let name = \"abcdefghijklmnopqrstuvwxyz\" }";
    let needed = 2 * text.storage().bytes + 4;
    let run = |bytes| {
        let c = &mut under(Limits::new().with_max_storage_bytes(bytes));
        nothing().run(source, c).map(|_| ())
    };
    run(needed).unwrap();
    let error = run(needed - 1).unwrap_err();
    assert_eq!(exceeded(&error), Some(LimitField::StorageBytes));
    let scope = error.exceeded().unwrap().scope();
    assert_eq!(scope, Some(LimitScope::Frame));
}
