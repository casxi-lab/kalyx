//! The results of the parser on the inputs of releases 0.1 and 0.2.
//!
//! The rows of `vectors/r02.tsv`, of the slices of the full vectors that
//! those releases replay and of 17 fixtures hold 28,971 operands. Each is
//! read here through the public entry point of its start symbol, and its
//! outcome is the display text of its value, or the kind, the limit and the
//! span of its error, with the work that the request used. The digests of the
//! outcomes below were taken before the grammar of release 0.3 was added, so
//! they show that the grammar of an entry point may grow without a change of
//! what an input meant before, of the place where another input fails, or of
//! what either costs. They are not to be updated for a change of the grammar.

#![allow(
    clippy::expect_used,
    clippy::unwrap_used,
    clippy::panic,
    reason = "the helpers of the tests unwrap the rows that tests/vectors.rs checks, and a scope without a known name is a mistake of the test"
)]

#[allow(
    dead_code,
    reason = "the module also serves tests/vectors.rs, which checks all six files; the corpus reads three of them"
)]
mod full_vectors;

use full_vectors::{CLI_CASES, File, LIBRARY, ROOT_CALLS};
use kalyx::assumptions::{Assumptions, Property};
use kalyx::context::CancelFlag;
use kalyx::syntax::{parse_binding, parse_condition, parse_real_set, parse_scope};
use kalyx::{Context, Error, ErrorKind, FaultKind, Limits, parse};
use sha2::{Digest, Sha256};

// ---------------------------------------------------------------------------
// The operands

/// A start symbol of the grammar.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Start {
    Input,
    Condition,
    Binding,
    Scope,
    Set,
}

/// An operand: its start symbol and its text.
type Operand = (Start, String);

/// The rows of one source, each with its operands in order.
type Rows = Vec<Vec<Operand>>;

const R02: &str = include_str!("../vectors/r02.tsv");

/// The commands of `cli_cases.tsv` whose cases releases 0.1 and 0.2 replay.
const COMMANDS: [&str; 65] = [
    "alg",
    "alg-at",
    "alg-compare",
    "alg-root",
    "apart",
    "ask",
    "at",
    "complex",
    "complex-at",
    "complex-equal",
    "complex-imag",
    "complex-minpoly",
    "complex-real",
    "complex-root",
    "complex-roots",
    "compose",
    "conjugate",
    "contains",
    "count-roots",
    "diff",
    "discriminant",
    "divrem",
    "eval",
    "expand",
    "f-ask",
    "f-diff",
    "f-refine",
    "f-series",
    "f-subs",
    "factor",
    "fexpr",
    "field-element",
    "field-value",
    "gcd",
    "gcdex",
    "ineq",
    "interval",
    "mdiff",
    "mdiv",
    "mfactor",
    "mgcd",
    "minpoly",
    "mp-at",
    "mpoly",
    "msubs",
    "norm2",
    "number-field",
    "poly-ring",
    "principal-root",
    "radical",
    "rat-diff",
    "refine",
    "rel-and",
    "rel-not",
    "rel-or",
    "resultant",
    "roots",
    "set",
    "set-complement",
    "set-difference",
    "set-intersect",
    "set-union",
    "simplify",
    "squarefree",
    "subs",
];

/// The commands of `COMMANDS` whose first operand is an assumption scope.
const SCOPED_COMMANDS: [&str; 7] = [
    "ask", "f-ask", "f-diff", "f-refine", "f-series", "f-subs", "fexpr",
];

/// The commands of `COMMANDS` whose operands with a `=` are bindings.
const BINDING_COMMANDS: [&str; 3] = ["f-subs", "msubs", "subs"];

/// The commands of `COMMANDS` whose operands are real sets.
const SET_COMMANDS: [&str; 5] = [
    "set",
    "set-complement",
    "set-difference",
    "set-intersect",
    "set-union",
];

/// The operations of `library.tsv` that releases 0.1 and 0.2 replay for every
/// input; they replay `expand` for `POLYNOMIALS` alone.
const OPERATIONS: [&str; 4] = ["ask", "diff", "parse", "simplify"];

/// The inputs of `library.tsv` that denote a polynomial.
const POLYNOMIALS: [&str; 8] = ["(-x)^2", "(x+x)^3", "-x", "-x^3", "0", "0^0", "x", "x+x-x"];

/// The requests of `root_calls.tsv` that releases 0.1 and 0.2 replay.
const REQUESTS: [&str; 6] = [
    "parse",
    "refine positive",
    "ask real",
    "substitute -8",
    "differentiate",
    "series",
];

/// The fixtures of releases 0.1 and 0.2, each with its columns that hold an
/// expression.
const FIXTURES: [(&str, &[usize]); 17] = [
    (include_str!("fixtures/advanced_algebra.tsv"), &[0, 1]),
    (include_str!("fixtures/calculus_rational.tsv"), &[0, 1]),
    (include_str!("fixtures/coefficients.tsv"), &[2]),
    (include_str!("fixtures/complex_roots.tsv"), &[0]),
    (include_str!("fixtures/factorization.tsv"), &[1]),
    (include_str!("fixtures/functions.tsv"), &[0]),
    (include_str!("fixtures/integer_paths.tsv"), &[1]),
    (include_str!("fixtures/multivariate.tsv"), &[0]),
    (include_str!("fixtures/multivariate_factors.tsv"), &[0]),
    (include_str!("fixtures/partial_fractions.tsv"), &[0, 1]),
    (
        include_str!("fixtures/polynomial_algorithms.tsv"),
        &[0, 1, 2, 3],
    ),
    (include_str!("fixtures/rational_functions.tsv"), &[0, 1, 2]),
    (include_str!("fixtures/real-roots.tsv"), &[1, 3, 4]),
    (
        include_str!("fixtures/real_algebraic.tsv"),
        &[0, 1, 2, 4, 5],
    ),
    (include_str!("fixtures/real_relations.tsv"), &[1]),
    (include_str!("fixtures/root-count-work.tsv"), &[1]),
    (include_str!("fixtures/symbolic.tsv"), &[0, 1, 2, 3]),
];

fn input(text: &str) -> Operand {
    (Start::Input, text.to_owned())
}

/// The scope that the column `scope` of the full vectors names, if any.
fn named_scope(name: &str) -> Option<Operand> {
    let text = match name {
        "none" => return None,
        "real" => "x: real",
        "pos" => "x: positive",
        "neg" => "x: negative",
        other => panic!("no scope is named {other}"),
    };
    Some((Start::Scope, text.to_owned()))
}

/// The rows of `file` after its header row, with their fields decoded; the
/// value of a field that holds none is the empty text.
fn decoded(file: &File) -> Vec<Vec<String>> {
    let lines = full_vectors::lines(file.bytes).unwrap();
    let (header, rows) = lines.split_first().unwrap();
    assert_eq!(header.as_slice(), file.columns, "{}", file.name);
    rows.iter()
        .map(|fields| {
            fields
                .iter()
                .map(|field| full_vectors::decode(field).unwrap().unwrap_or_default())
                .collect()
        })
        .collect()
}

/// The inputs of the answer vectors, and the answers of those that have one.
fn answer_vectors() -> Rows {
    R02.lines()
        .skip(1)
        .map(|line| {
            let fields: Vec<&str> = line.split('\t').collect();
            let mut operands = vec![input(fields[3])];
            if fields[4] == "ok" {
                operands.push(input(fields[5]));
            }
            operands
        })
        .collect()
}

/// The operands of the command-line cases, without their options.
fn command_line_cases() -> Rows {
    decoded(&CLI_CASES)
        .iter()
        .filter(|fields| COMMANDS.contains(&fields[2].as_str()))
        .map(|fields| command_line_operands(&fields[2], &fields[3]))
        .collect()
}

/// The operands of `command` among its tab-separated `arguments`. The
/// options `--work` and `--var` are left out with their values; without a
/// value, an option is read as an operand.
fn command_line_operands(command: &str, arguments: &str) -> Vec<Operand> {
    if arguments.is_empty() {
        return Vec::new();
    }
    let arguments: Vec<&str> = arguments.split('\t').collect();
    let mut texts = Vec::new();
    let mut index = 0;
    while index < arguments.len() {
        if ["--work", "--var"].contains(&arguments[index]) && index + 1 < arguments.len() {
            index += 2;
        } else {
            texts.push(arguments[index]);
            index += 1;
        }
    }
    texts
        .iter()
        .enumerate()
        .filter_map(|(position, text)| command_line_operand(command, position, text))
        .collect()
}

/// The operand `text` at `position` of `command`, whose start symbol follows
/// from the command. A scope stands in braces there, which `scope_input` does
/// not have, and one without facts is no operand.
fn command_line_operand(command: &str, position: usize, text: &str) -> Option<Operand> {
    if position == 0 && SCOPED_COMMANDS.contains(&command) {
        let facts = text
            .strip_prefix('{')
            .and_then(|rest| rest.strip_suffix('}'))
            .map_or(text, str::trim);
        return (!facts.is_empty()).then(|| (Start::Scope, facts.to_owned()));
    }
    let start = if BINDING_COMMANDS.contains(&command) && text.contains('=') && !text.contains("==")
    {
        Start::Binding
    } else if SET_COMMANDS.contains(&command) {
        Start::Set
    } else {
        Start::Input
    };
    Some((start, text.to_owned()))
}

/// The operands of the library observations: the input, the scope and the
/// answer, whose condition after ` where ` is an operand of its own.
fn library_observations() -> Rows {
    decoded(&LIBRARY)
        .iter()
        .filter(|fields| {
            let (operation, text) = (fields[2].as_str(), fields[3].as_str());
            OPERATIONS.contains(&operation)
                || (operation == "expand" && POLYNOMIALS.contains(&text))
        })
        .map(|fields| {
            let mut operands = vec![input(&fields[3])];
            operands.extend(named_scope(&fields[1]));
            if fields[6] == "ok" && fields[2] != "ask" && !fields[7].is_empty() {
                match fields[7].split_once(" where ") {
                    Some((value, condition)) => {
                        operands.push(input(value.trim()));
                        operands.push((Start::Condition, condition.trim().to_owned()));
                    }
                    None => operands.push(input(fields[7].trim())),
                }
            }
            operands
        })
        .collect()
}

/// The operands of the root calls: the source and the scope.
fn root_calls() -> Rows {
    decoded(&ROOT_CALLS)
        .iter()
        .filter(|fields| REQUESTS.contains(&fields[2].as_str()))
        .map(|fields| {
            let mut operands = vec![input(&fields[3])];
            operands.extend(named_scope(&fields[1]));
            operands
        })
        .collect()
}

/// The expressions of the fixtures.
fn fixtures() -> Rows {
    let mut rows = Vec::new();
    for (text, columns) in FIXTURES {
        for line in text.lines().skip(1).filter(|line| !line.is_empty()) {
            let fields: Vec<&str> = line.split('\t').collect();
            rows.push(
                columns
                    .iter()
                    .map(|column| input(fields[*column]))
                    .collect(),
            );
        }
    }
    rows
}

// ---------------------------------------------------------------------------
// The outcomes

/// The outcome of an operand under the default limits: the display text of
/// its value or its error, and the work of the entry point alone, since the
/// value is displayed under a context of its own.
fn outcome((start, text): &Operand) -> (Result<String, Error>, u64) {
    let c = &mut fresh();
    let shown = match start {
        Start::Input => parse(text, c).and_then(|term| term.display(&mut fresh())),
        Start::Condition => parse_condition(text, c).and_then(|term| term.display(&mut fresh())),
        Start::Binding => parse_binding(text, c).and_then(|(name, term)| {
            let value = term.display(&mut fresh())?;
            Ok(format!("{name} = {value}"))
        }),
        Start::Scope => parse_scope(text, c).map(|scope| scope_answers(text, &scope)),
        Start::Set => parse_real_set(text, c).and_then(|set| set.format_display(&mut fresh())),
    };
    (shown, c.work_used())
}

fn fresh() -> Context {
    Context::new(Limits::new(), CancelFlag::new())
}

/// What `scope` answers for the nine properties of every symbol of the facts
/// in `text`, since a scope has no public display.
fn scope_answers(text: &str, scope: &Assumptions) -> String {
    let mut answers = format!("{} symbols", scope.len());
    for fact in text.split(',') {
        let name = fact.split(':').next().unwrap().trim();
        for property in Property::ALL {
            let (truth, _) = scope.ask_symbol(name, property, &mut fresh()).unwrap();
            answers.push_str(&format!(", {name} {property} {truth:?}"));
        }
    }
    answers
}

/// The line of `operand` in its digest.
fn line(operand: &Operand, outcome: &Result<String, Error>, work: u64) -> String {
    let (start, text) = operand;
    let shown = match outcome {
        Ok(value) => format!("value {value:?}"),
        Err(error) => {
            let limit = error.exceeded().map_or_else(String::new, |exceeded| {
                format!(
                    " {} {:?} {:?}",
                    exceeded.id().name(),
                    exceeded.scope(),
                    exceeded.amount()
                )
            });
            let span = error.span().unwrap();
            format!(
                "error {:?}{limit} {}..{}",
                error.kind(),
                span.start(),
                span.end()
            )
        }
    };
    format!("{start:?} {text:?} {shown} work {work}\n")
}

/// The operands of one start symbol in one source: their number, the number
/// of those that do not fail with `Syntax`, and the digest of their outcomes.
struct Expected {
    start: Start,
    operands: usize,
    admitted: usize,
    digest: &'static str,
}

/// Compares the outcomes of `rows` with `expected`.
fn compare(source: &str, count: usize, rows: &Rows, expected: &[Expected]) {
    assert_eq!(rows.len(), count, "{source}: rows");
    let mut covered = 0;
    let mut found = Vec::new();
    for group in expected {
        let mut hasher = Sha256::new();
        let mut operands = 0;
        let mut admitted = 0;
        for operand in rows
            .iter()
            .flatten()
            .filter(|(start, _)| *start == group.start)
        {
            let (outcome, work) = outcome(operand);
            let rejected = matches!(
                &outcome,
                Err(error) if error.kind() == ErrorKind::Fault(FaultKind::Syntax)
            );
            operands += 1;
            admitted += usize::from(!rejected);
            hasher.update(line(operand, &outcome, work));
        }
        let digest: String = hasher
            .finalize()
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect();
        covered += operands;
        found.push((group.start, operands, admitted, digest));
    }
    let total = rows.iter().map(Vec::len).sum::<usize>();
    assert_eq!(covered, total, "{source}: operands without a digest");
    let wanted: Vec<_> = expected
        .iter()
        .map(|group| {
            (
                group.start,
                group.operands,
                group.admitted,
                group.digest.to_owned(),
            )
        })
        .collect();
    assert_eq!(found, wanted, "{source}: the outcomes of its operands");
}

// ---------------------------------------------------------------------------
// The tests

#[test]
fn the_outcomes_of_the_answer_vectors_are_unchanged() {
    compare(
        "r02.tsv",
        58,
        &answer_vectors(),
        &[Expected {
            start: Start::Input,
            operands: 107,
            admitted: 106,
            digest: "993a6c32ac2da3ae91d57af99a28cb5bf838b8750cb8ab099c8d898e0eeadd09",
        }],
    );
}

#[test]
fn the_outcomes_of_the_command_line_cases_are_unchanged() {
    compare(
        "cli_cases.tsv",
        160,
        &command_line_cases(),
        &[
            Expected {
                start: Start::Input,
                operands: 255,
                admitted: 214,
                digest: "6e32b7c3c6af7c199f56d5692a632347b26dfe8f95a7f713c1ef4f9ab71f66af",
            },
            Expected {
                start: Start::Binding,
                operands: 17,
                admitted: 15,
                digest: "20a88a5e5ccc6fe789a72aaee2d17b0d028f117853427f7e1c88fdb33502418c",
            },
            Expected {
                start: Start::Scope,
                operands: 4,
                admitted: 4,
                digest: "b12d08a688135935973d0497af77e29787b653d204c3c371f4ce551817aeba0b",
            },
            Expected {
                start: Start::Set,
                operands: 8,
                admitted: 0,
                digest: "ebad428b1a8b28adcb875e1ca0b124afc4841be08a5bb90ae9c4ec765b599830",
            },
        ],
    );
}

#[test]
fn the_outcomes_of_the_library_observations_are_unchanged() {
    compare(
        "library.tsv",
        9_853,
        &library_observations(),
        &[
            Expected {
                start: Start::Input,
                operands: 12_016,
                admitted: 11_547,
                digest: "4534341d99f27f0999db626dabd2b8e25dcde6711158c54dd82660e42be84045",
            },
            Expected {
                start: Start::Condition,
                operands: 231,
                admitted: 165,
                digest: "d60e01cc3d86e551c3040d3eee7d3524a384498a23638fa7e3683d326b0ee4ff",
            },
            Expected {
                start: Start::Scope,
                operands: 6_888,
                admitted: 6_888,
                digest: "76f6ddc4411d78272e80804b2cb17b1feb241805c07ce74f1a0357ef6551425f",
            },
        ],
    );
}

#[test]
fn the_outcomes_of_the_root_calls_are_unchanged() {
    compare(
        "root_calls.tsv",
        972,
        &root_calls(),
        &[
            Expected {
                start: Start::Input,
                operands: 972,
                admitted: 888,
                digest: "20fd3e95929324db3c9cbbc2617a50d5de02e5cf16bb350492a93a8269a6da1f",
            },
            Expected {
                start: Start::Scope,
                operands: 486,
                admitted: 486,
                digest: "b069c3f3229f27eea2ec098260131aecff57957f4519b4f25a6609890b8213c3",
            },
        ],
    );
}

#[test]
fn the_outcomes_of_the_fixtures_are_unchanged() {
    compare(
        "tests/fixtures",
        3_536,
        &fixtures(),
        &[Expected {
            start: Start::Input,
            operands: 7_987,
            admitted: 7_987,
            digest: "5f21bff8031ad324e9bd74c440eac52a6b351a221865a6da8dd7e581f0650787",
        }],
    );
}
