//! The operands of the inputs of releases 0.1 and 0.2: 28,971 of them, each
//! with the start symbol of the grammar that reads it, from the rows of
//! `vectors/r02.tsv`, of the slices of the full vectors that those releases
//! replay and of 17 fixtures. `tests/syntax_corpus.rs` checks their outcomes,
//! and the unit tests of `src/program.rs` compare two readers on those of
//! `input`.

#[allow(
    dead_code,
    reason = "the module also serves tests/vectors.rs, which checks all six files; the corpus reads three of them"
)]
#[path = "../full_vectors/mod.rs"]
mod full_vectors;

use full_vectors::{CLI_CASES, File, LIBRARY, ROOT_CALLS};

/// A start symbol of the grammar.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Start {
    Input,
    Condition,
    Binding,
    Scope,
    Set,
}

/// An operand: its start symbol and its text.
pub type Operand = (Start, String);

/// The rows of one source, each with its operands in order.
pub type Rows = Vec<Vec<Operand>>;

const R02: &str = include_str!("../../vectors/r02.tsv");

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
    (include_str!("../fixtures/advanced_algebra.tsv"), &[0, 1]),
    (include_str!("../fixtures/calculus_rational.tsv"), &[0, 1]),
    (include_str!("../fixtures/coefficients.tsv"), &[2]),
    (include_str!("../fixtures/complex_roots.tsv"), &[0]),
    (include_str!("../fixtures/factorization.tsv"), &[1]),
    (include_str!("../fixtures/functions.tsv"), &[0]),
    (include_str!("../fixtures/integer_paths.tsv"), &[1]),
    (include_str!("../fixtures/multivariate.tsv"), &[0]),
    (include_str!("../fixtures/multivariate_factors.tsv"), &[0]),
    (include_str!("../fixtures/partial_fractions.tsv"), &[0, 1]),
    (
        include_str!("../fixtures/polynomial_algorithms.tsv"),
        &[0, 1, 2, 3],
    ),
    (
        include_str!("../fixtures/rational_functions.tsv"),
        &[0, 1, 2],
    ),
    (include_str!("../fixtures/real-roots.tsv"), &[1, 3, 4]),
    (
        include_str!("../fixtures/real_algebraic.tsv"),
        &[0, 1, 2, 4, 5],
    ),
    (include_str!("../fixtures/real_relations.tsv"), &[1]),
    (include_str!("../fixtures/root-count-work.tsv"), &[1]),
    (include_str!("../fixtures/symbolic.tsv"), &[0, 1, 2, 3]),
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
pub fn answer_vectors() -> Rows {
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
pub fn command_line_cases() -> Rows {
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
pub fn library_observations() -> Rows {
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
pub fn root_calls() -> Rows {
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
pub fn fixtures() -> Rows {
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
