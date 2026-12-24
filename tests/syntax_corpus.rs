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

#[path = "support/syntax_operands.rs"]
mod syntax_operands;

use kalyx::assumptions::{Assumptions, Property};
use kalyx::context::CancelFlag;
use kalyx::syntax::{parse_binding, parse_condition, parse_real_set, parse_scope};
use kalyx::{Context, Error, ErrorKind, FaultKind, Limits, parse};
use sha2::{Digest, Sha256};

use syntax_operands::{
    Operand, Rows, Start, answer_vectors, command_line_cases, fixtures, library_observations,
    root_calls,
};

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
