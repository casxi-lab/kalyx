//! The slice replay of the full vectors in `vectors/`, the outcomes of the
//! earlier implementation.
//!
//! A slice is the part of the full vectors that one capability answers. The
//! table `SLICES` names each slice by its command-line case selection (either
//! the `command` column of `cli_cases.tsv` or an explicit list of row `id`
//! values when a slice owns a subset of a shared command or non-dispatch CLI
//! invocations), the requests of its root calls (the `request` column of
//! `root_calls.tsv`) and the operations of its library observations (the
//! `operation` column of `library.tsv`, with the inputs that the slice takes of
//! them), and states the rows that it selects in each file. Rows outside every
//! slice are the remaining `repl` sessions and command-line cases of later
//! releases, the integration test inventory, the terminal session transcripts,
//! which `repl/tests/replay.rs` replays, and the library `expand` observations
//! and root calls that no slice names. They are neither replayed here nor
//! counted as pending, and a test checks how many there are.
//!
//! A slice is enabled when its entry in `SLICES` is marked enabled and the
//! dispatch table of the command entry registers every command that it selects
//! by name, and pending otherwise. The replay reads the three files once and
//! replays the rows of an enabled slice, each row that it runs as one request
//! through `execute`, but for the cases of `assume` and `assumptions`, which
//! run in a session. It compares only the answer, read with `parse` and
//! compared by canonical form (except that a string, list, tuple, record or
//! map answer is read whole with `parse_literal` without splitting ` where `
//! or ` assuming ` and compared by `stored_eq`, and a truth value is compared
//! by its keyword), the result state and the error kind, never display text or
//! work, and reports a row that no request can express yet as a difference. A
//! scope, a ring and the operands of a command become entries of the operand
//! table of the request, and a condition and a scope of an answer are split
//! from its text. The rows of the pending slices are counted.
//!
//! A case of `assume` or `assumptions` runs through `Session::execute` in a new
//! session, a case of `assume` as up to two requests. Its answer is a scope,
//! whose text is compared, since it is canonical.
//!
//! The rows about the command line itself, its usage errors, its help and the
//! place of its options, run through the program instead of `execute`:
//! `PROGRAM_CASES` names them, with what the program does today and, where
//! that differs from the row, why.
//! The cases of the interactive session run in the tests of the crate `repl/`,
//! which has its program; `SESSION_CASES` names the test of each.
//! `vectors/README.md` states how a row becomes a request and under which
//! limits it runs.

#![allow(
    clippy::expect_used,
    clippy::unwrap_used,
    clippy::panic,
    reason = "the helpers of the tests unwrap the rows that tests/vectors.rs checks, and the tests panic with the differences that they find"
)]

#[path = "support/expected.rs"]
mod expected;
#[allow(
    dead_code,
    reason = "the module also serves tests/vectors.rs, which checks all six files; the replay reads three of them"
)]
mod full_vectors;

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::process::{Command, Stdio};
use std::sync::OnceLock;

use expected::{
    Expected, FrozenApproxConverged, FrozenApproxExpected, Named, compare_outcome, is_name, named,
    parse_frozen_approx_expected, rewrite_frozen_algebraic_literals, scope_argument, split_answer,
    translate_frozen_real_set, wide,
};
use full_vectors::{CLI_CASES, File, INTEGRATION_TESTS, LIBRARY, ROOT_CALLS};
use kalyx::command::{Answer, operation, serialize};
use kalyx::context::CancelFlag;
use kalyx::number::Rational;
use kalyx::numerical::{NumericMethod, Rounding};
use kalyx::session::Session;
use kalyx::{Context, Guarantee, LimitField, Limits, Outcome, Request, Settled, execute};

// ---------------------------------------------------------------------------
// The slices

/// A library operation of a slice.
struct Operation {
    /// The `operation` column of `library.tsv`.
    name: &'static str,
    /// The kalyx command of the operation, by the table of the library
    /// observations in `vectors/README.md`.
    command: &'static str,
    /// The operands of the command beyond its variable and input, by the
    /// same table, each as its role and text: entries of the operand table
    /// of the request.
    operands: &'static [(&'static str, &'static str)],
    /// The inputs that the slice takes, or none for every input.
    inputs: &'static [&'static str],
    /// Whether the command answers every scope with the same request. A
    /// scope assumes a property of `x`; the polynomial expansion takes no
    /// scope, since an assumption on `x` does not change a polynomial. The
    /// rows of every other operation in a scope other than `none` give the
    /// request the entry of the role `scope`.
    scope_free: bool,
}

/// Whether a slice is enabled for replay or pending a future capability.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SliceState {
    Enabled,
    #[allow(dead_code, reason = "no slice waits for a capability at present")]
    Pending,
}

/// How a slice selects rows from `cli_cases.tsv`.
#[derive(Clone, Copy, Debug)]
enum CliSelector {
    /// Select every `cli_cases.tsv` row whose `command` column appears here.
    /// When the slice is enabled, every listed command must be registered in
    /// the dispatch table.
    Commands(&'static [&'static str]),
    /// Select only the `cli_cases.tsv` rows with these exact `id` values.
    /// Used when a slice owns a subset of a shared command (such as `program`
    /// or `repl`) or non-dispatch CLI invocations (such as `--help`, `-`, or
    /// `unknown`).
    Ids(&'static [&'static str]),
}

/// A slice of the full vectors.
struct Slice {
    /// The name of the capability.
    name: &'static str,
    /// Whether this slice is enabled for replay or pending.
    state: SliceState,
    /// How command-line cases in `cli_cases.tsv` are selected.
    cli: CliSelector,
    /// The requests of its root calls.
    requests: &'static [&'static str],
    /// The operations of its library observations.
    operations: &'static [Operation],
    /// The rows that it selects in `cli_cases.tsv`, `library.tsv` and
    /// `root_calls.tsv`.
    rows: [usize; 3],
}

/// The eight inputs of `library.tsv` that denote a polynomial in
/// $\mathbb{Q}[x]$ in the syntax of release 0.1.
const POLYNOMIAL_INPUTS: [&str; 8] = ["(-x)^2", "(x+x)^3", "-x", "-x^3", "0", "0^0", "x", "x+x-x"];

/// The 8 command-line cases of the `command_line` slice (including the
/// missing-command row whose raw `command` column is `-`, decoded as `None`).
const COMMAND_LINE_CLI_IDS: &[&str] = &[
    "interface/help-lists-mat-add",
    "interface/help-lists-mat-mul",
    "interface/help-lists-mat-scale",
    "interface/help-lists-mat-sub",
    "interface/help-lists-matrix",
    "interface/help-lists-transpose",
    "interface/missing-command-is-a-usage-error",
    "interface/unknown-command-is-a-usage-error",
];

/// The 7 `program` command-line cases of the `programs` slice.
const PROGRAMS_CLI_IDS: &[&str] = &[
    "environment/collections-program-keeps-string-text",
    "environment/program-calls-user-function",
    "environment/program-extra-operand-is-a-usage-error",
    "environment/program-invalid-work-is-a-usage-error",
    "environment/program-rejects-missing-argument",
    "environment/program-without-body-is-a-usage-error",
    "environment/program-work-limit",
];

/// The 10 command-line cases (9 `repl` rows and 1 `program` row) of the
/// `terminal_session` slice.
const TERMINAL_SESSION_CLI_IDS: &[&str] = &[
    "environment/collections-keyed-repl",
    "environment/collections-repl-session",
    "interface/repl-arguments-are-a-usage-error",
    "interface/repl-assignment-session-succeeds",
    "interface/repl-blank-lines-and-unterminated-quit-succeed",
    "interface/repl-empty-input-succeeds",
    "interface/repl-help-lists-clear",
    "interface/repl-starts-without-earlier-bindings",
    "interface/repl-unterminated-failing-line-fails",
    "numerics/approx-reports-the-iteration-limit",
];

/// The 9 `repl` rows of the `terminal_session` slice, in the order of their ids,
/// each with the test of `repl/tests/replay.rs` that replays it. The tests of this
/// package cannot run the program `kalyx-repl`; a test there holds this table to
/// its own.
const SESSION_CASES: [(&str, &str); 9] = [
    (
        "environment/collections-keyed-repl",
        "the_sessions_of_the_command_line_cases_replay",
    ),
    (
        "environment/collections-repl-session",
        "the_sessions_of_the_command_line_cases_replay",
    ),
    (
        "interface/repl-arguments-are-a-usage-error",
        "another_argument_of_the_program_is_a_usage_error",
    ),
    (
        "interface/repl-assignment-session-succeeds",
        "the_sessions_of_the_command_line_cases_replay",
    ),
    (
        "interface/repl-blank-lines-and-unterminated-quit-succeed",
        "the_sessions_of_the_command_line_cases_replay",
    ),
    (
        "interface/repl-empty-input-succeeds",
        "the_sessions_of_the_command_line_cases_replay",
    ),
    (
        "interface/repl-help-lists-clear",
        "the_help_names_the_command_that_clears",
    ),
    (
        "interface/repl-starts-without-earlier-bindings",
        "the_sessions_of_the_command_line_cases_replay",
    ),
    (
        "interface/repl-unterminated-failing-line-fails",
        "the_sessions_of_the_command_line_cases_replay",
    ),
];

/// The slices: the 15 slices of releases 0.1 and 0.2, followed by those of
/// release 0.3.
static SLICES: [Slice; 23] = [
    Slice {
        name: "exact_numbers",
        state: SliceState::Enabled,
        cli: CliSelector::Commands(&["eval"]),
        requests: &[],
        operations: &[],
        rows: [9, 0, 0],
    },
    Slice {
        name: "polynomials",
        state: SliceState::Enabled,
        cli: CliSelector::Commands(&["expand", "diff"]),
        requests: &[],
        operations: &[Operation {
            name: "expand",
            command: "expand",
            operands: &[],
            inputs: &POLYNOMIAL_INPUTS,
            scope_free: true,
        }],
        rows: [5, 256, 0],
    },
    Slice {
        name: "function_expressions",
        state: SliceState::Enabled,
        cli: CliSelector::Commands(&["fexpr", "simplify"]),
        requests: &["parse"],
        operations: &[
            Operation {
                name: "parse",
                command: "fexpr",
                operands: &[],
                inputs: &[],
                scope_free: false,
            },
            Operation {
                name: "simplify",
                command: "simplify",
                operands: &[],
                inputs: &[],
                scope_free: false,
            },
        ],
        rows: [7, 3_645, 162],
    },
    Slice {
        name: "questions_and_refinement",
        state: SliceState::Enabled,
        cli: CliSelector::Commands(&["f-refine", "ask", "f-ask"]),
        requests: &["refine positive", "ask real"],
        operations: &[Operation {
            name: "ask",
            command: "f-ask",
            operands: &[("property", "positive")],
            inputs: &[],
            scope_free: false,
        }],
        rows: [3, 2_976, 324],
    },
    Slice {
        name: "substitution",
        state: SliceState::Enabled,
        cli: CliSelector::Commands(&["f-subs", "subs", "at"]),
        requests: &["substitute -8"],
        operations: &[],
        rows: [20, 0, 162],
    },
    Slice {
        name: "function_derivatives",
        state: SliceState::Enabled,
        cli: CliSelector::Commands(&["f-diff", "rat-diff"]),
        requests: &["differentiate"],
        operations: &[Operation {
            name: "diff",
            command: "f-diff",
            operands: &[("order", "1")],
            inputs: &[],
            scope_free: false,
        }],
        rows: [6, 2_976, 162],
    },
    Slice {
        name: "series",
        state: SliceState::Enabled,
        cli: CliSelector::Commands(&["f-series"]),
        requests: &["series"],
        operations: &[],
        rows: [2, 0, 162],
    },
    Slice {
        name: "univariate_polynomials",
        state: SliceState::Enabled,
        cli: CliSelector::Commands(&[
            "compose",
            "discriminant",
            "divrem",
            "gcd",
            "gcdex",
            "resultant",
            "squarefree",
        ]),
        requests: &[],
        operations: &[],
        rows: [16, 0, 0],
    },
    Slice {
        name: "univariate_factorization",
        state: SliceState::Enabled,
        cli: CliSelector::Commands(&["factor", "apart"]),
        requests: &[],
        operations: &[],
        rows: [7, 0, 0],
    },
    Slice {
        name: "multivariate_polynomials",
        state: SliceState::Enabled,
        cli: CliSelector::Commands(&[
            "mdiff",
            "mdiv",
            "mfactor",
            "mgcd",
            "mp-at",
            "mpoly",
            "msubs",
            "poly-ring",
        ]),
        requests: &[],
        operations: &[],
        rows: [17, 0, 0],
    },
    Slice {
        name: "real_roots",
        state: SliceState::Enabled,
        cli: CliSelector::Commands(&["roots", "count-roots", "refine"]),
        requests: &[],
        operations: &[],
        rows: [12, 0, 0],
    },
    Slice {
        name: "real_algebraic_numbers",
        state: SliceState::Enabled,
        cli: CliSelector::Commands(&[
            "alg",
            "alg-root",
            "radical",
            "alg-compare",
            "minpoly",
            "alg-at",
        ]),
        requests: &[],
        operations: &[],
        rows: [12, 0, 0],
    },
    Slice {
        name: "complex_algebraic_numbers",
        state: SliceState::Enabled,
        cli: CliSelector::Commands(&[
            "complex",
            "complex-at",
            "complex-equal",
            "complex-imag",
            "complex-minpoly",
            "complex-real",
            "complex-root",
            "complex-roots",
            "conjugate",
            "norm2",
            "principal-root",
        ]),
        requests: &[],
        operations: &[],
        rows: [19, 0, 0],
    },
    Slice {
        name: "number_fields",
        state: SliceState::Enabled,
        cli: CliSelector::Commands(&["field-element", "field-value", "number-field"]),
        requests: &[],
        operations: &[],
        rows: [6, 0, 0],
    },
    Slice {
        name: "real_sets_and_inequalities",
        state: SliceState::Enabled,
        cli: CliSelector::Commands(&[
            "contains",
            "ineq",
            "interval",
            "rel-and",
            "rel-not",
            "rel-or",
            "set",
            "set-complement",
            "set-difference",
            "set-intersect",
            "set-union",
        ]),
        requests: &[],
        operations: &[],
        rows: [19, 0, 0],
    },
    Slice {
        name: "numerical_rounding",
        state: SliceState::Enabled,
        cli: CliSelector::Commands(&["round"]),
        requests: &[],
        operations: &[],
        rows: [1, 0, 0],
    },
    Slice {
        name: "numerical_evaluation",
        state: SliceState::Enabled,
        cli: CliSelector::Commands(&["approx"]),
        requests: &["approximate 2", "approximate -8"],
        operations: &[],
        rows: [3, 0, 324],
    },
    Slice {
        name: "binary64_scalar_fixtures",
        state: SliceState::Enabled,
        cli: CliSelector::Commands(&[]),
        requests: &[],
        operations: &[],
        rows: [0, 0, 0],
    },
    Slice {
        name: "collections",
        state: SliceState::Enabled,
        cli: CliSelector::Commands(&[
            "col-concat",
            "col-contains",
            "col-elem",
            "col-equal",
            "col-field",
            "col-len",
            "col-lookup",
            "col-slice",
        ]),
        requests: &[],
        operations: &[],
        rows: [15, 0, 0],
    },
    Slice {
        name: "session_environment",
        state: SliceState::Enabled,
        cli: CliSelector::Commands(&SESSION_COMMANDS),
        requests: &[],
        operations: &[],
        rows: [4, 0, 0],
    },
    Slice {
        name: "command_line",
        state: SliceState::Enabled,
        cli: CliSelector::Ids(COMMAND_LINE_CLI_IDS),
        requests: &[],
        operations: &[],
        rows: [8, 0, 0],
    },
    Slice {
        name: "programs",
        state: SliceState::Enabled,
        cli: CliSelector::Ids(PROGRAMS_CLI_IDS),
        requests: &[],
        operations: &[],
        rows: [7, 0, 0],
    },
    Slice {
        name: "terminal_session",
        state: SliceState::Enabled,
        cli: CliSelector::Ids(TERMINAL_SESSION_CLI_IDS),
        requests: &[],
        operations: &[],
        rows: [10, 0, 0],
    },
];

/// The slice named `name`.
fn slice(name: &str) -> &'static Slice {
    SLICES
        .iter()
        .find(|slice| slice.name == name)
        .unwrap_or_else(|| panic!("no slice {name}"))
}

/// Whether the dispatch table of the command entry registers `command`, read
/// from its metadata: `execute` fails an operation that needs a session as it
/// fails a name that the table does not hold.
fn registered(command: &str) -> bool {
    operation(command).is_some()
}

/// Whether `slice` is marked enabled and every command that it selects by
/// name is registered in the dispatch table.
fn enabled(slice: &Slice) -> bool {
    if slice.state != SliceState::Enabled {
        return false;
    }
    match slice.cli {
        CliSelector::Commands(commands) => commands.iter().all(|command| registered(command)),
        CliSelector::Ids(_) => true,
    }
}

// ---------------------------------------------------------------------------
// The rows

/// One row of a file of the full vectors, with its fields decoded.
struct Row {
    /// The columns of the file.
    columns: &'static [&'static str],
    /// The values of the fields, `None` for `-`.
    fields: Vec<Option<String>>,
}

impl Row {
    /// The value of `column`, `None` for `-`.
    fn get(&self, column: &str) -> Option<&str> {
        let index = self
            .columns
            .iter()
            .position(|known| *known == column)
            .unwrap_or_else(|| panic!("no column {column}"));
        self.fields[index].as_deref()
    }

    /// The value of `column`, which the row has.
    fn text(&self, column: &str) -> &str {
        self.get(column)
            .unwrap_or_else(|| panic!("no value in the column {column}"))
    }
}

/// The rows of `file`, read from `bytes`.
fn read(file: &File, bytes: &[u8]) -> Vec<Row> {
    let lines = full_vectors::lines(bytes).unwrap();
    let (header, rows) = lines.split_first().unwrap();
    assert_eq!(header.as_slice(), file.columns, "{}", file.name);
    rows.iter()
        .map(|fields| Row {
            columns: file.columns,
            fields: fields
                .iter()
                .map(|field| full_vectors::decode(field).unwrap())
                .collect(),
        })
        .collect()
}

/// The rows of the three files that the slices select from.
struct Vectors {
    cli: Vec<Row>,
    library: Vec<Row>,
    root_calls: Vec<Row>,
}

impl Vectors {
    /// The rows of the three files, read from their bytes.
    fn read(cli: &[u8], library: &[u8], root_calls: &[u8]) -> Self {
        Self {
            cli: read(&CLI_CASES, cli),
            library: read(&LIBRARY, library),
            root_calls: read(&ROOT_CALLS, root_calls),
        }
    }
}

/// The full vectors, read once for all the tests of this file.
fn vectors() -> &'static Vectors {
    static VECTORS: OnceLock<Vectors> = OnceLock::new();
    VECTORS.get_or_init(|| Vectors::read(CLI_CASES.bytes, LIBRARY.bytes, ROOT_CALLS.bytes))
}

/// The rows that a slice selects.
struct Selection<'v> {
    cli: Vec<&'v Row>,
    library: Vec<(&'static Operation, &'v Row)>,
    root_calls: Vec<&'v Row>,
}

impl Selection<'_> {
    /// The numbers of the selected rows, by file.
    fn rows(&self) -> [usize; 3] {
        [self.cli.len(), self.library.len(), self.root_calls.len()]
    }
}

/// The rows of `vectors` that `slice` selects: its command-line cases (by
/// command name or explicit row id), the library observations of its
/// operations and inputs, and the root calls of its requests.
fn select<'v>(slice: &'static Slice, vectors: &'v Vectors) -> Selection<'v> {
    let cli = match slice.cli {
        CliSelector::Commands(commands) => vectors
            .cli
            .iter()
            .filter(|row| {
                row.get("command")
                    .is_some_and(|command| commands.contains(&command))
            })
            .collect(),
        CliSelector::Ids(ids) => vectors
            .cli
            .iter()
            .filter(|row| ids.contains(&row.text("id")))
            .collect(),
    };
    let library = vectors
        .library
        .iter()
        .filter_map(|row| {
            let (name, input) = (row.text("operation"), row.text("input"));
            slice
                .operations
                .iter()
                .find(|operation| {
                    operation.name == name
                        && (operation.inputs.is_empty() || operation.inputs.contains(&input))
                })
                .map(|operation| (operation, row))
        })
        .collect();
    let root_calls = vectors
        .root_calls
        .iter()
        .filter(|row| slice.requests.contains(&row.text("request")))
        .collect();
    Selection {
        cli,
        library,
        root_calls,
    }
}

// ---------------------------------------------------------------------------
// The replay

/// The full budget of a library observation, above the work of every
/// request of the file in the earlier work units.
const FULL_BUDGET: u64 = 1_000_000;

/// What the replay of one row did.
enum Disposition {
    /// The row ran as a request; `Err` says how its outcome differs from
    /// the expectation of the row.
    Compared(Result<(), String>),
    /// The row ran through the command-line program, as its entry of
    /// `PROGRAM_CASES` says; `Err` says how the program differs from the
    /// entry.
    Program(Result<(), String>),
    /// The row is one of `SESSION_CASES`, which the tests of `repl/` replay.
    Session,
    /// A budget in the earlier work units other than 0 and the full budget,
    /// whose outcome depends on how work is counted: not compared.
    Budget,
}

/// What the replay of the rows of one slice found.
#[derive(Debug, Default)]
struct Replay {
    /// The rows that ran and were compared.
    compared: usize,
    /// The rows that ran through the command-line program.
    program: usize,
    /// The rows that the tests of `repl/` replay.
    session: usize,
    /// The rows under a budget that depends on how work is counted, not
    /// compared.
    budget: usize,
    /// One line for each row whose outcome differs: the file, the id, what
    /// the row expects and what kalyx gave.
    differences: Vec<String>,
    /// The `(file, id)` pairs of differing rows.
    differing_ids: Vec<(&'static str, String)>,
}

impl Replay {
    fn add(&mut self, file: &File, row: &Row, disposition: Disposition) {
        let result = match disposition {
            Disposition::Compared(result) => {
                self.compared += 1;
                result
            }
            Disposition::Program(result) => {
                self.program += 1;
                result
            }
            Disposition::Session => {
                self.session += 1;
                return;
            }
            Disposition::Budget => {
                self.budget += 1;
                return;
            }
        };
        if let Err(difference) = result {
            let id = row.text("id");
            self.differences
                .push(format!("{} {id}: {difference}", file.name));
            self.differing_ids.push((file.name, id.to_owned()));
        }
    }
}

/// Replays every row of `selection`.
fn replay(selection: &Selection<'_>) -> Replay {
    let mut replay = Replay::default();
    for row in &selection.cli {
        replay.add(&CLI_CASES, row, cli_case(row));
    }
    for (operation, row) in &selection.library {
        replay.add(&LIBRARY, row, observation(operation, row));
    }
    for row in &selection.root_calls {
        replay.add(&ROOT_CALLS, row, root_call(row));
    }
    replay
}

/// The outcome of `request` under `limits`, in a context whose flag is
/// cancelled before the request when `cancelled` holds.
fn run(request: &Request, limits: Limits, cancelled: bool) -> Outcome {
    let flag = CancelFlag::new();
    if cancelled {
        flag.cancel();
    }
    let mut context = Context::new(limits, flag);
    execute(request, &mut context)
}

/// The request of a command-line case, with the limits that it runs under
/// and the field that a `ResourceLimit` must name, or how the case is
/// replayed without a request. Its arguments are the input, `--var NAME`,
/// the variable, `x` when it is not given, and `--work N`, the budget; the
/// case runs under the default limits, with `max_work=0` for `--work 0`, and
/// with `max_work=N` for the other budgets of `PROGRAM_CASES`. A scope
/// argument such as `{x:positive}` becomes the entry of the role
/// `scope`, and a ring argument such as `Q[x,y]:lex` the entries of the
/// roles `variables` and `monomial_order`; after them a request takes one
/// argument, its input.
fn cli_request(row: &Row) -> Result<(Request, Limits, Option<LimitField>), Disposition> {
    if row.text("kind") == "usage" {
        return Err(Disposition::Compared(Err(
            "a usage error without an entry in `PROGRAM_CASES`".to_owned(),
        )));
    }
    let args: Vec<&str> = row
        .get("args")
        .map_or_else(Vec::new, |args| args.split('\t').collect());
    let mut variable = "x";
    let mut budget = None;
    let mut operands = Vec::new();
    let mut entries: Vec<(&str, String)> = Vec::new();
    let mut items = args.iter();
    while let Some(&item) = items.next() {
        match item {
            "--var" => match items.next() {
                Some(&name) => variable = name,
                None => {
                    return Err(Disposition::Compared(Err(
                        "`--var` without a name".to_owned()
                    )));
                }
            },
            "--work" => match items.next().and_then(|n| n.parse::<u64>().ok()) {
                Some(n) => budget = Some(n),
                None => {
                    return Err(Disposition::Compared(Err(
                        "`--work` without a budget".to_owned()
                    )));
                }
            },
            operand => {
                if let Some(scope) = scope_argument(operand) {
                    entries.extend(scope.map(|text| ("scope", text)));
                } else if let Some((variables, order)) = ring_argument(operand) {
                    entries.push(("variables", variables));
                    entries.push(("monomial_order", order));
                } else {
                    operands.push(operand);
                }
            }
        }
    }
    if budget.is_some_and(|n| n != 0) && program_case(row.text("id")).is_none() {
        return Err(Disposition::Budget);
    }
    let command = row.text("command");
    let (input, extra_operands): (String, Vec<(&str, String)>) =
        match (command, operands.as_slice()) {
            ("divrem", [input, second]) => {
                ((*input).to_owned(), vec![("divisor", (*second).to_owned())])
            }
            ("gcd" | "gcdex" | "resultant", [input, second]) => {
                ((*input).to_owned(), vec![("right", (*second).to_owned())])
            }
            ("compose", [input, second]) => {
                ((*input).to_owned(), vec![("inner", (*second).to_owned())])
            }
            ("refine", [input, width]) => {
                ((*input).to_owned(), vec![("width", (*width).to_owned())])
            }
            ("ask" | "f-ask", [input, property]) => (
                (*input).to_owned(),
                vec![("property", (*property).to_owned())],
            ),
            ("count-roots", [input, lower, upper]) => {
                let mut bounds = Vec::new();
                if *lower != "-inf" {
                    bounds.push(("lower", (*lower).to_owned()));
                }
                if *upper != "inf" {
                    bounds.push(("upper", (*upper).to_owned()));
                }
                ((*input).to_owned(), bounds)
            }
            ("poly-ring", [vars, order]) => (
                String::new(),
                vec![
                    ("variables", (*vars).to_owned()),
                    ("monomial_order", (*order).to_owned()),
                ],
            ),
            ("mdiv", [input, divisors @ ..]) => (
                (*input).to_owned(),
                divisors
                    .iter()
                    .map(|d| ("divisor", (*d).to_owned()))
                    .collect(),
            ),
            ("mgcd", [input, right]) => ((*input).to_owned(), vec![("right", (*right).to_owned())]),
            ("mp-at", [input, values @ ..]) => (
                (*input).to_owned(),
                values.iter().map(|v| ("value", (*v).to_owned())).collect(),
            ),
            ("msubs", [input, bindings @ ..]) => (
                (*input).to_owned(),
                bindings
                    .iter()
                    .map(|b| ("binding", (*b).to_owned()))
                    .collect(),
            ),
            ("mdiff", [input, var]) => {
                variable = *var;
                ((*input).to_owned(), Vec::new())
            }
            ("f-diff", [input, var, order]) => {
                variable = *var;
                ((*input).to_owned(), vec![("order", (*order).to_owned())])
            }
            ("f-diff", [input, var]) => {
                variable = *var;
                ((*input).to_owned(), Vec::new())
            }
            ("f-series", [input, var, center, order]) => {
                variable = *var;
                (
                    (*input).to_owned(),
                    vec![
                        ("center", (*center).to_owned()),
                        ("order", (*order).to_owned()),
                    ],
                )
            }
            ("alg-root", [input, index]) => {
                ((*input).to_owned(), vec![("index", (*index).to_owned())])
            }
            ("radical", [input, degree]) => {
                ((*input).to_owned(), vec![("degree", (*degree).to_owned())])
            }
            ("alg-compare", [input, right]) => {
                ((*input).to_owned(), vec![("right", (*right).to_owned())])
            }
            ("alg-at", [input, point]) => {
                ((*input).to_owned(), vec![("point", (*point).to_owned())])
            }
            ("minpoly", []) => (String::new(), Vec::new()),
            ("at", [input, point]) => ((*input).to_owned(), vec![("point", (*point).to_owned())]),
            ("subs" | "f-subs", [input, bindings @ ..]) => (
                (*input).to_owned(),
                bindings
                    .iter()
                    .map(|b| ("binding", (*b).to_owned()))
                    .collect(),
            ),
            ("complex-root", [input, index]) => {
                ((*input).to_owned(), vec![("index", (*index).to_owned())])
            }
            ("principal-root", [input, degree]) => {
                ((*input).to_owned(), vec![("degree", (*degree).to_owned())])
            }
            ("complex-equal", [input, right]) => {
                ((*input).to_owned(), vec![("right", (*right).to_owned())])
            }
            ("complex-at", [input, point]) => {
                ((*input).to_owned(), vec![("point", (*point).to_owned())])
            }
            ("ineq", [lhs, op, rhs]) => (format!("{lhs} {op} {rhs}"), Vec::new()),
            ("ineq", [single]) => ((*single).to_owned(), Vec::new()),
            ("interval", [lo, hi, flags]) => {
                let bytes = flags.as_bytes();
                if bytes.len() != 2 {
                    return Err(Disposition::Compared(Err(format!(
                        "unmappable frozen interval flags `{flags}`"
                    ))));
                }
                let bracketed = format!("{}{lo}, {hi}{}", bytes[0] as char, bytes[1] as char);
                let Some(translated) = translate_frozen_real_set(&bracketed) else {
                    return Err(Disposition::Compared(Err(format!(
                        "unmappable frozen interval `interval {lo} {hi} {flags}`"
                    ))));
                };
                (translated, Vec::new())
            }
            ("set" | "set-complement", [arg]) => {
                let Some(translated) = translate_frozen_real_set(arg) else {
                    return Err(Disposition::Compared(Err(format!(
                        "unmappable frozen real set `{arg}`"
                    ))));
                };
                (translated, Vec::new())
            }
            ("set-union" | "set-intersect" | "set-difference", [left, right]) => {
                let Some(left_t) = translate_frozen_real_set(left) else {
                    return Err(Disposition::Compared(Err(format!(
                        "unmappable frozen real set `{left}`"
                    ))));
                };
                let Some(right_t) = translate_frozen_real_set(right) else {
                    return Err(Disposition::Compared(Err(format!(
                        "unmappable frozen real set `{right}`"
                    ))));
                };
                (left_t, vec![("right", right_t)])
            }
            ("contains", [set_arg, point]) => {
                let Some(set_t) = translate_frozen_real_set(set_arg) else {
                    return Err(Disposition::Compared(Err(format!(
                        "unmappable frozen real set `{set_arg}`"
                    ))));
                };
                (set_t, vec![("point", (*point).to_owned())])
            }
            ("rel-and" | "rel-or", [left, right]) => {
                ((*left).to_owned(), vec![("right", (*right).to_owned())])
            }
            ("rel-not", [arg]) => ((*arg).to_owned(), Vec::new()),
            ("number-field", [poly, embedding]) => (
                (*poly).to_owned(),
                vec![("embedding", (*embedding).to_owned())],
            ),
            ("field-element" | "field-value", [field_arg, expr]) => {
                ((*expr).to_owned(), vec![("field", (*field_arg).to_owned())])
            }
            ("round", [bits, rounding, value]) => (
                (*value).to_owned(),
                vec![
                    ("bits", (*bits).to_owned()),
                    ("rounding", (*rounding).to_owned()),
                ],
            ),
            ("approx", [precision, input, bindings @ ..]) => {
                let mut ops = vec![("precision", (*precision).to_owned())];
                if !entries.iter().any(|(role, _)| *role == "scope") {
                    ops.push(("scope", "-".to_owned()));
                }
                for binding in bindings {
                    ops.push(("binding", (*binding).to_owned()));
                }
                ((*input).to_owned(), ops)
            }
            ("col-len", [input]) => ((*input).to_owned(), Vec::new()),
            ("col-elem", [input, position]) => (
                (*input).to_owned(),
                vec![("position", (*position).to_owned())],
            ),
            ("col-elem", [input]) => ((*input).to_owned(), Vec::new()),
            ("col-slice", [input, start, end]) => (
                (*input).to_owned(),
                vec![("start", (*start).to_owned()), ("end", (*end).to_owned())],
            ),
            ("col-concat" | "col-equal", [input, right]) => {
                ((*input).to_owned(), vec![("right", (*right).to_owned())])
            }
            ("col-field", [input, field]) => {
                ((*input).to_owned(), vec![("field", (*field).to_owned())])
            }
            ("col-lookup" | "col-contains", [input, key]) => {
                ((*input).to_owned(), vec![("key", (*key).to_owned())])
            }
            (
                "divrem" | "gcd" | "gcdex" | "resultant" | "compose" | "refine" | "count-roots"
                | "ask" | "f-ask" | "poly-ring" | "mdiv" | "mgcd" | "mp-at" | "msubs" | "mdiff"
                | "f-diff" | "f-series" | "alg-root" | "radical" | "alg-compare" | "alg-at" | "at"
                | "subs" | "f-subs" | "complex-root" | "principal-root" | "complex-equal"
                | "complex-at" | "ineq" | "interval" | "set" | "set-union" | "set-intersect"
                | "set-difference" | "set-complement" | "contains" | "rel-and" | "rel-or"
                | "rel-not" | "number-field" | "field-element" | "field-value" | "round" | "approx"
                | "col-len" | "col-elem" | "col-slice" | "col-concat" | "col-equal" | "col-field"
                | "col-lookup" | "col-contains",
                _,
            ) => {
                return Err(Disposition::Compared(Err(format!(
                    "{} operands for `{command}`",
                    operands.len()
                ))));
            }
            ("program", [source]) => {
                let written = WRITTEN_PROGRAMS.iter().find(|(row, _)| row == source);
                let text = written.map_or(*source, |(_, text)| *text);
                (text.to_owned(), Vec::new())
            }
            (_, [input]) => ((*input).to_owned(), Vec::new()),
            _ => {
                return Err(Disposition::Compared(Err(format!(
                    "{} operands, where a request has one input",
                    operands.len()
                ))));
            }
        };
    let (limits, field) = match budget {
        Some(0) => (Limits::new().with_max_work(0), Some(LimitField::Work)),
        Some(budget) => (Limits::new().with_max_work(budget), None),
        None => (Limits::new(), None),
    };
    let rewritten_input = rewrite_frozen_algebraic_literals(&input);
    let mut request = Request::new(command, variable, &rewritten_input);
    for (role, text) in &entries {
        request = request.with_operand(role, text);
    }
    for (role, text) in extra_operands {
        let rewritten = match role {
            "scope" | "variables" | "monomial_order" | "property" | "binding" | "bits"
            | "rounding" | "precision" => text,
            _ => rewrite_frozen_algebraic_literals(&text),
        };
        request = request.with_operand(role, &rewritten);
    }
    Ok((request, limits, field))
}

/// The variables and the monomial order of a ring argument of the earlier
/// command-line program, `Q[x,y]:lex`, as the texts of the roles `variables`,
/// `x, y` with a space after each `,`, and `monomial_order`, `lex`; the
/// ring without variables `Q[]:lex` has the empty text of `variables`.
/// `None` for an argument that is no ring.
fn ring_argument(item: &str) -> Option<(String, String)> {
    let (variables, order) = item.strip_prefix("Q[")?.split_once("]:")?;
    let names: Vec<&str> = if variables.is_empty() {
        Vec::new()
    } else {
        variables.split(',').map(str::trim).collect()
    };
    if !names.iter().all(|name| is_name(name)) || !is_name(order) {
        return None;
    }
    Some((names.join(", "), order.to_owned()))
}

/// The commands of the cases that run in a session.
const SESSION_COMMANDS: [&str; 2] = ["assume", "assumptions"];

/// The requests of a case of `SESSION_COMMANDS`, which run one after another in
/// a new session. The argument of `assumptions` is a scope, the entry of the
/// role `scope`. The arguments of `assume` are a scope, a name, a property and
/// `true` or `false`, for the scope with one fact more: the scope is assumed
/// first, unless it is empty, and then the fact, with a `!` before the
/// property for `false`. `Err` says why a case has no such requests.
fn session_requests(row: &Row) -> Result<Vec<Request>, String> {
    let scope = |text: &str| scope_argument(text).ok_or_else(|| format!("no scope: {text}"));
    let arguments = row_arguments(row);
    match arguments.as_slice() {
        [
            "assume",
            assumed,
            name,
            property,
            holds @ ("true" | "false"),
        ] => {
            let sign = if *holds == "true" { "" } else { "!" };
            let fact = format!("{name}: {sign}{property}");
            let steps = scope(assumed)?.into_iter().chain([fact]);
            Ok(steps
                .map(|facts| Request::new("assume", "x", &facts))
                .collect())
        }
        ["assumptions", written] => {
            let request = Request::new("assumptions", "x", "");
            Ok(vec![match scope(written)? {
                Some(facts) => request.with_operand("scope", &facts),
                None => request,
            }])
        }
        _ => Err(format!("no request of a session: {arguments:?}")),
    }
}

/// Runs `request` on the present version of `session` under the default
/// limits, and returns its outcome and its line.
fn run_in_session(session: &mut Session, request: Request) -> (Outcome, String) {
    let request = request.with_context_version(session.version());
    let mut context = Context::new(Limits::new(), CancelFlag::new());
    let outcome = session.execute(&request, &mut context);
    let line = serialize(&outcome, &mut context).expect("the outcome has a line");
    (outcome, String::from_utf8(line).expect("a line is UTF-8"))
}

/// The line of `assumptions` in `session`, which holds the version of the
/// session and all its assumptions.
fn assumed(session: &mut Session) -> String {
    run_in_session(session, Request::new("assumptions", "x", "")).1
}

/// Replays a case of `SESSION_COMMANDS` in a new session and compares its last
/// request with the row. An answer must be the expected scope, written without
/// its braces and as `-` when it is empty, in a `committed` line for `assume`
/// and in an `answer` line for `assumptions`. A failure must leave the version
/// and the assumptions of the session as they were.
fn session_case(row: &Row) -> Result<(), String> {
    let mut session = Session::new();
    let mut requests = session_requests(row)?;
    let last = requests.pop().ok_or("a case without a request")?;
    for request in requests {
        let (outcome, line) = run_in_session(&mut session, request);
        if outcome.result().is_err() {
            return Err(format!("the scope of the case is not assumed: {line:?}"));
        }
    }
    let before = assumed(&mut session);
    let kind = if last.operation == "assume" {
        "committed"
    } else {
        "answer"
    };
    let (outcome, line) = run_in_session(&mut session, last);
    let as_expected = match (named(row.text("kind")), outcome.result()) {
        (Some(Named::Answer), Ok(_)) => {
            let scope = row
                .get("stdout")
                .and_then(|stdout| scope_argument(stdout.strip_suffix('\n').unwrap_or(stdout)))
                .ok_or("the row has no scope")?;
            let text = scope.unwrap_or_else(|| "-".to_owned());
            let fields: Vec<&str> = line.trim_end_matches('\n').split('\t').collect();
            fields[0] == kind && fields.ends_with(&["assumption-scope", text.as_str(), "-", "-"])
        }
        (Some(Named::Error(expected)), Err(error)) => {
            error.kind() == expected && assumed(&mut session) == before
        }
        _ => false,
    };
    if as_expected {
        return Ok(());
    }
    Err(format!(
        "expected {} {:?} after {before:?}, observed {line:?} and then {:?}",
        row.text("kind"),
        row.get("stdout").unwrap_or_default(),
        assumed(&mut session)
    ))
}

/// Replays a command-line case as its request; its expectation is its
/// `kind` and, for `ok`, its standard output without the final line feed. A
/// case of `PROGRAM_CASES` runs through the program instead, a case of
/// `SESSION_CASES` in the tests of `repl/`, and a case of `SESSION_COMMANDS` in a
/// session.
fn cli_case(row: &Row) -> Disposition {
    if SESSION_CASES.iter().any(|(id, _)| *id == row.text("id")) {
        return Disposition::Session;
    }
    if let Some(case) = program_case(row.text("id")) {
        return Disposition::Program(replay_through_program(case, row));
    }
    if SESSION_COMMANDS.contains(&row.text("command")) {
        return Disposition::Compared(session_case(row));
    }
    let (request, limits, field) = match cli_request(row) {
        Ok(request) => request,
        Err(disposition) => return disposition,
    };
    let refine_width = if request.operation == "refine" {
        request
            .operands
            .iter()
            .find(|op| op.role == "width")
            .map(|op| op.text.as_str())
    } else {
        None
    };
    let outcome = run(&request, limits, false);
    let answer = row
        .get("stdout")
        .map(|stdout| stdout.strip_suffix('\n').unwrap_or(stdout));
    Disposition::Compared(compare_outcome(
        row.text("kind"),
        answer,
        field,
        refine_width,
        None,
        &outcome,
    ))
}

/// The text of the role `scope` for a scope of the `scope` column of the
/// library observations: `none` gives no entry, and `real`, `pos` and `neg`
/// assume that `x` is real, positive or negative.
fn scope_entry(scope: &str) -> Option<&'static str> {
    match scope {
        "none" => None,
        "real" => Some("x: real"),
        "pos" => Some("x: positive"),
        "neg" => Some("x: negative"),
        other => panic!("no scope {other}"),
    }
}

/// The request of a library observation: the command of `operation` on the
/// input of `row`, in the variable `x`, with the entry of the role `scope`
/// for a scope other than `none` when the command reads a scope, then an
/// entry for each operand of the command.
fn observation_request(operation: &Operation, row: &Row) -> Request {
    let mut request = Request::new(operation.command, "x", row.text("input"));
    if !operation.scope_free
        && let Some(scope) = scope_entry(row.text("scope"))
    {
        request = request.with_operand("scope", scope);
    }
    for (role, text) in operation.operands {
        request = request.with_operand(role, text);
    }
    request
}

/// Replays a library observation as the request of the command of
/// `operation` on its input: with the full budget under the default
/// limits; with the budget 0 under `max_work=0`; cancelled under the
/// default limits, with the flag cancelled before the request.
fn observation(operation: &Operation, row: &Row) -> Disposition {
    let budget: u64 = row
        .text("limits")
        .strip_prefix("max_work=")
        .and_then(|budget| budget.parse().ok())
        .expect("the limits of an observation are max_work=<budget>");
    let cancelled = row.text("cancelled") == "yes";
    let (limits, field) = match (cancelled, budget) {
        (true, _) | (false, FULL_BUDGET) => (Limits::new(), None),
        (false, 0) => (Limits::new().with_max_work(0), Some(LimitField::Work)),
        (false, _) => return Disposition::Budget,
    };
    let request = observation_request(operation, row);
    let outcome = run(&request, limits, cancelled);
    let expected_scope = if !operation.scope_free {
        scope_entry(row.text("scope"))
    } else {
        None
    };
    Disposition::Compared(compare_outcome(
        row.text("result"),
        row.get("answer"),
        field,
        None,
        expected_scope,
        &outcome,
    ))
}

/// Replays a root call: `parse` maps to `fexpr`, `refine positive` maps to
/// `f-refine` with `x: positive` (intersected with `x: real` for scope `real`),
/// `ask real` maps to `f-ask` with `property = real`, `differentiate` maps to
/// `f-diff` with `order = 1`, `series` maps to `f-series` with `center = 1`
/// and `order = 3`, and `substitute -8` maps to `f-subs` with `binding = x = -8`;
/// other root-call requests belong to later releases.
fn root_call(row: &Row) -> Disposition {
    match row.text("request") {
        "parse" => {
            let mut request = Request::new("fexpr", "x", row.text("source"));
            if let Some(scope) = scope_entry(row.text("scope")) {
                request = request.with_operand("scope", scope);
            }
            let outcome = run(&request, Limits::new(), false);
            Disposition::Compared(compare_outcome(
                row.text("result"),
                row.get("answer"),
                None,
                None,
                None,
                &outcome,
            ))
        }
        "refine positive" => {
            let scope = match row.text("scope") {
                "none" => "x: positive",
                "real" => "x: real, x: positive",
                other => panic!("unexpected root_call scope {other}"),
            };
            let request =
                Request::new("f-refine", "x", row.text("source")).with_operand("scope", scope);
            let outcome = run(&request, Limits::new(), false);
            Disposition::Compared(compare_outcome(
                row.text("result"),
                row.get("answer"),
                None,
                None,
                None,
                &outcome,
            ))
        }
        "ask real" => {
            let mut request =
                Request::new("f-ask", "x", row.text("source")).with_operand("property", "real");
            if let Some(scope) = scope_entry(row.text("scope")) {
                request = request.with_operand("scope", scope);
            }
            let outcome = run(&request, Limits::new(), false);
            Disposition::Compared(compare_outcome(
                row.text("result"),
                row.get("answer"),
                None,
                None,
                None,
                &outcome,
            ))
        }
        "differentiate" => {
            let mut request =
                Request::new("f-diff", "x", row.text("source")).with_operand("order", "1");
            if let Some(scope) = scope_entry(row.text("scope")) {
                request = request.with_operand("scope", scope);
            }
            let outcome = run(&request, Limits::new(), false);
            Disposition::Compared(compare_outcome(
                row.text("result"),
                row.get("answer"),
                None,
                None,
                None,
                &outcome,
            ))
        }
        "series" => {
            let mut request = Request::new("f-series", "x", row.text("source"))
                .with_operand("center", "1")
                .with_operand("order", "3");
            if let Some(scope) = scope_entry(row.text("scope")) {
                request = request.with_operand("scope", scope);
            }
            let outcome = run(&request, Limits::new(), false);
            Disposition::Compared(compare_outcome(
                row.text("result"),
                row.get("answer"),
                None,
                None,
                None,
                &outcome,
            ))
        }
        "substitute -8" => {
            let mut request = Request::new("f-subs", "x", row.text("source"));
            if let Some(scope) = scope_entry(row.text("scope")) {
                request = request.with_operand("scope", scope);
            }
            request = request.with_operand("binding", "x = -8");
            let outcome = run(&request, Limits::new(), false);
            Disposition::Compared(compare_outcome(
                row.text("result"),
                row.get("answer"),
                None,
                None,
                None,
                &outcome,
            ))
        }
        "approximate 2" | "approximate -8" => {
            let x_val = if row.text("request") == "approximate 2" {
                "2"
            } else {
                "-8"
            };
            let scope = scope_entry(row.text("scope")).unwrap_or("-");
            let request = Request::new("approx", "x", row.text("source"))
                .with_operand("precision", "53")
                .with_operand("scope", scope)
                .with_operand("binding", &format!("x = {x_val}"));
            let outcome = run(&request, Limits::new().with_max_work(10_000_000), false);
            Disposition::Compared(compare_outcome(
                row.text("result"),
                row.get("answer"),
                None,
                None,
                None,
                &outcome,
            ))
        }
        other => Disposition::Compared(Err(format!(
            "the root call request `{other}` has no request form yet"
        ))),
    }
}

// ---------------------------------------------------------------------------
// The rows that run through the program

/// What the program does with a row of `PROGRAM_CASES`.
#[derive(Clone, Copy, Debug)]
enum ProgramOutcome {
    /// A usage error: status 2, a diagnostic and nothing on standard output.
    UsageError,
    /// Status 0 and the line that the command entry gives for the request of
    /// the row under its limits, whose answer is that of the row.
    Answer,
    /// Status 1 and the error line of this kind, by its name in the line.
    Error(&'static str),
    /// Status 0 and the help, which does not hold this name.
    HelpWithout(&'static str),
    /// Status 0 and no output: line mode without a line.
    NoLine,
}

/// Why the program differs from a row of the earlier program.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ProgramDifference {
    /// The row has options after the operation. The program reads options
    /// only before it, and every argument after it is an operand.
    OptionsBeforeTheOperation,
    /// The row finds an operation of a later release in the help, which the
    /// program writes from its dispatch table.
    GeneratedHelp,
    /// The contract of the command-line program states another behavior: no
    /// argument is line mode, an unknown operation is a request that fails,
    /// an optional role that is left out is no usage error, and of two
    /// operands the first is the variable, also where nothing reads it.
    Contract,
    /// The row uses an operation or a session that this release does not
    /// have yet.
    LaterRelease,
}

/// A row of `cli_cases.tsv` that runs through the program.
struct ProgramCase {
    /// The `id` of the row.
    id: &'static str,
    /// The arguments of the program, or `None` for those of the row.
    arguments: Option<&'static [&'static str]>,
    /// What the program does with them.
    outcome: ProgramOutcome,
    /// Why that, or the arguments, differ from the row, if they do.
    difference: Option<ProgramDifference>,
}

/// The case of a row that the program answers with a usage error, as the
/// earlier program did.
const fn usage_error(id: &'static str) -> ProgramCase {
    ProgramCase {
        id,
        arguments: None,
        outcome: ProgramOutcome::UsageError,
        difference: None,
    }
}

/// The case of a row whose arguments give another outcome than its own.
const fn changed(
    id: &'static str,
    outcome: ProgramOutcome,
    difference: ProgramDifference,
) -> ProgramCase {
    ProgramCase {
        id,
        arguments: None,
        outcome,
        difference: Some(difference),
    }
}

/// The case of a row whose answer stays, with its options written before the
/// operation and its roles as `--operand`.
const fn rewritten(id: &'static str, arguments: &'static [&'static str]) -> ProgramCase {
    ProgramCase {
        id,
        arguments: Some(arguments),
        outcome: ProgramOutcome::Answer,
        difference: Some(ProgramDifference::OptionsBeforeTheOperation),
    }
}

/// The programs of the rows of `program` whose answer the replay compares and
/// that kalyx writes in another way, each with its text in kalyx: `;` separates
/// statements, a call has its arguments in parentheses, and `run` stands before a
/// command.
const WRITTEN_PROGRAMS: [(&str, &str); 3] = [
    (
        "{ let s = \"x --work 1\" | col-elem s; 2 }",
        "{ let s = \"x --work 1\"; run col-elem(s, 2) }",
    ),
    (
        "{ fn f(x) = x^2 | call f; 3 }",
        "{ fn f(x) = x^2; call f(3) }",
    ),
    (
        "{ let P = precision 40; nearest; 1/1000000000000; 0; 16; 16; 1 | approx P; {}; exp(1) }",
        ITERATION_LIMIT_PROGRAM,
    ),
];

/// The program of the row that ends with the limit of the iterations.
const ITERATION_LIMIT_PROGRAM: &str = "{ let P = run precision(40, nearest, \
    1/1000000000000, 0, 16, 16, 1); run approx(exp(1), P) }";

/// The arguments of the three rows of `mfactor` with a budget.
const MFACTOR_ARGUMENTS: &[&str] = &[
    "--work",
    "1000000",
    "--operand",
    "variables=x,y",
    "--operand",
    "monomial_order=lex",
    "mfactor",
    "(x+y)^2*(x-y)",
];

/// The rows of the enabled slices that run through the program: the usage
/// errors of the earlier program, six answers and an error under a budget,
/// which kalyx counts in its own units but which these rows stay far below, and
/// the rows of the slice `command_line`.
static PROGRAM_CASES: [ProgramCase; 35] = [
    usage_error("core/eval-variable-option-is-a-usage-error"),
    usage_error("core/eval-without-expression-is-a-usage-error"),
    usage_error("symbolic/simplify-variable-option-is-a-usage-error"),
    usage_error("algebra/at-missing-point-is-a-usage-error"),
    usage_error("algebra/at-missing-variable-name-is-a-usage-error"),
    usage_error("symbolic/subs-duplicate-binding-is-a-usage-error"),
    usage_error("symbolic/subs-empty-value-is-a-usage-error"),
    usage_error("symbolic/subs-without-binding-is-a-usage-error"),
    usage_error("algebra/rat-diff-without-expression-is-a-usage-error"),
    usage_error("algebra/divrem-missing-divisor-is-a-usage-error"),
    usage_error("algebra/gcd-extra-operand-is-a-usage-error"),
    usage_error("algebra/resultant-missing-operand-fails"),
    // The variable `x` and the input `--var`.
    changed(
        "algebra/factor-missing-variable-name-is-a-usage-error",
        ProgramOutcome::Error("UnknownSymbol"),
        ProgramDifference::OptionsBeforeTheOperation,
    ),
    // The variable `x` and the input `0`, whose bounds are optional roles.
    changed(
        "equations/count-roots-missing-bound-is-a-usage-error",
        ProgramOutcome::Error("OutsideDomain"),
        ProgramDifference::Contract,
    ),
    usage_error("algebra/complex-rejects-empty-work"),
    usage_error("algebra/complex-rejects-negative-work"),
    rewritten("algebra/mfactor-lists-difference", MFACTOR_ARGUMENTS),
    rewritten("algebra/mfactor-lists-squared-sum", MFACTOR_ARGUMENTS),
    rewritten("algebra/mfactor-prints-five-lines", MFACTOR_ARGUMENTS),
    rewritten(
        "algebra/complex-equal-principal-square-root",
        &[
            "--work",
            "1000000",
            "--operand",
            "right=2+i",
            "complex-equal",
            "rootn(3+4*i,2)",
        ],
    ),
    rewritten(
        "algebra/field-value-with-named-variable",
        &[
            "--work",
            "1000000",
            "--var",
            "t",
            "--operand",
            "field=field(t^2+1,1)",
            "field-value",
            "a^2",
        ],
    ),
    changed(
        "interface/help-lists-mat-add",
        ProgramOutcome::HelpWithout("mat-add"),
        ProgramDifference::GeneratedHelp,
    ),
    changed(
        "interface/help-lists-mat-mul",
        ProgramOutcome::HelpWithout("mat-mul"),
        ProgramDifference::GeneratedHelp,
    ),
    changed(
        "interface/help-lists-mat-scale",
        ProgramOutcome::HelpWithout("mat-scale"),
        ProgramDifference::GeneratedHelp,
    ),
    changed(
        "interface/help-lists-mat-sub",
        ProgramOutcome::HelpWithout("mat-sub"),
        ProgramDifference::GeneratedHelp,
    ),
    changed(
        "interface/help-lists-matrix",
        ProgramOutcome::HelpWithout("matrix"),
        ProgramDifference::GeneratedHelp,
    ),
    changed(
        "interface/help-lists-transpose",
        ProgramOutcome::HelpWithout("transpose"),
        ProgramDifference::GeneratedHelp,
    ),
    changed(
        "interface/missing-command-is-a-usage-error",
        ProgramOutcome::NoLine,
        ProgramDifference::Contract,
    ),
    changed(
        "interface/unknown-command-is-a-usage-error",
        ProgramOutcome::Error("Unsupported"),
        ProgramDifference::Contract,
    ),
    usage_error("environment/collections-invalid-work-is-a-usage-error"),
    // The variable `{}`, which `program` does not read, and the input `extra`.
    changed(
        "environment/program-extra-operand-is-a-usage-error",
        ProgramOutcome::Error("Syntax"),
        ProgramDifference::Contract,
    ),
    ProgramCase {
        id: "environment/program-invalid-work-is-a-usage-error",
        arguments: Some(&["--work", "bad", "program", "{}"]),
        outcome: ProgramOutcome::UsageError,
        difference: Some(ProgramDifference::OptionsBeforeTheOperation),
    },
    usage_error("environment/program-without-body-is-a-usage-error"),
    ProgramCase {
        id: "environment/program-rejects-missing-argument",
        arguments: Some(&["--work", "1000000", "program", "{ fn f(x) = x; call f() }"]),
        outcome: ProgramOutcome::Error("InvalidBinding"),
        difference: Some(ProgramDifference::OptionsBeforeTheOperation),
    },
    rewritten(
        "numerics/approx-reports-the-iteration-limit",
        &["--work", "500000000", "program", ITERATION_LIMIT_PROGRAM],
    ),
];

/// The case of `PROGRAM_CASES` for the row `id`.
fn program_case(id: &str) -> Option<&'static ProgramCase> {
    PROGRAM_CASES.iter().find(|case| case.id == id)
}

/// The arguments of the program in `row`: its command, then the others.
fn row_arguments(row: &Row) -> Vec<&str> {
    let command = row.get("command").into_iter();
    command
        .chain(
            row.get("args")
                .into_iter()
                .flat_map(|args| args.split('\t')),
        )
        .collect()
}

/// Runs the program on `row` as `case` says, with an empty standard input,
/// and compares its status and its output with the outcome of the case.
fn replay_through_program(case: &ProgramCase, row: &Row) -> Result<(), String> {
    let arguments = case
        .arguments
        .map_or_else(|| row_arguments(row), <[&str]>::to_vec);
    let output = Command::new(env!("CARGO_BIN_EXE_kalyx"))
        .args(&arguments)
        .stdin(Stdio::null())
        .output()
        .expect("the program runs");
    let status = output.status.code().expect("the program exits");
    let stdout = String::from_utf8(output.stdout).expect("standard output is UTF-8");
    let stderr = String::from_utf8(output.stderr).expect("standard error is UTF-8");
    let as_expected = match case.outcome {
        ProgramOutcome::UsageError => {
            status == 2 && stdout.is_empty() && stderr.starts_with("kalyx: ")
        }
        ProgramOutcome::Answer => {
            let Ok((request, limits, field)) = cli_request(row) else {
                return Err("the row is no request".to_owned());
            };
            let mut context = Context::new(limits, CancelFlag::new());
            let outcome = execute(&request, &mut context);
            let answer = row.text("stdout").trim_end_matches('\n');
            compare_outcome(row.text("kind"), Some(answer), field, None, None, &outcome)?;
            let line = serialize(&outcome, &mut context).expect("the answer has a line");
            status == 0 && stdout.as_bytes() == line && stderr.is_empty()
        }
        ProgramOutcome::Error(kind) => {
            let fields: Vec<&str> = stdout.split('\t').collect();
            status == 1
                && matches!(fields[0], "error" | "error-at")
                && fields.get(4) == Some(&kind)
                && stderr.is_empty()
        }
        ProgramOutcome::HelpWithout(name) => {
            status == 0
                && stdout.starts_with("Usage: ")
                && !stdout.contains(name)
                && stderr.is_empty()
        }
        ProgramOutcome::NoLine => status == 0 && stdout.is_empty() && stderr.is_empty(),
    };
    if as_expected {
        Ok(())
    } else {
        Err(format!(
            "expected {:?} of {arguments:?}, observed status {status}, standard output \
             {stdout:?} and standard error {stderr:?}",
            case.outcome
        ))
    }
}

/// The 8 rows of `integration_tests.tsv` about the command line, each with
/// the tests of `tests/cli.rs` or of this file that check the same behavior
/// and, where kalyx has another one, the reasons.
const COMMAND_LINE_TESTS: [(&str, &[&str], &[ProgramDifference]); 8] = [
    (
        "interface::cases::command_line_cases",
        &["the_rows_of_the_enabled_slices_replay_without_a_difference"],
        &[],
    ),
    (
        "interface::cli::examples::ex1_help_and_version_print_on_standard_output",
        &[
            "help_writes_the_usage_to_standard_output",
            "version_writes_the_package_version",
        ],
        &[],
    ),
    (
        "interface::cli::examples::ex2_a_result_goes_to_standard_output",
        &["argument_mode_runs_each_operation"],
        &[],
    ),
    (
        "interface::cli::examples::ex3_a_calculation_error_exits_with_status_1",
        &["argument_mode_writes_an_error_line_and_exits_with_1"],
        &[],
    ),
    (
        "interface::cli::examples::ex4_usage_errors_exit_with_status_2",
        &["the_usage_errors_of_the_earlier_program_follow_the_contract"],
        &[ProgramDifference::Contract],
    ),
    (
        "interface::cli::examples::ex5_options_select_the_variable_and_the_work_budget",
        &["options_before_the_operation_select_the_variable_and_the_work_limit"],
        &[
            ProgramDifference::OptionsBeforeTheOperation,
            ProgramDifference::LaterRelease,
        ],
    ),
    (
        "interface::cli::examples::ex6_the_command_module_serves_the_library",
        &["the_command_module_serves_the_library"],
        &[ProgramDifference::LaterRelease],
    ),
    (
        "interface::cli::properties::version_follows_the_package_version",
        &["version_writes_the_package_version"],
        &[],
    ),
];

// ---------------------------------------------------------------------------
// The tests

// Every slice selects the rows that it states, every command, row id, request,
// operation and input that it names selects at least one row, every operation
// maps to a command of its slice, enabled state agrees with dispatch-table
// registration, and no row is in two slices.
#[test]
fn every_slice_selects_its_rows_and_no_row_is_in_two_slices() {
    let vectors = vectors();
    let mut names = BTreeSet::new();
    let mut selected = BTreeSet::new();
    for slice in &SLICES {
        assert!(names.insert(slice.name), "{}", slice.name);
        assert_eq!(
            enabled(slice),
            slice.state == SliceState::Enabled,
            "{}",
            slice.name
        );
        let selection = select(slice, vectors);
        assert_eq!(selection.rows(), slice.rows, "{}", slice.name);
        match slice.cli {
            CliSelector::Commands(commands) => {
                for command in commands {
                    assert!(
                        selection
                            .cli
                            .iter()
                            .any(|row| row.get("command") == Some(*command)),
                        "{}: {command}",
                        slice.name
                    );
                }
                for operation in slice.operations {
                    assert!(commands.contains(&operation.command), "{}", operation.name);
                }
            }
            CliSelector::Ids(ids) => {
                let unique: BTreeSet<&str> = ids.iter().copied().collect();
                assert_eq!(unique.len(), ids.len(), "{}: duplicate cli id", slice.name);
                for id in ids {
                    assert!(
                        selection.cli.iter().any(|row| row.text("id") == *id),
                        "{}: missing cli id {id}",
                        slice.name
                    );
                }
                assert!(slice.operations.is_empty(), "{}", slice.name);
            }
        }
        for request in slice.requests {
            assert!(
                selection
                    .root_calls
                    .iter()
                    .any(|row| row.text("request") == *request),
                "{}: {request}",
                slice.name
            );
        }
        for operation in slice.operations {
            for input in operation.inputs {
                assert!(
                    selection.library.iter().any(|(chosen, row)| {
                        chosen.name == operation.name && row.text("input") == *input
                    }),
                    "{}: {}: {input}",
                    slice.name,
                    operation.name
                );
            }
        }
        let ids = selection
            .cli
            .iter()
            .map(|row| (CLI_CASES.name, row.text("id")))
            .chain(
                selection
                    .library
                    .iter()
                    .map(|(_, row)| (LIBRARY.name, row.text("id"))),
            )
            .chain(
                selection
                    .root_calls
                    .iter()
                    .map(|row| (ROOT_CALLS.name, row.text("id"))),
            );
        for id in ids {
            assert!(selected.insert(id), "{id:?} is in two slices");
        }
    }
    assert_eq!(selected.len(), 208 + 9_853 + 1_296);
}

// The rows of no slice in the three files are the remaining sessions of the
// line mode and the rows of the commands, requests and inputs that no slice
// names: the 6 remaining `repl` sessions, the 188 other command-line cases,
// the 2,720 expansions of the inputs that are not polynomials, and the 486
// root calls of three requests.
#[test]
fn the_rows_of_no_slice_are_the_sessions_and_the_unnamed_rows() {
    /// The rows of `rows` whose id is not in `ids`.
    fn outside<'v>(rows: &'v [Row], ids: &BTreeSet<&str>) -> Vec<&'v Row> {
        rows.iter()
            .filter(|row| !ids.contains(row.text("id")))
            .collect()
    }
    let vectors = vectors();
    let mut ids: [BTreeSet<&str>; 3] = Default::default();
    for slice in &SLICES {
        let selection = select(slice, vectors);
        ids[0].extend(selection.cli.iter().map(|row| row.text("id")));
        ids[1].extend(selection.library.iter().map(|(_, row)| row.text("id")));
        ids[2].extend(selection.root_calls.iter().map(|row| row.text("id")));
    }
    let cli = outside(&vectors.cli, &ids[0]);
    let library = outside(&vectors.library, &ids[1]);
    let root_calls = outside(&vectors.root_calls, &ids[2]);
    let sessions = cli
        .iter()
        .filter(|row| row.get("command") == Some("repl"))
        .count();
    assert_eq!(
        [
            sessions,
            cli.len() - sessions,
            library.len(),
            root_calls.len()
        ],
        [6, 188, 2_720, 486]
    );
    let operations: BTreeSet<&str> = library.iter().map(|row| row.text("operation")).collect();
    assert_eq!(operations, BTreeSet::from(["expand"]));
    let inputs: BTreeSet<&str> = library.iter().map(|row| row.text("input")).collect();
    assert_eq!(inputs.len(), 85);
    assert!(
        inputs
            .iter()
            .all(|input| !POLYNOMIAL_INPUTS.contains(input))
    );
    let requests: BTreeSet<&str> = root_calls.iter().map(|row| row.text("request")).collect();
    assert_eq!(
        requests,
        BTreeSet::from(["integral", "limit +inf", "limit 0+"])
    );
}

// The registration of a command is read from the metadata of the dispatch
// table: the commands of the enabled slices are registered, those that need a
// session too, and names that the table does not hold are not.
#[test]
fn a_command_is_registered_when_the_command_entry_runs_it() {
    for command in [
        "eval",
        "expand",
        "diff",
        "divrem",
        "gcd",
        "gcdex",
        "resultant",
        "discriminant",
        "compose",
        "squarefree",
        "roots",
        "count-roots",
        "refine",
        "fexpr",
        "simplify",
        "factor",
        "apart",
        "f-refine",
        "ask",
        "f-ask",
        "poly-ring",
        "mpoly",
        "mdiv",
        "mgcd",
        "mfactor",
        "mp-at",
        "msubs",
        "mdiff",
        "f-diff",
        "rat-diff",
        "f-series",
        "precision",
        "ball",
        "round",
        "col-concat",
        "col-contains",
        "col-elem",
        "col-equal",
        "col-field",
        "col-len",
        "col-lookup",
        "col-slice",
        "assume",
        "assumptions",
        "program",
        "fn",
        "call",
    ] {
        assert!(registered(command), "{command}");
    }
    for command in ["", "EVAL", "expand ", "no-such-command"] {
        assert!(!registered(command), "{command:?}");
    }
}

/// The sorted `(file, id)` manifest of the 192 specification differences in the
/// `function_expressions` slice against the earlier implementation:
/// - unified grammar accepting function calls in `simplify` and symbolic degrees
///   in `rootn` (and rejecting `stable(...)` and syntax-before-build errors),
/// - error-kind alignment (`DivisionByZero` for `1/0` and `0^(-1)`,
///   `NonIntegerExponent` for deferred non-integer/symbolic powers,
///   `OutsideDomain` for `rootn(x, 0)`),
/// - negative-exponent witness retention in `simplify` and omission of redundant
///   nonzero conditions on uncancelled negative powers in `fexpr`,
/// - `fexpr` treating `assumptions` as an unread premise without automatic
///   scoped or algebraic-transcendental rewriting, and emitting `u != 0` /
///   `cos(u) != 0` / strong Kleene `or(c, not(c))` conditions.
const KNOWN_FUNCTION_EXPRESSION_DIFFERENCES: &[(&str, &str)] = &[
    (
        "cli_cases.tsv",
        "symbolic/fexpr-simplifies-under-real-assumption",
    ),
    (
        "cli_cases.tsv",
        "symbolic/simplify-rejects-symbolic-denominator",
    ),
    ("library.tsv", "i02_neg_parse_w1000000"),
    ("library.tsv", "i02_none_parse_w1000000"),
    ("library.tsv", "i02_pos_parse_w1000000"),
    ("library.tsv", "i02_real_parse_w1000000"),
    ("library.tsv", "i03_neg_parse_w1000000"),
    ("library.tsv", "i03_none_parse_w1000000"),
    ("library.tsv", "i03_none_simplify_w1000000"),
    ("library.tsv", "i03_pos_parse_w1000000"),
    ("library.tsv", "i03_real_parse_w1000000"),
    ("library.tsv", "i05_neg_parse_w1000000"),
    ("library.tsv", "i05_none_parse_w1000000"),
    ("library.tsv", "i05_pos_parse_w1000000"),
    ("library.tsv", "i05_real_parse_w1000000"),
    ("library.tsv", "i06_neg_parse_w1000000"),
    ("library.tsv", "i06_none_parse_w1000000"),
    ("library.tsv", "i06_pos_parse_w1000000"),
    ("library.tsv", "i06_real_parse_w1000000"),
    ("library.tsv", "i07_neg_parse_w1000000"),
    ("library.tsv", "i07_none_parse_w1000000"),
    ("library.tsv", "i07_pos_parse_w1000000"),
    ("library.tsv", "i07_real_parse_w1000000"),
    ("library.tsv", "i12_neg_parse_w1000000"),
    ("library.tsv", "i12_none_parse_w1000000"),
    ("library.tsv", "i12_pos_parse_w1000000"),
    ("library.tsv", "i12_real_parse_w1000000"),
    ("library.tsv", "i14_none_parse_w1000000"),
    ("library.tsv", "i14_none_simplify_w1000000"),
    ("library.tsv", "i14_pos_parse_w1000000"),
    ("library.tsv", "i14_real_parse_w1000000"),
    ("library.tsv", "i15_neg_parse_w1000000"),
    ("library.tsv", "i15_none_parse_w1000000"),
    ("library.tsv", "i15_pos_parse_w1000000"),
    ("library.tsv", "i15_real_parse_w1000000"),
    ("library.tsv", "i16_neg_parse_w1000000"),
    ("library.tsv", "i16_none_simplify_w1000000"),
    ("library.tsv", "i16_pos_parse_w1000000"),
    ("library.tsv", "i17_neg_parse_w1000000"),
    ("library.tsv", "i17_none_simplify_w1000000"),
    ("library.tsv", "i17_pos_parse_w1000000"),
    ("library.tsv", "i18_neg_parse_w1000000"),
    ("library.tsv", "i18_none_simplify_w1000000"),
    ("library.tsv", "i18_pos_parse_w1000000"),
    ("library.tsv", "i18_real_parse_w1000000"),
    ("library.tsv", "i19_neg_parse_w1000000"),
    ("library.tsv", "i19_none_simplify_w1000000"),
    ("library.tsv", "i19_pos_parse_w1000000"),
    ("library.tsv", "i19_real_parse_w1000000"),
    ("library.tsv", "i20_neg_parse_w1000000"),
    ("library.tsv", "i20_none_parse_w1000000"),
    ("library.tsv", "i20_none_simplify_w1000000"),
    ("library.tsv", "i20_pos_parse_w1000000"),
    ("library.tsv", "i20_real_parse_w1000000"),
    ("library.tsv", "i21_none_simplify_w1000000"),
    ("library.tsv", "i22_none_simplify_w1000000"),
    ("library.tsv", "i23_none_simplify_w1000000"),
    ("library.tsv", "i24_none_simplify_w1000000"),
    ("library.tsv", "i25_none_simplify_w1000000"),
    ("library.tsv", "i26_none_simplify_w1000000"),
    ("library.tsv", "i27_none_simplify_w1000000"),
    ("library.tsv", "i28_none_simplify_w1000000"),
    ("library.tsv", "i29_none_simplify_w1000000"),
    ("library.tsv", "i30_none_simplify_w1000000"),
    ("library.tsv", "i31_none_simplify_w1000000"),
    ("library.tsv", "i32_none_simplify_w1000000"),
    ("library.tsv", "i33_none_simplify_w1000000"),
    ("library.tsv", "i34_none_simplify_w1000000"),
    ("library.tsv", "i35_none_simplify_w1000000"),
    ("library.tsv", "i36_none_simplify_w1000000"),
    ("library.tsv", "i37_none_simplify_w1000000"),
    ("library.tsv", "i38_none_simplify_w1000000"),
    ("library.tsv", "i39_none_simplify_w1000000"),
    ("library.tsv", "i40_none_simplify_w1000000"),
    ("library.tsv", "i41_none_simplify_w1000000"),
    ("library.tsv", "i42_none_simplify_w1000000"),
    ("library.tsv", "i43_none_simplify_w1000000"),
    ("library.tsv", "i44_none_simplify_w1000000"),
    ("library.tsv", "i45_none_simplify_w1000000"),
    ("library.tsv", "i46_none_simplify_w1000000"),
    ("library.tsv", "i47_none_simplify_w1000000"),
    ("library.tsv", "i48_none_simplify_w1000000"),
    ("library.tsv", "i49_neg_parse_w1000000"),
    ("library.tsv", "i49_none_parse_w1000000"),
    ("library.tsv", "i49_none_simplify_w1000000"),
    ("library.tsv", "i49_pos_parse_w1000000"),
    ("library.tsv", "i49_real_parse_w1000000"),
    ("library.tsv", "i50_none_simplify_w1000000"),
    ("library.tsv", "i51_none_simplify_w1000000"),
    ("library.tsv", "i52_none_simplify_w1000000"),
    ("library.tsv", "i53_none_simplify_w1000000"),
    ("library.tsv", "i54_none_simplify_w1000000"),
    ("library.tsv", "i55_none_simplify_w1000000"),
    ("library.tsv", "i56_none_simplify_w1000000"),
    ("library.tsv", "i57_none_simplify_w1000000"),
    ("library.tsv", "i58_none_simplify_w1000000"),
    ("library.tsv", "i61_neg_parse_w1000000"),
    ("library.tsv", "i61_none_parse_w1000000"),
    ("library.tsv", "i61_none_simplify_w1000000"),
    ("library.tsv", "i61_pos_parse_w1000000"),
    ("library.tsv", "i61_real_parse_w1000000"),
    ("library.tsv", "i62_neg_parse_w1000000"),
    ("library.tsv", "i62_none_parse_w1000000"),
    ("library.tsv", "i62_none_simplify_w1000000"),
    ("library.tsv", "i62_pos_parse_w1000000"),
    ("library.tsv", "i62_real_parse_w1000000"),
    ("library.tsv", "i63_neg_parse_w1000000"),
    ("library.tsv", "i63_none_parse_w1000000"),
    ("library.tsv", "i63_none_simplify_w1000000"),
    ("library.tsv", "i63_pos_parse_w1000000"),
    ("library.tsv", "i63_real_parse_w1000000"),
    ("library.tsv", "i64_neg_parse_w1000000"),
    ("library.tsv", "i64_none_parse_w1000000"),
    ("library.tsv", "i64_none_simplify_w1000000"),
    ("library.tsv", "i64_pos_parse_w1000000"),
    ("library.tsv", "i64_real_parse_w1000000"),
    ("library.tsv", "i65_none_simplify_w1000000"),
    ("library.tsv", "i66_none_simplify_w1000000"),
    ("library.tsv", "i67_none_simplify_w1000000"),
    ("library.tsv", "i68_none_simplify_w1000000"),
    ("library.tsv", "i69_neg_parse_w1000000"),
    ("library.tsv", "i69_none_parse_w1000000"),
    ("library.tsv", "i69_none_simplify_w1000000"),
    ("library.tsv", "i69_pos_parse_w1000000"),
    ("library.tsv", "i69_real_parse_w1000000"),
    ("library.tsv", "i70_none_simplify_w1000000"),
    ("library.tsv", "i71_none_simplify_w1000000"),
    ("library.tsv", "i72_none_simplify_w1000000"),
    ("library.tsv", "i73_none_simplify_w1000000"),
    ("library.tsv", "i74_none_simplify_w1000000"),
    ("library.tsv", "i75_none_simplify_w1000000"),
    ("library.tsv", "i76_none_simplify_w1000000"),
    ("library.tsv", "i77_none_simplify_w1000000"),
    ("library.tsv", "i78_none_simplify_w1000000"),
    ("library.tsv", "i79_none_simplify_w1000000"),
    ("library.tsv", "i80_none_simplify_w1000000"),
    ("library.tsv", "i81_none_simplify_w1000000"),
    ("library.tsv", "i83_none_simplify_w1000000"),
    ("library.tsv", "i84_none_simplify_w1000000"),
    ("library.tsv", "i85_none_simplify_w1000000"),
    ("library.tsv", "i86_none_simplify_w1000000"),
    ("library.tsv", "i87_none_simplify_w1000000"),
    ("library.tsv", "i87_pos_parse_w1000000"),
    ("library.tsv", "i88_neg_parse_w1000000"),
    ("library.tsv", "i88_none_simplify_w1000000"),
    ("library.tsv", "i88_pos_parse_w1000000"),
    ("library.tsv", "i88_real_parse_w1000000"),
    ("library.tsv", "i89_neg_parse_w1000000"),
    ("library.tsv", "i89_none_parse_w1000000"),
    ("library.tsv", "i89_none_simplify_w1000000"),
    ("library.tsv", "i89_pos_parse_w1000000"),
    ("library.tsv", "i89_real_parse_w1000000"),
    ("library.tsv", "i93_neg_parse_w1000000"),
    ("library.tsv", "i93_none_parse_w1000000"),
    ("library.tsv", "i93_pos_parse_w1000000"),
    ("library.tsv", "i93_real_parse_w1000000"),
    ("root_calls.tsv", "none_parse_33"),
    ("root_calls.tsv", "none_parse_38"),
    ("root_calls.tsv", "none_parse_39"),
    ("root_calls.tsv", "none_parse_46"),
    ("root_calls.tsv", "none_parse_47"),
    ("root_calls.tsv", "none_parse_48"),
    ("root_calls.tsv", "none_parse_55"),
    ("root_calls.tsv", "none_parse_64"),
    ("root_calls.tsv", "none_parse_68"),
    ("root_calls.tsv", "none_parse_69"),
    ("root_calls.tsv", "none_parse_74"),
    ("root_calls.tsv", "none_parse_76"),
    ("root_calls.tsv", "none_parse_77"),
    ("root_calls.tsv", "none_parse_79"),
    ("root_calls.tsv", "none_parse_80"),
    ("root_calls.tsv", "none_parse_81"),
    ("root_calls.tsv", "real_parse_20"),
    ("root_calls.tsv", "real_parse_26"),
    ("root_calls.tsv", "real_parse_33"),
    ("root_calls.tsv", "real_parse_38"),
    ("root_calls.tsv", "real_parse_39"),
    ("root_calls.tsv", "real_parse_46"),
    ("root_calls.tsv", "real_parse_47"),
    ("root_calls.tsv", "real_parse_48"),
    ("root_calls.tsv", "real_parse_55"),
    ("root_calls.tsv", "real_parse_64"),
    ("root_calls.tsv", "real_parse_68"),
    ("root_calls.tsv", "real_parse_69"),
    ("root_calls.tsv", "real_parse_70"),
    ("root_calls.tsv", "real_parse_72"),
    ("root_calls.tsv", "real_parse_74"),
    ("root_calls.tsv", "real_parse_76"),
    ("root_calls.tsv", "real_parse_77"),
    ("root_calls.tsv", "real_parse_79"),
    ("root_calls.tsv", "real_parse_80"),
    ("root_calls.tsv", "real_parse_81"),
];

/// Verifies exact 1-for-1 set equality between `replay.differing_ids` and
/// `KNOWN_FUNCTION_EXPRESSION_DIFFERENCES`, catching both unexpected new
/// differences and stale expected entries.
fn assert_known_function_expression_differences(replay: &Replay) {
    assert!(
        KNOWN_FUNCTION_EXPRESSION_DIFFERENCES
            .windows(2)
            .all(|pair| pair[0] < pair[1]),
        "KNOWN_FUNCTION_EXPRESSION_DIFFERENCES must be strictly sorted and deduplicated"
    );
    let expected: BTreeSet<(&str, &str)> = KNOWN_FUNCTION_EXPRESSION_DIFFERENCES
        .iter()
        .copied()
        .collect();
    let observed: BTreeSet<(&str, &str)> = replay
        .differing_ids
        .iter()
        .map(|(file, id)| (*file, id.as_str()))
        .collect();
    let unexpected: Vec<_> = replay
        .differing_ids
        .iter()
        .zip(&replay.differences)
        .filter(|((file, id), _)| !expected.contains(&(*file, id.as_str())))
        .map(|(_, line)| line.as_str())
        .collect();
    let stale: Vec<_> = expected.difference(&observed).copied().collect();
    assert!(
        unexpected.is_empty() && stale.is_empty(),
        "unexpected differences ({}):\n{}\nstale expected differences ({}): {stale:?}",
        unexpected.len(),
        unexpected.join("\n"),
        stale.len()
    );
}

/// The sorted `(file, id)` manifest of the 68 specification differences in the
/// `questions_and_refinement` slice against the earlier implementation:
/// - deferred non-integer and symbolic exponents (`NonIntegerExponent`),
/// - error-kind alignment (`DivisionByZero` for `1/0` and `0^(-1)`),
/// - unified grammar accepting symbolic degrees in `rootn`, rejecting
///   `stable(...)`, and reporting syntax errors before building,
/// - `u != 0` / `cos(u) != 0` domain condition syntax,
/// - `f-ask` preserving the no-auto-rewrite boundary on function values, and
/// - unconditional `rootn(x, 3)^6 = x^2` canonicalization in the term core.
const KNOWN_QUESTIONS_AND_REFINEMENT_DIFFERENCES: &[(&str, &str)] = &[
    ("library.tsv", "i02_neg_ask_w1000000"),
    ("library.tsv", "i02_none_ask_w1000000"),
    ("library.tsv", "i02_pos_ask_w1000000"),
    ("library.tsv", "i02_real_ask_w1000000"),
    ("library.tsv", "i03_neg_ask_w1000000"),
    ("library.tsv", "i03_none_ask_w1000000"),
    ("library.tsv", "i03_pos_ask_w1000000"),
    ("library.tsv", "i03_real_ask_w1000000"),
    ("library.tsv", "i05_neg_ask_w1000000"),
    ("library.tsv", "i05_none_ask_w1000000"),
    ("library.tsv", "i05_pos_ask_w1000000"),
    ("library.tsv", "i05_real_ask_w1000000"),
    ("library.tsv", "i06_neg_ask_w1000000"),
    ("library.tsv", "i06_none_ask_w1000000"),
    ("library.tsv", "i06_pos_ask_w1000000"),
    ("library.tsv", "i06_real_ask_w1000000"),
    ("library.tsv", "i07_neg_ask_w1000000"),
    ("library.tsv", "i07_none_ask_w1000000"),
    ("library.tsv", "i07_pos_ask_w1000000"),
    ("library.tsv", "i07_real_ask_w1000000"),
    ("library.tsv", "i12_neg_ask_w1000000"),
    ("library.tsv", "i12_none_ask_w1000000"),
    ("library.tsv", "i12_pos_ask_w1000000"),
    ("library.tsv", "i12_real_ask_w1000000"),
    ("library.tsv", "i15_neg_ask_w1000000"),
    ("library.tsv", "i15_none_ask_w1000000"),
    ("library.tsv", "i15_pos_ask_w1000000"),
    ("library.tsv", "i15_real_ask_w1000000"),
    ("library.tsv", "i49_neg_ask_w1000000"),
    ("library.tsv", "i64_neg_ask_w1000000"),
    ("library.tsv", "i64_pos_ask_w1000000"),
    ("library.tsv", "i69_neg_ask_w1000000"),
    ("library.tsv", "i69_none_ask_w1000000"),
    ("library.tsv", "i69_pos_ask_w1000000"),
    ("library.tsv", "i69_real_ask_w1000000"),
    ("library.tsv", "i93_neg_ask_w1000000"),
    ("library.tsv", "i93_none_ask_w1000000"),
    ("library.tsv", "i93_pos_ask_w1000000"),
    ("library.tsv", "i93_real_ask_w1000000"),
    ("root_calls.tsv", "none_ask_real_47"),
    ("root_calls.tsv", "none_ask_real_48"),
    ("root_calls.tsv", "none_ask_real_55"),
    ("root_calls.tsv", "none_ask_real_64"),
    ("root_calls.tsv", "none_ask_real_79"),
    ("root_calls.tsv", "none_ask_real_80"),
    ("root_calls.tsv", "none_ask_real_81"),
    ("root_calls.tsv", "none_refine_positive_47"),
    ("root_calls.tsv", "none_refine_positive_48"),
    ("root_calls.tsv", "none_refine_positive_55"),
    ("root_calls.tsv", "none_refine_positive_64"),
    ("root_calls.tsv", "none_refine_positive_69"),
    ("root_calls.tsv", "none_refine_positive_80"),
    ("root_calls.tsv", "none_refine_positive_81"),
    ("root_calls.tsv", "real_ask_real_32"),
    ("root_calls.tsv", "real_ask_real_47"),
    ("root_calls.tsv", "real_ask_real_48"),
    ("root_calls.tsv", "real_ask_real_55"),
    ("root_calls.tsv", "real_ask_real_64"),
    ("root_calls.tsv", "real_ask_real_77"),
    ("root_calls.tsv", "real_ask_real_80"),
    ("root_calls.tsv", "real_ask_real_81"),
    ("root_calls.tsv", "real_refine_positive_47"),
    ("root_calls.tsv", "real_refine_positive_48"),
    ("root_calls.tsv", "real_refine_positive_55"),
    ("root_calls.tsv", "real_refine_positive_64"),
    ("root_calls.tsv", "real_refine_positive_69"),
    ("root_calls.tsv", "real_refine_positive_80"),
    ("root_calls.tsv", "real_refine_positive_81"),
];

/// Verifies exact 1-for-1 set equality between `replay.differing_ids` and
/// `KNOWN_QUESTIONS_AND_REFINEMENT_DIFFERENCES`, catching both unexpected new
/// differences and stale expected entries.
fn assert_known_questions_and_refinement_differences(replay: &Replay) {
    assert!(
        KNOWN_QUESTIONS_AND_REFINEMENT_DIFFERENCES
            .windows(2)
            .all(|pair| pair[0] < pair[1]),
        "KNOWN_QUESTIONS_AND_REFINEMENT_DIFFERENCES must be strictly sorted and deduplicated"
    );
    let expected: BTreeSet<(&str, &str)> = KNOWN_QUESTIONS_AND_REFINEMENT_DIFFERENCES
        .iter()
        .copied()
        .collect();
    let observed: BTreeSet<(&str, &str)> = replay
        .differing_ids
        .iter()
        .map(|(file, id)| (*file, id.as_str()))
        .collect();
    let unexpected: Vec<_> = replay
        .differing_ids
        .iter()
        .zip(&replay.differences)
        .filter(|((file, id), _)| !expected.contains(&(*file, id.as_str())))
        .map(|(_, line)| line.as_str())
        .collect();
    let stale: Vec<_> = expected.difference(&observed).copied().collect();
    assert!(
        unexpected.is_empty() && stale.is_empty(),
        "unexpected differences ({}):\n{}\nstale expected differences ({}): {stale:?}",
        unexpected.len(),
        unexpected.join("\n"),
        stale.len()
    );
}

/// The sorted `(file, id)` manifest of the single specification difference in
/// the `multivariate_polynomials` slice against the earlier implementation:
/// `mp-at` reports `FaultKind::OutsideDomain` when the number of `value`
/// operands does not match the ring's variable count (reusing `OutsideDomain`
/// rather than introducing a separate dimension-mismatch fault kind).
const KNOWN_MULTIVARIATE_POLYNOMIALS_DIFFERENCES: &[(&str, &str)] =
    &[("cli_cases.tsv", "algebra/mp-at-rejects-missing-value")];

/// Verifies exact 1-for-1 set equality between `replay.differing_ids` and
/// `KNOWN_MULTIVARIATE_POLYNOMIALS_DIFFERENCES`, confirming the single
/// accounted error-kind mapping difference.
fn assert_known_multivariate_polynomials_differences(replay: &Replay) {
    let expected: BTreeSet<(&str, &str)> = KNOWN_MULTIVARIATE_POLYNOMIALS_DIFFERENCES
        .iter()
        .copied()
        .collect();
    let observed: BTreeSet<(&str, &str)> = replay
        .differing_ids
        .iter()
        .map(|(file, id)| (*file, id.as_str()))
        .collect();
    let unexpected: Vec<_> = replay
        .differing_ids
        .iter()
        .zip(&replay.differences)
        .filter(|((file, id), _)| !expected.contains(&(*file, id.as_str())))
        .map(|(_, line)| line.as_str())
        .collect();
    let stale: Vec<_> = expected.difference(&observed).copied().collect();
    assert!(
        unexpected.is_empty() && stale.is_empty(),
        "unexpected differences ({}):\n{}\nstale expected differences ({}): {stale:?}",
        unexpected.len(),
        unexpected.join("\n"),
        stale.len()
    );
    assert_eq!(replay.differences.len(), 1);
    assert!(
        replay.differences[0].contains("expected DimensionMismatch, observed OutsideDomain"),
        "{}",
        replay.differences[0]
    );
}

/// The sorted `(file, id)` manifest of the 162 specification differences in
/// the `function_derivatives` slice against the earlier implementation:
/// - deferred non-integer and symbolic exponents (`NonIntegerExponent`),
/// - error-kind alignment (`DivisionByZero` for `1/0` and `0^(-1)`),
/// - unified grammar accepting symbolic degrees in `rootn` and reporting
///   syntax errors before building,
/// - removal of `offcut(...)` and `stable(...)` from the condition grammar,
///   yielding formal `derivative(...)` fallbacks off real interiors and
///   `Syntax` on inputs that write those predicates,
/// - `u != 0` / `cos(u) != 0` and simplified open-interval interior syntax,
/// - omission of redundant nonzero conditions on uncancelled negative powers,
/// - `f-diff` preserving the no-auto-rewrite boundary without automatic
///   scoped or algebraic-transcendental rewriting before differentiation, and
/// - unconditional term-core canonicalization (`abs(-x) = abs(x)` and
///   `rootn(x, 3)^6 = x^2`).
const KNOWN_FUNCTION_DERIVATIVES_DIFFERENCES: &[(&str, &str)] = &[
    ("library.tsv", "i02_neg_diff_w1000000"),
    ("library.tsv", "i02_none_diff_w1000000"),
    ("library.tsv", "i02_pos_diff_w1000000"),
    ("library.tsv", "i02_real_diff_w1000000"),
    ("library.tsv", "i03_neg_diff_w1000000"),
    ("library.tsv", "i03_none_diff_w1000000"),
    ("library.tsv", "i03_pos_diff_w1000000"),
    ("library.tsv", "i03_real_diff_w1000000"),
    ("library.tsv", "i05_neg_diff_w1000000"),
    ("library.tsv", "i05_none_diff_w1000000"),
    ("library.tsv", "i05_pos_diff_w1000000"),
    ("library.tsv", "i05_real_diff_w1000000"),
    ("library.tsv", "i06_neg_diff_w1000000"),
    ("library.tsv", "i06_none_diff_w1000000"),
    ("library.tsv", "i06_pos_diff_w1000000"),
    ("library.tsv", "i06_real_diff_w1000000"),
    ("library.tsv", "i07_neg_diff_w1000000"),
    ("library.tsv", "i07_none_diff_w1000000"),
    ("library.tsv", "i07_pos_diff_w1000000"),
    ("library.tsv", "i07_real_diff_w1000000"),
    ("library.tsv", "i12_neg_diff_w1000000"),
    ("library.tsv", "i12_none_diff_w1000000"),
    ("library.tsv", "i12_pos_diff_w1000000"),
    ("library.tsv", "i12_real_diff_w1000000"),
    ("library.tsv", "i14_none_diff_w1000000"),
    ("library.tsv", "i14_pos_diff_w1000000"),
    ("library.tsv", "i14_real_diff_w1000000"),
    ("library.tsv", "i15_neg_diff_w1000000"),
    ("library.tsv", "i15_none_diff_w1000000"),
    ("library.tsv", "i15_pos_diff_w1000000"),
    ("library.tsv", "i15_real_diff_w1000000"),
    ("library.tsv", "i16_real_diff_w1000000"),
    ("library.tsv", "i18_neg_diff_w1000000"),
    ("library.tsv", "i18_none_diff_w1000000"),
    ("library.tsv", "i18_pos_diff_w1000000"),
    ("library.tsv", "i18_real_diff_w1000000"),
    ("library.tsv", "i19_neg_diff_w1000000"),
    ("library.tsv", "i19_none_diff_w1000000"),
    ("library.tsv", "i19_pos_diff_w1000000"),
    ("library.tsv", "i19_real_diff_w1000000"),
    ("library.tsv", "i20_neg_diff_w1000000"),
    ("library.tsv", "i20_none_diff_w1000000"),
    ("library.tsv", "i20_pos_diff_w1000000"),
    ("library.tsv", "i20_real_diff_w1000000"),
    ("library.tsv", "i49_neg_diff_w1000000"),
    ("library.tsv", "i49_none_diff_w1000000"),
    ("library.tsv", "i49_pos_diff_w1000000"),
    ("library.tsv", "i49_real_diff_w1000000"),
    ("library.tsv", "i61_none_diff_w1000000"),
    ("library.tsv", "i62_none_diff_w1000000"),
    ("library.tsv", "i63_none_diff_w1000000"),
    ("library.tsv", "i64_none_diff_w1000000"),
    ("library.tsv", "i67_none_diff_w1000000"),
    ("library.tsv", "i67_real_diff_w1000000"),
    ("library.tsv", "i68_none_diff_w1000000"),
    ("library.tsv", "i68_real_diff_w1000000"),
    ("library.tsv", "i69_none_diff_w1000000"),
    ("library.tsv", "i69_pos_diff_w1000000"),
    ("library.tsv", "i69_real_diff_w1000000"),
    ("library.tsv", "i83_none_diff_w1000000"),
    ("library.tsv", "i83_real_diff_w1000000"),
    ("library.tsv", "i84_none_diff_w1000000"),
    ("library.tsv", "i85_none_diff_w1000000"),
    ("library.tsv", "i86_none_diff_w1000000"),
    ("library.tsv", "i87_neg_diff_w1000000"),
    ("library.tsv", "i87_none_diff_w1000000"),
    ("library.tsv", "i87_pos_diff_w1000000"),
    ("library.tsv", "i87_real_diff_w1000000"),
    ("library.tsv", "i88_neg_diff_w1000000"),
    ("library.tsv", "i88_none_diff_w1000000"),
    ("library.tsv", "i88_pos_diff_w1000000"),
    ("library.tsv", "i88_real_diff_w1000000"),
    ("library.tsv", "i89_neg_diff_w1000000"),
    ("library.tsv", "i89_none_diff_w1000000"),
    ("library.tsv", "i89_pos_diff_w1000000"),
    ("library.tsv", "i89_real_diff_w1000000"),
    ("library.tsv", "i93_neg_diff_w1000000"),
    ("library.tsv", "i93_none_diff_w1000000"),
    ("library.tsv", "i93_pos_diff_w1000000"),
    ("library.tsv", "i93_real_diff_w1000000"),
    ("root_calls.tsv", "none_differentiate_03"),
    ("root_calls.tsv", "none_differentiate_04"),
    ("root_calls.tsv", "none_differentiate_05"),
    ("root_calls.tsv", "none_differentiate_06"),
    ("root_calls.tsv", "none_differentiate_07"),
    ("root_calls.tsv", "none_differentiate_20"),
    ("root_calls.tsv", "none_differentiate_21"),
    ("root_calls.tsv", "none_differentiate_22"),
    ("root_calls.tsv", "none_differentiate_25"),
    ("root_calls.tsv", "none_differentiate_26"),
    ("root_calls.tsv", "none_differentiate_30"),
    ("root_calls.tsv", "none_differentiate_32"),
    ("root_calls.tsv", "none_differentiate_33"),
    ("root_calls.tsv", "none_differentiate_35"),
    ("root_calls.tsv", "none_differentiate_36"),
    ("root_calls.tsv", "none_differentiate_37"),
    ("root_calls.tsv", "none_differentiate_38"),
    ("root_calls.tsv", "none_differentiate_39"),
    ("root_calls.tsv", "none_differentiate_41"),
    ("root_calls.tsv", "none_differentiate_42"),
    ("root_calls.tsv", "none_differentiate_43"),
    ("root_calls.tsv", "none_differentiate_44"),
    ("root_calls.tsv", "none_differentiate_45"),
    ("root_calls.tsv", "none_differentiate_46"),
    ("root_calls.tsv", "none_differentiate_47"),
    ("root_calls.tsv", "none_differentiate_48"),
    ("root_calls.tsv", "none_differentiate_51"),
    ("root_calls.tsv", "none_differentiate_52"),
    ("root_calls.tsv", "none_differentiate_55"),
    ("root_calls.tsv", "none_differentiate_57"),
    ("root_calls.tsv", "none_differentiate_58"),
    ("root_calls.tsv", "none_differentiate_64"),
    ("root_calls.tsv", "none_differentiate_68"),
    ("root_calls.tsv", "none_differentiate_69"),
    ("root_calls.tsv", "none_differentiate_70"),
    ("root_calls.tsv", "none_differentiate_72"),
    ("root_calls.tsv", "none_differentiate_74"),
    ("root_calls.tsv", "none_differentiate_76"),
    ("root_calls.tsv", "none_differentiate_77"),
    ("root_calls.tsv", "none_differentiate_79"),
    ("root_calls.tsv", "none_differentiate_80"),
    ("root_calls.tsv", "none_differentiate_81"),
    ("root_calls.tsv", "real_differentiate_03"),
    ("root_calls.tsv", "real_differentiate_04"),
    ("root_calls.tsv", "real_differentiate_05"),
    ("root_calls.tsv", "real_differentiate_06"),
    ("root_calls.tsv", "real_differentiate_07"),
    ("root_calls.tsv", "real_differentiate_20"),
    ("root_calls.tsv", "real_differentiate_21"),
    ("root_calls.tsv", "real_differentiate_22"),
    ("root_calls.tsv", "real_differentiate_25"),
    ("root_calls.tsv", "real_differentiate_26"),
    ("root_calls.tsv", "real_differentiate_30"),
    ("root_calls.tsv", "real_differentiate_32"),
    ("root_calls.tsv", "real_differentiate_33"),
    ("root_calls.tsv", "real_differentiate_35"),
    ("root_calls.tsv", "real_differentiate_36"),
    ("root_calls.tsv", "real_differentiate_37"),
    ("root_calls.tsv", "real_differentiate_38"),
    ("root_calls.tsv", "real_differentiate_39"),
    ("root_calls.tsv", "real_differentiate_41"),
    ("root_calls.tsv", "real_differentiate_42"),
    ("root_calls.tsv", "real_differentiate_43"),
    ("root_calls.tsv", "real_differentiate_44"),
    ("root_calls.tsv", "real_differentiate_45"),
    ("root_calls.tsv", "real_differentiate_46"),
    ("root_calls.tsv", "real_differentiate_47"),
    ("root_calls.tsv", "real_differentiate_48"),
    ("root_calls.tsv", "real_differentiate_51"),
    ("root_calls.tsv", "real_differentiate_52"),
    ("root_calls.tsv", "real_differentiate_55"),
    ("root_calls.tsv", "real_differentiate_57"),
    ("root_calls.tsv", "real_differentiate_58"),
    ("root_calls.tsv", "real_differentiate_64"),
    ("root_calls.tsv", "real_differentiate_68"),
    ("root_calls.tsv", "real_differentiate_69"),
    ("root_calls.tsv", "real_differentiate_70"),
    ("root_calls.tsv", "real_differentiate_74"),
    ("root_calls.tsv", "real_differentiate_77"),
    ("root_calls.tsv", "real_differentiate_79"),
    ("root_calls.tsv", "real_differentiate_80"),
    ("root_calls.tsv", "real_differentiate_81"),
];

/// Verifies exact 1-for-1 set equality between `replay.differing_ids` and
/// `KNOWN_FUNCTION_DERIVATIVES_DIFFERENCES`, catching both unexpected new
/// differences and stale expected entries.
fn assert_known_function_derivatives_differences(replay: &Replay) {
    assert!(
        KNOWN_FUNCTION_DERIVATIVES_DIFFERENCES
            .windows(2)
            .all(|pair| pair[0] < pair[1]),
        "KNOWN_FUNCTION_DERIVATIVES_DIFFERENCES must be strictly sorted and deduplicated"
    );
    let expected: BTreeSet<(&str, &str)> = KNOWN_FUNCTION_DERIVATIVES_DIFFERENCES
        .iter()
        .copied()
        .collect();
    let observed: BTreeSet<(&str, &str)> = replay
        .differing_ids
        .iter()
        .map(|(file, id)| (*file, id.as_str()))
        .collect();
    let unexpected: Vec<_> = replay
        .differing_ids
        .iter()
        .zip(&replay.differences)
        .filter(|((file, id), _)| !expected.contains(&(*file, id.as_str())))
        .map(|(_, line)| line.as_str())
        .collect();
    let stale: Vec<_> = expected.difference(&observed).copied().collect();
    assert!(
        unexpected.is_empty() && stale.is_empty(),
        "unexpected differences ({}):\n{}\nstale expected differences ({}): {stale:?}",
        unexpected.len(),
        unexpected.join("\n"),
        stale.len()
    );
}

/// The sorted `(file, id)` manifest of the 42 specification differences in the
/// `series` slice against the earlier implementation:
/// - condition grammar and domain rules (`u != 0` vs `is_nonzero(u)`, omission
///   of redundant nonzero conditions on uncancelled negative powers, strong
///   Kleene `or(c, not(c))` branch definedness under empty scope, explicit
///   `is_real(x)` on real-support calls under empty scope, and symbolic
///   `rootn(x, y)` degree acceptance),
/// - grammar alignment (rejection of `stable(...)`, syntax error before domain
///   error on unknown call heads, and `NonIntegerExponent` on bare fractional
///   or symbolic powers),
/// - strict separation of `f-series` from scoped automatic refinement
///   (`cos(x + 2*pi)`, `log(exp(x))`, `sin(asin(x))`),
/// - real-path gate for `abs` requiring the variable and operand term to be
///   proved `Real` under the active scope,
/// - exact `rootn(2, 3)^2` anchoring instead of lowering to `exp(1/3*log(2))^2`,
/// - newly evaluated `atan(x)` Taylor expansion at `center = 1` under `x: real`.
const KNOWN_SERIES_DIFFERENCES: &[(&str, &str)] = &[
    (
        "cli_cases.tsv",
        "symbolic/f-series-laurent-expansion-succeeds",
    ),
    ("root_calls.tsv", "none_series_33"),
    ("root_calls.tsv", "none_series_38"),
    ("root_calls.tsv", "none_series_39"),
    ("root_calls.tsv", "none_series_40"),
    ("root_calls.tsv", "none_series_41"),
    ("root_calls.tsv", "none_series_43"),
    ("root_calls.tsv", "none_series_46"),
    ("root_calls.tsv", "none_series_47"),
    ("root_calls.tsv", "none_series_48"),
    ("root_calls.tsv", "none_series_55"),
    ("root_calls.tsv", "none_series_64"),
    ("root_calls.tsv", "none_series_68"),
    ("root_calls.tsv", "none_series_69"),
    ("root_calls.tsv", "none_series_70"),
    ("root_calls.tsv", "none_series_72"),
    ("root_calls.tsv", "none_series_74"),
    ("root_calls.tsv", "none_series_75"),
    ("root_calls.tsv", "none_series_76"),
    ("root_calls.tsv", "none_series_77"),
    ("root_calls.tsv", "none_series_78"),
    ("root_calls.tsv", "none_series_79"),
    ("root_calls.tsv", "none_series_80"),
    ("root_calls.tsv", "none_series_81"),
    ("root_calls.tsv", "real_series_33"),
    ("root_calls.tsv", "real_series_38"),
    ("root_calls.tsv", "real_series_39"),
    ("root_calls.tsv", "real_series_40"),
    ("root_calls.tsv", "real_series_43"),
    ("root_calls.tsv", "real_series_47"),
    ("root_calls.tsv", "real_series_48"),
    ("root_calls.tsv", "real_series_55"),
    ("root_calls.tsv", "real_series_64"),
    ("root_calls.tsv", "real_series_68"),
    ("root_calls.tsv", "real_series_69"),
    ("root_calls.tsv", "real_series_72"),
    ("root_calls.tsv", "real_series_74"),
    ("root_calls.tsv", "real_series_76"),
    ("root_calls.tsv", "real_series_77"),
    ("root_calls.tsv", "real_series_79"),
    ("root_calls.tsv", "real_series_80"),
    ("root_calls.tsv", "real_series_81"),
];

/// Verifies exact 1-for-1 set equality between `replay.differing_ids` and
/// `KNOWN_SERIES_DIFFERENCES`, catching both unexpected new differences and
/// stale expected entries.
fn assert_known_series_differences(replay: &Replay) {
    assert!(
        KNOWN_SERIES_DIFFERENCES
            .windows(2)
            .all(|pair| pair[0] < pair[1]),
        "KNOWN_SERIES_DIFFERENCES must be strictly sorted and deduplicated"
    );
    let expected: BTreeSet<(&str, &str)> = KNOWN_SERIES_DIFFERENCES.iter().copied().collect();
    let observed: BTreeSet<(&str, &str)> = replay
        .differing_ids
        .iter()
        .map(|(file, id)| (*file, id.as_str()))
        .collect();
    let unexpected: Vec<_> = replay
        .differing_ids
        .iter()
        .zip(&replay.differences)
        .filter(|((file, id), _)| !expected.contains(&(*file, id.as_str())))
        .map(|(_, line)| line.as_str())
        .collect();
    let stale: Vec<_> = expected.difference(&observed).copied().collect();
    assert!(
        unexpected.is_empty() && stale.is_empty(),
        "unexpected differences ({}):\n{}\nstale expected differences ({}): {stale:?}",
        unexpected.len(),
        unexpected.join("\n"),
        stale.len()
    );
}

/// Accounted 0.2 specification difference in the `complex_algebraic_numbers`
/// slice:
/// - `algebra/complex-root-rejects-index-past-the-roots`: earlier
///   `InvalidBinding` vs. kalyx `OutsideDomain` for out-of-range distinct
///   complex-root index (matching `alg-root`).
const KNOWN_COMPLEX_ALGEBRAIC_DIFFERENCES: [(&str, &str); 1] = [(
    "cli_cases.tsv",
    "algebra/complex-root-rejects-index-past-the-roots",
)];

/// Verifies exact 1-for-1 set equality between `replay.differing_ids` and
/// `KNOWN_COMPLEX_ALGEBRAIC_DIFFERENCES`.
fn assert_known_complex_algebraic_differences(replay: &Replay) {
    let expected: BTreeSet<(&str, &str)> = KNOWN_COMPLEX_ALGEBRAIC_DIFFERENCES
        .iter()
        .copied()
        .collect();
    let observed: BTreeSet<(&str, &str)> = replay
        .differing_ids
        .iter()
        .map(|(file, id)| (*file, id.as_str()))
        .collect();
    let unexpected: Vec<_> = replay
        .differing_ids
        .iter()
        .zip(&replay.differences)
        .filter(|((file, id), _)| !expected.contains(&(*file, id.as_str())))
        .map(|(_, line)| line.as_str())
        .collect();
    let stale: Vec<_> = expected.difference(&observed).copied().collect();
    assert!(
        unexpected.is_empty() && stale.is_empty(),
        "unexpected differences ({}):\n{}\nstale expected differences ({}): {stale:?}",
        unexpected.len(),
        unexpected.join("\n"),
        stale.len()
    );
}

/// Accounted 0.2 specification differences in the `real_algebraic_numbers`
/// slice:
/// - `algebra/alg-root-rejects-missing-real-root`: earlier `InvalidBinding`
///   vs. kalyx `OutsideDomain` for out-of-range distinct real-root index;
/// - `algebra/alg-root-rejects-negative-index`: earlier `Syntax` vs. kalyx
///   `OutsideDomain` for negative index operand.
const KNOWN_REAL_ALGEBRAIC_DIFFERENCES: [(&str, &str); 2] = [
    (
        "cli_cases.tsv",
        "algebra/alg-root-rejects-missing-real-root",
    ),
    ("cli_cases.tsv", "algebra/alg-root-rejects-negative-index"),
];

/// Verifies exact 1-for-1 set equality between `replay.differing_ids` and
/// `KNOWN_REAL_ALGEBRAIC_DIFFERENCES`.
fn assert_known_real_algebraic_differences(replay: &Replay) {
    assert!(
        KNOWN_REAL_ALGEBRAIC_DIFFERENCES
            .windows(2)
            .all(|pair| pair[0] < pair[1]),
        "KNOWN_REAL_ALGEBRAIC_DIFFERENCES must be strictly sorted and deduplicated"
    );
    let expected: BTreeSet<(&str, &str)> =
        KNOWN_REAL_ALGEBRAIC_DIFFERENCES.iter().copied().collect();
    let observed: BTreeSet<(&str, &str)> = replay
        .differing_ids
        .iter()
        .map(|(file, id)| (*file, id.as_str()))
        .collect();
    let unexpected: Vec<_> = replay
        .differing_ids
        .iter()
        .zip(&replay.differences)
        .filter(|((file, id), _)| !expected.contains(&(*file, id.as_str())))
        .map(|(_, line)| line.as_str())
        .collect();
    let stale: Vec<_> = expected.difference(&observed).copied().collect();
    assert!(
        unexpected.is_empty() && stale.is_empty(),
        "unexpected differences ({}):\n{}\nstale expected differences ({}): {stale:?}",
        unexpected.len(),
        unexpected.join("\n"),
        stale.len()
    );
}

const KNOWN_SUBSTITUTION_DIFFERENCES: &[(&str, &str)] = &[
    ("root_calls.tsv", "none_substitute_neg_8_38"),
    ("root_calls.tsv", "none_substitute_neg_8_47"),
    ("root_calls.tsv", "none_substitute_neg_8_48"),
    ("root_calls.tsv", "none_substitute_neg_8_55"),
    ("root_calls.tsv", "none_substitute_neg_8_64"),
    ("root_calls.tsv", "none_substitute_neg_8_68"),
    ("root_calls.tsv", "none_substitute_neg_8_69"),
    ("root_calls.tsv", "none_substitute_neg_8_76"),
    ("root_calls.tsv", "none_substitute_neg_8_77"),
    ("root_calls.tsv", "none_substitute_neg_8_80"),
    ("root_calls.tsv", "none_substitute_neg_8_81"),
    ("root_calls.tsv", "real_substitute_neg_8_38"),
    ("root_calls.tsv", "real_substitute_neg_8_47"),
    ("root_calls.tsv", "real_substitute_neg_8_48"),
    ("root_calls.tsv", "real_substitute_neg_8_55"),
    ("root_calls.tsv", "real_substitute_neg_8_64"),
    ("root_calls.tsv", "real_substitute_neg_8_68"),
    ("root_calls.tsv", "real_substitute_neg_8_69"),
    ("root_calls.tsv", "real_substitute_neg_8_76"),
    ("root_calls.tsv", "real_substitute_neg_8_77"),
    ("root_calls.tsv", "real_substitute_neg_8_80"),
    ("root_calls.tsv", "real_substitute_neg_8_81"),
];

fn assert_known_substitution_differences(replay: &Replay) {
    assert!(
        KNOWN_SUBSTITUTION_DIFFERENCES
            .windows(2)
            .all(|w| w[0] < w[1]),
        "KNOWN_SUBSTITUTION_DIFFERENCES must be strictly sorted and deduplicated"
    );
    let expected: BTreeSet<(&str, &str)> = KNOWN_SUBSTITUTION_DIFFERENCES.iter().copied().collect();
    let observed: BTreeSet<(&str, &str)> = replay
        .differing_ids
        .iter()
        .map(|(file, id)| (*file, id.as_str()))
        .collect();
    let unexpected: Vec<_> = replay
        .differing_ids
        .iter()
        .zip(&replay.differences)
        .filter(|((file, id), _)| !expected.contains(&(*file, id.as_str())))
        .map(|(_, line)| line.as_str())
        .collect();
    let stale: Vec<_> = expected.difference(&observed).copied().collect();
    assert!(
        unexpected.is_empty() && stale.is_empty(),
        "unexpected differences ({}):\n{}\nstale expected differences ({}): {stale:?}",
        unexpected.len(),
        unexpected.join("\n"),
        stale.len()
    );
}

const KNOWN_REAL_SETS_DIFFERENCES: &[(&str, &str)] = &[(
    "cli_cases.tsv",
    "equations/interval-rejects-closed-infinite-endpoint",
)];

fn assert_known_real_sets_differences(replay: &Replay) {
    assert!(
        KNOWN_REAL_SETS_DIFFERENCES.windows(2).all(|w| w[0] < w[1]),
        "KNOWN_REAL_SETS_DIFFERENCES must be strictly sorted and deduplicated"
    );
    let expected: BTreeSet<(&str, &str)> = KNOWN_REAL_SETS_DIFFERENCES.iter().copied().collect();
    let observed: BTreeSet<(&str, &str)> = replay
        .differing_ids
        .iter()
        .map(|(file, id)| (*file, id.as_str()))
        .collect();
    let unexpected: Vec<_> = replay
        .differing_ids
        .iter()
        .zip(&replay.differences)
        .filter(|((file, id), _)| !expected.contains(&(*file, id.as_str())))
        .map(|(_, line)| line.as_str())
        .collect();
    let stale: Vec<_> = expected.difference(&observed).copied().collect();
    assert!(
        unexpected.is_empty() && stale.is_empty(),
        "unexpected differences ({}):\n{}\nstale expected differences ({}): {stale:?}",
        unexpected.len(),
        unexpected.join("\n"),
        stale.len()
    );
}

// Every row of an enabled slice that the replay compares has the outcome
// that it records, except the accounted specification differences of
// `function_expressions`, `questions_and_refinement`, `substitution`,
// `function_derivatives`, `series`, `multivariate_polynomials` and
// `real_algebraic_numbers`. Of the 9
// cases of `eval`, 2 run through the program; of the 256 polynomial expansions of the
// library, 96 have the full budget, the budget 0 or a cancelled flag, and 160
// depend on how work is counted; of the 3,814 rows of `function_expressions`,
// 1,563 are compared, 1 runs through the program, and 2,250 are intermediate
// budgets;
// of the 3,303 rows of `questions_and_refinement`, 1,443 are compared and
// 1,860 are intermediate budgets; of the 182 rows of
// `substitution`, 177 are compared (155 exact matches and 22 accounted
// `root_calls.tsv` differences) and 5 run through the program; of the 3,144 rows of
// `function_derivatives`, 1,283 are compared, 1 runs through the program, and
// 1,860 are intermediate budgets; of the 164 rows of `series`, all 164 are compared;
// of the 16 cases of `univariate_polynomials`, 3 run through the program; of the
// 7 cases of `univariate_factorization`, 1 runs through the program; of the 17 cases of
// `multivariate_polynomials`, 14 are compared (13 exact matches and 1 accounted
// error-kind difference) and 3 run through the program with their `--work`
// budget; of the 12 cases of `real_roots`, 1 runs through the program; of the 12 cases of
// `real_algebraic_numbers`, all 12 are compared (10 exact matches and 2
// accounted `alg-root` error-kind differences).
/// The sorted `(file, id)` manifest of the 32 specification differences in the
/// `numerical_evaluation` slice against the earlier implementation:
/// - removal of the earlier hidden `max_degree = 256` cap on complex numerical
///   roots (`rootn(x, 300)`, `rootn(x, 4096)`, `rootn(-8, 4096)` now converge
///   under kalyx's `max_exponent = 4096` default instead of failing with
///   `ResourceLimit`: 8 rows),
/// - removal of `stable(...)` from the condition grammar (`Syntax` on
///   `piecewise(stable(...), 1, 0)`: 8 rows),
/// - unified grammar accepting symbolic degrees in `rootn(x, y)` (reaching
///   evaluation and failing on unbound `y` with `UnknownSymbol` instead of
///   `Unsupported`: 4 rows),
/// - syntax check before domain check on unknown call head `foo` in
///   `rootn(x, 0) + foo(y)` (`Syntax` instead of `OutsideDomain`: 4 rows), and
/// - deferred bare fractional and symbolic powers `x^(1/3)` and `x^y`
///   (`NonIntegerExponent`: 8 rows).
const KNOWN_NUMERICAL_EVALUATION_DIFFERENCES: &[(&str, &str)] = &[
    ("root_calls.tsv", "none_approximate_2_15"),
    ("root_calls.tsv", "none_approximate_2_47"),
    ("root_calls.tsv", "none_approximate_2_48"),
    ("root_calls.tsv", "none_approximate_2_55"),
    ("root_calls.tsv", "none_approximate_2_64"),
    ("root_calls.tsv", "none_approximate_2_80"),
    ("root_calls.tsv", "none_approximate_2_81"),
    ("root_calls.tsv", "none_approximate_neg_8_07"),
    ("root_calls.tsv", "none_approximate_neg_8_15"),
    ("root_calls.tsv", "none_approximate_neg_8_47"),
    ("root_calls.tsv", "none_approximate_neg_8_48"),
    ("root_calls.tsv", "none_approximate_neg_8_52"),
    ("root_calls.tsv", "none_approximate_neg_8_55"),
    ("root_calls.tsv", "none_approximate_neg_8_64"),
    ("root_calls.tsv", "none_approximate_neg_8_80"),
    ("root_calls.tsv", "none_approximate_neg_8_81"),
    ("root_calls.tsv", "real_approximate_2_15"),
    ("root_calls.tsv", "real_approximate_2_47"),
    ("root_calls.tsv", "real_approximate_2_48"),
    ("root_calls.tsv", "real_approximate_2_55"),
    ("root_calls.tsv", "real_approximate_2_64"),
    ("root_calls.tsv", "real_approximate_2_80"),
    ("root_calls.tsv", "real_approximate_2_81"),
    ("root_calls.tsv", "real_approximate_neg_8_07"),
    ("root_calls.tsv", "real_approximate_neg_8_15"),
    ("root_calls.tsv", "real_approximate_neg_8_47"),
    ("root_calls.tsv", "real_approximate_neg_8_48"),
    ("root_calls.tsv", "real_approximate_neg_8_52"),
    ("root_calls.tsv", "real_approximate_neg_8_55"),
    ("root_calls.tsv", "real_approximate_neg_8_64"),
    ("root_calls.tsv", "real_approximate_neg_8_80"),
    ("root_calls.tsv", "real_approximate_neg_8_81"),
];

/// Verifies exact 1-for-1 set equality between `replay.differing_ids` and
/// `KNOWN_NUMERICAL_EVALUATION_DIFFERENCES`.
fn assert_known_numerical_evaluation_differences(replay: &Replay) {
    assert!(
        KNOWN_NUMERICAL_EVALUATION_DIFFERENCES
            .windows(2)
            .all(|w| w[0] < w[1]),
        "KNOWN_NUMERICAL_EVALUATION_DIFFERENCES must be strictly sorted and deduplicated"
    );
    let expected: BTreeSet<(&str, &str)> = KNOWN_NUMERICAL_EVALUATION_DIFFERENCES
        .iter()
        .copied()
        .collect();
    let observed: BTreeSet<(&str, &str)> = replay
        .differing_ids
        .iter()
        .map(|(file, id)| (*file, id.as_str()))
        .collect();
    let unexpected: Vec<_> = replay
        .differing_ids
        .iter()
        .zip(&replay.differences)
        .filter(|((file, id), _)| !expected.contains(&(*file, id.as_str())))
        .map(|(_, line)| line.as_str())
        .collect();
    let stale: Vec<_> = expected.difference(&observed).copied().collect();
    assert!(
        unexpected.is_empty() && stale.is_empty(),
        "unexpected differences ({}):\n{}\nstale expected differences ({}): {stale:?}",
        unexpected.len(),
        unexpected.join("\n"),
        stale.len()
    );
}

/// The `(slice, compared, program, budget)` replay counts of the 23 enabled
/// slices. The rows of `SESSION_CASES`, which are in `terminal_session` alone, are
/// none of these.
const ENABLED_SLICE_REPLAY_COUNTS: [(&str, usize, usize, usize); 23] = [
    ("exact_numbers", 7, 2, 0),
    ("polynomials", 5 + 96, 0, 160),
    ("function_expressions", 1_563, 1, 2_250),
    ("questions_and_refinement", 1_443, 0, 1_860),
    ("substitution", 177, 5, 0),
    ("function_derivatives", 1_283, 1, 1_860),
    ("series", 164, 0, 0),
    ("univariate_polynomials", 13, 3, 0),
    ("univariate_factorization", 6, 1, 0),
    ("multivariate_polynomials", 14, 3, 0),
    ("real_roots", 11, 1, 0),
    ("real_algebraic_numbers", 12, 0, 0),
    ("complex_algebraic_numbers", 16, 3, 0),
    ("number_fields", 5, 1, 0),
    ("real_sets_and_inequalities", 19, 0, 0),
    ("numerical_rounding", 0, 0, 1),
    ("numerical_evaluation", 326, 0, 1),
    ("binary64_scalar_fixtures", 0, 0, 0),
    ("collections", 14, 1, 0),
    ("session_environment", 4, 0, 0),
    ("command_line", 0, 8, 0),
    ("programs", 3, 4, 0),
    ("terminal_session", 0, 1, 0),
];

/// The number of the rows of `slice` that the tests of `repl/` replay.
fn session_cases(slice: &Slice) -> usize {
    if slice.name == "terminal_session" {
        SESSION_CASES.len()
    } else {
        0
    }
}

#[test]
fn the_rows_of_the_enabled_slices_replay_without_a_difference() {
    let vectors = vectors();
    let mut enabled_slices = Vec::new();
    let mut differences = Vec::new();
    for slice in SLICES.iter().filter(|slice| enabled(slice)) {
        let replay = replay(&select(slice, vectors));
        enabled_slices.push((slice.name, replay.compared, replay.program, replay.budget));
        assert_eq!(replay.session, session_cases(slice), "{}", slice.name);
        if slice.name == "function_expressions" {
            assert_known_function_expression_differences(&replay);
        } else if slice.name == "questions_and_refinement" {
            assert_known_questions_and_refinement_differences(&replay);
        } else if slice.name == "substitution" {
            assert_known_substitution_differences(&replay);
        } else if slice.name == "function_derivatives" {
            assert_known_function_derivatives_differences(&replay);
        } else if slice.name == "series" {
            assert_known_series_differences(&replay);
        } else if slice.name == "multivariate_polynomials" {
            assert_known_multivariate_polynomials_differences(&replay);
        } else if slice.name == "real_algebraic_numbers" {
            assert_known_real_algebraic_differences(&replay);
        } else if slice.name == "complex_algebraic_numbers" {
            assert_known_complex_algebraic_differences(&replay);
        } else if slice.name == "real_sets_and_inequalities" {
            assert_known_real_sets_differences(&replay);
        } else if slice.name == "numerical_evaluation" {
            assert_known_numerical_evaluation_differences(&replay);
        } else {
            differences.extend(replay.differences);
        }
    }
    assert!(
        differences.is_empty(),
        "{} differences:\n{}",
        differences.len(),
        differences.join("\n")
    );
    assert_eq!(enabled_slices, ENABLED_SLICE_REPLAY_COUNTS);
}

#[test]
fn real_sets_and_inequalities_slice_replays_19_rows_without_pending() {
    let rs_slice = slice("real_sets_and_inequalities");
    assert!(enabled(rs_slice));
    assert!(
        SLICES
            .iter()
            .filter(|s| !enabled(s))
            .all(|s| s.name != "real_sets_and_inequalities")
    );
    let selection = select(rs_slice, vectors());
    assert_eq!(selection.rows(), [19, 0, 0]);
    let replay = replay(&selection);
    assert_eq!((replay.compared, replay.program, replay.budget), (19, 0, 0));
    assert_known_real_sets_differences(&replay);
}

#[test]
fn collections_slice_replays_15_cli_cases_without_pending() {
    let collections = slice("collections");
    assert!(enabled(collections));
    assert!(
        SLICES
            .iter()
            .filter(|s| !enabled(s))
            .all(|s| s.name != "collections")
    );
    let selection = select(collections, vectors());
    assert_eq!(selection.rows(), [15, 0, 0]);
    let replay = replay(&selection);
    assert_eq!((replay.compared, replay.program, replay.budget), (14, 1, 0));
    assert!(
        replay.differences.is_empty(),
        "unexpected differences:\n{}",
        replay.differences.join("\n")
    );
}

#[test]
fn corrupted_collections_expectations_fail_the_replay() {
    let collections = slice("collections");
    for (id, stdout) in [
        (
            "environment/collections-concat-joins-strings",
            r#""wrong"\n"#,
        ),
        (
            "environment/collections-equal-list-and-tuple-is-false",
            r"true\n",
        ),
        ("environment/collections-record-field", r"tuple(1, 2)\n"),
    ] {
        let vectors = Vectors::read(
            &corrupted(&CLI_CASES, id, "stdout", stdout),
            LIBRARY.bytes,
            ROOT_CALLS.bytes,
        );
        let replay = replay(&select(collections, &vectors));
        assert_eq!(replay.differences.len(), 1, "{id}");
        assert_eq!(replay.differing_ids, [(CLI_CASES.name, id.to_owned())]);
    }
}

#[test]
fn multivariate_polynomials_slice_replays_all_17_rows_without_pending() {
    let mp_slice = slice("multivariate_polynomials");
    assert!(enabled(mp_slice));
    assert!(
        SLICES
            .iter()
            .filter(|s| !enabled(s))
            .all(|s| s.name != "multivariate_polynomials")
    );
    let selection = select(mp_slice, vectors());
    assert_eq!(selection.rows(), [17, 0, 0]);
    let replay = replay(&selection);
    assert_eq!((replay.compared, replay.program, replay.budget), (14, 3, 0));
    assert_known_multivariate_polynomials_differences(&replay);
}

#[test]
fn univariate_factorization_slice_replays_without_pending() {
    let fac_slice = slice("univariate_factorization");
    assert!(enabled(fac_slice));
    assert!(
        SLICES
            .iter()
            .filter(|s| !enabled(s))
            .all(|s| s.name != "univariate_factorization")
    );
    let selection = select(fac_slice, vectors());
    assert_eq!(selection.rows(), [7, 0, 0]);
    let replay = replay(&selection);
    assert!(
        replay.differences.is_empty(),
        "{} differences:\n{}",
        replay.differences.len(),
        replay.differences.join("\n")
    );
    assert_eq!((replay.compared, replay.program, replay.budget), (6, 1, 0));
}

#[test]
fn function_expressions_slice_replays_3814_rows_without_pending() {
    let fexpr_slice = slice("function_expressions");
    assert!(enabled(fexpr_slice));
    assert!(
        SLICES
            .iter()
            .filter(|s| !enabled(s))
            .all(|s| s.name != "function_expressions")
    );
    let selection = select(fexpr_slice, vectors());
    assert_eq!(selection.rows(), [7, 3_645, 162]);
    assert_eq!(selection.rows().iter().sum::<usize>(), 3_814);
    let replay = replay(&selection);
    assert_eq!(
        (replay.compared, replay.program, replay.budget),
        (1_563, 1, 2_250)
    );
    assert_known_function_expression_differences(&replay);
}

#[test]
fn questions_and_refinement_slice_replays_3303_rows_without_pending() {
    let qr_slice = slice("questions_and_refinement");
    assert!(enabled(qr_slice));
    assert!(
        SLICES
            .iter()
            .filter(|s| !enabled(s))
            .all(|s| s.name != "questions_and_refinement")
    );
    let selection = select(qr_slice, vectors());
    assert_eq!(selection.rows(), [3, 2_976, 324]);
    assert_eq!(selection.rows().iter().sum::<usize>(), 3_303);
    let replay = replay(&selection);
    assert_eq!(
        (replay.compared, replay.program, replay.budget),
        (1_443, 0, 1_860)
    );
    assert_known_questions_and_refinement_differences(&replay);
}

#[test]
fn real_roots_slice_replays_12_cli_cases_without_pending() {
    let real_roots = slice("real_roots");
    assert!(enabled(real_roots));
    assert!(
        SLICES
            .iter()
            .filter(|s| !enabled(s))
            .all(|s| s.name != "real_roots")
    );
    let selection = select(real_roots, vectors());
    assert_eq!(selection.rows(), [12, 0, 0]);
    let replay = replay(&selection);
    assert!(
        replay.differences.is_empty(),
        "{} differences:\n{}",
        replay.differences.len(),
        replay.differences.join("\n")
    );
    assert_eq!((replay.compared, replay.program, replay.budget), (11, 1, 0));
}

#[test]
fn function_derivatives_slice_replays_3144_rows_without_pending() {
    let diff_slice = slice("function_derivatives");
    assert!(enabled(diff_slice));
    assert!(
        SLICES
            .iter()
            .filter(|s| !enabled(s))
            .all(|s| s.name != "function_derivatives")
    );
    let selection = select(diff_slice, vectors());
    assert_eq!(selection.rows(), [6, 2_976, 162]);
    assert_eq!(selection.rows().iter().sum::<usize>(), 3_144);
    let replay = replay(&selection);
    assert_eq!(
        (replay.compared, replay.program, replay.budget),
        (1_283, 1, 1_860)
    );
    assert_known_function_derivatives_differences(&replay);
}

#[test]
fn series_slice_replays_164_rows_without_pending() {
    let series_slice = slice("series");
    assert!(enabled(series_slice));
    assert!(
        SLICES
            .iter()
            .filter(|s| !enabled(s))
            .all(|s| s.name != "series")
    );
    let selection = select(series_slice, vectors());
    assert_eq!(selection.rows(), [2, 0, 162]);
    assert_eq!(selection.rows().iter().sum::<usize>(), 164);
    let replay = replay(&selection);
    assert_eq!(
        (replay.compared, replay.program, replay.budget),
        (164, 0, 0)
    );
    assert_known_series_differences(&replay);
}

#[test]
fn real_algebraic_numbers_slice_replays_12_cli_cases_without_pending() {
    let alg_slice = slice("real_algebraic_numbers");
    assert!(enabled(alg_slice));
    assert!(
        SLICES
            .iter()
            .filter(|s| !enabled(s))
            .all(|s| s.name != "real_algebraic_numbers")
    );
    let selection = select(alg_slice, vectors());
    assert_eq!(selection.rows(), [12, 0, 0]);
    let replay = replay(&selection);
    assert_eq!((replay.compared, replay.program, replay.budget), (12, 0, 0));
    assert_known_real_algebraic_differences(&replay);
}

#[test]
fn complex_algebraic_numbers_slice_replays_19_cli_cases_without_pending() {
    // Verify both frozen literal rewrites documented in `vectors/README.md`.
    assert_eq!(
        rewrite_frozen_algebraic_literals("principal(3+4*i,2)"),
        "rootn(3+4*i, 2)"
    );
    assert_eq!(
        rewrite_frozen_algebraic_literals("radical(2,2)"),
        "rootn(2, 2)"
    );
    assert_eq!(
        rewrite_frozen_algebraic_literals("radical(-8,3)"),
        "-rootn(8, 3)"
    );
    assert_eq!(
        rewrite_frozen_algebraic_literals("radical(-2/3, 5) + principal(x + 1, 3)"),
        "-rootn(2/3, 5) + rootn(x + 1, 3)"
    );

    let complex_slice = slice("complex_algebraic_numbers");
    assert!(enabled(complex_slice));
    assert!(
        SLICES
            .iter()
            .filter(|s| !enabled(s))
            .all(|s| s.name != "complex_algebraic_numbers")
    );
    let selection = select(complex_slice, vectors());
    assert_eq!(selection.rows(), [19, 0, 0]);
    let replay = replay(&selection);
    assert_eq!((replay.compared, replay.program, replay.budget), (16, 3, 0));
    assert_known_complex_algebraic_differences(&replay);
}

#[test]
fn substitution_slice_replays_182_rows_without_pending() {
    let sub_slice = slice("substitution");
    assert!(enabled(sub_slice));
    assert!(
        SLICES
            .iter()
            .filter(|s| !enabled(s))
            .all(|s| s.name != "substitution")
    );
    let selection = select(sub_slice, vectors());
    assert_eq!(selection.rows(), [20, 0, 162]);
    assert_eq!(selection.rows().iter().sum::<usize>(), 182);
    let replay = replay(&selection);
    assert_eq!(
        (replay.compared, replay.program, replay.budget),
        (177, 5, 0)
    );
    assert_known_substitution_differences(&replay);
}

#[test]
fn number_fields_slice_replays_all_six_cli_cases_with_zero_differences() {
    let nf_slice = slice("number_fields");
    assert!(enabled(nf_slice));
    assert!(
        SLICES
            .iter()
            .filter(|s| !enabled(s))
            .all(|s| s.name != "number_fields")
    );
    let selection = select(nf_slice, vectors());
    assert_eq!(selection.rows(), [6, 0, 0]);
    let replay = replay(&selection);
    assert_eq!((replay.compared, replay.program, replay.budget), (5, 1, 0));
    assert!(
        replay.differences.is_empty(),
        "unexpected differences in number_fields slice: {:?}",
        replay.differences
    );
}

#[test]
fn numerical_rounding_slice_replays_round_cli_case_with_zero_differences() {
    let round_slice = slice("numerical_rounding");
    assert!(enabled(round_slice));
    assert!(
        SLICES
            .iter()
            .filter(|s| !enabled(s))
            .all(|s| s.name != "numerical_rounding")
    );
    let selection = select(round_slice, vectors());
    assert_eq!(selection.rows(), [1, 0, 0]);
    let row = selection.cli[0];
    assert_eq!(row.text("id"), "numerics/round-to-nearest-reports-relation");
    let replay = replay(&selection);
    assert_eq!((replay.compared, replay.program, replay.budget), (0, 0, 1));
    assert!(
        replay.differences.is_empty(),
        "unexpected differences in numerical_rounding slice: {:?}",
        replay.differences
    );

    // Also verify the frozen row (`--work 500000000`, classified as `Budget` by
    // `cli_request`) directly through `cli_request` (with its non-zero `--work`
    // flag stripped), `execute`, and canonical `compare_outcome`.
    let stripped_args = row
        .text("args")
        .strip_suffix("\t--work\t500000000")
        .expect("frozen round row carries --work 500000000");
    let stripped_fields: Vec<Option<String>> = row
        .columns
        .iter()
        .zip(&row.fields)
        .map(|(&col, val)| {
            if col == "args" {
                Some(stripped_args.to_owned())
            } else {
                val.clone()
            }
        })
        .collect();
    let stripped_row = Row {
        columns: row.columns,
        fields: stripped_fields,
    };
    let Ok((req, _, _)) = cli_request(&stripped_row) else {
        panic!("stripped round row must map to a request");
    };
    assert_eq!(
        req,
        Request::new("round", "x", "7/4")
            .with_operand("bits", "2")
            .with_operand("rounding", "nearest")
    );
    let outcome = run(&req, Limits::new().with_max_work(500_000_000), false);
    let expected_stdout = row.get("stdout").map(|s| s.strip_suffix('\n').unwrap_or(s));
    assert_eq!(
        compare_outcome(
            row.text("kind"),
            expected_stdout,
            None,
            None,
            None,
            &outcome
        ),
        Ok(())
    );
    let Ok(Settled::Value(Answer::RoundedReal(rounded))) = outcome.result() else {
        panic!("expected Answer::RoundedReal for round");
    };
    assert_eq!(rounded.value(), &Rational::from(2_i64));
    assert_eq!(rounded.bits(), 2);
    assert_eq!(rounded.rounding(), Rounding::NearestEven);
    assert_eq!(rounded.relation(), Ordering::Greater);
    // Corrupting the canonical relation or value must report a difference.
    assert!(
        compare_outcome(
            "ok",
            Some("2; bits: 2; rounding: nearest; relation: Less"),
            None,
            None,
            None,
            &outcome
        )
        .is_err()
    );
    assert!(
        compare_outcome(
            "ok",
            Some("3; bits: 2; rounding: nearest; relation: Greater"),
            None,
            None,
            None,
            &outcome
        )
        .is_err()
    );

    // Confirm `numerics/approx-reports-the-iteration-limit` stays session-bound.
    assert!(TERMINAL_SESSION_CLI_IDS.contains(&"numerics/approx-reports-the-iteration-limit"));
}

#[test]
fn numerical_evaluation_slice_replays_327_rows_with_accounted_differences() {
    let eval_slice = slice("numerical_evaluation");
    assert!(enabled(eval_slice));
    assert!(
        SLICES
            .iter()
            .filter(|s| !enabled(s))
            .all(|s| s.name != "numerical_evaluation")
    );
    let selection = select(eval_slice, vectors());
    assert_eq!(selection.rows(), [3, 0, 324]);
    assert_eq!(selection.rows().iter().sum::<usize>(), 327);

    let r = replay(&selection);
    assert_eq!((r.compared, r.program, r.budget), (326, 0, 1));
    assert_known_numerical_evaluation_differences(&r);

    // Also verify the budgeted CLI row (`numerics/approx-pi-converges`, carrying
    // `--work 500000000`) directly through `cli_request`, `execute`, and
    // `compare_outcome`, including a negative check rejecting a disjoint ball.
    let pi_row = selection
        .cli
        .iter()
        .copied()
        .find(|row| row.text("id") == "numerics/approx-pi-converges")
        .expect("approx-pi-converges row present");
    let stripped_args = pi_row
        .text("args")
        .strip_suffix("\t--work\t500000000")
        .expect("frozen approx-pi-converges row carries --work 500000000");
    let stripped_fields: Vec<Option<String>> = pi_row
        .columns
        .iter()
        .zip(&pi_row.fields)
        .map(|(&col, val)| {
            if col == "args" {
                Some(stripped_args.to_owned())
            } else {
                val.clone()
            }
        })
        .collect();
    let stripped_row = Row {
        columns: pi_row.columns,
        fields: stripped_fields,
    };
    let Ok((req, _, _)) = cli_request(&stripped_row) else {
        panic!("stripped approx-pi-converges row must map to a request");
    };
    assert_eq!(
        req,
        Request::new("approx", "x", "pi")
            .with_operand("precision", "40")
            .with_operand("scope", "-")
    );
    let outcome = run(&req, Limits::new().with_max_work(10_000_000), false);
    let expected_stdout = pi_row
        .get("stdout")
        .map(|s| s.strip_suffix('\n').unwrap_or(s));
    assert_eq!(
        compare_outcome(
            pi_row.text("kind"),
            expected_stdout,
            None,
            None,
            None,
            &outcome
        ),
        Ok(())
    );
    let Ok(Settled::Value(Answer::RealBall(ans))) = outcome.result() else {
        panic!("expected Answer::RealBall for approx pi");
    };
    assert_eq!(ans.guarantee(), Guarantee::Certified);
    assert_eq!(ans.bits(), 40);
    assert_eq!(ans.method(), NumericMethod::Evaluation);
    assert!(
        compare_outcome(
            "ok",
            Some(
                "status: converged; method: Evaluation; bits: 40; working_bits: 56; iterations: 1; enclosure: (real: [3, 3]; imaginary: [0, 0]); rounded: (3, 0); max_error: 0; correct_rounding: true"
            ),
            None,
            None,
            None,
            &outcome
        )
        .is_err()
    );

    // Count exact, narrower, widened, state, error, and accounted-difference
    // rows across all 324 `root_calls.tsv` rows (`widened <= 16`).
    let mut exact = 0_usize;
    let mut narrower = 0_usize;
    let mut widened = 0_usize;
    let mut state_ok = 0_usize;
    let mut err_ok = 0_usize;
    let mut accounted_diffs = 0_usize;

    for row in &selection.root_calls {
        let x_val = if row.text("request") == "approximate 2" {
            "2"
        } else {
            "-8"
        };
        let scope = scope_entry(row.text("scope")).unwrap_or("-");
        let req = Request::new("approx", "x", row.text("source"))
            .with_operand("precision", "53")
            .with_operand("scope", scope)
            .with_operand("binding", &format!("x = {x_val}"));
        let outcome = run(&req, Limits::new().with_max_work(10_000_000), false);
        if compare_outcome(
            row.text("result"),
            row.get("answer"),
            None,
            None,
            None,
            &outcome,
        )
        .is_err()
        {
            accounted_diffs += 1;
            continue;
        }
        match outcome.result() {
            Ok(Settled::Value(Answer::RealBall(ans))) => {
                let mut c = wide();
                let FrozenApproxExpected::Converged(exp) =
                    parse_frozen_approx_expected(row.text("answer"), &mut c).unwrap()
                else {
                    panic!("expected converged frozen approx expectation");
                };
                let FrozenApproxConverged {
                    real_lower,
                    real_upper,
                    imag_lower,
                    imag_upper,
                    ..
                } = *exp;
                let zero = Rational::from(0_i64);
                let got_r_lo = ans.ball().lower();
                let got_r_hi = ans.ball().upper();
                if got_r_lo == &real_lower
                    && got_r_hi == &real_upper
                    && zero == imag_lower
                    && zero == imag_upper
                {
                    exact += 1;
                } else {
                    let got_rw = got_r_hi.subtract(got_r_lo, &mut c).unwrap();
                    let exp_rw = real_upper.subtract(&real_lower, &mut c).unwrap();
                    let exp_iw = imag_upper.subtract(&imag_lower, &mut c).unwrap();
                    if got_rw.compare(&exp_rw, &mut c).unwrap() == Ordering::Greater
                        || zero.compare(&exp_iw, &mut c).unwrap() == Ordering::Greater
                    {
                        widened += 1;
                    } else {
                        narrower += 1;
                    }
                }
            }
            Ok(Settled::Value(Answer::ComplexBall(ans))) => {
                let mut c = wide();
                let FrozenApproxExpected::Converged(exp) =
                    parse_frozen_approx_expected(row.text("answer"), &mut c).unwrap()
                else {
                    panic!("expected converged frozen approx expectation");
                };
                let FrozenApproxConverged {
                    real_lower,
                    real_upper,
                    imag_lower,
                    imag_upper,
                    ..
                } = *exp;
                let got_r_lo = ans.ball().real().lower();
                let got_r_hi = ans.ball().real().upper();
                let got_i_lo = ans.ball().imaginary().lower();
                let got_i_hi = ans.ball().imaginary().upper();
                if got_r_lo == &real_lower
                    && got_r_hi == &real_upper
                    && got_i_lo == &imag_lower
                    && got_i_hi == &imag_upper
                {
                    exact += 1;
                } else {
                    let got_rw = got_r_hi.subtract(got_r_lo, &mut c).unwrap();
                    let exp_rw = real_upper.subtract(&real_lower, &mut c).unwrap();
                    let got_iw = got_i_hi.subtract(got_i_lo, &mut c).unwrap();
                    let exp_iw = imag_upper.subtract(&imag_lower, &mut c).unwrap();
                    if got_rw.compare(&exp_rw, &mut c).unwrap() == Ordering::Greater
                        || got_iw.compare(&exp_iw, &mut c).unwrap() == Ordering::Greater
                    {
                        widened += 1;
                    } else {
                        narrower += 1;
                    }
                }
            }
            Ok(Settled::State(_)) => state_ok += 1,
            Err(_) => err_ok += 1,
            other => panic!("unexpected settled outcome in numerical_evaluation: {other:?}"),
        }
    }
    assert_eq!(exact, 196);
    assert_eq!(narrower, 4);
    assert_eq!(widened, 12);
    assert!(widened <= 16, "widened rows {widened} exceeded 5% cap (16)");
    assert_eq!(state_ok, 12);
    assert_eq!(err_ok, 68);
    assert_eq!(accounted_diffs, 32);
    assert_eq!(
        exact + narrower + widened + state_ok + err_ok + accounted_diffs,
        324
    );
}

// `PROGRAM_CASES` holds 35 rows of the enabled slices, each once. A case
// without a difference is a usage error for the arguments of its row, as in
// the row; a case with one gives another status than its row, takes other
// arguments for the same outcome, or lacks in the help what the row finds
// there. The replay reports a usage error that the table does not hold.
#[test]
fn the_program_cases_are_rows_of_the_enabled_slices() {
    let mut rows = BTreeMap::new();
    for slice in SLICES.iter().filter(|slice| enabled(slice)) {
        for row in select(slice, vectors()).cli {
            rows.insert(row.text("id"), row);
        }
    }
    let ids: BTreeSet<&str> = PROGRAM_CASES.iter().map(|case| case.id).collect();
    assert_eq!(ids.len(), PROGRAM_CASES.len());
    let mut differences = [0; 4];
    for case in &PROGRAM_CASES {
        let id = case.id;
        let row = rows
            .get(id)
            .unwrap_or_else(|| panic!("no enabled row {id}"));
        let (status, stdout) = (row.text("status"), row.get("stdout"));
        let is_rewritten = case.arguments.is_some_and(|new| new != row_arguments(row));
        let changed = match case.outcome {
            ProgramOutcome::UsageError => {
                assert_eq!((status, stdout), ("2", None), "{id}");
                is_rewritten
            }
            ProgramOutcome::Answer => {
                assert_eq!(status, "0", "{id}");
                is_rewritten
            }
            ProgramOutcome::Error(kind) => {
                assert!(status != "1" || row.text("kind") == kind, "{id}");
                status != "1" || is_rewritten
            }
            ProgramOutcome::HelpWithout(name) => stdout.unwrap().contains(name),
            ProgramOutcome::NoLine => status != "0",
        };
        assert_eq!(case.difference.is_some(), changed, "{id}");
        if let Some(difference) = case.difference {
            differences[difference as usize] += 1;
        }
    }
    // Options before the operation, the generated help, the contract, a later
    // release.
    assert_eq!(differences, [9, 6, 4, 0]);
}

// The replay through the program finds a wrong expectation: an answer that
// the row does not have, and each kind of outcome for a row of another kind.
#[test]
fn a_wrong_program_case_fails_the_replay() {
    let vectors = vectors();
    let row = |id: &str| -> &Row { vectors.cli.iter().find(|row| row.text("id") == id).unwrap() };
    let wrong = [
        (
            "core/eval-without-expression-is-a-usage-error",
            ProgramOutcome::NoLine,
        ),
        (
            "interface/missing-command-is-a-usage-error",
            ProgramOutcome::UsageError,
        ),
        (
            "interface/unknown-command-is-a-usage-error",
            ProgramOutcome::Error("Syntax"),
        ),
        (
            "interface/help-lists-matrix",
            ProgramOutcome::HelpWithout("mfactor"),
        ),
    ];
    for (id, outcome) in wrong {
        let case = changed(id, outcome, ProgramDifference::Contract);
        assert!(replay_through_program(&case, row(id)).is_err(), "{id}");
    }

    let id = "algebra/field-value-with-named-variable";
    let corrupted = Vectors::read(
        &corrupted(&CLI_CASES, id, "stdout", "1\\n"),
        LIBRARY.bytes,
        ROOT_CALLS.bytes,
    );
    let replay = replay(&select(slice("number_fields"), &corrupted));
    assert_eq!(replay.differing_ids, [(CLI_CASES.name, id.to_owned())]);
}

// The inventory of the integration tests has 8 rows about the command line,
// the replay of the command-line cases and the tests of the program, and
// each names kalyx tests that exist. Three of them differ, `ex4`, `ex5` and
// `ex6` of the program.
#[test]
fn every_inventory_row_of_the_command_line_has_its_tests() {
    let sources = [include_str!("cli.rs"), include_str!("slices.rs")];
    let inventory = read(&INTEGRATION_TESTS, INTEGRATION_TESTS.bytes);
    let rows: BTreeSet<&str> = inventory
        .iter()
        .map(|row| row.text("id"))
        .filter(|id| id.starts_with("interface::cases::") || id.starts_with("interface::cli::"))
        .collect();
    let named: BTreeSet<&str> = COMMAND_LINE_TESTS.iter().map(|(id, _, _)| *id).collect();
    assert_eq!(named, rows);
    let mut differing = 0;
    let mut differences = [0; 4];
    for (id, tests, reasons) in COMMAND_LINE_TESTS {
        assert!(!tests.is_empty(), "{id}");
        for test in tests {
            let item = format!("#[test]\nfn {test}() {{");
            assert!(
                sources.iter().any(|source| source.contains(&item)),
                "{id}: no test {test}"
            );
        }
        differing += usize::from(!reasons.is_empty());
        for reason in reasons {
            differences[*reason as usize] += 1;
        }
    }
    assert_eq!(differing, 3);
    // Options before the operation, the generated help, the contract, a later
    // release.
    assert_eq!(differences, [1, 0, 1, 2]);
}

// The slices marked pending are counted and printed, not replayed; the
// enabled and pending slice counts match the registered table.
#[test]
fn the_pending_slices_are_counted() {
    let vectors = vectors();
    let enabled_count = SLICES.iter().filter(|slice| enabled(slice)).count();
    let mut pending = Vec::new();
    let mut rows = [0; 3];
    for slice in SLICES.iter().filter(|slice| !enabled(slice)) {
        let counts = select(slice, vectors).rows();
        println!(
            "pending slice {}: {} command-line cases, {} library observations, {} root calls",
            slice.name, counts[0], counts[1], counts[2]
        );
        for (total, count) in rows.iter_mut().zip(counts) {
            *total += count;
        }
        pending.push(slice.name);
    }
    println!(
        "{} enabled slices, {} pending slices: {} command-line cases, {} library observations, {} root calls",
        enabled_count,
        pending.len(),
        rows[0],
        rows[1],
        rows[2]
    );
    assert_eq!(enabled_count, 23);
    assert!(pending.is_empty(), "{pending:?}");
    assert_eq!(rows, [0, 0, 0]);
    assert!(enabled(slice("binary64_scalar_fixtures")));
    assert!(
        select(slice("command_line"), vectors)
            .cli
            .iter()
            .any(
                |row| row.text("id") == "interface/missing-command-is-a-usage-error"
                    && row.get("command").is_none()
            )
    );
}

// The slice status table in `vectors/README.md` matches `SLICES` row for row:
// exact slice names, command/id selectors, root-call requests, library
// operations, `[cli, library, root_calls]` counts, and enabled/pending status.
#[test]
fn vectors_readme_slice_table_matches_slices() {
    const README: &str = include_str!("../vectors/README.md");
    const HEADER: &str = "| Slice | Commands | Root-call requests | Library operations | Rows: cases, observations, root calls | State |";

    /// Extracts backtick-delimited code spans from a Markdown table cell.
    fn backticked(cell: &str) -> Vec<&str> {
        let mut items = Vec::new();
        let mut rest = cell;
        while let Some((_, after_open)) = rest.split_once('`') {
            let (item, after_close) = after_open
                .split_once('`')
                .unwrap_or_else(|| panic!("unclosed backtick in `{cell}`"));
            items.push(item);
            rest = after_close;
        }
        items
    }

    /// Parses a comma-grouped decimal count such as `"3,645"` or `"0"`.
    fn parse_count(text: &str) -> usize {
        text.trim()
            .replace(',', "")
            .parse::<usize>()
            .unwrap_or_else(|err| panic!("invalid count `{text}`: {err}"))
    }

    let vectors = vectors();
    let mut lines = README.lines();
    assert!(
        lines.any(|line| line.trim() == HEADER),
        "slice status table header missing from vectors/README.md"
    );
    let separator = lines.next().expect("missing table separator row");
    assert!(
        separator.trim().starts_with("| --- |"),
        "unexpected table separator row: {separator}"
    );

    let mut parsed_rows = Vec::new();
    for line in lines {
        let trimmed = line.trim();
        if !trimmed.starts_with('|') {
            break;
        }
        let cells: Vec<&str> = trimmed
            .trim_matches('|')
            .split('|')
            .map(str::trim)
            .collect();
        assert_eq!(cells.len(), 6, "expected 6 columns in `{line}`");
        parsed_rows.push(cells);
    }

    assert_eq!(
        parsed_rows.len(),
        SLICES.len(),
        "README slice table row count does not match SLICES"
    );

    for (cells, slice) in parsed_rows.iter().zip(SLICES.iter()) {
        let names = backticked(cells[0]);
        assert_eq!(names, [slice.name], "slice name mismatch in `{:?}`", cells);

        let cmd_tokens = backticked(cells[1]);
        match slice.cli {
            CliSelector::Commands(commands) => {
                assert!(
                    !cells[1].contains("by id"),
                    "{}: command-selected slice must not carry a `by id` suffix",
                    slice.name
                );
                assert_eq!(cmd_tokens, commands, "{}: commands mismatch", slice.name);
            }
            CliSelector::Ids(ids) => {
                let expected_suffix = format!("({} by id)", ids.len());
                assert!(
                    cells[1].ends_with(&expected_suffix),
                    "{}: expected Commands cell `{}` to end with `{expected_suffix}`",
                    slice.name,
                    cells[1]
                );
                let expected_cmds: Vec<&str> = select(slice, vectors)
                    .cli
                    .iter()
                    .map(|row| row.get("command").unwrap_or("-"))
                    .collect::<BTreeSet<&str>>()
                    .into_iter()
                    .collect();
                assert_eq!(
                    cmd_tokens, expected_cmds,
                    "{}: distinct commands mismatch",
                    slice.name
                );
            }
        }

        assert_eq!(
            backticked(cells[2]),
            slice.requests,
            "{}: root-call requests mismatch",
            slice.name
        );

        let expected_ops: Vec<&str> = slice.operations.iter().map(|op| op.name).collect();
        assert_eq!(
            backticked(cells[3]),
            expected_ops,
            "{}: library operations mismatch",
            slice.name
        );

        let row_parts: Vec<&str> = cells[4].split(", ").collect();
        assert_eq!(
            row_parts.len(),
            3,
            "{}: expected 3 row counts in `{}`",
            slice.name,
            cells[4]
        );
        let parsed_counts = [
            parse_count(row_parts[0]),
            parse_count(row_parts[1]),
            parse_count(row_parts[2]),
        ];
        assert_eq!(
            parsed_counts, slice.rows,
            "{}: row counts mismatch",
            slice.name
        );

        let state_cell = cells[5];
        if enabled(slice) {
            let detail = state_cell.strip_prefix("enabled: ").unwrap_or_else(|| {
                panic!("{}: expected enabled state, got `{state_cell}`", slice.name)
            });
            let detail = detail.split(" (").next().unwrap();
            let mut compared = 0;
            let mut program = 0;
            let mut budget = 0;
            let mut session = 0;
            for part in detail.split(", ") {
                if let Some(n) = part.strip_suffix(" compared") {
                    compared = parse_count(n);
                } else if let Some(n) = part.strip_suffix(" through the program") {
                    program = parse_count(n);
                } else if let Some(n) = part.strip_suffix(" under other budgets") {
                    budget = parse_count(n);
                } else if let Some(n) = part.strip_suffix(" in the tests of `repl/`") {
                    session = parse_count(n);
                } else {
                    panic!("{}: unexpected enabled state clause `{part}`", slice.name);
                }
            }
            let expected = ENABLED_SLICE_REPLAY_COUNTS
                .iter()
                .find(|(name, ..)| *name == slice.name)
                .unwrap_or_else(|| {
                    panic!("{}: missing from ENABLED_SLICE_REPLAY_COUNTS", slice.name)
                });
            assert_eq!(
                (compared, program, budget),
                (expected.1, expected.2, expected.3),
                "{}: enabled replay counts mismatch",
                slice.name
            );
            assert_eq!(session, session_cases(slice), "{}", slice.name);
            assert_eq!(
                compared + program + budget + session,
                slice.rows.iter().sum::<usize>(),
                "{}: enabled counts do not sum to selected rows",
                slice.name
            );
        } else {
            assert!(
                state_cell == "pending" || state_cell.starts_with("pending ("),
                "{}: expected pending state, got `{state_cell}`",
                slice.name
            );
        }
    }
}

// An observation targeting an unregistered command or a still-pending root
// call becomes a difference of its row, since the dispatch table does not
// hold its command or no request form exists yet.
#[test]
fn an_observation_that_a_request_cannot_express_is_a_difference() {
    let vectors = vectors();
    let operation = |slice_name: &str, name: &str| -> &'static Operation {
        slice(slice_name)
            .operations
            .iter()
            .find(|operation| operation.name == name)
            .unwrap()
    };
    let pending_op = Operation {
        name: "diff",
        command: "field-factor",
        operands: &[("field", "field(x^2 + 1, 0)")],
        inputs: &[],
        scope_free: false,
    };
    let diff_row = vectors
        .library
        .iter()
        .find(|row| row.text("id") == "i90_none_diff_w1000000")
        .unwrap();
    assert_eq!(
        observation_request(&pending_op, diff_row),
        Request::new("field-factor", "x", "x").with_operand("field", "field(x^2 + 1, 0)")
    );
    let Disposition::Compared(Err(found)) = observation(&pending_op, diff_row) else {
        panic!("pending command observation is not a difference");
    };
    assert_eq!(found, "expected ok 1, observed Unsupported");

    let pending_root = vectors
        .root_calls
        .iter()
        .find(|row| row.text("request") == "limit 0+")
        .unwrap();
    let Disposition::Compared(Err(root_diff)) = root_call(pending_root) else {
        panic!("pending root call is not a difference");
    };
    assert_eq!(
        root_diff,
        "the root call request `limit 0+` has no request form yet"
    );

    // The polynomial expansion reads no scope: its row in the scope `pos`
    // is the request of the scope `none`.
    let expand = operation("polynomials", "expand");
    let row = vectors
        .library
        .iter()
        .find(|row| row.text("id") == "i08_pos_expand_w1000000")
        .unwrap();
    assert_eq!(
        observation_request(expand, row),
        Request::new("expand", "x", row.text("input"))
    );
}

// The requests and expected answers of the full vectors become the fields
// and roles of release 0.2: a ring argument of a command-line case becomes
// the entries of the roles `variables` and `monomial_order`, a scope
// argument the entry of the role `scope`, and a case with more than one
// argument after them stays a difference; an expected answer splits into
// its text, its condition after ` where ` and its scope after
// ` assuming `. The two slices of these cases are pending, so the replay
// does not run them, and this test checks what it builds.
#[test]
fn frozen_conditions_scopes_and_rings_become_fields_and_roles() {
    let vectors = vectors();
    let case = |id: &str| -> &Row {
        vectors
            .cli
            .iter()
            .find(|row| row.text("id") == id)
            .unwrap_or_else(|| panic!("no case {id}"))
    };
    let Ok((request, limits, field)) = cli_request(case("algebra/mpoly-expands-square")) else {
        panic!("the ring case is a request");
    };
    assert_eq!(
        request,
        Request::new("mpoly", "x", "(x+y)^2")
            .with_operand("variables", "x, y")
            .with_operand("monomial_order", "lex")
    );
    assert_eq!((limits, field), (Limits::new(), None));
    let Ok((request, _, _)) = cli_request(case("symbolic/f-refine-uses-positivity")) else {
        panic!("the scope case is a request");
    };
    assert_eq!(
        request,
        Request::new("f-refine", "x", "sqrt(x^2)").with_operand("scope", "x: positive")
    );
    let Ok((request, _, _)) = cli_request(case("algebra/mdiff-partial-derivative")) else {
        panic!("the mdiff ring case is a request");
    };
    assert_eq!(
        request,
        Request::new("mdiff", "x", "x^2*y")
            .with_operand("variables", "x, y")
            .with_operand("monomial_order", "lex")
    );
    let Ok((request, limits, field)) =
        cli_request(case("symbolic/f-series-laurent-expansion-succeeds"))
    else {
        panic!("the f-series Laurent case is a request");
    };
    assert_eq!(
        request,
        Request::new("f-series", "x", "1/sin(x)")
            .with_operand("center", "0")
            .with_operand("order", "4")
    );
    assert_eq!((limits, field), (Limits::new(), None));
    let Ok((request, limits, field)) = cli_request(case("symbolic/f-series-work-limit")) else {
        panic!("the f-series work-limit case is a request");
    };
    assert_eq!(
        request,
        Request::new("f-series", "x", "1/sin(x)")
            .with_operand("center", "0")
            .with_operand("order", "4")
    );
    assert_eq!(
        (limits, field),
        (Limits::new().with_max_work(0), Some(LimitField::Work))
    );
    let Err(Disposition::Compared(Err(difference))) =
        cli_request(case("algebra/mint-partial-antiderivative"))
    else {
        panic!("a pending case with two arguments after its ring is a difference");
    };
    assert_eq!(difference, "2 operands, where a request has one input");
    assert_eq!(
        split_answer("x where is_nonzero(x)"),
        Expected {
            text: "x",
            condition: Some("is_nonzero(x)"),
            assumptions: None,
        }
    );
    assert_eq!(
        split_answer("x assuming {x:positive}"),
        Expected {
            text: "x",
            condition: None,
            assumptions: Some("x: positive".to_owned()),
        }
    );
    assert_eq!(
        split_answer("8*x^3"),
        Expected {
            text: "8*x^3",
            condition: None,
            assumptions: None,
        }
    );
    // Other braces are no scope, and the empty scope gives no entry.
    assert_eq!(scope_argument("{ 1 }"), None);
    assert_eq!(scope_argument("{}"), Some(None));
    assert_eq!(
        scope_argument("{x:real,y:positive}"),
        Some(Some("x: real, y: positive".to_owned()))
    );
    assert_eq!(
        ring_argument("Q[]:lex"),
        Some((String::new(), "lex".to_owned()))
    );
}

// The four cases of `assume` and `assumptions` as requests: the scope of a case
// of `assume` is a request of its own when it is not empty, and `false` in
// place of `true` gives the negated property.
#[test]
fn the_cases_of_a_session_become_its_requests() {
    let requests = |vectors: &Vectors| -> Vec<(String, Vec<Request>)> {
        let selection = select(slice("session_environment"), vectors);
        let requests = |row: &&Row| (row.text("id").to_owned(), session_requests(row).unwrap());
        selection.cli.iter().map(requests).collect()
    };
    let assume = |facts: &str| Request::new("assume", "x", facts);
    let read = |facts: &str| Request::new("assumptions", "x", "").with_operand("scope", facts);
    let mut expected: Vec<(String, Vec<Request>)> = [
        ("assume-adds-property", vec![assume("x: integer")]),
        (
            "assume-rejects-contradiction",
            vec![assume("x: positive"), assume("x: negative")],
        ),
        ("assumptions-parses-scope", vec![read("x: positive")]),
        (
            "assumptions-rejects-unknown-property",
            vec![read("x: weird")],
        ),
    ]
    .map(|(name, requests)| (format!("symbolic/{name}"), requests))
    .into();
    assert_eq!(requests(vectors()), expected);

    let negated = Vectors::read(
        &corrupted(
            &CLI_CASES,
            "symbolic/assume-adds-property",
            "args",
            r"{}\tx\tinteger\tfalse",
        ),
        LIBRARY.bytes,
        ROOT_CALLS.bytes,
    );
    expected[0].1 = vec![assume("x: !integer")];
    assert_eq!(requests(&negated), expected);
}

// A corrupted expectation of a case that runs in a session is one difference:
// another scope of `assume` and of `assumptions`, another kind of error, and an
// answer where the session fails.
#[test]
fn a_corrupted_case_of_a_session_fails_the_replay() {
    let sessions = slice("session_environment");
    assert!(replay(&select(sessions, vectors())).differences.is_empty());
    for (id, column, value) in [
        ("symbolic/assume-adds-property", "stdout", r"{x:real}\n"),
        ("symbolic/assumptions-parses-scope", "stdout", r"{}\n"),
        ("symbolic/assume-rejects-contradiction", "kind", "Syntax"),
        (
            "symbolic/assumptions-rejects-unknown-property",
            "kind",
            "ContradictoryAssumptions",
        ),
    ] {
        let vectors = Vectors::read(
            &corrupted(&CLI_CASES, id, column, value),
            LIBRARY.bytes,
            ROOT_CALLS.bytes,
        );
        let replay = replay(&select(sessions, &vectors));
        assert_eq!(replay.differing_ids, [(CLI_CASES.name, id.to_owned())]);
    }
}

/// The bytes of `file` with the field `column` of the row `id` set to
/// `value`.
fn corrupted(file: &File, id: &str, column: &str, value: &str) -> Vec<u8> {
    let index = file
        .columns
        .iter()
        .position(|known| *known == column)
        .unwrap();
    let mut found = 0;
    let text: String = std::str::from_utf8(file.bytes)
        .unwrap()
        .split_terminator('\n')
        .map(|line| {
            let mut fields: Vec<&str> = line.split('\t').collect();
            if fields[0] == id {
                fields[index] = value;
                found += 1;
            }
            format!("{}\n", fields.join("\t"))
        })
        .collect();
    assert_eq!(found, 1, "{id}");
    text.into_bytes()
}

// The replay fails when one expectation of an enabled slice is corrupted:
// the answer of a polynomial expansion, the error kind of a command-line
// case and the request failure of a cancelled request, each in a copy of
// its file, read and replayed the same way. Each corruption gives exactly
// one difference, at its row.
#[test]
fn a_corrupted_expectation_fails_the_replay() {
    let polynomials = slice("polynomials");
    assert!(
        replay(&select(polynomials, vectors()))
            .differences
            .is_empty()
    );
    let cases = [
        (
            Vectors::read(
                CLI_CASES.bytes,
                &corrupted(
                    &LIBRARY,
                    "i08_none_expand_w1000000",
                    "answer",
                    "(4*(x)^(3))",
                ),
                ROOT_CALLS.bytes,
            ),
            "library.tsv i08_none_expand_w1000000: expected ok (4*(x)^(3)), observed ok 8*x^3",
        ),
        (
            Vectors::read(
                &corrupted(
                    &CLI_CASES,
                    "algebra/expand-rejects-polynomial-division",
                    "kind",
                    "UnknownSymbol",
                ),
                LIBRARY.bytes,
                ROOT_CALLS.bytes,
            ),
            "cli_cases.tsv algebra/expand-rejects-polynomial-division: expected UnknownSymbol, observed NotPolynomial",
        ),
        (
            Vectors::read(
                CLI_CASES.bytes,
                &corrupted(
                    &LIBRARY,
                    "i13_neg_expand_cancelled",
                    "result",
                    "ResourceLimit",
                ),
                ROOT_CALLS.bytes,
            ),
            "library.tsv i13_neg_expand_cancelled: expected ResourceLimit, observed Cancelled",
        ),
    ];
    for (corrupted, difference) in cases {
        let replay = replay(&select(polynomials, &corrupted));
        assert_eq!(replay.differences, [difference]);
    }
}
