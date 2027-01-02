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
//! and the library `expand` observations and root calls that no slice names.
//! They are neither replayed nor counted as pending, and a test checks how many
//! there are.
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
//! `vectors/README.md` states how a row becomes a request and under which
//! limits it runs.

#![allow(
    clippy::expect_used,
    clippy::unwrap_used,
    clippy::panic,
    reason = "the helpers of the tests unwrap the rows that tests/vectors.rs checks, and the tests panic with the differences that they find"
)]

#[allow(
    dead_code,
    reason = "the module also serves tests/vectors.rs, which checks all six files; the replay reads three of them"
)]
mod full_vectors;

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::process::{Command, Stdio};
use std::sync::OnceLock;

use full_vectors::{CLI_CASES, File, INTEGRATION_TESTS, LIBRARY, ROOT_CALLS};
use kalyx::algebra::{RationalFunction, yun_squarefree};
use kalyx::assumptions::Assumptions;
use kalyx::coefficient::{CoefficientRing, Rationals};
use kalyx::command::{Answer, operation, serialize};
use kalyx::context::CancelFlag;
use kalyx::multivariate::{MonomialOrder, MultivariatePolynomial, MultivariateRing};
use kalyx::number::Rational;
use kalyx::numerical::{NumericMethod, Rounding};
use kalyx::polynomial::{Polynomial, PolynomialRing};
use kalyx::real_roots::{
    ComplexAlgebraic, ComplexRoots, FieldElement, RealRoot, RealRoots, count_real_roots,
    evaluate_algebraic_term, evaluate_complex_term, isolate_real_roots,
    number_field_from_embedding,
};
use kalyx::session::Session;
use kalyx::syntax::{parse_condition, parse_literal, parse_real_set, parse_scope};
use kalyx::term::Term;
use kalyx::{
    Completeness, Context, ErrorKind, Evidence, FaultKind, Guarantee, LimitExceeded, LimitField,
    LimitId, Limits, MathState, Outcome, Request, Settled, Truth, execute, parse,
};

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
/// pending `terminal_session` slice.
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

/// The slices: the 15 enabled slices of releases 0.1 and 0.2, followed by the
/// release 0.3 enabled and pending slices.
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
        state: SliceState::Pending,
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

/// Translates one frozen bracketed interval piece (such as `[0, 1)`,
/// `(-inf, 0)`, `(-inf, inf)`, or `[0, root(x^2-2,1)]`) into release 0.2
/// `set_input` syntax; returns `None` for unmappable forms such as closed
/// infinite endpoints (`[0, inf]`).
fn translate_frozen_interval_piece(piece: &str) -> Option<String> {
    let trimmed = piece.trim();
    let bytes = trimmed.as_bytes();
    if bytes.len() < 4 {
        return None;
    }
    let lower_closed = match bytes[0] {
        b'[' => true,
        b'(' => false,
        _ => return None,
    };
    let upper_closed = match bytes[bytes.len() - 1] {
        b']' => true,
        b')' => false,
        _ => return None,
    };
    let inner = &trimmed[1..trimmed.len() - 1];
    let (lo, hi) = split_two_top_level_args(inner)?;
    let lo_neg_inf = lo == "-inf";
    let hi_pos_inf = hi == "inf" || hi == "+inf";
    if lo == "inf" || lo == "+inf" || hi == "-inf" {
        return None;
    }
    if (lo_neg_inf && lower_closed) || (hi_pos_inf && upper_closed) {
        return None;
    }
    match (lo_neg_inf, hi_pos_inf) {
        (true, true) => Some(String::from("reals()")),
        (true, false) => {
            let head = if upper_closed { "Iic" } else { "Iio" };
            Some(format!("{head}({hi})"))
        }
        (false, true) => {
            let head = if lower_closed { "Ici" } else { "Ioi" };
            Some(format!("{head}({lo})"))
        }
        (false, false) => {
            let head = match (lower_closed, upper_closed) {
                (true, true) => "Icc",
                (true, false) => "Ico",
                (false, true) => "Ioc",
                (false, false) => "Ioo",
            };
            Some(format!("{head}({lo}, {hi})"))
        }
    }
}

/// Translates a frozen real-set string (`empty`, `empty set`, single bracketed
/// interval, or `I1 union I2 ...`) into release 0.2 `set_input` syntax without
/// modifying frozen vector files (see `vectors/README.md`).
fn translate_frozen_real_set(source: &str) -> Option<String> {
    let trimmed = source.trim();
    if trimmed == "empty" || trimmed == "empty set" {
        return Some(String::from("union()"));
    }
    let mut pieces = Vec::new();
    for piece in trimmed.split(" union ") {
        pieces.push(translate_frozen_interval_piece(piece)?);
    }
    match pieces.len() {
        0 => None,
        1 => Some(pieces.swap_remove(0)),
        _ => Some(format!("union({})", pieces.join(", "))),
    }
}

/// Rewrites frozen earlier algebraic literal heads into release 0.2 syntax
/// without altering the frozen vector files (see `vectors/README.md`):
/// - `principal(u, n)` -> `rootn(u, n)`;
/// - `radical(q, n)` -> `rootn(q, n)` when `q` is a nonnegative rational
///   literal, and `-rootn(-q, n)` when `q` is a negative rational literal and
///   `n` is an odd positive integer.
fn rewrite_frozen_algebraic_literals(source: &str) -> String {
    let mut current = source.to_owned();
    for _ in 0..16 {
        let next = rewrite_frozen_algebraic_literals_pass(&current);
        if next == current {
            break;
        }
        current = next;
    }
    current
}

fn is_ident_byte(byte: u8) -> bool {
    byte.is_ascii_alphanumeric() || byte == b'_'
}

fn split_two_top_level_args(inner: &str) -> Option<(&str, &str)> {
    let bytes = inner.as_bytes();
    let mut depth = 0_usize;
    let mut comma = None;
    for (idx, &b) in bytes.iter().enumerate() {
        match b {
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => depth = depth.checked_sub(1)?,
            b',' if depth == 0 => {
                if comma.is_some() {
                    return None;
                }
                comma = Some(idx);
            }
            _ => {}
        }
    }
    let idx = comma?;
    Some((inner[..idx].trim(), inner[idx + 1..].trim()))
}

fn is_unsigned_rational_literal(text: &str) -> bool {
    let mut parts = text.split('/');
    let Some(num) = parts.next() else {
        return false;
    };
    let is_digits = |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit());
    if !is_digits(num.trim()) {
        return false;
    }
    match (parts.next(), parts.next()) {
        (None, None) => true,
        (Some(den), None) => is_digits(den.trim()),
        _ => false,
    }
}

fn rewrite_frozen_algebraic_literals_pass(source: &str) -> String {
    let bytes = source.as_bytes();
    let mut out = String::with_capacity(source.len());
    let mut i = 0_usize;
    while i < bytes.len() {
        let prev_ident = i > 0 && is_ident_byte(bytes[i - 1]);
        let head = if !prev_ident && source[i..].starts_with("principal(") {
            Some("principal")
        } else if !prev_ident && source[i..].starts_with("radical(") {
            Some("radical")
        } else {
            None
        };
        if let Some(name) = head {
            let open = i + name.len();
            let mut depth = 0_usize;
            let mut close = None;
            for (offset, &b) in bytes[open..].iter().enumerate() {
                match b {
                    b'(' => depth += 1,
                    b')' => {
                        depth -= 1;
                        if depth == 0 {
                            close = Some(open + offset);
                            break;
                        }
                    }
                    _ => {}
                }
            }
            if let Some(end) = close {
                let inner = &source[open + 1..end];
                if name == "principal" {
                    if let Some((arg, deg)) = split_two_top_level_args(inner) {
                        out.push_str("rootn(");
                        out.push_str(arg);
                        out.push_str(", ");
                        out.push_str(deg);
                        out.push(')');
                        i = end + 1;
                        continue;
                    }
                } else if let Some((arg, deg)) = split_two_top_level_args(inner)
                    && let Ok(n) = deg.parse::<u64>()
                    && n >= 1
                {
                    if is_unsigned_rational_literal(arg) {
                        out.push_str("rootn(");
                        out.push_str(arg);
                        out.push_str(", ");
                        out.push_str(deg);
                        out.push(')');
                        i = end + 1;
                        continue;
                    } else if let Some(unsigned) = arg.strip_prefix('-').map(str::trim)
                        && is_unsigned_rational_literal(unsigned)
                        && n % 2 == 1
                    {
                        out.push_str("-rootn(");
                        out.push_str(unsigned);
                        out.push_str(", ");
                        out.push_str(deg);
                        out.push(')');
                        i = end + 1;
                        continue;
                    }
                }
            }
        }
        let ch = source[i..].chars().next().expect("valid utf-8 boundary");
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

/// The scope of a scope argument of the earlier command-line program, such
/// as `{x:positive}` or `{x:real,y:positive}`, as the text of the role
/// `scope`, `x: real, y: positive` with a space after each `:` and `,`;
/// `Some(None)` for the empty scope `{}`, which holds no facts and so gives
/// no entry, as the default of the role; and `None` for an argument that is
/// no scope, such as a program `{ 1 }`.
fn scope_argument(item: &str) -> Option<Option<String>> {
    let inner = item.strip_prefix('{')?.strip_suffix('}')?;
    if inner.is_empty() {
        return Some(None);
    }
    let mut facts = Vec::new();
    for fact in inner.split(',') {
        let (name, property) = fact.trim().split_once(':')?;
        let (name, property) = (name.trim(), property.trim());
        if !is_name(name) || !is_name(property) {
            return None;
        }
        facts.push(format!("{name}: {property}"));
    }
    Some(Some(facts.join(", ")))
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

/// Whether `text` is an identifier: an ASCII letter or `_`, then ASCII
/// letters, digits and `_`.
fn is_name(text: &str) -> bool {
    let mut bytes = text.bytes();
    bytes
        .next()
        .is_some_and(|first| first.is_ascii_alphabetic() || first == b'_')
        && bytes.all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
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
/// case of `PROGRAM_CASES` runs through the program instead, and a case of
/// `SESSION_COMMANDS` in a session.
fn cli_case(row: &Row) -> Disposition {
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

/// The programs of the rows of `program` that the replay compares as requests and
/// that kalyx writes in another way, each with its text in kalyx: `;` separates
/// statements, a call has its arguments in parentheses, and `run` stands before a
/// command.
const WRITTEN_PROGRAMS: [(&str, &str); 2] = [
    (
        "{ let s = \"x --work 1\" | col-elem s; 2 }",
        "{ let s = \"x --work 1\"; run col-elem(s, 2) }",
    ),
    (
        "{ fn f(x) = x^2 | call f; 3 }",
        "{ fn f(x) = x^2; call f(3) }",
    ),
];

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
/// errors of the earlier program, five answers and an error under a budget,
/// which kalyx counts in its own units but which these rows stay far below, and
/// the rows of the slice `command_line`.
static PROGRAM_CASES: [ProgramCase; 34] = [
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
// The comparison

/// An outcome as the `kind` and `result` columns name it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Named {
    /// `ok`: an answer.
    Answer,
    /// A result state.
    State(MathState),
    /// An error kind.
    Error(ErrorKind),
}

/// The outcome named `name`, or `None` for a name that kalyx does not
/// define, such as a kind of a later release.
fn named(name: &str) -> Option<Named> {
    let fault = |kind| Named::Error(ErrorKind::Fault(kind));
    Some(match name {
        "ok" => Named::Answer,
        "Undecided" => Named::State(MathState::Undecided),
        "NotConverged" => Named::State(MathState::NotConverged),
        "ResourceLimit" => Named::Error(ErrorKind::ResourceLimit),
        "Cancelled" => Named::Error(ErrorKind::Cancelled),
        "DeadlineExceeded" => Named::Error(ErrorKind::DeadlineExceeded),
        "Syntax" => fault(FaultKind::Syntax),
        "UnknownSymbol" => fault(FaultKind::UnknownSymbol),
        "DivisionByZero" => fault(FaultKind::DivisionByZero),
        "NonIntegerExponent" => fault(FaultKind::NonIntegerExponent),
        "NotPolynomial" => fault(FaultKind::NotPolynomial),
        "Unsupported" => fault(FaultKind::Unsupported),
        "Internal" => fault(FaultKind::Internal),
        "OutsideDomain" => fault(FaultKind::OutsideDomain),
        "VariableMismatch" => fault(FaultKind::VariableMismatch),
        "InvalidInterval" => fault(FaultKind::InvalidInterval),
        "ContradictoryAssumptions" => fault(FaultKind::ContradictoryAssumptions),
        "InvalidBinding" => fault(FaultKind::InvalidBinding),
        "StaleEnvironment" => fault(FaultKind::StaleEnvironment),
        "DimensionMismatch" => fault(FaultKind::DimensionMismatch),
        "InvalidEncoding" => fault(FaultKind::InvalidEncoding),
        "VerificationFailure" => fault(FaultKind::VerificationFailure),
        _ => return None,
    })
}

/// Limits far beyond every answer of the vectors, for reading, comparing
/// and displaying answers.
fn wide() -> Context {
    let limits = Limits::new()
        .with_max_work(u64::MAX)
        .with_max_depth(1 << 20)
        .with_max_nodes(1 << 40)
        .with_max_storage_bytes(1 << 40)
        .with_max_output_bytes(u64::MAX)
        .with_max_exponent(1 << 20)
        .with_max_integer_bits(1 << 20);
    Context::new(limits, CancelFlag::new())
}

/// The lowercase ASCII keyword of `truth`, for difference reporting.
fn truth_name(truth: Truth) -> &'static str {
    match truth {
        Truth::True => "true",
        Truth::False => "false",
        Truth::Unknown => "unknown",
        _ => "unknown",
    }
}

/// The outcome as the vectors write it, for the report of a difference.
fn observed(outcome: &Outcome) -> String {
    match outcome.result() {
        Ok(Settled::Value(Answer::Term(term))) => match term.display(&mut wide()) {
            Ok(text) => format!("ok {text}"),
            Err(error) => format!("ok, whose display failed with {:?}", error.kind()),
        },
        Ok(Settled::Value(Answer::Divrem(divrem))) => match divrem.format_display(&mut wide()) {
            Ok(text) => format!("ok {text}"),
            Err(error) => format!("ok, whose display failed with {:?}", error.kind()),
        },
        Ok(Settled::Value(Answer::Gcdex(gcdex))) => match gcdex.format_display(&mut wide()) {
            Ok(text) => format!("ok {text}"),
            Err(error) => format!("ok, whose display failed with {:?}", error.kind()),
        },
        Ok(Settled::Value(Answer::Squarefree(sqf))) => match sqf.format_display(&mut wide()) {
            Ok(text) => format!("ok {text}"),
            Err(error) => format!("ok, whose display failed with {:?}", error.kind()),
        },
        Ok(Settled::Value(Answer::Roots(roots))) => match roots.format_display(&mut wide()) {
            Ok(text) => format!("ok {text}"),
            Err(error) => format!("ok, whose display failed with {:?}", error.kind()),
        },
        Ok(Settled::Value(Answer::RootCount(count))) => match count.format_display(&mut wide()) {
            Ok(text) => format!("ok {text}"),
            Err(error) => format!("ok, whose display failed with {:?}", error.kind()),
        },
        Ok(Settled::Value(Answer::FunctionValue(_))) | Ok(Settled::Value(Answer::Series(_))) => {
            match serialize(outcome, &mut wide()) {
                Ok(bytes) => {
                    let line = String::from_utf8(bytes).expect("a line is UTF-8");
                    let cols: Vec<&str> = line
                        .strip_suffix('\n')
                        .expect("a line ends with a line feed")
                        .split('\t')
                        .collect();
                    let (text, cond, scope) = (cols[5], cols[6], cols[7]);
                    let mut out = format!("ok {text}");
                    if cond != "true" {
                        out.push_str(" where ");
                        out.push_str(cond);
                    }
                    if scope != "-" {
                        out.push_str(" assuming {");
                        out.push_str(scope);
                        out.push('}');
                    }
                    out
                }
                Err(error) => format!("ok, whose display failed with {:?}", error.kind()),
            }
        }
        Ok(Settled::Value(Answer::Factorization(fac))) => {
            format!("ok (factorization, {} factors)", fac.factors().len())
        }
        Ok(Settled::Value(Answer::PartialFractions(pf))) => format!(
            "ok (partial-fractions, {} terms, {} conditions)",
            pf.terms().len(),
            pf.conditions().len()
        ),
        Ok(Settled::Value(Answer::RationalFunction(_))) => match serialize(outcome, &mut wide()) {
            Ok(bytes) => {
                let line = String::from_utf8(bytes).expect("a line is UTF-8");
                let cols: Vec<&str> = line
                    .strip_suffix('\n')
                    .expect("a line ends with a line feed")
                    .split('\t')
                    .collect();
                let (text, cond) = (cols[5], cols[6]);
                if cond == "true" || cond == "-" {
                    format!("ok {text}; domain: all")
                } else {
                    format!("ok {text}; domain: {cond}")
                }
            }
            Err(error) => format!("ok, whose display failed with {:?}", error.kind()),
        },
        Ok(Settled::Value(Answer::Query(q))) => format!("ok {}", truth_name(q.truth())),
        Ok(Settled::Value(Answer::MultivariateRing(ring))) => {
            format!(
                "ok Q[{}]; order: {}",
                ring.variables().join(","),
                ring.order()
            )
        }
        Ok(Settled::Value(Answer::MultivariatePolynomial(mp))) => {
            match mp.format_display(&mut wide()) {
                Ok(text) => format!("ok {text}"),
                Err(error) => format!("ok, whose display failed with {:?}", error.kind()),
            }
        }
        Ok(Settled::Value(Answer::MultivariateDivision(mdiv))) => {
            match mdiv.format_display(&mut wide()) {
                Ok(text) => format!("ok {text}"),
                Err(error) => format!("ok, whose display failed with {:?}", error.kind()),
            }
        }
        Ok(Settled::Value(Answer::MultivariateFactorization(mfac))) => {
            match mfac.format_display(&mut wide()) {
                Ok(text) => format!("ok {text}"),
                Err(error) => format!("ok, whose display failed with {:?}", error.kind()),
            }
        }
        Ok(Settled::Value(Answer::RealAlgebraic(alg))) => match alg.format_display(&mut wide()) {
            Ok(text) => format!("ok {text}"),
            Err(error) => format!("ok, whose display failed with {:?}", error.kind()),
        },
        Ok(Settled::Value(Answer::ComplexAlgebraic(c))) => match c.format_display(&mut wide()) {
            Ok(text) => format!("ok {text}"),
            Err(error) => format!("ok, whose display failed with {:?}", error.kind()),
        },
        Ok(Settled::Value(Answer::ComplexRoots(roots))) => {
            match roots.format_display(&mut wide()) {
                Ok(text) => format!("ok {text}"),
                Err(error) => format!("ok, whose display failed with {:?}", error.kind()),
            }
        }
        Ok(Settled::Value(Answer::RealSet(set))) => match set.format_display(&mut wide()) {
            Ok(text) => format!("ok {text}"),
            Err(error) => format!("ok, whose display failed with {:?}", error.kind()),
        },
        Ok(Settled::Value(Answer::RealRelation(rel))) => match rel.format_display(&mut wide()) {
            Ok(text) => format!("ok {text}"),
            Err(error) => format!("ok, whose display failed with {:?}", error.kind()),
        },
        Ok(Settled::Value(Answer::Precision(p))) => format!("ok {p}"),
        Ok(Settled::Value(Answer::RealBall(ball))) => match ball.format_display(&mut wide()) {
            Ok(text) => format!("ok {text}"),
            Err(error) => format!("ok, whose display failed with {:?}", error.kind()),
        },
        Ok(Settled::Value(Answer::ComplexBall(ball))) => match ball.format_display(&mut wide()) {
            Ok(text) => format!("ok {text}"),
            Err(error) => format!("ok, whose display failed with {:?}", error.kind()),
        },
        Ok(Settled::Value(Answer::RoundedReal(rounded))) => format!("ok {rounded}"),
        Ok(Settled::Value(Answer::Truth(truth))) => format!("ok {}", truth_name(*truth)),
        Ok(Settled::Value(
            Answer::Text(value)
            | Answer::List(value)
            | Answer::Tuple(value)
            | Answer::Record(value)
            | Answer::Map(value)
            | Answer::Iterator(value),
        )) => match value.display(&mut wide()) {
            Ok(text) => format!("ok {text}"),
            Err(error) => format!("ok, whose display failed with {:?}", error.kind()),
        },
        Ok(Settled::State(state)) => format!("{state:?}"),
        Ok(_) => "ok (unhandled settled variant)".to_owned(),
        Err(error) => match (error.kind(), error.exceeded()) {
            (ErrorKind::ResourceLimit, Some(exceeded)) => {
                format!("ResourceLimit on {}", exceeded.id().name())
            }
            (ErrorKind::Fault(fault), _) => format!("{fault:?}"),
            (kind, _) => format!("{kind:?}"),
        },
    }
}

/// An expected answer split into the text of its value, its condition after
/// ` where ` and its scope after ` assuming `, as an answer line holds them
/// in its fields TEXT, CONDITION and ASSUMPTIONS.
#[derive(Debug, PartialEq, Eq)]
struct Expected<'a> {
    /// The text of the value.
    text: &'a str,
    /// The condition, without ` where `.
    condition: Option<&'a str>,
    /// The scope, without ` assuming ` and its braces, written as the role
    /// `scope` is.
    assumptions: Option<String>,
}

/// The expected answer `answer` split into its parts: a trailing
/// ` assuming {…}` is its scope, and then the text before the first
/// ` where ` is the text of its value and the rest its condition. The parts
/// are split only; the replay compares the text, and the condition and the
/// scope are compared with the answers whose kinds have them.
fn split_answer(answer: &str) -> Expected<'_> {
    let (rest, assumptions) = match answer.rsplit_once(" assuming ") {
        Some((rest, scope)) => match scope_argument(scope) {
            Some(scope) => (rest, Some(scope.unwrap_or_default())),
            None => (answer, None),
        },
        None => (answer, None),
    };
    let (text, condition) = match rest.split_once(" where ") {
        Some((text, condition)) => (text, Some(condition)),
        None => (rest, None),
    };
    Expected {
        text,
        condition,
        assumptions,
    }
}

/// Compares `outcome` with the expectation of a row: `result` names an
/// answer, a result state or an error kind; `answer` is the expected
/// answer, whose text is read with `parse` and compared with the value by
/// canonical form (except that a string, list, tuple, record or map answer is
/// read whole with `parse_literal` without splitting ` where ` or
/// ` assuming ` and compared by `stored_eq`, and a truth value is compared by
/// its keyword); and `field`, when the row sets one, is the field of `Limits`
/// that a `ResourceLimit` must name. Never compares display text or work.
/// Returns how they differ.
fn compare_outcome(
    result: &str,
    answer: Option<&str>,
    field: Option<LimitField>,
    refine_width: Option<&str>,
    expected_scope: Option<&str>,
    outcome: &Outcome,
) -> Result<(), String> {
    let expected = match (result, answer) {
        ("ok", Some(answer)) => format!("ok {answer}"),
        _ => result.to_owned(),
    };
    let differ = |why: &str| format!("expected {expected}, observed {}{why}", observed(outcome));
    let Some(named) = named(result) else {
        return Err(differ(", and kalyx has no such outcome"));
    };
    match (named, outcome.result()) {
        (Named::Answer, Ok(Settled::Value(Answer::Term(term)))) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let c = &mut wide();
            let expected = parse(split_answer(answer).text, c).map_err(|error| {
                differ(&format!(
                    ", and the answer fails to parse with {:?}",
                    error.kind()
                ))
            })?;
            match term.equals(&expected, c) {
                Ok(true) => Ok(()),
                Ok(false) => Err(differ("")),
                Err(error) => Err(differ(&format!(
                    ", and the comparison failed with {:?}",
                    error.kind()
                ))),
            }
        }
        (Named::Answer, Ok(Settled::Value(Answer::Divrem(divrem)))) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let c = &mut wide();
            let (exp_q, exp_r) = parse_divrem_expected(split_answer(answer).text, c)
                .map_err(|msg| differ(&format!(", and {msg}")))?;
            match (
                divrem.quotient().equals(&exp_q, c),
                divrem.remainder().equals(&exp_r, c),
            ) {
                (Ok(true), Ok(true)) => Ok(()),
                (Ok(_), Ok(_)) => Err(differ("")),
                (Err(error), _) | (_, Err(error)) => Err(differ(&format!(
                    ", and the comparison failed with {:?}",
                    error.kind()
                ))),
            }
        }
        (Named::Answer, Ok(Settled::Value(Answer::Gcdex(gcdex)))) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let c = &mut wide();
            let (exp_s, exp_t, exp_g) = parse_gcdex_expected(split_answer(answer).text, c)
                .map_err(|msg| differ(&format!(", and {msg}")))?;
            match (
                gcdex.left().equals(&exp_s, c),
                gcdex.right().equals(&exp_t, c),
                gcdex.gcd().equals(&exp_g, c),
            ) {
                (Ok(true), Ok(true), Ok(true)) => Ok(()),
                (Ok(_), Ok(_), Ok(_)) => Err(differ("")),
                (Err(error), _, _) | (_, Err(error), _) | (_, _, Err(error)) => Err(differ(
                    &format!(", and the comparison failed with {:?}", error.kind()),
                )),
            }
        }
        (Named::Answer, Ok(Settled::Value(Answer::Squarefree(sqf)))) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let c = &mut wide();
            let (exp_lead, exp_factors) =
                parse_squarefree_expected(split_answer(answer).text, sqf.variable(), c)
                    .map_err(|msg| differ(&format!(", and {msg}")))?;
            if &exp_lead != sqf.leading() || exp_factors.len() != sqf.factors().len() {
                return Err(differ(""));
            }
            for ((exp_poly, exp_mult), found) in exp_factors.iter().zip(sqf.factors()) {
                if *exp_mult != found.multiplicity()
                    || exp_poly.degrees() != found.factor().degrees()
                    || exp_poly.coefficients() != found.factor().coefficients()
                {
                    return Err(differ(""));
                }
            }
            Ok(())
        }
        (Named::Answer, Ok(Settled::Value(Answer::RootCount(count)))) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let (exp_distinct, exp_mult) = parse_root_count_expected(split_answer(answer).text)
                .map_err(|msg| differ(&format!(", and {msg}")))?;
            if count.distinct() == exp_distinct && count.with_multiplicity() == exp_mult {
                Ok(())
            } else {
                Err(differ(""))
            }
        }
        (Named::Answer, Ok(Settled::Value(Answer::Roots(roots)))) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let c = &mut wide();
            verify_roots_answer(roots, split_answer(answer).text, refine_width, c)
                .map_err(|msg| differ(&format!(", and {msg}")))
        }
        (Named::Answer, Ok(Settled::Value(Answer::FunctionValue(fv)))) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let c = &mut wide();
            let exp = split_answer(answer);
            let exp_term = parse(exp.text, c).map_err(|error| {
                differ(&format!(
                    ", and the answer fails to parse with {:?}",
                    error.kind()
                ))
            })?;
            let exp_cond =
                parse_condition(exp.condition.unwrap_or("true"), c).map_err(|error| {
                    differ(&format!(
                        ", and the condition fails to parse with {:?}",
                        error.kind()
                    ))
                })?;
            let scope_text = expected_scope.or(exp.assumptions.as_deref());
            let exp_assumptions = match scope_text {
                Some(text) if !text.is_empty() => parse_scope(text, c).map_err(|error| {
                    differ(&format!(
                        ", and the scope fails to parse with {:?}",
                        error.kind()
                    ))
                })?,
                _ => Assumptions::new(),
            };
            let term_eq = fv.term().equals(&exp_term, c).map_err(|error| {
                differ(&format!(
                    ", and the term comparison failed with {:?}",
                    error.kind()
                ))
            })?;
            let cond_eq = fv.condition().equals(&exp_cond, c).map_err(|error| {
                differ(&format!(
                    ", and the condition comparison failed with {:?}",
                    error.kind()
                ))
            })?;
            if term_eq && cond_eq && fv.assumptions() == &exp_assumptions {
                Ok(())
            } else {
                Err(differ(""))
            }
        }
        (Named::Answer, Ok(Settled::Value(Answer::Factorization(fac)))) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let c = &mut wide();
            let (exp_lead, exp_factors) =
                parse_squarefree_expected(split_answer(answer).text, fac.variable(), c)
                    .map_err(|msg| differ(&format!(", and {msg}")))?;
            if &exp_lead != fac.leading() || exp_factors.len() != fac.factors().len() {
                return Err(differ(""));
            }
            for ((exp_poly, exp_mult), found) in exp_factors.iter().zip(fac.factors()) {
                if *exp_mult != found.multiplicity()
                    || exp_poly.degrees() != found.factor().degrees()
                    || exp_poly.coefficients() != found.factor().coefficients()
                {
                    return Err(differ(""));
                }
            }
            Ok(())
        }
        (Named::Answer, Ok(Settled::Value(Answer::PartialFractions(pf)))) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let c = &mut wide();
            let (exp_poly, exp_terms, exp_conds) =
                parse_partial_fractions_expected(split_answer(answer).text, pf.variable(), c)
                    .map_err(|msg| differ(&format!(", and {msg}")))?;
            if exp_poly.degrees() != pf.polynomial().degrees()
                || exp_poly.coefficients() != pf.polynomial().coefficients()
                || exp_terms.len() != pf.terms().len()
                || exp_conds.len() != pf.conditions().len()
            {
                return Err(differ(""));
            }
            for ((exp_num, exp_base, exp_pow), found) in exp_terms.iter().zip(pf.terms()) {
                if *exp_pow != found.power()
                    || exp_num.degrees() != found.numerator().degrees()
                    || exp_num.coefficients() != found.numerator().coefficients()
                    || exp_base.degrees() != found.denominator_base().degrees()
                    || exp_base.coefficients() != found.denominator_base().coefficients()
                {
                    return Err(differ(""));
                }
            }
            for (exp_cond, found_cond) in exp_conds.iter().zip(pf.conditions()) {
                if exp_cond.degrees() != found_cond.degrees()
                    || exp_cond.coefficients() != found_cond.coefficients()
                {
                    return Err(differ(""));
                }
            }
            Ok(())
        }
        (Named::Answer, Ok(Settled::Value(Answer::RationalFunction(rf)))) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let c = &mut wide();
            let (exp_rf, exp_conds) =
                parse_rational_function_expected(split_answer(answer).text, rf.variable(), c)
                    .map_err(|msg| differ(&format!(", and {msg}")))?;
            if exp_rf.numerator().degrees() != rf.numerator().degrees()
                || exp_rf.numerator().coefficients() != rf.numerator().coefficients()
                || exp_rf.denominator().degrees() != rf.denominator().degrees()
                || exp_rf.denominator().coefficients() != rf.denominator().coefficients()
                || exp_conds.len() != rf.conditions().len()
            {
                return Err(differ(""));
            }
            for (exp_cond, found_cond) in exp_conds.iter().zip(rf.conditions()) {
                if exp_cond.degrees() != found_cond.degrees()
                    || exp_cond.coefficients() != found_cond.coefficients()
                {
                    return Err(differ(""));
                }
            }
            Ok(())
        }
        (Named::Answer, Ok(Settled::Value(Answer::Query(q)))) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let exp_truth = match split_answer(answer).text {
                "true" | "True" => Truth::True,
                "false" | "False" => Truth::False,
                "unknown" | "Unknown" => Truth::Unknown,
                other => {
                    return Err(differ(&format!(", and `{other}` is not a truth keyword")));
                }
            };
            if q.truth() == exp_truth {
                Ok(())
            } else {
                Err(differ(""))
            }
        }
        (Named::Answer, Ok(Settled::Value(Answer::MultivariateRing(ring)))) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let (exp_vars, exp_order) = parse_multivariate_ring_expected(split_answer(answer).text)
                .map_err(|msg| differ(&format!(", and {msg}")))?;
            if ring.variables() == exp_vars && ring.order() == exp_order {
                Ok(())
            } else {
                Err(differ(""))
            }
        }
        (Named::Answer, Ok(Settled::Value(Answer::MultivariatePolynomial(mp)))) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let c = &mut wide();
            let term = parse(split_answer(answer).text, c).map_err(|error| {
                differ(&format!(
                    ", and the expected polynomial fails to parse with {:?}",
                    error.kind()
                ))
            })?;
            let exp_poly = mp.ring().expand(&term, c).map_err(|error| {
                differ(&format!(
                    ", and the expected polynomial fails to expand with {:?}",
                    error.kind()
                ))
            })?;
            if mpoly_structurally_equal(mp.polynomial(), &exp_poly) {
                Ok(())
            } else {
                Err(differ(""))
            }
        }
        (Named::Answer, Ok(Settled::Value(Answer::MultivariateDivision(mdiv)))) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let c = &mut wide();
            let (exp_quots, exp_rem) =
                parse_multivariate_division_expected(split_answer(answer).text, mdiv.ring(), c)
                    .map_err(|msg| differ(&format!(", and {msg}")))?;
            if exp_quots.len() != mdiv.quotients().len()
                || !mpoly_structurally_equal(mdiv.remainder(), &exp_rem)
            {
                return Err(differ(""));
            }
            for (found_q, exp_q) in mdiv.quotients().iter().zip(&exp_quots) {
                if !mpoly_structurally_equal(found_q, exp_q) {
                    return Err(differ(""));
                }
            }
            Ok(())
        }
        (Named::Answer, Ok(Settled::Value(Answer::MultivariateFactorization(mfac)))) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let c = &mut wide();
            let (exp_ring, exp_lead, exp_factors) =
                parse_multivariate_factorization_expected(split_answer(answer).text, c)
                    .map_err(|msg| differ(&format!(", and {msg}")))?;
            if exp_ring.variables() != mfac.ring().variables()
                || exp_ring.order() != mfac.ring().order()
                || &exp_lead != mfac.leading()
                || exp_factors.len() != mfac.factors().len()
            {
                return Err(differ(""));
            }
            for ((exp_poly, exp_mult), found) in exp_factors.iter().zip(mfac.factors()) {
                if *exp_mult != found.multiplicity()
                    || !mpoly_structurally_equal(found.factor(), exp_poly)
                {
                    return Err(differ(""));
                }
            }
            Ok(())
        }
        (Named::Answer, Ok(Settled::Value(Answer::Series(se)))) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let c = &mut wide();
            let parsed =
                parse_series_expected(answer, c).map_err(|msg| differ(&format!(", and {msg}")))?;
            if se.variable() != parsed.variable || se.order() != parsed.order {
                return Err(differ(""));
            }
            let center_eq = se.center().equals(&parsed.center, c).map_err(|error| {
                differ(&format!(
                    ", and the center comparison failed with {:?}",
                    error.kind()
                ))
            })?;
            if !center_eq {
                return Err(differ(""));
            }
            match (se.coefficients(), &parsed.coefficients) {
                (None, None) => {}
                (Some(got), Some(exp)) => {
                    if got.len() != exp.len() {
                        return Err(differ(""));
                    }
                    for ((k, coeff), (exp_k, exp_coeff)) in got.iter().zip(exp.iter()) {
                        if k != exp_k {
                            return Err(differ(""));
                        }
                        let coeff_eq = coeff.equals(exp_coeff, c).map_err(|error| {
                            differ(&format!(
                                ", and the coefficient comparison failed with {:?}",
                                error.kind()
                            ))
                        })?;
                        if !coeff_eq {
                            return Err(differ(""));
                        }
                    }
                }
                _ => return Err(differ("")),
            }
            let cond_eq = se
                .condition()
                .equals(&parsed.condition, c)
                .map_err(|error| {
                    differ(&format!(
                        ", and the condition comparison failed with {:?}",
                        error.kind()
                    ))
                })?;
            if cond_eq { Ok(()) } else { Err(differ("")) }
        }
        (Named::Answer, Ok(Settled::Value(Answer::RealAlgebraic(alg)))) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let c = &mut wide();
            let text = rewrite_frozen_algebraic_literals(split_answer(answer).text);
            let term = parse(&text, c).map_err(|error| {
                differ(&format!(
                    ", and the expected algebraic answer fails to parse with {:?}",
                    error.kind()
                ))
            })?;
            let expected_alg = evaluate_algebraic_term(&term, c).map_err(|error| {
                differ(&format!(
                    ", and the expected algebraic answer fails to evaluate with {:?}",
                    error.kind()
                ))
            })?;
            match alg.equals(&expected_alg, c) {
                Ok(true) => Ok(()),
                Ok(false) => Err(differ("")),
                Err(error) => Err(differ(&format!(
                    ", and the comparison failed with {:?}",
                    error.kind()
                ))),
            }
        }
        (Named::Answer, Ok(Settled::Value(Answer::ComplexAlgebraic(val)))) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let c = &mut wide();
            let text = rewrite_frozen_algebraic_literals(split_answer(answer).text);
            let term = parse(&text, c).map_err(|error| {
                differ(&format!(
                    ", and the expected complex algebraic answer fails to parse with {:?}",
                    error.kind()
                ))
            })?;
            let expected_val = evaluate_complex_term(&term, c).map_err(|error| {
                differ(&format!(
                    ", and the expected complex algebraic answer fails to evaluate with {:?}",
                    error.kind()
                ))
            })?;
            match val.equals(&expected_val, c) {
                Ok(Evidence::Proved) => Ok(()),
                Ok(_) => Err(differ("")),
                Err(error) => Err(differ(&format!(
                    ", and the comparison failed with {:?}",
                    error.kind()
                ))),
            }
        }
        (Named::Answer, Ok(Settled::Value(Answer::ComplexRoots(roots)))) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let c = &mut wide();
            verify_complex_roots_answer(roots, split_answer(answer).text, c)
                .map_err(|msg| differ(&format!(", and {msg}")))
        }
        (Named::Answer, Ok(Settled::Value(Answer::RealSet(set)))) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let c = &mut wide();
            let text = rewrite_frozen_algebraic_literals(split_answer(answer).text);
            let Some(translated) = translate_frozen_real_set(&text) else {
                return Err(differ(", and the expected real set cannot be translated"));
            };
            let expected_set = parse_real_set(&translated, c).map_err(|error| {
                differ(&format!(
                    ", and the expected real set fails to parse with {:?}",
                    error.kind()
                ))
            })?;
            match set.equals(&expected_set, c) {
                Ok(true) => Ok(()),
                Ok(false) => Err(differ("")),
                Err(error) => Err(differ(&format!(
                    ", and the real-set comparison failed with {:?}",
                    error.kind()
                ))),
            }
        }
        (Named::Answer, Ok(Settled::Value(Answer::RealRelation(rel)))) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let lines: Vec<&str> = answer.lines().collect();
            let [sol_line, dom_line] = lines.as_slice() else {
                return Err(differ(", and the expected relation must have two lines"));
            };
            let Some(sol_raw) = sol_line.strip_prefix("solutions: ") else {
                return Err(differ(", and missing `solutions: ` prefix"));
            };
            let Some(dom_raw) = dom_line.strip_prefix("domain: ") else {
                return Err(differ(", and missing `domain: ` prefix"));
            };
            let Some(sol_tr) =
                translate_frozen_real_set(&rewrite_frozen_algebraic_literals(sol_raw))
            else {
                return Err(differ(", and expected solutions cannot be translated"));
            };
            let Some(dom_tr) =
                translate_frozen_real_set(&rewrite_frozen_algebraic_literals(dom_raw))
            else {
                return Err(differ(", and expected domain cannot be translated"));
            };
            let c = &mut wide();
            let exp_sol = parse_real_set(&sol_tr, c).map_err(|error| {
                differ(&format!(
                    ", and expected solutions fail to parse with {:?}",
                    error.kind()
                ))
            })?;
            let exp_dom = parse_real_set(&dom_tr, c).map_err(|error| {
                differ(&format!(
                    ", and expected domain fails to parse with {:?}",
                    error.kind()
                ))
            })?;
            if rel.completeness() != Completeness::Complete || rel.residual().is_some() {
                return Err(differ(", and relation is not complete"));
            }
            let sol_eq = rel.solutions().equals(&exp_sol, c).map_err(|error| {
                differ(&format!(
                    ", and solution comparison failed with {:?}",
                    error.kind()
                ))
            })?;
            let dom_eq = rel.domain().equals(&exp_dom, c).map_err(|error| {
                differ(&format!(
                    ", and domain comparison failed with {:?}",
                    error.kind()
                ))
            })?;
            if sol_eq && dom_eq {
                Ok(())
            } else {
                Err(differ(""))
            }
        }
        (Named::Answer, Ok(Settled::Value(Answer::NumberField(field)))) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let text = split_answer(answer).text;
            let Some(rest) = text.strip_prefix("Q(a); minimal: ") else {
                return Err(differ(", and missing `Q(a); minimal: ` prefix"));
            };
            let Some((min_str, emb_str)) = rest.split_once("; embedding: ") else {
                return Err(differ(", and missing `; embedding: ` separator"));
            };
            let c = &mut wide();
            let ring = PolynomialRing::new(Rationals, "a", c).map_err(|error| {
                differ(&format!(
                    ", and minimal polynomial ring failed with {:?}",
                    error.kind()
                ))
            })?;
            let min_term = parse(min_str, c).map_err(|error| {
                differ(&format!(
                    ", and expected minimal polynomial fails to parse with {:?}",
                    error.kind()
                ))
            })?;
            let min_poly = ring.expand(&min_term, c).map_err(|error| {
                differ(&format!(
                    ", and expected minimal polynomial fails to expand with {:?}",
                    error.kind()
                ))
            })?;
            let emb_src = rewrite_frozen_algebraic_literals(emb_str);
            let emb_term = parse(&emb_src, c).map_err(|error| {
                differ(&format!(
                    ", and expected embedding fails to parse with {:?}",
                    error.kind()
                ))
            })?;
            let emb_val = evaluate_complex_term(&emb_term, c).map_err(|error| {
                differ(&format!(
                    ", and expected embedding fails to evaluate with {:?}",
                    error.kind()
                ))
            })?;
            let expected_field =
                number_field_from_embedding(&min_poly, &emb_val, c).map_err(|error| {
                    differ(&format!(
                        ", and expected number field failed with {:?}",
                        error.kind()
                    ))
                })?;
            match field.same_parent(&expected_field, c) {
                Ok(true) => Ok(()),
                Ok(false) => Err(differ("")),
                Err(error) => Err(differ(&format!(
                    ", and number field comparison failed with {:?}",
                    error.kind()
                ))),
            }
        }
        (Named::Answer, Ok(Settled::Value(Answer::FieldElement(element)))) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let c = &mut wide();
            let text = split_answer(answer).text;
            let expected_term = parse(text, c).map_err(|error| {
                differ(&format!(
                    ", and expected field element fails to parse with {:?}",
                    error.kind()
                ))
            })?;
            let expected_elem = FieldElement::from_term(element.field().clone(), &expected_term, c)
                .map_err(|error| {
                    differ(&format!(
                        ", and expected field element fails to reduce with {:?}",
                        error.kind()
                    ))
                })?;
            match element.equals(&expected_elem, c) {
                Ok(Evidence::Proved) => Ok(()),
                Ok(_) => Err(differ("")),
                Err(error) => Err(differ(&format!(
                    ", and field element comparison failed with {:?}",
                    error.kind()
                ))),
            }
        }
        (Named::Answer, Ok(Settled::Value(Answer::RoundedReal(rounded)))) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let c = &mut wide();
            let text = split_answer(answer).text;
            let parts: Vec<&str> = text.split("; ").collect();
            let [val_str, bits_part, rounding_part, rel_part] = parts.as_slice() else {
                return Err(differ(
                    ", and expected rounded-real must have four `; `-separated fields",
                ));
            };
            let expected_value = parse_rational_expected(val_str, c)
                .map_err(|msg| differ(&format!(", and {msg}")))?;
            let expected_bits: u32 = bits_part
                .strip_prefix("bits: ")
                .and_then(|s| s.parse().ok())
                .ok_or_else(|| differ(", and expected rounded-real has invalid `bits:` field"))?;
            let expected_rounding: Rounding = rounding_part
                .strip_prefix("rounding: ")
                .and_then(|s| s.parse().ok())
                .ok_or_else(|| {
                    differ(", and expected rounded-real has invalid `rounding:` field")
                })?;
            let expected_relation = match rel_part.strip_prefix("relation: ") {
                Some("Less") => Ordering::Less,
                Some("Equal") => Ordering::Equal,
                Some("Greater") => Ordering::Greater,
                _ => {
                    return Err(differ(
                        ", and expected rounded-real has invalid `relation:` field",
                    ));
                }
            };
            if rounded.value() == &expected_value
                && rounded.bits() == expected_bits
                && rounded.rounding() == expected_rounding
                && rounded.relation() == expected_relation
            {
                Ok(())
            } else {
                Err(differ(""))
            }
        }
        (Named::Answer, Ok(Settled::Value(Answer::RealBall(ans)))) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let c = &mut wide();
            let zero = Rational::from(0_i64);
            verify_approx_enclosure_answer(
                ans.guarantee(),
                ans.bits(),
                ans.method(),
                (ans.ball().lower(), ans.ball().upper()),
                (&zero, &zero),
                split_answer(answer).text,
                c,
            )
            .map_err(|msg| differ(&format!(", and {msg}")))
        }
        (Named::Answer, Ok(Settled::Value(Answer::ComplexBall(ans)))) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let c = &mut wide();
            verify_approx_enclosure_answer(
                ans.guarantee(),
                ans.bits(),
                ans.method(),
                (ans.ball().real().lower(), ans.ball().real().upper()),
                (
                    ans.ball().imaginary().lower(),
                    ans.ball().imaginary().upper(),
                ),
                split_answer(answer).text,
                c,
            )
            .map_err(|msg| differ(&format!(", and {msg}")))
        }
        (Named::Answer, Ok(Settled::State(found))) => {
            let Some(answer) = answer else {
                return Err(differ(""));
            };
            match parse_frozen_approx_expected(split_answer(answer).text, &mut wide()) {
                Ok(FrozenApproxExpected::State(expected_state)) if expected_state == *found => {
                    Ok(())
                }
                _ => Err(differ("")),
            }
        }
        (Named::Answer, Ok(Settled::Value(Answer::Truth(found)))) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let exp_truth = match answer {
                "true" | "True" => Truth::True,
                "false" | "False" => Truth::False,
                "unknown" | "Unknown" => Truth::Unknown,
                other => {
                    return Err(differ(&format!(", and `{other}` is not a truth keyword")));
                }
            };
            if *found == exp_truth {
                Ok(())
            } else {
                Err(differ(""))
            }
        }
        (
            Named::Answer,
            Ok(Settled::Value(
                Answer::Text(value)
                | Answer::List(value)
                | Answer::Tuple(value)
                | Answer::Record(value)
                | Answer::Map(value),
            )),
        ) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let c = &mut wide();
            let expected = parse_literal(answer, c).map_err(|error| {
                differ(&format!(
                    ", and the expected collection fails to parse with {:?}",
                    error.kind()
                ))
            })?;
            match value.stored_eq(&expected, c) {
                Ok(true) => Ok(()),
                Ok(false) => Err(differ("")),
                Err(error) => Err(differ(&format!(
                    ", and the collection comparison failed with {:?}",
                    error.kind()
                ))),
            }
        }
        (Named::Answer, Ok(Settled::Value(_))) => Err(differ(
            ", and no comparison exists yet for this kind of value",
        )),
        (Named::State(state), Ok(Settled::State(found))) if state == *found => Ok(()),
        (Named::Error(kind), Err(error)) if error.kind() == kind => match field {
            Some(field)
                if kind == ErrorKind::ResourceLimit
                    && error.exceeded().map(LimitExceeded::id) != Some(&LimitId::Field(field)) =>
            {
                Err(differ(&format!(
                    ", where the row sets {}",
                    LimitId::Field(field).name()
                )))
            }
            _ => Ok(()),
        },
        _ => Err(differ("")),
    }
}

/// Parsed fields of a frozen `series(...)` expectation from the earlier
/// implementation.
struct ParsedSeriesExpected {
    variable: String,
    center: Term,
    order: u64,
    coefficients: Option<Vec<(i64, Term)>>,
    condition: Term,
}

/// Finds the byte offset of `needle` in `haystack` at parenthesis depth 0.
fn find_top_level(haystack: &str, needle: &str) -> Option<usize> {
    let mut depth = 0_usize;
    let bytes = haystack.as_bytes();
    let needle_bytes = needle.as_bytes();
    if needle_bytes.is_empty() || needle_bytes.len() > bytes.len() {
        return None;
    }
    let mut i = 0_usize;
    while i + needle_bytes.len() <= bytes.len() {
        if depth == 0 && &bytes[i..i + needle_bytes.len()] == needle_bytes {
            return Some(i);
        }
        match bytes[i] {
            b'(' => depth += 1,
            b')' => depth = depth.checked_sub(1)?,
            _ => {}
        }
        i += 1;
    }
    None
}

/// Splits `s` on `", "` strictly at parenthesis depth 0 so commas inside calls
/// such as `rootn(2, 256)` are not split.
fn split_top_level_commas(s: &str) -> Result<Vec<&str>, String> {
    let mut parts = Vec::new();
    let mut depth = 0_usize;
    let mut start = 0_usize;
    let bytes = s.as_bytes();
    let mut i = 0_usize;
    while i < bytes.len() {
        match bytes[i] {
            b'(' => depth += 1,
            b')' => {
                depth = depth.checked_sub(1).ok_or_else(|| {
                    "unbalanced close parenthesis in series coefficients".to_owned()
                })?;
            }
            b',' if depth == 0 => {
                if bytes.get(i + 1) != Some(&b' ') {
                    return Err("expected space after comma in series coefficients".to_owned());
                }
                parts.push(&s[start..i]);
                i += 2;
                start = i;
                continue;
            }
            _ => {}
        }
        i += 1;
    }
    if depth != 0 {
        return Err("unclosed parenthesis in series coefficients".to_owned());
    }
    parts.push(&s[start..]);
    Ok(parts)
}

/// Parses a frozen `series(...)` expectation string into its variable, center,
/// order, optional coefficient list, and source condition (ignoring the source
/// term text and any unconditional `assuming {…}` suffix on the source).
fn parse_series_expected(text: &str, c: &mut Context) -> Result<ParsedSeriesExpected, String> {
    let inner = text
        .strip_prefix("series(")
        .and_then(|s| s.strip_suffix(')'))
        .ok_or_else(|| "the expected series lacks `series(...)`".to_owned())?;
    let (var_str, rest) = inner
        .split_once(", center: ")
        .ok_or_else(|| "the expected series lacks `, center: `".to_owned())?;
    if var_str.is_empty() {
        return Err("the expected series has an empty variable".to_owned());
    }
    let order_sep = find_top_level(rest, ", order: ")
        .ok_or_else(|| "the expected series lacks `, order: `".to_owned())?;
    let center_str = &rest[..order_sep];
    let after_center = &rest[order_sep + ", order: ".len()..];
    let semi_pos = find_top_level(after_center, "; ")
        .ok_or_else(|| "the expected series lacks `; `".to_owned())?;
    let order_str = &after_center[..semi_pos];
    let body = &after_center[semi_pos + "; ".len()..];

    let order: u64 = order_str
        .parse()
        .map_err(|_| format!("the expected series order `{order_str}` is not a u64"))?;
    let center = parse(center_str, c).map_err(|error| {
        format!(
            "the expected series center `{center_str}` fails to parse with {:?}",
            error.kind()
        )
    })?;

    let (coefficients, source_str) = if let Some(src) = body.strip_prefix("unevaluated; source: ") {
        (None, src)
    } else if let Some(after_coeffs) = body.strip_prefix("coefficients: [") {
        let rem_sep = find_top_level(after_coeffs, "]; ")
            .ok_or_else(|| "the expected series lacks `]; ` after coefficients".to_owned())?;
        let coeffs_str = &after_coeffs[..rem_sep];
        let after_coeffs_end = &after_coeffs[rem_sep + "]; ".len()..];
        let src_sep = find_top_level(after_coeffs_end, "; source: ")
            .ok_or_else(|| "the expected series lacks `; source: `".to_owned())?;
        let rem_str = &after_coeffs_end[..src_sep];
        let expected_rem = format!("O(({var_str}-({center_str}))^{order_str})");
        if rem_str != expected_rem {
            return Err(format!(
                "the expected series remainder `{rem_str}` does not match `{expected_rem}`"
            ));
        }
        let src = &after_coeffs_end[src_sep + "; source: ".len()..];
        let mut parsed = Vec::new();
        if !coeffs_str.is_empty() {
            for entry in split_top_level_commas(coeffs_str)? {
                let (k_str, t_str) = entry
                    .split_once(": ")
                    .ok_or_else(|| format!("the expected series entry `{entry}` lacks `: `"))?;
                let k: i64 = k_str
                    .parse()
                    .map_err(|_| format!("the expected series power `{k_str}` is not an i64"))?;
                let term = parse(t_str, c).map_err(|error| {
                    format!(
                        "the expected series coefficient `{t_str}` fails to parse with {:?}",
                        error.kind()
                    )
                })?;
                parsed.push((k, term));
            }
        }
        (Some(parsed), src)
    } else {
        return Err(
            "the expected series body is neither `coefficients: [...]` nor `unevaluated`"
                .to_owned(),
        );
    };

    let cond_str = split_answer(source_str).condition.unwrap_or("true");
    let condition = parse_condition(cond_str, c).map_err(|error| {
        format!(
            "the expected series condition `{cond_str}` fails to parse with {:?}",
            error.kind()
        )
    })?;

    Ok(ParsedSeriesExpected {
        variable: var_str.to_owned(),
        center,
        order,
        coefficients,
        condition,
    })
}

/// Parses `"quotient: <q>\nremainder: <r>"` from a CLI case expectation.
fn parse_divrem_expected(text: &str, c: &mut Context) -> Result<(Term, Term), String> {
    let rest = text
        .strip_prefix("quotient: ")
        .ok_or_else(|| "the expected divrem lacks `quotient: `".to_owned())?;
    let (q_str, r_str) = rest
        .split_once("\nremainder: ")
        .ok_or_else(|| "the expected divrem lacks `\\nremainder: `".to_owned())?;
    let q =
        parse(q_str, c).map_err(|e| format!("expected quotient fails to parse: {:?}", e.kind()))?;
    let r = parse(r_str, c)
        .map_err(|e| format!("expected remainder fails to parse: {:?}", e.kind()))?;
    Ok((q, r))
}

/// Parses `"left: <s>\nright: <t>\ngcd: <g>"` from a CLI case expectation.
fn parse_gcdex_expected(text: &str, c: &mut Context) -> Result<(Term, Term, Term), String> {
    let rest = text
        .strip_prefix("left: ")
        .ok_or_else(|| "the expected gcdex lacks `left: `".to_owned())?;
    let (s_str, rest) = rest
        .split_once("\nright: ")
        .ok_or_else(|| "the expected gcdex lacks `\\nright: `".to_owned())?;
    let (t_str, g_str) = rest
        .split_once("\ngcd: ")
        .ok_or_else(|| "the expected gcdex lacks `\\ngcd: `".to_owned())?;
    let s = parse(s_str, c).map_err(|e| format!("expected left fails to parse: {:?}", e.kind()))?;
    let t =
        parse(t_str, c).map_err(|e| format!("expected right fails to parse: {:?}", e.kind()))?;
    let g = parse(g_str, c).map_err(|e| format!("expected gcd fails to parse: {:?}", e.kind()))?;
    Ok((s, t, g))
}

/// Parsed square-free decomposition: leading coefficient and `(factor, multiplicity)` list.
type ParsedSquarefree = (Rational, Vec<(Polynomial<Rationals>, u64)>);

/// Parses a `squarefree` expectation string into `(leading, Vec<(factor, multiplicity)>)`.
fn parse_squarefree_expected(
    text: &str,
    variable: &str,
    c: &mut Context,
) -> Result<ParsedSquarefree, String> {
    let ring = PolynomialRing::new(Rationals, variable, c)
        .map_err(|e| format!("variable fails: {:?}", e.kind()))?;
    let mut parts = Vec::new();
    let mut depth = 0_usize;
    let mut start = 0_usize;
    for (idx, ch) in text.char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => {
                if depth == 0 {
                    return Err("unbalanced `)` in expected squarefree".to_owned());
                }
                depth -= 1;
            }
            '*' if depth == 0 => {
                if start == idx {
                    return Err("empty factor in expected squarefree".to_owned());
                }
                parts.push(&text[start..idx]);
                start = idx + 1;
            }
            _ => {}
        }
    }
    if depth != 0 {
        return Err("unclosed `(` in expected squarefree".to_owned());
    }
    if start >= text.len() {
        return Err("trailing `*` or empty expected squarefree".to_owned());
    }
    parts.push(&text[start..]);

    let parse_factor =
        |seg: &str, c: &mut Context| -> Result<(Polynomial<Rationals>, u64), String> {
            let inner = seg
                .strip_prefix('(')
                .ok_or_else(|| format!("expected factor `(` in {seg:?}"))?;
            let mut d = 1_usize;
            let mut close = None;
            for (idx, ch) in inner.char_indices() {
                match ch {
                    '(' => d += 1,
                    ')' => {
                        d -= 1;
                        if d == 0 {
                            close = Some(idx);
                            break;
                        }
                    }
                    _ => {}
                }
            }
            let close = close.ok_or_else(|| format!("unclosed factor in {seg:?}"))?;
            let poly_str = &inner[..close];
            let tail = &inner[close + 1..];
            let mult = if tail.is_empty() {
                1
            } else if let Some(exp) = tail.strip_prefix('^') {
                let m = exp
                    .parse::<u64>()
                    .map_err(|_| format!("invalid multiplicity in {seg:?}"))?;
                if m == 0 {
                    return Err(format!("zero multiplicity in {seg:?}"));
                }
                m
            } else {
                return Err(format!("unexpected trailing text in {seg:?}"));
            };
            let term =
                parse(poly_str, c).map_err(|e| format!("factor fails to parse: {:?}", e.kind()))?;
            let poly = ring
                .expand(&term, c)
                .map_err(|e| format!("factor is not polynomial: {:?}", e.kind()))?;
            Ok((poly, mult))
        };

    if parts.len() == 1 {
        if text.starts_with('(') {
            let (factor, mult) = parse_factor(text, c)?;
            return Ok((Rational::from(1_i64), vec![(factor, mult)]));
        }
        let term = parse(text, c)
            .map_err(|e| format!("expected squarefree fails to parse: {:?}", e.kind()))?;
        if let Some(num) = term.as_number() {
            return Ok((num.clone(), Vec::new()));
        }
        let poly = ring
            .expand(&term, c)
            .map_err(|e| format!("expected squarefree is not polynomial: {:?}", e.kind()))?;
        return Ok((Rational::from(1_i64), vec![(poly, 1)]));
    }

    let first_is_factor = parts[0].starts_with('(');
    let any_factor_syntax = first_is_factor || parts[1..].iter().any(|seg| seg.starts_with('('));
    if !any_factor_syntax {
        let term = parse(text, c)
            .map_err(|e| format!("expected squarefree fails to parse: {:?}", e.kind()))?;
        let poly = ring
            .expand(&term, c)
            .map_err(|e| format!("expected squarefree is not polynomial: {:?}", e.kind()))?;
        return Ok((Rational::from(1_i64), vec![(poly, 1)]));
    }

    let (leading, factor_parts) = if first_is_factor {
        (Rational::from(1_i64), &parts[..])
    } else {
        let lead_term =
            parse(parts[0], c).map_err(|e| format!("leading fails to parse: {:?}", e.kind()))?;
        let lead = lead_term
            .as_number()
            .ok_or_else(|| "expected leading rational".to_owned())?
            .clone();
        (lead, &parts[1..])
    };
    let mut factors = Vec::with_capacity(factor_parts.len());
    for seg in factor_parts {
        factors.push(parse_factor(seg, c)?);
    }
    Ok((leading, factors))
}

/// Parsed multi-line `apart` expectation: polynomial part, proper terms
/// `(numerator, denominator_base, power)`, and monic domain conditions.
type ParsedPartialFractionsExpected = (
    Polynomial<Rationals>,
    Vec<(Polynomial<Rationals>, Polynomial<Rationals>, u64)>,
    Vec<Polynomial<Rationals>>,
);

/// Finds the byte index in `s` of the `)` closing a leading `(` already stripped.
fn matching_close_paren(s: &str) -> Option<usize> {
    let mut depth = 1_usize;
    for (idx, ch) in s.char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    return Some(idx);
                }
            }
            _ => {}
        }
    }
    None
}

/// Parses a multi-line `apart` CLI expectation:
/// ```text
/// polynomial: <q>
/// terms:
///   (<num>)/(<base>)^<exp>
/// domain: <p> != 0
/// ```
fn parse_partial_fractions_expected(
    text: &str,
    variable: &str,
    c: &mut Context,
) -> Result<ParsedPartialFractionsExpected, String> {
    let ring = PolynomialRing::new(Rationals, variable, c)
        .map_err(|e| format!("variable fails: {:?}", e.kind()))?;
    let mut lines = text.lines();
    let poly_line = lines
        .next()
        .ok_or_else(|| "expected apart output is empty".to_owned())?;
    let poly_str = poly_line
        .strip_prefix("polynomial: ")
        .ok_or_else(|| "expected apart lacks `polynomial: `".to_owned())?;
    let poly_term = parse(poly_str, c)
        .map_err(|e| format!("expected polynomial fails to parse: {:?}", e.kind()))?;
    let poly = ring
        .expand(&poly_term, c)
        .map_err(|e| format!("expected polynomial is not polynomial: {:?}", e.kind()))?;

    let terms_header = lines
        .next()
        .ok_or_else(|| "expected apart lacks `terms:` line".to_owned())?;
    let mut terms = Vec::new();
    let mut domain_line: Option<&str> = None;
    if terms_header == "terms: none" {
        domain_line = lines.next();
    } else if terms_header == "terms:" {
        for line in lines.by_ref() {
            if let Some(item) = line.strip_prefix("  ") {
                let after_num = item
                    .strip_prefix('(')
                    .ok_or_else(|| "expected apart term lacks `(`".to_owned())?;
                let num_close = matching_close_paren(after_num)
                    .ok_or_else(|| "unclosed numerator paren in apart term".to_owned())?;
                let num_str = &after_num[..num_close];
                let after_den = after_num[num_close + 1..]
                    .strip_prefix("/(")
                    .ok_or_else(|| "expected apart term lacks `/(`".to_owned())?;
                let den_close = matching_close_paren(after_den)
                    .ok_or_else(|| "unclosed denominator paren in apart term".to_owned())?;
                let base_str = &after_den[..den_close];
                let exp_str = after_den[den_close + 1..]
                    .strip_prefix('^')
                    .ok_or_else(|| "expected apart term lacks `^`".to_owned())?;
                let exp: u64 = exp_str
                    .parse()
                    .map_err(|_| "invalid apart term power".to_owned())?;
                if exp == 0 {
                    return Err("zero apart term power".to_owned());
                }
                let num_t = parse(num_str, c)
                    .map_err(|e| format!("apart numerator fails to parse: {:?}", e.kind()))?;
                let num_p = ring
                    .expand(&num_t, c)
                    .map_err(|e| format!("apart numerator not polynomial: {:?}", e.kind()))?;
                let base_t = parse(base_str, c)
                    .map_err(|e| format!("apart base fails to parse: {:?}", e.kind()))?;
                let base_p = ring
                    .expand(&base_t, c)
                    .map_err(|e| format!("apart base not polynomial: {:?}", e.kind()))?;
                terms.push((num_p, base_p, exp));
            } else {
                domain_line = Some(line);
                break;
            }
        }
    } else {
        return Err("expected apart lacks `terms:` header".to_owned());
    }

    if lines.next().is_some() {
        return Err("unexpected trailing line in expected apart output".to_owned());
    }

    let mut conditions = Vec::new();
    if let Some(dline) = domain_line {
        let rest = dline
            .strip_prefix("domain: ")
            .ok_or_else(|| "expected apart trailing line lacks `domain: `".to_owned())?;
        for part in rest.split(", ") {
            let lhs = part
                .strip_suffix(" != 0")
                .ok_or_else(|| "expected apart domain clause lacks ` != 0`".to_owned())?;
            let term = parse(lhs, c)
                .map_err(|e| format!("apart domain poly fails to parse: {:?}", e.kind()))?;
            let poly = ring
                .expand(&term, c)
                .map_err(|e| format!("apart domain poly not polynomial: {:?}", e.kind()))?;
            if poly.degree().is_some_and(|d| d >= 1) {
                let monic = ring
                    .monic(&poly, c)
                    .map_err(|e| format!("apart domain monic failed: {:?}", e.kind()))?;
                conditions.push(monic);
            }
        }
    }

    Ok((poly, terms, conditions))
}

/// Parses `"<expr>; domain: all"` or
/// `"<expr>; domain: (<p1>) != 0 and (<p2>) != 0"` into a canonical
/// [`RationalFunction`] and its canonical list of monic domain polynomials.
fn parse_rational_function_expected(
    text: &str,
    variable: &str,
    c: &mut Context,
) -> Result<(RationalFunction, Vec<Polynomial<Rationals>>), String> {
    let (expr_str, domain_str) = text
        .split_once("; domain: ")
        .ok_or_else(|| format!("expected rational function lacks `; domain: `: {text:?}"))?;
    let ring = PolynomialRing::new(Rationals, variable, c)
        .map_err(|e| format!("variable fails: {:?}", e.kind()))?;
    let expr_term = parse(expr_str, c).map_err(|e| {
        format!(
            "expected rational expression fails to parse: {:?}",
            e.kind()
        )
    })?;
    let exp_rf = RationalFunction::from_term(&ring, &expr_term, c).map_err(|e| {
        format!(
            "expected rational expression fails to build: {:?}",
            e.kind()
        )
    })?;
    let mut raw_conds = Vec::new();
    if domain_str != "all" {
        for part in domain_str.split(" and ") {
            let lhs = part
                .strip_suffix(" != 0")
                .ok_or_else(|| format!("expected domain clause lacks ` != 0`: {part:?}"))?;
            let term = parse(lhs, c)
                .map_err(|e| format!("expected domain poly fails to parse: {:?}", e.kind()))?;
            let poly = ring
                .expand(&term, c)
                .map_err(|e| format!("expected domain poly not polynomial: {:?}", e.kind()))?;
            raw_conds.push(poly);
        }
    }
    let zero = ring
        .zero(c)
        .map_err(|e| format!("zero polynomial failed: {:?}", e.kind()))?;
    let one = ring
        .one(c)
        .map_err(|e| format!("one polynomial failed: {:?}", e.kind()))?;
    let canonical_conds = RationalFunction::from_polynomials(&ring, &zero, &one, &raw_conds, c)
        .map_err(|e| format!("expected domain normalization failed: {:?}", e.kind()))?;
    Ok((exp_rf, canonical_conds.conditions().to_vec()))
}

/// Parses a canonical non-negative decimal `usize` without signs or leading zeros.
fn parse_canonical_usize(s: &str, label: &str) -> Result<usize, String> {
    if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) || (s.len() > 1 && s.starts_with('0'))
    {
        return Err(format!("invalid {label} {s:?}"));
    }
    s.parse::<usize>()
        .map_err(|_| format!("invalid {label} {s:?}"))
}

/// Parses `"distinct: <N>\nwith multiplicity: <M>"` from a CLI case expectation.
fn parse_root_count_expected(text: &str) -> Result<(usize, usize), String> {
    let rest = text
        .strip_prefix("distinct: ")
        .ok_or_else(|| "the expected root-count lacks `distinct: `".to_owned())?;
    let (d_str, m_str) = rest
        .split_once("\nwith multiplicity: ")
        .ok_or_else(|| "the expected root-count lacks `\\nwith multiplicity: `".to_owned())?;
    let distinct = parse_canonical_usize(d_str, "distinct count")?;
    let with_multiplicity = parse_canonical_usize(m_str, "multiplicity count")?;
    Ok((distinct, with_multiplicity))
}

/// Structural equality of two canonical multivariate polynomials in the same ring.
fn mpoly_structurally_equal(
    left: &MultivariatePolynomial<Rationals>,
    right: &MultivariatePolynomial<Rationals>,
) -> bool {
    left.monomials() == right.monomials() && left.coefficients() == right.coefficients()
}

/// Parses `"Q[<v1>,<v2>]; order: <order>"` into `(variables, MonomialOrder)`.
fn parse_multivariate_ring_expected(text: &str) -> Result<(Vec<String>, MonomialOrder), String> {
    let rest = text
        .strip_prefix("Q[")
        .ok_or_else(|| format!("expected multivariate ring lacks `Q[`: {text:?}"))?;
    let (vars_str, order_str) = rest
        .split_once("]; order: ")
        .ok_or_else(|| format!("expected multivariate ring lacks `]; order: `: {text:?}"))?;
    let vars = if vars_str.is_empty() {
        Vec::new()
    } else {
        vars_str
            .split(',')
            .map(|v| {
                let name = v.trim();
                if !is_name(name) {
                    return Err(format!("invalid ring variable {name:?}"));
                }
                Ok(name.to_owned())
            })
            .collect::<Result<Vec<_>, _>>()?
    };
    let order = match order_str {
        "lex" => MonomialOrder::Lex,
        "grlex" => MonomialOrder::GradedLex,
        "grevlex" => MonomialOrder::GradedReverseLex,
        other => return Err(format!("unknown expected monomial order {other:?}")),
    };
    Ok((vars, order))
}

/// Parsed multivariate division expectation: quotients and remainder in a ring.
type ParsedMultivariateDivision = (
    Vec<MultivariatePolynomial<Rationals>>,
    MultivariatePolynomial<Rationals>,
);

/// Parses `"quotients: [<q_1>; <q_2>]\nremainder: <r>"` (or single-line `"; remainder: "`)
/// into structural multivariate polynomials in `ring`.
fn parse_multivariate_division_expected(
    text: &str,
    ring: &MultivariateRing<Rationals>,
    c: &mut Context,
) -> Result<ParsedMultivariateDivision, String> {
    let rest = text
        .strip_prefix("quotients: [")
        .ok_or_else(|| format!("expected mdiv lacks `quotients: [`: {text:?}"))?;
    let (quots_str, rem_str) = rest
        .split_once("]\nremainder: ")
        .or_else(|| rest.split_once("]; remainder: "))
        .ok_or_else(|| format!("expected mdiv lacks remainder delimiter: {text:?}"))?;
    let mut quotients = Vec::new();
    if !quots_str.is_empty() {
        for piece in quots_str.split("; ") {
            let term = parse(piece, c)
                .map_err(|e| format!("expected mdiv quotient fails to parse: {:?}", e.kind()))?;
            let poly = ring
                .expand(&term, c)
                .map_err(|e| format!("expected mdiv quotient fails to expand: {:?}", e.kind()))?;
            quotients.push(poly);
        }
    }
    let rem_term = parse(rem_str, c)
        .map_err(|e| format!("expected mdiv remainder fails to parse: {:?}", e.kind()))?;
    let remainder = ring
        .expand(&rem_term, c)
        .map_err(|e| format!("expected mdiv remainder fails to expand: {:?}", e.kind()))?;
    Ok((quotients, remainder))
}

/// Parsed multivariate factorization expectation: ring, leading coefficient, and
/// `(factor, multiplicity)` pairs.
type ParsedMultivariateFactorization = (
    MultivariateRing<Rationals>,
    Rational,
    Vec<(MultivariatePolynomial<Rationals>, u64)>,
);

/// Parses a single `(<poly>)^<mult>` multivariate factor entry into `(poly, mult)`.
fn parse_multivariate_factor_item(
    item: &str,
    ring: &MultivariateRing<Rationals>,
    c: &mut Context,
) -> Result<(MultivariatePolynomial<Rationals>, u64), String> {
    let inner = item
        .strip_prefix('(')
        .ok_or_else(|| format!("expected multivariate factor lacks `(`: {item:?}"))?;
    let close = matching_close_paren(inner)
        .ok_or_else(|| format!("unclosed multivariate factor paren in {item:?}"))?;
    let poly_str = &inner[..close];
    let mult_str = inner[close + 1..]
        .strip_prefix('^')
        .ok_or_else(|| format!("expected multivariate factor lacks `^`: {item:?}"))?;
    let mult: u64 = mult_str
        .parse()
        .map_err(|_| format!("invalid multivariate factor multiplicity {mult_str:?}"))?;
    if mult == 0 {
        return Err(format!("zero multiplicity in {item:?}"));
    }
    let term = parse(poly_str, c).map_err(|e| {
        format!(
            "expected multivariate factor fails to parse: {:?}",
            e.kind()
        )
    })?;
    let poly = ring.expand(&term, c).map_err(|e| {
        format!(
            "expected multivariate factor fails to expand: {:?}",
            e.kind()
        )
    })?;
    Ok((poly, mult))
}

/// Parses a multi-line or single-line `mfactor` expectation into its ring,
/// leading rational coefficient, and canonical factor list.
fn parse_multivariate_factorization_expected(
    text: &str,
    c: &mut Context,
) -> Result<ParsedMultivariateFactorization, String> {
    let rest = text
        .strip_prefix("ring: ")
        .ok_or_else(|| format!("expected mfactor lacks `ring: `: {text:?}"))?;
    let (ring_str, after_ring, multiline) =
        if let Some((r, tail)) = rest.split_once("\ncoefficient: ") {
            (r, tail, true)
        } else if let Some((r, tail)) = rest.split_once("; coefficient: ") {
            (r, tail, false)
        } else {
            return Err(format!(
                "expected mfactor lacks coefficient separator: {text:?}"
            ));
        };
    let (vars, order) = parse_multivariate_ring_expected(ring_str)?;
    let var_refs: Vec<&str> = vars.iter().map(String::as_str).collect();
    let ring = MultivariateRing::new(Rationals, &var_refs, order, c)
        .map_err(|e| format!("expected mfactor ring failed: {:?}", e.kind()))?;
    let (coeff_str, factors_part) = if multiline {
        after_ring
            .split_once("\nfactors:")
            .ok_or_else(|| format!("expected mfactor lacks `\\nfactors:`: {text:?}"))?
    } else {
        after_ring
            .split_once("; factors: ")
            .ok_or_else(|| format!("expected mfactor lacks `; factors: `: {text:?}"))?
    };
    let leading = parse_rational_expected(coeff_str, c)?;
    let mut factors = Vec::new();
    let trimmed = factors_part.trim();
    if trimmed == "none" || trimmed.is_empty() {
        return Ok((ring, leading, factors));
    }
    if multiline {
        for line in factors_part.lines() {
            let item = line.trim();
            if item.is_empty() {
                continue;
            }
            factors.push(parse_multivariate_factor_item(item, &ring, c)?);
        }
    } else {
        for item in factors_part.split(", ") {
            factors.push(parse_multivariate_factor_item(item, &ring, c)?);
        }
    }
    Ok((ring, leading, factors))
}

enum ExpectedRootEntry {
    Rational(Rational, u64),
    Irrational(Polynomial<Rationals>, Rational, Rational, u64),
}

fn parse_rational_expected(text: &str, c: &mut Context) -> Result<Rational, String> {
    let term =
        parse(text, c).map_err(|e| format!("rational {text:?} fails to parse: {:?}", e.kind()))?;
    term.as_number()
        .cloned()
        .ok_or_else(|| format!("expected rational number, got {text:?}"))
}

struct FrozenApproxConverged {
    bits: u32,
    real_lower: Rational,
    real_upper: Rational,
    imag_lower: Rational,
    imag_upper: Rational,
}

enum FrozenApproxExpected {
    Converged(Box<FrozenApproxConverged>),
    State(MathState),
}

fn parse_bracket_pair(text: &str, c: &mut Context) -> Result<(Rational, Rational), String> {
    let inner = text
        .strip_prefix('[')
        .and_then(|s| s.strip_suffix(']'))
        .ok_or_else(|| format!("expected bracketed interval `[lo, hi]`, got {text:?}"))?;
    let (lo_s, hi_s) = inner
        .split_once(", ")
        .ok_or_else(|| format!("expected `, ` in interval {text:?}"))?;
    Ok((
        parse_rational_expected(lo_s.trim(), c)?,
        parse_rational_expected(hi_s.trim(), c)?,
    ))
}

fn parse_frozen_approx_expected(
    text: &str,
    c: &mut Context,
) -> Result<FrozenApproxExpected, String> {
    let parts: Vec<&str> = text.split("; ").collect();
    let Some(status) = parts.first().and_then(|p| p.strip_prefix("status: ")) else {
        return Err(format!(
            "missing `status: ` prefix in approx answer {text:?}"
        ));
    };
    match status {
        "indeterminate_domain" => return Ok(FrozenApproxExpected::State(MathState::Undecided)),
        "insufficient_precision" => {
            return Ok(FrozenApproxExpected::State(MathState::NotConverged));
        }
        "iteration_limit" => return Ok(FrozenApproxExpected::State(MathState::IterationLimit)),
        "no_bracket" => return Ok(FrozenApproxExpected::State(MathState::NotApplicable)),
        "converged" => {}
        other => return Err(format!("unknown frozen approx status `{other}`")),
    }
    let mut bits = None;
    let mut real_bounds = None;
    let mut imag_bounds = None;
    for part in &parts[1..] {
        if let Some(b) = part.strip_prefix("bits: ") {
            bits = Some(
                b.parse::<u32>()
                    .map_err(|_| format!("invalid frozen approx bits `{b}`"))?,
            );
        } else if let Some(rest) = part.strip_prefix("enclosure: (real: ") {
            real_bounds = Some(parse_bracket_pair(rest, c)?);
        } else if let Some(rest) = part.strip_prefix("imaginary: ") {
            let trimmed = rest
                .strip_suffix(')')
                .ok_or_else(|| format!("expected closing `)` in imaginary enclosure `{rest}`"))?;
            imag_bounds = Some(parse_bracket_pair(trimmed, c)?);
        }
    }
    let bits = bits.ok_or_else(|| format!("missing `bits:` in approx answer {text:?}"))?;
    let (real_lower, real_upper) =
        real_bounds.ok_or_else(|| format!("missing real enclosure in approx answer {text:?}"))?;
    let (imag_lower, imag_upper) =
        imag_bounds.ok_or_else(|| format!("missing imag enclosure in approx answer {text:?}"))?;
    Ok(FrozenApproxExpected::Converged(Box::new(
        FrozenApproxConverged {
            bits,
            real_lower,
            real_upper,
            imag_lower,
            imag_upper,
        },
    )))
}

fn intervals_intersect(
    a_lo: &Rational,
    a_hi: &Rational,
    b_lo: &Rational,
    b_hi: &Rational,
    c: &mut Context,
) -> Result<bool, String> {
    let a_le_b = a_lo
        .compare(b_hi, c)
        .map_err(|e| format!("interval compare failed: {:?}", e.kind()))?
        != Ordering::Greater;
    let b_le_a = b_lo
        .compare(a_hi, c)
        .map_err(|e| format!("interval compare failed: {:?}", e.kind()))?
        != Ordering::Greater;
    Ok(a_le_b && b_le_a)
}

fn verify_approx_enclosure_answer(
    guarantee: Guarantee,
    bits: u32,
    method: NumericMethod,
    got_real: (&Rational, &Rational),
    got_imag: (&Rational, &Rational),
    expected_text: &str,
    c: &mut Context,
) -> Result<(), String> {
    let FrozenApproxExpected::Converged(exp) = parse_frozen_approx_expected(expected_text, c)?
    else {
        return Err("expected non-converged state, observed converged ball".to_owned());
    };
    let FrozenApproxConverged {
        bits: exp_bits,
        real_lower,
        real_upper,
        imag_lower,
        imag_upper,
    } = *exp;
    if guarantee != Guarantee::Certified {
        return Err(format!("expected Certified guarantee, got {guarantee:?}"));
    }
    if bits != exp_bits {
        return Err(format!("expected {exp_bits} bits, got {bits}"));
    }
    if method != NumericMethod::Evaluation {
        return Err(format!("expected Evaluation method, got {method:?}"));
    }
    if !intervals_intersect(got_real.0, got_real.1, &real_lower, &real_upper, c)? {
        return Err(format!(
            "real enclosures are disjoint: got [{}, {}], expected [{}, {}]",
            got_real.0, got_real.1, real_lower, real_upper
        ));
    }
    if !intervals_intersect(got_imag.0, got_imag.1, &imag_lower, &imag_upper, c)? {
        return Err(format!(
            "imaginary enclosures are disjoint: got [{}, {}], expected [{}, {}]",
            got_imag.0, got_imag.1, imag_lower, imag_upper
        ));
    }
    Ok(())
}

/// Parses multi-line `roots`/`refine` CLI expectations (`"[]"` or newline-separated entries).
fn parse_roots_expected(
    text: &str,
    variable: &str,
    c: &mut Context,
) -> Result<Vec<ExpectedRootEntry>, String> {
    if text == "[]" {
        return Ok(Vec::new());
    }
    let ring = PolynomialRing::new(Rationals, variable, c)
        .map_err(|e| format!("variable fails: {:?}", e.kind()))?;
    let mut entries = Vec::new();
    for line in text.lines() {
        let (value_part, mult_str) = line
            .split_once("; multiplicity: ")
            .ok_or_else(|| format!("root line lacks `; multiplicity: `: {line:?}"))?;
        let mult = mult_str
            .parse::<u64>()
            .map_err(|_| format!("invalid multiplicity {mult_str:?}"))?;
        if mult == 0 {
            return Err(format!("zero multiplicity in {line:?}"));
        }
        if let Some(inner) = value_part.strip_prefix("root(") {
            let inner = inner
                .strip_suffix(')')
                .ok_or_else(|| format!("missing closing `)` in {value_part:?}"))?;
            let (poly_str, interval_str) = inner
                .rsplit_once(", (")
                .ok_or_else(|| format!("missing `, (` interval in {value_part:?}"))?;
            let interval_inner = interval_str
                .strip_suffix(')')
                .ok_or_else(|| format!("missing interval `)` in {value_part:?}"))?;
            let (lower_str, upper_str) = interval_inner
                .split_once(", ")
                .ok_or_else(|| format!("missing `, ` in interval {interval_inner:?}"))?;
            let poly_term = parse(poly_str, c)
                .map_err(|e| format!("defining polynomial fails to parse: {:?}", e.kind()))?;
            let poly = ring
                .expand(&poly_term, c)
                .map_err(|e| format!("defining polynomial is not polynomial: {:?}", e.kind()))?;
            let lower = parse_rational_expected(lower_str, c)?;
            let upper = parse_rational_expected(upper_str, c)?;
            entries.push(ExpectedRootEntry::Irrational(poly, lower, upper, mult));
        } else {
            let r = parse_rational_expected(value_part, c)?;
            entries.push(ExpectedRootEntry::Rational(r, mult));
        }
    }
    Ok(entries)
}

/// Verifies `roots` against parsed multi-line CLI expectations, checking counts,
/// multiplicities, monic squarefree defining polynomials, exact bracketing containment,
/// mathematical root equivalence, and optional refinement width bound.
fn verify_roots_answer(
    roots: &RealRoots,
    expected_text: &str,
    refine_width: Option<&str>,
    c: &mut Context,
) -> Result<(), String> {
    let expected = parse_roots_expected(expected_text, roots.variable(), c)?;
    if expected.len() != roots.roots().len() {
        return Err(format!(
            "expected {} distinct roots, found {}",
            expected.len(),
            roots.roots().len()
        ));
    }
    let width_bound = match refine_width {
        Some(width_str) => Some(parse_rational_expected(width_str, c)?),
        None => None,
    };
    let ring = PolynomialRing::new(Rationals, roots.variable(), c)
        .map_err(|e| format!("variable fails: {:?}", e.kind()))?;
    for (exp, found) in expected.iter().zip(roots.roots()) {
        let (found_l, found_u) = found.interval();
        if let Some(max_w) = &width_bound {
            let width = found_u
                .subtract(found_l, c)
                .map_err(|e| format!("width subtract failed: {:?}", e.kind()))?;
            if width
                .compare(max_w, c)
                .map_err(|e| format!("width compare failed: {:?}", e.kind()))?
                == std::cmp::Ordering::Greater
            {
                return Err(format!("refined width {width:?} exceeds {max_w:?}"));
            }
        }
        match exp {
            ExpectedRootEntry::Rational(exp_r, exp_mult) => {
                if found.multiplicity() != *exp_mult || found.rational() != Some(exp_r) {
                    return Err("rational root or multiplicity mismatch".to_owned());
                }
            }
            ExpectedRootEntry::Irrational(exp_poly, exp_l, exp_u, exp_mult) => {
                if found.multiplicity() != *exp_mult {
                    return Err("irrational root multiplicity mismatch".to_owned());
                }
                let Some(found_poly) = found.defining_polynomial() else {
                    return Err("expected irrational root, found rational".to_owned());
                };
                if !found_poly.degree().is_some_and(|d| d >= 2)
                    || found_poly.coefficients().last() != Some(&Rational::from(1_i64))
                {
                    return Err("defining polynomial is not monic of degree >= 2".to_owned());
                }
                let sqf = yun_squarefree(&ring, found_poly, c)
                    .map_err(|e| format!("yun_squarefree failed: {:?}", e.kind()))?;
                if sqf.factors().len() != 1 || sqf.factors()[0].multiplicity() != 1 {
                    return Err("defining polynomial is not squarefree".to_owned());
                }
                if found_poly.degrees() != exp_poly.degrees()
                    || found_poly.coefficients() != exp_poly.coefficients()
                {
                    return Err("defining polynomial mismatch".to_owned());
                }
                if found_l
                    .compare(found_u, c)
                    .map_err(|e| format!("interval compare failed: {:?}", e.kind()))?
                    != std::cmp::Ordering::Less
                    || exp_l
                        .compare(exp_u, c)
                        .map_err(|e| format!("expected interval compare failed: {:?}", e.kind()))?
                        != std::cmp::Ordering::Less
                {
                    return Err("open interval is not ordered".to_owned());
                }
                let found_count = count_real_roots(found_poly, Some(found_l), Some(found_u), c)
                    .map_err(|e| format!("count_real_roots failed: {:?}", e.kind()))?;
                let left_at = count_real_roots(found_poly, Some(found_l), Some(found_l), c)
                    .map_err(|e| format!("count_real_roots failed: {:?}", e.kind()))?;
                let right_at = count_real_roots(found_poly, Some(found_u), Some(found_u), c)
                    .map_err(|e| format!("count_real_roots failed: {:?}", e.kind()))?;
                if found_count.distinct() != 1
                    || left_at.distinct() != 0
                    || right_at.distinct() != 0
                {
                    return Err("found interval does not strictly bracket unique root".to_owned());
                }
                let overlap_l = if found_l
                    .compare(exp_l, c)
                    .map_err(|e| format!("overlap compare failed: {:?}", e.kind()))?
                    == std::cmp::Ordering::Greater
                {
                    found_l
                } else {
                    exp_l
                };
                let overlap_u = if found_u
                    .compare(exp_u, c)
                    .map_err(|e| format!("overlap compare failed: {:?}", e.kind()))?
                    == std::cmp::Ordering::Less
                {
                    found_u
                } else {
                    exp_u
                };
                if overlap_l
                    .compare(overlap_u, c)
                    .map_err(|e| format!("overlap compare failed: {:?}", e.kind()))?
                    != std::cmp::Ordering::Less
                {
                    return Err("found interval does not overlap expected bracket".to_owned());
                }
                let overlap_count = count_real_roots(exp_poly, Some(overlap_l), Some(overlap_u), c)
                    .map_err(|e| format!("overlap count failed: {:?}", e.kind()))?;
                if overlap_count.distinct() != 1 {
                    return Err("overlap does not uniquely bracket expected root".to_owned());
                }
                let exp_isolated = isolate_real_roots(&ring, exp_poly, c)
                    .map_err(|e| format!("isolate_real_roots failed: {:?}", e.kind()))?;
                let exp_l_root = RealRoot::from_rational(exp_l, c)
                    .map_err(|e| format!("from_rational failed: {:?}", e.kind()))?;
                let exp_u_root = RealRoot::from_rational(exp_u, c)
                    .map_err(|e| format!("from_rational failed: {:?}", e.kind()))?;
                let mut matched = 0_usize;
                for candidate in exp_isolated.roots() {
                    let gt_l = candidate
                        .compare(&exp_l_root, c)
                        .map_err(|e| format!("compare failed: {:?}", e.kind()))?
                        == std::cmp::Ordering::Greater;
                    let lt_u = candidate
                        .compare(&exp_u_root, c)
                        .map_err(|e| format!("compare failed: {:?}", e.kind()))?
                        == std::cmp::Ordering::Less;
                    if gt_l && lt_u {
                        if found
                            .compare(candidate, c)
                            .map_err(|e| format!("root compare failed: {:?}", e.kind()))?
                            != std::cmp::Ordering::Equal
                        {
                            return Err("isolated root is not mathematically equal".to_owned());
                        }
                        matched += 1;
                    }
                }
                if matched != 1 {
                    return Err("expected bracket did not isolate a unique root".to_owned());
                }
            }
        }
    }
    Ok(())
}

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

/// Verifies an isolated `ComplexRoots` answer against the expected frozen
/// newline-separated `<expr>; multiplicity: <N>` lines (or `"[]"`).
fn verify_complex_roots_answer(
    roots: &ComplexRoots,
    expected_text: &str,
    context: &mut Context,
) -> Result<(), String> {
    let trimmed = expected_text.trim();
    if trimmed == "[]" || trimmed.is_empty() {
        return if roots.roots().is_empty() {
            Ok(())
        } else {
            Err(format!("expected empty roots, got {}", roots.roots().len()))
        };
    }
    let mut expected_entries: Vec<(ComplexAlgebraic, u64)> = Vec::new();
    for line in trimmed.lines() {
        let (expr_str, mult_str) = line
            .rsplit_once("; multiplicity: ")
            .ok_or_else(|| format!("malformed expected complex root line `{line}`"))?;
        let mult: u64 = mult_str
            .trim()
            .parse()
            .map_err(|_| format!("invalid multiplicity `{mult_str}`"))?;
        let rewritten = rewrite_frozen_algebraic_literals(expr_str.trim());
        let term = parse(&rewritten, context)
            .map_err(|e| format!("failed to parse complex root `{expr_str}`: {:?}", e.kind()))?;
        let val = evaluate_complex_term(&term, context).map_err(|e| {
            format!(
                "failed to evaluate complex root `{expr_str}`: {:?}",
                e.kind()
            )
        })?;
        expected_entries.push((val, mult));
    }
    if roots.roots().len() != expected_entries.len() {
        return Err(format!(
            "expected {} complex roots, got {}",
            expected_entries.len(),
            roots.roots().len()
        ));
    }
    for (found, (exp_val, exp_mult)) in roots.roots().iter().zip(&expected_entries) {
        if found.multiplicity() != *exp_mult {
            return Err(format!(
                "expected multiplicity {exp_mult}, got {}",
                found.multiplicity()
            ));
        }
        match found.value().equals(exp_val, context) {
            Ok(Evidence::Proved) => {}
            Ok(_) => return Err("complex root value mismatch".to_owned()),
            Err(e) => return Err(format!("complex root comparison failed: {:?}", e.kind())),
        }
    }
    Ok(())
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

/// The `(slice, compared, program, budget)` replay counts of the 22 enabled
/// slices.
const ENABLED_SLICE_REPLAY_COUNTS: [(&str, usize, usize, usize); 22] = [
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
];

#[test]
fn the_rows_of_the_enabled_slices_replay_without_a_difference() {
    let vectors = vectors();
    let mut enabled_slices = Vec::new();
    let mut differences = Vec::new();
    for slice in SLICES.iter().filter(|slice| enabled(slice)) {
        let replay = replay(&select(slice, vectors));
        enabled_slices.push((slice.name, replay.compared, replay.program, replay.budget));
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

// `PROGRAM_CASES` holds 34 rows of the enabled slices, each once. A case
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
    assert_eq!(differences, [8, 6, 4, 0]);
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
    assert_eq!(enabled_count, 22);
    assert_eq!(pending, ["terminal_session"]);
    assert_eq!(rows, [10, 0, 0]);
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
            for part in detail.split(", ") {
                if let Some(n) = part.strip_suffix(" compared") {
                    compared = parse_count(n);
                } else if let Some(n) = part.strip_suffix(" through the program") {
                    program = parse_count(n);
                } else if let Some(n) = part.strip_suffix(" under other budgets") {
                    budget = parse_count(n);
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
            assert_eq!(
                compared + program + budget,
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
