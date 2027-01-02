//! The replay of the recorded sessions of the earlier implementation: the two
//! terminal sessions of `vectors/`, the nine command-line cases that start a
//! session, and the sessions of ten more of its integration tests, whose input no
//! other test here has.
//!
//! The lines of a recording run in their order in one session, each as it was
//! typed or written in the syntax of kalyx, and a line of a later release gives
//! its place to an empty line, or to a placeholder where it bound a name. The
//! same lines run through the program and on a `Session` of the library, which
//! must give the same lines, diagnostics and status, byte for byte; then each
//! outcome of the library is compared with the recorded reply, a value with the
//! comparison of `tests/support/expected.rs` and an error by its kind.
//! [`KNOWN`] holds every difference that this finds: in the answer, the result
//! state, the kind of an error, what is committed, how a line is written or read,
//! the help, and the status of the session. The texts of errors and the last line
//! of a session are not compared: when a line had failed, the earlier session
//! wrote `session completed with errors` at its end, and kalyx does not.
//! `vectors/README.md` describes the recordings.

#![allow(
    clippy::unwrap_used,
    clippy::panic,
    clippy::expect_used,
    reason = "the helpers of the tests unwrap their results and panic on a malformed case, as the tests do"
)]

mod common;
#[allow(
    dead_code,
    reason = "`tests/slices.rs` of the package `kalyx` uses more of it"
)]
#[path = "../../tests/support/expected.rs"]
mod expected;
#[allow(
    dead_code,
    reason = "`tests/vectors.rs` of the package `kalyx` checks all six files"
)]
#[path = "../../tests/full_vectors/mod.rs"]
mod full_vectors;

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::process::Command;

use Reply::Says;
use common::{Library, Ran, Running, calculation, line_of, plain, request};
use expected::{compare_outcome, wide};
use full_vectors::{
    CLI_CASES, File, INTEGRATION_TESTS, TERMINAL_COLLECTIONS, TERMINAL_SESSION, decode, lines,
};
use kalyx::command::{Answer, OperationMeta, operations};
use kalyx::context::MonotonicClock;
use kalyx::syntax::parse_scope;
use kalyx::{Context, LimitField, Outcome, Request, Settled, execute};
use kalyx_repl::Program;
use kalyx_repl::line::{Changes, Line, read};
use kalyx_repl::options::Startup;
use kalyx_repl::signal::Interrupt;

/// The program built from this package.
const PROGRAM: &str = env!("CARGO_BIN_EXE_kalyx-repl");

// ---------------------------------------------------------------------------
// The lines of the terminal sessions

/// What becomes of each line of a terminal session that this release answers,
/// by its number. Every other line of the file needs an operation or a value of a
/// later release.
struct Recording {
    file: &'static File,
    /// The lines that run as they were typed.
    same: &'static [usize],
    /// The lines that kalyx writes in another way, with what runs for them. The
    /// variable and the other options come first; an operand has its role; a
    /// scope and a ring are written as operands, and a real set by its
    /// constructors; a call has its arguments in parentheses.
    written: &'static [(usize, &'static str)],
    /// The lines that belong to this release but read a value that only an
    /// operation of a later release gives.
    later: &'static [usize],
    /// The lines about the members of a value, which are put off to a later
    /// release, with those that read what they bound.
    deferred: &'static [usize],
    /// Lines that do not run, each before the line of its number: what was typed
    /// there, in the syntax of kalyx, which fails with this kind of error.
    refused: &'static [(usize, &'static str, &'static str)],
}

/// The long session.
static SESSION: Recording = Recording {
    file: &TERMINAL_SESSION,
    same: &[
        1, 18, 20, 21, 22, 31, 34, 36, 46, 49, 54, 60, 62, 65, 68, 71, 76, 77, 80, 81, 82, 85, 86,
        87, 88, 90, 91, 92, 94, 95, 107, 109, 113, 114, 124, 135, 137, 138, 140, 141, 142, 148,
        152, 154, 159, 165, 168, 175, 176, 204, 205, 217, 220, 221, 241, 242, 243, 267, 268, 279,
        283, 284, 285, 287, 292, 304, 310, 311, 330, 441, 443, 451, 453, 468, 470, 471,
    ],
    written: &[
        (35, "--var x let bez = gcdex x^2-1; right=x-1"),
        (37, "--var x resultant x^2-2; right=x-1"),
        (38, "--var t discriminant t^3-2"),
        (39, "--var x let pf = apart (x+1)/(x-1)"),
        (40, "--var x at pf; point=2"),
        (41, "--var x at pf; point=1"),
        (42, "--var x compose x^2; inner=x+1"),
        (47, "--var x let q = ineq 1/x > 0"),
        (48, "--var x let nq = rel-not q"),
        (50, "let s = interval Icc(-1, 1)"),
        (51, "let s = set-union s; right=Ioc(1, 2)"),
        (52, "contains s; point=2"),
        (53, "let flag = contains q; point=0"),
        (55, "--var x rel-and q; right=x <= 2"),
        (56, "--var x rel-or q; right=x < 0"),
        (57, "set-intersect s; right=q"),
        (58, "set-difference s; right=q"),
        (59, "let s = interval Icc(2, 1)"),
        (61, "--var x let q = ineq 1/(x-x) > 0"),
        (63, "set union()"),
        (64, "--var t ineq t^2 <= 0"),
        (66, "--var x let a = alg-root x^2-2; index=1"),
        (67, "let b = radical 3; degree=2"),
        (69, "--var x minpoly c"),
        (70, "alg-compare a; right=b"),
        (72, "--var x let exact = alg-at x^2+1; point=a"),
        (73, "let interval_s = interval Icc(0,root(x^2 - 2, 1))"),
        (74, "contains interval_s; point=a"),
        (75, "contains interval_s; point=b"),
        (78, "--var x alg-at 0/(x^2-2); point=a"),
        (79, "radical -8; degree=3"),
        (83, "--var x let roots_saved = roots (x-1)^2"),
        (84, "--var x let selected = alg-root roots_saved; index=0"),
        (89, "--var x complex-minpoly z"),
        (93, "--var x complex-at x^2+1; point=i"),
        (96, "--var x let cr = complex-roots (x^2+1)^2"),
        (97, "--var x let u = complex-root cr; index=1"),
        (98, "principal-root -1; degree=2"),
        (99, "complex-equal u; right=i"),
        (100, "--var x let K = number-field x^2+1; embedding=i"),
        (101, "let e = field-element a^-1; field=K"),
        (102, "field-value e; field=K"),
        (106, "--var x let K = number-field x^2-1; embedding=1"),
        (108, "--work 0 let z = complex i"),
        (110, "--work invalid complex i"),
        (
            111,
            "--work 1000000 complex-equal rootn(3+4*i,2); right=2+i",
        ),
        (
            112,
            "--work 1000000 complex-equal croot(x^3-2,2)^3; right=2",
        ),
        (115, "let R = poly-ring variables=x,y; monomial_order=lex"),
        (
            116,
            "let p = mpoly (x+y)^2; variables=x,y; monomial_order=lex",
        ),
        (117, "--var x mdiff p; variables=x,y; monomial_order=lex"),
        (
            119,
            "mp-at p; variables=x,y; monomial_order=lex; value=1/2; value=-2/3",
        ),
        (
            120,
            "msubs x+2*y; variables=x,y; monomial_order=lex; binding=x=y; binding=y=x",
        ),
        (
            121,
            "let F = mfactor x^2-y^2; variables=x,y; monomial_order=lex",
        ),
        (122, "mpoly F; variables=x,y; monomial_order=lex"),
        (
            123,
            "let D = mdiv x*y^2; variables=x,y; monomial_order=lex; divisor=x*y-1; divisor=y^2-1",
        ),
        (
            125,
            "mgcd x^2-y^2; variables=x,y; monomial_order=lex; right=x+y",
        ),
        (134, "let R = poly-ring variables=x,x; monomial_order=lex"),
        (136, "let p = mpoly p; variables=x,y; monomial_order=grlex"),
        (
            139,
            "--work 0 let p = mpoly 1; variables=x,y; monomial_order=lex",
        ),
        (143, "mdiv x+y; variables=x,y; monomial_order=lex"),
        (144, "poly-ring variables=; monomial_order=lex"),
        (145, "let S = assumptions scope=x: real"),
        (146, "let f = fexpr sqrt(x^2); scope=S"),
        (147, "let S = assumptions scope=S; scope=x: positive"),
        (149, "f-refine f; scope=S"),
        (150, "ask x; property=positive"),
        (151, "let truth = f-ask exp(i); property=nonzero"),
        (153, "let S = assumptions scope=S; scope=x: zero"),
        (155, "--var x let d = f-diff sin(x^2); scope=x: real"),
        (156, "f-subs d; binding=x=0"),
        (157, "let hole = fexpr 0*(1/x)"),
        (158, "let hole = f-subs hole; binding=x=0"),
        (
            160,
            "f-subs piecewise(x == 0, 1, 1/x); binding=x=0; scope=x: real",
        ),
        (
            161,
            "f-subs piecewise(x > 0, log(x), 7); binding=x=-1; scope=x: real",
        ),
        (162, "let pair = fexpr x-y"),
        (163, "f-subs pair; binding=x=y; binding=y=x"),
        (164, "--var x let formal = f-diff abs(x)"),
        (166, "f-subs formal; binding=x=0"),
        (167, "--work 0 let f = fexpr sin(x)"),
        (169, "let mask = assumptions scope=x: complex&!real"),
        (170, "ask x; property=nonzero; scope=mask"),
        (171, "--var x f-diff sqrt(x^2); scope=x: integer"),
        (172, "--var x f-diff x^4; order=4; scope=x: real"),
        (173, "fexpr piecewise(true, 7, 1/0)"),
        (174, "f-subs sqrt(x^2); binding=x=-1; scope=x: positive"),
        (177, "let R = poly-ring variables=x,y; monomial_order=lex"),
        (199, "fexpr sin(2*pi*k+pi/2); scope=k: integer"),
        (200, "fexpr asin(1)+atan(-1)"),
        (201, "fexpr asin(2)"),
        (
            206,
            "let P = precision 8; rounding=nearest; abs_tolerance=1/64; rel_tolerance=0; initial_guard_bits=0; max_guard_bits=0; max_iterations=64",
        ),
        (207, "let B = ball 8; real_lower=1; real_upper=2"),
        (208, "let A = approx 1/8; precision=P; scope=-"),
        (209, "let U = approx B; precision=P; scope=-"),
        (214, "round -7/4; bits=2; rounding=nearest"),
        (215, "approx A+1; precision=P; scope=-"),
        (216, "--work 0 let A = approx pi; precision=P; scope=-"),
        (
            218,
            "let L = precision 32; rounding=nearest; abs_tolerance=1/10000000; rel_tolerance=0; initial_guard_bits=16; max_guard_bits=16; max_iterations=1",
        ),
        (219, "approx exp(1); precision=L; scope=-"),
        (226, "--var x let S = f-series sin(x)/x; center=0; order=5"),
        (227, "series-coeff S; power=2"),
        (228, "series-coeff S; power=5"),
        (286, "call f(2)"),
        (288, "call f(2)"),
        (289, "fn make(k) := { fn add(t) = k+t; add }"),
        (290, "let plus = call make(5)"),
        (291, "call plus(2)"),
        (
            293,
            "fn fac(n) := { if n == 0 then { 1 } else { let r = call fac(n-1); n*r } }",
        ),
        (294, "--work 2000000 call fac(5)"),
        (295, "--var x let D = divrem x^3+1; divisor=x+1"),
        (303, "--work 0 let a = call f(2)"),
        (305, "let S = set Iic(2)"),
    ],
    later: &[
        5, 8, 10, 11, 13, 26, 27, 28, 30, 45, 131, 180, 183, 185, 187, 194, 238, 248, 252, 266,
        301, 302, 314, 315, 316, 326, 327,
    ],
    deferred: &[296, 297, 298, 299, 306, 307, 308, 309],
    refused: &[(73, "let interval_s = interval Icc(0, a)", "UnknownSymbol")],
};

/// The session of collection values.
static COLLECTIONS: Recording = Recording {
    file: &TERMINAL_COLLECTIONS,
    same: &[1, 2, 5, 6, 12, 13, 18, 19, 21, 22, 23, 24, 35],
    written: &[
        (3, "col-elem L; position=1"),
        (4, "col-slice L; start=1; end=3"),
        (7, "col-elem s; position=2"),
        (8, "col-concat L; right=list(tuple(5), list())"),
        (9, "col-concat s; right=\"|;\""),
        (10, "col-equal L; right=list(5, 7, \"a\")"),
        (11, "col-equal list(5); right=tuple(5)"),
        (14, "col-equal list(p); right=list(q)"),
        (15, "col-elem L; position=3"),
        (16, "col-slice L; start=2; end=1"),
        (17, "col-concat L; right=tuple(1)"),
        (20, "--work 0 col-len \"x --work 1\""),
        (25, "let yes = col-contains map(\"x\":1); key=\"x\""),
    ],
    later: &[33, 34],
    deferred: &[],
    refused: &[],
};

impl Recording {
    /// How many lines run, read a value of a later release and are put off.
    fn counts(&self) -> [usize; 3] {
        let run = self.same.len() + self.written.len();
        [run, self.later.len(), self.deferred.len()]
    }

    /// The steps of the session with these `rows`.
    fn steps<'a>(&self, rows: &'a [(String, String)]) -> Vec<Step<'a>> {
        let step = |(at, (input, output)): (usize, &'a (String, String))| {
            let number = at + 1;
            let mut written = self.written.iter();
            let line = if let Some((_, line)) = written.find(|(of, _)| *of == number) {
                let (typed, run) = (read(input.as_bytes()), read(line.as_bytes()));
                assert_ne!(typed.ok(), run.ok(), "line {number} needs no other text");
                *line
            } else if self.same.contains(&number) {
                input
            } else {
                let line = bound_name(input, output).map_or_else(String::new, placeholder);
                return Step::new(input, line, Reply::Later);
            };
            let refused = self.refused.iter().find(|(of, ..)| *of == number);
            Step {
                refused: refused.map(|(_, line, kind)| (*line, *kind)),
                ..Step::new(input, line, Says(output))
            }
        };
        rows.iter().enumerate().map(step).collect()
    }
}

/// The line that gives `name` a value where the recording bound one that only a
/// later release can give, so that `:vars` and `:clear` find the same names.
fn placeholder(name: &str) -> String {
    format!("let {name} = \"later\"")
}

/// The name that `input` bound, as its reply `output` says.
fn bound_name<'a>(input: &'a str, output: &str) -> Option<&'a str> {
    let name = binding(input).0?;
    output.starts_with(&format!("{name} = ")).then_some(name)
}

/// The rows of the file of `recording`: the input and the reply of each line.
fn rows(recording: &Recording) -> Vec<(String, String)> {
    let table = lines(recording.file.bytes).unwrap();
    let text = |field: &str| decode(field).unwrap().unwrap_or_default();
    let row = |(at, fields): (usize, &Vec<&str>)| {
        assert_eq!(fields[0], format!("line_{at}"));
        (text(fields[1]), text(fields[2]))
    };
    table.iter().enumerate().skip(1).map(row).collect()
}

// ---------------------------------------------------------------------------
// The errors of the recordings

/// The kind in the earlier implementation of each error that a recording shows:
/// the message, up to a name or a sign in quotes, with the kind that it was
/// built with. The last one is a text of the earlier session itself, which has
/// no kind there; its library reported a name without a value as
/// `UnknownSymbol`.
const MESSAGES: [(&str, &str); 22] = [
    ("--work requires a nonnegative u64", "Syntax"),
    (
        "algebraic evaluation point is excluded by the source domain",
        "OutsideDomain",
    ),
    (
        "coefficient is beyond the proved remainder order",
        "UnsupportedValue",
    ),
    (
        "concatenation: type mismatch: list and tuple",
        "UnsupportedValue",
    ),
    ("contradictory assumptions for", "ContradictoryAssumptions"),
    ("division by zero", "DivisionByZero"),
    ("division by zero complex scalar", "DivisionByZero"),
    (
        "element access: position 3 is out of range for length 3",
        "UnsupportedValue",
    ),
    (
        "evaluation point is excluded by the source domain",
        "OutsideDomain",
    ),
    ("expected a number, symbol, sign, or", "Syntax"),
    (
        "function argument count does not match its parameters",
        "InvalidBinding",
    ),
    ("function expression is outside its domain", "OutsideDomain"),
    (
        "identically zero rational-function divisor",
        "DivisionByZero",
    ),
    ("invalid escape in a string literal", "Syntax"),
    ("lower endpoint exceeds upper endpoint", "InvalidInterval"),
    (
        "number field needs an irreducible polynomial of positive degree",
        "OutsideDomain",
    ),
    (
        "polynomial rings require matching variables and monomial order",
        "VariableMismatch",
    ),
    (
        "polynomial variables must be distinct valid identifiers",
        "Syntax",
    ),
    ("resource limit exceeded: work units", "ResourceLimit"),
    ("slice: start 2 is after end 1", "InvalidInterval"),
    (
        "typed objects are not scalar expressions",
        "UnsupportedValue",
    ),
    ("no binding named", "UnknownSymbol"),
];

/// The kind in kalyx of each kind of [`MESSAGES`], by the table of the
/// [errors contract](../../docs/components/errors/contract.md#kinds-of-the-earlier-implementation).
const KINDS: [(&str, &str); 10] = [
    ("ContradictoryAssumptions", "ContradictoryAssumptions"),
    ("DivisionByZero", "DivisionByZero"),
    ("InvalidBinding", "InvalidBinding"),
    ("InvalidInterval", "InvalidInterval"),
    ("OutsideDomain", "OutsideDomain"),
    ("ResourceLimit", "ResourceLimit"),
    ("Syntax", "Syntax"),
    ("UnknownSymbol", "UnknownSymbol"),
    ("UnsupportedValue", "Unsupported"),
    ("VariableMismatch", "VariableMismatch"),
];

/// The message of a recorded diagnostic `line N: MESSAGE` of the line `number`,
/// as [`MESSAGES`] writes it, or `None` for a reply that is none.
fn message(number: usize, reply: &str) -> Option<&str> {
    let text = reply.strip_prefix(&format!("line {number}: "))?;
    let text = text.trim_end_matches('\n');
    let text = text.split_once(" at bytes ").map_or(text, |(text, _)| text);
    Some(text.split_once(" '").map_or(text, |(text, _)| text))
}

/// The kind in kalyx of the recorded error `message`.
fn kind_of(message: &str) -> &'static str {
    fn find(table: &[(&str, &'static str)], key: &str) -> &'static str {
        let found = table.iter().find(|(from, _)| *from == key);
        found.unwrap_or_else(|| panic!("no kind of {key:?}")).1
    }
    find(&KINDS, find(&MESSAGES, message))
}

// ---------------------------------------------------------------------------
// The differences

/// In which way a row differs from what kalyx does now.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Way {
    /// The value, the state or the kind of the error is another.
    Value,
    /// The line binds or removes something and did not, or the reverse.
    Commit,
    /// The line has an option after the calculation, which kalyx reads as text.
    Options,
    /// The line asks for no request: a diagnostic and no result line.
    Unread,
    /// The line that was typed fails, and another one runs in its place.
    Refused,
    /// The session ends with another status.
    Status,
    /// The text of the help or of the usage is another.
    Help,
}

/// Why kalyx differs there.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Cause {
    /// Options stand only before the operation or the `let`.
    OptionsFirst,
    /// An option without a valid value is a usage error of the line.
    OptionValue,
    /// `fexpr`, and the parsing of the other commands, rewrites nothing under
    /// the assumptions of the scope; `f-refine` does.
    ScopeUnused,
    /// The condition that a value is not zero is written with `!=`.
    ConditionSign,
    /// A negative power that stays in the term adds no condition of its own.
    NoWitness,
    /// The text of a function is written from its tree.
    FunctionText,
    /// A call has its arguments in parentheses, also where it has none.
    CallSyntax,
    /// The end points of a set are evaluated while they are read, so a name of
    /// the session is unknown there.
    EndPoint,
    /// A power of a sum takes the content out and is not expanded.
    PowerOfSum,
    /// The rules of the periods take away rational multiples of pi alone.
    Period,
    /// A result state binds no name.
    StateUnbound,
    /// A line that asks for no request is a usage error, status 2, and the
    /// session ends with its highest status.
    UnreadLine,
    /// The help is written from the dispatch table.
    GeneratedHelp,
    /// `i` is the imaginary unit and cannot be bound.
    ReservedName,
    /// A removal of nothing commits.
    EmptyRemoval,
}

/// A difference: the file, the row, its way and its cause, and what kalyx gives
/// now: the line that it writes for the line of the recording, the first line of
/// a help, or the status.
type Known = (&'static str, &'static str, Way, Cause, &'static str);

const SESSION_FILE: &str = TERMINAL_SESSION.name;
const COLLECTIONS_FILE: &str = TERMINAL_COLLECTIONS.name;
const CASES_FILE: &str = CLI_CASES.name;
const TESTS_FILE: &str = INTEGRATION_TESTS.name;

/// Every difference in what is compared, each row in the order of its file. A row
/// with more than one has an entry for each.
static KNOWN: &[Known] = &[
    (
        SESSION_FILE,
        "line_38",
        Way::Options,
        Cause::OptionsFirst,
        "value\t0\t18\t0\t-108",
    ),
    (
        SESSION_FILE,
        "line_64",
        Way::Options,
        Cause::OptionsFirst,
        "answer\t0\t27\t0\trelation\tcompleteness=complete; solutions=Icc(0, 0); domain=reals()\t-\t-",
    ),
    (
        SESSION_FILE,
        "line_73",
        Way::Refused,
        Cause::EndPoint,
        "error\t0\t32\t0\tUnknownSymbol\t7..8\t-\t-\t-\t-\talgebraic expression contains an unbound symbol",
    ),
    (
        SESSION_FILE,
        "line_92",
        Way::Value,
        Cause::PowerOfSum,
        "value\t0\t38\t0\t4*(1/2 + i)^2",
    ),
    (
        SESSION_FILE,
        "line_108",
        Way::Options,
        Cause::OptionsFirst,
        "error\t0\t44\t0\tResourceLimit\t-\tField(max_work)\t-\t0\tRequired(1)\tresource limit exceeded: max_work",
    ),
    (
        SESSION_FILE,
        "line_110",
        Way::Options,
        Cause::OptionsFirst,
        "kalyx-repl: line 110: bytes 7..14: --work needs a whole number of 64 bits, in decimal digits only",
    ),
    (
        SESSION_FILE,
        "line_110",
        Way::Unread,
        Cause::OptionValue,
        "kalyx-repl: line 110: bytes 7..14: --work needs a whole number of 64 bits, in decimal digits only",
    ),
    (
        SESSION_FILE,
        "line_111",
        Way::Options,
        Cause::OptionsFirst,
        "answer\t0\t44\t0\tquery\ttrue; evidence: proved\t-\t-",
    ),
    (
        SESSION_FILE,
        "line_112",
        Way::Options,
        Cause::OptionsFirst,
        "answer\t0\t44\t0\tquery\ttrue; evidence: proved\t-\t-",
    ),
    (
        SESSION_FILE,
        "line_139",
        Way::Options,
        Cause::OptionsFirst,
        "error\t0\t52\t0\tResourceLimit\t-\tField(max_work)\t-\t0\tRequired(1)\tresource limit exceeded: max_work",
    ),
    (
        SESSION_FILE,
        "line_146",
        Way::Value,
        Cause::ScopeUnused,
        "committed\t0\t54\t0\t55\tfunction-value\tsqrt(x^2)\ttrue\tx: real",
    ),
    (
        SESSION_FILE,
        "line_148",
        Way::Value,
        Cause::ScopeUnused,
        "answer\t0\t56\t0\tfunction-value\tsqrt(x^2)\ttrue\tx: real",
    ),
    (
        SESSION_FILE,
        "line_157",
        Way::Value,
        Cause::ConditionSign,
        "committed\t0\t59\t0\t60\tfunction-value\t0\tx != 0\t-",
    ),
    (
        SESSION_FILE,
        "line_159",
        Way::Value,
        Cause::ConditionSign,
        "answer\t0\t60\t0\tfunction-value\t0\tx != 0\t-",
    ),
    (
        SESSION_FILE,
        "line_167",
        Way::Options,
        Cause::OptionsFirst,
        "error\t0\t62\t0\tResourceLimit\t-\tField(max_work)\t-\t0\tRequired(1)\tresource limit exceeded: max_work",
    ),
    (
        SESSION_FILE,
        "line_168",
        Way::Value,
        Cause::ScopeUnused,
        "answer\t0\t62\t0\tfunction-value\tsqrt(x^2)\ttrue\tx: real",
    ),
    (
        SESSION_FILE,
        "line_171",
        Way::Value,
        Cause::ScopeUnused,
        "answer\t0\t63\t0\tfunction-value\tderivative(sqrt(x^2), x, 1)\tdefined(derivative(sqrt(x^2), x, 1))\tx: integer",
    ),
    (
        SESSION_FILE,
        "line_199",
        Way::Value,
        Cause::Period,
        "answer\t0\t71\t0\tfunction-value\tsin(1/2*pi + 2*pi*k)\ttrue\tk: integer",
    ),
    (
        SESSION_FILE,
        "line_209",
        Way::Commit,
        Cause::StateUnbound,
        "state\t0\t75\t0\tNotConverged",
    ),
    (
        SESSION_FILE,
        "line_216",
        Way::Options,
        Cause::OptionsFirst,
        "error\t0\t77\t0\tResourceLimit\t-\tField(max_work)\t-\t0\tRequired(1)\tresource limit exceeded: max_work",
    ),
    (
        SESSION_FILE,
        "line_220",
        Way::Value,
        Cause::StateUnbound,
        "committed\t0\t78\t0\t79\tterm\t6\t-\t-",
    ),
    (
        SESSION_FILE,
        "line_226",
        Way::Value,
        Cause::NoWitness,
        "committed\t0\t83\t0\t84\tseries\tseries(x, center: 0, order: 5; coefficients: [0: 1, 2: -1/6, 4: 1/120]; O((x-(0))^5))\ttrue\t-",
    ),
    (
        SESSION_FILE,
        "line_285",
        Way::Value,
        Cause::FunctionText,
        "committed\t0\t105\t0\t106\tuser-function\tfn f(x) = x^2 + a; captures: [a]\t-\t-",
    ),
    (
        SESSION_FILE,
        "line_289",
        Way::Value,
        Cause::FunctionText,
        "committed\t0\t107\t0\t108\tuser-function\tfn make(k) := { fn add(t) = k + t; add }; captures: []\t-\t-",
    ),
    (
        SESSION_FILE,
        "line_290",
        Way::Value,
        Cause::FunctionText,
        "committed\t0\t108\t0\t109\tuser-function\tfn add(t) = k + t; captures: [k]\t-\t-",
    ),
    (
        SESSION_FILE,
        "line_292",
        Way::Value,
        Cause::CallSyntax,
        "error\t0\t109\t0\tSyntax\t6..6\t-\t-\t-\t-\texpected `(` after the name",
    ),
    (
        SESSION_FILE,
        "line_293",
        Way::Value,
        Cause::FunctionText,
        "committed\t0\t109\t0\t110\tuser-function\tfn fac(n) := { if n == 0 then { 1 } else { let r = call fac(n - 1); n*r } }; captures: []\t-\t-",
    ),
    (
        SESSION_FILE,
        "line_294",
        Way::Options,
        Cause::OptionsFirst,
        "value\t0\t110\t0\t120",
    ),
    (
        SESSION_FILE,
        "line_303",
        Way::Options,
        Cause::OptionsFirst,
        "error\t0\t114\t0\tResourceLimit\t-\tField(max_work)\t-\t0\tRequired(1)\tresource limit exceeded: max_work",
    ),
    (
        SESSION_FILE,
        "line_471",
        Way::Status,
        Cause::UnreadLine,
        "status 2",
    ),
    (
        COLLECTIONS_FILE,
        "line_20",
        Way::Options,
        Cause::OptionsFirst,
        "error\t0\t5\t0\tResourceLimit\t-\tField(max_work)\t-\t0\tRequired(1)\tresource limit exceeded: max_work",
    ),
    (
        CASES_FILE,
        "environment/collections-repl-session",
        Way::Refused,
        Cause::ReservedName,
        "error-at\t0\t2\t0\tUnsupported\t-\t-\t-\t-\t-\ta reserved name cannot be bound: pi, i and undefined\t1",
    ),
    (
        CASES_FILE,
        "environment/collections-repl-session",
        Way::Value,
        Cause::ReservedName,
        "answer\t0\t4\t0\tlist\tlist(\"L\", \"k\", \"s\", \"t\")\t-\t-",
    ),
    (
        CASES_FILE,
        "interface/repl-arguments-are-a-usage-error",
        Way::Help,
        Cause::GeneratedHelp,
        "kalyx-repl: unknown argument `extra`",
    ),
    (
        CASES_FILE,
        "interface/repl-help-lists-clear",
        Way::Help,
        Cause::GeneratedHelp,
        "A line is one of these:",
    ),
    (
        TESTS_FILE,
        "interface::repl::boundaries::a_work_option_inside_a_string_is_text",
        Way::Options,
        Cause::OptionsFirst,
        "value\t0\t1\t0\t10",
    ),
    (
        TESTS_FILE,
        "interface::repl::boundaries::a_work_option_inside_a_string_is_text",
        Way::Options,
        Cause::OptionsFirst,
        "error\t0\t1\t0\tResourceLimit\t-\tField(max_work)\t-\t0\tRequired(1)\tresource limit exceeded: max_work",
    ),
    (
        TESTS_FILE,
        "interface::repl::boundaries::a_work_option_inside_a_string_is_text",
        Way::Options,
        Cause::OptionsFirst,
        "kalyx-repl: line 5: bytes 7..8: --work needs a whole number of 64 bits, in decimal digits only",
    ),
    (
        TESTS_FILE,
        "interface::repl::boundaries::a_work_option_inside_a_string_is_text",
        Way::Unread,
        Cause::OptionValue,
        "kalyx-repl: line 5: bytes 7..8: --work needs a whole number of 64 bits, in decimal digits only",
    ),
    (
        TESTS_FILE,
        "interface::repl::boundaries::a_work_option_inside_a_string_is_text",
        Way::Status,
        Cause::UnreadLine,
        "status 2",
    ),
    (
        TESTS_FILE,
        "interface::repl::examples::ex3_session_commands_list_remove_and_clear_bindings",
        Way::Commit,
        Cause::EmptyRemoval,
        "committed\t0\t3\t0\t4\tterm\t0\t-\t-",
    ),
    (
        TESTS_FILE,
        "interface::repl::examples::ex5_a_final_work_option_bounds_one_line",
        Way::Options,
        Cause::OptionsFirst,
        "error\t0\t1\t0\tResourceLimit\t-\tField(max_work)\t-\t0\tRequired(1)\tresource limit exceeded: max_work",
    ),
    (
        TESTS_FILE,
        "interface::repl::examples::ex5_a_final_work_option_bounds_one_line",
        Way::Options,
        Cause::OptionsFirst,
        "kalyx-repl: line 4: bytes 7..8: --work needs a whole number of 64 bits, in decimal digits only",
    ),
    (
        TESTS_FILE,
        "interface::repl::examples::ex5_a_final_work_option_bounds_one_line",
        Way::Unread,
        Cause::OptionValue,
        "kalyx-repl: line 4: bytes 7..8: --work needs a whole number of 64 bits, in decimal digits only",
    ),
    (
        TESTS_FILE,
        "interface::repl::examples::ex5_a_final_work_option_bounds_one_line",
        Way::Status,
        Cause::UnreadLine,
        "status 2",
    ),
    (
        TESTS_FILE,
        "interface::repl::examples::ex6_quit_ends_the_session",
        Way::Help,
        Cause::GeneratedHelp,
        "kalyx-repl: unknown argument `extra`",
    ),
    (
        TESTS_FILE,
        "interface::terminal::recorded_session_replays_line_by_line",
        Way::Status,
        Cause::UnreadLine,
        "status 2",
    ),
    (
        TESTS_FILE,
        "interface::terminal::session_commands_list_clear_and_exit",
        Way::Help,
        Cause::GeneratedHelp,
        "A line is one of these:",
    ),
];

/// Asserts that `found`, the differences of the rows of `file`, or of its row
/// `id` alone, are exactly those of [`KNOWN`].
fn assert_known(file: &File, id: Option<&str>, found: &[(String, Way, String)]) {
    let known: BTreeSet<(&str, Way, &str)> = KNOWN
        .iter()
        .filter(|(of, row, ..)| *of == file.name && id.is_none_or(|id| id == *row))
        .map(|(_, row, way, _, now)| (*row, *way, *now))
        .collect();
    let all = found.len();
    let found: BTreeSet<(&str, Way, &str)> = found
        .iter()
        .map(|(row, way, now)| (row.as_str(), *way, now.as_str()))
        .collect();
    assert_eq!(found.len(), all, "two differences of a row are the same");
    let unexpected: Vec<_> = found.difference(&known).collect();
    let stale: Vec<_> = known.difference(&found).collect();
    assert!(
        unexpected.is_empty() && stale.is_empty(),
        "{}: unexpected differences: {unexpected:#?}\nstale known differences: {stale:#?}",
        file.name
    );
}

// ---------------------------------------------------------------------------
// The replay

/// What the recording says for a line.
#[derive(Clone, Copy, Debug)]
enum Reply<'a> {
    /// The text of the reply, or nothing.
    Says(&'a str),
    /// An error of this kind, whose text the earlier test does not state.
    Fails(&'a str),
    /// A value that kalyx does not give, or a text that is compared elsewhere.
    Later,
}

/// A line of a recorded session.
struct Step<'a> {
    /// The line that was typed.
    input: &'a str,
    /// The line that runs for it.
    line: Cow<'a, str>,
    /// What was typed in the syntax of kalyx, which fails with this kind of
    /// error, where `line` is not that.
    refused: Option<(&'static str, &'static str)>,
    reply: Reply<'a>,
}

impl<'a> Step<'a> {
    fn new(input: &'a str, line: impl Into<Cow<'a, str>>, reply: Reply<'a>) -> Self {
        let line = line.into();
        // No result line shows the name, and few lines show the limit.
        if input != line && !matches!(reply, Reply::Later) {
            let (options, calculation) = options(&line);
            assert_eq!(binding(calculation).0, binding(input).0, "{input}: {line}");
            let work = final_option(input).filter(|(name, _)| *name == "work");
            let works = options.into_iter().find(|(name, _)| *name == "work");
            assert_eq!(works, work, "{input}: {line}");
        }
        Self {
            input,
            line,
            refused: None,
            reply,
        }
    }
}

/// The name that the `let` of `line` binds, if it has one, and the rest.
fn binding(line: &str) -> (Option<&str>, &str) {
    let bound = line.strip_prefix("let ");
    match bound.and_then(|line| line.split_once('=')) {
        Some((name, rest)) => (Some(name.trim()), rest.trim_start()),
        None => (None, line),
    }
}

/// The options before the calculation of `line`, each with its value, and the
/// calculation.
fn options(line: &str) -> (Vec<(&str, &str)>, &str) {
    let (mut options, mut rest) = (Vec::new(), line);
    while let Some((name, after)) = rest
        .strip_prefix("--")
        .and_then(|option| option.split_once(' '))
    {
        let (value, after) = after.split_once(' ').unwrap();
        options.push((name, value));
        rest = after;
    }
    (options, rest)
}

/// A line that runs as it was typed.
fn same<'a>(input: &'a str, reply: &'a str) -> Step<'a> {
    Step::new(input, input, Says(reply))
}

/// A line that kalyx writes as `line`.
fn written<'a>(input: &'a str, line: &'a str, reply: &'a str) -> Step<'a> {
    Step::new(input, line, Says(reply))
}

/// Runs the program with `arguments` on `input`.
fn run(arguments: &[&str], input: &str) -> Ran {
    let mut program = Running::start(Command::new(PROGRAM).args(arguments));
    program.write(input);
    program.end()
}

/// Runs the program on `input`.
fn program(input: &str) -> Ran {
    run(&[], input)
}

/// Runs a session in this process on `input` as in a terminal, with a prompt
/// before each line that it reads, and returns it without the prompts.
fn prompted(input: &str) -> Ran {
    const PROMPT: &str = "kalyx> ";
    let program = Program {
        startup: Startup::default(),
        interrupt: Interrupt::new(),
        clock: || Box::new(MonotonicClock::new()),
        probe: |probe| Box::new(probe),
        prompt: true,
    };
    let (mut out, mut err) = (Vec::new(), Vec::new());
    let status = program.converse(&mut input.as_bytes(), &mut out, &mut err);
    let err = String::from_utf8(err).unwrap();
    // The last prompt is that of the line that ends the session, or of the end
    // of the input.
    let end = input
        .lines()
        .position(|line| [":quit", ":exit"].contains(&line));
    let prompts = end.unwrap_or(input.lines().count()) + 1;
    assert_eq!(err.matches(PROMPT).count(), prompts, "{input:?}");
    Ran::new(status.into(), &out, err.replace(PROMPT, "").as_bytes())
}

/// Runs `steps` with `run` and on a session of the library, which must give the
/// same lines, diagnostics and status, and returns the differences of each line,
/// by its number, and the status. `ended` says whether the last line has its
/// line feed.
fn replay(
    steps: &[Step<'_>],
    ended: bool,
    run: impl Fn(&str) -> Ran,
) -> (Vec<(usize, Way, String)>, i32) {
    let typed: Vec<&str> = steps.iter().map(|step| &*step.line).collect();
    let ran = run(&(typed.join("\n") + if ended { "\n" } else { "" }));
    let mut library = Library::new(Startup::default(), plain);
    let mut found = Vec::new();
    for (at, step) in steps.iter().enumerate() {
        if [":quit", ":exit"].contains(&&*step.line) {
            break;
        }
        let number = at + 1;
        let ways = differences(number, step, &mut library);
        found.extend(ways.into_iter().map(|(way, now)| (number, way, now)));
    }
    assert_eq!(ran, library.ran);
    (found, ran.status)
}

/// Runs `step`, the line `number` of its session, in `library` and returns how
/// it differs from the recording, each time with what kalyx writes.
fn differences<F: FnMut(Startup) -> Context>(
    number: usize,
    step: &Step<'_>,
    library: &mut Library<F>,
) -> Vec<(Way, String)> {
    let mut ways = Vec::new();
    if let Some((line, kind)) = step.refused {
        ways.push((Way::Refused, refused(line, kind, library)));
    }
    let (written, reported) = (library.ran.out.len(), library.ran.err.len());
    // The help is no request: the caller compares it.
    let help = step.line == ":help";
    let outcome = library.take(if help { "" } else { &step.line });
    let Ran { out, err, .. } = &library.ran;
    let now = out.get(written).or(err.get(reported));
    let now = now.cloned().unwrap_or_default();
    let commits = outcome.as_ref().map(Outcome::committed_context_version);
    if let Reply::Later = step.reply {
        // A line of a later release runs as a placeholder, which binds its name.
        assert!(commits.is_none_or(|version| version.is_some()), "{now}");
        return ways;
    }
    if has_final_option(step.input) && step.line.starts_with("--") {
        ways.push((Way::Options, now.clone()));
    }
    let Some(outcome) = outcome else {
        if !matches!(step.reply, Says("")) || err.len() > reported {
            ways.push((Way::Unread, now));
        }
        return ways;
    };
    if let Err(why) = agrees(number, step, &outcome) {
        println!("line {number}, {}: {why}", step.input);
        ways.push((Way::Value, now.clone()));
    }
    if commits.flatten().is_some() != committed(number, step) {
        ways.push((Way::Commit, now));
    }
    ways
}

/// The line of the request of `line` on the session of `library`, which fails
/// with an error of `kind` and leaves the session as it is.
fn refused<F>(line: &str, kind: &str, library: &mut Library<F>) -> String {
    let version = library.session.version();
    let request = request(calculation(line)).with_context_version(version);
    let mut context = plain(Startup::default());
    let outcome = library.session.execute(&request, &mut context);
    compare_outcome(kind, None, None, None, None, &outcome).unwrap();
    assert_eq!(library.session.version(), version, "{line}");
    let line = line_of(&outcome, &mut context).unwrap();
    line.trim_end_matches('\n').to_string()
}

/// The option outside a string that `input` ends with, and its value.
fn final_option(input: &str) -> Option<(&str, &str)> {
    let (_, option) = input.rsplit_once(" --")?;
    let (name, value) = option.split_once(' ')?;
    let option = ["work", "var"].contains(&name) && !value.contains([' ', '"']);
    option.then_some((name, value))
}

/// Whether `input` ends with an option outside a string, which kalyx leaves in
/// the text of the calculation or refuses with the line.
fn has_final_option(input: &str) -> bool {
    let option = final_option(input).is_some();
    let taken = matches!(
        read(input.as_bytes()),
        Ok(Line::Run(calculation))
            if calculation.changes != Changes::default()
                || !calculation.request.variable.is_empty()
    );
    option && !taken
}

/// Whether the line `number` bound or removed something, by its reply.
fn committed(number: usize, step: &Step<'_>) -> bool {
    let Says(reply) = step.reply else {
        return false;
    };
    let binds = step.input.starts_with("let ") || step.input.starts_with("fn ");
    message(number, reply).is_none() && (binds || reply.starts_with("cleared "))
}

/// Compares `outcome` with the reply of the line `number`. `Err` says how they
/// differ.
fn agrees(number: usize, step: &Step<'_>, outcome: &Outcome) -> Result<(), String> {
    let (kind, reply) = match step.reply {
        Says(reply) => (message(number, reply).map(kind_of), reply),
        Reply::Fails(kind) => (Some(kind), ""),
        Reply::Later => return Ok(()),
    };
    if let Some(kind) = kind {
        let field = (kind == "ResourceLimit").then_some(LimitField::Work);
        return compare_outcome(kind, None, field, None, None, outcome);
    }
    let text = value_text(step.input, reply.strip_suffix('\n').unwrap_or(reply));
    let equal = |same: bool| if same { Ok(()) } else { Err(text.clone()) };
    match outcome.result() {
        // The four kinds that no row of the slices has.
        Ok(Settled::Value(Answer::AssumptionScope(scope))) => {
            let facts = text
                .strip_prefix('{')
                .and_then(|text| text.strip_suffix('}'));
            let facts = facts.ok_or_else(|| text.clone())?;
            equal(parse_scope(facts, &mut wide()).unwrap() == *scope)
        }
        Ok(Settled::Value(Answer::UserFunction(function))) => {
            equal(function.display(&mut wide()).unwrap() == text)
        }
        Ok(Settled::Value(Answer::Precision(precision))) => equal(precision.to_string() == text),
        Ok(Settled::Value(Answer::RealBall(ball))) if text.starts_with("real: ") => {
            let (lower, upper) = (ball.ball().lower(), ball.ball().upper());
            equal(format!("real: [{lower}, {upper}]; imaginary: [0, 0]") == text)
        }
        _ => compare_outcome("ok", Some(&text), None, None, None, outcome),
    }
}

/// The value that the reply `text` to `input` shows, as an answer of the
/// vectors: without the name of a binding; the list of the names of `:vars`; and
/// the number of the bindings that `:clear` removed.
fn value_text(input: &str, text: &str) -> String {
    if input == ":vars" {
        let names = text.lines().filter(|name| *name != "(empty)");
        let names: Vec<String> = names.map(|name| format!("\"{name}\"")).collect();
        return format!("list({})", names.join(", "));
    }
    if input.starts_with(":clear") {
        let Some(removed) = text.strip_prefix("cleared ") else {
            assert!(text.starts_with("no binding named "), "{text}");
            return "0".to_string();
        };
        return removed.strip_suffix(" bindings").unwrap_or("1").to_string();
    }
    let value = bound_name(input, text).and_then(|name| {
        let value = text.strip_prefix(name)?;
        value.strip_prefix(" = ")
    });
    with_root_index(value.unwrap_or(text))
}

/// `text` with a real root that it writes by an interval that isolates it, as in
/// `root(x^2 - 2, (1, 2))`, written by its index among the real roots, from 0
/// on, as in `root(x^2 - 2, 1)`.
fn with_root_index(text: &str) -> String {
    let parts = || {
        let (before, rest) = text.split_once("root(")?;
        let (polynomial, rest) = rest.split_once(", (")?;
        let (interval, after) = rest.split_once("))")?;
        let (lower, upper) = interval.split_once(", ")?;
        Some((before, polynomial, lower, upper, after))
    };
    let Some((before, polynomial, lower, upper, after)) = parts() else {
        return text.to_string();
    };
    let roots_up_to = |bound: &str| {
        let request = Request::new("count-roots", "x", polynomial).with_operand("upper", bound);
        match execute(&request, &mut wide()).result() {
            Ok(Settled::Value(Answer::RootCount(count))) => count.distinct(),
            other => panic!("{text}: {other:?}"),
        }
    };
    let index = roots_up_to(lower);
    assert_eq!(roots_up_to(upper), index + 1, "{text}");
    format!("{before}root({polynomial}, {index}){after}")
}

/// The differences `found` in a session that is one row, with its status
/// `status` beside the recorded one.
fn of_row(
    id: &str,
    found: Vec<(usize, Way, String)>,
    (recorded, status): (i32, i32),
) -> Vec<(String, Way, String)> {
    let found = found.into_iter().map(|(_, way, now)| (way, now));
    let ended = (recorded != status).then(|| (Way::Status, format!("status {status}")));
    let all = found.chain(ended);
    all.map(|(way, now)| (id.to_string(), way, now)).collect()
}

// ---------------------------------------------------------------------------
// The terminal sessions

/// The status of a recorded session by the reply to the line that ends it.
fn recorded_status(reply: &str) -> i32 {
    (reply == FAILED_SESSION).into()
}

/// What the earlier session wrote at its end when a line had failed.
const FAILED_SESSION: &str = "session completed with errors\n";

/// Replays `recording` and holds its differences to [`KNOWN`]. Returns the
/// recorded status and the one of kalyx.
fn replay_recording(recording: &Recording) -> (i32, i32) {
    let rows = rows(recording);
    let (found, status) = replay(&recording.steps(&rows), true, program);
    let mut found: Vec<(String, Way, String)> = found
        .into_iter()
        .map(|(number, way, now)| (format!("line_{number}"), way, now))
        .collect();
    let (last, reply) = rows.last().unwrap();
    assert_eq!(last, ":quit");
    let recorded = recorded_status(reply);
    let id = format!("line_{}", rows.len());
    found.extend(of_row(&id, Vec::new(), (recorded, status)));
    assert_known(recording.file, None, &found);
    (recorded, status)
}

// Of the 506 lines of the two files, 213 run, 29 read a value of a later release
// and 8 are put off; the other 256 are of later releases themselves. Each line
// has one place, and a line that is refused is written in another way.
#[test]
fn every_line_of_the_terminal_sessions_has_one_place() {
    let mut total = [0; 4];
    for (recording, counts) in [(&SESSION, [187, 27, 8, 249]), (&COLLECTIONS, [26, 2, 0, 7])] {
        let mut places = BTreeSet::new();
        let written = recording.written.iter().map(|(line, _)| *line);
        let named = [recording.same, recording.later, recording.deferred].concat();
        for line in named.into_iter().chain(written) {
            assert!((1..=recording.file.rows).contains(&line), "line {line}");
            assert!(places.insert(line), "line {line} has two places");
        }
        for (line, ..) in recording.refused {
            let mut written = recording.written.iter();
            assert!(written.any(|(other, _)| other == line), "line {line}");
        }
        assert_eq!(rows(recording).len(), recording.file.rows);
        let [run, later, deferred] = recording.counts();
        let found = [run, later, deferred, recording.file.rows - places.len()];
        assert_eq!(found, counts, "{}", recording.file.name);
        for (sum, count) in total.iter_mut().zip(found) {
            *sum += count;
        }
    }
    assert_eq!(total, [213, 29, 8, 256]);
}

// Why a line that does not run has its place. A line of this release reads a name
// whose value is missing, because a later release gives it; a line that is put
// off asks for a member, or reads what such a line bound. No other line does
// either, and a line that runs reads no name that holds a placeholder.
#[test]
fn a_line_that_does_not_run_reads_a_value_that_is_missing() {
    let operations: BTreeSet<&str> = operations().iter().map(OperationMeta::name).collect();
    for recording in [&SESSION, &COLLECTIONS] {
        let rows = rows(recording);
        let (mut later, mut deferred) = (Vec::new(), Vec::new());
        // The names that hold a placeholder, by the place of the line.
        let (mut missing, mut put_off) = (BTreeSet::new(), BTreeSet::new());
        for (at, (step, (input, output))) in recording.steps(&rows).iter().zip(&rows).enumerate() {
            let (number, text) = (at + 1, binding(input).1);
            let words = text.split(|c: char| !c.is_alphanumeric() && c != '_');
            let words: BTreeSet<&str> = words.collect();
            let reads = |names: &BTreeSet<&str>| !names.is_disjoint(&words);
            let (lacks, follows) = (reads(&missing), reads(&put_off));
            let runs = !matches!(step.reply, Reply::Later);
            if runs {
                let clears = input.starts_with(":clear");
                assert!(clears || !lacks && !follows, "line {number}: {input}");
            } else {
                // A line of one word is an expression. The body of a function can
                // call an operation of a later release.
                let member = text.starts_with("member ") || text.starts_with("promote ");
                let known = text.split_once(' ').is_none_or(|(first, _)| {
                    first.starts_with(':') || first != "fn" && operations.contains(first)
                });
                if (member || known) && lacks {
                    later.push(number);
                } else if member || known && follows {
                    deferred.push(number);
                }
            }
            if let Some(name) = bound_name(input, output) {
                missing.remove(name);
                put_off.remove(name);
                if deferred.last() == Some(&number) {
                    put_off.insert(name);
                } else if !runs {
                    missing.insert(name);
                }
            }
            if input == ":clear" {
                missing.clear();
                put_off.clear();
            } else if let Some(name) = input.strip_prefix(":clear ") {
                missing.remove(name);
                put_off.remove(name);
            }
        }
        let name = recording.file.name;
        assert_eq!(later, recording.later, "{name}");
        assert_eq!(deferred, recording.deferred, "{name}");
    }
}

#[test]
fn recorded_session_replays_line_by_line() {
    let statuses = replay_recording(&SESSION);
    integration(
        "interface::terminal::recorded_session_replays_line_by_line",
        Vec::new(),
        statuses,
    );
}

#[test]
fn recorded_collection_session_replays_line_by_line() {
    let statuses = replay_recording(&COLLECTIONS);
    integration(
        "interface::terminal::recorded_collection_session_replays_line_by_line",
        Vec::new(),
        statuses,
    );
}

// The table of the errors holds the messages that the replayed lines show, those
// of the command-line cases among them, and no other.
#[test]
fn every_recorded_error_has_its_kind() {
    let mut shown = BTreeSet::new();
    for recording in [&SESSION, &COLLECTIONS] {
        let rows = rows(recording);
        for (at, step) in recording.steps(&rows).iter().enumerate() {
            if let Says(reply) = step.reply {
                shown.extend(message(at + 1, reply).map(str::to_string));
            }
        }
    }
    for (_, steps) in case_sessions() {
        for (at, step) in steps.iter().enumerate() {
            if let Says(reply) = step.reply {
                shown.extend(message(at + 1, reply).map(str::to_string));
            }
        }
    }
    let messages: BTreeSet<String> = MESSAGES.iter().map(|(text, _)| text.to_string()).collect();
    assert_eq!(messages, shown);
    assert_eq!(messages.len(), MESSAGES.len());
    let named: BTreeSet<&str> = MESSAGES.iter().map(|(_, kind)| *kind).collect();
    let mapped: BTreeSet<&str> = KINDS.iter().map(|(kind, _)| *kind).collect();
    assert_eq!(named, mapped);
}

// A reply that kalyx does not give is a difference in its way, also for the
// kinds of values that only these sessions compare.
#[test]
fn a_wrong_reply_is_a_difference() {
    let root = "radical 3; degree=2";
    let ball = "ball 8; real_lower=1; real_upper=2";
    let precision = "precision 8; rounding=nearest; abs_tolerance=1/64; rel_tolerance=0; \
                     initial_guard_bits=0; max_guard_bits=0; max_iterations=4";
    for (input, line, reply, ways) in [
        ("let a = 1/3", "let a = 1/3", "a = 1/3\n", &[][..]),
        ("let a = 1/3", "let a = 1/3", "a = 2/3\n", &[Way::Value]),
        ("1/0", "1/0", "line 1: division by zero\n", &[]),
        (
            "1/0",
            "1/0",
            "line 1: resource limit exceeded: work units\n",
            &[Way::Value],
        ),
        ("1/0", "1/0", "1\n", &[Way::Value]),
        (
            "let a = 1/0",
            "let a = 1/0",
            "a = 1\n",
            &[Way::Value, Way::Commit],
        ),
        ("2", "2", "line 1: division by zero\n", &[Way::Value]),
        (":vars", ":vars", "a\n", &[Way::Value]),
        (":clear", ":clear", "cleared 1 bindings\n", &[Way::Value]),
        (":clear a", ":clear a", "cleared a\n", &[Way::Value]),
        (
            ":clear a",
            ":clear a",
            "no binding named 'a'\n",
            &[Way::Commit],
        ),
        ("2 --work 999", "--work 999 2", "2\n", &[Way::Options]),
        (
            "2 --work x",
            "--work x 2",
            "line 1: --work requires a nonnegative u64\n",
            &[Way::Options, Way::Unread],
        ),
        ("", "", "", &[]),
        ("", "", "2\n", &[Way::Unread]),
        (":nope", ":nope", "", &[Way::Unread]),
        (root, root, "root(x^2 - 3, (5/4, 5/2))\n", &[]),
        (root, root, "root(x^2 - 3, (-5/2, -5/4))\n", &[Way::Value]),
        (ball, ball, "real: [1, 2]; imaginary: [0, 0]\n", &[]),
        (
            ball,
            ball,
            "real: [1, 3]; imaginary: [0, 0]\n",
            &[Way::Value],
        ),
        (
            precision,
            precision,
            "bits: 8; rounding: nearest; abs: 1/64; rel: 0; guards: 0..0; iterations: 5\n",
            &[Way::Value],
        ),
        (
            "assumptions {x:real}",
            "assumptions scope=x: real",
            "{x:real}\n",
            &[],
        ),
        (
            "assumptions {x:real}",
            "assumptions scope=x: real",
            "{x:positive}\n",
            &[Way::Value],
        ),
        (
            "fn f(x) = x",
            "fn f(x) = x",
            "fn f(x) = x; captures: []\n",
            &[],
        ),
        (
            "fn f(x) = x",
            "fn f(x) = x",
            "fn f(x) = y; captures: []\n",
            &[Way::Value],
        ),
    ] {
        let (found, _) = replay(&[written(input, line, reply)], true, prompted);
        let found: Vec<Way> = found.into_iter().map(|(_, way, _)| way).collect();
        assert_eq!(found, ways, "{input}: {reply}");
    }
}

// ---------------------------------------------------------------------------
// The command-line cases

/// The columns standard input, status, standard output and standard error of the
/// command-line case `id`.
fn case(id: &str) -> (String, i32, String, String) {
    let table = lines(CLI_CASES.bytes).unwrap();
    let row = table.iter().find(|fields| fields[0] == id).unwrap();
    let get = |column: &str| {
        let at = CLI_CASES.columns.iter().position(|name| *name == column);
        decode(row[at.unwrap()]).unwrap().unwrap_or_default()
    };
    let status = get("status").parse().unwrap();
    (get("stdin"), status, get("stdout"), get("stderr"))
}

/// The command-line cases that are a session, each with its lines and their
/// replies.
fn case_sessions() -> [(&'static str, Vec<Step<'static>>); 7] {
    [
        (
            "environment/collections-keyed-repl",
            vec![
                same(
                    "let r = record(z: 7, a: list(1, 2))",
                    "r = record(a: list(1, 2), z: 7)\n",
                ),
                written("col-field r; a", "col-field r; field=a", "list(1, 2)\n"),
                same(
                    "let m = map(\"é\": r, \"\": 0)",
                    "m = map(\"\": 0, \"é\": record(a: list(1, 2), z: 7))\n",
                ),
                same("col-len m", "2\n"),
                written(
                    "col-contains m; \"absent\"",
                    "col-contains m; key=\"absent\"",
                    "false\n",
                ),
                written(
                    "col-lookup m; \"é\"",
                    "col-lookup m; key=\"é\"",
                    "record(a: list(1, 2), z: 7)\n",
                ),
                written(
                    "col-equal r; record(a: list(1, 2), z: 7)",
                    "col-equal r; right=record(a: list(1, 2), z: 7)",
                    "true\n",
                ),
            ],
        ),
        (
            "environment/collections-repl-session",
            vec![
                same("let L = list(5, 7, \"a\")", "L = list(5, 7, \"a\")\n"),
                same("col-len L", "3\n"),
                written("col-elem L; 1", "col-elem L; position=1", "7\n"),
                written(
                    "col-slice L; 1; 3",
                    "col-slice L; start=1; end=3",
                    "list(7, \"a\")\n",
                ),
                same("let s = \"aé\"", "s = \"aé\"\n"),
                written("col-elem s; 1", "col-elem s; position=1", "\"é\"\n"),
                written(
                    "col-concat L; list(tuple(5), list())",
                    "col-concat L; right=list(tuple(5), list())",
                    "list(5, 7, \"a\", tuple(5), list())\n",
                ),
                written(
                    "col-equal list(5); tuple(5)",
                    "col-equal list(5); right=tuple(5)",
                    "false\n",
                ),
                Step {
                    input: "let i = 2",
                    line: "let k = 2".into(),
                    refused: Some(("let i = 2", "Unsupported")),
                    reply: Says("i = 2\n"),
                },
                written("col-elem L; i", "col-elem L; position=k", "\"a\"\n"),
                same("let t = \"x --work 1\"", "t = \"x --work 1\"\n"),
                same(":get t", "\"x --work 1\"\n"),
                same(":vars", "L\ni\ns\nt\n"),
            ],
        ),
        (
            "interface/repl-assignment-session-succeeds",
            vec![same("let a=2", "a = 2\n")],
        ),
        (
            "interface/repl-blank-lines-and-unterminated-quit-succeed",
            vec![same("", ""), same(" \r", ""), same(":quit", "")],
        ),
        ("interface/repl-empty-input-succeeds", vec![]),
        (
            "interface/repl-starts-without-earlier-bindings",
            vec![
                same(":get a", "line 1: no binding named 'a'\n"),
                same("a", "a\n"),
            ],
        ),
        (
            "interface/repl-unterminated-failing-line-fails",
            vec![same(
                "1+",
                "line 1: expected a number, symbol, sign, or '(' at bytes 2..2\n",
            )],
        ),
    ]
}

#[test]
fn the_sessions_of_the_command_line_cases_replay() {
    for (id, steps) in case_sessions() {
        let (stdin, recorded, stdout, stderr) = case(id);
        // The steps are the row: its input, and its replies by stream.
        let ended = stdin.ends_with('\n');
        let inputs: Vec<&str> = steps.iter().map(|step| step.input).collect();
        let end = if ended { "\n" } else { "" };
        assert_eq!(inputs.join("\n") + end, stdin, "{id}");
        let (mut out, mut err) = (String::new(), String::new());
        for (at, step) in steps.iter().enumerate() {
            let Says(reply) = step.reply else {
                panic!("{id}: {}", step.input)
            };
            let stream = if message(at + 1, reply).is_some() {
                &mut err
            } else {
                &mut out
            };
            stream.push_str(reply);
        }
        if !err.is_empty() {
            err.push_str(FAILED_SESSION);
        }
        assert_eq!((out, err), (stdout, stderr), "{id}");

        let (found, status) = replay(&steps, ended, program);
        let found = of_row(id, found, (recorded, status));
        assert_known(&CLI_CASES, Some(id), &found);
    }
}

/// Starts the program with an argument that it does not take: status 2 and the
/// usage on standard error. Returns its first diagnostic.
fn unknown_argument() -> String {
    let ran = run(&["extra"], "");
    assert_eq!((ran.status, ran.out.len()), (2, 0), "{ran:?}");
    assert!(ran.err.iter().any(|line| line.starts_with("Usage: ")));
    ran.err[0].clone()
}

#[test]
fn another_argument_of_the_program_is_a_usage_error() {
    let id = "interface/repl-arguments-are-a-usage-error";
    let (_, recorded, stdout, stderr) = case(id);
    assert_eq!((recorded, stdout.as_str()), (2, ""));
    let now = unknown_argument();
    assert!(stderr.starts_with("Usage: ") && !stderr.contains(&now));
    assert_known(&CLI_CASES, Some(id), &[(id.to_string(), Way::Help, now)]);
}

/// The help of the session.
fn help() -> Vec<String> {
    let ran = program(":help\n");
    assert_eq!((ran.status, ran.err.len()), (0, 0));
    ran.out
}

#[test]
fn the_help_names_the_command_that_clears() {
    let id = "interface/repl-help-lists-clear";
    let (stdin, recorded, stdout, stderr) = case(id);
    assert_eq!(
        (stdin.as_str(), recorded, stderr.as_str()),
        (":help\n", 0, "")
    );
    let help = help();
    let clears = |text: &str| text.contains(":clear [NAME]");
    assert!(clears(&stdout) && help.iter().any(|line| clears(line)));
    assert!(!stdout.contains(&help[0]));
    let found = [(id.to_string(), Way::Help, help[0].clone())];
    assert_known(&CLI_CASES, Some(id), &found);
}

// `tests/slices.rs` of the package `kalyx` has the same nine rows, each with the
// test here that replays it.
#[test]
fn the_rows_of_the_slice_have_their_tests_here() {
    let slices = include_str!("../../tests/slices.rs");
    let (_, table) = slices.split_once("\nconst SESSION_CASES: ").unwrap();
    let (table, _) = table.split_once("\n];\n").unwrap();
    let named: Vec<&str> = table.split('"').skip(1).step_by(2).collect();
    let mut expected: BTreeMap<&str, &str> = case_sessions()
        .iter()
        .map(|(id, _)| (*id, "the_sessions_of_the_command_line_cases_replay"))
        .collect();
    expected.extend([
        (
            "interface/repl-arguments-are-a-usage-error",
            "another_argument_of_the_program_is_a_usage_error",
        ),
        (
            "interface/repl-help-lists-clear",
            "the_help_names_the_command_that_clears",
        ),
    ]);
    assert_eq!(expected.len(), 9);
    let expected: Vec<&str> = expected
        .iter()
        .flat_map(|(id, test)| [*id, *test])
        .collect();
    assert_eq!(named, expected);
    for test in expected.iter().skip(1).step_by(2) {
        assert!(has_test(HERE, test), "{test}");
    }
}

// ---------------------------------------------------------------------------
// The integration tests

/// The rows of `integration_tests.tsv` about the session, each with the test
/// that has its lines and the source of that test, and why kalyx differs there.
/// The three tests of other files have the input of the earlier ones, byte for
/// byte, and state what kalyx gives for it.
const INVENTORY: [(&str, &str, &str, &[Cause]); 15] = [
    (
        "interface::repl::boundaries::a_work_option_inside_a_string_is_text",
        "a_work_option_inside_a_string_is_text",
        HERE,
        &[Cause::OptionsFirst, Cause::OptionValue, Cause::UnreadLine],
    ),
    (
        "interface::repl::boundaries::failed_assignments_and_domain_errors_recover_without_losing_old_values",
        "failed_assignments_and_domain_errors_recover_without_losing_old_values",
        HERE,
        &[],
    ),
    (
        "interface::repl::boundaries::malformed_commands_do_not_hide_following_valid_calculations",
        "malformed_commands_do_not_hide_following_valid_calculations",
        include_str!("program.rs"),
        &[Cause::UnreadLine],
    ),
    (
        "interface::repl::boundaries::oversized_and_invalid_utf8_lines_recover_and_eof_accepts_last_line",
        "oversized_and_invalid_utf8_lines_recover_and_eof_accepts_last_line",
        include_str!("session.rs"),
        &[Cause::UnreadLine],
    ),
    (
        "interface::repl::examples::ex1_a_session_keeps_values_between_lines",
        "ex1_a_session_keeps_values_between_lines",
        HERE,
        &[],
    ),
    (
        "interface::repl::examples::ex2_failed_lines_are_numbered_and_do_not_end_the_session",
        "ex2_failed_lines_are_numbered_and_do_not_end_the_session",
        HERE,
        &[],
    ),
    (
        "interface::repl::examples::ex3_session_commands_list_remove_and_clear_bindings",
        "ex3_session_commands_list_remove_and_clear_bindings",
        HERE,
        &[Cause::EmptyRemoval],
    ),
    (
        "interface::repl::examples::ex4_oversized_and_invalid_lines_are_rejected_and_the_session_continues",
        "oversized_and_invalid_utf8_lines_recover_and_eof_accepts_last_line",
        include_str!("session.rs"),
        &[Cause::UnreadLine],
    ),
    (
        "interface::repl::examples::ex5_a_final_work_option_bounds_one_line",
        "ex5_a_final_work_option_bounds_one_line",
        HERE,
        &[Cause::OptionsFirst, Cause::OptionValue, Cause::UnreadLine],
    ),
    (
        "interface::repl::examples::ex6_quit_ends_the_session",
        "ex6_quit_ends_the_session",
        HERE,
        &[Cause::GeneratedHelp],
    ),
    (
        "interface::terminal::assignment_query_and_error_recovery",
        "assignment_query_and_error_recovery",
        HERE,
        &[],
    ),
    (
        "interface::terminal::end_of_input_ends_the_session",
        "end_of_input_ends_the_session",
        HERE,
        &[],
    ),
    (
        "interface::terminal::recorded_collection_session_replays_line_by_line",
        "recorded_collection_session_replays_line_by_line",
        HERE,
        &[],
    ),
    (
        "interface::terminal::recorded_session_replays_line_by_line",
        "recorded_session_replays_line_by_line",
        HERE,
        &[Cause::UnreadLine],
    ),
    (
        "interface::terminal::session_commands_list_clear_and_exit",
        "session_commands_list_clear_and_exit",
        HERE,
        &[Cause::GeneratedHelp],
    ),
];

/// The source of this file.
const HERE: &str = include_str!("replay.rs");

/// Whether `source` has the test `name`.
fn has_test(source: &str, name: &str) -> bool {
    source.contains(&format!("#[test]\nfn {name}() {{"))
}

/// Holds the differences `found` in the session of the earlier test `id`, and its
/// recorded status beside that of kalyx, to [`KNOWN`].
fn integration(id: &str, found: Vec<(usize, Way, String)>, statuses: (i32, i32)) {
    let found = of_row(id, found, statuses);
    assert_known(&INTEGRATION_TESTS, Some(id), &found);
}

// The inventory has 15 tests of the session: 12 are replayed here and 3 have
// their input in another test. Their causes are those of the known differences.
#[test]
fn every_inventory_row_of_the_session_has_its_test() {
    let table = lines(INTEGRATION_TESTS.bytes).unwrap();
    let ids = table.iter().map(|fields| fields[0]);
    let rows: BTreeSet<&str> = ids
        .filter(|id| id.starts_with("interface::repl::") || id.starts_with("interface::terminal::"))
        .collect();
    let named: BTreeSet<&str> = INVENTORY.iter().map(|(id, ..)| *id).collect();
    assert_eq!(named, rows);
    assert_eq!(rows.len(), INVENTORY.len());
    let mut here = 0;
    for (id, test, source, causes) in INVENTORY {
        assert!(has_test(source, test), "{id}: no test {test}");
        let known = KNOWN.iter().filter(|(_, row, ..)| *row == id);
        let known: BTreeSet<Cause> = known.map(|(_, _, _, cause, _)| *cause).collect();
        if source == HERE {
            here += 1;
            assert_eq!(known, causes.iter().copied().collect(), "{id}");
        } else {
            assert!(known.is_empty(), "{id}");
        }
    }
    assert_eq!((here, INVENTORY.len() - here), (12, 3));
}

// The rows that differ, by cause, with the three tests of other files. A row
// with two causes counts for both. The rows are those of the tests above.
#[test]
fn the_known_differences_are_counted() {
    let entries: BTreeSet<&Known> = KNOWN.iter().collect();
    assert_eq!(entries.len(), KNOWN.len());
    let mut rows: BTreeMap<Cause, BTreeSet<(&str, &str)>> = BTreeMap::new();
    let cases = [
        "environment/collections-repl-session",
        "interface/repl-arguments-are-a-usage-error",
        "interface/repl-help-lists-clear",
    ];
    for (file, id, _, cause, _) in KNOWN {
        let replayed = match *file {
            CASES_FILE => cases.contains(id),
            TESTS_FILE => INVENTORY.iter().any(|(row, ..)| row == id),
            file => file == SESSION_FILE || file == COLLECTIONS_FILE,
        };
        assert!(replayed, "{file}: {id}");
        rows.entry(*cause).or_default().insert((*file, *id));
    }
    for (id, _, _, causes) in INVENTORY {
        for cause in causes {
            rows.entry(*cause).or_default().insert((TESTS_FILE, id));
        }
    }
    let counts: Vec<(Cause, usize)> = rows
        .iter()
        .map(|(cause, rows)| (*cause, rows.len()))
        .collect();
    assert_eq!(
        counts,
        [
            (Cause::OptionsFirst, 14),
            (Cause::OptionValue, 3),
            (Cause::ScopeUnused, 4),
            (Cause::ConditionSign, 2),
            (Cause::NoWitness, 1),
            (Cause::FunctionText, 4),
            (Cause::CallSyntax, 1),
            (Cause::EndPoint, 1),
            (Cause::PowerOfSum, 1),
            (Cause::Period, 1),
            (Cause::StateUnbound, 2),
            (Cause::UnreadLine, 7),
            (Cause::GeneratedHelp, 4),
            (Cause::ReservedName, 1),
            (Cause::EmptyRemoval, 1),
        ]
    );
}

#[test]
fn ex1_a_session_keeps_values_between_lines() {
    let steps = [
        same("let n = 1/3", "n = 1/3\n"),
        same("let n = n+1", "n = 4/3\n"),
        same(":get n", "4/3\n"),
    ];
    let (found, status) = replay(&steps, true, program);
    let id = "interface::repl::examples::ex1_a_session_keeps_values_between_lines";
    integration(id, found, (0, status));
}

#[test]
fn ex2_failed_lines_are_numbered_and_do_not_end_the_session() {
    let steps = [
        same("", ""),
        same("let a = 7", "a = 7\n"),
        same("", ""),
        same("let a = 1/0", "line 4: division by zero\n"),
        same(":get a", "7\n"),
    ];
    let (found, status) = replay(&steps, true, program);
    let id = "interface::repl::examples::ex2_failed_lines_are_numbered_and_do_not_end_the_session";
    integration(id, found, (1, status));
}

#[test]
fn ex3_session_commands_list_remove_and_clear_bindings() {
    let steps = [
        same("let b = 2", "b = 2\n"),
        same("let a = 1", "a = 1\n"),
        same(":vars", "a\nb\n"),
        same(":clear a", "cleared a\n"),
        same(":clear missing", "no binding named 'missing'\n"),
        same(":clear", "cleared 1 bindings\n"),
        same(":vars", "(empty)\n"),
    ];
    let (found, status) = replay(&steps, true, program);
    let id = "interface::repl::examples::ex3_session_commands_list_remove_and_clear_bindings";
    integration(id, found, (0, status));
}

#[test]
fn ex5_a_final_work_option_bounds_one_line() {
    let steps = [
        same("let a = 2", "a = 2\n"),
        written(
            "let a = expand (x+1)^20 --work 0",
            "--work 0 --var x let a = expand (x+1)^20",
            "line 2: resource limit exceeded: work units\n",
        ),
        same(":get a", "2\n"),
        written(
            "let b = 1 --work x",
            "--work x let b = 1",
            "line 4: --work requires a nonnegative u64\n",
        ),
    ];
    let (found, status) = replay(&steps, true, program);
    let id = "interface::repl::examples::ex5_a_final_work_option_bounds_one_line";
    integration(id, found, (1, status));
}

#[test]
fn ex6_quit_ends_the_session() {
    let steps = [
        same("", ""),
        same("2+3", "5\n"),
        same(":quit", ""),
        // It does not run.
        same("1/0", ""),
    ];
    let (mut found, status) = replay(&steps, true, program);
    // The second part of the test starts the program with an argument.
    found.push((0, Way::Help, unknown_argument()));
    let id = "interface::repl::examples::ex6_quit_ends_the_session";
    integration(id, found, (0, status));
}

// The quotient stands for the `cancel` of a later release, so its reply is not
// compared; its two points are those of the earlier test.
#[test]
fn failed_assignments_and_domain_errors_recover_without_losing_old_values() {
    let steps = [
        same("let a = 7", "a = 7\n"),
        same("let a = 1/0", "line 2: division by zero\n"),
        same(":get a", "7\n"),
        Step::new(
            "let f = cancel (x^2-1)/(x-1)",
            "let f = (x^2-1)/(x-1)",
            Reply::Later,
        ),
        written(
            "at f; 1",
            "--var x at f; point=1",
            "line 5: evaluation point is excluded by the source domain\n",
        ),
        written("at f; 2", "--var x at f; point=2", "3\n"),
        Step::new("let b = x+", "let b = x+", Reply::Fails("Syntax")),
        same(":get b", "line 8: no binding named 'b'\n"),
        Step::new(
            "let a = divrem x; 0",
            "--var x let a = divrem x; divisor=0",
            Reply::Fails("DivisionByZero"),
        ),
        same(":get a", "7\n"),
        same(":quit", FAILED_SESSION),
    ];
    let (found, status) = replay(&steps, true, program);
    let id = "interface::repl::boundaries::failed_assignments_and_domain_errors_recover_without_losing_old_values";
    integration(id, found, (1, status));
}

#[test]
fn a_work_option_inside_a_string_is_text() {
    let steps = [
        same("let s = \"x --work 1\"", "s = \"x --work 1\"\n"),
        same(":get s", "\"x --work 1\"\n"),
        written(
            "col-len \"a --work 0\" --work 1000",
            "--work 1000 col-len \"a --work 0\"",
            "10\n",
        ),
        written(
            "col-len \"abc\" --work 0",
            "--work 0 col-len \"abc\"",
            "line 4: resource limit exceeded: work units\n",
        ),
        written(
            "let t = \"y\" --work x",
            "--work x let t = \"y\"",
            "line 5: --work requires a nonnegative u64\n",
        ),
        same(":get t", "line 6: no binding named 't'\n"),
    ];
    let (found, status) = replay(&steps, true, program);
    let id = "interface::repl::boundaries::a_work_option_inside_a_string_is_text";
    integration(id, found, (1, status));
}

#[test]
fn assignment_query_and_error_recovery() {
    let steps = [
        same("let a = 1/3", "a = 1/3\n"),
        same("a+1", "4/3\n"),
        same("let a = 1/0", "line 3: division by zero\n"),
        same(":get a", "1/3\n"),
        same("a*3", "1\n"),
        same(":get b", "line 6: no binding named 'b'\n"),
        same(":quit", FAILED_SESSION),
    ];
    let (found, status) = replay(&steps, true, prompted);
    let id = "interface::terminal::assignment_query_and_error_recovery";
    integration(id, found, (1, status));
}

#[test]
fn end_of_input_ends_the_session() {
    let id = "interface::terminal::end_of_input_ends_the_session";
    let (found, status) = replay(&[same("let a = 2", "a = 2\n")], true, prompted);
    integration(id, found, (0, status));
    let steps = [
        same("1/0", "line 1: division by zero\n"),
        same("2+2", "4\n"),
    ];
    let (found, status) = replay(&steps, true, prompted);
    integration(id, found, (1, status));
}

#[test]
fn session_commands_list_clear_and_exit() {
    let help = help();
    let steps = [
        Step::new(":help", ":help", Reply::Later),
        same(":vars", "(empty)\n"),
        same("let b = 2", "b = 2\n"),
        same("let c = b^2", "c = 4\n"),
        same(":vars", "b\nc\n"),
        same(":clear b", "cleared b\n"),
        same(":vars", "c\n"),
        same(":clear", "cleared 1 bindings\n"),
        same(":vars", "(empty)\n"),
        same(":exit", ""),
    ];
    // The help comes first and has no request of the library beside it.
    let after_help = |input: &str| {
        let mut ran = prompted(input);
        let lines: Vec<String> = ran.out.drain(..help.len()).collect();
        assert_eq!(lines, help);
        ran
    };
    let (mut found, status) = replay(&steps, true, after_help);
    // The earlier help starts with this line and lists the commands on another.
    assert!(!help.iter().any(|line| line.starts_with("Expressions: ")));
    for command in [
        ":get NAME",
        ":vars",
        ":clear [NAME]",
        ":help",
        ":quit, :exit",
    ] {
        assert!(help.iter().any(|line| line.contains(command)), "{command}");
    }
    found.push((1, Way::Help, help[0].clone()));
    let id = "interface::terminal::session_commands_list_clear_and_exit";
    integration(id, found, (0, status));
}
