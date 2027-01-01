//! Integration tests of the public entries of the value encoding: the
//! operations `encode-value`, `decode-value` and `value-digest`, the functions
//! `value_digest` and `Answer::to_value`, and the vectors of
//! `vectors/value_encoding.tsv`.
//!
//! Each vector is read, written again and hashed, once by the functions of the
//! library and once by the operations in a session. The other tests cover a
//! value of every variant of `Answer`, the texts that write no bytes, the
//! errors of malformed bytes, the values inside a decoded collection, a large
//! integer, exact limits, cancellation at every charge point, nesting on a
//! thread stack of 2 MiB and random requests.

#![allow(
    clippy::unwrap_used,
    clippy::panic,
    reason = "integration tests unwrap setup values and panic with context on failed assertions"
)]

#[path = "support/encoding_mutations.rs"]
#[allow(
    dead_code,
    reason = "the module of the mutation tests also serves the seed table"
)]
mod encoding_mutations;
#[allow(
    dead_code,
    reason = "the test support module also serves other integration test files"
)]
mod support;

use std::collections::BTreeSet;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use encoding_mutations::{SEEDS, Spelling, seeds};
use kalyx::command::{Answer, serialize};
use kalyx::context::{CancelFlag, CancelProbe, Clock, Storage};
use kalyx::encoding::{decode_value, encode_value, value_digest};
use kalyx::session::Session;
use kalyx::syntax::parse_literal;
use kalyx::value::VALUE_KINDS;
use kalyx::{
    Context, Error, ErrorKind, FaultKind, LimitField, LimitId, Limits, Outcome, Request, Settled,
    Span, Truth, execute,
};
use support::{Sequence, case};

const VECTORS: &str = include_str!("../vectors/value_encoding.tsv");
const ARCHITECTURE: &str = include_str!("../docs/architecture.md");

/// The wire tags of the kinds of a single term shape.
const SHAPES: std::ops::RangeInclusive<u8> = 0x17..=0x22;

// ---------------------------------------------------------------------------
// Helpers

fn context(limits: Limits) -> Context {
    Context::new(limits, CancelFlag::new())
}

fn wide() -> Limits {
    Limits::new()
        .with_max_work(u64::MAX)
        .with_max_nodes(1 << 40)
        .with_max_storage_bytes(1 << 40)
        .with_max_output_bytes(u64::MAX)
        .with_max_input_bytes(1 << 40)
        .with_max_exponent(1 << 21)
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

fn quoted(text: &str) -> String {
    format!("\"{text}\"")
}

fn run(operation: &str, input: &str, limits: Limits) -> Outcome {
    let mut c = context(limits);
    let outcome = execute(&Request::new(operation, "", input), &mut c);
    assert_eq!(c.retained(), Storage::ZERO);
    outcome
}

/// The outcome of `request` in `session`, whose version it gets.
fn run_in(session: &mut Session, request: Request, limits: Limits) -> Outcome {
    let request = request.with_context_version(session.version());
    let mut c = context(limits);
    let outcome = session.execute(&request, &mut c);
    assert_eq!(c.retained(), Storage::ZERO);
    outcome
}

/// Binds `name` in `session` to the value of `request`.
fn define(session: &mut Session, name: &str, request: Request) {
    let request = request.with_context_version(session.version());
    let outcome = session.define(name, &request, &mut context(wide()));
    assert!(outcome.result().is_ok(), "{name}: {:?}", outcome.result());
}

fn answer(outcome: &Outcome) -> &Answer {
    match outcome.result() {
        Ok(Settled::Value(answer)) => answer,
        other => panic!("no value: {other:?}"),
    }
}

fn error(outcome: &Outcome) -> &Error {
    match outcome.result() {
        Err(error) => error,
        other => panic!("no error: {other:?}"),
    }
}

/// The characters of an `Answer::Text`.
fn text(outcome: &Outcome) -> String {
    match answer(outcome) {
        Answer::Text(value) => value.as_text().unwrap().as_str().to_owned(),
        other => panic!("no text: {other:?}"),
    }
}

/// The output line of `outcome` without its first four fields, the kind of the
/// line and the three versions.
fn shown(outcome: &Outcome) -> String {
    let line = String::from_utf8(serialize(outcome, &mut context(wide())).unwrap()).unwrap();
    line.splitn(5, '\t').last().unwrap().to_owned()
}

fn assert_fault(outcome: &Outcome, operation: &str, kind: FaultKind, span: Option<Span>) {
    let found = error(outcome);
    assert_eq!(found.kind(), ErrorKind::Fault(kind), "{found:?}");
    assert_eq!(found.span(), span, "{found:?}");
    let frames: Vec<(&str, u64)> = found
        .frames()
        .iter()
        .map(|frame| (frame.name(), frame.operand_index()))
        .collect();
    assert_eq!(frames, [(operation, 0)]);
}

/// The name of `kind` in the column `result` of the vectors.
fn name_of(kind: ErrorKind) -> String {
    match kind {
        ErrorKind::Fault(fault) => format!("{fault:?}"),
        other => format!("{other:?}"),
    }
}

fn assert_limit(found: &Error, field: LimitField) {
    assert_eq!(found.kind(), ErrorKind::ResourceLimit, "{found:?}");
    assert_eq!(found.exceeded().unwrap().id(), &LimitId::Field(field));
}

/// One row of `vectors/value_encoding.tsv`.
struct Vector {
    id: &'static str,
    /// The bytes, as the file writes them; empty where it writes `-`.
    digits: &'static str,
    result: &'static str,
    sha256: &'static str,
}

impl Vector {
    fn is_valid(&self) -> bool {
        self.result == "ok"
    }

    fn bytes(&self) -> Vec<u8> {
        encoding_mutations::from_hex(self.digits)
    }

    /// Whether the bytes encode a value of a kind of a single term shape.
    fn is_shape(&self) -> bool {
        self.is_valid() && SHAPES.contains(&self.bytes()[1])
    }
}

fn vectors() -> Vec<Vector> {
    let mut lines = VECTORS.lines();
    assert_eq!(lines.next(), Some("id\tencoding\tresult\tsha256"));
    lines
        .map(|line| {
            let columns: Vec<&str> = line.split('\t').collect();
            let [id, encoding, result, sha256] = columns[..] else {
                panic!("a row without four columns: {line}");
            };
            Vector {
                id,
                digits: if encoding == "-" { "" } else { encoding },
                result,
                sha256,
            }
        })
        .collect()
}

// ---------------------------------------------------------------------------
// The vectors

#[test]
fn the_vector_file_has_the_rows_of_the_seed_table() {
    assert!(VECTORS.ends_with('\n') && !VECTORS.contains('\r'));
    let (vectors, seeds) = (vectors(), seeds());
    assert_eq!((vectors.len(), seeds.len()), (SEEDS, SEEDS));
    for (vector, seed) in vectors.iter().zip(&seeds) {
        assert_eq!(vector.id, seed.name);
        assert_eq!(vector.result, seed.expected, "{}", vector.id);
        assert_eq!(
            vector.digits,
            hex(&Spelling::read(seed.fields).bytes),
            "{}",
            vector.id
        );
        assert_eq!(vector.sha256 == "-", !vector.is_valid(), "{}", vector.id);
    }
    let valid = vectors.iter().filter(|vector| vector.is_valid());
    assert_eq!(valid.count(), 80);
}

#[test]
fn the_library_reproduces_every_vector() {
    for vector in vectors() {
        case(vector.id, || {
            let c = &mut context(Limits::new());
            let result = decode_value(&vector.bytes(), c);
            if !vector.is_valid() {
                assert_eq!(name_of(result.unwrap_err().kind()), vector.result);
                return;
            }
            let value = result.unwrap();
            let c = &mut context(Limits::new());
            assert_eq!(hex(&encode_value(&value, c).unwrap()), vector.digits);
            let c = &mut context(Limits::new());
            assert_eq!(hex(&value_digest(&value, c).unwrap()), vector.sha256);
            assert_eq!((c.output_used(), c.retained()), (0, Storage::ZERO));
        });
    }
}

// Every covered kind is decoded, bound to a name and encoded again. A value of
// a single term shape becomes a term, which has its own encoding.
#[test]
fn the_operations_reproduce_every_vector_in_a_session() {
    let mut kinds = BTreeSet::new();
    for vector in vectors() {
        case(vector.id, || {
            let mut session = Session::new();
            let input = quoted(vector.digits);
            let request = Request::new("decode-value", "", &input);
            let limits = if vector.is_valid() {
                wide()
            } else {
                Limits::new()
            };
            let outcome = run_in(&mut session, request.clone(), limits);
            let library = decode_value(&vector.bytes(), &mut context(limits));
            if !vector.is_valid() {
                let (found, expected) = (error(&outcome), library.unwrap_err());
                assert_eq!(found.kind(), expected.kind());
                assert_eq!(name_of(found.kind()), vector.result);
                assert_eq!(found.message(), expected.message());
                assert_eq!(found.span(), None);
                return;
            }
            let library = library.unwrap();
            kinds.insert(library.kind_name());
            let c = &mut context(wide());
            let value = answer(&outcome).to_value(c).unwrap();
            define(&mut session, "v", request);
            let encoded = text(&run_in(
                &mut session,
                Request::new("encode-value", "", "v"),
                wide(),
            ));
            let digest = text(&run_in(
                &mut session,
                Request::new("value-digest", "", "v"),
                wide(),
            ));
            if vector.is_shape() {
                assert_eq!(value.kind_name(), "term");
                assert_eq!(value.display(c).unwrap(), library.display(c).unwrap());
                assert_eq!(encoded, hex(&encode_value(&value, c).unwrap()));
                assert_ne!(encoded, vector.digits);
                assert_eq!(digest, hex(&value_digest(&value, c).unwrap()));
            } else {
                assert!(value.stored_eq(&library, c).unwrap());
                assert_eq!(
                    (encoded.as_str(), digest.as_str()),
                    (vector.digits, vector.sha256)
                );
            }
        });
    }
    // A kind that the registry gets needs a vector and an answer.
    let registered: BTreeSet<&str> = VALUE_KINDS.iter().map(|kind| kind.name()).collect();
    assert_eq!(kinds, registered);
    assert_eq!(kinds.len(), 52);
}

// ---------------------------------------------------------------------------
// What the operations read and give

/// The operands by role of a request, each its role and its text.
type Operands = &'static [(&'static str, &'static str)];

/// A kind, and a request for a value of it: the operation, the variable, the
/// input and the operands by role.
type Computed = (
    &'static str,
    &'static str,
    &'static str,
    &'static str,
    Operands,
);

/// A request for a value of each kind that an operation without a session
/// computes.
#[rustfmt::skip]
const COMPUTED: [Computed; 34] = [
    ("term", "eval", "", "1/3 + 1/6", &[]),
    ("divrem", "divrem", "x", "x^2 + 1", &[("divisor", "x - 1")]),
    ("gcdex", "gcdex", "x", "x^2 - 1", &[("right", "x - 1")]),
    ("squarefree", "squarefree", "x", "x^3 - x^2", &[]),
    ("roots", "roots", "x", "x^2 - 2", &[]),
    ("root-count", "count-roots", "x", "x^2 - 2", &[]),
    ("function-value", "fexpr", "", "1/x", &[("scope", "x: positive")]),
    ("factorization", "factor", "x", "x^2 - 1", &[]),
    ("partial-fractions", "apart", "x", "1/(x^2 - 1)", &[]),
    ("rational-function", "rat-diff", "x", "1/x", &[]),
    ("query", "ask", "", "x^2", &[("property", "nonnegative"), ("scope", "x: real")]),
    ("multivariate-ring", "poly-ring", "", "-", &[("variables", "x,y"), ("monomial_order", "lex")]),
    ("multivariate-polynomial", "mpoly", "", "x*y + 1", &[("variables", "x,y"), ("monomial_order", "lex")]),
    ("multivariate-division", "mdiv", "", "x^2*y", &[("variables", "x,y"), ("monomial_order", "lex"), ("divisor", "x")]),
    ("multivariate-factorization", "mfactor", "", "x^2 - y^2", &[("variables", "x,y"), ("monomial_order", "lex")]),
    ("series", "f-series", "x", "exp(x)", &[("center", "0"), ("order", "3")]),
    ("real-algebraic", "radical", "", "2", &[("degree", "2")]),
    ("complex-algebraic", "complex", "", "1 + i", &[]),
    ("complex-roots", "complex-roots", "x", "x^2 + 1", &[]),
    ("real-set", "interval", "", "Icc(0, 1)", &[]),
    ("relation", "ineq", "x", "x^2 < 2", &[]),
    ("number-field", "number-field", "x", "x^2 - 2", &[("embedding", "root(x^2 - 2, 1)")]),
    ("field-element", "field-element", "", "a + 1", &[("field", "field(x^2 - 2, 1)")]),
    ("precision", "precision", "", "53", &[("rounding", "nearest")]),
    ("real-ball", "ball", "", "53", &[("real_lower", "0"), ("real_upper", "1")]),
    ("complex-ball", "ball", "", "53", &[("real_lower", "0"), ("real_upper", "1"), ("imag_lower", "0"), ("imag_upper", "1")]),
    ("rounded-real", "round", "", "1/3", &[("bits", "5"), ("rounding", "nearest")]),
    ("list", "literal", "", "[1, \"a\", true]", &[]),
    ("truth", "literal", "", "true", &[]),
    ("text", "literal", "", "\"aé\"", &[]),
    ("tuple", "literal", "", "(1, 2)", &[]),
    ("record", "literal", "", "{b: 1, a: \"x\"}", &[]),
    ("map", "literal", "", "{\"k\": 1, 2: true}", &[]),
    ("iterator", "iter-range", "", "0", &[("end", "3")]),
];

/// The other kinds: one that only a session gives, and five that only an
/// encoding gives, each with its display text.
const SCOPE: (&str, &str) = ("assumption-scope", "x: positive");
const DECODED: [(&str, &str, &str); 5] = [
    ("evidence", "012420", "proved"),
    (
        "binary64",
        "014c3ff0000000000000",
        "binary64(0x3ff0000000000000)",
    ),
    ("polynomial", "014e0001ff7801ff01ff0001ff01ff", "Q:x:(1,1)"),
    (
        "user-function",
        "014a01ff660001ff01ff780702ff000301ff61050301ff780002ff01ff01ff01ff61170001ff02ff",
        "fn f(x) = a*x^2; captures: [a]",
    ),
    (
        "program",
        "014b03ff1c01ff7300ff01ff1e01ff6b1002ff0001ff01ff0002ff01ff01ff1c01ff730602ff000301ff730301ff6b1b0301ff73",
        "program { let s = 0; for k in list(1, 2) do { let s = s + k }; s }",
    ),
];

#[test]
fn an_answer_of_every_variant_is_encoded_as_the_value_that_a_session_stores() {
    let mut requests: Vec<(&str, Request)> = COMPUTED
        .iter()
        .map(|(kind, operation, variable, input, roles)| {
            let request = Request::new(operation, variable, input);
            let add =
                |request: Request, (role, text): &(&str, &str)| request.with_operand(role, text);
            (*kind, roles.iter().fold(request, add))
        })
        .collect();
    for (kind, digits, _) in DECODED {
        requests.push((kind, Request::new("decode-value", "", &quoted(digits))));
    }
    requests.push((
        SCOPE.0,
        Request::new("assumptions", "", "").with_operand("scope", SCOPE.1),
    ));
    let mut kinds = BTreeSet::new();
    for (kind, request) in requests {
        case(kind, || {
            let mut session = Session::new();
            let outcome = run_in(&mut session, request.clone(), wide());
            let c = &mut context(wide());
            let value = answer(&outcome).to_value(c).unwrap();
            assert_eq!(value.kind_name(), kind);
            kinds.insert(kind);
            let bytes = encode_value(&value, c).unwrap();
            let decoded = decode_value(&bytes, c).unwrap();
            assert!(decoded.stored_eq(&value, c).unwrap());

            define(&mut session, "v", request);
            let encoded = run_in(&mut session, Request::new("encode-value", "", "v"), wide());
            assert_eq!(text(&encoded), hex(&bytes));
            assert_eq!(c.retained(), Storage::ZERO);
        });
    }
    assert_eq!(kinds.len(), 40);
}

#[test]
fn encode_value_and_value_digest_read_any_literal() {
    for input in [
        "1/2",
        "x + sin(x)",
        "unbound",
        "\"aé\"",
        "true",
        "[1, {a: \"x\"}, (2, true)]",
        "[[], map(1: [x^2, \"\"])]",
    ] {
        case(input, || {
            let c = &mut context(wide());
            let value = parse_literal(input, c).unwrap();
            let bytes = encode_value(&value, c).unwrap();
            let digest = value_digest(&value, c).unwrap();
            let encoded = run("encode-value", input, Limits::new());
            assert_eq!(text(&encoded), hex(&bytes));
            assert_eq!(
                shown(&encoded),
                format!("text\t\"{}\"\t-\t-\n", hex(&bytes))
            );
            let hashed = run("value-digest", input, Limits::new());
            assert_eq!(text(&hashed), hex(&digest));
            assert_eq!(text(&hashed).len(), 64);

            // The text of `encode-value` is an input of `decode-value`.
            let decoded = run("decode-value", &quoted(&hex(&bytes)), Limits::new());
            let decoded = answer(&decoded).to_value(c).unwrap();
            assert!(decoded.stored_eq(&value, c).unwrap());
        });
    }
    for operation in ["encode-value", "value-digest"] {
        for (input, start, end) in [("1 +", 3, 3), ("(1", 2, 2)] {
            let outcome = run(operation, input, Limits::new());
            assert_fault(
                &outcome,
                operation,
                FaultKind::Syntax,
                Span::new(start, end),
            );
        }
    }
}

#[test]
fn decode_value_reads_lowercase_digits_from_a_string_only() {
    let fault = |input: &str, kind| {
        let outcome = run("decode-value", input, Limits::new());
        assert_fault(&outcome, "decode-value", kind, None);
        error(&outcome).message().to_owned()
    };
    let digits = "the string is not an even number of lowercase hexadecimal digits";
    for input in [
        "\"0\"",
        "\"01232\"",
        "\"01 23\"",
        "\"012F\"",
        "\"0123G1\"",
        "\"0x0123\"",
        "\"é\"",
        "\" 012301\"",
        "\"012301\\n\"",
    ] {
        assert_eq!(fault(input, FaultKind::InvalidEncoding), digits, "{input}");
    }
    // No bytes at all, and bytes that are not canonical.
    for input in ["\"\"", "\"02\"", "\"012304\"", "\"01230100\""] {
        assert_ne!(fault(input, FaultKind::InvalidEncoding), digits, "{input}");
    }
    for input in ["1", "0123", "[\"012301\"]", "x + 1", "(ab12)", "true"] {
        fault(input, FaultKind::Unsupported);
    }
    fault("ab12", FaultKind::UnknownSymbol);
    // An encoding without its quotes is no name, since it begins with digits.
    fault("012420", FaultKind::Unsupported);
    let bare = run("decode-value", "014403ff616263", Limits::new());
    assert_fault(&bare, "decode-value", FaultKind::Syntax, Span::new(6, 7));

    let mut session = Session::new();
    define(&mut session, "ab12", Request::new("encode-value", "", "5"));
    let outcome = run_in(
        &mut session,
        Request::new("decode-value", "", "ab12"),
        wide(),
    );
    assert_eq!(shown(&outcome), "5\n");
}

// A decoded collection can hold values of kinds that no other operation gives:
// those of a single term shape, evidence, binary64 numbers and polynomials.
#[test]
fn every_part_of_a_decoded_list_can_be_taken_out() {
    let mut parts: Vec<Vec<u8>> = Vec::new();
    for tag in SHAPES {
        let of_tag = |vector: &Vector| vector.is_shape() && vector.bytes()[1] == tag;
        let vector = vectors().into_iter().find(of_tag).unwrap();
        parts.push(vector.bytes()[1..].to_vec());
    }
    for (_, digits, _) in DECODED {
        parts.push(encoding_mutations::from_hex(digits)[1..].to_vec());
    }
    let count = u8::try_from(parts.len()).unwrap();
    let bytes = [vec![0x01, 0x45, count, 0xFF], parts.concat()].concat();
    let mut session = Session::new();
    let list = Request::new("decode-value", "", &quoted(&hex(&bytes)));
    define(&mut session, "xs", list);
    for (position, part) in parts.iter().enumerate() {
        let taken =
            Request::new("col-elem", "", "xs").with_operand("position", &position.to_string());
        let outcome = run_in(&mut session, taken, wide());
        let c = &mut context(wide());
        let alone = decode_value(&[&[0x01], part.as_slice()].concat(), c).unwrap();
        match position.checked_sub(12) {
            None => match answer(&outcome) {
                Answer::Term(term) => {
                    assert_eq!(term.display(c).unwrap(), alone.display(c).unwrap());
                }
                other => panic!("{position}: {other:?}"),
            },
            Some(other) => {
                let (kind, _, display) = DECODED[other];
                assert_eq!(shown(&outcome), format!("{kind}\t{display}\t-\t-\n"));
            }
        }
    }

    // The same from a record and a map: {a: 1, b: proved} and {1: proved}.
    let decoded = [
        ("r", "014702ff01ff61170001ff01ff01ff622420"),
        ("m", "014801ff010001ff2420"),
    ];
    for (name, digits) in decoded {
        define(
            &mut session,
            name,
            Request::new("decode-value", "", &quoted(digits)),
        );
    }
    for (operation, input, role, text, expected) in [
        ("col-field", "r", "field", "a", "1\n"),
        ("col-field", "r", "field", "b", "evidence\tproved\t-\t-\n"),
        ("col-lookup", "m", "key", "1", "evidence\tproved\t-\t-\n"),
    ] {
        let taken = Request::new(operation, "", input).with_operand(role, text);
        let outcome = run_in(&mut session, taken, wide());
        assert_eq!(shown(&outcome), expected, "{operation} {input} {text}");
    }

    // The list [1] with its element under the kind `number`, which looks like
    // the list that a literal writes and is another value.
    let list = Request::new("decode-value", "", "\"014501ff170001ff01ff\"");
    define(&mut session, "ys", list);
    let equal = Request::new("col-equal", "", "ys").with_operand("right", "[1]");
    let outcome = run_in(&mut session, equal, wide());
    assert!(matches!(answer(&outcome), Answer::Truth(Truth::False)));
    let shown_list = run_in(&mut session, Request::new("literal", "", "ys"), wide());
    assert_eq!(shown(&shown_list), "list\tlist(1)\t-\t-\n");
}

// `Answer::Binary64Value` comes from the decoder only, and the table of the
// architecture names the three operations as callers of the encoding.
#[test]
fn the_operations_run_the_encoder_and_the_strict_decoder() {
    let decoded = run("decode-value", "\"014c3ff0000000000000\"", Limits::new());
    let Answer::Binary64Value(scalar) = answer(&decoded) else {
        panic!("no binary64 number");
    };
    assert_eq!(scalar.to_bits(), 1.0_f64.to_bits());
    let value = answer(&decoded).to_value(&mut context(wide())).unwrap();
    assert_eq!(value.as_binary64(), Some(*scalar));
    let row = ARCHITECTURE
        .lines()
        .find(|line| line.contains("(components/encoding/contract.md)") && line.starts_with('|'))
        .unwrap();
    for operation in ["`encode-value`", "`decode-value`", "`value-digest`"] {
        assert!(row.contains(operation), "{operation}: {row}");
    }
}

// ---------------------------------------------------------------------------
// Limits

// The digits are output only when they are written as a line.
#[test]
fn an_encoding_without_a_line_is_still_an_answer() {
    let input = quoted(&"a".repeat(600));
    let limits = Limits::new().with_max_output_bytes(1_000);
    let mut c = context(limits);
    let outcome = execute(&Request::new("encode-value", "", &input), &mut c);
    assert_eq!(text(&outcome).len(), 2 * 605);
    assert_eq!(c.output_used(), 0);
    assert_limit(
        &serialize(&outcome, &mut c).unwrap_err(),
        LimitField::OutputBytes,
    );

    // The bytes themselves must fit, as for the functions of the library.
    let short = limits.with_max_output_bytes(604);
    assert_limit(
        error(&run("encode-value", &input, short)),
        LimitField::OutputBytes,
    );
    let outcome = run("encode-value", &input, limits.with_max_output_bytes(605));
    assert!(outcome.result().is_ok());
}

// The longest string whose encoding the default limits let a request write as a
// line; the contract states the number.
#[test]
fn the_default_limits_bound_the_encoding_that_a_line_holds() {
    let fits = |length: usize| {
        let mut c = context(Limits::new());
        let input = quoted(&"a".repeat(length));
        let outcome = execute(&Request::new("encode-value", "", &input), &mut c);
        outcome.result().is_ok() && serialize(&outcome, &mut c).is_ok()
    };
    let (mut low, mut high) = (1, 1 << 16);
    while low + 1 < high {
        let middle = low + (high - low) / 2;
        if fits(middle) {
            low = middle;
        } else {
            high = middle;
        }
    }
    let contract = include_str!("../docs/components/encoding/contract.md");
    let value = parse_literal(&quoted(&"a".repeat(low)), &mut context(wide())).unwrap();
    let encoded = encode_value(&value, &mut context(wide())).unwrap().len();
    let stated = format!("a string of {low} bytes, and its encoding has {encoded} bytes");
    assert!(contract.contains(&stated), "the contract states {stated}");
}

// The charges follow the length of a number, whatever its conversion takes.
#[test]
fn a_number_of_a_million_bits_round_trips_for_linear_charges() {
    let work = |bits: u64| {
        // A number of exactly `bits` bits; building the sum needs more room.
        let source = format!("2^{} + 12345", bits - 1);
        let roomy = &mut context(wide().with_max_integer_bits(bits + 64));
        let value = parse_literal(&source, roomy).unwrap();
        let limits = wide().with_max_integer_bits(bits);
        let encoder = &mut context(limits);
        let bytes = encode_value(&value, encoder).unwrap();
        let decoder = &mut context(limits);
        let decoded = decode_value(&bytes, decoder).unwrap();
        assert!(decoded.stored_eq(&value, &mut context(limits)).unwrap());
        assert!(8 * bytes.len() as u64 > bits);
        let short = limits.with_max_integer_bits(bits - 1);
        let error = encode_value(&value, &mut context(short)).unwrap_err();
        assert_limit(&error, LimitField::IntegerBits);
        let error = decode_value(&bytes, &mut context(short)).unwrap_err();
        assert_limit(&error, LimitField::IntegerBits);
        (encoder.work_used(), decoder.work_used())
    };
    let (half, whole) = (work(500_000), work(1_000_000));
    for (half, whole) in [(half.0, whole.0), (half.1, whole.1)] {
        assert!(whole <= 2 * half && half < 500_000, "{half} and {whole}");
    }
}

#[derive(Clone)]
struct Still;

impl Clock for Still {
    fn now(&mut self) -> u64 {
        0
    }

    fn fork(&self) -> Box<dyn Clock> {
        Box::new(self.clone())
    }
}

/// Cancels after a number of polls, which it counts.
#[derive(Clone)]
struct Probe {
    polls: Arc<AtomicU64>,
    last: u64,
}

impl Probe {
    fn after(last: u64) -> Self {
        let polls = Arc::new(AtomicU64::new(0));
        Self { polls, last }
    }
}

impl CancelProbe for Probe {
    fn is_cancelled(&mut self) -> bool {
        self.polls.fetch_add(1, Ordering::SeqCst) >= self.last
    }

    fn fork(&self) -> Box<dyn CancelProbe> {
        Box::new(self.clone())
    }
}

/// A limit, and how to set it.
type Setter = (LimitField, fn(Limits, u64) -> Limits);

/// Checks that `run` passes with exactly the work and the storage that it
/// needs and fails with one less, that it ends at every one of its polls when
/// it is cancelled there, and that no run leaves anything reserved.
fn assert_boundaries(mut run: impl FnMut(&mut Context) -> kalyx::Result<()>) {
    let mut with = |limits: Limits| {
        let mut c = context(limits);
        let result = run(&mut c);
        assert_eq!(c.retained(), Storage::ZERO);
        result.map(|()| c.work_used())
    };
    let work = with(wide()).unwrap();
    assert!(with(wide().with_max_work(work)).is_ok());
    let short = with(wide().with_max_work(work - 1)).unwrap_err();
    assert_limit(&short, LimitField::Work);
    let fields: [Setter; 2] = [
        (LimitField::Nodes, Limits::with_max_nodes),
        (LimitField::StorageBytes, Limits::with_max_storage_bytes),
    ];
    for (field, set) in fields {
        let (mut low, mut high) = (0, 1_u64 << 20);
        assert!(with(set(wide(), high)).is_ok(), "{field:?}");
        while low + 1 < high {
            let middle = low + (high - low) / 2;
            if with(set(wide(), middle)).is_ok() {
                high = middle;
            } else {
                low = middle;
            }
        }
        assert_limit(&with(set(wide(), low)).unwrap_err(), field);
    }

    let mut until = |last: u64| {
        let probe = Probe::after(last);
        let mut c = Context::with_observers(wide(), Box::new(Still), Box::new(probe.clone()));
        let result = run(&mut c);
        assert_eq!(c.retained(), Storage::ZERO);
        (result, probe.polls.load(Ordering::SeqCst))
    };
    let (result, polls) = until(u64::MAX);
    assert!(result.is_ok() && polls > 0);
    for last in 0..polls {
        let error = until(last).0.unwrap_err();
        assert_eq!(error.kind(), ErrorKind::Cancelled, "{last} of {polls}");
    }
    assert!(until(polls).0.is_ok());

    let mut late = context(wide()).with_deadline(0);
    let error = run(&mut late).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::DeadlineExceeded);
}

const NESTED: &str = "[1, {a: \"x\"}, (2, true)]";

fn executed(request: &Request, c: &mut Context) -> kalyx::Result<()> {
    execute(request, c).into_result().map(drop)
}

#[test]
fn each_operation_observes_exact_limits_and_every_cancellation() {
    let encoded = |input: &str| quoted(&text(&run("encode-value", input, wide())));
    let root = vectors()
        .into_iter()
        .find(|vector| vector.id == "real-algebraic")
        .unwrap();
    for (operation, input) in [
        ("encode-value", "1/2".to_owned()),
        ("encode-value", NESTED.to_owned()),
        ("decode-value", encoded("1/2")),
        ("decode-value", encoded(NESTED)),
        ("decode-value", quoted(root.digits)),
        ("value-digest", "\"aé\"".to_owned()),
        ("value-digest", NESTED.to_owned()),
    ] {
        case(format!("{operation} {input}"), || {
            let request = Request::new(operation, "", &input);
            assert_boundaries(|c| executed(&request, c));
        });
    }
}

#[test]
fn a_bound_value_is_encoded_within_exact_limits_and_leaves_its_session_alone() {
    let mut session = Session::new();
    define(&mut session, "r", Request::new("roots", "x", "x^2 - 2"));
    let before = session.version();
    let request = Request::new("encode-value", "", "r").with_context_version(before);
    assert_boundaries(|c| session.execute(&request, c).into_result().map(drop));
    assert_eq!((session.version(), session.len()), (before, 1));
}

#[test]
fn the_library_entries_observe_exact_limits_and_every_cancellation() {
    let roots = execute(&Request::new("roots", "x", "x^2 - 2"), &mut context(wide()));
    let list = run("literal", NESTED, wide());
    for answer in [answer(&roots), answer(&list)] {
        assert_boundaries(|c| answer.to_value(c).map(drop));
    }
    let value = parse_literal(NESTED, &mut context(wide())).unwrap();
    assert_boundaries(|c| value_digest(&value, c).map(drop));
}

#[test]
fn values_of_the_greatest_depth_pass_on_a_stack_of_two_mib() {
    let check = || {
        let of_id = |id: &str| vectors().into_iter().find(|v| v.id == id).unwrap();
        let (deep, deeper) = (of_id("lists-of-depth-128"), of_id("lists-of-depth-129"));
        let mut session = Session::new();
        let request = Request::new("decode-value", "", &quoted(deep.digits));
        define(&mut session, "v", request);
        for (operation, expected) in [("encode-value", deep.digits), ("value-digest", deep.sha256)]
        {
            let outcome = run_in(&mut session, Request::new(operation, "", "v"), wide());
            assert_eq!(text(&outcome), expected);
        }
        let outcome = run("decode-value", &quoted(deeper.digits), wide());
        assert_limit(error(&outcome), LimitField::Depth);

        // A literal is encoded exactly when it can be read.
        let mut read = BTreeSet::new();
        for depth in 120..=132 {
            let input = format!("{}{}", "[".repeat(depth), "]".repeat(depth));
            let fits = run("literal", &input, wide()).result().is_ok();
            read.insert(fits);
            for operation in ["encode-value", "value-digest"] {
                let outcome = run(operation, &input, wide());
                assert_eq!(outcome.result().is_ok(), fits, "{operation} {depth}");
                if !fits {
                    assert_limit(error(&outcome), LimitField::Depth);
                }
            }
        }
        assert_eq!(read.len(), 2);
    };
    let thread = std::thread::Builder::new().stack_size(2 << 20);
    thread.spawn(check).unwrap().join().unwrap();
}

// ---------------------------------------------------------------------------
// Random requests

/// A random literal of at most `depth` levels, now and then with an error.
fn random_literal(sequence: &mut Sequence, depth: u32) -> String {
    let nested = |sequence: &mut Sequence| {
        let count = sequence.index(4);
        let parts: Vec<String> = (0..count)
            .map(|_| random_literal(sequence, depth - 1))
            .collect();
        parts
    };
    let choices = if depth == 0 { 7 } else { 11 };
    match sequence.index(choices) {
        0 => sequence.next_in(-1_000, 1_000).to_string(),
        1 => format!("{}/{}", sequence.next(), 1 + sequence.index(99)),
        2 => "x^2 + sin(y)".to_owned(),
        3 => (*sequence.pick(&["true", "false", "name", "pi"])).to_owned(),
        4 => (*sequence.pick(&["\"\"", "\"aé\"", "\"\\n\"", "\"0123\""])).to_owned(),
        5 => "root(x^2 - 2, 1)".to_owned(),
        6 => (*sequence.pick(&["1/0", "(", "\"open", "x +", "@", "-3"])).to_owned(),
        7 | 8 => format!("[{}]", nested(sequence).join(", ")),
        9 => format!("tuple({})", nested(sequence).join(", ")),
        _ => {
            let entry = |(index, part): (usize, &String)| format!("k{index}: {part}");
            let entries: Vec<String> = nested(sequence).iter().enumerate().map(entry).collect();
            format!("record({})", entries.join(", "))
        }
    }
}

/// The digits of a vector with at most three of them replaced or the end cut.
fn random_digits(sequence: &mut Sequence, vectors: &[Vector]) -> String {
    let mut digits = sequence.pick(vectors).digits.to_owned();
    for _ in 0..sequence.index(4) {
        if digits.is_empty() {
            break;
        }
        let at = sequence.index(digits.len());
        if sequence.index(8) == 0 {
            digits.truncate(at);
        } else {
            let digit = *sequence.pick(&[
                "0", "1", "2", "3", "4", "5", "6", "7", "8", "9", "a", "b", "c", "d", "e", "f", "G",
            ]);
            digits.replace_range(at..=at, digit);
        }
    }
    digits
}

#[test]
fn three_thousand_random_requests_give_a_value_or_a_known_error() {
    let vectors = vectors();
    let sequence = &mut Sequence::new(0x5EED_0000_0005_0301);
    for operation in ["encode-value", "decode-value", "value-digest"] {
        let (mut values, mut errors) = (0, 0);
        for _ in 0..1_000 {
            let input = match operation {
                "decode-value" => quoted(&random_digits(sequence, &vectors)),
                _ => random_literal(sequence, 3),
            };
            let request = Request::new(operation, "", &input);
            let lines = [(); 2].map(|()| {
                let mut c = context(Limits::new());
                let outcome = execute(&request, &mut c);
                assert_eq!(c.retained(), Storage::ZERO);
                match outcome.result() {
                    Ok(Settled::Value(_)) => values += 1,
                    Ok(other) => panic!("{input}: {other:?}"),
                    Err(error) => {
                        let internal = ErrorKind::Fault(FaultKind::Internal);
                        assert_ne!(error.kind(), internal, "{operation} {input}");
                        errors += 1;
                    }
                }
                serialize(&outcome, &mut context(wide())).unwrap()
            });
            assert_eq!(lines[0], lines[1], "{operation} {input}");
        }
        assert!(
            values > 200 && errors > 200,
            "{operation}: {values}, {errors}"
        );
    }
}
