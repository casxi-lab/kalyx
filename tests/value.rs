//! Public integration tests for `kalyx::value`:
//! - P0 display determinism, output-byte bounds, and display-grammar read-back
//!   for `iterator` (`0x49`), `user-function` (`0x4A`), `binary64` (`0x4C`),
//!   `random-stream` (`0x4D`) and `polynomial` (`0x4E`), and the first two with
//!   input-grammar read-back for `program` (`0x4B`) and `assumption-scope`
//!   (`0x4F`).
//! - Shared resource-bounding tests covering the 6 representative inputs
//!   (`Term`, `Truth`, `ErasedPolynomial` over `Q[x]`, `ErasedPolynomial` over
//!   `F_p[x]`, `Binary64Value`, and a deep wrapped value) across `construct`,
//!   `clone`, and `compare`, including exact/exact-minus-1 limits,
//!   cancellation at every charge point `1..=K`, rollback / `retained()`
//!   invariance, 2 MiB stack safety, fake-clock deadlines, and 256 seeded
//!   random inputs with zero panics.

#![allow(
    clippy::expect_used,
    clippy::unwrap_used,
    clippy::panic,
    reason = "integration tests unwrap expected outcomes and panic on mismatch"
)]

use core::any::Any;
use std::collections::BTreeMap;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};

#[allow(
    dead_code,
    reason = "shared seeded sequence helper for integration tests"
)]
mod support;

use kalyx::algebra::factor_univariate;
use kalyx::assumptions::{Assumptions, Property};
use kalyx::binary64::Binary64;
use kalyx::coefficient::{
    CoefficientRing, Integers, NumberField, PrimeField, Rationals, ResidueRing,
};
use kalyx::context::{CancelFlag, CancelProbe, Clock, Storage, StorageCost};
use kalyx::encoding::{decode_value, encode_value};
use kalyx::number::{Integer, Rational};
use kalyx::polynomial::PolynomialRing;
use kalyx::program::UserFunction;
use kalyx::random::RandomStream;
use kalyx::session::Session;
use kalyx::syntax::{
    UserCallTable, parse_literal, parse_program, parse_scope, parse_user_function,
};
use kalyx::term::Term;
use kalyx::value::{
    AtomPayload, BINARY64_DISPLAY_BYTES, BINARY64_STORAGE, Binary64Value, ErasedPolynomial,
    IteratorValue, KIND_BINARY64, KIND_POLYNOMIAL, KindDescriptor, List, Map, MapKey, Record, Text,
    Tuple, Value, find_kind, is_finite_bits, truth_from_bool,
};
use kalyx::{
    Context, ErrorKind, FaultKind, LimitField, LimitId, LimitScope, Limits, Request, Settled,
    Truth, parse,
};
use support::Sequence;

fn ctx(limits: Limits) -> Context {
    Context::new(limits, CancelFlag::new())
}

fn make_number_field(
    poly_text: &str,
    embedding: Option<u64>,
    context: &mut Context,
) -> NumberField {
    let qx = PolynomialRing::new(Rationals, "x", context).unwrap();
    let term = parse(poly_text, context).unwrap();
    let poly = qx.expand(&term, context).unwrap();
    let Settled::Value(fac) = factor_univariate(&qx, &poly, context).unwrap() else {
        panic!("expected clean factorization for {poly_text}");
    };
    let cert = fac.factors()[0].certificate();
    match embedding {
        Some(idx) => NumberField::with_embedding(cert, idx, context).unwrap(),
        None => NumberField::new(cert, context).unwrap(),
    }
}

/// Deterministic counting cancellation probe: counts every `is_cancelled()`
/// poll and optionally triggers cancellation on the `cancel_on`-th call
/// (1-based).
#[derive(Clone)]
struct CountingCancelProbe {
    polls: Arc<AtomicUsize>,
    cancel_on: Option<usize>,
}

impl CountingCancelProbe {
    fn new(cancel_on: Option<usize>) -> (Self, Arc<AtomicUsize>) {
        let polls = Arc::new(AtomicUsize::new(0));
        (
            Self {
                polls: Arc::clone(&polls),
                cancel_on,
            },
            polls,
        )
    }
}

impl CancelProbe for CountingCancelProbe {
    fn is_cancelled(&mut self) -> bool {
        let count = self.polls.fetch_add(1, Ordering::SeqCst) + 1;
        self.cancel_on.is_some_and(|at| count >= at)
    }

    fn fork(&self) -> Box<dyn CancelProbe> {
        Box::new(self.clone())
    }
}

/// Deterministic fake clock advancing by `step` nanoseconds on every `now()`
/// reading from `current`.
#[derive(Clone)]
struct FakeClock {
    current: Arc<AtomicU64>,
    step: u64,
}

impl FakeClock {
    fn new(start: u64, step: u64) -> (Self, Arc<AtomicU64>) {
        let current = Arc::new(AtomicU64::new(start));
        (
            Self {
                current: Arc::clone(&current),
                step,
            },
            current,
        )
    }
}

impl Clock for FakeClock {
    fn now(&mut self) -> u64 {
        self.current.fetch_add(self.step, Ordering::SeqCst)
    }

    fn fork(&self) -> Box<dyn Clock> {
        Box::new(self.clone())
    }
}

/// Deep explicit-stack chain payload for deep-value resource-bounding and
/// 2 MiB stack tests.
#[derive(Debug)]
struct DeepChainNode {
    level: u64,
    next: Option<Box<DeepChainNode>>,
}

impl Drop for DeepChainNode {
    fn drop(&mut self) {
        let mut cursor = self.next.take();
        while let Some(mut node) = cursor {
            cursor = node.next.take();
        }
    }
}

#[derive(Debug)]
struct DeepChainAtom {
    depth: usize,
    root: DeepChainNode,
}

impl DeepChainAtom {
    fn new(depth: usize) -> Self {
        let mut node = DeepChainNode {
            level: 0,
            next: None,
        };
        for level in 1..=depth {
            node = DeepChainNode {
                level: level as u64,
                next: Some(Box::new(node)),
            };
        }
        Self { depth, root: node }
    }
}

impl Clone for DeepChainAtom {
    fn clone(&self) -> Self {
        Self::new(self.depth)
    }
}

impl AtomPayload for DeepChainAtom {
    fn write_display(&self, out: &mut String, context: &mut Context) -> kalyx::Result<()> {
        let text = format!("chain({})", self.depth);
        context.charge_output(text.len() as u64)?;
        out.push_str(&text);
        Ok(())
    }

    fn atom_storage(&self) -> Storage {
        let nodes = (self.depth + 1) as u64;
        Storage::new(nodes, nodes.saturating_mul(8))
    }

    fn clone_box(&self) -> Box<dyn AtomPayload> {
        Box::new(self.clone())
    }

    fn stored_eq(&self, other: &dyn AtomPayload, context: &mut Context) -> kalyx::Result<bool> {
        let Some(rhs) = other.as_any().downcast_ref::<Self>() else {
            return Ok(false);
        };
        let mut left = Some(&self.root);
        let mut right = Some(&rhs.root);
        while let (Some(l), Some(r)) = (left, right) {
            context.charge(1)?;
            if l.level != r.level {
                return Ok(false);
            }
            left = l.next.as_deref();
            right = r.next.as_deref();
        }
        Ok(left.is_none() && right.is_none())
    }

    fn value_equal(&self, other: &dyn AtomPayload, context: &mut Context) -> kalyx::Result<Truth> {
        Ok(truth_from_bool(self.stored_eq(other, context)?))
    }

    fn as_any(&self) -> &dyn Any {
        self
    }
}

// ---------------------------------------------------------------------------
// Display determinism, output-byte bounds, and display-grammar read-back
// (referenced by `docs/semantics.md#value-kinds` for `binary64`, `random-stream`
// and `polynomial`)
// ---------------------------------------------------------------------------

#[test]
fn binary64_value_display_determinism_and_output_bounds() {
    let bit_cases: [(u64, &str); 6] = [
        (0x0000_0000_0000_0000, "binary64(0x0000000000000000)"),
        (0x8000_0000_0000_0000, "binary64(0x8000000000000000)"),
        (0x3ff8_0000_0000_0000, "binary64(0x3ff8000000000000)"),
        (0x3fb9_9999_9999_999a, "binary64(0x3fb999999999999a)"),
        (0x0000_0000_0000_0001, "binary64(0x0000000000000001)"),
        (0x7fef_ffff_ffff_ffff, "binary64(0x7fefffffffffffff)"),
    ];

    for (bits, expected) in bit_cases {
        let mut c1 = ctx(Limits::new());
        let a = Binary64Value::from_bits(bits, &mut c1).unwrap();
        let text_a = a.display(&mut c1).unwrap();

        let mut c2 = ctx(Limits::new());
        let b = Binary64Value::from_scalar(Binary64::from_bits(bits), &mut c2).unwrap();
        let text_b = b.display(&mut c2).unwrap();

        assert_eq!(text_a, expected);
        assert_eq!(text_b, expected);
        assert_eq!(text_a.len(), BINARY64_DISPLAY_BYTES);
        assert_eq!(c1.output_used(), BINARY64_DISPLAY_BYTES as u64);
        assert_eq!(c2.output_used(), BINARY64_DISPLAY_BYTES as u64);

        // Exact max_output_bytes succeeds; exact-minus-1 fails with 0 partial output.
        let mut exact = ctx(Limits::new().with_max_output_bytes(BINARY64_DISPLAY_BYTES as u64));
        assert_eq!(a.display(&mut exact).unwrap(), expected);
        assert_eq!(exact.output_used(), BINARY64_DISPLAY_BYTES as u64);

        for cap in [0_u64, 14, (BINARY64_DISPLAY_BYTES as u64) - 1] {
            let mut tight = ctx(Limits::new().with_max_output_bytes(cap));
            let err = a.display(&mut tight).unwrap_err();
            assert_eq!(err.kind(), ErrorKind::ResourceLimit);
            assert_eq!(
                err.exceeded().unwrap().id(),
                &LimitId::Field(LimitField::OutputBytes)
            );
            assert_eq!(tight.output_used(), 0);

            let mut out = String::new();
            let mut tight_w = ctx(Limits::new().with_max_output_bytes(cap));
            let err_w = a.write_display(&mut out, &mut tight_w).unwrap_err();
            assert_eq!(err_w.kind(), ErrorKind::ResourceLimit);
            assert!(out.is_empty());
        }
    }
}

#[test]
fn binary64_value_display_grammar_parses_back() {
    fn parse_binary64_display(text: &str, context: &mut Context) -> Option<Binary64Value> {
        let hex = text.strip_prefix("binary64(0x")?.strip_suffix(')')?;
        if hex.len() != 16
            || !hex
                .bytes()
                .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
        {
            return None;
        }
        let bits = u64::from_str_radix(hex, 16).ok()?;
        Binary64Value::from_bits(bits, context).ok()
    }

    let mut c = ctx(Limits::new());
    for bits in [
        0x0000_0000_0000_0000_u64,
        0x8000_0000_0000_0000_u64,
        0x3ff0_0000_0000_0000_u64,
        0x3ff8_0000_0000_0000_u64,
        0x3fb9_9999_9999_999a_u64,
        0x0000_0000_0000_0001_u64,
        0xffef_ffff_ffff_ffff_u64,
    ] {
        let orig = Binary64Value::from_bits(bits, &mut c).unwrap();
        let text = orig.display(&mut c).unwrap();
        let parsed = parse_binary64_display(&text, &mut c).expect("valid binary64 display");
        assert_eq!(parsed, orig);
        assert_eq!(parsed.to_bits(), bits);
    }

    // Non-finite patterns and uppercase/short hex are rejected by the grammar.
    assert!(parse_binary64_display("binary64(0x7ff0000000000000)", &mut c).is_none());
    assert!(parse_binary64_display("binary64(0xfff0000000000000)", &mut c).is_none());
    assert!(parse_binary64_display("binary64(0x7ff8000000000000)", &mut c).is_none());
    assert!(parse_binary64_display("binary64(0x3FF8000000000000)", &mut c).is_none());
    assert!(parse_binary64_display("binary64(0x0)", &mut c).is_none());
}

// The seed 42 gives the same text in every run, and so does a stream that was
// read from its encoding in place of being forked from its root.
#[test]
fn random_stream_display_determinism_and_output_bounds() {
    let c = &mut ctx(Limits::new());
    let seeded = |c: &mut Context| {
        let stream = RandomStream::from_seed(&Integer::from(42_i64), c).unwrap();
        Value::from_random_stream(stream, c).unwrap()
    };
    let (first, second) = (seeded(c), seeded(c));
    let root = "random-stream(chacha20, \
                key=0xc6f4e2dd40950b7ab9330441fa9e09451fec26b7227544b20910de3c50c18aaf, \
                counter=0, path=[])";
    check_value_display(&first, &second, root);

    let fork = first.as_random_stream().unwrap().fork(1, c).unwrap();
    let fork = fork.fork(2, c).unwrap();
    let fork = Value::from_random_stream(fork, c).unwrap();
    let bytes = encode_value(&fork, c).unwrap();
    let decoded = decode_value(&bytes, c).unwrap();
    let text = "random-stream(chacha20, \
                key=0x19c20f6a42790e3ca4d059c816bd8f42c3d02540035d51edb7b69fe958381296, \
                counter=0, path=[1, 2])";
    check_value_display(&fork, &decoded, text);
}

/// The fields of the text of a random stream: the key, the counter and the
/// path.
type StreamText = ([u8; 32], u64, Vec<u64>);

/// Reads the text of a random stream: lowercase digits, no leading zero and
/// nothing left out.
fn parse_stream_display(text: &str) -> Option<StreamText> {
    let number = |digits: &str| -> Option<u64> {
        let value: u64 = digits.parse().ok()?;
        (value.to_string() == digits).then_some(value)
    };
    let fields = text.strip_prefix("random-stream(chacha20, key=0x")?;
    let (key, rest) = fields.split_once(", counter=")?;
    let (counter, rest) = rest.split_once(", path=[")?;
    let labels = rest.strip_suffix("])")?;
    let lowercase = |b: u8| b.is_ascii_digit() || (b'a'..=b'f').contains(&b);
    if key.len() != 64 || !key.bytes().all(lowercase) {
        return None;
    }
    let mut bytes = [0; 32];
    for (index, byte) in bytes.iter_mut().enumerate() {
        *byte = u8::from_str_radix(&key[2 * index..2 * index + 2], 16).ok()?;
    }
    let path = match labels {
        "" => Vec::new(),
        labels => labels.split(", ").map(number).collect::<Option<_>>()?,
    };
    Some((bytes, number(counter)?, path))
}

#[test]
fn random_stream_display_grammar_parses_back() {
    let c = &mut ctx(Limits::new());
    let mut sequence = Sequence::new(0x5712_0002);
    for _ in 0..64 {
        let seed = Integer::from(sequence.next_in(i64::MIN / 4, i64::MAX / 4));
        let mut stream = RandomStream::from_seed(&seed, c).unwrap();
        for _ in 0..sequence.index(4) {
            stream = stream
                .fork(sequence.next() >> sequence.index(64), c)
                .unwrap();
        }
        for _ in 0..sequence.index(4) {
            stream = stream.next_block(c).unwrap().stream;
        }
        let (key, counter, path) = parse_stream_display(&stream.display(c).unwrap()).unwrap();
        assert_eq!((&key, counter), (stream.key(), stream.counter()));
        assert_eq!(path, stream.fork_path());
    }
    for text in [
        "random-stream(chacha20, key=0x00, counter=0, path=[])",
        "random-stream(chacha20, counter=0, path=[])",
    ] {
        assert_eq!(parse_stream_display(text), None, "{text}");
    }
}

/// Checks the display of one value built in two ways: the same bytes in two
/// runs and for both, output charged by the byte, and no text when the output
/// is one byte or half of it too long.
fn check_value_display(first: &Value, second: &Value, expected: &str) {
    let length = expected.len() as u64;
    for value in [first, first, second] {
        let mut context = ctx(Limits::new());
        assert_eq!(value.display(&mut context).unwrap(), expected);
        assert_eq!(context.output_used(), length);
        let mut exact = ctx(Limits::new().with_max_output_bytes(length));
        assert_eq!(value.display(&mut exact).unwrap(), expected);
        for cap in [0, length / 2, length - 1] {
            let mut tight = ctx(Limits::new().with_max_output_bytes(cap));
            let error = value.display(&mut tight).unwrap_err();
            assert_eq!(error.kind(), ErrorKind::ResourceLimit);
            assert_eq!(
                error.exceeded().unwrap().id(),
                &LimitId::Field(LimitField::OutputBytes)
            );
            assert!(tight.output_used() <= cap);
        }
    }
}

fn integer_value(n: i64, context: &mut Context) -> Value {
    let term = Term::number(Rational::from(n), context).unwrap();
    Value::from_term(term, context).unwrap()
}

fn text_value(text: &str, context: &mut Context) -> Value {
    let text = Text::new(text, context).unwrap();
    Value::from_text(text, context).unwrap()
}

#[test]
fn text_value_display_determinism_and_output_bounds() {
    let c = &mut ctx(Limits::new());
    let source = "q\"b\\n\nr\rt\tc\u{1}d\u{7f}e\u{85}é😀";
    let whole = text_value(source, c);
    // The same string as a slice of a longer one and as a concatenation.
    let sliced = text_value(&format!("é{source}é"), c);
    let count = sliced.length(c).unwrap();
    let sliced = sliced.slice(1, count - 1, c).unwrap();
    let left = whole.slice(0, 5, c).unwrap();
    let right = whole.slice(5, count - 2, c).unwrap();
    let joined = left.concatenate(&right, c).unwrap();
    let expected = r#""q\"b\\n\nr\rt\tc\u{1}d\u{7f}e\u{85}é😀""#;
    assert_eq!(expected.len(), 43);
    check_value_display(&whole, &sliced, expected);
    check_value_display(&whole, &joined, expected);
    let empty = text_value("", c);
    check_value_display(&empty, &whole.slice(3, 3, c).unwrap(), "\"\"");
}

/// `scope` as a value of its own.
fn scope_value(scope: Assumptions, context: &mut Context) -> Value {
    let kind = find_kind("assumption-scope").unwrap();
    Value::from_atom(kind, scope, context).unwrap()
}

#[test]
fn assumption_scope_display_determinism_and_output_bounds() {
    let c = &mut ctx(Limits::new());
    let mut facts = [
        ("y", Property::Real, false),
        ("x", Property::Integer, false),
        ("x", Property::Positive, true),
        ("alpha", Property::Nonzero, true),
    ];
    let make = |facts: &[(&str, Property, bool)], c: &mut Context| {
        let scope = facts
            .iter()
            .fold(Assumptions::new(), |scope, (name, property, holds)| {
                scope.with(name, *property, *holds, c).unwrap()
            });
        scope_value(scope, c)
    };
    let forward = make(&facts, c);
    facts.reverse();
    let reversed = make(&facts, c);
    let expected = "alpha: nonzero, x: positive, x: !integer, y: !real";
    check_value_display(&forward, &reversed, expected);
    // What is assumed of no symbol is not empty text.
    let unconstrained = make(&[("x", Property::Complex, true)], c);
    check_value_display(&make(&[], c), &unconstrained, "-");
}

/// The text of the scope of `x` for each set of classes that facts about one
/// symbol can leave it.
const SCOPES_OF_ONE_SYMBOL: [&str; 26] = [
    "x: zero",
    "x: integer, x: positive",
    "x: integer, x: nonnegative",
    "x: integer, x: negative",
    "x: integer, x: nonpositive",
    "x: integer, x: nonzero",
    "x: integer",
    "x: positive, x: !integer",
    "x: positive",
    "x: nonnegative",
    "x: negative, x: !integer",
    "x: negative",
    "x: nonpositive",
    "x: real, x: !integer",
    "x: real, x: nonzero",
    "x: real",
    "x: !real",
    "x: !positive, x: !negative",
    "x: !integer, x: !negative",
    "x: !nonpositive",
    "x: !negative",
    "x: !integer, x: !positive",
    "x: !nonnegative",
    "x: !positive",
    "x: !integer",
    "x: nonzero",
];

#[test]
fn assumption_scope_display_reads_back() {
    let c = &mut ctx(Limits::new());
    let mut scopes: Vec<Assumptions> = Vec::new();
    let mut texts = SCOPES_OF_ONE_SYMBOL.map(str::to_owned).to_vec();
    // The same classes again, each for a symbol of its own in one scope.
    let renamed = |(index, text): (usize, &&str)| text.replace("x:", &format!("s{index:02}:"));
    let joined: Vec<String> = SCOPES_OF_ONE_SYMBOL
        .iter()
        .enumerate()
        .map(renamed)
        .collect();
    texts.push(joined.join(", "));
    for text in texts {
        let scope = parse_scope(&text, c).unwrap();
        let shown = scope_value(scope.clone(), c).display(c).unwrap();
        assert_eq!(shown, text);
        assert_eq!(parse_scope(&shown, c).unwrap(), scope);
        assert!(!scopes.contains(&scope), "{text}");
        scopes.push(scope);
    }
    assert_eq!(scopes.last().map(Assumptions::len), Some(26));

    // The text of a scope without facts is none of the grammar, so where a
    // request may give one, its operand reads `-` itself.
    let shown = scope_value(Assumptions::new(), c).display(c).unwrap();
    assert_eq!(shown, "-");
    let error = parse_scope(&shown, c).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::Syntax));
}

/// The values `1`, `"é"` and `list(2, 3)`.
fn display_parts(context: &mut Context) -> [Value; 3] {
    let inner = [integer_value(2, context), integer_value(3, context)];
    let inner = List::from_values(&inner, context).unwrap();
    [
        integer_value(1, context),
        text_value("é", context),
        Value::from_list(inner, context).unwrap(),
    ]
}

#[test]
fn list_value_display_determinism_and_output_bounds() {
    let c = &mut ctx(Limits::new());
    let parts = display_parts(c);
    let make = |parts: &[Value], c: &mut Context| {
        let list = List::from_values(parts, c).unwrap();
        Value::from_list(list, c).unwrap()
    };
    let whole = make(&parts, c);
    let (left, right) = (make(&parts[..1], c), make(&parts[1..], c));
    let joined = left.concatenate(&right, c).unwrap();
    check_value_display(&whole, &joined, "list(1, \"é\", list(2, 3))");
    let empty = whole.slice(2, 2, c).unwrap();
    check_value_display(&make(&[], c), &empty, "list()");
}

#[test]
fn tuple_value_display_determinism_and_output_bounds() {
    let c = &mut ctx(Limits::new());
    let parts = display_parts(c);
    let make = |parts: &[Value], c: &mut Context| {
        let tuple = Tuple::from_values(parts, c).unwrap();
        Value::from_tuple(tuple, c).unwrap()
    };
    let whole = make(&parts, c);
    let (left, right) = (make(&parts[..2], c), make(&parts[2..], c));
    let joined = left.concatenate(&right, c).unwrap();
    check_value_display(&whole, &joined, "tuple(1, \"é\", list(2, 3))");
    check_value_display(
        &left.slice(0, 1, c).unwrap(),
        &make(&parts[..1], c),
        "tuple(1)",
    );
    let empty = whole.slice(0, 0, c).unwrap();
    check_value_display(&make(&[], c), &empty, "tuple()");
}

#[test]
fn record_value_display_determinism_and_output_bounds() {
    let c = &mut ctx(Limits::new());
    let mut entries: Vec<(String, Value)> = ["_x", "a", "true"]
        .map(str::to_owned)
        .into_iter()
        .zip(display_parts(c))
        .collect();
    let make = |entries: &[(String, Value)], c: &mut Context| {
        let record = Record::from_entries(entries, c).unwrap();
        Value::from_record(record, c).unwrap()
    };
    let ascending = make(&entries, c);
    entries.rotate_left(1);
    let rotated = make(&entries, c);
    let expected = "record(_x: 1, a: \"é\", true: list(2, 3))";
    check_value_display(&ascending, &rotated, expected);
    let empty = make(&[], c);
    check_value_display(&empty, &empty, "record()");
}

#[test]
fn map_value_display_determinism_and_output_bounds() {
    let c = &mut ctx(Limits::new());
    let [one, text, list] = display_parts(c);
    let integer = |n: i64| MapKey::Integer(Integer::from(n));
    let mut entries = vec![
        (MapKey::Bool(false), one.clone()),
        (MapKey::Bool(true), text),
        (integer(-12), one.clone()),
        (integer(2), list),
        (MapKey::Text("2\n".to_owned()), one),
    ];
    let make = |entries: &[(MapKey, Value)], c: &mut Context| {
        let map = Map::from_entries(entries, c).unwrap();
        Value::from_map(map, c).unwrap()
    };
    let ascending = make(&entries, c);
    entries.reverse();
    let descending = make(&entries, c);
    let expected = r#"map(false: 1, true: "é", -12: 1, 2: list(2, 3), "2\n": 1)"#;
    check_value_display(&ascending, &descending, expected);
    let empty = make(&[], c);
    check_value_display(&empty, &empty, "map()");

    // The bits of an integer key are checked before its decimal conversion.
    let mut narrow = ctx(Limits::new().with_max_integer_bits(3));
    let error = ascending.display(&mut narrow).unwrap_err();
    assert_eq!(
        error.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::IntegerBits)
    );
}

fn assert_display_reads_back(value: &Value, context: &mut Context, label: &str) {
    let shown = value
        .display(context)
        .unwrap_or_else(|e| panic!("{label}: display failed: {e:?}"));
    let parsed = parse_literal(&shown, context)
        .unwrap_or_else(|e| panic!("{label}: parse_literal({shown:?}) failed: {e:?}"));
    assert!(
        value.stored_eq(&parsed, context).unwrap(),
        "{label}: display {shown:?} did not read back equal"
    );
    assert_eq!(
        value.storage(),
        parsed.storage(),
        "{label}: display {shown:?} changed storage cost"
    );
    assert_eq!(
        context.retained(),
        Storage::ZERO,
        "{label}: leaked retained"
    );
}

#[test]
fn text_value_display_reads_back() {
    let c = &mut ctx(Limits::new());
    for (label, raw) in [
        ("empty", ""),
        ("ascii", "abc"),
        ("unicode", "aé😀"),
        ("quotes_and_backslash", "\"\\"),
        ("nel_control", "\u{85}"),
        ("unicode_format_chars", "\u{202e}\u{2028}\u{200b}"),
    ] {
        let value = text_value(raw, c);
        assert_display_reads_back(&value, c, label);
    }
}

#[test]
fn list_value_display_reads_back() {
    let c = &mut ctx(Limits::new());
    let empty = Value::from_list(List::from_values(&[], c).unwrap(), c).unwrap();
    assert_display_reads_back(&empty, c, "empty_list");

    let int_val = integer_value(-7, c);
    let rat_val = Value::from_term(
        Term::number(
            Rational::new(Integer::from(3_i64), Integer::from(4_i64), c).unwrap(),
            c,
        )
        .unwrap(),
        c,
    )
    .unwrap();
    let sym_x = Value::from_term(Term::symbol("x", c).unwrap(), c).unwrap();
    let truth_t = Value::from_truth(Truth::True, c).unwrap();
    let truth_f = Value::from_truth(Truth::False, c).unwrap();
    let txt = text_value("a\"b\u{85}", c);
    let inner_tuple = Value::from_tuple(
        Tuple::from_values(&[int_val.clone(), truth_t.clone()], c).unwrap(),
        c,
    )
    .unwrap();
    let inner_record = Value::from_record(
        Record::from_entries(&[("k".to_owned(), rat_val.clone())], c).unwrap(),
        c,
    )
    .unwrap();
    let inner_map = Value::from_map(
        Map::from_entries(&[(MapKey::Bool(true), txt.clone())], c).unwrap(),
        c,
    )
    .unwrap();
    let mixed = Value::from_list(
        List::from_values(
            &[
                int_val,
                rat_val,
                sym_x,
                truth_t,
                truth_f,
                txt,
                empty,
                inner_tuple,
                inner_record,
                inner_map,
            ],
            c,
        )
        .unwrap(),
        c,
    )
    .unwrap();
    assert_display_reads_back(&mixed, c, "mixed_nested_list");
}

#[test]
fn tuple_value_display_reads_back() {
    let c = &mut ctx(Limits::new());
    let empty = Value::from_tuple(Tuple::from_values(&[], c).unwrap(), c).unwrap();
    assert_display_reads_back(&empty, c, "empty_tuple");

    let one = integer_value(1, c);
    let single = Value::from_tuple(
        Tuple::from_values(std::slice::from_ref(&one), c).unwrap(),
        c,
    )
    .unwrap();
    assert_display_reads_back(&single, c, "singleton_tuple");

    let inner_list =
        Value::from_list(List::from_values(&[one, text_value("é", c)], c).unwrap(), c).unwrap();
    let inner_rec = Value::from_record(
        Record::from_entries(
            &[("pi".to_owned(), Value::from_truth(Truth::False, c).unwrap())],
            c,
        )
        .unwrap(),
        c,
    )
    .unwrap();
    let nested = Value::from_tuple(
        Tuple::from_values(&[empty, single, inner_list, inner_rec], c).unwrap(),
        c,
    )
    .unwrap();
    assert_display_reads_back(&nested, c, "nested_tuple");
}

#[test]
fn record_value_display_reads_back() {
    let c = &mut ctx(Limits::new());
    let empty = Value::from_record(Record::from_entries(&[], c).unwrap(), c).unwrap();
    assert_display_reads_back(&empty, c, "empty_record");

    let nested_map = Value::from_map(
        Map::from_entries(&[(MapKey::Text("a".to_owned()), integer_value(9, c))], c).unwrap(),
        c,
    )
    .unwrap();
    let entries = vec![
        ("z_field".to_owned(), integer_value(3, c)),
        (
            "then".to_owned(),
            Value::from_truth(Truth::True, c).unwrap(),
        ),
        ("pi".to_owned(), text_value("ratio", c)),
        ("_first".to_owned(), nested_map),
    ];
    let record = Value::from_record(Record::from_entries(&entries, c).unwrap(), c).unwrap();
    assert_display_reads_back(&record, c, "out_of_order_nested_record");
}

#[test]
fn map_value_display_reads_back() {
    let c = &mut ctx(Limits::new());
    let empty = Value::from_map(Map::from_entries(&[], c).unwrap(), c).unwrap();
    assert_display_reads_back(&empty, c, "empty_map");

    let big_pos = Integer::from(1_i64)
        .multiply(&Integer::from(1_000_000_000_000_i64), c)
        .unwrap()
        .multiply(&Integer::from(1_000_000_000_000_i64), c)
        .unwrap();
    let big_neg = big_pos.negate(c).unwrap();
    let nested_list = Value::from_list(
        List::from_values(&[integer_value(4, c), text_value("ok", c)], c).unwrap(),
        c,
    )
    .unwrap();
    let entries = vec![
        (
            MapKey::Text("a\"b\\c\n\u{85}".to_owned()),
            integer_value(1, c),
        ),
        (
            MapKey::Integer(Integer::from(-42_i64)),
            text_value("neg", c),
        ),
        (MapKey::Integer(big_pos), nested_list),
        (MapKey::Integer(big_neg), empty),
        (
            MapKey::Bool(true),
            Value::from_truth(Truth::False, c).unwrap(),
        ),
        (
            MapKey::Bool(false),
            Value::from_tuple(Tuple::from_values(&[integer_value(2, c)], c).unwrap(), c).unwrap(),
        ),
    ];
    let map = Value::from_map(Map::from_entries(&entries, c).unwrap(), c).unwrap();
    assert_display_reads_back(&map, c, "mixed_keys_nested_map");
}

fn random_roundtrip_expression(sequence: &mut Sequence, depth: u32) -> String {
    if depth == 0 || sequence.index(3) == 0 {
        let leaves = [
            "0", "1", "2", "12", "1.5", "x", "y", "pi", "unknown", "list", "map",
        ];
        return (*sequence.pick(&leaves)).to_owned();
    }
    let inner = random_roundtrip_expression(sequence, depth - 1);
    match sequence.index(6) {
        0 => format!(
            "{inner}{}{}",
            sequence.pick(&["+", " - ", " +"]),
            random_roundtrip_expression(sequence, depth - 1)
        ),
        1 => format!("({inner})*{}", sequence.pick(&["x", "3", "z"])),
        2 => format!("({inner}) / {}", sequence.pick(&["4", "y", "2"])),
        3 => format!("-({inner})"),
        4 => format!("({inner})^{}", sequence.pick(&["2", "1", "3"])),
        _ => format!("{}({inner})", sequence.pick(&["sin", "exp", "cos"])),
    }
}

fn random_roundtrip_value(sequence: &mut Sequence, depth: u32, c: &mut Context) -> Value {
    let choice = if depth == 0 { 0 } else { sequence.index(8) };
    match choice {
        0..=3 => match sequence.index(4) {
            0 => {
                let b = sequence.index(2) == 0;
                Value::from_truth(truth_from_bool(b), c).unwrap()
            }
            1 => {
                let chars = [
                    'a', 'b', ' ', '"', '\\', '\n', '\u{7f}', '\u{85}', '\u{202e}', '\u{2028}',
                    '\u{200b}', 'é', '😀', ']', ';', ':', '1',
                ];
                let mut raw = String::new();
                for _ in 0..sequence.index(6) {
                    raw.push(*sequence.pick(&chars));
                }
                text_value(&raw, c)
            }
            _ => {
                let expr = random_roundtrip_expression(sequence, 2);
                let term = parse(&expr, c).unwrap();
                Value::from_term(term, c).unwrap()
            }
        },
        4 => {
            let values: Vec<Value> = (0..sequence.index(5))
                .map(|_| random_roundtrip_value(sequence, depth - 1, c))
                .collect();
            Value::from_list(List::from_values(&values, c).unwrap(), c).unwrap()
        }
        5 => {
            let values: Vec<Value> = (0..sequence.index(5))
                .map(|_| random_roundtrip_value(sequence, depth - 1, c))
                .collect();
            Value::from_tuple(Tuple::from_values(&values, c).unwrap(), c).unwrap()
        }
        6 => {
            let prefixes = ["a", "_", "field", "pi", "then", "list", "T"];
            let entries: Vec<(String, Value)> = (0..sequence.index(5))
                .map(|pos| {
                    let key = format!("{}{pos}", sequence.pick(&prefixes));
                    (key, random_roundtrip_value(sequence, depth - 1, c))
                })
                .collect();
            Value::from_record(Record::from_entries(&entries, c).unwrap(), c).unwrap()
        }
        _ => {
            let entries: Vec<(MapKey, Value)> = (0..sequence.index(5))
                .map(|pos| {
                    let key = match sequence.index(3) {
                        0 if pos < 2 => MapKey::Bool(pos == 0),
                        1 => MapKey::Text(format!("{}{pos}", sequence.pick(&["é", "", "k \""]))),
                        _ => {
                            let n = i64::try_from(pos).unwrap() + 1;
                            let signed = if sequence.index(2) == 0 { -n } else { n };
                            MapKey::Integer(Integer::from(signed))
                        }
                    };
                    (key, random_roundtrip_value(sequence, depth - 1, c))
                })
                .collect();
            Value::from_map(Map::from_entries(&entries, c).unwrap(), c).unwrap()
        }
    }
}

#[test]
fn seeded_random_collection_displays_read_back() {
    let mut sequence = Sequence::new(0x5EED_C011);
    let c = &mut ctx(Limits::new().with_max_work(1 << 24));
    for case_idx in 0..200_usize {
        let container = match sequence.index(4) {
            0 => {
                let values: Vec<Value> = (0..sequence.index(5))
                    .map(|_| random_roundtrip_value(&mut sequence, 2, c))
                    .collect();
                Value::from_list(List::from_values(&values, c).unwrap(), c).unwrap()
            }
            1 => {
                let values: Vec<Value> = (0..sequence.index(5))
                    .map(|_| random_roundtrip_value(&mut sequence, 2, c))
                    .collect();
                Value::from_tuple(Tuple::from_values(&values, c).unwrap(), c).unwrap()
            }
            2 => {
                let prefixes = ["a", "_", "field", "pi", "then", "list", "T"];
                let entries: Vec<(String, Value)> = (0..sequence.index(5))
                    .map(|pos| {
                        let key = format!("{}{pos}", sequence.pick(&prefixes));
                        (key, random_roundtrip_value(&mut sequence, 2, c))
                    })
                    .collect();
                Value::from_record(Record::from_entries(&entries, c).unwrap(), c).unwrap()
            }
            _ => {
                let entries: Vec<(MapKey, Value)> = (0..sequence.index(5))
                    .map(|pos| {
                        let key = match sequence.index(3) {
                            0 if pos < 2 => MapKey::Bool(pos == 0),
                            1 => {
                                MapKey::Text(format!("{}{pos}", sequence.pick(&["é", "", "k \""])))
                            }
                            _ => {
                                let n = i64::try_from(pos).unwrap() + 1;
                                let signed = if sequence.index(2) == 0 { -n } else { n };
                                MapKey::Integer(Integer::from(signed))
                            }
                        };
                        (key, random_roundtrip_value(&mut sequence, 2, c))
                    })
                    .collect();
                Value::from_map(Map::from_entries(&entries, c).unwrap(), c).unwrap()
            }
        };
        assert_display_reads_back(&container, c, &format!("seeded_container_{case_idx}"));
    }
}

#[test]
fn non_roundtrip_display_boundaries_preserve_identity_in_wire_encoding() {
    let c = &mut ctx(Limits::new().with_max_work(1 << 24));

    // 1. Symbols named `true` and `false` display as truth keywords and parse
    // back as truth values, while wire encoding keeps their distinct identity.
    for (name, expected_truth) in [("true", Truth::True), ("false", Truth::False)] {
        let sym_val = Value::from_term(Term::symbol(name, c).unwrap(), c).unwrap();
        let truth_val = Value::from_truth(expected_truth, c).unwrap();
        let shown = sym_val.display(c).unwrap();
        assert_eq!(shown, name);
        let reparsed = parse_literal(&shown, c).unwrap();
        assert_eq!(reparsed.as_truth(), Some(expected_truth));
        assert!(!sym_val.stored_eq(&reparsed, c).unwrap());

        let sym_wire = encode_value(&sym_val, c).unwrap();
        let truth_wire = encode_value(&truth_val, c).unwrap();
        assert_ne!(sym_wire, truth_wire);
        let decoded = decode_value(&sym_wire, c).unwrap();
        assert!(decoded.stored_eq(&sym_val, c).unwrap());
        assert_eq!(decoded.as_term().and_then(Term::as_symbol), Some(name));
    }

    // 2. `1 + Term::symbol("true")` displays as `1 + true`, which `parse_literal`
    // rejects with `Fault(Unsupported)`, while wire encoding preserves it.
    let one_term = Term::number(Rational::from(1_i64), c).unwrap();
    let sym_true = Term::symbol("true", c).unwrap();
    let sum_term = Term::sum(&[one_term, sym_true], c).unwrap();
    let sum_val = Value::from_term(sum_term, c).unwrap();
    let sum_shown = sum_val.display(c).unwrap();
    assert_eq!(sum_shown, "1 + true");
    let sum_err = parse_literal(&sum_shown, c).unwrap_err();
    assert_eq!(sum_err.kind(), ErrorKind::Fault(FaultKind::Unsupported));
    let sum_wire = encode_value(&sum_val, c).unwrap();
    let sum_decoded = decode_value(&sum_wire, c).unwrap();
    assert!(sum_decoded.stored_eq(&sum_val, c).unwrap());

    // 3. `Truth::Unknown` displays as `unknown`, which `parse_literal` reads as
    // `Term::symbol("unknown")`, while wire encoding keeps them distinct.
    let unknown_truth = Value::from_truth(Truth::Unknown, c).unwrap();
    let unknown_sym = Value::from_term(Term::symbol("unknown", c).unwrap(), c).unwrap();
    let unknown_shown = unknown_truth.display(c).unwrap();
    assert_eq!(unknown_shown, "unknown");
    let unknown_reparsed = parse_literal(&unknown_shown, c).unwrap();
    assert!(unknown_reparsed.stored_eq(&unknown_sym, c).unwrap());
    assert!(!unknown_truth.stored_eq(&unknown_reparsed, c).unwrap());

    let unknown_truth_wire = encode_value(&unknown_truth, c).unwrap();
    let unknown_sym_wire = encode_value(&unknown_sym, c).unwrap();
    assert_ne!(unknown_truth_wire, unknown_sym_wire);
    let unknown_decoded = decode_value(&unknown_truth_wire, c).unwrap();
    assert!(unknown_decoded.stored_eq(&unknown_truth, c).unwrap());
    assert_eq!(unknown_decoded.as_truth(), Some(Truth::Unknown));

    // 4. Conditioned and opaque atoms do not round-trip to an equal value via
    // `display` + `parse_literal`, while wire encoding preserves exact identity.
    let mut session = Session::new();
    let mut store_value = |binding: &str, request: Request| -> Value {
        let req = request.with_context_version(session.version());
        let outcome = session.define(binding, &req, c);
        assert!(outcome.result().is_ok(), "{binding}: {outcome:?}");
        session.get(binding, session.version(), c).unwrap().unwrap()
    };

    let fv = store_value("fv", Request::new("fexpr", "", "0*log(x)"));
    let query = store_value(
        "q",
        Request::new("ask", "", "x").with_operand("property", "positive"),
    );
    let series = store_value(
        "s",
        Request::new("f-series", "x", "sin(x)")
            .with_operand("center", "0")
            .with_operand("order", "4"),
    );
    let rat_fn = store_value("rf", Request::new("rat-diff", "x", "1/(x - 1)"));
    let part_frac = store_value("pf", Request::new("apart", "x", "1/(x^2 - 1)"));

    let qx = PolynomialRing::new(Rationals, "x", c).unwrap();
    let poly_term = parse("x^2 + 1", c).unwrap();
    let poly = qx.expand(&poly_term, c).unwrap();
    let erased_poly = ErasedPolynomial::from_rationals(qx, poly, c).unwrap();
    let poly_val = Value::from_polynomial(erased_poly, c).unwrap();

    let iter_val = Value::from_iterator(
        IteratorValue::range(
            Integer::from(0_i64),
            Integer::from(3_i64),
            Integer::from(1_i64),
            c,
        )
        .unwrap(),
        c,
    )
    .unwrap();

    let opaque_cases = [
        ("function-value", fv),
        ("query", query),
        ("series", series),
        ("rational-function", rat_fn),
        ("partial-fractions", part_frac),
        ("polynomial", poly_val),
        ("iterator", iter_val),
    ];

    let mut seen_wires = Vec::new();
    for (label, value) in &opaque_cases {
        let shown = value.display(c).unwrap();
        match parse_literal(&shown, c) {
            Ok(reparsed) => {
                assert!(
                    !value.stored_eq(&reparsed, c).unwrap(),
                    "{label}: display {shown:?} unexpectedly round-tripped equal"
                );
                let reparsed_wire = encode_value(&reparsed, c).unwrap();
                let original_wire = encode_value(value, c).unwrap();
                assert_ne!(
                    original_wire, reparsed_wire,
                    "{label}: wire encoding collided with display re-parse"
                );
            }
            Err(err) => {
                assert!(
                    matches!(
                        err.kind(),
                        ErrorKind::Fault(FaultKind::Syntax | FaultKind::Unsupported)
                    ),
                    "{label}: unexpected parse_literal error {err:?}"
                );
            }
        }
        let wire = encode_value(value, c).unwrap();
        for (other_label, other_wire) in &seen_wires {
            assert_ne!(
                &wire, other_wire,
                "{label} and {other_label} must have distinct wire encodings"
            );
        }
        let decoded = decode_value(&wire, c).unwrap();
        assert!(
            decoded.stored_eq(value, c).unwrap(),
            "{label}: wire decode did not preserve stored_eq"
        );
        assert_eq!(decoded.kind_name(), value.kind_name(), "{label}");
        seen_wires.push((*label, wire));
    }
    assert_eq!(c.retained(), Storage::ZERO);
}

/// One iterator for each of the six stages, and one for each kind of an
/// enumeration, all in their first state, with their texts.
fn first_iterators(c: &mut Context) -> [(Value, &'static str); 8] {
    let integer = |n: i64| Integer::from(n);
    let list = |length: i64, c: &mut Context| {
        let items: Vec<Value> = (0..length).map(|n| integer_value(n, c)).collect();
        let list = List::from_values(&items, c).unwrap();
        Value::from_list(list, c).unwrap()
    };
    let (two, three) = (list(2, c), list(3, c));
    let range = IteratorValue::range(integer(0), integer(5), integer(1), c).unwrap();
    let count = IteratorValue::counter(integer(0), integer(1), c).unwrap();
    [
        (range.zip(&count, c).unwrap(), "iterator(zip, pending=none)"),
        (range, "iterator(range, next=0, end=5, step=1)"),
        (count, "iterator(count, next=0, step=1)"),
        (
            IteratorValue::repeat(&three, c).unwrap(),
            "iterator(repeat, value=list)",
        ),
        (
            IteratorValue::list(&three, c).unwrap(),
            "iterator(list, position=0, length=3)",
        ),
        (
            IteratorValue::product(&[two, three.clone()], c).unwrap(),
            "iterator(enumeration, kind=product, lengths=[2, 3], positions=[0, 0], done=false)",
        ),
        (
            IteratorValue::permutations(&three, 2, c).unwrap(),
            "iterator(enumeration, kind=permutation, lengths=[3], positions=[0, 1], done=false)",
        ),
        (
            IteratorValue::combinations(&three, 2, c).unwrap(),
            "iterator(enumeration, kind=combination, lengths=[3], positions=[0, 1], done=false)",
        ),
    ]
    .map(|(iterator, text)| (Value::from_iterator(iterator, c).unwrap(), text))
}

/// `iterator` after `count` steps.
fn after_steps(iterator: &IteratorValue, count: usize, c: &mut Context) -> Value {
    let mut iterator = iterator.clone();
    for _ in 0..count {
        let Settled::Value(advance) = iterator.step(c).unwrap() else {
            panic!("a step without a predicate has a value");
        };
        iterator = advance.next;
    }
    Value::from_iterator(iterator, c).unwrap()
}

/// The states of the iterators above after one step and, for those that end,
/// after the step that finds the end; and every state of a zip whose left side
/// is longer, whose last element waits for good.
fn later_iterators(c: &mut Context) -> Vec<(Value, &'static str)> {
    let first = first_iterators(c).map(|(value, _)| value);
    let mut states: Vec<(Value, &'static str)> = [
        (0, 1, "iterator(zip, pending=term)"),
        (0, 2, "iterator(zip, pending=none)"),
        (1, 1, "iterator(range, next=1, end=5, step=1)"),
        (1, 6, "iterator(range, next=5, end=5, step=1)"),
        (2, 1, "iterator(count, next=1, step=1)"),
        (3, 1, "iterator(repeat, value=list)"),
        (4, 1, "iterator(list, position=1, length=3)"),
        (4, 4, "iterator(list, position=3, length=3)"),
        (
            5,
            1,
            "iterator(enumeration, kind=product, lengths=[2, 3], positions=[0, 1], done=false)",
        ),
        (
            5,
            7,
            "iterator(enumeration, kind=product, lengths=[2, 3], positions=[1, 2], done=true)",
        ),
        (
            6,
            1,
            "iterator(enumeration, kind=permutation, lengths=[3], positions=[0, 2], done=false)",
        ),
        (
            6,
            7,
            "iterator(enumeration, kind=permutation, lengths=[3], positions=[2, 1], done=true)",
        ),
        (
            7,
            1,
            "iterator(enumeration, kind=combination, lengths=[3], positions=[0, 2], done=false)",
        ),
        (
            7,
            4,
            "iterator(enumeration, kind=combination, lengths=[3], positions=[1, 2], done=true)",
        ),
    ]
    .into_iter()
    .map(|(index, count, text): (usize, usize, _)| {
        let iterator = first[index].as_iterator().unwrap();
        (after_steps(iterator, count, c), text)
    })
    .collect();
    let integer = |n: i64| Integer::from(n);
    let long = IteratorValue::range(integer(0), integer(2), integer(1), c).unwrap();
    let short = IteratorValue::range(integer(0), integer(1), integer(1), c).unwrap();
    let uneven = long.zip(&short, c).unwrap();
    for (count, pending) in ["none", "term", "none", "term", "term"]
        .into_iter()
        .enumerate()
    {
        let text = if pending == "none" {
            "iterator(zip, pending=none)"
        } else {
            "iterator(zip, pending=term)"
        };
        states.push((after_steps(&uneven, count, c), text));
    }
    states
}

#[test]
fn iterator_display_determinism_and_output_bounds() {
    let c = &mut ctx(Limits::new());
    let (first, second) = (first_iterators(c), first_iterators(c));
    for ((value, expected), (again, _)) in first.iter().zip(&second) {
        check_value_display(value, again, expected);
    }
    let (later, second) = (later_iterators(c), later_iterators(c));
    for ((value, expected), (again, _)) in later.iter().zip(&second) {
        check_value_display(value, again, expected);
    }

    // An iterator writes the same text as an element of a container.
    let [(zip, text), (range, _), ..] = first;
    let list = List::from_values(&[zip, integer_value(1, c)], c).unwrap();
    let list = Value::from_list(list, c).unwrap();
    assert_eq!(list.display(c).unwrap(), format!("list({text}, 1)"));

    // The bits of an integer are checked before its decimal conversion.
    let mut narrow = ctx(Limits::new().with_max_integer_bits(2));
    let error = range.display(&mut narrow).unwrap_err();
    assert_eq!(
        error.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::IntegerBits)
    );
}

/// The display of an iterator read back: its root stage and the fields of the
/// text. The parts that the text leaves out are the values behind the kind names
/// and the lengths, and the sides of a zip.
#[derive(Debug, PartialEq)]
enum ShownIterator {
    Range {
        next: i64,
        end: i64,
        step: i64,
    },
    Count {
        next: i64,
        step: i64,
    },
    Repeat(String),
    List {
        position: usize,
        length: usize,
    },
    /// The kind of the waiting element, unless none waits.
    Zip(Option<String>),
    Enumeration {
        kind: String,
        lengths: Vec<usize>,
        positions: Vec<usize>,
        done: bool,
    },
}

impl ShownIterator {
    /// Reads the text by the grammar of the contract, or answers `None` for any
    /// other text and for a state that no iterator has.
    fn parse(text: &str) -> Option<Self> {
        let body = text.strip_prefix("iterator(")?.strip_suffix(')')?;
        let (stage, mut rest) = body.split_once(", ")?;
        // The text of the field `name`, up to the next field.
        let mut field = |name: &str, last: bool| {
            let value = rest.strip_prefix(name)?.strip_prefix('=')?;
            let (value, after) = if last {
                (value, "")
            } else if value.starts_with('[') {
                value.split_once("], ")?
            } else {
                value.split_once(", ")?
            };
            rest = after;
            Some(value)
        };
        let kind_name = |name: &str| {
            let valid = kalyx::value::is_kind_name(name);
            valid.then(|| name.to_owned())
        };
        let places = |text: &str| -> Option<Vec<usize>> {
            match text.strip_prefix('[')? {
                "" => Some(Vec::new()),
                items => items.split(", ").map(|item| item.parse().ok()).collect(),
            }
        };
        let shown = match stage {
            "range" => Self::Range {
                next: field("next", false)?.parse().ok()?,
                end: field("end", false)?.parse().ok()?,
                step: field("step", true)?.parse().ok()?,
            },
            "count" => Self::Count {
                next: field("next", false)?.parse().ok()?,
                step: field("step", true)?.parse().ok()?,
            },
            "repeat" => Self::Repeat(kind_name(field("value", true)?)?),
            "list" => Self::List {
                position: field("position", false)?.parse().ok()?,
                length: field("length", true)?.parse().ok()?,
            },
            "zip" => Self::Zip(match field("pending", true)? {
                "none" => None,
                kind => Some(kind_name(kind)?),
            }),
            "enumeration" => Self::Enumeration {
                kind: field("kind", false)?.to_owned(),
                lengths: places(field("lengths", false)?)?,
                positions: places(field("positions", false)?)?,
                done: field("done", true)?.parse().ok()?,
            },
            _ => return None,
        };
        let is_state = match &shown {
            Self::Range { step, .. } | Self::Count { step, .. } => *step != 0,
            Self::Repeat(_) | Self::Zip(_) => true,
            Self::List { position, length } => position <= length,
            Self::Enumeration {
                kind,
                lengths,
                positions,
                ..
            } => match (kind.as_str(), lengths.as_slice()) {
                ("product", _) => {
                    positions.len() == lengths.len()
                        && positions
                            .iter()
                            .zip(lengths)
                            .all(|(at, length)| at < length)
                }
                ("permutation" | "combination", [length]) => {
                    !positions.is_empty() && positions.iter().all(|at| at < length)
                }
                _ => false,
            },
        };
        is_state.then_some(shown)
    }

    fn write(&self) -> String {
        match self {
            Self::Range { next, end, step } => {
                format!("iterator(range, next={next}, end={end}, step={step})")
            }
            Self::Count { next, step } => format!("iterator(count, next={next}, step={step})"),
            Self::Repeat(kind) => format!("iterator(repeat, value={kind})"),
            Self::List { position, length } => {
                format!("iterator(list, position={position}, length={length})")
            }
            Self::Zip(pending) => {
                let pending = pending.as_deref().unwrap_or("none");
                format!("iterator(zip, pending={pending})")
            }
            Self::Enumeration {
                kind,
                lengths,
                positions,
                done,
            } => format!(
                "iterator(enumeration, kind={kind}, lengths={lengths:?}, positions={positions:?}, done={done})"
            ),
        }
    }

    /// The iterator, for the stages whose text shows everything.
    fn rebuild(&self, context: &mut Context) -> Option<Value> {
        let iterator = match *self {
            Self::Range { next, end, step } => {
                IteratorValue::range(next.into(), end.into(), step.into(), context)
            }
            Self::Count { next, step } => IteratorValue::counter(next.into(), step.into(), context),
            _ => return None,
        };
        Some(Value::from_iterator(iterator.unwrap(), context).unwrap())
    }
}

#[test]
fn iterator_display_grammar_parses_back() {
    let c = &mut ctx(Limits::new());
    let integer = |n: i64| Integer::from(n);
    let mut values: Vec<Value> = first_iterators(c).map(|(value, _)| value).into();
    values.extend(later_iterators(c).into_iter().map(|(value, _)| value));
    // Empty and negative ranges, large integers, and no lengths at all.
    for (start, end, step) in [
        (3, 3, 1),
        (4, -4, 7),
        (5, -20, -3),
        (i64::MIN, i64::MAX, 9),
        (0, 0, i64::MIN),
    ] {
        let count = IteratorValue::counter(integer(start), integer(step), c).unwrap();
        values.push(Value::from_iterator(count, c).unwrap());
        let range = IteratorValue::range(integer(start), integer(end), integer(step), c).unwrap();
        values.push(Value::from_iterator(range, c).unwrap());
    }
    let no_factors = IteratorValue::product(&[], c).unwrap();
    values.push(Value::from_iterator(no_factors, c).unwrap());

    let mut rebuilt = 0;
    for value in &values {
        let text = value.display(c).unwrap();
        let shown = ShownIterator::parse(&text).unwrap_or_else(|| panic!("{text}"));
        assert_eq!(shown.write(), text);
        if let Some(copy) = shown.rebuild(c) {
            assert!(copy.stored_eq(value, c).unwrap(), "{text}");
            assert_eq!(copy.storage(), value.storage(), "{text}");
            rebuilt += 1;
        }
    }
    // The range and the count in their first state, both after a step and the
    // range at its end, and the ten above.
    assert_eq!(rebuilt, 2 + 3 + 10);

    // Texts with a missing, renamed or misplaced field and impossible states.
    for text in [
        "iterator()",
        "iterator(range, next=0, end=5)",
        "iterator(range, end=5, next=0, step=1)",
        "iterator(range, next=0, end=5, step=0)",
        "iterator(range, next=0, end=5, step=1",
        "iterator(count, next=0, step=1, end=5)",
        "iterator(repeat, value=List)",
        "iterator(list, position=4, length=3)",
        "iterator(zip)",
        "iterator(map, source=range)",
        "iterator(enumeration, kind=choice, lengths=[2], positions=[0], done=false)",
        "iterator(enumeration, kind=product, lengths=[2, 3], positions=[0], done=false)",
        "iterator(enumeration, kind=combination, lengths=[2], positions=[2], done=false)",
        "iterator(enumeration, kind=permutation, lengths=[2, 2], positions=[0, 1], done=false)",
    ] {
        assert_eq!(ShownIterator::parse(text), None, "{text}");
    }
}

// ---------------------------------------------------------------------------
// User functions and programs

/// A table with the function `h` of one parameter.
fn table() -> UserCallTable {
    let mut calls = UserCallTable::new();
    calls.insert("h", 1);
    calls
}

/// The function that `source` defines, with the values `captures`.
fn function_value(source: &str, captures: &[(&str, &Value)], context: &mut Context) -> Value {
    let definition = parse_user_function(source, &table(), context).unwrap();
    let captures: BTreeMap<String, Value> = captures
        .iter()
        .map(|(name, value)| ((*name).to_owned(), (*value).clone()))
        .collect();
    let function = UserFunction::new(definition, captures, context).unwrap();
    Value::from_user_function(function, context).unwrap()
}

fn program_value(source: &str, context: &mut Context) -> Value {
    let program = parse_program(source, &table(), context).unwrap();
    Value::from_program(program, context).unwrap()
}

/// Definitions, each with another spelling of it and its canonical text.
const FUNCTIONS: [(&str, &str, &str); 4] = [
    (
        "fn f(x)=a*x+1",
        "fn f( x ) = (a*x) + 1",
        "fn f(x) = a*x + 1",
    ),
    ("fn f()=1.50", "fn f() = (1.5)", "fn f() = 1.5"),
    (
        "fn g(x,y)=h(x)^(y-2)",
        "fn g(x, y) = (h((x)))^(y - 2)",
        "fn g(x, y) = h(x)^(y - 2)",
    ),
    (
        "fn g(x,y):={let z=h(x);return z/y}",
        "fn g(x, y) := { let z = (h(x)); return (z/y) }",
        "fn g(x, y) := { let z = h(x); return z/y }",
    ),
];

/// Programs, in the same way.
const PROGRAMS: [(&str, &str, &str); 4] = [
    ("{1}", "program { (1) }", "program { 1 }"),
    (
        "{let s=0;for k in [1,2.50] do {let s=s+k};s}",
        "program { let s = 0; for k in list(1, 2.5) do { let s = (s + k) }; s }",
        "program { let s = 0; for k in list(1, 2.5) do { let s = s + k }; s }",
    ),
    (
        "{if x<1 then {call h(x)} else {run col-len(\"a\")}}",
        "{ if x < (1) then { call h(x) } else { run col-len(\"\\u{61}\") } }",
        "program { if x < 1 then { call h(x) } else { run col-len(\"a\") } }",
    ),
    (
        "{fn g(x)=h(x);{b:(1,),a:{2:3,\"c\":()}}}",
        "{ fn g(x) = h(x); record(b: tuple(1), a: map(2: 3, \"c\": tuple())) }",
        "program { fn g(x) = h(x); record(b: tuple(1), a: map(2: 3, \"c\": tuple())) }",
    ),
];

#[test]
fn user_function_display_determinism_and_output_bounds() {
    let c = &mut ctx(Limits::new());
    let (one, words) = (integer_value(1, c), text_value("words", c));
    for (source, again, expected) in FUNCTIONS {
        let [first, second] = [source, again].map(|source| function_value(source, &[], c));
        check_value_display(&first, &second, &format!("{expected}; captures: []"));
        // The names of the captures stand in their order, without the values.
        let first = function_value(source, &[("b", &words), ("a", &one)], c);
        let second = function_value(again, &[("a", &words), ("b", &first)], c);
        check_value_display(&first, &second, &format!("{expected}; captures: [a, b]"));
    }
}

/// The definition in the text of a function and the names of its captures.
fn shown_function(text: &str) -> Option<(&str, Vec<&str>)> {
    let (definition, names) = text.rsplit_once("; captures: [")?;
    let names = names.strip_suffix(']')?;
    let names = match names {
        "" => Vec::new(),
        _ => names.split(", ").collect(),
    };
    Some((definition, names))
}

#[test]
fn user_function_display_reads_back() {
    let c = &mut ctx(Limits::new());
    let (one, words) = (integer_value(1, c), text_value("]; captures: [", c));
    let captures = [("a", &one), ("b_2", &words)];
    for (source, _, _) in FUNCTIONS {
        for count in 0..=captures.len() {
            let value = function_value(source, &captures[..count], c);
            let text = value.display(c).unwrap();
            let (definition, names) = shown_function(&text).unwrap();
            let copy = function_value(definition, &captures[..names.len()], c);
            assert!(copy.stored_eq(&value, c).unwrap(), "{text}");
            assert_eq!(names, ["a", "b_2"][..count], "{text}");
            // The whole text is no definition.
            let error = parse_user_function(&text, &table(), c).unwrap_err();
            assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::Syntax));
        }
    }
}

#[test]
fn program_display_determinism_and_output_bounds() {
    let c = &mut ctx(Limits::new());
    for (source, again, expected) in PROGRAMS {
        let [first, second] = [source, again].map(|source| program_value(source, c));
        check_value_display(&first, &second, expected);
    }
}

#[test]
fn program_display_reads_back() {
    let c = &mut ctx(Limits::new());
    for (source, _, _) in PROGRAMS {
        let value = program_value(source, c);
        let text = value.display(c).unwrap();
        let copy = program_value(&text, c);
        assert!(copy.stored_eq(&value, c).unwrap(), "{text}");
        assert_eq!(copy.display(c).unwrap(), text);
    }
}

fn build_five_ring_polynomials(context: &mut Context) -> [ErasedPolynomial; 5] {
    // 1. Q[x]: x + 1/2
    let qx = PolynomialRing::new(Rationals, "x", context).unwrap();
    let q_poly = qx
        .expand(&parse("x + 1/2", context).unwrap(), context)
        .unwrap();
    let e_q = ErasedPolynomial::from_rationals(qx, q_poly, context).unwrap();

    // 2. F_7[x]: 2*x + 5
    let f7 = PrimeField::new(7, context).unwrap();
    let f7x = PolynomialRing::new(f7, "x", context).unwrap();
    let x_f7 = f7x.generator(context).unwrap();
    let two_f7 = f7x
        .constant(
            &f7.from_integer(&Integer::from(2_i64), context).unwrap(),
            context,
        )
        .unwrap();
    let five_f7 = f7x
        .constant(
            &f7.from_integer(&Integer::from(5_i64), context).unwrap(),
            context,
        )
        .unwrap();
    let p_f7 = f7x
        .add(
            &f7x.multiply(&two_f7, &x_f7, context).unwrap(),
            &five_f7,
            context,
        )
        .unwrap();
    let e_f7 = ErasedPolynomial::from_prime_field(f7x, p_f7, context).unwrap();

    // 3. Q(a)[x] with a^2 - 2 = 0, emb = 0: a*x + 1
    let nf = make_number_field("x^2 - 2", Some(0), context);
    let nfx = PolynomialRing::new(nf.clone(), "x", context).unwrap();
    let a_gen = nf.generator(context).unwrap();
    let a_const = nfx.constant(&a_gen, context).unwrap();
    let x_nf = nfx.generator(context).unwrap();
    let one_nf = nfx.one(context).unwrap();
    let p_nf = nfx
        .add(
            &nfx.multiply(&a_const, &x_nf, context).unwrap(),
            &one_nf,
            context,
        )
        .unwrap();
    let e_nf = ErasedPolynomial::from_number_field(nfx, p_nf, context).unwrap();

    // 4. Z[x]: 3*x - 4
    let zx = PolynomialRing::new(Integers, "x", context).unwrap();
    let x_z = zx.generator(context).unwrap();
    let three_z = zx.constant(&Integer::from(3_i64), context).unwrap();
    let four_z = zx.constant(&Integer::from(4_i64), context).unwrap();
    let p_z = zx
        .subtract(
            &zx.multiply(&three_z, &x_z, context).unwrap(),
            &four_z,
            context,
        )
        .unwrap();
    let e_z = ErasedPolynomial::from_integers(zx, p_z, context).unwrap();

    // 5. (Z/12Z)[x]: 5*x + 7
    let z12 = ResidueRing::new(&Integer::from(12_i64), context).unwrap();
    let z12x = PolynomialRing::new(z12.clone(), "x", context).unwrap();
    let x_r = z12x.generator(context).unwrap();
    let five_r = z12x
        .constant(
            &z12.from_integer(&Integer::from(5_i64), context).unwrap(),
            context,
        )
        .unwrap();
    let seven_r = z12x
        .constant(
            &z12.from_integer(&Integer::from(7_i64), context).unwrap(),
            context,
        )
        .unwrap();
    let p_r = z12x
        .add(
            &z12x.multiply(&five_r, &x_r, context).unwrap(),
            &seven_r,
            context,
        )
        .unwrap();
    let e_r = ErasedPolynomial::from_residue_ring(z12x, p_r, context).unwrap();

    [e_q, e_f7, e_nf, e_z, e_r]
}

#[test]
fn erased_polynomial_display_determinism_and_output_bounds() {
    let mut setup = ctx(Limits::new());
    let polys_a = build_five_ring_polynomials(&mut setup);
    let polys_b = build_five_ring_polynomials(&mut setup);

    // Also test a zero polynomial in Q[alpha_var].
    let q_alpha = PolynomialRing::new(Rationals, "alpha_var", &mut setup).unwrap();
    let zero_q = q_alpha.zero(&mut setup).unwrap();
    let e_zero = ErasedPolynomial::from_rationals(q_alpha, zero_q, &mut setup).unwrap();

    let expected = [
        "Q:x:(0,1/2),(1,1)",
        "F(7):x:(0,5),(1,2)",
        "Q(a|(0,-2),(2,1)|0):x:(0,[(0,1)]),(1,[(1,1)])",
        "Z:x:(0,-4),(1,3)",
        "Z/(12):x:(0,7),(1,5)",
    ];

    for ((poly_a, poly_b), exp) in polys_a.iter().zip(polys_b.iter()).zip(expected) {
        let mut c1 = ctx(Limits::new());
        let s1 = poly_a.display(&mut c1).unwrap();
        let mut c2 = ctx(Limits::new());
        let s2 = poly_b.display(&mut c2).unwrap();
        assert_eq!(s1, exp);
        assert_eq!(s2, exp);
        assert!(s1.is_ascii());
        let len = s1.len() as u64;
        assert_eq!(c1.output_used(), len);

        let mut exact = ctx(Limits::new().with_max_output_bytes(len));
        assert_eq!(poly_a.display(&mut exact).unwrap(), exp);
        assert_eq!(exact.output_used(), len);

        for cap in [0_u64, len / 2, len - 1] {
            let mut tight = ctx(Limits::new().with_max_output_bytes(cap));
            let err = poly_a.display(&mut tight).unwrap_err();
            assert_eq!(err.kind(), ErrorKind::ResourceLimit);
            assert_eq!(
                err.exceeded().unwrap().id(),
                &LimitId::Field(LimitField::OutputBytes)
            );
        }
    }

    let mut cz = ctx(Limits::new());
    assert_eq!(e_zero.display(&mut cz).unwrap(), "Q:alpha_var:0");
}

#[test]
fn erased_polynomial_display_grammar_parses_back() {
    fn split_top_level_terms(text: &str) -> Vec<&str> {
        if text == "0" {
            return Vec::new();
        }
        let mut parts = Vec::new();
        let mut depth = 0_usize;
        let mut start = 0_usize;
        for (idx, ch) in text.char_indices() {
            match ch {
                '(' | '[' => depth += 1,
                ')' | ']' => depth -= 1,
                ',' if depth == 0 => {
                    parts.push(&text[start..idx]);
                    start = idx + 1;
                }
                _ => {}
            }
        }
        parts.push(&text[start..]);
        parts
    }

    fn parse_rat_poly(
        ring: &PolynomialRing<Rationals>,
        terms_text: &str,
        context: &mut Context,
    ) -> kalyx::polynomial::Polynomial<Rationals> {
        let mut acc = ring.zero(context).unwrap();
        let x = ring.generator(context).unwrap();
        for item in split_top_level_terms(terms_text) {
            let inner = item.strip_prefix('(').unwrap().strip_suffix(')').unwrap();
            let (deg_s, coeff_s) = inner.split_once(',').unwrap();
            let deg: u64 = deg_s.parse().unwrap();
            let coeff_term = parse(coeff_s, context).unwrap();
            let coeff = coeff_term.as_number().unwrap().clone();
            let c_poly = ring.constant(&coeff, context).unwrap();
            let x_deg = ring.power(&x, deg, context).unwrap();
            let term = ring.multiply(&c_poly, &x_deg, context).unwrap();
            acc = ring.add(&acc, &term, context).unwrap();
        }
        acc
    }

    fn parse_erased_display(text: &str, context: &mut Context) -> ErasedPolynomial {
        let (header, rest) = text.split_once(':').unwrap();
        let (var, terms_text) = rest.split_once(':').unwrap();
        if header == "Q" {
            let ring = PolynomialRing::new(Rationals, var, context).unwrap();
            let poly = parse_rat_poly(&ring, terms_text, context);
            return ErasedPolynomial::from_rationals(ring, poly, context).unwrap();
        }
        if header == "Z" {
            let ring = PolynomialRing::new(Integers, var, context).unwrap();
            let mut acc = ring.zero(context).unwrap();
            let x = ring.generator(context).unwrap();
            for item in split_top_level_terms(terms_text) {
                let inner = item.strip_prefix('(').unwrap().strip_suffix(')').unwrap();
                let (deg_s, coeff_s) = inner.split_once(',').unwrap();
                let deg: u64 = deg_s.parse().unwrap();
                let coeff = Integer::from(coeff_s.parse::<i64>().unwrap());
                let c_poly = ring.constant(&coeff, context).unwrap();
                let x_deg = ring.power(&x, deg, context).unwrap();
                let term = ring.multiply(&c_poly, &x_deg, context).unwrap();
                acc = ring.add(&acc, &term, context).unwrap();
            }
            return ErasedPolynomial::from_integers(ring, acc, context).unwrap();
        }
        if let Some(p_str) = header.strip_prefix("F(").and_then(|s| s.strip_suffix(')')) {
            let p: u32 = p_str.parse().unwrap();
            let fp = PrimeField::new(p, context).unwrap();
            let ring = PolynomialRing::new(fp, var, context).unwrap();
            let mut acc = ring.zero(context).unwrap();
            let x = ring.generator(context).unwrap();
            for item in split_top_level_terms(terms_text) {
                let inner = item.strip_prefix('(').unwrap().strip_suffix(')').unwrap();
                let (deg_s, coeff_s) = inner.split_once(',').unwrap();
                let deg: u64 = deg_s.parse().unwrap();
                let coeff = fp
                    .from_integer(&Integer::from(coeff_s.parse::<i64>().unwrap()), context)
                    .unwrap();
                let c_poly = ring.constant(&coeff, context).unwrap();
                let x_deg = ring.power(&x, deg, context).unwrap();
                let term = ring.multiply(&c_poly, &x_deg, context).unwrap();
                acc = ring.add(&acc, &term, context).unwrap();
            }
            return ErasedPolynomial::from_prime_field(ring, acc, context).unwrap();
        }
        if let Some(n_str) = header.strip_prefix("Z/(").and_then(|s| s.strip_suffix(')')) {
            let n = Integer::from(n_str.parse::<i64>().unwrap());
            let zn = ResidueRing::new(&n, context).unwrap();
            let ring = PolynomialRing::new(zn.clone(), var, context).unwrap();
            let mut acc = ring.zero(context).unwrap();
            let x = ring.generator(context).unwrap();
            for item in split_top_level_terms(terms_text) {
                let inner = item.strip_prefix('(').unwrap().strip_suffix(')').unwrap();
                let (deg_s, coeff_s) = inner.split_once(',').unwrap();
                let deg: u64 = deg_s.parse().unwrap();
                let coeff = zn
                    .from_integer(&Integer::from(coeff_s.parse::<i64>().unwrap()), context)
                    .unwrap();
                let c_poly = ring.constant(&coeff, context).unwrap();
                let x_deg = ring.power(&x, deg, context).unwrap();
                let term = ring.multiply(&c_poly, &x_deg, context).unwrap();
                acc = ring.add(&acc, &term, context).unwrap();
            }
            return ErasedPolynomial::from_residue_ring(ring, acc, context).unwrap();
        }
        if let Some(inner_nf) = header
            .strip_prefix("Q(a|")
            .and_then(|s| s.strip_suffix(')'))
        {
            let (minpoly_s, emb_s) = inner_nf.split_once('|').unwrap();
            let qx = PolynomialRing::new(Rationals, "x", context).unwrap();
            let minpoly = parse_rat_poly(&qx, minpoly_s, context);
            let Settled::Value(fac) = factor_univariate(&qx, &minpoly, context).unwrap() else {
                panic!("expected clean factorization");
            };
            let cert = fac.factors()[0].certificate();
            let nf = if emb_s == "-" {
                NumberField::new(cert, context).unwrap()
            } else {
                NumberField::with_embedding(cert, emb_s.parse().unwrap(), context).unwrap()
            };
            let ring = PolynomialRing::new(nf.clone(), var, context).unwrap();
            let mut acc = ring.zero(context).unwrap();
            let x = ring.generator(context).unwrap();
            for item in split_top_level_terms(terms_text) {
                let inner = item.strip_prefix('(').unwrap().strip_suffix(')').unwrap();
                let (deg_s, coeff_bracket) = inner.split_once(',').unwrap();
                let deg: u64 = deg_s.parse().unwrap();
                let coeff_terms = coeff_bracket
                    .strip_prefix('[')
                    .unwrap()
                    .strip_suffix(']')
                    .unwrap();
                let coeff_poly = parse_rat_poly(&qx, coeff_terms, context);
                let coeff = nf.from_polynomial(&coeff_poly, context).unwrap();
                let c_poly = ring.constant(&coeff, context).unwrap();
                let x_deg = ring.power(&x, deg, context).unwrap();
                let term = ring.multiply(&c_poly, &x_deg, context).unwrap();
                acc = ring.add(&acc, &term, context).unwrap();
            }
            return ErasedPolynomial::from_number_field(ring, acc, context).unwrap();
        }
        panic!("unrecognized erased polynomial display header: {header}");
    }

    let mut c = ctx(Limits::new());
    for poly in build_five_ring_polynomials(&mut c) {
        let text = poly.display(&mut c).unwrap();
        let reparsed = parse_erased_display(&text, &mut c);
        assert!(
            poly.equals(&reparsed, &mut c).unwrap(),
            "display round-trip failed for {text}"
        );
    }
}

// ---------------------------------------------------------------------------
// Shared Criterion RB: 6 representative inputs across construct / clone / compare
// ---------------------------------------------------------------------------

enum RepresentativeInput {
    Term(Term),
    Truth(Truth),
    PolyQ(ErasedPolynomial),
    PolyFp(ErasedPolynomial),
    Binary64(Binary64Value),
    DeepWrapped(KindDescriptor, DeepChainAtom),
}

impl RepresentativeInput {
    fn label(&self) -> &'static str {
        match self {
            Self::Term(_) => "Term",
            Self::Truth(_) => "Truth",
            Self::PolyQ(_) => "ErasedPolynomial(Q[x])",
            Self::PolyFp(_) => "ErasedPolynomial(F_7[x])",
            Self::Binary64(_) => "Binary64Value",
            Self::DeepWrapped(_, _) => "DeepWrapped(depth=48)",
        }
    }

    fn construct(&self, context: &mut Context) -> kalyx::Result<Value> {
        match self {
            Self::Term(t) => Value::from_term(t.clone(), context),
            Self::Truth(t) => Value::from_truth(*t, context),
            Self::PolyQ(p) | Self::PolyFp(p) => Value::from_polynomial(p.clone(), context),
            Self::Binary64(b) => Value::from_binary64(*b, context),
            Self::DeepWrapped(desc, atom) => Value::from_atom(*desc, atom.clone(), context),
        }
    }
}

fn six_representative_inputs() -> [RepresentativeInput; 6] {
    let mut c = ctx(Limits::new());
    let term = parse("x^3 + 2*x^2 + 3*x + 1", &mut c).unwrap();
    let truth = Truth::True;

    let qx = PolynomialRing::new(Rationals, "x", &mut c).unwrap();
    let q_poly = qx
        .expand(&parse("x^2 + 1/2*x - 3", &mut c).unwrap(), &mut c)
        .unwrap();
    let poly_q = ErasedPolynomial::from_rationals(qx, q_poly, &mut c).unwrap();

    let f7 = PrimeField::new(7, &mut c).unwrap();
    let f7x = PolynomialRing::new(f7, "x", &mut c).unwrap();
    let x_f7 = f7x.generator(&mut c).unwrap();
    let two_f7 = f7x
        .constant(
            &f7.from_integer(&Integer::from(2_i64), &mut c).unwrap(),
            &mut c,
        )
        .unwrap();
    let five_f7 = f7x
        .constant(
            &f7.from_integer(&Integer::from(5_i64), &mut c).unwrap(),
            &mut c,
        )
        .unwrap();
    let three_f7 = f7x
        .constant(
            &f7.from_integer(&Integer::from(3_i64), &mut c).unwrap(),
            &mut c,
        )
        .unwrap();
    let x2_f7 = f7x.multiply(&x_f7, &x_f7, &mut c).unwrap();
    let p_f7 = f7x
        .add(
            &f7x.add(
                &f7x.multiply(&two_f7, &x2_f7, &mut c).unwrap(),
                &f7x.multiply(&five_f7, &x_f7, &mut c).unwrap(),
                &mut c,
            )
            .unwrap(),
            &three_f7,
            &mut c,
        )
        .unwrap();
    let poly_fp = ErasedPolynomial::from_prime_field(f7x, p_f7, &mut c).unwrap();

    let b64 = Binary64Value::from_bits(0x3ff8_0000_0000_0000, &mut c).unwrap();
    let deep_desc = KindDescriptor::extension("rb-deep-chain", 0x66, false).unwrap();
    let deep_atom = DeepChainAtom::new(48);

    [
        RepresentativeInput::Term(term),
        RepresentativeInput::Truth(truth),
        RepresentativeInput::PolyQ(poly_q),
        RepresentativeInput::PolyFp(poly_fp),
        RepresentativeInput::Binary64(b64),
        RepresentativeInput::DeepWrapped(deep_desc, deep_atom),
    ]
}

#[test]
fn value_model_rb_exact_and_minus_one_budgets_and_rollback() {
    let inputs = six_representative_inputs();

    for input in &inputs {
        let label = input.label();
        let mut setup = ctx(Limits::new());
        let val_a = input.construct(&mut setup).unwrap();
        let val_b = input.construct(&mut setup).unwrap();
        let storage = val_a.storage();
        assert!(storage.nodes >= 1, "{label}");
        assert!(storage.bytes >= 1, "{label}");

        // --- 1. construct: exact vs exact-minus-1 on work, nodes, bytes ---
        let mut measure_c = ctx(Limits::new());
        let _ = input.construct(&mut measure_c).unwrap();
        let w_construct = measure_c.work_used();
        assert!(w_construct >= 1, "{label}");

        let mut ok_w = ctx(Limits::new().with_max_work(w_construct));
        assert!(
            input.construct(&mut ok_w).is_ok(),
            "{label} construct exact work"
        );
        let mut fail_w = ctx(Limits::new().with_max_work(w_construct - 1));
        let reserved_w = fail_w.reserve(Storage::new(1, 1)).unwrap();
        let retained_before = fail_w.retained();
        let err = input.construct(&mut fail_w).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::ResourceLimit, "{label}");
        assert_eq!(
            err.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::Work),
            "{label}"
        );
        assert_eq!(fail_w.retained(), retained_before, "{label}");
        fail_w.release(reserved_w);
        assert_eq!(fail_w.retained(), Storage::ZERO);

        let mut ok_n = ctx(Limits::new().with_max_nodes(storage.nodes));
        assert!(
            input.construct(&mut ok_n).is_ok(),
            "{label} construct exact nodes"
        );
        let mut fail_n = ctx(Limits::new().with_max_nodes(storage.nodes - 1));
        let err = input.construct(&mut fail_n).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::ResourceLimit, "{label}");
        assert_eq!(
            err.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::Nodes),
            "{label}"
        );
        assert_eq!(err.exceeded().unwrap().scope(), Some(LimitScope::Value));
        assert_eq!(fail_n.retained(), Storage::ZERO);

        let mut ok_b = ctx(Limits::new().with_max_storage_bytes(storage.bytes));
        assert!(
            input.construct(&mut ok_b).is_ok(),
            "{label} construct exact bytes"
        );
        let mut fail_b = ctx(Limits::new().with_max_storage_bytes(storage.bytes - 1));
        let err = input.construct(&mut fail_b).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::ResourceLimit, "{label}");
        assert_eq!(
            err.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::StorageBytes),
            "{label}"
        );
        assert_eq!(err.exceeded().unwrap().scope(), Some(LimitScope::Value));
        assert_eq!(fail_b.retained(), Storage::ZERO);

        // --- 2. clone: exact vs exact-minus-1 on work, nodes, bytes ---
        let mut measure_cl = ctx(Limits::new());
        let _ = val_a.clone_checked(&mut measure_cl).unwrap();
        let w_clone = measure_cl.work_used();
        assert!(w_clone >= 1, "{label}");

        let mut ok_cl_w = ctx(Limits::new().with_max_work(w_clone));
        assert!(
            val_a.clone_checked(&mut ok_cl_w).is_ok(),
            "{label} clone exact work"
        );
        let mut fail_cl_w = ctx(Limits::new().with_max_work(w_clone - 1));
        let err = val_a.clone_checked(&mut fail_cl_w).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::ResourceLimit, "{label}");
        assert_eq!(
            err.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::Work),
            "{label}"
        );
        assert_eq!(fail_cl_w.retained(), Storage::ZERO);

        let mut ok_cl_n = ctx(Limits::new().with_max_nodes(storage.nodes));
        assert!(
            val_a.clone_checked(&mut ok_cl_n).is_ok(),
            "{label} clone exact nodes"
        );
        let mut fail_cl_n = ctx(Limits::new().with_max_nodes(storage.nodes - 1));
        let err = val_a.clone_checked(&mut fail_cl_n).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::ResourceLimit, "{label}");
        assert_eq!(
            err.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::Nodes),
            "{label}"
        );

        let mut ok_cl_b = ctx(Limits::new().with_max_storage_bytes(storage.bytes));
        assert!(
            val_a.clone_checked(&mut ok_cl_b).is_ok(),
            "{label} clone exact bytes"
        );
        let mut fail_cl_b = ctx(Limits::new().with_max_storage_bytes(storage.bytes - 1));
        let err = val_a.clone_checked(&mut fail_cl_b).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::ResourceLimit, "{label}");
        assert_eq!(
            err.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::StorageBytes),
            "{label}"
        );

        // --- 3. compare (`equal` and `stored_eq`): exact vs exact-minus-1 on work ---
        let mut measure_eq = ctx(Limits::new());
        assert_eq!(val_a.equal(&val_b, &mut measure_eq).unwrap(), Truth::True);
        let w_eq = measure_eq.work_used();
        assert!(w_eq >= 1, "{label}");

        let mut ok_eq = ctx(Limits::new().with_max_work(w_eq));
        assert_eq!(val_a.equal(&val_b, &mut ok_eq).unwrap(), Truth::True);
        let mut fail_eq = ctx(Limits::new().with_max_work(w_eq - 1));
        let err = val_a.equal(&val_b, &mut fail_eq).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::ResourceLimit, "{label}");
        assert_eq!(
            err.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::Work),
            "{label}"
        );
        assert_eq!(fail_eq.retained(), Storage::ZERO);

        let mut measure_seq = ctx(Limits::new());
        assert!(val_a.stored_eq(&val_b, &mut measure_seq).unwrap());
        let w_seq = measure_seq.work_used();
        let mut ok_seq = ctx(Limits::new().with_max_work(w_seq));
        assert!(val_a.stored_eq(&val_b, &mut ok_seq).unwrap());
        let mut fail_seq = ctx(Limits::new().with_max_work(w_seq - 1));
        let err = val_a.stored_eq(&val_b, &mut fail_seq).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::ResourceLimit, "{label}");
        assert_eq!(
            err.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::Work),
            "{label}"
        );

        // Inputs remain untouched after every failed attempt.
        let mut verify_c = ctx(Limits::new());
        assert_eq!(val_a.storage(), storage);
        assert_eq!(val_b.storage(), storage);
        assert_eq!(val_a.equal(&val_b, &mut verify_c).unwrap(), Truth::True);
        assert!(val_a.stored_eq(&val_b, &mut verify_c).unwrap());
    }
}

#[test]
fn value_model_rb_cancellation_at_every_charge_point_preserves_inputs_and_retained() {
    let inputs = six_representative_inputs();

    for input in &inputs {
        let label = input.label();
        let mut setup = ctx(Limits::new());
        let val_a = input.construct(&mut setup).unwrap();
        let val_b = input.construct(&mut setup).unwrap();
        let snapshot_a = input.construct(&mut setup).unwrap();
        let snapshot_b = input.construct(&mut setup).unwrap();
        let initial_storage = val_a.storage();

        // Helper closure: measure K charge points, then cancel at every i in 1..=K.
        let check_op = |op_name: &str, op: &dyn Fn(&mut Context) -> kalyx::Result<()>| {
            let (probe_count, polls) = CountingCancelProbe::new(None);
            let (clock_count, _) = FakeClock::new(0, 1);
            let mut count_ctx = Context::with_observers(
                Limits::new(),
                Box::new(clock_count),
                Box::new(probe_count),
            );
            op(&mut count_ctx).unwrap();
            let k = polls.load(Ordering::SeqCst);
            assert!(
                k >= 1,
                "{label} {op_name}: expected at least 1 charge point"
            );

            for cancel_at in 1..=k {
                let (probe, _) = CountingCancelProbe::new(Some(cancel_at));
                let (clock, _) = FakeClock::new(0, 1);
                let mut cancel_ctx =
                    Context::with_observers(Limits::new(), Box::new(clock), Box::new(probe));
                // Keep a non-zero temporary reservation to verify `retained()` stays unchanged.
                let temp = cancel_ctx.reserve(Storage::new(2, 16)).unwrap();
                let retained_before = cancel_ctx.retained();

                let err = op(&mut cancel_ctx).unwrap_err();
                assert_eq!(
                    err.kind(),
                    ErrorKind::Cancelled,
                    "{label} {op_name} cancel_at={cancel_at}/{k}"
                );
                assert_eq!(
                    cancel_ctx.retained(),
                    retained_before,
                    "{label} {op_name} retained changed on cancel_at={cancel_at}"
                );
                cancel_ctx.release(temp);
                assert_eq!(cancel_ctx.retained(), Storage::ZERO);
            }
        };

        check_op("construct", &|c| input.construct(c).map(|_| ()));
        check_op("clone", &|c| val_a.clone_checked(c).map(|_| ()));
        check_op("equal", &|c| val_a.equal(&val_b, c).map(|_| ()));
        check_op("stored_eq", &|c| val_a.stored_eq(&val_b, c).map(|_| ()));

        // Verify inputs were never mutated across all cancellation points.
        let mut verify = ctx(Limits::new());
        assert_eq!(val_a.storage(), initial_storage, "{label}");
        assert_eq!(val_b.storage(), initial_storage, "{label}");
        assert_eq!(val_a.equal(&snapshot_a, &mut verify).unwrap(), Truth::True);
        assert_eq!(val_b.equal(&snapshot_b, &mut verify).unwrap(), Truth::True);
    }
}

#[test]
fn value_model_rb_deadline_with_injected_fake_clock() {
    let inputs = six_representative_inputs();

    for input in &inputs {
        let label = input.label();
        let mut setup = ctx(Limits::new());
        let val_a = input.construct(&mut setup).unwrap();
        let val_b = input.construct(&mut setup).unwrap();

        type ValueOp<'a> = &'a dyn Fn(&mut Context) -> kalyx::Result<()>;
        let ops: [(&str, ValueOp<'_>); 4] = [
            ("construct", &|c| input.construct(c).map(|_| ())),
            ("clone", &|c| val_a.clone_checked(c).map(|_| ())),
            ("equal", &|c| val_a.equal(&val_b, c).map(|_| ())),
            ("stored_eq", &|c| val_a.stored_eq(&val_b, c).map(|_| ())),
        ];

        for (op_name, op) in ops {
            // Fake clock far before deadline succeeds.
            let (ok_clock, _) = FakeClock::new(10, 1);
            let mut ok_ctx = Context::with_observers(
                Limits::new(),
                Box::new(ok_clock),
                Box::new(CancelFlag::new()),
            )
            .with_deadline(1_000_000);
            assert!(op(&mut ok_ctx).is_ok(), "{label} {op_name} before deadline");

            // Fake clock already at deadline fails immediately with DeadlineExceeded.
            let (exp_clock, _) = FakeClock::new(500, 10);
            let mut exp_ctx = Context::with_observers(
                Limits::new(),
                Box::new(exp_clock),
                Box::new(CancelFlag::new()),
            )
            .with_deadline(500);
            let reserved = exp_ctx.reserve(Storage::new(1, 8)).unwrap();
            let retained_before = exp_ctx.retained();
            let err = op(&mut exp_ctx).unwrap_err();
            assert_eq!(
                err.kind(),
                ErrorKind::DeadlineExceeded,
                "{label} {op_name} at deadline"
            );
            assert_eq!(exp_ctx.retained(), retained_before);
            exp_ctx.release(reserved);
            assert_eq!(exp_ctx.retained(), Storage::ZERO);
        }
    }
}

#[test]
fn value_model_rb_deep_wrapped_value_passes_on_2_mib_stack() {
    const TWO_MIB: usize = 2 * 1024 * 1024;
    let handle = std::thread::Builder::new()
        .name("rb-deep-value-2mib".to_owned())
        .stack_size(TWO_MIB)
        .spawn(|| {
            let limits = Limits::new()
                .with_max_work(5_000_000)
                .with_max_depth(2_048)
                .with_max_nodes(200_000)
                .with_max_storage_bytes(4_000_000);
            let mut c = ctx(limits);

            // 1. Deep explicit-stack custom AtomPayload wrapped in Value (depth 4,096).
            let deep_desc = KindDescriptor::extension("rb-deep-2mib", 0x67, false).unwrap();
            let v1 = Value::from_atom(deep_desc, DeepChainAtom::new(4_096), &mut c).unwrap();
            let v2 = Value::from_atom(deep_desc, DeepChainAtom::new(4_096), &mut c).unwrap();
            assert_eq!(v1.storage(), Storage::new(4_097, 4_097 * 8));
            let v1_clone = v1.clone_checked(&mut c).unwrap();
            assert_eq!(v1.equal(&v2, &mut c).unwrap(), Truth::True);
            assert!(v1_clone.stored_eq(&v2, &mut c).unwrap());
            drop(v1_clone);
            drop(v1);
            drop(v2);

            // 2. Deep canonical Term wrapped in Value (nested sum/power tree of depth 512).
            let x = Term::symbol("x", &mut c).unwrap();
            let one = Term::number(Rational::from(1_i64), &mut c).unwrap();
            let mut deep_term = x.clone();
            for _ in 0..512 {
                let sum = Term::sum(&[deep_term, one.clone()], &mut c).unwrap();
                deep_term = Term::power(&sum, 2, &mut c).unwrap();
            }
            let vt1 = Value::from_term(deep_term.clone(), &mut c).unwrap();
            let vt2 = Value::from_term(deep_term, &mut c).unwrap();
            let vt1_clone = vt1.clone_checked(&mut c).unwrap();
            assert_eq!(vt1.storage(), vt2.storage());
            assert_eq!(vt1.equal(&vt2, &mut c).unwrap(), Truth::True);
            assert!(vt1_clone.stored_eq(&vt2, &mut c).unwrap());
            drop(vt1_clone);
            drop(vt1);
            drop(vt2);
        })
        .expect("spawn 2 MiB thread");

    handle
        .join()
        .expect("2 MiB thread completed without panic or stack overflow");
}

#[test]
fn value_model_rb_256_seeded_random_inputs_zero_panics() {
    struct Rng(u64);
    impl Rng {
        fn next_u64(&mut self) -> u64 {
            self.0 = self
                .0
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            self.0
        }
        fn next_range(&mut self, bound: u64) -> u64 {
            (self.next_u64() >> 17) % bound
        }
    }

    let mut rng = Rng(0x5641_4C55_455F_5242);
    let mut setup = ctx(Limits::new().with_max_work(5_000_000));
    let qx = PolynomialRing::new(Rationals, "x", &mut setup).unwrap();
    let f7 = PrimeField::new(7, &mut setup).unwrap();
    let f7x = PolynomialRing::new(f7, "x", &mut setup).unwrap();
    let zx = PolynomialRing::new(Integers, "x", &mut setup).unwrap();
    let z12 = ResidueRing::new(&Integer::from(12_i64), &mut setup).unwrap();
    let z12x = PolynomialRing::new(z12.clone(), "x", &mut setup).unwrap();
    let nf = make_number_field("x^2 - 2", Some(0), &mut setup);
    let nfx = PolynomialRing::new(nf.clone(), "x", &mut setup).unwrap();
    let ext_desc = KindDescriptor::extension("rb-rand-chain", 0x68, false).unwrap();

    let mut previous: Option<Value> = None;
    let mut succeeded = 0_usize;

    for case_idx in 0..256_usize {
        // Alternate generous and intentionally tight limits across cases.
        let limits = if case_idx % 8 == 7 {
            Limits::new()
                .with_max_work(1 + rng.next_range(12))
                .with_max_nodes(1 + rng.next_range(16))
                .with_max_storage_bytes(4 + rng.next_range(64))
                .with_max_output_bytes(rng.next_range(40))
        } else {
            Limits::new().with_max_work(500_000)
        };
        let mut c = ctx(limits);

        let value_res: kalyx::Result<Value> = match case_idx % 6 {
            0 => {
                // Truth
                let t = match rng.next_range(3) {
                    0 => Truth::False,
                    1 => Truth::True,
                    _ => Truth::Unknown,
                };
                Value::from_truth(t, &mut c)
            }
            1 => {
                // Term
                let a = (rng.next_range(11) as i64) - 5;
                let b = (rng.next_range(11) as i64) - 5;
                let deg = rng.next_range(4);
                let src = format!("{a}*x^{deg} + ({b})");
                parse(&src, &mut c).and_then(|t| Value::from_term(t, &mut c))
            }
            2 => {
                // Binary64Value (including occasional non-finite bit patterns!)
                let bits = if case_idx % 12 == 2 {
                    // Non-finite pattern: +inf, -inf, or NaN
                    let special = [
                        0x7FF0_0000_0000_0000_u64,
                        0xFFF0_0000_0000_0000_u64,
                        0x7FF8_0000_0000_0000_u64 | (rng.next_u64() & 0x0007_FFFF_FFFF_FFFF),
                    ];
                    special[(rng.next_range(3)) as usize]
                } else {
                    rng.next_u64() & !0x7FF0_0000_0000_0000 | ((rng.next_range(0x7FF)) << 52)
                };
                let expected_finite = is_finite_bits(bits);
                match Binary64Value::from_bits(bits, &mut c) {
                    Ok(bv) => {
                        assert!(expected_finite, "case {case_idx}");
                        assert_eq!(bv.storage(), BINARY64_STORAGE);
                        let _ = bv.display(&mut c);
                        Value::from_binary64(bv, &mut c)
                    }
                    Err(err) => {
                        if !expected_finite {
                            assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::InvalidEncoding));
                        } else {
                            assert_ne!(err.kind(), ErrorKind::Fault(FaultKind::Internal));
                        }
                        Err(err)
                    }
                }
            }
            3 => {
                // ErasedPolynomial over Q[x] or Z[x]
                let coeff = (rng.next_range(9) as i64) - 4;
                if rng.next_range(2) == 0 {
                    let src = format!("{coeff}*x + 1/2");
                    parse(&src, &mut c)
                        .and_then(|t| qx.expand(&t, &mut c))
                        .and_then(|p| ErasedPolynomial::from_rationals(qx.clone(), p, &mut c))
                        .and_then(|ep| {
                            let _ = ep.display(&mut c);
                            Value::from_polynomial(ep, &mut c)
                        })
                } else {
                    zx.constant(&Integer::from(coeff), &mut c)
                        .and_then(|p| ErasedPolynomial::from_integers(zx.clone(), p, &mut c))
                        .and_then(|ep| {
                            let _ = ep.display(&mut c);
                            Value::from_polynomial(ep, &mut c)
                        })
                }
            }
            4 => {
                // ErasedPolynomial over F_7[x], (Z/12Z)[x], or Q(sqrt(2))[x]
                let k = (rng.next_range(7) as i64) - 3;
                match rng.next_range(3) {
                    0 => f7
                        .from_integer(&Integer::from(k), &mut c)
                        .and_then(|coeff| f7x.constant(&coeff, &mut c))
                        .and_then(|p| ErasedPolynomial::from_prime_field(f7x.clone(), p, &mut c))
                        .and_then(|ep| {
                            let _ = ep.display(&mut c);
                            Value::from_polynomial(ep, &mut c)
                        }),
                    1 => z12
                        .from_integer(&Integer::from(k), &mut c)
                        .and_then(|coeff| z12x.constant(&coeff, &mut c))
                        .and_then(|p| ErasedPolynomial::from_residue_ring(z12x.clone(), p, &mut c))
                        .and_then(|ep| {
                            let _ = ep.display(&mut c);
                            Value::from_polynomial(ep, &mut c)
                        }),
                    _ => nf
                        .generator(&mut c)
                        .and_then(|g| nfx.constant(&g, &mut c))
                        .and_then(|p| ErasedPolynomial::from_number_field(nfx.clone(), p, &mut c))
                        .and_then(|ep| {
                            let _ = ep.display(&mut c);
                            Value::from_polynomial(ep, &mut c)
                        }),
                }
            }
            _ => {
                // Deep wrapped extension value
                let depth = (rng.next_range(32) + 1) as usize;
                Value::from_atom(ext_desc, DeepChainAtom::new(depth), &mut c)
            }
        };

        match value_res {
            Ok(val) => {
                succeeded += 1;
                assert!(val.storage().nodes >= 1, "case {case_idx}");
                let _ = val.clone_checked(&mut c);
                let _ = val.equal(&val, &mut c);
                let _ = val.stored_eq(&val, &mut c);
                if let Some(prev) = &previous {
                    let _ = val.equal(prev, &mut c);
                    let _ = val.stored_eq(prev, &mut c);
                    if let (Some(p1), Some(p2)) = (val.as_polynomial(), prev.as_polynomial()) {
                        let _ = p1.add(p2, &mut c);
                    }
                }
                if val.descriptor() == KIND_BINARY64 {
                    assert!(val.as_binary64().is_some());
                } else if val.descriptor() == KIND_POLYNOMIAL {
                    assert!(val.as_polynomial().is_some());
                }
                previous = Some(val);
            }
            Err(err) => {
                assert_ne!(
                    err.kind(),
                    ErrorKind::Fault(FaultKind::Internal),
                    "case {case_idx} hit Internal fault: {err:?}"
                );
            }
        }
        assert_eq!(
            c.retained(),
            Storage::ZERO,
            "case {case_idx} leaked retained"
        );
    }

    assert!(
        succeeded >= 180,
        "expected most random cases to construct cleanly, got {succeeded}"
    );
}
