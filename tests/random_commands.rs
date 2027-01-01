//! Integration tests of the operations `rand-stream`, `rand-fork`, `rand-int` and
//! `rand-permute` through the command entry: their lines, the operand that each
//! error is about, the number of integers, exact limits, cancellation at every
//! charge point, a deadline in the middle, the session that an interrupted
//! request leaves, nesting on a thread stack of 2 MiB and random requests. The
//! vectors of the integers and the permutations are in
//! `src/random/sampling_tests.rs`.

#![allow(
    clippy::unwrap_used,
    clippy::panic,
    reason = "integration tests unwrap setup values and panic with context on failed assertions"
)]

#[allow(
    dead_code,
    reason = "the test support module also serves other integration test files"
)]
mod support;

#[path = "support/boundaries.rs"]
mod boundaries;

use std::collections::BTreeSet;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use boundaries::{Probe, assert_boundaries};
use kalyx::command::serialize;
use kalyx::context::{CancelFlag, Clock, Storage};
use kalyx::session::Session;
use kalyx::{
    Context, Error, ErrorKind, FaultKind, LimitAmount, LimitField, LimitId, Limits, Outcome,
    Request, Settled, Span, execute,
};
use support::{Sequence, case};

/// The key of the seed 42, in hexadecimal digits.
const KEY: &str = "c6f4e2dd40950b7ab9330441fa9e09451fec26b7227544b20910de3c50c18aaf";

/// The encoding of the stream of the seed 42 that has no blocks left.
const ENDED: &str = "\"014d01c6f4e2dd40950b7ab9330441fa9e09451fec26b7227544b20910de3c50c18aaf\
00081c3846381c0801ffff\"";

/// The nodes of the three streams that [`session`] stores. They count against
/// `max_nodes` in each of its requests.
const STORED: u64 = 3;

const TWO_TO_63: &str = "9223372036854775808";
const TWO_TO_64: &str = "18446744073709551616";
const TEN_TO_30: &str = "1000000000000000000000000000000";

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
        .with_max_depth(1 << 20)
}

/// The request of `operation` on `input` with `operands`.
fn request(operation: &str, input: &str, operands: &[(&str, &str)]) -> Request {
    let request = Request::new(operation, "", input);
    operands.iter().fold(request, |request, (role, text)| {
        request.with_operand(role, text)
    })
}

fn run_in(session: &mut Session, request: &Request, limits: Limits) -> Outcome {
    let request = request.clone().with_context_version(session.version());
    let mut c = context(limits);
    let outcome = session.execute(&request, &mut c);
    assert_eq!(c.retained(), Storage::ZERO);
    outcome
}

fn define(session: &mut Session, name: &str, request: Request) {
    let request = request.with_context_version(session.version());
    let outcome = session.define(name, &request, &mut context(wide()));
    assert!(outcome.result().is_ok(), "{name}: {:?}", outcome.result());
}

/// A session with the stream `s` of the seed 42, the stream `e` that has no
/// blocks left, and the stream `f` with three labels, [`STORED`] nodes together.
fn session() -> Session {
    let mut session = Session::new();
    define(&mut session, "s", request("rand-stream", "42", &[]));
    define(&mut session, "e", request("decode-value", ENDED, &[]));
    define(
        &mut session,
        "f",
        request("rand-fork", "s", &[("label", "1")]),
    );
    for label in ["2", "3"] {
        define(
            &mut session,
            "f",
            request("rand-fork", "f", &[("label", label)]),
        );
    }
    session
}

/// The output line of `outcome` without its first four fields, the kind of the
/// line and the three versions.
fn shown(outcome: &Outcome) -> String {
    let line = String::from_utf8(serialize(outcome, &mut context(wide())).unwrap()).unwrap();
    line.splitn(5, '\t').last().unwrap().to_owned()
}

fn error(outcome: &Outcome) -> &Error {
    match outcome.result() {
        Err(error) => error,
        other => panic!("no error: {other:?}"),
    }
}

fn assert_limit(found: &Error, field: LimitField) {
    assert_eq!(found.kind(), ErrorKind::ResourceLimit, "{found:?}");
    assert_eq!(found.exceeded().unwrap().id(), &LimitId::Field(field));
}

/// Checks that the only frame of `found` is the operand `index` of `operation`.
fn assert_operand(found: &Error, operation: &str, index: u64) {
    let frames: Vec<(&str, u64)> = found
        .frames()
        .iter()
        .map(|frame| (frame.name(), frame.operand_index()))
        .collect();
    assert_eq!(frames, [(operation, index)], "{found:?}");
}

/// The display text of the stream of the seed 42 at `counter`.
fn stream_at(counter: u64) -> String {
    format!("random-stream(chacha20, key=0x{KEY}, counter={counter}, path=[])")
}

/// The display text of the record of a sample from the stream of the seed 42 at
/// its start: the blocks used, and the key with the list under it.
fn record(consumed: u64, entry: &str) -> String {
    let stream = stream_at(consumed);
    format!("record(algorithm: \"chacha20\", consumed: {consumed}, stream: {stream}, {entry})")
}

// ---------------------------------------------------------------------------
// The values

#[test]
fn a_seed_gives_the_same_stream_with_and_without_a_session() {
    let of_minus_129 = "6cd1f7bd496fb6521383f03d2b9fbb4f95c4d8e443a7e2b62fbcbd2125042bcb";
    for (input, operands, key) in [
        ("42", &[][..], KEY),
        ("2*21", &[][..], KEY),
        ("42", &[("algorithm", " chacha20\t")][..], KEY),
        ("-129", &[("algorithm", "chacha20")][..], of_minus_129),
    ] {
        let request = request("rand-stream", input, operands);
        let stream = format!("random-stream(chacha20, key=0x{key}, counter=0, path=[])");
        let expected = format!("random-stream\t{stream}\t-\t-\n");
        let alone = execute(&request, &mut context(Limits::new()));
        assert_eq!(shown(&alone), expected);
        let in_session = run_in(&mut Session::new(), &request, Limits::new());
        assert_eq!(shown(&in_session), expected);
    }
}

#[test]
fn a_fork_has_the_key_of_its_label_and_leaves_the_stream_as_it_was() {
    let mut session = session();
    let of_one = "a398490daa6ad55ca1ba97cbd677cbb32ccbff9f60d420151fe1363af92cc10f";
    let of_greatest = "1a08973b2bb51cc54983b7994d795b2daaeb6963ec85eac8b3627f282bf9ee5b";
    let greatest = u64::MAX.to_string();
    for (label, key) in [("1", of_one), (&*greatest, of_greatest)] {
        let outcome = run_in(
            &mut session,
            &request("rand-fork", "s", &[("label", label)]),
            Limits::new(),
        );
        let stream = format!("random-stream(chacha20, key=0x{key}, counter=0, path=[{label}])");
        assert_eq!(shown(&outcome), format!("random-stream\t{stream}\t-\t-\n"));
    }
    let stored = run_in(
        &mut session,
        &request("session-get", "", &[("name", "s")]),
        Limits::new(),
    );
    assert_eq!(
        shown(&stored),
        format!("random-stream\t{}\t-\t-\n", stream_at(0))
    );
}

#[test]
fn integers_and_permutations_are_records_with_the_stream_after_them() {
    let mut session = session();
    let low = format!("-{TEN_TO_30}");
    let wide_values = "-299126419752770610755179428389, -482417910437962778052560958609, \
                       620536903819313496216475832759, 806859502138289890555462170738, \
                       -951932447272899934574358584103";
    for (request, consumed, entry) in [
        (
            request("rand-int", "s", &[("low", "1"), ("high", "6")]),
            1,
            "values: list(1)",
        ),
        (
            request(
                "rand-int",
                "s",
                &[("count", "9"), ("high", "6"), ("low", "1")],
            ),
            2,
            "values: list(1, 6, 5, 5, 1, 2, 5, 6, 4)",
        ),
        (
            request(
                "rand-int",
                "s",
                &[("low", "7"), ("high", "7"), ("count", "3")],
            ),
            0,
            "values: list(7, 7, 7)",
        ),
        (
            request(
                "rand-int",
                "s",
                &[("low", "1"), ("high", "6"), ("count", "0")],
            ),
            0,
            "values: list()",
        ),
        (
            request(
                "rand-int",
                "s",
                &[("low", &low), ("high", TEN_TO_30), ("count", "5")],
            ),
            2,
            &*format!("values: list({wide_values})"),
        ),
        (
            request("rand-permute", "list(1, 2, 3, 4, 5)", &[("stream", "s")]),
            1,
            "value: list(5, 2, 3, 4, 1)",
        ),
        (
            request("rand-permute", "[]", &[("stream", "s")]),
            0,
            "value: list()",
        ),
        (
            request("rand-permute", "[x]", &[("stream", "s")]),
            0,
            "value: list(x)",
        ),
    ] {
        let outcome = run_in(&mut session, &request, Limits::new());
        let expected = format!("record\t{}\t-\t-\n", record(consumed, entry));
        assert_eq!(shown(&outcome), expected, "{request:?}");
    }
}

// The stream of a record goes on where the record ended, and a request on the
// stream before it gives the same record again.
#[test]
fn the_stream_of_a_record_goes_on_after_it() {
    let mut session = session();
    let dice = |input: &str| {
        let operands = [("low", "1"), ("high", "6"), ("count", "3")];
        request("rand-int", input, &operands)
    };
    define(&mut session, "r", dice("s"));
    define(
        &mut session,
        "t",
        request("col-field", "r", &[("field", "stream")]),
    );
    let next = shown(&run_in(&mut session, &dice("t"), Limits::new()));
    let stream = stream_at(2);
    assert_eq!(
        next,
        format!(
            "record\trecord(algorithm: \"chacha20\", consumed: 1, stream: {stream}, \
             values: list(4, 1, 5))\t-\t-\n"
        )
    );
    let again = shown(&run_in(&mut session, &dice("s"), Limits::new()));
    assert!(
        again.contains(&record(1, "values: list(1, 6, 5)")),
        "{again}"
    );
}

// 256 seeds: a stream, a fork of it, integers from the fork, the stream after
// them and a permutation from that one, in two sessions.
#[test]
fn a_sequence_of_requests_gives_the_same_lines_in_every_session() {
    let mut sequence = Sequence::new(0x5712_0030);
    let mut different = BTreeSet::new();
    for _ in 0..256 {
        let (seed, label) = (sequence.next().to_string(), sequence.next().to_string());
        let low = sequence.next_in(-1_000, 0).to_string();
        let high = sequence.next().to_string();
        let count = sequence.index(12).to_string();
        let sampled = [("low", &*low), ("high", &*high), ("count", &*count)];
        let steps = [
            ("s", request("rand-stream", &seed, &[])),
            ("f", request("rand-fork", "s", &[("label", &label)])),
            ("r", request("rand-int", "f", &sampled)),
            ("t", request("col-field", "r", &[("field", "stream")])),
            (
                "p",
                request("rand-permute", "[1, 2, 3, 4, x, y]", &[("stream", "t")]),
            ),
        ];
        let lines = [(); 2].map(|()| {
            let mut session = Session::new();
            let mut lines = String::new();
            for (name, step) in &steps {
                lines.push_str(&shown(&run_in(&mut session, step, Limits::new())));
                define(&mut session, name, step.clone());
            }
            lines
        });
        assert_eq!(lines[0], lines[1]);
        let [first, _] = lines;
        assert!(different.insert(first));
    }
}

// ---------------------------------------------------------------------------
// The errors

// Each error has the frame of the operand that it is about, by its place in the
// request.
#[test]
fn an_operand_of_another_kind_is_refused_at_its_index() {
    use FaultKind::{OutsideDomain, UnknownSymbol, Unsupported};
    let mut session = session();
    let dice = [("low", "1"), ("high", "6")];
    let above = [("label", TWO_TO_64)];
    for (operation, input, operands, index, kind) in [
        ("rand-stream", "1/2", &[][..], 0, Unsupported),
        ("rand-stream", "x + 1", &[], 0, Unsupported),
        ("rand-stream", "\"a\"", &[], 0, Unsupported),
        ("rand-stream", "x", &[], 0, UnknownSymbol),
        ("rand-stream", "s", &[], 0, Unsupported),
        ("rand-fork", "s", &[("label", "-1")], 1, Unsupported),
        ("rand-fork", "s", &[("label", "1/2")], 1, Unsupported),
        ("rand-fork", "s", &above, 1, Unsupported),
        ("rand-fork", "1", &[("label", "1")], 0, Unsupported),
        // The stream comes before the label.
        ("rand-fork", "1", &[("label", "-1")], 0, Unsupported),
        (
            "rand-int",
            "s",
            &[("low", "6"), ("high", "1")],
            0,
            OutsideDomain,
        ),
        (
            "rand-int",
            "s",
            &[("low", "1/2"), ("high", "6")],
            1,
            Unsupported,
        ),
        (
            "rand-int",
            "s",
            &[("low", "1"), ("high", "\"a\"")],
            2,
            Unsupported,
        ),
        (
            "rand-int",
            "s",
            &[("high", "\"a\""), ("low", "1")],
            1,
            Unsupported,
        ),
        (
            "rand-int",
            "s",
            &[("low", "1"), ("high", "6"), ("count", "-1")],
            3,
            Unsupported,
        ),
        (
            "rand-int",
            "s",
            &[("low", "1"), ("high", "6"), ("count", "1/2")],
            3,
            Unsupported,
        ),
        // The bounds are compared before the number of integers.
        (
            "rand-int",
            "s",
            &[("low", "6"), ("high", "1"), ("count", TWO_TO_64)],
            0,
            OutsideDomain,
        ),
        ("rand-int", "e", &dice, 0, OutsideDomain),
        ("rand-int", "list(1)", &dice, 0, Unsupported),
        ("rand-int", "x", &dice, 0, UnknownSymbol),
        (
            "rand-permute",
            "tuple(1, 2)",
            &[("stream", "s")],
            0,
            OutsideDomain,
        ),
        ("rand-permute", "1", &[("stream", "s")], 0, OutsideDomain),
        // The list comes before the stream.
        ("rand-permute", "1", &[("stream", "1")], 0, OutsideDomain),
        (
            "rand-permute",
            "list(1)",
            &[("stream", "1")],
            1,
            Unsupported,
        ),
        (
            "rand-permute",
            "list(1)",
            &[("stream", "x")],
            1,
            UnknownSymbol,
        ),
        (
            "rand-permute",
            "list(1, 2)",
            &[("stream", "e")],
            1,
            OutsideDomain,
        ),
    ] {
        let request = request(operation, input, operands);
        case(format!("{request:?}"), || {
            let outcome = run_in(&mut session, &request, Limits::new());
            let found = error(&outcome);
            assert_eq!(found.kind(), ErrorKind::Fault(kind), "{found:?}");
            assert_eq!(found.span(), None);
            assert_operand(found, operation, index);
        });
    }
    // No word is needed, so the end of the stream is no error.
    for request in [
        request("rand-int", "e", &[("low", "7"), ("high", "7")]),
        request("rand-permute", "list(1)", &[("stream", "e")]),
    ] {
        let line = shown(&run_in(&mut session, &request, Limits::new()));
        assert!(line.contains("consumed: 0, "), "{line}");
    }
}

// Without a session no name has a value, so the operations that take a stream
// fail at its operand.
#[test]
fn a_stream_has_no_text_outside_a_session() {
    for (request, index) in [
        (request("rand-stream", "s", &[]), 0),
        (request("rand-fork", "s", &[("label", "1")]), 0),
        (request("rand-int", "s", &[("low", "1"), ("high", "6")]), 0),
        (request("rand-permute", "list(1)", &[("stream", "s")]), 1),
    ] {
        let outcome = execute(&request, &mut context(Limits::new()));
        let found = error(&outcome);
        assert_eq!(found.kind(), ErrorKind::Fault(FaultKind::UnknownSymbol));
        assert_eq!(found.span(), None);
        assert_operand(found, &request.operation, index);
    }
    let request = request("rand-int", "list(1)", &[("low", "1"), ("high", "6")]);
    let outcome = execute(&request, &mut context(Limits::new()));
    let found = error(&outcome);
    assert_eq!(found.kind(), ErrorKind::Fault(FaultKind::Unsupported));
    assert_operand(found, "rand-int", 0);
}

// All operands are read before the kind of any is looked at, and the name of a
// generator is found with its place in its text.
#[test]
fn a_text_that_cannot_be_read_comes_before_a_value_of_another_kind() {
    let mut session = session();
    for (request, index, span) in [
        (
            request("rand-stream", "42", &[("algorithm", "pcg64")]),
            1,
            (0, 5),
        ),
        (
            request("rand-stream", "1/2", &[("algorithm", " ChaCha20 ")]),
            1,
            (1, 9),
        ),
        (
            request("rand-stream", "42", &[("algorithm", "")]),
            1,
            (0, 0),
        ),
        (
            request("rand-permute", "tuple(1)", &[("stream", "1 +")]),
            1,
            (3, 3),
        ),
        (
            request("rand-int", "1", &[("low", "a"), ("high", "1 +")]),
            1,
            (0, 0),
        ),
        (request("rand-fork", "1", &[("label", "1 +")]), 1, (3, 3)),
    ] {
        case(format!("{request:?}"), || {
            let outcome = run_in(&mut session, &request, Limits::new());
            let found = error(&outcome);
            assert_operand(found, &request.operation, index);
            if request.operands[0].text == "a" {
                // The lower bound is read before the upper one.
                assert_eq!(found.kind(), ErrorKind::Fault(FaultKind::UnknownSymbol));
                return;
            }
            assert_eq!(found.kind(), ErrorKind::Fault(FaultKind::Syntax));
            assert_eq!(found.span(), Span::new(span.0, span.1));
        });
    }
}

// A number of integers that the limit does not admit is refused before the first
// of them, for less work than one unit for each of the least such number: that of
// reading the operands.
#[test]
fn too_many_integers_are_refused_before_the_first() {
    let mut session = session();
    let mut work = BTreeSet::new();
    for count in ["8193", "999999999999", TWO_TO_63, TWO_TO_64, TEN_TO_30] {
        for bounds in [("7", "7"), ("1", "6")] {
            let operands = [("low", bounds.0), ("high", bounds.1), ("count", count)];
            let request = request("rand-int", "s", &operands);
            let request = request.with_context_version(session.version());
            let c = &mut context(Limits::new());
            let outcome = session.execute(&request, c);
            assert_limit(error(&outcome), LimitField::Nodes);
            assert_operand(error(&outcome), "rand-int", 0);
            // An amount that is not a `u64` is stated by a bound.
            let amount = match count.parse::<u64>() {
                Ok(count) => LimitAmount::Required(STORED + count),
                Err(_) => LimitAmount::Bound(u64::MAX),
            };
            assert_eq!(error(&outcome).exceeded().unwrap().amount(), amount);
            work.insert(c.work_used());
        }
    }
    assert!(work.iter().all(|work| *work < 1_000), "{work:?}");
    let operands = [("low", "7"), ("high", "7"), ("count", TWO_TO_64)];
    let most = Limits::new().with_max_nodes(u64::MAX);
    let outcome = run_in(&mut session, &request("rand-int", "s", &operands), most);
    assert_limit(error(&outcome), LimitField::Nodes);
}

// The record has five nodes beside those of its integers: itself, the name of the
// generator, the number of blocks, the stream and the list.
#[test]
fn the_record_is_refused_after_its_integers_were_drawn() {
    let mut session = session();
    let operands = [("low", "1"), ("high", "6"), ("count", "20")];
    let request = request("rand-int", "s", &operands).with_context_version(session.version());
    let mut work = Vec::new();
    for nodes in 19..25 {
        let limits = Limits::new().with_max_nodes(STORED + nodes);
        let c = &mut context(limits);
        let outcome = session.execute(&request, c);
        assert_limit(error(&outcome), LimitField::Nodes);
        assert_operand(error(&outcome), "rand-int", 0);
        work.push(c.work_used());
    }
    // The 20 integers take three blocks.
    assert!(
        work[1..]
            .iter()
            .all(|after| *after >= work[0] + 20 + 3 * 64)
    );
    let limits = Limits::new().with_max_nodes(STORED + 25);
    assert!(run_in(&mut session, &request, limits).result().is_ok());
}

#[test]
fn a_path_that_is_full_is_not_forked() {
    let mut bytes = format!("014d01{KEY}ff80ff");
    bytes.push_str(&"ff".repeat(128));
    let mut session = Session::new();
    let input = format!("\"{bytes}\"");
    define(&mut session, "d", request("decode-value", &input, &[]));
    let fork = request("rand-fork", "d", &[("label", "0")]);
    let outcome = run_in(&mut session, &fork, Limits::new());
    assert_limit(error(&outcome), LimitField::Depth);
    assert_operand(error(&outcome), "rand-fork", 0);
    let deeper = Limits::new().with_max_depth(129);
    assert!(run_in(&mut session, &fork, deeper).result().is_ok());
}

// ---------------------------------------------------------------------------
// Limits, cancellation and deadlines

/// Requests in [`session`] that take every way of the four operations.
fn representative() -> Vec<Request> {
    let low = format!("-{TEN_TO_30}");
    vec![
        request("rand-stream", "42", &[]),
        request("rand-stream", "-129", &[("algorithm", "chacha20")]),
        request("rand-fork", "s", &[("label", "1")]),
        request("rand-fork", "f", &[("label", "1")]),
        request("rand-int", "s", &[("low", "1"), ("high", "6")]),
        // 14 words of 26 are rejected.
        request(
            "rand-int",
            "s",
            &[("low", "0"), ("high", TWO_TO_63), ("count", "12")],
        ),
        request(
            "rand-int",
            "s",
            &[("low", &low), ("high", TEN_TO_30), ("count", "5")],
        ),
        request(
            "rand-int",
            "s",
            &[("low", "7"), ("high", "7"), ("count", "3")],
        ),
        request(
            "rand-permute",
            "[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]",
            &[("stream", "s")],
        ),
        request("rand-permute", "[x]", &[("stream", "s")]),
    ]
}

#[test]
fn each_operation_observes_exact_limits_and_every_cancellation() {
    let mut session = session();
    for request in representative() {
        let request = request.with_context_version(session.version());
        case(format!("{request:?}"), || {
            assert_boundaries(|c| session.execute(&request, c).into_result().map(drop));
        });
    }
}

/// A context whose only tight limit is that of its work.
fn limited(work: u64) -> Context {
    context(wide().with_max_work(work))
}

/// A context with wide limits that is cancelled after a number of polls. Its clock
/// moves at each reading.
fn observed(polls: u64) -> Context {
    let probe = Box::new(Probe::after(polls));
    Context::with_observers(wide(), Box::new(Ticking::default()), probe)
}

/// The operand of the error of `request` under each context that `under` makes,
/// from the first one to the last one that stops it, without repetitions and
/// without the errors that have no operand.
fn stopped_at(
    session: &mut Session,
    request: &Request,
    under: impl Fn(u64) -> Context,
) -> Vec<u64> {
    let request = request.clone().with_context_version(session.version());
    let mut operands = Vec::new();
    for step in 0.. {
        let outcome = session.execute(&request, &mut under(step));
        let Err(error) = outcome.result() else { break };
        operands.extend(error.frames().last().map(|frame| frame.operand_index()));
    }
    operands.dedup();
    operands
}

// What stops a request while it reads an operand is about this one. After the last
// of them was read it is about the input.
#[test]
fn what_stops_an_operation_is_about_its_input() {
    let mut session = session();
    for request in representative() {
        let expected = match request.operands.len() as u64 {
            0 => vec![0],
            last => vec![last, 0],
        };
        for operands in [
            stopped_at(&mut session, &request, limited),
            stopped_at(&mut session, &request, observed),
        ] {
            assert!(operands.ends_with(&expected), "{request:?}: {operands:?}");
        }
    }
}

// Only the end of the stream is about the operand `stream` of `rand-permute`. What
// stops it at the charge of a block is about the list.
#[test]
fn what_stops_a_permutation_at_its_block_is_about_the_list() {
    let mut session = session();
    let request = request("rand-permute", "[1, 2, 3]", &[("stream", "s")]);
    let request = request.with_context_version(session.version());
    // The errors under the contexts of one kind, each with the work before it.
    let mut errors = |under: &dyn Fn(u64) -> Context| {
        let mut found = Vec::new();
        for step in 0.. {
            let c = &mut under(step);
            let Err(error) = session.execute(&request, c).into_result() else {
                break;
            };
            found.push((c.work_used(), error));
        }
        found
    };
    let work = errors(&limited);
    // The block is the only charge of 64 units, and each of the 64 limits below it
    // stops the request there.
    let blocks: Vec<u64> = work
        .iter()
        .filter(|(used, error)| {
            error.exceeded().unwrap().amount() == LimitAmount::Required(used + 64)
        })
        .map(|(used, _)| *used)
        .collect();
    assert_eq!(blocks.len(), 64, "{blocks:?}");
    let expired = |deadline| observed(u64::MAX).with_deadline(deadline);
    for stopped in [work, errors(&observed), errors(&expired)] {
        let at_the_block: Vec<&Error> = stopped
            .iter()
            .filter(|(used, _)| *used == blocks[0])
            .map(|(_, error)| error)
            .collect();
        assert!(!at_the_block.is_empty());
        for error in at_the_block {
            assert_operand(error, "rand-permute", 0);
        }
    }
}

// A request that the allocation check runs in a session too, to end it after one
// block: the words of this block were all taken, and the next one does not fit.
#[test]
fn a_limit_of_the_work_ends_a_request_between_two_blocks() {
    let mut session = session();
    let operands = [
        ("name", "r"),
        ("operation", "rand-int"),
        ("low", "0"),
        ("high", TWO_TO_63),
        ("count", "12"),
    ];
    let request = request("session-set", "s", &operands).with_context_version(session.version());
    let c = &mut context(Limits::new().with_max_work(260));
    let outcome = session.execute(&request, c);
    assert_limit(error(&outcome), LimitField::Work);
    let amount = error(&outcome).exceeded().unwrap().amount();
    assert_eq!((c.work_used(), amount), (234, LimitAmount::Required(298)));
}

/// The lines of the values of `names` in `session`.
fn stored(session: &mut Session, names: &[&str]) -> Vec<String> {
    let get = |name: &&str| {
        let request = request("session-get", "", &[("name", name)]);
        shown(&run_in(session, &request, wide()))
    };
    names.iter().map(get).collect()
}

/// Checks that `session` is at `version` with the values `before`, and that the
/// context of a request that failed writes the whole line of `outcome` or none
/// of it.
fn assert_rolled_back(
    session: &mut Session,
    (version, before): (u64, &[String]),
    outcome: &Outcome,
    c: &mut Context,
) {
    assert_eq!(session.version(), version);
    assert_eq!(stored(session, &["r", "s"]), before);
    match serialize(outcome, c) {
        Ok(line) => {
            assert_eq!(line.iter().filter(|byte| **byte == b'\n').count(), 1);
            assert!(line.ends_with(b"\n") && c.output_used() == line.len() as u64);
        }
        Err(_) => assert_eq!(c.output_used(), 0),
    }
}

// The name that the request would bind again keeps its value, and so does the
// stream that it reads.
#[test]
fn a_request_that_fails_changes_no_binding() {
    for request in representative() {
        if !matches!(&*request.operation, "rand-int" | "rand-permute") {
            continue;
        }
        let mut with_r = session();
        define(&mut with_r, "r", Request::new("eval", "", "17"));
        let before = (with_r.version(), stored(&mut with_r, &["r", "s"]));
        let mut request = request;
        let operation = std::mem::replace(&mut request.operation, "session-set".to_owned());
        let request = request
            .with_operand("name", "r")
            .with_operand("operation", &operation)
            .with_context_version(before.0);
        let (mut succeeded, mut failed) = (0, 0);
        assert_boundaries(|c| {
            let outcome = with_r.execute(&request, c);
            if outcome.result().is_ok() {
                succeeded += 1;
                assert_eq!(with_r.version(), before.0 + 1);
                with_r = session();
                define(&mut with_r, "r", Request::new("eval", "", "17"));
            } else {
                failed += 1;
                assert_rolled_back(&mut with_r, (before.0, &before.1), &outcome, c);
            }
            outcome.into_result().map(drop)
        });
        assert!(succeeded > 3 && failed > 10, "{succeeded} {failed}");
    }
}

/// A clock that moves by one at each reading.
#[derive(Clone, Default)]
struct Ticking(Arc<AtomicU64>);

impl Clock for Ticking {
    fn now(&mut self) -> u64 {
        self.0.fetch_add(1, Ordering::SeqCst) + 1
    }

    fn fork(&self) -> Box<dyn Clock> {
        Box::new(self.clone())
    }
}

#[test]
fn a_deadline_ends_the_rejections_of_a_request() {
    let mut session = session();
    define(&mut session, "r", Request::new("eval", "", "17"));
    let before = (session.version(), stored(&mut session, &["r", "s"]));
    let operands = [
        ("low", "0"),
        ("high", TWO_TO_63),
        ("count", "12"),
        ("name", "r"),
        ("operation", "rand-int"),
    ];
    let request = request("session-set", "s", &operands).with_context_version(before.0);
    let mut until = |deadline: u64| {
        let clock = Ticking::default();
        let probe = Box::new(Probe::after(u64::MAX));
        let c = Context::with_observers(wide(), Box::new(clock.clone()), probe);
        let c = &mut c.with_deadline(deadline);
        let outcome = session.execute(&request, c);
        if outcome.result().is_err() {
            assert_eq!(c.retained(), Storage::ZERO);
            assert_rolled_back(&mut session, (before.0, &before.1), &outcome, c);
        }
        let reads = clock.0.load(Ordering::SeqCst);
        (outcome, c.work_used(), reads)
    };
    let mut works = BTreeSet::new();
    for deadline in 1.. {
        let (outcome, work, reads) = until(deadline);
        if outcome.result().is_ok() {
            assert!(reads < deadline);
            break;
        }
        assert_eq!(error(&outcome).kind(), ErrorKind::DeadlineExceeded);
        works.insert(work);
    }
    assert!(works.len() > 2, "{works:?}");
}

// A list 1,000 levels deep is an element like any other, on a thread stack of
// 2 MiB.
#[test]
fn elements_nested_1_000_deep_change_places() {
    let check = || {
        let mut session = session();
        let deep = format!("{}{}", "[".repeat(1_000), "]".repeat(1_000));
        let input = format!("[{deep}, 1, {deep}, 2, 3]");
        let request = request("rand-permute", &input, &[("stream", "s")]);
        let outcome = run_in(&mut session, &request, wide());
        let line = shown(&outcome);
        let deep = format!("{}list(){}", "list(".repeat(999), ")".repeat(999));
        // The order 5, 2, 3, 4, 1 of five elements.
        let expected = record(1, &format!("value: list(3, 1, {deep}, 2, {deep})"));
        assert_eq!(line, format!("record\t{expected}\t-\t-\n"));
    };
    let thread = std::thread::Builder::new().stack_size(2 << 20);
    thread.spawn(check).unwrap().join().unwrap();
}

// ---------------------------------------------------------------------------
// Random requests

/// A text of an integer operand, now and then of another kind or malformed.
fn random_integer(sequence: &mut Sequence) -> String {
    match sequence.index(12) {
        0..=4 => sequence.next_in(-20, 20).to_string(),
        5 => sequence.next().to_string(),
        6 => format!("-{}", sequence.next()),
        7 => format!("{}{:019}", sequence.index(1_000), sequence.next() >> 1),
        8 => "2^70 - 3".to_owned(),
        9 => "n".to_owned(),
        10 => (*sequence.pick(&["1/2", "x", "\"a\"", "s", "[1]", "true"])).to_owned(),
        _ => (*sequence.pick(&["1/0", "(", "1 +", "@", ""])).to_owned(),
    }
}

/// The name of a stream, now and then a text that is none.
fn random_stream(sequence: &mut Sequence) -> String {
    let names = ["s", "s", "f", "f", " s ", "e", "n", "1", "x", "(s)", "s +"];
    (*sequence.pick(&names)).to_owned()
}

/// A list, now and then a value of another kind or a malformed text.
fn random_list(sequence: &mut Sequence) -> String {
    if sequence.index(6) == 0 {
        return (*sequence.pick(&["1", "tuple(1, 2)", "s", "x", "[1, ", "{1: 2}"])).to_owned();
    }
    let length = sequence.index(20);
    let elements = [
        "1", "x", "[1, 2]", "1/2", "\"a\"", "true", "{a: 1}", "s", "n",
    ];
    let parts: Vec<&str> = (0..length).map(|_| *sequence.pick(&elements)).collect();
    format!("[{}]", parts.join(", "))
}

fn random_request(sequence: &mut Sequence, operation: &str) -> Request {
    match operation {
        "rand-stream" => {
            let request = request(operation, &random_integer(sequence), &[]);
            match sequence.index(4) {
                0 => request.with_operand("algorithm", "chacha20"),
                1 if sequence.index(4) == 0 => request.with_operand("algorithm", "ChaCha20"),
                _ => request,
            }
        }
        "rand-fork" => {
            let label = random_integer(sequence);
            request(operation, &random_stream(sequence), &[("label", &label)])
        }
        "rand-int" => {
            // Two bounds of three are in order.
            let mut bound = |low, high| match sequence.index(3) {
                0 => random_integer(sequence),
                _ => sequence.next_in(low, high).to_string(),
            };
            let (low, high) = (bound(-20, 0), bound(0, 20));
            let request = request(operation, &random_stream(sequence), &[]);
            let request = request
                .with_operand("low", &low)
                .with_operand("high", &high);
            match sequence.index(4) {
                0 => request,
                1 if sequence.index(4) == 0 => {
                    request.with_operand("count", &random_integer(sequence))
                }
                _ => request.with_operand("count", &sequence.index(40).to_string()),
            }
        }
        _ => {
            let stream = random_stream(sequence);
            request(operation, &random_list(sequence), &[("stream", &stream)])
        }
    }
}

fn random_limits(sequence: &mut Sequence) -> Limits {
    let limits = Limits::new();
    match sequence.index(16) {
        0 => limits.with_max_work(sequence.index(400) as u64),
        1 => limits.with_max_nodes(sequence.index(40) as u64),
        2 => limits.with_max_storage_bytes(sequence.index(500) as u64),
        3 => limits.with_max_integer_bits(sequence.index(70) as u64),
        _ => limits,
    }
}

#[test]
fn four_thousand_random_requests_give_a_value_or_a_known_error() {
    let mut session = session();
    define(&mut session, "n", Request::new("eval", "", "17"));
    let sequence = &mut Sequence::new(0x5712_0031);
    for operation in ["rand-stream", "rand-fork", "rand-int", "rand-permute"] {
        let (mut values, mut errors) = (0, 0);
        for _ in 0..1_000 {
            let request = random_request(sequence, operation);
            let limits = random_limits(sequence);
            let lines = [(); 2].map(|()| {
                let outcome = run_in(&mut session, &request, limits);
                match outcome.result() {
                    Ok(Settled::Value(_)) => values += 1,
                    Ok(other) => panic!("{request:?}: {other:?}"),
                    Err(error) => {
                        let internal = ErrorKind::Fault(FaultKind::Internal);
                        assert_ne!(error.kind(), internal, "{request:?}");
                        errors += 1;
                    }
                }
                serialize(&outcome, &mut context(wide())).unwrap()
            });
            assert_eq!(lines[0], lines[1], "{request:?}");
        }
        // Each request ran twice.
        assert!(
            values > 400 && errors > 400,
            "{operation}: {values}, {errors}"
        );
    }
}
