//! 6,000 random requests from a fixed seed in a session with functions, collections and
//! iterators: 3,000 programs, 2,000 definitions and calls, and 1,000 iterators of
//! `iter-map` and `iter-filter`, each of which is then stepped or collected. None
//! panics, and each has the same bytes and the same work when it is run again. Request
//! `i` is generated from the seed `SEED + i` alone.

#![allow(
    clippy::unwrap_used,
    clippy::panic,
    clippy::indexing_slicing,
    reason = "the test panics with the seed and the index of a failing request"
)]

use std::collections::BTreeMap;
use std::panic::{AssertUnwindSafe, catch_unwind};

use kalyx::command::serialize;
use kalyx::context::{CancelFlag, Storage};
use kalyx::session::Session;
use kalyx::{Context, ErrorKind, FaultKind, Limits, Outcome, Request, Settled};

/// The seed of the requests.
const SEED: u64 = 0x0F06_0001_0003_0015;

const PROGRAMS: u64 = 3_000;
const FUNCTIONS: u64 = 2_000;
const ITERATORS: u64 = 1_000;

/// What the session of each request defines, in this order.
const DEFINITIONS: [&str; 9] = [
    "fn sq(x) = x^2",
    "fn inv(x) = 1/x",
    "fn add(x, y) = x + y",
    "fn pair(x) := { [x, sq(x)] }",
    "fn fact(n) := { if n == 0 then { 1 } else { let r = call fact(n - 1); n*r } }",
    "fn big(x) := { if x > 1 then { true } else { false } }",
    "fn make(a) := { fn inner(x) = a + x; inner }",
    "fn twice(f, x) := { let y = call f(x); call f(y) }",
    "fn same(x) := { x }",
];

/// SplitMix64, a fixed-seed generator written here; the tests use no external
/// generator.
struct Random(u64);

impl Random {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn below(&mut self, bound: u64) -> u64 {
        self.next() % bound
    }

    fn pick(&mut self, items: &[&'static str]) -> &'static str {
        items[self.below(items.len() as u64) as usize]
    }
}

// ---------------------------------------------------------------------------
// The generators

const NAMES: [&str; 12] = [
    "x", "y", "a", "l", "s", "t", "it", "m", "sq", "big", "zz", "pi",
];

/// An expression or a literal, with calls of the functions of the session.
fn expression(random: &mut Random, depth: u32) -> String {
    if depth == 0 || random.below(4) == 0 {
        return match random.below(32) {
            0..=11 => random.below(5).to_string(),
            12..=15 => String::from(random.pick(&["1/2", "0.5", "-1", "true", "\"ab\"", "2^70"])),
            16 => String::from(random.pick(&["@", "", ")", "[", "1/0", "\u{e9}"])),
            _ => String::from(random.pick(&NAMES)),
        };
    }
    let mut next = || expression(random, depth - 1);
    let (first, second) = (next(), next());
    match random.below(14) {
        0..=2 => format!("{first} {} {second}", random.pick(&["+", "-", "*", "/"])),
        3 => format!(
            "({first})^{}",
            random.pick(&["2", "3", "(-1)", "0", "x", "40"])
        ),
        4 => format!("[{first}, {second}]"),
        5 => format!("record(u: {first}, v: {second})"),
        6 => format!("{{1: {first}, \"k\": {second}}}"),
        7 => format!("piecewise({}, {first}, {second})", condition(random, 1)),
        8 => format!("derivative({first}, x, {})", random.below(3)),
        9 => format!("substitute({first}, x = {second})"),
        10 => format!("add({first}, {second})"),
        _ => format!(
            "{}({first})",
            random.pick(&["sq", "inv", "pair", "fact", "big", "same", "sin", "zz"])
        ),
    }
}

fn condition(random: &mut Random, depth: u32) -> String {
    let (first, second) = (expression(random, depth), expression(random, depth));
    match random.below(6) {
        0 => String::from(random.pick(&["true", "false", "x", "big(2)", "not(x > 0)"])),
        1 => format!("and({first} > 0, {second} == 1)"),
        _ => format!(
            "{first} {} {second}",
            random.pick(&["==", ">", "<", ">=", "<=", "!="])
        ),
    }
}

/// What a statement of a program makes, with a command or a call now and then.
fn value(random: &mut Random) -> String {
    let mut next = || expression(random, 1);
    let (first, second) = (next(), next());
    match random.below(16) {
        0 => format!("call sq({first})"),
        1 => format!(
            "call twice({}, {second})",
            random.pick(&["sq", "inv", "same", "big", "x"])
        ),
        2 => format!("call make({first})"),
        3 => format!("call fact({})", random.below(12)),
        4 => format!("run col-elem({first}, {second})"),
        5 => format!("run iter-range({}, {})", random.below(3), random.below(6)),
        6 => format!(
            "run iter-map({}, {})",
            random.pick(&["it", "l", "m", "t"]),
            random.pick(&["sq", "f", "pair", "a"])
        ),
        7 => format!(
            "run iter-filter({}, {})",
            random.pick(&["it", "m", "s"]),
            random.pick(&["big", "sq", "same"])
        ),
        8 => format!(
            "run iter-collect({})",
            random.pick(&["it", "m", "s", "t", "x"])
        ),
        9 => format!("run iter-step({})", random.pick(&["it", "m", "t"])),
        10 => format!("run col-concat({first}, {second})"),
        11 => format!("run approx({first}, 20)"),
        _ => expression(random, 2),
    }
}

/// A block of a program with a `{` and a `}`.
fn block(random: &mut Random, depth: u32) -> String {
    let count = random.below(3);
    let mut statements: Vec<String> = Vec::new();
    for _ in 0..count {
        let name = random.pick(&["x", "y", "t", "s", "f", "m"]);
        statements.push(match random.below(5) {
            0 => format!("fn f({name}) = {}", expression(random, 1)),
            1 if depth > 0 => {
                let source =
                    random.pick(&["it", "l", "m", "[1, 2, 3]", "run iter-range(0, 4)", "s"]);
                format!("for {name} in {source} do {}", block(random, depth - 1))
            }
            2 => value(random),
            _ => format!("let {name} = {}", value(random)),
        });
    }
    statements.push(match random.below(4) {
        0 if depth > 0 => format!(
            "if {} then {} else {}",
            condition(random, 1),
            block(random, depth - 1),
            block(random, depth - 1)
        ),
        1 => format!("return {}", value(random)),
        _ => value(random),
    });
    format!("{{ {} }}", statements.join("; "))
}

/// Request `index` of the schedule, and for an iterator the operation that uses it.
fn request(index: u64) -> (Request, Option<&'static str>) {
    let random = &mut Random(SEED.wrapping_add(index));
    if index < PROGRAMS {
        return (Request::new("program", "", &block(random, 2)), None);
    }
    if index < PROGRAMS + FUNCTIONS {
        let (first, second) = (expression(random, 2), expression(random, 1));
        let request = match random.below(5) {
            0 => Request::new("fn", "", &format!("fn g(x) = {first}")),
            1 => Request::new("fn", "", &format!("fn g(x, y) := {}", block(random, 2))),
            2 => {
                let function = random.pick(&["add", "twice"]);
                Request::new("call", "", &format!("call {function}({first}, {second})"))
            }
            _ => {
                let function =
                    random.pick(&["sq", "inv", "pair", "big", "make", "same", "fact", "a"]);
                Request::new("call", "", &format!("call {function}({first})"))
            }
        };
        return (request, None);
    }
    let (operation, functions): (_, &[&str]) = match random.below(2) {
        0 => (
            "iter-map",
            &["sq", "inv", "pair", "make", "same", "add", "l"],
        ),
        _ => ("iter-filter", &["big", "big", "same", "sq", "x"]),
    };
    let source = random.pick(&["it", "it", "m", "s", "t", "l", "call"]);
    let request = Request::new(operation, "", source);
    let request = request.with_operand("function", random.pick(functions));
    (request, Some(random.pick(&["iter-step", "iter-collect"])))
}

// ---------------------------------------------------------------------------
// The runs

fn context(limits: Limits) -> Context {
    Context::new(limits, CancelFlag::new())
}

fn run(session: &mut Session, request: &Request, context: &mut Context) -> Outcome {
    let request = request.clone().with_context_version(session.version());
    session.execute(&request, context)
}

fn bind(session: &mut Session, name: &str, request: &Request) {
    let request = request.clone().with_context_version(session.version());
    let outcome = session.define(name, &request, &mut context(Limits::new()));
    assert!(outcome.result().is_ok(), "{name}: {outcome:?}");
}

fn session() -> Session {
    let mut session = Session::new();
    for definition in DEFINITIONS {
        let request = Request::new("fn", "", definition);
        let outcome = run(&mut session, &request, &mut context(Limits::new()));
        assert!(outcome.result().is_ok(), "{definition}: {outcome:?}");
    }
    for (name, operation, input, role) in [
        ("a", "eval", "2", None),
        ("l", "literal", "[1, 2, x]", None),
        ("it", "iter-range", "0", Some(("end", "4"))),
        ("m", "iter-map", "it", Some(("function", "sq"))),
        ("s", "iter-list", "[1, x, \"q\"]", None),
        ("t", "iter-filter", "m", Some(("function", "big"))),
    ] {
        let request = Request::new(operation, "", input);
        let request = role.into_iter().fold(request, |request, (role, text)| {
            request.with_operand(role, text)
        });
        bind(&mut session, name, &request);
    }
    session
}

/// What a request left: its lines, the work of each and the version of the session.
type Trace = (Vec<(Vec<u8>, u64)>, u64);

/// Runs request `index` in a session of its own and gives its trace with what it ended
/// in. Everything that it has reserved is released at the end.
fn check(index: u64) -> (Trace, String) {
    let (request, then) = request(index);
    let random = &mut Random(!SEED.wrapping_add(index));
    // A quarter of the requests run under low limits, which stop them anywhere.
    let limits = match random.below(4) {
        0 => Limits::new()
            .with_max_work(random.below(3_000))
            .with_max_frames(random.below(8))
            .with_max_nodes(random.below(400)),
        _ => Limits::new().with_max_work(200_000),
    };
    let mut session = session();
    let version = session.version();
    let mut lines = Vec::new();
    let mut ended = String::new();
    let mut take = |session: &mut Session, request: &Request| {
        let c = &mut context(limits);
        let outcome = run(session, request, c);
        assert_eq!(c.retained(), Storage::ZERO, "{request:?}");
        ended = match outcome.result() {
            Ok(Settled::Value(_)) => String::from("value"),
            Ok(_) => String::from("state"),
            Err(error) => {
                let internal = ErrorKind::Fault(FaultKind::Internal);
                assert_ne!(error.kind(), internal, "{request:?}: {outcome:?}");
                format!("{:?}", error.kind())
            }
        };
        let line = serialize(&outcome, &mut context(Limits::new())).unwrap();
        assert_eq!(line.iter().filter(|byte| **byte == b'\n').count(), 1);
        lines.push((line, c.work_used()));
        outcome.result().is_ok()
    };
    let is_made = take(&mut session, &request);
    let is_definition = is_made && request.operation == "fn";
    assert_eq!(session.version(), version + u64::from(is_definition));
    if let Some(operation) = then
        && is_made
    {
        bind(&mut session, "made", &request);
        take(&mut session, &Request::new(operation, "", "made"));
    }
    ((lines, session.version()), ended)
}

// RB15: 3,000 programs, 2,000 definitions and calls and 1,000 iterators. Each group ends
// in values, in faults of several kinds and at a limit, and the programs in states.
#[test]
fn six_thousand_random_requests_never_panic() {
    let mut seen: BTreeMap<(u64, String), u64> = BTreeMap::new();
    let count = PROGRAMS + FUNCTIONS + ITERATORS;
    assert_eq!(count, 6_000);
    for index in 0..count {
        let Ok(twice) = catch_unwind(AssertUnwindSafe(|| [check(index), check(index)])) else {
            panic!(
                "request {index}, seed {SEED:#x} + {index}: {:?}",
                request(index)
            );
        };
        let [first, second] = twice;
        assert!(first == second, "request {index}: {first:?} {second:?}");
        let group = u64::from(index >= PROGRAMS) + u64::from(index >= PROGRAMS + FUNCTIONS);
        *seen.entry((group, first.1)).or_default() += 1;
    }
    println!("{seen:?}");
    for group in 0..3 {
        let of = |kind: &str| {
            let found = seen.get(&(group, String::from(kind)));
            found.copied().unwrap_or(0)
        };
        assert!(of("value") >= 100, "{group}: {seen:?}");
        assert!(of("state") >= 5, "{group}: {seen:?}");
        assert!(of("ResourceLimit") >= 20, "{group}: {seen:?}");
        assert!(of("Fault(Unsupported)") >= 20, "{group}: {seen:?}");
    }
}
