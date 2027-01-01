//! Integration tests of `compute_cache_key`: which requests share a key, what
//! the key leaves out, the inputs that have none, exact limits, cancellation
//! at every charge point, nesting on a thread stack of 2 MiB and random
//! inputs. The vectors of `vectors/cache_key.tsv` are replayed by a unit test,
//! since they fix the version of the library.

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

use boundaries::assert_boundaries;
use kalyx::command::Answer;
use kalyx::context::{CancelFlag, Storage, StorageCost};
use kalyx::encoding::{
    CacheKey, CacheKeyInput, CalledFunction, ENGINE_VERSION, EnvironmentAnchor, EvaluationMode,
    ExternalDependency, VariableBinding, compute_cache_key, decode_value, value_digest,
};
use kalyx::number::Integer;
use kalyx::numerical::{Precision, Rounding};
use kalyx::random::RandomStream;
use kalyx::session::Session;
use kalyx::syntax::{parse_literal, parse_scope};
use kalyx::value::{Binary64Value, KindDescriptor, List, Value};
use kalyx::{
    Context, ErrorKind, FaultKind, LimitAmount, LimitField, LimitId, Limits, Outcome, Request,
    Settled, execute,
};
use support::{Sequence, case};

const NO_CALLS: EnvironmentAnchor<'static> = EnvironmentAnchor::CallTable(&[]);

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
}

fn literal(text: &str) -> Value {
    parse_literal(text, &mut context(wide())).unwrap()
}

fn key(input: &CacheKeyInput<'_>) -> CacheKey {
    let mut c = context(wide());
    let key = compute_cache_key(input, &mut c).unwrap().unwrap();
    assert_eq!((c.output_used(), c.retained()), (0, Storage::ZERO));
    key
}

fn value_of(outcome: &Outcome) -> Value {
    match outcome.result() {
        Ok(Settled::Value(answer)) => answer.to_value(&mut context(wide())).unwrap(),
        other => panic!("no value: {other:?}"),
    }
}

/// The value of `request` without a session.
fn computed(request: &Request) -> Value {
    value_of(&execute(request, &mut context(wide())))
}

// ---------------------------------------------------------------------------
// What the key holds

#[test]
fn the_versions_of_a_request_and_the_limits_are_not_in_its_key() {
    let plain = Request::new("expand", "x", "(x + 1)^2");
    let echoed = plain
        .clone()
        .with_input_version(1)
        .with_context_version(2)
        .with_settings_version(3);
    let first = key(&CacheKeyInput::new(&plain));
    assert_eq!(first, key(&CacheKeyInput::new(&plain)));
    assert_eq!(first, key(&CacheKeyInput::new(&echoed)));
    let small = &mut context(Limits::new().with_max_integer_bits(60));
    let limited = compute_cache_key(&CacheKeyInput::new(&plain), small).unwrap();
    assert_eq!(limited, Some(first));
    for other in [
        Request::new("eval", "x", "(x + 1)^2"),
        Request::new("expand", "y", "(x + 1)^2"),
        Request::new("expand", "x", "(x + 1)^3"),
        plain.clone().with_operand("scope", "-"),
    ] {
        assert_ne!(first, key(&CacheKeyInput::new(&other)), "{other:?}");
    }
}

// A result depends on the limits though its key does not: the contract tells a
// host to use a stored result only under the limits that gave it.
#[test]
fn one_key_can_have_two_results_under_two_limits() {
    let request = Request::new("precision", "", "53").with_operand("rounding", "nearest");
    let bits = [4_096, 60].map(|bits| {
        let limits = Limits::new().with_max_integer_bits(bits);
        let input = CacheKeyInput::new(&request);
        let key = compute_cache_key(&input, &mut context(limits)).unwrap();
        let outcome = execute(&request, &mut context(limits));
        let Ok(Settled::Value(Answer::Precision(settings))) = outcome.result() else {
            panic!("no precision");
        };
        let guards = (settings.initial_guard_bits(), settings.max_guard_bits());
        (key, guards)
    });
    assert_eq!(bits[0].0, bits[1].0);
    assert_eq!((bits[0].1, bits[1].1), ((16, 256), (7, 7)));
}

// The settings of an approximate request are in its key, and a number of bits
// gives other settings under another `max_integer_bits`.
#[test]
fn the_settings_of_an_approximate_request_are_in_its_key() {
    let request = Request::new("approx", "", "1/3").with_operand("precision", "53");
    let keys = [4_096, 60].map(|bits| {
        let c = &mut context(Limits::new().with_max_integer_bits(bits));
        let settings = Precision::new(53, Rounding::NearestEven, c).unwrap();
        let mode = EvaluationMode::Approximate(&settings);
        key(&CacheKeyInput::new(&request).with_mode(mode))
    });
    assert_ne!(keys[0], keys[1]);
    assert_ne!(keys[0], key(&CacheKeyInput::new(&request)));
}

// The version of the session is not in a key whose dependencies are listed, so
// a host compares it before it looks for a stored result.
#[test]
fn a_stale_request_has_the_key_of_a_valid_one() {
    let mut session = Session::new();
    for (version, name) in ["a", "b", "c"].into_iter().enumerate() {
        let request = Request::new("eval", "", "2").with_context_version(version as u64);
        let outcome = session.define(name, &request, &mut context(wide()));
        assert!(outcome.result().is_ok());
    }
    let two = literal("2");
    let dependencies = [("a", &two)];
    let variables = [("a", VariableBinding::SessionBound)];
    let runs = [2, 3].map(|version| {
        let request = Request::new("eval", "", "a + 1").with_context_version(version);
        let input = CacheKeyInput::new(&request)
            .with_dependencies(&dependencies)
            .with_bound_variables(&variables)
            .with_anchor(NO_CALLS);
        let outcome = session.execute(&request, &mut context(wide()));
        (key(&input), outcome)
    });
    assert_eq!(runs[0].0, runs[1].0);
    let stale = runs[0].1.result().as_ref().unwrap_err().kind();
    assert_eq!(stale, ErrorKind::Fault(FaultKind::StaleEnvironment));
    assert!(matches!(runs[1].1.result(), Ok(Settled::Value(_))));
}

// `session-get` depends on the binding that it names, and `session-vars` on
// every name of the session.
#[test]
fn the_dependencies_of_the_session_operations_change_their_keys() {
    let (one, two) = (literal("1"), literal("2"));
    let get = Request::new("session-get", "", "").with_operand("name", "f");
    let vars = Request::new("session-vars", "", "");
    let of = |request: &Request, list: &[(&str, &Value)]| {
        let input = CacheKeyInput::new(request).with_dependencies(list);
        key(&input.with_anchor(NO_CALLS))
    };
    let keys = [
        of(&get, &[("f", &one)]),
        of(&get, &[("f", &two)]),
        of(&vars, &[("f", &one)]),
        of(&vars, &[("g", &one)]),
        of(&vars, &[("f", &one), ("g", &one)]),
    ];
    for (index, left) in keys.iter().enumerate() {
        for right in &keys[index + 1..] {
            assert_ne!(left, right);
        }
    }
}

// A function that an operand calls decides under the assumptions of the session, and the
// scope of the key does not tell them from the facts of the request. So a request with a
// `scope` has the version of a session with assumptions in its key.
#[test]
fn a_call_in_an_operand_ties_a_key_with_a_scope_to_a_session_with_assumptions() {
    let request = Request::new("fexpr", "x", "open(x) + y").with_operand("scope", "x: positive");
    let scope = parse_scope("x: positive", &mut context(wide())).unwrap();
    let define = "fn open(x) := { if x > 0 then { 1 } else { 2 } }";
    let runs = [true, false].map(|is_assumed| {
        let mut session = Session::new();
        let mut run = |request: &Request| {
            let request = request.clone().with_context_version(session.version());
            let outcome = session.execute(&request, &mut context(wide()));
            assert!(outcome.result().is_ok(), "{outcome:?}");
            matches!(outcome.result(), Ok(Settled::State(_)))
        };
        run(&Request::new("fn", "", define));
        if is_assumed {
            run(&Request::new("assume", "", "x: positive"));
        }
        let is_state = run(&request);
        let c = &mut context(wide());
        let open = session.get("open", session.version(), c).unwrap().unwrap();
        let calls = [CalledFunction::new(
            "open",
            1,
            value_digest(&open, c).unwrap(),
        )];
        let variables = ["x", "y"].map(|name| (name, VariableBinding::FreeSymbolic));
        let of = |anchor| {
            let input = CacheKeyInput::new(&request)
                .with_bound_variables(&variables)
                .with_assumptions(&scope);
            key(&input.with_anchor(anchor))
        };
        let by_calls = of(EnvironmentAnchor::CallTable(&calls));
        let by_version = of(EnvironmentAnchor::SessionVersion {
            version: session.version(),
            call_table: Some(&calls),
        });
        // By the rule, and without it.
        let ruled = if is_assumed { by_version } else { by_calls };
        (is_state, ruled, by_calls)
    });
    // The results differ, and so do the keys, which the table of the calls leaves equal.
    assert_eq!(runs.map(|run| run.0), [false, true]);
    assert_ne!(runs[0].1, runs[1].1);
    assert_eq!(runs[0].2, runs[1].2);
}

#[test]
fn a_rebound_list_of_roots_changes_the_key() {
    let request = Request::new("refine", "", "r").with_operand("width", "1/100");
    let keys = ["x^2 - 2", "x^2 - 3"].map(|source| {
        let roots = computed(&Request::new("roots", "x", source));
        let dependencies = [("r", &roots)];
        let input = CacheKeyInput::new(&request)
            .with_dependencies(&dependencies)
            .with_bound_variables(&[("r", VariableBinding::SessionBound)])
            .with_anchor(NO_CALLS);
        key(&input)
    });
    assert_ne!(keys[0], keys[1]);
}

// A stream that is made again has the key of the first one; one more block or
// another fork is another input.
#[test]
fn the_state_of_a_random_stream_is_in_the_key() {
    let c = &mut context(wide());
    let request = Request::new("session-get", "", "").with_operand("name", "s");
    let of = |stream: &RandomStream| {
        let c = &mut context(wide());
        let value = Value::from_random_stream(stream.clone(), c).unwrap();
        let listed = Value::from_list(
            List::from_values(std::slice::from_ref(&value), c).unwrap(),
            c,
        )
        .unwrap();
        [value, listed].map(|value| {
            let dependencies = [("s", &value)];
            let input = CacheKeyInput::new(&request).with_dependencies(&dependencies);
            key(&input.with_anchor(NO_CALLS))
        })
    };
    let seed = Integer::from(42_i64);
    let root = RandomStream::from_seed(&seed, c).unwrap();
    assert_eq!(of(&root), of(&RandomStream::from_seed(&seed, c).unwrap()));
    let used = root.next_block(c).unwrap().stream;
    let (first, second) = (root.fork(0, c).unwrap(), root.fork(1, c).unwrap());
    let streams = [
        RandomStream::from_seed(&Integer::from(43_i64), c).unwrap(),
        used.next_block(c).unwrap().stream,
        first.fork(1, c).unwrap(),
        root,
        used,
        first,
        second,
    ];
    let mut keys: Vec<CacheKey> = streams.iter().flat_map(of).collect();
    keys.sort_unstable();
    keys.dedup();
    assert_eq!(keys.len(), 2 * streams.len());
}

// ---------------------------------------------------------------------------
// A compiled input

// A term is simplified when it is built, so a name that cancels is gone; the
// source text still has it.
#[test]
fn a_compiled_input_is_the_simplified_term() {
    let request = Request::new("simplify", "", "0*f");
    let (cancelled, zero) = (literal("0*f"), literal("0"));
    let compiled = |value| key(&CacheKeyInput::new(&request).with_compiled_input(value));
    assert_eq!(compiled(&cancelled), compiled(&zero));
    let sources = ["0*f", "0"].map(|source| {
        let request = Request::new("simplify", "", source);
        key(&CacheKeyInput::new(&request))
    });
    assert_ne!(sources[0], sources[1]);
    assert_ne!(sources[1], compiled(&zero));
}

// The function `f` with the value that it has captured, and a program, from
// their encodings. Each has a key of its own, which the text of the same unit
// does not have.
#[test]
fn a_function_with_its_values_and_a_program_are_compiled_inputs() {
    let c = &mut context(wide());
    let function = |a: u8, c: &mut Context| {
        // `fn f() = a` with `a` as a number.
        let head = [0x01, 0x4A, 0x01, 0xFF, b'f', 0x00, 0xFF];
        let body = [0x03, 0x01, 0xFF, b'a'];
        let values = [
            0x01, 0xFF, 0x01, 0xFF, b'a', 0x17, 0x00, 0x01, 0xFF, a, 0xFF,
        ];
        decode_value(&[&head[..], &body, &values].concat(), c).unwrap()
    };
    // `{ a }`.
    let program = [0x01, 0x4B, 0x01, 0xFF, 0x1B, 0x03, 0x01, 0xFF, b'a'];
    let program = decode_value(&program, c).unwrap();
    let (one, again, two) = (function(1, c), function(1, c), function(2, c));
    assert_eq!(one.display(c).unwrap(), two.display(c).unwrap());

    let request = Request::new("simplify", "", "");
    let compiled = |value| key(&CacheKeyInput::new(&request).with_compiled_input(value));
    assert_eq!(compiled(&one), compiled(&again));
    let mut keys = vec![compiled(&one), compiled(&two), compiled(&program)];
    for value in [&one, &program] {
        let text = value.display(c).unwrap();
        keys.push(key(&CacheKeyInput::new(&Request::new(
            "simplify", "", &text,
        ))));
    }
    keys.sort_unstable();
    keys.dedup();
    assert_eq!(keys.len(), 5);
}

#[test]
fn only_a_term_a_function_or_a_program_is_a_compiled_input() {
    let request = Request::new("simplify", "", "x");
    let c = &mut context(wide());
    let number = decode_value(&[0x01, 0x17, 0x00, 0x01, 0xFF, 0x01, 0xFF], c).unwrap();
    assert_eq!(number.kind_name(), "number");
    let registered = KindDescriptor::extension("cache-key-test", 0x66, false).unwrap();
    let scalar = Binary64Value::from_bits(0, c).unwrap();
    let foreign = Value::from_atom(registered, scalar, c).unwrap();
    for value in [&number, &literal("[1]"), &foreign] {
        let input = CacheKeyInput::new(&request).with_compiled_input(value);
        let error = compute_cache_key(&input, c).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::Unsupported));
    }
}

// ---------------------------------------------------------------------------
// Limits

// A key that does not fit the limits is an error and not the lack of a key. The
// request itself can still run, under a context of its own: reading a list
// takes less work than encoding it. In a session the stored list and the
// operand both count toward `max_nodes`, so that limit is doubled there.
#[test]
fn a_dependency_above_the_limits_gives_no_key_and_the_request_runs() {
    let source = format!("[{}]", vec!["1"; 4_545].join(", "));
    let ones = literal(&source);
    let request = Request::new("col-len", "", "xs").with_context_version(1);
    let dependencies = [("xs", &ones)];
    let input = CacheKeyInput::new(&request)
        .with_dependencies(&dependencies)
        .with_bound_variables(&[("xs", VariableBinding::SessionBound)])
        .with_anchor(NO_CALLS);
    let roomy = Limits::new().with_max_nodes(16_384);
    for limits in [Limits::new(), roomy] {
        let mut c = context(limits);
        let error = compute_cache_key(&input, &mut c).unwrap_err();
        let id = LimitId::Field(LimitField::Work);
        assert_eq!(error.exceeded().unwrap().id(), &id);
        assert_eq!(c.retained(), Storage::ZERO);
    }

    let direct = Request::new("col-len", "", &source);
    let outcome = execute(&direct, &mut context(Limits::new()));
    let mut session = Session::new();
    let list = Request::new("literal", "", &source);
    let bound = session.define("xs", &list, &mut context(wide()));
    assert!(bound.result().is_ok());
    for outcome in [outcome, session.execute(&request, &mut context(roomy))] {
        let length = value_of(&outcome).display(&mut context(wide())).unwrap();
        assert_eq!(length, "4545");
    }
}

/// What `run` does with the input of every field class.
fn with_every_class<T>(run: impl FnOnce(&CacheKeyInput<'_>) -> T) -> T {
    let request = Request::new("approx", "x", "x*y + f(b)")
        .with_operand("precision", "53")
        .with_operand("binding", "x = 2");
    let c = &mut context(wide());
    let (half, list) = (literal("1/2"), literal("[1, {a: \"x\"}, (2, true)]"));
    let dependencies = [("b", &half), ("l", &list)];
    let variables = [
        ("b", VariableBinding::SessionBound),
        ("x", VariableBinding::FreeSymbolic),
    ];
    let scope = parse_scope("x: real, y: positive", c).unwrap();
    let settings = Precision::new(53, Rounding::NearestEven, c).unwrap();
    let calls = [CalledFunction::new("f", 1, [0x11; 32])];
    let input = CacheKeyInput::new(&request)
        .with_dependencies(&dependencies)
        .with_bound_variables(&variables)
        .with_explicit_domain("real")
        .with_assumptions(&scope)
        .with_mode(EvaluationMode::Approximate(&settings))
        .with_anchor(EnvironmentAnchor::SessionVersion {
            version: 3,
            call_table: Some(&calls),
        });
    run(&input)
}

#[test]
fn a_key_observes_exact_limits_and_every_cancellation() {
    let request = Request::new("eval", "", "1 + 2");
    let input = CacheKeyInput::new(&request);
    assert_boundaries(|c| compute_cache_key(&input, c).map(drop));
    with_every_class(|input| assert_boundaries(|c| compute_cache_key(input, c).map(drop)));
}

// The preimage is never output, but it must fit in the output that is left, and
// each text in `max_input_bytes`.
#[test]
fn a_key_charges_no_output_and_bounds_its_preimage() {
    with_every_class(|input| {
        let passes = |bytes: u64| {
            let mut c = context(wide().with_max_output_bytes(bytes));
            let result = compute_cache_key(input, &mut c);
            assert_eq!(c.output_used(), 0);
            match result {
                Ok(key) => key.is_some(),
                Err(error) => {
                    let id = LimitId::Field(LimitField::OutputBytes);
                    assert_eq!(error.exceeded().unwrap().id(), &id);
                    false
                }
            }
        };
        assert!(passes(1_000) && !passes(100));
    });
    // `eval` has 4 bytes, and the version of the package more, but no text of
    // the input is longer than its 5 bytes.
    let request = Request::new("eval", "", "12345");
    let input = CacheKeyInput::new(&request);
    let bounded =
        |bytes| compute_cache_key(&input, &mut context(wide().with_max_input_bytes(bytes)));
    let error = bounded(4).unwrap_err();
    let exceeded = error.exceeded().unwrap();
    assert_eq!(exceeded.id(), &LimitId::Field(LimitField::InputBytes));
    assert_eq!(exceeded.amount(), LimitAmount::Required(5));
    assert!(bounded(5).unwrap().is_some());
}

// The charges of the contract, added up by hand: one unit for each byte and for
// each length or count, and for a value what `value_digest` charges.
#[test]
fn a_key_charges_what_the_contract_states() {
    let text = |text: &str| 1 + text.len() as u64;
    let encoded = |value: &Value| {
        let mut c = context(wide());
        value_digest(value, &mut c).unwrap();
        c.work_used()
    };
    // The scope and the settings are copied into a value first.
    let copied = |request: Request| {
        let value = value_of(&Session::new().execute(&request, &mut context(wide())));
        let cost = value.storage();
        cost.nodes + cost.bytes + 1 + encoded(&value)
    };
    let work = |input: &CacheKeyInput<'_>| {
        let mut c = context(wide());
        assert!(compute_cache_key(input, &mut c).unwrap().is_some());
        c.work_used()
    };
    // The prefix, the version of the package and the two format versions.
    let engine = 19 + text(ENGINE_VERSION.package()) + 2;

    // No operand, dependency or variable; no domain; exact; no setting; no session.
    let request = Request::new("eval", "", "1 + 2");
    let source = text("eval") + text("") + 1 + text("1 + 2") + 1 + 1;
    let domain = 1 + copied(Request::new("assumptions", "", ""));
    let plain = engine + source + 1 + domain + 1 + 1 + 1;
    assert_eq!(work(&CacheKeyInput::new(&request)), plain);

    let operands = 1 + text("precision") + text("53") + text("binding") + text("x = 2");
    let values = [literal("1/2"), literal("[1, {a: \"x\"}, (2, true)]")];
    let dependencies = 1 + text("b") + encoded(&values[0]) + text("l") + encoded(&values[1]);
    let input = text("approx") + text("x") + 1 + text("x*y + f(b)");
    let variables = 1 + text("b") + 1 + text("x") + 1;
    let scope = Request::new("assumptions", "", "").with_operand("scope", "x: real, y: positive");
    let domain = 1 + text("real") + copied(scope);
    let settings = Request::new("precision", "", "53").with_operand("rounding", "nearest");
    let mode = 1 + copied(settings);
    // The tag, the version in 8 bytes, the tag and the count of the table, and
    // the function with its arity and digest.
    let anchor = 1 + 8 + 1 + 1 + text("f") + 1 + 32;
    let all = engine + input + operands + dependencies + variables + domain + mode + 1 + anchor;
    assert_eq!(with_every_class(work), all);
}

#[test]
fn a_request_that_reads_a_file_has_no_key() {
    with_every_class(|input| {
        let outside = input
            .clone()
            .with_io_dependency(ExternalDependency::FileOrDevice);
        let mut c = context(Limits::new());
        assert_eq!(compute_cache_key(&outside, &mut c).unwrap(), None);
        assert_eq!(c.work_used(), 0);
    });
}

#[test]
fn the_engine_version_is_that_of_the_package() {
    assert_eq!(ENGINE_VERSION.package(), env!("CARGO_PKG_VERSION"));
    let codes = (ENGINE_VERSION.wire_format(), ENGINE_VERSION.key_schema());
    assert_eq!(codes, (1, 1));
}

#[test]
fn a_dependency_of_the_greatest_depth_passes_on_a_stack_of_two_mib() {
    let check = || {
        let nested = |depth: usize| {
            let digits = [[0x45, 0x01, 0xFF].repeat(depth - 1), vec![0x45, 0xFF]].concat();
            let limits = wide().with_max_depth(1_000);
            decode_value(&[vec![0x01], digits].concat(), &mut context(limits)).unwrap()
        };
        let request = Request::new("col-len", "", "xs");
        for (depth, passes) in [(128, true), (129, false)] {
            let value = nested(depth);
            let dependencies = [("xs", &value)];
            let input = CacheKeyInput::new(&request).with_dependencies(&dependencies);
            match compute_cache_key(&input, &mut context(wide())) {
                Ok(key) => assert!(passes && key.is_some(), "{depth}"),
                Err(error) => {
                    let id = LimitId::Field(LimitField::Depth);
                    assert!(!passes, "{depth}");
                    assert_eq!(error.exceeded().unwrap().id(), &id);
                }
            }
        }
    };
    let thread = std::thread::Builder::new().stack_size(2 << 20);
    thread.spawn(check).unwrap().join().unwrap();
}

// ---------------------------------------------------------------------------
// Random inputs

#[test]
fn a_thousand_random_inputs_have_a_key_or_a_known_error() {
    const NAMES: [&str; 6] = ["a", "b", "f", "g", "x", "y"];
    let values = ["1", "x + 1", "\"a\"", "[1, 2]", "{a: 1}", "true"].map(literal);
    let c = &mut context(wide());
    let scopes = ["x: real", "x: positive, y: integer"].map(|text| parse_scope(text, c).unwrap());
    let settings = [24, 53].map(|bits| Precision::new(bits, Rounding::Down, c).unwrap());
    let bindings = [VariableBinding::FreeSymbolic, VariableBinding::SessionBound];
    let sequence = &mut Sequence::new(0x5EED_0000_0005_0302);
    let (mut keys, mut errors) = (0, 0);
    for index in 0..1_000 {
        let mut names = |most: usize| {
            let count = sequence.index(most + 1);
            let mut names: Vec<&str> = (0..count).map(|_| *sequence.pick(&NAMES)).collect();
            if sequence.index(4) != 0 {
                names.sort_unstable();
                names.dedup();
            }
            names
        };
        let (bound, free, called) = (names(3), names(3), names(2));
        let dependencies: Vec<(&str, &Value)> = bound
            .iter()
            .map(|name| (*name, sequence.pick(&values)))
            .collect();
        let variables: Vec<(&str, VariableBinding)> = free
            .iter()
            .map(|name| (*name, *sequence.pick(&bindings)))
            .collect();
        let calls: Vec<CalledFunction<'_>> = called
            .iter()
            .map(|name| {
                let digest = [sequence.index(256) as u8; 32];
                CalledFunction::new(name, sequence.next(), digest)
            })
            .collect();
        let version = sequence.next();
        let anchor = match sequence.index(4) {
            0 => EnvironmentAnchor::Stateless,
            1 => EnvironmentAnchor::CallTable(&calls),
            2 => EnvironmentAnchor::SessionVersion {
                version,
                call_table: None,
            },
            _ => EnvironmentAnchor::SessionVersion {
                version,
                call_table: Some(&calls),
            },
        };
        let request = Request::new("eval", "", sequence.pick(&["a + 1", "", "é", "f(x)"]));
        let compiled = sequence.pick(&values);
        let mut input = CacheKeyInput::new(&request)
            .with_dependencies(&dependencies)
            .with_bound_variables(&variables)
            .with_anchor(anchor);
        if sequence.index(3) == 0 {
            input = input.with_compiled_input(compiled);
        }
        if sequence.index(2) == 0 {
            input = input.with_explicit_domain(sequence.pick(&["", "real"]));
        }
        if sequence.index(2) == 0 {
            input = input.with_assumptions(sequence.pick(&scopes));
        }
        if sequence.index(2) == 0 {
            input = input.with_mode(EvaluationMode::Approximate(sequence.pick(&settings)));
        }
        let limits = if sequence.index(4) == 0 {
            Limits::new().with_max_work(sequence.index(600) as u64)
        } else {
            Limits::new()
        };
        case(index, || {
            let results = [(); 2].map(|()| {
                let mut c = context(limits);
                let result = compute_cache_key(&input, &mut c);
                assert_eq!((c.output_used(), c.retained()), (0, Storage::ZERO));
                result.map_err(|error| error.kind())
            });
            assert_eq!(results[0], results[1]);
            match results[0] {
                Ok(key) => {
                    assert!(key.is_some());
                    keys += 1;
                }
                Err(
                    ErrorKind::ResourceLimit
                    | ErrorKind::Fault(FaultKind::InvalidBinding | FaultKind::Unsupported),
                ) => errors += 1,
                Err(other) => panic!("{other:?}"),
            }
        });
    }
    assert!(keys > 200 && errors > 200, "{keys} and {errors}");
}
