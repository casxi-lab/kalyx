//! Integration tests of `kalyx::dependencies`: contract vectors, the thirteen
//! worked examples, stable UTF-8 ordering and canonical wire encoding, direct
//! user-function call semantics, cancelling symbols and cache-key invalidation,
//! fixed-seed property equivalence with `Term::free_symbols`, resource limits,
//! cancellation at every charge point, fake-clock deadlines, and deep nesting
//! on a 2 MiB thread stack.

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

use boundaries::assert_boundaries;
use kalyx::command::{Answer, serialize};
use kalyx::context::{CancelFlag, CancelProbe, Clock, Storage, StorageCost};
use kalyx::dependencies::{CompiledUnit, DependencySet, extract_dependencies, free_read_names};
use kalyx::encoding::{
    CacheKey, CacheKeyInput, CalledFunction, EnvironmentAnchor, VariableBinding, compute_cache_key,
    decode_value, encode_value, value_digest,
};
use kalyx::session::Session;
use kalyx::syntax::{
    UserCallTable, parse, parse_call, parse_program, parse_user_function, parse_with_calls,
};
use kalyx::value::{List, Text, Value};
use kalyx::{
    Context, ErrorKind, FaultKind, LimitField, LimitId, Limits, Outcome, Request, Settled, Span,
    Truth, execute,
};
use support::{Sequence, case};

const VECTORS_TSV: &str = include_str!("../vectors/dependency_extraction.tsv");
const HEADER: &str =
    "id\tkind\tuser_calls\tsource\tbound_names\tfree_reads\tsession_deps\twire_encoding";
const MAX_FALLBACK_LINE_BYTES: usize = 1_471;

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

fn names_set(names: &[&str]) -> BTreeSet<String> {
    names.iter().map(|name| (*name).to_owned()).collect()
}

fn names_vec(set: &DependencySet) -> Vec<&str> {
    set.names().iter().map(String::as_str).collect()
}

fn to_hex(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for byte in bytes {
        use std::fmt::Write as _;
        let _ = write!(&mut out, "{byte:02x}");
    }
    out
}

fn from_hex(hex: &str) -> Result<Vec<u8>, String> {
    if hex.is_empty() || !hex.len().is_multiple_of(2) {
        return Err(format!("odd or empty hex string: {hex}"));
    }
    let bytes = hex.as_bytes();
    let mut out = Vec::with_capacity(bytes.len() / 2);
    let mut i = 0;
    while i < bytes.len() {
        let hi = hex_nibble(bytes[i])?;
        let lo = hex_nibble(bytes[i + 1])?;
        out.push((hi << 4) | lo);
        i += 2;
    }
    Ok(out)
}

fn hex_nibble(byte: u8) -> Result<u8, String> {
    match byte {
        b'0'..=b'9' => Ok(byte - b'0'),
        b'a'..=b'f' => Ok(byte - b'a' + 10),
        _ => Err(format!("non-lowercase-hex byte {byte:#x}")),
    }
}

#[derive(Debug)]
struct VectorRow<'a> {
    id: &'a str,
    kind: &'a str,
    user_calls: Vec<(&'a str, usize)>,
    source: &'a str,
    bound_names: Vec<&'a str>,
    free_reads: Vec<&'a str>,
    session_deps: Vec<&'a str>,
    wire_bytes: Vec<u8>,
}

fn parse_list(field: &str) -> Result<Vec<&str>, String> {
    if field == "-" {
        return Ok(Vec::new());
    }
    let items: Vec<&str> = field.split(';').collect();
    if items.iter().any(|item| item.is_empty()) {
        return Err(format!("empty list item in {field:?}"));
    }
    Ok(items)
}

fn parse_user_calls(field: &str) -> Result<Vec<(&str, usize)>, String> {
    if field == "-" {
        return Ok(Vec::new());
    }
    let mut out = Vec::new();
    for entry in field.split(';') {
        let Some((name, arity)) = entry.split_once('/') else {
            return Err(format!("user_calls entry missing '/': {entry:?}"));
        };
        if name.is_empty() {
            return Err(format!("empty user function name in {entry:?}"));
        }
        let arity = arity
            .parse::<usize>()
            .map_err(|_| format!("invalid arity in {entry:?}"))?;
        out.push((name, arity));
    }
    Ok(out)
}

fn parse_vector_file(text: &str) -> Result<Vec<VectorRow<'_>>, String> {
    if text.contains('\r') {
        return Err("carriage return found in TSV".to_owned());
    }
    if !text.ends_with('\n') {
        return Err("TSV missing trailing line feed".to_owned());
    }
    let mut lines = text.lines().enumerate();
    match lines.next() {
        Some((_, line)) if line == HEADER => {}
        _ => return Err("line 1: expected exact dependency extraction header".to_owned()),
    }
    let mut seen_ids = BTreeSet::new();
    let mut rows = Vec::new();
    for (index, line) in lines {
        let at = format!("line {}", index + 1);
        if line.is_empty() || line.starts_with('#') {
            return Err(format!("{at}: empty or comment line"));
        }
        let columns: Vec<&str> = line.split('\t').collect();
        let [
            id,
            kind,
            user_calls,
            source,
            bound_names,
            free_reads,
            session_deps,
            wire_encoding,
        ] = columns.as_slice()
        else {
            return Err(format!("{at}: {} columns instead of 8", columns.len()));
        };
        if columns.iter().any(|column| column.is_empty()) {
            return Err(format!("{at}: empty column"));
        }
        if !seen_ids.insert(*id) {
            return Err(format!("{at}: duplicate id {id}"));
        }
        if !matches!(*kind, "term" | "expr" | "fn" | "program" | "call") {
            return Err(format!("{at}: unknown kind {kind:?}"));
        }
        let user_calls = parse_user_calls(user_calls).map_err(|err| format!("{at}: {err}"))?;
        if user_calls
            .windows(2)
            .any(|pair| pair[0].0.as_bytes() >= pair[1].0.as_bytes())
        {
            return Err(format!(
                "{at}: user_calls is not in strictly ascending UTF-8 order"
            ));
        }
        let bound_names = parse_list(bound_names).map_err(|err| format!("{at}: {err}"))?;
        if bound_names
            .windows(2)
            .any(|pair| pair[0].as_bytes() >= pair[1].as_bytes())
        {
            return Err(format!(
                "{at}: bound_names is not in strictly ascending UTF-8 order"
            ));
        }
        let free_reads = parse_list(free_reads).map_err(|err| format!("{at}: {err}"))?;
        let session_deps = parse_list(session_deps).map_err(|err| format!("{at}: {err}"))?;
        let wire_bytes = from_hex(wire_encoding).map_err(|err| format!("{at}: {err}"))?;
        // Verify canonical list-of-text encoding via the strict decoder.
        let mut c = context(wide());
        let decoded = decode_value(&wire_bytes, &mut c)
            .map_err(|err| format!("{at}: non-canonical wire encoding: {err}"))?;
        let round_tripped = encode_value(&decoded, &mut c)
            .map_err(|err| format!("{at}: re-encode failed: {err}"))?;
        if round_tripped != wire_bytes {
            return Err(format!("{at}: wire bytes do not round-trip identically"));
        }
        rows.push(VectorRow {
            id,
            kind,
            user_calls,
            source,
            bound_names,
            free_reads,
            session_deps,
            wire_bytes,
        });
    }
    Ok(rows)
}

fn call_table(entries: &[(&str, usize)]) -> UserCallTable {
    let mut table = UserCallTable::new();
    for (name, arity) in entries {
        table.insert(name, *arity);
    }
    table
}

// ---------------------------------------------------------------------------
// Contract vectors and format validation

#[test]
fn contract_vectors_replay_every_row_and_wire_encoding() {
    let rows = parse_vector_file(VECTORS_TSV).unwrap();
    assert_eq!(rows.len(), 29, "frozen vector count");
    let command_calls = rows
        .iter()
        .filter(|row| row.source.contains("run "))
        .count();
    assert!(
        command_calls >= 3,
        "at least 3 command-call vectors required, found {command_calls}"
    );
    assert_eq!(command_calls, 4);

    for row in &rows {
        let mut c = context(wide());
        let calls = call_table(&row.user_calls);
        let bound = names_set(&row.bound_names);
        let (free, deps) = match row.kind {
            "term" => {
                let term = parse(row.source, &mut c).unwrap();
                let free = free_read_names(CompiledUnit::Term(&term), &mut c).unwrap();
                let deps = extract_dependencies(CompiledUnit::Term(&term), &bound, &mut c).unwrap();
                (free, deps)
            }
            "expr" => {
                let expr = parse_with_calls(row.source, &calls, &mut c).unwrap();
                let free = free_read_names(CompiledUnit::Expr(&expr), &mut c).unwrap();
                let deps = extract_dependencies(CompiledUnit::Expr(&expr), &bound, &mut c).unwrap();
                (free, deps)
            }
            "fn" => {
                let func = parse_user_function(row.source, &calls, &mut c).unwrap();
                let free = free_read_names(CompiledUnit::Function(&func), &mut c).unwrap();
                let deps =
                    extract_dependencies(CompiledUnit::Function(&func), &bound, &mut c).unwrap();
                (free, deps)
            }
            "program" => {
                let prog = parse_program(row.source, &calls, &mut c).unwrap();
                let free = free_read_names(CompiledUnit::Program(&prog), &mut c).unwrap();
                let deps =
                    extract_dependencies(CompiledUnit::Program(&prog), &bound, &mut c).unwrap();
                (free, deps)
            }
            "call" => {
                let call = parse_call(row.source, &calls, &mut c).unwrap();
                let free = free_read_names(CompiledUnit::Call(&call), &mut c).unwrap();
                let deps = extract_dependencies(CompiledUnit::Call(&call), &bound, &mut c).unwrap();
                (free, deps)
            }
            other => panic!("unexpected kind {other}"),
        };

        assert_eq!(names_vec(&free), row.free_reads, "{} free_reads", row.id);
        assert_eq!(
            names_vec(&deps),
            row.session_deps,
            "{} session_deps",
            row.id
        );
        let wire = deps.encode(&mut c).unwrap();
        assert_eq!(wire, row.wire_bytes, "{} wire_encoding", row.id);
        assert_eq!(
            to_hex(&wire),
            to_hex(&row.wire_bytes),
            "{} wire hex",
            row.id
        );
        assert_eq!(c.retained(), Storage::ZERO, "{} retained", row.id);
    }
}

#[test]
fn vector_format_rejects_malformed_rows() {
    let base_row = "E99\texpr\t-\ta + b\ta\ta;b\ta\t014501ff4401ff61\n";
    assert!(parse_vector_file(&format!("{HEADER}\n{base_row}")).is_ok());

    let malformed = [
        // Wrong column count (7 instead of 8)
        format!("{HEADER}\nE99\texpr\t-\ta + b\ta\ta;b\ta\n"),
        // Unknown unit kind
        format!("{HEADER}\nE99\tblock\t-\ta + b\ta\ta;b\ta\t014501ff4401ff61\n"),
        // Malformed user_calls entry (missing /arity)
        format!("{HEADER}\nE99\texpr\tf\ta + b\ta\ta;b\ta\t014501ff4401ff61\n"),
        // Non-lowercase-hex wire bytes
        format!("{HEADER}\nE99\texpr\t-\ta + b\ta\ta;b\ta\t014501FF4401FF61\n"),
        // Non-canonical base-255 length encoding (trailing zero digit before 0xFF)
        format!("{HEADER}\nE99\texpr\t-\t1\t-\t-\t-\t014500ff\n"),
        // Unsorted bound_names (violates strictly ascending UTF-8 order)
        format!("{HEADER}\nE99\texpr\t-\ta + b\tb;a\ta;b\ta;b\t014502ff4401ff614401ff62\n"),
        // Unsorted user_calls (violates strictly ascending UTF-8 order)
        format!("{HEADER}\nE99\texpr\tg/1;f/1\tf(a)\ta;f\ta;f\ta;f\t014502ff4401ff614401ff66\n"),
    ];
    for (index, bad) in malformed.iter().enumerate() {
        assert!(
            parse_vector_file(bad).is_err(),
            "malformed case {index} unexpectedly passed"
        );
    }
}

// ---------------------------------------------------------------------------
// Stable representation, ordering, direct calls, and session-dependent parse

#[test]
fn stable_utf8_order_and_wire_encoding_match_encode_value() {
    let mut c = context(wide());
    let expr = parse_with_calls(
        "b + a + a1 + a_ + aa + _a + Z + A",
        &UserCallTable::new(),
        &mut c,
    )
    .unwrap();

    // Build two bound sets inserted in opposite orders.
    let forward = names_set(&["A", "Z", "_a", "a", "a1", "a_", "aa", "b"]);
    let mut reverse = BTreeSet::new();
    for name in ["b", "aa", "a_", "a1", "a", "_a", "Z", "A"] {
        reverse.insert(name.to_owned());
    }

    let first = extract_dependencies(CompiledUnit::Expr(&expr), &forward, &mut c).unwrap();
    let second = extract_dependencies(CompiledUnit::Expr(&expr), &reverse, &mut c).unwrap();
    assert_eq!(first, second);
    assert_eq!(
        names_vec(&first),
        vec!["A", "Z", "_a", "a", "a1", "a_", "aa", "b"]
    );
    assert_eq!(first.len(), 8);
    assert!(!first.is_empty());

    let wire_a = first.encode(&mut c).unwrap();
    let wire_b = second.encode(&mut c).unwrap();
    assert_eq!(wire_a, wire_b);

    // Compare byte-for-byte with manually constructed Value::List(Text...).
    let items: Vec<Value> = first
        .names()
        .iter()
        .map(|name| {
            let text = Text::new(name, &mut c).unwrap();
            Value::from_text(text, &mut c).unwrap()
        })
        .collect();
    let list = Value::from_list(List::from_values(&items, &mut c).unwrap(), &mut c).unwrap();
    assert_eq!(wire_a, encode_value(&list, &mut c).unwrap());
    let decoded = decode_value(&wire_a, &mut c).unwrap();
    assert_eq!(decoded.equal(&list, &mut c).unwrap(), Truth::True);

    // Empty set encodes to 01 45 ff and has zero StorageCost.
    let empty = extract_dependencies(CompiledUnit::Expr(&expr), &BTreeSet::new(), &mut c).unwrap();
    assert!(empty.is_empty());
    assert_eq!(empty.len(), 0);
    assert_eq!(empty.storage(), Storage::ZERO);
    assert_eq!(empty.encode(&mut c).unwrap(), [0x01, 0x45, 0xFF]);

    // Non-empty set StorageCost matches sum of (1, name.len()).
    let expected_bytes: u64 = first.names().iter().map(|name| name.len() as u64).sum();
    assert_eq!(first.storage(), Storage::new(8, expected_bytes));
}

#[test]
fn direct_user_function_calls_exclude_captured_names_and_respect_local_shadowing() {
    let mut c = context(wide());
    // Case 1: call affine(z) records only "affine" and "z", never captured "a" or "b".
    let call = parse_call("call affine(z)", &UserCallTable::new(), &mut c).unwrap();
    let bound_v1 = names_set(&["a", "affine", "z"]);
    let bound_v2 = names_set(&["a", "affine", "b", "z"]);
    let deps_v1 = extract_dependencies(CompiledUnit::Call(&call), &bound_v1, &mut c).unwrap();
    let deps_v2 = extract_dependencies(CompiledUnit::Call(&call), &bound_v2, &mut c).unwrap();
    assert_eq!(names_vec(&deps_v1), vec!["affine", "z"]);
    assert_eq!(deps_v1, deps_v2);

    // Case 2: bare user calls in expressions and local function shadowing.
    let calls = call_table(&[("f", 1), ("g", 1)]);
    let expr = parse_with_calls("f(g(z))", &calls, &mut c).unwrap();
    let bound = names_set(&["f", "g", "k", "secret", "z"]);
    let expr_deps = extract_dependencies(CompiledUnit::Expr(&expr), &bound, &mut c).unwrap();
    assert_eq!(names_vec(&expr_deps), vec!["f", "g", "z"]);

    let prog = parse_program("{ fn f(u) = u + k; call f(z) }", &calls, &mut c).unwrap();
    let prog_deps = extract_dependencies(CompiledUnit::Program(&prog), &bound, &mut c).unwrap();
    assert_eq!(names_vec(&prog_deps), vec!["k", "z"]);
}

#[test]
fn session_dependent_parsing_includes_called_user_function_name() {
    let mut c = context(wide());
    let source = "f(z) + a";
    // Without `f` in the call table, `f(z) + a` is a syntax error.
    assert!(parse_with_calls(source, &UserCallTable::new(), &mut c).is_err());

    // With `f/1` in the call table, extraction includes `f` and bound `a`, excluding unbound `z`.
    let calls = call_table(&[("f", 1)]);
    let expr = parse_with_calls(source, &calls, &mut c).unwrap();
    let bound = names_set(&["a", "f"]);
    let deps = extract_dependencies(CompiledUnit::Expr(&expr), &bound, &mut c).unwrap();
    assert_eq!(names_vec(&deps), vec!["a", "f"]);
}

#[test]
fn substitute_and_root_variables_do_not_hide_same_named_user_functions() {
    let mut c = context(wide());
    let calls = call_table(&[("x", 1)]);
    let bound = names_set(&["x"]);

    let sub = parse_with_calls("substitute(x(1) + x, x = 2)", &calls, &mut c).unwrap();
    let sub_deps = extract_dependencies(CompiledUnit::Expr(&sub), &bound, &mut c).unwrap();
    assert_eq!(names_vec(&sub_deps), vec!["x"]);

    let root = parse_with_calls("root(x(1) - x, 0)", &calls, &mut c).unwrap();
    let root_deps = extract_dependencies(CompiledUnit::Expr(&root), &bound, &mut c).unwrap();
    assert_eq!(names_vec(&root_deps), vec!["x"]);
}

// ---------------------------------------------------------------------------
// Cancelling names, whole-operand stored names, conditions, and cache keys

#[test]
fn cancelling_names_whole_operands_and_conditions_invalidate_cache_keys_without_session_version() {
    let mut c = context(wide());
    let bound = names_set(&["a", "b", "f", "r"]);

    // CompiledExpr retains names that cancel during Term simplification.
    for source in ["0*f", "f^0", "f - f"] {
        let expr = parse_with_calls(source, &UserCallTable::new(), &mut c).unwrap();
        let expr_deps = extract_dependencies(CompiledUnit::Expr(&expr), &bound, &mut c).unwrap();
        assert_eq!(names_vec(&expr_deps), vec!["f"], "{source}");

        let term = parse(source, &mut c).unwrap();
        let term_deps = extract_dependencies(CompiledUnit::Term(&term), &bound, &mut c).unwrap();
        assert!(
            term_deps.is_empty(),
            "simplified term for {source} drops f, got {:?}",
            names_vec(&term_deps)
        );
    }

    // Rebinding `f` in a real session changes the cache key of `0*f` even with CallTable anchor.
    let mut session = Session::new();
    define_in(&mut session, "f", Request::new("eval", "", "0"));
    define_in(&mut session, "r", Request::new("roots", "x", "x^2 - 2"));

    let req_cancel = Request::new("fexpr", "", "0*f");
    let (key_cancel_1, deps_cancel_1) =
        derive_session_cache_key(&mut session, &req_cancel, "expr", "0*f", &mut c);
    assert_eq!(deps_cancel_1, vec!["f"]);
    define_in(&mut session, "f", Request::new("fexpr", "", "1/x"));
    let (key_cancel_2, deps_cancel_2) =
        derive_session_cache_key(&mut session, &req_cancel, "expr", "0*f", &mut c);
    assert_eq!(deps_cancel_2, vec!["f"]);
    assert_ne!(key_cancel_1, key_cancel_2);

    // Whole-operand stored name `r` (real `roots` values) extracted via CompiledExpr("r") & `deps` invalidates key.
    let r_expr = parse_with_calls("r", &UserCallTable::new(), &mut c).unwrap();
    let r_deps = extract_dependencies(CompiledUnit::Expr(&r_expr), &bound, &mut c).unwrap();
    assert_eq!(names_vec(&r_deps), vec!["r"]);

    let req_refine = Request::new("refine", "", "r").with_operand("width", "1/100");
    let (key_r1, deps_r1) =
        derive_session_cache_key(&mut session, &req_refine, "expr", "r", &mut c);
    assert_eq!(deps_r1, vec!["r"]);
    define_in(&mut session, "r", Request::new("roots", "x", "x^2 - 3"));
    let (key_r2, deps_r2) =
        derive_session_cache_key(&mut session, &req_refine, "expr", "r", &mut c);
    assert_eq!(deps_r2, vec!["r"]);
    assert_ne!(key_r1, key_r2);

    // Condition comparisons extract both sides.
    let pw_expr =
        parse_with_calls("piecewise(a < b, 1, 2)", &UserCallTable::new(), &mut c).unwrap();
    let pw_term = parse("piecewise(a < b, 1, 2)", &mut c).unwrap();
    assert_eq!(
        names_vec(&extract_dependencies(CompiledUnit::Expr(&pw_expr), &bound, &mut c).unwrap()),
        vec!["a", "b"]
    );
    assert_eq!(
        names_vec(&extract_dependencies(CompiledUnit::Term(&pw_term), &bound, &mut c).unwrap()),
        vec!["a", "b"]
    );
}

// ---------------------------------------------------------------------------
// Fixed-seed property test (1,000 random binding-free terms)

const PROP_SYMBOLS: [&str; 8] = ["a", "b", "c", "x", "y", "z", "sin", "true"];

fn random_term_source(random: &mut Sequence, depth: usize) -> String {
    if depth == 0 || random.index(5) == 0 {
        return match random.index(10) {
            0 | 1 => (*random.pick(&["0", "1", "2", "3/2", "-1"])).to_owned(),
            2 => (*random.pick(&["pi", "i"])).to_owned(),
            3 => {
                let var = *random.pick(&PROP_SYMBOLS[..6]);
                let (head, poly, idx) =
                    *random.pick(&[("root", "s^3 - s - 1", 0), ("croot", "s^3 + 2", 0)]);
                format!("{head}({}, {idx})", poly.replace('s', var))
            }
            _ => (*random.pick(&PROP_SYMBOLS)).to_owned(),
        };
    }
    let mut sub = || random_term_source(random, depth - 1);
    let (lhs, rhs) = (sub(), sub());
    let var = *random.pick(&PROP_SYMBOLS[..6]);
    match random.index(10) {
        0 | 1 => format!("({lhs}) + ({rhs})"),
        2 => format!("({lhs}) - ({rhs})"),
        3 | 4 => format!("({lhs})*({rhs})"),
        5 => format!("({lhs})^2"),
        6 => format!("{}({lhs})", random.pick(&["sin", "cos", "exp", "abs"])),
        7 => format!(
            "piecewise(({lhs}) < ({rhs}), {}, {})",
            random.pick(&PROP_SYMBOLS),
            random.pick(&PROP_SYMBOLS)
        ),
        8 => format!("derivative({lhs}, {var}, {})", random.index(3)),
        _ => format!("substitute({lhs}, {var} = {rhs})"),
    }
}

#[test]
fn property_thousand_random_terms_match_free_symbols_intersection() {
    const SEED: u64 = 0x5EED_0000_0306_0201;
    const TARGET_COUNT: usize = 1_000;

    let mut random = Sequence::new(SEED);
    let mut c = context(wide());
    let empty_calls = UserCallTable::new();
    let mut tested = 0;
    let mut non_empty_deps = 0;
    let mut with_substitute = 0;
    let mut with_derivative = 0;
    let mut with_piecewise = 0;

    while tested < TARGET_COUNT {
        let depth = random.index(4) + 1;
        let source = random_term_source(&mut random, depth);
        let Ok(term) = parse(&source, &mut c) else {
            continue;
        };
        if source.contains("substitute(") {
            with_substitute += 1;
        }
        if source.contains("derivative(") {
            with_derivative += 1;
        }
        if source.contains("piecewise(") {
            with_piecewise += 1;
        }
        let mask = random.next();
        let mut bound = BTreeSet::new();
        for (bit, sym) in PROP_SYMBOLS.iter().enumerate() {
            if (mask >> bit) & 1 == 1 {
                bound.insert((*sym).to_owned());
            }
        }
        tested += 1;
        let mut had_deps = false;
        case(format!("term #{tested}: {source}"), || {
            let expected_free: BTreeSet<String> =
                term.free_symbols(&mut c).unwrap().into_iter().collect();
            let expected_deps: BTreeSet<String> =
                expected_free.intersection(&bound).cloned().collect();
            had_deps = !expected_deps.is_empty();

            let actual_free = free_read_names(CompiledUnit::Term(&term), &mut c).unwrap();
            assert_eq!(actual_free.names(), &expected_free);

            let actual_deps =
                extract_dependencies(CompiledUnit::Term(&term), &bound, &mut c).unwrap();
            assert_eq!(actual_deps.names(), &expected_deps);

            // Re-parsing the canonical displayed Term as CompiledExpr yields identical deps.
            let displayed = term.display(&mut c).unwrap();
            let expr = parse_with_calls(&displayed, &empty_calls, &mut c).unwrap();
            let expr_deps =
                extract_dependencies(CompiledUnit::Expr(&expr), &bound, &mut c).unwrap();
            assert_eq!(expr_deps, actual_deps);

            // Stable encoding across two calls and strict decode round-trip.
            let wire1 = actual_deps.encode(&mut c).unwrap();
            let wire2 = actual_deps.encode(&mut c).unwrap();
            assert_eq!(wire1, wire2);
            let decoded = decode_value(&wire1, &mut c).unwrap();
            assert_eq!(encode_value(&decoded, &mut c).unwrap(), wire1);
            assert_eq!(c.retained(), Storage::ZERO);
        });
        if had_deps {
            non_empty_deps += 1;
        }
    }
    assert_eq!(tested, TARGET_COUNT);
    assert!(non_empty_deps >= 200, "non_empty_deps={non_empty_deps}");
    assert!(with_substitute >= 100, "with_substitute={with_substitute}");
    assert!(with_derivative >= 100, "with_derivative={with_derivative}");
    assert!(with_piecewise >= 100, "with_piecewise={with_piecewise}");
}

// ---------------------------------------------------------------------------
// Resource boundaries, cancellation, fake-clock deadlines, and deep nesting

#[test]
fn library_entry_points_respect_exact_limits_and_cancellation() {
    let mut setup = context(wide());
    let calls = call_table(&[("f", 2)]);

    // CompiledUnit::Term boundary check.
    let term = parse("sin(a + x) + substitute(x + y, x = z + b)", &mut setup).unwrap();
    let bound_term = names_set(&["a", "b", "y"]);
    assert_boundaries(|c| {
        free_read_names(CompiledUnit::Term(&term), c)?;
        Ok(())
    });
    assert_boundaries(|c| {
        let deps = extract_dependencies(CompiledUnit::Term(&term), &bound_term, c)?;
        assert_eq!(names_vec(&deps), vec!["a", "b", "y"]);
        Ok(())
    });

    // CompiledUnit::Expr boundary check.
    let expr = parse_with_calls("a*x + b + f(c, d)", &calls, &mut setup).unwrap();
    let bound_expr = names_set(&["a", "b", "d", "f"]);
    assert_boundaries(|c| {
        let deps = extract_dependencies(CompiledUnit::Expr(&expr), &bound_expr, c)?;
        assert_eq!(names_vec(&deps), vec!["a", "b", "d", "f"]);
        Ok(())
    });

    // CompiledUnit::Function boundary check.
    let func = parse_user_function(
        "fn fac(n) := { if n == 0 then { return base } else { let p = call fac(n - 1); return n * p } }",
        &UserCallTable::new(),
        &mut setup,
    )
    .unwrap();
    let bound_fn = names_set(&["base", "fac", "n"]);
    assert_boundaries(|c| {
        let deps = extract_dependencies(CompiledUnit::Function(&func), &bound_fn, c)?;
        assert_eq!(names_vec(&deps), vec!["base"]);
        Ok(())
    });

    // CompiledUnit::Program boundary check.
    let prog = parse_program(
        "program { let acc = init; for j in xs do { let t = j + step }; if j == 0 then { return acc } else { return fallback } }",
        &UserCallTable::new(),
        &mut setup,
    )
    .unwrap();
    let bound_prog = names_set(&["fallback", "init", "j", "step", "xs"]);
    assert_boundaries(|c| {
        let deps = extract_dependencies(CompiledUnit::Program(&prog), &bound_prog, c)?;
        assert_eq!(
            names_vec(&deps),
            vec!["fallback", "init", "j", "step", "xs"]
        );
        Ok(())
    });

    // CompiledUnit::Call boundary check.
    let call = parse_call("call affine(z, k + m)", &UserCallTable::new(), &mut setup).unwrap();
    let bound_call = names_set(&["affine", "k", "z"]);
    assert_boundaries(|c| {
        let deps = extract_dependencies(CompiledUnit::Call(&call), &bound_call, c)?;
        assert_eq!(names_vec(&deps), vec!["affine", "k", "z"]);
        Ok(())
    });

    // Filtering happens before storage admission: 20 unbound names + 1 bound name fits in max_nodes=1.
    let many_source: String = (0..20)
        .map(|i| format!("u{i}"))
        .chain(std::iter::once("keep".to_owned()))
        .collect::<Vec<_>>()
        .join(" + ");
    let many_expr = parse_with_calls(&many_source, &UserCallTable::new(), &mut setup).unwrap();
    let only_keep = names_set(&["keep"]);
    let mut tight = context(wide().with_max_nodes(1).with_max_storage_bytes(4));
    let filtered =
        extract_dependencies(CompiledUnit::Expr(&many_expr), &only_keep, &mut tight).unwrap();
    assert_eq!(names_vec(&filtered), vec!["keep"]);
    assert_eq!(tight.retained(), Storage::ZERO);
}

#[test]
fn dependency_set_encode_respects_all_limits_and_leaves_no_partial_output() {
    let mut setup = context(wide());
    let expr = parse_with_calls("alpha + beta + gamma", &UserCallTable::new(), &mut setup).unwrap();
    let bound = names_set(&["alpha", "beta", "gamma"]);
    let deps = extract_dependencies(CompiledUnit::Expr(&expr), &bound, &mut setup).unwrap();

    // Work, nodes, storage bytes, cancellation at every poll, and deadline 0.
    assert_boundaries(|c| {
        let _ = deps.encode(c)?;
        Ok(())
    });

    // Exact output bytes pass; minus-1 fails with LimitField::OutputBytes and zero output_used.
    let mut probe = context(wide());
    let wire = deps.encode(&mut probe).unwrap();
    let exact_bytes = wire.len() as u64;
    assert_eq!(probe.output_used(), exact_bytes);
    assert_eq!(probe.retained(), Storage::ZERO);

    let mut exact = context(wide().with_max_output_bytes(exact_bytes));
    assert_eq!(deps.encode(&mut exact).unwrap(), wire);
    assert_eq!(exact.output_used(), exact_bytes);

    let mut short = context(wide().with_max_output_bytes(exact_bytes - 1));
    let err = deps.encode(&mut short).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        err.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::OutputBytes)
    );
    assert_eq!(short.output_used(), 0);
    assert_eq!(short.retained(), Storage::ZERO);
}

#[derive(Clone)]
struct SteppingClock {
    ticks: Arc<AtomicU64>,
}

impl Clock for SteppingClock {
    fn now(&mut self) -> u64 {
        self.ticks.fetch_add(1, Ordering::SeqCst)
    }

    fn fork(&self) -> Box<dyn Clock> {
        Box::new(self.clone())
    }
}

#[derive(Clone)]
struct NeverCancel;

impl CancelProbe for NeverCancel {
    fn is_cancelled(&mut self) -> bool {
        false
    }

    fn fork(&self) -> Box<dyn CancelProbe> {
        Box::new(self.clone())
    }
}

#[test]
fn fake_clock_deadline_stops_extraction_and_encoding_mid_flight() {
    let mut setup = context(wide());
    // Enough nodes (> POLL_WINDOW = 64) so tick 0 passes at the first charge
    // and the second clock poll crosses deadline = 1 mid-flight.
    let long_src: String = (0..80)
        .map(|i| format!("s{i:02}"))
        .collect::<Vec<_>>()
        .join(" + ");
    let expr = parse_with_calls(&long_src, &UserCallTable::new(), &mut setup).unwrap();
    let bound: BTreeSet<String> = (0..80).map(|i| format!("s{i:02}")).collect();

    // Mid-flight deadline during extract_dependencies.
    let ticks = Arc::new(AtomicU64::new(0));
    let mut c = Context::with_observers(
        wide(),
        Box::new(SteppingClock {
            ticks: Arc::clone(&ticks),
        }),
        Box::new(NeverCancel),
    )
    .with_deadline(1);
    let err = extract_dependencies(CompiledUnit::Expr(&expr), &bound, &mut c).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::DeadlineExceeded);
    assert_eq!(ticks.load(Ordering::SeqCst), 2);
    assert_eq!(c.retained(), Storage::ZERO);
    assert_eq!(c.output_used(), 0);

    // Mid-flight deadline during DependencySet::encode.
    let deps = extract_dependencies(CompiledUnit::Expr(&expr), &bound, &mut setup).unwrap();
    let encode_ticks = Arc::new(AtomicU64::new(0));
    let mut ec = Context::with_observers(
        wide(),
        Box::new(SteppingClock {
            ticks: Arc::clone(&encode_ticks),
        }),
        Box::new(NeverCancel),
    )
    .with_deadline(1);
    let err = deps.encode(&mut ec).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::DeadlineExceeded);
    assert_eq!(encode_ticks.load(Ordering::SeqCst), 2);
    assert_eq!(ec.retained(), Storage::ZERO);
    assert_eq!(ec.output_used(), 0);
}

#[test]
fn deep_nesting_passes_on_a_2_mib_thread_stack() {
    const DEPTH: usize = 1_000;
    std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            let limits = wide().with_max_depth(u64::MAX);
            let mut c = context(limits);

            // 1,000 nested for-loops in a program.
            let mut prog_src = String::new();
            for level in 0..DEPTH {
                use std::fmt::Write as _;
                let _ = write!(&mut prog_src, "{{ for k{level} in s do ");
            }
            prog_src.push_str("{ k0 + k999 + t }");
            for _ in 0..DEPTH {
                prog_src.push_str(" }");
            }
            let prog = parse_program(&prog_src, &UserCallTable::new(), &mut c).unwrap();
            let bound = names_set(&["k0", "k999", "s", "t"]);
            let free = free_read_names(CompiledUnit::Program(&prog), &mut c).unwrap();
            assert_eq!(names_vec(&free), vec!["s", "t"]);
            let deps = extract_dependencies(CompiledUnit::Program(&prog), &bound, &mut c).unwrap();
            assert_eq!(names_vec(&deps), vec!["s", "t"]);

            // 1,000 nested `sin(...)` calls as both CompiledUnit::Term and CompiledUnit::Expr.
            let mut nested_src = String::with_capacity(DEPTH * 5 + 1);
            for _ in 0..DEPTH {
                nested_src.push_str("sin(");
            }
            nested_src.push('a');
            for _ in 0..DEPTH {
                nested_src.push(')');
            }
            let term = parse(&nested_src, &mut c).unwrap();
            let expr = parse_with_calls(&nested_src, &UserCallTable::new(), &mut c).unwrap();
            let ab = names_set(&["a", "b"]);
            let term_deps = extract_dependencies(CompiledUnit::Term(&term), &ab, &mut c).unwrap();
            let expr_deps = extract_dependencies(CompiledUnit::Expr(&expr), &ab, &mut c).unwrap();
            assert_eq!(names_vec(&term_deps), vec!["a"]);
            assert_eq!(names_vec(&expr_deps), vec!["a"]);
        })
        .unwrap()
        .join()
        .unwrap();
}

// ---------------------------------------------------------------------------
// Command `deps` helpers

fn define_in(session: &mut Session, name: &str, request: Request) {
    let mut c = context(wide());
    let req = request.with_context_version(session.version());
    let outcome = session.define(name, &req, &mut c);
    assert!(
        outcome.committed_context_version().is_some(),
        "failed to bind {name}: {:?}",
        outcome.result()
    );
}

fn define_fn_in(session: &mut Session, source: &str) {
    let mut c = context(wide());
    let req = Request::new("fn", "", source).with_context_version(session.version());
    let outcome = session.execute(&req, &mut c);
    assert!(
        outcome.committed_context_version().is_some(),
        "failed to define fn {source:?}: {:?}",
        outcome.result()
    );
}

fn deps_request(kind: Option<&str>, input: &str, version: u64) -> Request {
    let req = Request::new("deps", "", input).with_context_version(version);
    match kind {
        Some(k) => req.with_operand("kind", k),
        None => req,
    }
}

fn extract_list_names(outcome: &Outcome) -> Vec<String> {
    let Ok(Settled::Value(Answer::List(value))) = outcome.result() else {
        panic!("expected Answer::List, got {:?}", outcome.result());
    };
    let list = value.as_list().unwrap();
    let mut c = context(wide());
    list.iter(&mut c)
        .unwrap()
        .map(|item| item.as_text().unwrap().as_str().to_owned())
        .collect()
}

fn serialize_line(outcome: &Outcome) -> String {
    let mut c = context(wide());
    String::from_utf8(serialize(outcome, &mut c).unwrap()).unwrap()
}

fn format_expected_list_line(version: u64, names: &[&str]) -> String {
    let inner = names
        .iter()
        .map(|n| format!("\"{n}\""))
        .collect::<Vec<_>>()
        .join(", ");
    format!("answer\t0\t{version}\t0\tlist\tlist({inner})\t-\t-\n")
}

/// Derives a pure-computation cache key for `request` directly from a live
/// `Session` by compiling `unit_source` under `unit_kind` with the session's
/// user-function call table, extracting free read names (`free_read_names`) and
/// session dependencies (via the `deps` command), and classifying each name
/// with `Session::get` into `CallTable`, `dependencies` + `SessionBound`, or
/// `FreeSymbolic`.
fn derive_session_cache_key(
    session: &mut Session,
    request: &Request,
    unit_kind: &str,
    unit_source: &str,
    c: &mut Context,
) -> (CacheKey, Vec<String>) {
    let version = session.version();
    let mut table = UserCallTable::new();
    for name in session.list_names(version, c).unwrap() {
        let val = session.get(&name, version, c).unwrap().unwrap();
        if let Some(uf) = val.as_user_function() {
            table.insert(&name, uf.definition().params().len());
        }
    }
    let free = match unit_kind {
        "expr" => {
            let unit = parse_with_calls(unit_source, &table, c).unwrap();
            free_read_names(CompiledUnit::Expr(&unit), c).unwrap()
        }
        "fn" => {
            let unit = parse_user_function(unit_source, &table, c).unwrap();
            free_read_names(CompiledUnit::Function(&unit), c).unwrap()
        }
        "program" => {
            let unit = parse_program(unit_source, &table, c).unwrap();
            free_read_names(CompiledUnit::Program(&unit), c).unwrap()
        }
        "call" => {
            let unit = parse_call(unit_source, &table, c).unwrap();
            free_read_names(CompiledUnit::Call(&unit), c).unwrap()
        }
        other => panic!("unexpected unit kind {other:?}"),
    };
    let deps_out = session.execute(&deps_request(Some(unit_kind), unit_source, version), c);
    let extracted = extract_list_names(&deps_out);
    let extracted_set: BTreeSet<String> = extracted.iter().cloned().collect();

    let mut all_names: BTreeSet<String> = free.names().clone();
    all_names.extend(extracted_set.iter().cloned());

    let mut dep_owned: Vec<(String, Value)> = Vec::new();
    let mut var_owned: Vec<(String, VariableBinding)> = Vec::new();
    let mut called_owned: Vec<(String, u64, [u8; 32])> = Vec::new();

    for name in all_names {
        if extracted_set.contains(&name) {
            let val = session.get(&name, version, c).unwrap().unwrap();
            if let Some(uf) = val.as_user_function() {
                let arity = uf.definition().params().len() as u64;
                let digest = value_digest(&val, c).unwrap();
                called_owned.push((name, arity, digest));
            } else {
                dep_owned.push((name.clone(), val));
                var_owned.push((name, VariableBinding::SessionBound));
            }
        } else {
            assert!(
                session.get(&name, version, c).unwrap().is_none(),
                "expected unbound free name {name:?}"
            );
            var_owned.push((name, VariableBinding::FreeSymbolic));
        }
    }

    let dep_refs: Vec<(&str, &Value)> = dep_owned.iter().map(|(n, v)| (n.as_str(), v)).collect();
    let var_refs: Vec<(&str, VariableBinding)> =
        var_owned.iter().map(|(n, k)| (n.as_str(), *k)).collect();
    let called_refs: Vec<CalledFunction<'_>> = called_owned
        .iter()
        .map(|(n, a, d)| CalledFunction::new(n.as_str(), *a, *d))
        .collect();

    let key = compute_cache_key(
        &CacheKeyInput::new(request)
            .with_dependencies(&dep_refs)
            .with_bound_variables(&var_refs)
            .with_anchor(EnvironmentAnchor::CallTable(&called_refs)),
        c,
    )
    .unwrap()
    .unwrap();
    (key, extracted)
}

fn publish_with_fallback(outcome: &Outcome, c: &mut Context) -> Vec<u8> {
    match serialize(outcome, c) {
        Ok(line) => line,
        Err(_) if outcome.result().is_err() => {
            let mut fallback = Context::new(Limits::new(), CancelFlag::new());
            let line = serialize(outcome, &mut fallback).unwrap();
            assert!(
                line.len() <= MAX_FALLBACK_LINE_BYTES,
                "fallback line exceeded B={MAX_FALLBACK_LINE_BYTES}: {} bytes",
                line.len()
            );
            line
        }
        Err(_) => Vec::new(),
    }
}

// ---------------------------------------------------------------------------
// Command `deps` tests

#[test]
fn deps_command_replays_all_thirteen_worked_examples_and_exclusion_rules() {
    let mut count = 0usize;
    for line in VECTORS_TSV.lines().skip(1) {
        let cols: Vec<&str> = line.split('\t').collect();
        let id = cols[0];
        let id_num: u32 = id[1..].parse().unwrap();
        if !(1..=13).contains(&id_num) {
            continue;
        }
        let kind = cols[1];
        let user_calls = parse_user_calls(cols[2]).unwrap();
        let source = cols[3];
        let bound_names = parse_list(cols[4]).unwrap();
        let expected_deps = parse_list(cols[6]).unwrap();

        let mut session = Session::new();
        let mut fn_names = BTreeSet::new();
        for (fn_name, arity) in user_calls {
            let params: String = (0..arity)
                .map(|i| format!("p{i}"))
                .collect::<Vec<_>>()
                .join(", ");
            let body = if arity == 0 {
                String::from("1")
            } else {
                String::from("p0")
            };
            define_fn_in(&mut session, &format!("fn {fn_name}({params}) = {body}"));
            fn_names.insert(fn_name);
        }
        for name in &bound_names {
            if fn_names.contains(name) {
                continue;
            }
            if matches!(*name, "pi" | "i" | "undefined") {
                // E02 lists reserved `pi`; confirm session-set rejects it and skip.
                let mut c = context(wide());
                let req = Request::new("eval", "", "1").with_context_version(session.version());
                let err = session
                    .define(name, &req, &mut c)
                    .result()
                    .as_ref()
                    .unwrap_err()
                    .kind();
                assert_eq!(err, ErrorKind::Fault(FaultKind::Unsupported));
                continue;
            }
            define_in(&mut session, name, Request::new("eval", "", "1"));
        }

        let version = session.version();
        let req = deps_request(Some(kind), source, version);
        let mut c = context(wide());
        let outcome = session.execute(&req, &mut c);
        assert_eq!(
            extract_list_names(&outcome),
            expected_deps,
            "deps mismatch on {id}"
        );
        assert_eq!(
            serialize_line(&outcome),
            format_expected_list_line(version, &expected_deps),
            "serialized line mismatch on {id}"
        );
        assert_eq!(session.version(), version);
        count += 1;
    }
    assert_eq!(count, 13);
}

#[test]
fn deps_command_handles_all_kinds_invalid_kinds_reading_order_and_stateless_mode() {
    let mut session = Session::new();
    define_in(&mut session, "a", Request::new("eval", "", "2"));
    define_in(&mut session, "b", Request::new("eval", "", "5"));
    define_in(&mut session, "c", Request::new("eval", "", "7"));
    define_fn_in(&mut session, "fn g(x) = x + c");
    let v = session.version();

    // Omitted kind (default expr), explicit expr/fn/program/call, ASCII whitespace.
    for (kind, input, expected) in [
        (None, "a + x + g(b)", vec!["a", "b", "g"]),
        (Some("expr"), "a + x", vec!["a"]),
        (Some("  expr\t"), "a + b", vec!["a", "b"]),
        (Some("fn"), "fn h(a) = a + b + g(1)", vec!["b", "g"]),
        (
            Some(" program "),
            "program { let a = a + 1; a + b }",
            vec!["a", "b"],
        ),
        (Some("\tcall\n"), "call g(a)", vec!["a", "g"]),
    ] {
        let mut c = context(wide());
        let outcome = session.execute(&deps_request(kind, input, v), &mut c);
        assert_eq!(extract_list_names(&outcome), expected, "{kind:?} {input}");
    }

    // Invalid kind rejects with Syntax, trimmed span, and frame ("deps", 1).
    for (bad_kind, expected_span) in [
        ("", Span::new(0, 0)),
        ("  ", Span::new(2, 2)),
        ("EXPR", Span::new(0, 4)),
        (" EXPR ", Span::new(1, 5)),
        ("term", Span::new(0, 4)),
        ("other", Span::new(0, 5)),
    ] {
        let mut c = context(wide());
        let outcome = session.execute(&deps_request(Some(bad_kind), "a + b", v), &mut c);
        let err = outcome.result().as_ref().unwrap_err();
        assert_eq!(
            err.kind(),
            ErrorKind::Fault(FaultKind::Syntax),
            "{bad_kind:?}"
        );
        assert_eq!(err.span(), expected_span, "{bad_kind:?}");
        let frames: Vec<(&str, u64)> = err
            .frames()
            .iter()
            .map(|f| (f.name(), f.operand_index()))
            .collect();
        assert_eq!(frames, vec![("deps", 1)], "{bad_kind:?}");
    }

    // literal_input under kind=expr is Syntax; wrapped in `{ ... }` under kind=program succeeds.
    {
        let mut c = context(wide());
        let err = session
            .execute(&deps_request(Some("expr"), "[a, b]", v), &mut c)
            .result()
            .as_ref()
            .unwrap_err()
            .kind();
        assert_eq!(err, ErrorKind::Fault(FaultKind::Syntax));

        let out1 = session.execute(&deps_request(Some("program"), "{ [a, b] }", v), &mut c);
        assert_eq!(extract_list_names(&out1), vec!["a", "b"]);

        let out2 = session.execute(
            &deps_request(Some("program"), "{ map(\"k\": a, 1: b) }", v),
            &mut c,
        );
        assert_eq!(extract_list_names(&out2), vec!["a", "b"]);
    }

    // Stateless execute across all 4 kinds returns empty list `list()`.
    for (kind, input) in [
        (None, "a + b"),
        (Some("expr"), "a + b"),
        (Some("fn"), "fn f(x) = x + a"),
        (Some("program"), "program { let x = a; x + b }"),
        (Some("call"), "call f(a)"),
    ] {
        let mut c = context(wide());
        let outcome = execute(&deps_request(kind, input, 0), &mut c);
        assert_eq!(extract_list_names(&outcome), Vec::<String>::new());
        assert_eq!(
            serialize_line(&outcome),
            "answer\t0\t0\t0\tlist\tlist()\t-\t-\n"
        );
    }

    // Stateless negative cases report Syntax with exact span and operand index.
    for (kind, input, expected_idx, expected_span) in [
        (None, "1 +", 0u64, Span::new(3, 3)),
        (Some("bad"), "a + b", 1u64, Span::new(0, 3)),
        (Some("expr"), "f(z)", 0u64, Span::new(0, 1)),
    ] {
        let mut c = context(wide());
        let outcome = execute(&deps_request(kind, input, 0), &mut c);
        let err = outcome.result().as_ref().unwrap_err();
        assert_eq!(
            err.kind(),
            ErrorKind::Fault(FaultKind::Syntax),
            "{kind:?} {input}"
        );
        assert_eq!(err.span(), expected_span, "{kind:?} {input}");
        assert_eq!(err.frames()[0].operand_index(), expected_idx);
    }

    // Reading order reads `kind` (index 1) before `input` (index 0).
    {
        let mut c = context(wide());
        let outcome = session.execute(&deps_request(Some("bad"), "1 +", v), &mut c);
        let err = outcome.result().as_ref().unwrap_err();
        assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::Syntax));
        assert_eq!(err.span(), Span::new(0, 3));
        assert_eq!(err.frames()[0].operand_index(), 1);
    }

    // `deps` is rejected inside program `run` commands with Unsupported.
    {
        let mut c = context(wide());
        let err =
            parse_program("program { run deps(a) }", &UserCallTable::new(), &mut c).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::Unsupported));
    }
}

#[test]
fn deps_command_never_substitutes_or_evaluates_and_accepts_every_value_kind() {
    let mut session = Session::new();
    // Non-substitution and non-evaluation, including a function that divides by zero.
    define_in(&mut session, "a", Request::new("literal", "", "[1, x + 2]"));
    define_in(&mut session, "k", Request::new("eval", "", "11"));
    define_fn_in(&mut session, "fn f(x) = x + k");
    define_fn_in(&mut session, "fn boom(x) := { 1 / 0 }");

    let v = session.version();
    let mut c = context(wide());
    let o1 = session.execute(&deps_request(None, "a + b", v), &mut c);
    assert_eq!(extract_list_names(&o1), vec!["a"]);
    let o2 = session.execute(&deps_request(None, "f(a)", v), &mut c);
    assert_eq!(extract_list_names(&o2), vec!["a", "f"]);
    let o3 = session.execute(&deps_request(None, "boom(a)", v), &mut c);
    assert_eq!(extract_list_names(&o3), vec!["a", "boom"]);

    // Eight representative session value kinds (term, list, record, map, iterator,
    // user-function, program, random-stream) are projected by name only without reading values.
    define_in(&mut session, "v_term", Request::new("eval", "", "42"));
    define_in(
        &mut session,
        "v_list",
        Request::new("literal", "", "[1, 2]"),
    );
    define_in(
        &mut session,
        "v_rec",
        Request::new("literal", "", "record(x: 1)"),
    );
    define_in(
        &mut session,
        "v_map",
        Request::new("literal", "", "map(\"k\": 1)"),
    );
    define_in(
        &mut session,
        "v_iter",
        Request::new("iter-range", "", "0").with_operand("end", "5"),
    );
    define_fn_in(&mut session, "fn v_fn(x) = x");
    let prog = parse_program("{ 1 + 2 }", &UserCallTable::new(), &mut c).unwrap();
    let prog_val = Value::from_program(prog, &mut c).unwrap();
    let prog_hex = to_hex(&encode_value(&prog_val, &mut c).unwrap());
    define_in(
        &mut session,
        "v_prog",
        Request::new("decode-value", "", &format!("\"{prog_hex}\"")),
    );
    define_in(&mut session, "v_rand", Request::new("rand-stream", "", "7"));
    let v = session.version();
    let all_kinds = session.execute(
        &deps_request(
            Some("program"),
            "{ [v_term, v_list, v_rec, v_map, v_iter, v_fn, v_prog, v_rand, unbound_name] }",
            v,
        ),
        &mut c,
    );
    assert_eq!(
        extract_list_names(&all_kinds),
        vec![
            "v_fn", "v_iter", "v_list", "v_map", "v_prog", "v_rand", "v_rec", "v_term"
        ]
    );

    // Direct call capture-by-freeze stability across rebinds via session `deps`.
    let mut capture_session = Session::new();
    define_in(&mut capture_session, "a", Request::new("eval", "", "3"));
    define_in(&mut capture_session, "b", Request::new("eval", "", "7"));
    define_in(&mut capture_session, "z", Request::new("eval", "", "5"));
    define_fn_in(&mut capture_session, "fn affine(x) = a*x + 1");
    let out = capture_session.execute(
        &deps_request(Some("call"), "call affine(z)", capture_session.version()),
        &mut c,
    );
    assert_eq!(extract_list_names(&out), vec!["affine", "z"]);
    define_in(&mut capture_session, "a", Request::new("eval", "", "99"));
    let out = capture_session.execute(
        &deps_request(Some("call"), "call affine(z)", capture_session.version()),
        &mut c,
    );
    assert_eq!(extract_list_names(&out), vec!["affine", "z"]);
    define_fn_in(&mut capture_session, "fn affine(x) = b*x");
    let out = capture_session.execute(
        &deps_request(Some("call"), "call affine(z)", capture_session.version()),
        &mut c,
    );
    assert_eq!(extract_list_names(&out), vec!["affine", "z"]);

    // Nested user calls and local shadowing via session `deps`.
    let mut shadow_session = Session::new();
    define_in(
        &mut shadow_session,
        "secret",
        Request::new("eval", "", "99"),
    );
    define_in(&mut shadow_session, "z", Request::new("eval", "", "1"));
    define_in(&mut shadow_session, "k", Request::new("eval", "", "2"));
    define_fn_in(&mut shadow_session, "fn f(x) = x + secret");
    define_fn_in(&mut shadow_session, "fn g(x) = x");
    let out = shadow_session.execute(
        &deps_request(Some("expr"), "f(g(z))", shadow_session.version()),
        &mut c,
    );
    assert_eq!(extract_list_names(&out), vec!["f", "g", "z"]);
    let out = shadow_session.execute(
        &deps_request(
            Some("program"),
            "{ fn f(u) = u + k; call f(z) }",
            shadow_session.version(),
        ),
        &mut c,
    );
    assert_eq!(extract_list_names(&out), vec!["k", "z"]);

    // Session-dependent parsing of `f(z) + a` via session `deps`.
    let mut parse_session = Session::new();
    define_in(&mut parse_session, "a", Request::new("eval", "", "2"));
    let err = parse_session
        .execute(
            &deps_request(Some("expr"), "f(z) + a", parse_session.version()),
            &mut c,
        )
        .result()
        .as_ref()
        .unwrap_err()
        .kind();
    assert_eq!(err, ErrorKind::Fault(FaultKind::Syntax));
    define_fn_in(&mut parse_session, "fn f(x) = x + 1");
    let out = parse_session.execute(
        &deps_request(Some("expr"), "f(z) + a", parse_session.version()),
        &mut c,
    );
    assert_eq!(extract_list_names(&out), vec!["a", "f"]);

    // `substitute` and `root` variables do not hide same-named user fn `x`.
    let mut binding_session = Session::new();
    define_fn_in(&mut binding_session, "fn x(u) = u + 1");
    for src in ["substitute(x(1) + x, x = 2)", "root(x(1) - x, 0)"] {
        let out = binding_session.execute(
            &deps_request(Some("expr"), src, binding_session.version()),
            &mut c,
        );
        assert_eq!(extract_list_names(&out), vec!["x"], "{src}");
    }
}

#[test]
fn deps_command_cancelling_names_and_cache_key_dependencies() {
    let mut c = context(wide());

    // Live-session cache-key derivation for `deps` (all three mutations on one session).
    let mut key_session = Session::new();
    define_in(&mut key_session, "a", Request::new("eval", "", "1"));
    define_in(&mut key_session, "z", Request::new("eval", "", "5"));
    define_in(&mut key_session, "other", Request::new("eval", "", "10"));

    // (a) `deps` on `a + u` (`a` bound, `u` unbound): rebinding unrelated `other` leaves
    //     both the CallTable-anchored cache key and `deps` output unchanged.
    let req_au = Request::new("deps", "", "a + u");
    let (key_before, deps_before) =
        derive_session_cache_key(&mut key_session, &req_au, "expr", "a + u", &mut c);

    define_in(&mut key_session, "other", Request::new("eval", "", "20"));
    let (key_after_unrelated, deps_after_unrelated) =
        derive_session_cache_key(&mut key_session, &req_au, "expr", "a + u", &mut c);
    assert_eq!(key_before, key_after_unrelated);
    assert_eq!(deps_before, vec!["a"]);
    assert_eq!(deps_after_unrelated, vec!["a"]);

    // (b) Binding `u` in the same session changes `deps` from `[a]` to `[a, u]` and changes the key.
    define_in(&mut key_session, "u", Request::new("eval", "", "9"));
    let (key_after_bind_u, deps_after_bind_u) =
        derive_session_cache_key(&mut key_session, &req_au, "expr", "a + u", &mut c);
    assert_eq!(deps_after_bind_u, vec!["a", "u"]);
    assert_ne!(key_before, key_after_bind_u);

    // (c) `kind=call` on `call f(z)`: binding `f` from unbound to non-function `3` changes `deps`
    //     from `[z]` to `[f, z]` and changes the key (`f` enters `dependencies` as `SessionBound`).
    let req_call = Request::new("deps", "", "call f(z)").with_operand("kind", "call");
    let (key_f_unbound, deps_f_unbound) =
        derive_session_cache_key(&mut key_session, &req_call, "call", "call f(z)", &mut c);
    assert_eq!(deps_f_unbound, vec!["z"]);

    define_in(&mut key_session, "f", Request::new("eval", "", "3"));
    let (key_f_non_fn, deps_f_non_fn) =
        derive_session_cache_key(&mut key_session, &req_call, "call", "call f(z)", &mut c);
    assert_eq!(deps_f_non_fn, vec!["f", "z"]);
    assert_ne!(key_f_unbound, key_f_non_fn);

    // Replacing `f` with a user function moves `f` into the CallTable anchor and changes the key again.
    define_fn_in(&mut key_session, "fn f(x) = x + 1");
    let (key_f_user_fn, deps_f_user_fn) =
        derive_session_cache_key(&mut key_session, &req_call, "call", "call f(z)", &mut c);
    assert_eq!(deps_f_user_fn, vec!["f", "z"]);
    assert_ne!(key_f_non_fn, key_f_user_fn);
    assert_ne!(key_f_unbound, key_f_user_fn);

    // Cancelling names, whole-operand name, and conditions via session `deps`.
    let mut session = Session::new();
    define_in(&mut session, "f", Request::new("eval", "", "2"));
    define_in(&mut session, "r", Request::new("roots", "x", "x^2 - 2"));
    define_in(&mut session, "a", Request::new("eval", "", "1"));
    define_in(&mut session, "b", Request::new("eval", "", "3"));
    let v = session.version();

    for src in ["0*f", "f^0", "f - f"] {
        let out = session.execute(&deps_request(None, src, v), &mut c);
        assert_eq!(extract_list_names(&out), vec!["f"], "{src}");
    }
    let out_r = session.execute(&deps_request(None, "r", v), &mut c);
    assert_eq!(extract_list_names(&out_r), vec!["r"]);
    let out_pw = session.execute(&deps_request(None, "piecewise(a < b, 1, 2)", v), &mut c);
    assert_eq!(extract_list_names(&out_pw), vec!["a", "b"]);
}

fn assert_deps_output_boundary(mut run_outcome: impl FnMut(&mut Context) -> Outcome) {
    let mut probe = context(wide());
    let outcome = run_outcome(&mut probe);
    assert!(outcome.result().is_ok());
    let line = serialize(&outcome, &mut probe).unwrap();
    let exact_bytes = line.len() as u64;
    assert_eq!(probe.retained(), Storage::ZERO);

    let mut exact = context(wide().with_max_output_bytes(exact_bytes));
    let out_exact = run_outcome(&mut exact);
    assert_eq!(serialize(&out_exact, &mut exact).unwrap(), line);
    assert_eq!(exact.output_used(), exact_bytes);
    assert_eq!(exact.retained(), Storage::ZERO);

    let mut short = context(wide().with_max_output_bytes(exact_bytes - 1));
    let out_short = run_outcome(&mut short);
    let err = serialize(&out_short, &mut short).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        err.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::OutputBytes)
    );
    assert!(short.output_used() < exact_bytes);
    assert_eq!(short.retained(), Storage::ZERO);
}

#[test]
fn deps_command_respects_exact_limits_cancellation_and_deadlines() {
    // Stateless `deps` (`kind=expr` and `kind=program`).
    for req in [
        deps_request(Some("expr"), "a*x + b", 0),
        deps_request(Some("program"), "{ let a = 1; a + b }", 0),
    ] {
        assert_boundaries(|c| {
            let outcome = execute(&req, c);
            let _ = outcome.result().as_ref().map_err(Clone::clone)?;
            let _ = serialize(&outcome, c)?;
            Ok(())
        });
        assert_deps_output_boundary(|c| execute(&req, c));
    }

    // Session `deps` `kind=expr` (`f(a) + b`).
    let mut expr_session = Session::new();
    define_in(&mut expr_session, "a", Request::new("eval", "", "1"));
    define_in(&mut expr_session, "b", Request::new("eval", "", "2"));
    define_fn_in(&mut expr_session, "fn f(x) = x + 1");
    let expr_v = expr_session.version();
    let expr_req = deps_request(Some("expr"), "f(a) + b", expr_v);
    assert_boundaries(|c| {
        let outcome = expr_session.execute(&expr_req, c);
        assert_eq!(expr_session.version(), expr_v);
        let _ = outcome.result().as_ref().map_err(Clone::clone)?;
        let _ = serialize(&outcome, c)?;
        Ok(())
    });
    assert_deps_output_boundary(|c| expr_session.execute(&expr_req, c));

    // Session `deps` `kind=fn` and `kind=call`.
    let mut fn_call_session = Session::new();
    define_in(&mut fn_call_session, "a", Request::new("eval", "", "3"));
    define_in(&mut fn_call_session, "b", Request::new("eval", "", "4"));
    define_in(&mut fn_call_session, "z", Request::new("eval", "", "5"));
    define_fn_in(&mut fn_call_session, "fn affine(x) = a*x + 1");
    let fn_call_v = fn_call_session.version();
    for req in [
        deps_request(Some("fn"), "fn h(u) = u + a + b", fn_call_v),
        deps_request(Some("call"), "call affine(z)", fn_call_v),
    ] {
        assert_boundaries(|c| {
            let outcome = fn_call_session.execute(&req, c);
            assert_eq!(fn_call_session.version(), fn_call_v);
            let _ = outcome.result().as_ref().map_err(Clone::clone)?;
            let _ = serialize(&outcome, c)?;
            Ok(())
        });
        assert_deps_output_boundary(|c| fn_call_session.execute(&req, c));
    }

    // Session `deps` `kind=program` (E13 with `run iter-map`).
    let mut program_session = Session::new();
    define_in(&mut program_session, "dec", Request::new("eval", "", "1"));
    define_in(&mut program_session, "k", Request::new("eval", "", "2"));
    define_in(
        &mut program_session,
        "xs",
        Request::new("literal", "", "[1, 2]"),
    );
    define_fn_in(&mut program_session, "fn inc(x) = x + 1");
    let program_v = program_session.version();
    let program_req = deps_request(
        Some("program"),
        "program { fn dec(x) = x - k; let s = run iter-map(xs, inc); run iter-map(s, dec) }",
        program_v,
    );
    assert_boundaries(|c| {
        let outcome = program_session.execute(&program_req, c);
        assert_eq!(program_session.version(), program_v);
        let _ = outcome.result().as_ref().map_err(Clone::clone)?;
        let _ = serialize(&outcome, c)?;
        Ok(())
    });
    assert_deps_output_boundary(|c| program_session.execute(&program_req, c));

    // Command `deps` mid-flight deadline on injected SteppingClock.
    let mut deadline_session = Session::new();
    for i in 0..80 {
        define_in(
            &mut deadline_session,
            &format!("s{i:02}"),
            Request::new("eval", "", "1"),
        );
    }
    let long_src: String = (0..80)
        .map(|i| format!("s{i:02}"))
        .collect::<Vec<_>>()
        .join(" + ");
    let deadline_v = deadline_session.version();
    let ticks = Arc::new(AtomicU64::new(0));
    let mut dc = Context::with_observers(
        wide(),
        Box::new(SteppingClock {
            ticks: Arc::clone(&ticks),
        }),
        Box::new(NeverCancel),
    )
    .with_deadline(1);
    let outcome =
        deadline_session.execute(&deps_request(Some("expr"), &long_src, deadline_v), &mut dc);
    let err = outcome.result().as_ref().unwrap_err();
    assert_eq!(err.kind(), ErrorKind::DeadlineExceeded);
    assert_eq!(ticks.load(Ordering::SeqCst), 2);
    assert_eq!(deadline_session.version(), deadline_v);
    assert_eq!(dc.retained(), Storage::ZERO);
    assert_eq!(dc.output_used(), 0);
}

#[test]
fn deps_command_deep_nesting_passes_on_a_2_mib_thread_stack() {
    const DEPTH: usize = 1_000;
    std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            let mut session = Session::new();
            for name in ["a", "b", "k0", "k999", "s", "t"] {
                define_in(&mut session, name, Request::new("eval", "", "1"));
            }
            let v = session.version();
            let mut c = context(wide().with_max_depth(u64::MAX));

            let mut prog_src = String::new();
            for level in 0..DEPTH {
                use std::fmt::Write as _;
                let _ = write!(&mut prog_src, "{{ for k{level} in s do ");
            }
            prog_src.push_str("{ k0 + k999 + t }");
            for _ in 0..DEPTH {
                prog_src.push_str(" }");
            }
            let out_prog = session.execute(&deps_request(Some("program"), &prog_src, v), &mut c);
            assert_eq!(extract_list_names(&out_prog), vec!["s", "t"]);

            let mut sin_src = String::with_capacity(DEPTH * 5 + 1);
            for _ in 0..DEPTH {
                sin_src.push_str("sin(");
            }
            sin_src.push('a');
            for _ in 0..DEPTH {
                sin_src.push(')');
            }
            let out_expr = session.execute(&deps_request(Some("expr"), &sin_src, v), &mut c);
            assert_eq!(extract_list_names(&out_expr), vec!["a"]);
            assert_eq!(session.version(), v);
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn session_set_wrapping_deps_rolls_back_on_limit_and_cancellation() {
    let build_expr_case = || {
        let mut s = Session::new();
        define_in(&mut s, "r", Request::new("eval", "", "99"));
        define_in(&mut s, "a", Request::new("eval", "", "1"));
        define_in(&mut s, "b", Request::new("eval", "", "2"));
        define_fn_in(&mut s, "fn f(x) = x + 1");
        let req = deps_request(Some("expr"), "f(a) + b", s.version());
        (s, req, vec!["a", "b", "f"])
    };
    let build_program_case = || {
        let mut s = Session::new();
        define_in(&mut s, "r", Request::new("eval", "", "99"));
        define_in(&mut s, "dec", Request::new("eval", "", "1"));
        define_in(&mut s, "k", Request::new("eval", "", "2"));
        define_in(&mut s, "xs", Request::new("literal", "", "[1, 2]"));
        define_fn_in(&mut s, "fn inc(x) = x + 1");
        let req = deps_request(
            Some("program"),
            "program { fn dec(x) = x - k; let s = run iter-map(xs, inc); run iter-map(s, dec) }",
            s.version(),
        );
        (s, req, vec!["inc", "k", "xs"])
    };

    for build in [
        build_expr_case as fn() -> (Session, Request, Vec<&'static str>),
        build_program_case,
    ] {
        // Verify clean commit updates `r` and advances version.
        let (mut s_ok, req_ok, expected) = build();
        let initial_v = s_ok.version();
        let mut c = context(wide());
        let ok_out = s_ok.define("r", &req_ok, &mut c);
        assert_eq!(ok_out.committed_context_version(), Some(initial_v + 1));
        assert_eq!(extract_list_names(&ok_out), expected);

        // Verify exact limits & every cancellation point roll back `r` and version.
        assert_boundaries(|c| {
            let (mut s, req, _) = build();
            let v0 = s.version();
            let outcome = s.define("r", &req, c);
            match outcome.result() {
                Ok(_) => {
                    assert_eq!(s.version(), v0 + 1);
                    Ok(())
                }
                Err(err) => {
                    assert_eq!(s.version(), v0);
                    let mut check_c = context(wide());
                    let stored = s.get("r", v0, &mut check_c).unwrap().unwrap();
                    assert_eq!(stored.display(&mut check_c).unwrap(), "99");
                    Err(err.clone())
                }
            }
        });
    }
}

#[test]
fn seeded_500_random_deps_requests_never_panic_and_stay_within_bounds() {
    const SEED: u64 = 0x5EED_0000_0306_0202;
    const REQUESTS: usize = 500;

    let mut session = Session::new();
    define_in(&mut session, "a", Request::new("eval", "", "3"));
    define_in(&mut session, "b", Request::new("literal", "", "[1, 2]"));
    define_in(&mut session, "c", Request::new("eval", "", "7"));
    define_in(&mut session, "xs", Request::new("literal", "", "[1, 2, 3]"));
    define_fn_in(&mut session, "fn f(x) = x + a");
    define_fn_in(&mut session, "fn inc(x) = x + 1");
    let v = session.version();

    let kinds: [Option<&str>; 8] = [
        None,
        Some("expr"),
        Some("fn"),
        Some("program"),
        Some("call"),
        Some(" program "),
        Some(""),
        Some("bad"),
    ];
    let inputs = [
        "a + b + x",
        "f(a) + c",
        "0*a + sin(b)",
        "substitute(x + a, x = b)",
        "fn h(u) = u + a + f(b)",
        "fn fac(n) := { if n == 0 then { return a } else { let p = call fac(n - 1); return n * p } }",
        "program { let a = a + 1; for j in xs do { j + c }; a + b }",
        "program { let n = run col-len(xs); run iter-map(xs, inc) }",
        "{ [a, b, c] }",
        "{ map(\"k\": a, 1: b) }",
        "call f(b + c)",
        "call unknown(a)",
        "1 +",
        "[a, b]",
        "   ",
    ];

    let mut seq = Sequence::new(SEED);
    let mut ok_count = 0usize;
    let mut err_count = 0usize;
    for idx in 0..REQUESTS {
        let in_session = seq.index(2) == 1;
        let kind = *seq.pick(&kinds);
        let input = *seq.pick(&inputs);
        let req = deps_request(kind, input, if in_session { v } else { 0 });

        let limits = match seq.index(6) {
            0 => Limits::new(),
            1 => Limits::new().with_max_work(1 + seq.index(40) as u64),
            2 => Limits::new().with_max_nodes(1 + seq.index(30) as u64),
            3 => Limits::new().with_max_storage_bytes(16 + seq.index(400) as u64),
            4 => Limits::new().with_max_output_bytes(1 + seq.index(40) as u64),
            _ => Limits::new()
                .with_max_depth(seq.index(8) as u64)
                .with_max_input_bytes(4 + seq.index(60) as u64),
        };

        let mut run_once = || {
            let mut c = context(limits);
            let outcome = if in_session {
                session.execute(&req, &mut c)
            } else {
                execute(&req, &mut c)
            };
            let is_ok = match outcome.result() {
                Ok(_) => true,
                Err(err) => {
                    assert_ne!(
                        err.kind(),
                        ErrorKind::Fault(FaultKind::Internal),
                        "request #{idx} hit Internal: {err:?}"
                    );
                    false
                }
            };
            let bytes = publish_with_fallback(&outcome, &mut c);
            assert_eq!(
                c.retained(),
                Storage::ZERO,
                "request #{idx} leaked retained"
            );
            assert_eq!(session.version(), v, "request #{idx} mutated session");
            (is_ok, bytes)
        };

        let (ok1, first) = run_once();
        let (ok2, second) = run_once();
        assert_eq!(ok1, ok2, "request #{idx} outcome kind differed");
        assert_eq!(first, second, "request #{idx} was non-deterministic");
        if ok1 {
            ok_count += 1;
        } else {
            err_count += 1;
        }
    }
    assert!(
        ok_count > 0 && err_count > 0,
        "ok={ok_count} err={err_count}"
    );
}
