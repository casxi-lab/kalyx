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
use kalyx::context::{CancelFlag, CancelProbe, Clock, Storage, StorageCost};
use kalyx::dependencies::{CompiledUnit, DependencySet, extract_dependencies, free_read_names};
use kalyx::encoding::{
    CacheKeyInput, EnvironmentAnchor, VariableBinding, compute_cache_key, decode_value,
    encode_value,
};
use kalyx::syntax::{
    UserCallTable, parse, parse_call, parse_literal, parse_program, parse_user_function,
    parse_with_calls,
};
use kalyx::value::{List, Text, Value};
use kalyx::{Context, ErrorKind, LimitField, LimitId, Limits, Request, Truth};
use support::{Sequence, case};

const VECTORS_TSV: &str = include_str!("../vectors/dependency_extraction.tsv");
const HEADER: &str =
    "id\tkind\tuser_calls\tsource\tbound_names\tfree_reads\tsession_deps\twire_encoding";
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
        let bound_names = parse_list(bound_names).map_err(|err| format!("{at}: {err}"))?;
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
        table.insert(*name, *arity);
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

    // Rebinding `f` changes the cache key of `0*f` even with CallTable(&[]) anchor (no SessionVersion).
    let req_cancel = Request::new("fexpr", "", "0*f");
    let v_zero = parse_literal("0", &mut c).unwrap();
    let v_inv = parse_literal("1/x", &mut c).unwrap();
    let key_cancel_1 = compute_cache_key(
        &CacheKeyInput::new(&req_cancel)
            .with_dependencies(&[("f", &v_zero)])
            .with_bound_variables(&[("f", VariableBinding::SessionBound)])
            .with_anchor(NO_CALLS),
        &mut c,
    )
    .unwrap()
    .unwrap();
    let key_cancel_2 = compute_cache_key(
        &CacheKeyInput::new(&req_cancel)
            .with_dependencies(&[("f", &v_inv)])
            .with_bound_variables(&[("f", VariableBinding::SessionBound)])
            .with_anchor(NO_CALLS),
        &mut c,
    )
    .unwrap()
    .unwrap();
    assert_ne!(key_cancel_1, key_cancel_2);

    // Whole-operand stored name `r` (e.g. `refine r`) extracted via CompiledExpr("r") invalidates key.
    let r_expr = parse_with_calls("r", &UserCallTable::new(), &mut c).unwrap();
    let r_deps = extract_dependencies(CompiledUnit::Expr(&r_expr), &bound, &mut c).unwrap();
    assert_eq!(names_vec(&r_deps), vec!["r"]);

    let req_refine = Request::new("refine", "", "r").with_operand("width", "1/100");
    let v_r1 = parse_literal("1", &mut c).unwrap();
    let v_r2 = parse_literal("2", &mut c).unwrap();
    let key_r1 = compute_cache_key(
        &CacheKeyInput::new(&req_refine)
            .with_dependencies(&[("r", &v_r1)])
            .with_bound_variables(&[("r", VariableBinding::SessionBound)])
            .with_anchor(NO_CALLS),
        &mut c,
    )
    .unwrap()
    .unwrap();
    let key_r2 = compute_cache_key(
        &CacheKeyInput::new(&req_refine)
            .with_dependencies(&[("r", &v_r2)])
            .with_bound_variables(&[("r", VariableBinding::SessionBound)])
            .with_anchor(NO_CALLS),
        &mut c,
    )
    .unwrap()
    .unwrap();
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

    while tested < TARGET_COUNT {
        let depth = random.index(4) + 1;
        let source = random_term_source(&mut random, depth);
        let Ok(term) = parse(&source, &mut c) else {
            continue;
        };
        let mask = random.next();
        let mut bound = BTreeSet::new();
        for (bit, sym) in PROP_SYMBOLS.iter().enumerate() {
            if (mask >> bit) & 1 == 1 {
                bound.insert((*sym).to_owned());
            }
        }
        tested += 1;
        case(format!("term #{tested}: {source}"), || {
            let expected_free: BTreeSet<String> =
                term.free_symbols(&mut c).unwrap().into_iter().collect();
            let expected_deps: BTreeSet<String> =
                expected_free.intersection(&bound).cloned().collect();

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
    }
    assert_eq!(tested, TARGET_COUNT);
}

// ---------------------------------------------------------------------------
// Resource boundaries, cancellation, fake-clock deadlines, and deep nesting

#[test]
fn library_entry_points_respect_exact_limits_and_cancellation() {
    let mut setup = context(wide());
    let calls = call_table(&[("f", 2)]);

    // RB01: CompiledUnit::Term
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

    // RB02: CompiledUnit::Expr
    let expr = parse_with_calls("a*x + b + f(c, d)", &calls, &mut setup).unwrap();
    let bound_expr = names_set(&["a", "b", "d", "f"]);
    assert_boundaries(|c| {
        let deps = extract_dependencies(CompiledUnit::Expr(&expr), &bound_expr, c)?;
        assert_eq!(names_vec(&deps), vec!["a", "b", "d", "f"]);
        Ok(())
    });

    // RB03: CompiledUnit::Function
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

    // RB04: CompiledUnit::Program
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

    // RB05: CompiledUnit::Call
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

    // RB06: work, nodes, storage bytes, cancellation at every poll, and deadline 0.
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
