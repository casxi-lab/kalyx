//! The vectors of the cache key, and what its public entry takes from one
//! place.

use std::collections::BTreeMap;

use super::cache_key::{
    CacheKeyInput, CalledFunction, ENGINE_VERSION, EngineVersion, EnvironmentAnchor,
    EvaluationMode, ExternalDependency, VariableBinding, compute_cache_key, preimage,
};
use super::{decode_value, encode_value};
use crate::command::Request;
use crate::context::{CancelFlag, Storage};
use crate::digest::sha256;
use crate::number::{Integer, Rational};
use crate::numerical::{Precision, Rounding};
use crate::syntax::{parse_literal, parse_scope};
use crate::value::Value;
use crate::{Context, ErrorKind, FaultKind, LimitField, LimitId, Limits};

const VECTORS: &str = include_str!("../../vectors/cache_key.tsv");

fn wide() -> Context {
    let limits = Limits::new()
        .with_max_work(1 << 40)
        .with_max_output_bytes(1 << 30);
    Context::new(limits, CancelFlag::new())
}

fn bytes_of(digits: &str) -> Vec<u8> {
    let digit = |byte: u8| char::from(byte).to_digit(16).unwrap() as u8;
    let pairs = digits.as_bytes().chunks(2);
    pairs
        .map(|pair| digit(pair[0]) * 16 + digit(pair[1]))
        .collect()
}

/// The items of a column that `;` separates; none for `-`.
fn items(column: &'static str) -> Vec<&'static str> {
    if column == "-" {
        Vec::new()
    } else {
        column.split(';').collect()
    }
}

/// A value, written as a literal or, after `#`, as its encoding.
fn value(text: &str, c: &mut Context) -> Value {
    match text.strip_prefix('#') {
        Some(digits) => decode_value(&bytes_of(digits), c).unwrap(),
        None => parse_literal(text, c).unwrap(),
    }
}

/// The functions of a call table, written `[name/arity/byte,...]`, where the
/// digest repeats the byte.
fn functions(text: &'static str) -> Vec<CalledFunction<'static>> {
    let inner = text.strip_prefix('[').unwrap().strip_suffix(']').unwrap();
    let entries = inner.split(',').filter(|entry| !entry.is_empty());
    entries
        .map(|entry| {
            let parts: Vec<&str> = entry.split('/').collect();
            let digest = [bytes_of(parts[2])[0]; 32];
            CalledFunction::new(parts[0], parts[1].parse().unwrap(), digest)
        })
        .collect()
}

fn precision(text: &str, c: &mut Context) -> Precision {
    let parts: Vec<&str> = text.split(' ').collect();
    let number = |index: usize| parts[index].parse::<u32>().unwrap();
    let rounding = match parts[1] {
        "nearest" => Rounding::NearestEven,
        "down" => Rounding::Down,
        other => panic!("rounding {other}"),
    };
    let mut tolerance = |exponent: u32| {
        let denominator = Integer::from(1_u64 << exponent);
        Rational::new(Integer::from(1_u64), denominator, c).unwrap()
    };
    let (absolute, relative) = (tolerance(number(2)), tolerance(number(3)));
    let settings = Precision::new(number(0), rounding, c).unwrap();
    let settings = settings.with_tolerances(&absolute, &relative, c).unwrap();
    let settings = settings.with_guard_bits(number(4), number(5), c).unwrap();
    settings.with_max_iterations(number(6) as usize, c).unwrap()
}

// Every row gives its preimage and its key from the fields that it writes,
// under the engine version that it writes.
#[test]
fn the_vectors_give_their_preimages_and_keys() {
    let mut lines = VECTORS.lines();
    let header = "id\tversion\twire\tschema\toperation\tvariable\tinput\toperands\tdependencies\tvariables\tdomain\tassumptions\tmode\tanchor\tio\tresult\tpreimage\tkey";
    assert_eq!(lines.next(), Some(header));
    let mut rows = 0;
    let mut keys: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for line in lines {
        let columns: Vec<&'static str> = line.split('\t').collect();
        let [
            id,
            version,
            wire,
            schema,
            operation,
            variable,
            input,
            operands,
            dependencies,
            variables,
            domain,
            assumptions,
            mode,
            anchor,
            io,
            result,
            image,
            key,
        ] = columns[..]
        else {
            panic!("a row without 18 columns: {line}");
        };
        let c = &mut wide();
        let engine = EngineVersion {
            package: version,
            wire_format: wire.parse().unwrap(),
            key_schema: schema.parse().unwrap(),
        };
        let variable = if variable == "-" { "" } else { variable };
        let (kind, text) = input.split_once(' ').unwrap();
        let mut request = Request::new(operation, variable, text);
        for operand in items(operands) {
            let (role, text) = operand.split_once('=').unwrap();
            request = request.with_operand(role, text);
        }
        let compiled = (kind == "value").then(|| value(text, c));
        let values: Vec<(&str, Value)> = items(dependencies)
            .into_iter()
            .map(|item| item.split_once('=').unwrap())
            .map(|(name, text)| (name, value(text, c)))
            .collect();
        let bindings: Vec<(&str, &Value)> = values.iter().map(|(n, v)| (*n, v)).collect();
        let names: Vec<(&str, VariableBinding)> = items(variables)
            .into_iter()
            .map(|item| match item.split_once('=').unwrap() {
                (name, "free") => (name, VariableBinding::FreeSymbolic),
                (name, "session") => (name, VariableBinding::SessionBound),
                (_, other) => panic!("binding {other}"),
            })
            .collect();
        let scope = (assumptions != "-").then(|| parse_scope(assumptions, c).unwrap());
        let settings = (mode != "exact").then(|| precision(mode, c));
        let table;
        let anchor = match anchor.split(' ').collect::<Vec<_>>()[..] {
            ["stateless"] => EnvironmentAnchor::Stateless,
            ["session", number, calls] => {
                table = if calls == "-" {
                    Vec::new()
                } else {
                    functions(calls)
                };
                EnvironmentAnchor::SessionVersion {
                    version: number.parse().unwrap(),
                    call_table: (calls != "-").then_some(&table[..]),
                }
            }
            [calls] => {
                table = functions(calls.strip_prefix("calls").unwrap());
                EnvironmentAnchor::CallTable(&table)
            }
            _ => panic!("anchor {anchor}"),
        };
        let mut given = CacheKeyInput::new(&request)
            .with_dependencies(&bindings)
            .with_bound_variables(&names)
            .with_anchor(anchor);
        if let Some(value) = &compiled {
            given = given.with_compiled_input(value);
        }
        if domain != "-" {
            given = given.with_explicit_domain(domain);
        }
        if let Some(scope) = &scope {
            given = given.with_assumptions(scope);
        }
        if let Some(settings) = &settings {
            given = given.with_mode(EvaluationMode::Approximate(settings));
        }
        if io == "file-or-device" {
            given = given.with_io_dependency(ExternalDependency::FileOrDevice);
        }

        let c = &mut wide();
        let found = preimage(engine, &given, c);
        assert_eq!((c.output_used(), c.retained()), (0, Storage::ZERO), "{id}");
        match result {
            "ok" => {
                let found = found.unwrap().unwrap();
                assert_eq!(found, bytes_of(image), "{id}");
                assert_eq!(sha256(&found).to_vec(), bytes_of(key), "{id}");
                keys.entry(key).or_default().push(id);
            }
            "none" => assert!(found.unwrap().is_none(), "{id}"),
            "InvalidBinding" => {
                let kind = found.unwrap_err().kind();
                assert_eq!(kind, ErrorKind::Fault(FaultKind::InvalidBinding), "{id}");
            }
            other => panic!("{id}: {other}"),
        }
        // The public entry does the same under the version of the library.
        let public = compute_cache_key(&given, &mut wide());
        let own = preimage(ENGINE_VERSION, &given, &mut wide());
        assert_eq!(
            public.map(|key| key.map(|key| *key.as_bytes())).ok(),
            own.map(|bytes| bytes.map(|bytes| sha256(&bytes))).ok(),
            "{id}"
        );
        rows += 1;
    }
    assert_eq!(rows, 57);

    // Two rows have one key only where they write one scope or one map in two
    // orders. So each field that a row changes changes the key.
    let mut shared: Vec<Vec<&str>> = keys.into_values().filter(|ids| ids.len() > 1).collect();
    shared.sort_unstable();
    assert_eq!(shared, [["K46", "K47"], ["K48", "K49"]]);
}

// What the constant reads is what a preimage begins with: both come from one
// place.
#[test]
fn a_preimage_begins_with_the_engine_version() {
    let request = Request::new("eval", "", "1");
    let found = preimage(ENGINE_VERSION, &CacheKeyInput::new(&request), &mut wide());
    let package = ENGINE_VERSION.package();
    let mut beginning = b"kalyx-cache-key-v1\0".to_vec();
    beginning.extend([u8::try_from(package.len()).unwrap(), 0xFF]);
    beginning.extend(package.as_bytes());
    beginning.extend([ENGINE_VERSION.wire_format(), ENGINE_VERSION.key_schema()]);
    assert!(found.unwrap().unwrap().starts_with(&beginning));
}

// A compiled input stands in the preimage as the byte 1 and its encoding,
// whatever its kind, and nothing around it changes with it.
#[test]
fn a_compiled_input_is_written_as_its_encoding() {
    let c = &mut wide();
    let request = Request::new("simplify", "x", "").with_operand("scope", "x: real");
    let image = |input: &CacheKeyInput<'_>| {
        let found = preimage(ENGINE_VERSION, input, &mut wide());
        found.unwrap().unwrap()
    };
    // The empty text is the byte 0 and the length 0.
    let text = image(&CacheKeyInput::new(&request));
    let marked = b"x\x00\xFF\x01\xFF";
    let at = text.windows(5).position(|bytes| bytes == marked).unwrap() + 1;
    let encodings = [
        // The term `x`, `fn f(x) = x` and `{ x }`.
        value("x", c),
        value("#014a01ff660001ff01ff780301ff78ff", c),
        value("#014b01ff1b0301ff78", c),
    ];
    for value in &encodings {
        let found = image(&CacheKeyInput::new(&request).with_compiled_input(value));
        let mut expected = text[..at].to_vec();
        expected.push(0x01);
        expected.extend(encode_value(value, c).unwrap());
        expected.extend(&text[at + 2..]);
        assert_eq!(found, expected, "{value:?}");
    }
}

// The bound of a preimage is the output that is left, to the byte.
#[test]
fn a_preimage_fits_exactly_in_the_output_that_is_left() {
    let request = Request::new("eval", "", "1");
    let input = CacheKeyInput::new(&request);
    let whole = preimage(ENGINE_VERSION, &input, &mut wide());
    let length = whole.unwrap().unwrap().len() as u64;
    for used in [0, 3] {
        for (limit, passes) in [(length + used, true), (length + used - 1, false)] {
            let limits = Limits::new().with_max_output_bytes(limit);
            let mut c = Context::new(limits, CancelFlag::new());
            c.charge_output(used).unwrap();
            match compute_cache_key(&input, &mut c) {
                Ok(key) => assert!(passes && key.is_some()),
                Err(error) => {
                    let id = LimitId::Field(LimitField::OutputBytes);
                    assert!(!passes, "{used}");
                    assert_eq!(error.exceeded().unwrap().id(), &id);
                }
            }
            assert_eq!(c.output_used(), used);
        }
    }
}
