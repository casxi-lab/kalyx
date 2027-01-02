//! Unit tests of the syntax of functions and programs on the wire: the bytes of
//! every shape, what is rejected and where, the limits, deep nesting and random
//! units.

use std::collections::BTreeSet;

use super::collection_tests::{int, list, map, mapped, record, repeat, tuple, valued};
use super::containers::Input;
use super::pieces::write_pieces;
use super::programs::{
    SyntaxRead, is_accepted_head, list_head, list_syntax, read_body, read_head, read_program,
};
use super::reader::Reader;
use super::writer::Writer;
use super::{decode_value, encode_value};
use crate::context::{CancelFlag, Storage, StorageCost};
use crate::program::function_tests::{
    definition, function, program, program_value, wide, written_sources,
};
use crate::program::{CompiledFunction, CompiledNode, CompiledProgram};
use crate::value::{IteratorValue, List, MapKey, Text, Value};
use crate::{Context, Error, ErrorKind, FaultKind, LimitField, LimitId, Limits, Result, parse};

// ---------------------------------------------------------------------------
// Helpers

fn encoded_program(unit: &CompiledProgram) -> Vec<u8> {
    let c = &mut wide();
    let mut pieces = Vec::new();
    let nodes = unit.nodes();
    list_syntax(nodes, nodes.len() - 1, &mut |piece| pieces.push(piece), c).unwrap();
    let mut writer = Writer::new();
    write_pieces(&pieces, &mut writer, c).unwrap();
    writer.into_bytes()
}

fn encoded_function(unit: &CompiledFunction) -> Vec<u8> {
    let c = &mut wide();
    let mut pieces = Vec::new();
    let (definition, nodes) = unit.parts();
    let mut add = |piece| pieces.push(piece);
    list_head(definition, &mut add, c).unwrap();
    list_syntax(nodes, definition.body.root(), &mut add, c).unwrap();
    let mut writer = Writer::new();
    write_pieces(&pieces, &mut writer, c).unwrap();
    writer.into_bytes()
}

/// The program of `bytes`, whether it is accepted, and its cost.
fn read_as_program(bytes: &[u8], c: &mut Context) -> Result<(CompiledProgram, bool, Storage)> {
    let mut input = Input {
        reader: Reader::new(bytes),
        cost: Storage::ZERO,
    };
    let SyntaxRead { nodes, is_accepted } = read_program(0, &mut input, c)?;
    input.reader.finish()?;
    Ok((CompiledProgram::from_nodes(nodes), is_accepted, input.cost))
}

/// The function of `bytes`, whether it is accepted, and its cost.
fn read_as_function(bytes: &[u8], c: &mut Context) -> Result<(CompiledFunction, bool, Storage)> {
    let mut input = Input {
        reader: Reader::new(bytes),
        cost: Storage::ZERO,
    };
    let mut head = read_head(&mut input, c)?;
    let read = read_body(head.body, 1, &mut input, c)?;
    input.reader.finish()?;
    let is_accepted = is_accepted_head(&head) && read.is_accepted;
    head.body = head.body.at(read.nodes.len() - 1);
    let unit = CompiledFunction::from_nodes(head, read.nodes);
    Ok((unit, is_accepted, input.cost))
}

/// The bytes of `text`: pairs of hexadecimal digits, and names between quotes,
/// with any spaces between them. A name stands for its length and its bytes.
fn bytes(text: &str) -> Vec<u8> {
    let mut bytes = Vec::new();
    for word in text.split_whitespace() {
        if let Some(name) = word.strip_prefix('\'') {
            let name = name.strip_suffix('\'').unwrap();
            if !name.is_empty() {
                bytes.push(u8::try_from(name.len()).unwrap());
            }
            bytes.push(0xFF);
            bytes.extend(name.bytes());
        } else {
            let digits: Vec<char> = word.chars().collect();
            for pair in digits.chunks(2) {
                let pair: String = pair.iter().collect();
                bytes.push(u8::from_str_radix(&pair, 16).unwrap());
            }
        }
    }
    bytes
}

fn is_invalid(error: &Error) -> bool {
    error.kind() == ErrorKind::Fault(FaultKind::InvalidEncoding)
}

fn exceeded(error: &Error) -> Option<LimitField> {
    match error.exceeded()?.id() {
        LimitId::Field(field) => Some(*field),
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// Bytes

/// A block of one statement: its source, and the bytes after the number of
/// the statements.
const SHAPES: [(&str, &str); 43] = [
    ("0", "1B 00 FF 01FF"),
    ("1.5", "1B 00 03FF 02FF"),
    ("pi", "1B 01 00"),
    ("i", "1B 01 01"),
    ("undefined", "1B 02"),
    ("x", "1B 03 'x'"),
    ("-x", "1B 04 03 'x'"),
    ("x^y", "1B 05 03 'x' 03 'y'"),
    ("x + y - z", "1B 06 03FF 00 01 03 'x' 03 'y' 03 'z'"),
    ("x/y*z", "1B 07 03FF 01 00 03 'x' 03 'y' 03 'z'"),
    ("sin(x)", "1B 08 'sin' 01FF 03 'x'"),
    ("c()", "1B 08 'c' FF"),
    (
        "piecewise(x < 1, y, z)",
        "1B 09 15 02 03 'x' 00 01FF 01FF 03 'y' 03 'z'",
    ),
    ("derivative(x, y, 1)", "1B 0A 'y' 03 'x' 00 01FF 01FF"),
    (
        "substitute(x, y = z, x = y)",
        "1B 0B 02FF 'y' 'x' 03 'x' 03 'z' 03 'y'",
    ),
    ("root(x, 1)", "1B 0C 03 'x' 00 01FF 01FF"),
    ("croot(x, 1)", "1B 0D 03 'x' 00 01FF 01FF"),
    ("true", "1B 0E 01"),
    ("\"ab\"", "1B 0F 'ab'"),
    ("[x, false]", "1B 10 02FF 03 'x' 0E 00"),
    ("()", "1B 11 FF"),
    ("{b: x, a: y}", "1B 12 02FF 'b' 'a' 03 'x' 03 'y'"),
    (
        "{2: x, \"a\": y, true: z}",
        "1B 13 03FF 01 00 02FF 02 'a' 00 01 03 'x' 03 'y' 03 'z'",
    ),
    (
        "if true then { x } else { y }",
        "20 14 01 01FF 1B 03 'x' 01FF 1B 03 'y'",
    ),
    (
        "if (true) then { x } else { y }",
        "20 0E 01 01FF 1B 03 'x' 01FF 1B 03 'y'",
    ),
    (
        "if x >= y then { x } else { y }",
        "20 15 05 03 'x' 03 'y' 01FF 1B 03 'x' 01FF 1B 03 'y'",
    ),
    (
        "if is_nonzero(x) then { x } else { y }",
        "20 16 08 03 'x' 01FF 1B 03 'x' 01FF 1B 03 'y'",
    ),
    (
        "if defined(x) then { x } else { y }",
        "20 17 03 'x' 01FF 1B 03 'x' 01FF 1B 03 'y'",
    ),
    (
        "if not(false) then { x } else { y }",
        "20 18 14 00 01FF 1B 03 'x' 01FF 1B 03 'y'",
    ),
    (
        "if and(true, false) then { x } else { y }",
        "20 19 02FF 14 01 14 00 01FF 1B 03 'x' 01FF 1B 03 'y'",
    ),
    (
        "if or(true, false) then { x } else { y }",
        "20 1A 02FF 14 01 14 00 01FF 1B 03 'x' 01FF 1B 03 'y'",
    ),
    (
        "if call h() then { x } else { y }",
        "20 21 'h' FF 01FF 1B 03 'x' 01FF 1B 03 'y'",
    ),
    ("let a = x", "1C 'a' 03 'x'"),
    ("fn h(x, y) = x", "1D 'h' 00 02FF 'x' 'y' 03 'x'"),
    ("fn h() := { 1 }", "1D 'h' 01 FF 01FF 1B 00 01FF 01FF"),
    ("for k in x do { k }", "1E 'k' 03 'x' 01FF 1B 03 'k'"),
    ("return x", "1F 03 'x'"),
    (
        "call h(x, call g(y))",
        "1B 21 'h' 02FF 03 'x' 21 'g' 01FF 03 'y'",
    ),
    ("let a = call h()", "1C 'a' 21 'h' FF"),
    ("run iter-product()", "1B 22 'iter-product' FF"),
    (
        "run col-field(r, pi)",
        "1B 22 'col-field' 02FF 00 01 'pi' 03 'r'",
    ),
    (
        "run iter-range(1, [x])",
        "1B 22 'iter-range' 02FF 00 00 00 01FF 01FF 10 01FF 03 'x'",
    ),
    (
        "return run col-len(run iter-collect(x))",
        "1F 22 'col-len' 01FF 00 22 'iter-collect' 01FF 00 03 'x'",
    ),
];

/// The variants that `node` is made of, without what they hold.
fn variants(node: &CompiledNode) -> String {
    let text = format!("{node:?}");
    let is_held = |c: char| !(c.is_ascii_alphabetic() || c == '(');
    let variants = text.split(is_held).next().unwrap();
    let variants = variants.trim_end_matches("true");
    String::from(variants.trim_end_matches("false"))
}

#[test]
fn every_shape_has_its_bytes_and_reads_back() {
    let mut shapes = BTreeSet::new();
    for (source, expected) in SHAPES {
        let unit = program(&format!("{{ {source} }}"));
        let expected = bytes(&format!("01FF {expected}"));
        assert_eq!(encoded_program(&unit), expected, "{source}");
        let (read, is_accepted, _) = read_as_program(&expected, &mut wide()).unwrap();
        assert!(is_accepted, "{source}");
        assert_eq!(read, unit, "{source}");
        shapes.extend(unit.nodes().iter().map(variants));
    }
    // Those of the 35 codes, and the block, which has none.
    assert_eq!(shapes.len(), 36, "{shapes:?}");
    let unit = definition("fn h(x, y) = x^2");
    let expected = bytes("'h' 00 02FF 'x' 'y' 05 03 'x' 00 02FF 01FF");
    assert_eq!(encoded_function(&unit), expected);
    assert_eq!(read_as_function(&expected, &mut wide()).unwrap().0, unit);
}

// Every beginning of an encoding fails, and so does one with a byte after it.
#[test]
fn an_encoding_has_no_byte_more_or_less() {
    for (source, _) in SHAPES {
        let mut bytes = encoded_program(&program(&format!("{{ {source} }}")));
        for length in 0..bytes.len() {
            let error = read_as_program(&bytes[..length], &mut wide()).unwrap_err();
            assert!(is_invalid(&error), "{source}: {length}");
        }
        bytes.push(0x00);
        let error = read_as_program(&bytes, &mut wide()).unwrap_err();
        assert!(is_invalid(&error), "{source}");
    }
}

#[test]
fn what_no_unit_is_encoded_as_is_rejected_where_it_is_read() {
    for text in [
        // An empty block, and one with more statements than follow.
        "FF",
        "02FF 1B 02",
        // Codes out of their places: a value without a statement, a condition as
        // a value, a statement after a `return`, and one after an `if`.
        "01FF 02",
        "01FF 1B 14 01",
        "02FF 1F 02 1B 02",
        "01FF 1B 23",
        "01FF 1B 1B 02",
        "01FF 20 02 01FF 1B 02",
        // Literals and call forms in the body of an immediate function, also
        // below a condition.
        "01FF 1D 'h' 00 FF 0E 01",
        "01FF 1D 'h' 00 FF 04 10 FF",
        "01FF 1D 'h' 00 FF 21 'g' FF",
        "01FF 1D 'h' 00 FF 09 17 0F 'a' 02 02",
        // A call form inside an expression.
        "01FF 1B 04 21 'h' FF",
        // Numbers: 2/4, 1/0, 1/3, 0/2 and a digit 0 at the end.
        "01FF 1B 00 02FF 04FF",
        "01FF 1B 00 01FF FF",
        "01FF 1B 00 01FF 03FF",
        "01FF 1B 00 FF 02FF",
        "01FF 1B 00 0100FF 01FF",
        // Codes of a constant, a truth value, an operator, a relation, a
        // property, a mode and an operand.
        "01FF 1B 01 02",
        "01FF 1B 0E 02",
        "01FF 1B 06 02FF 02 02 02",
        "01FF 20 15 06 02 02 01FF 1B 02 01FF 1B 02",
        "01FF 20 16 09 02 01FF 1B 02 01FF 1B 02",
        "01FF 1D 'h' 02 FF 02",
        "01FF 1B 22 'col-len' 01FF 02 02",
        // Too few operands.
        "01FF 1B 06 01FF 02",
        "01FF 1B 07 FF",
        "01FF 1B 0B FF 02",
        "01FF 20 19 01FF 14 01 01FF 1B 02 01FF 1B 02",
        "01FF 20 1A FF 01FF 1B 02 01FF 1B 02",
        // Repeated names and keys.
        "01FF 1B 0B 02FF 'x' 'x' 02 02 02",
        "01FF 1B 12 02FF 'x' 'x' 02 02",
        "01FF 1B 13 02FF 01 00 01FF 01 00 01FF 02 02",
        "01FF 1D 'h' 00 02FF 'x' 'x' 02",
        "01FF 1D 'h' 00 01FF 'h' 02",
        // Names of a wrong form, and a string that is not UTF-8.
        "01FF 1B 03 ''",
        "01FF 1B 03 '1x'",
        "01FF 1B 03 'x-y'",
        "01FF 1B 0F 01FF 80",
        "01FF 1B 22 'col-' FF",
        "01FF 1B 22 'col--len' FF",
        "01FF 1B 22 '-len' FF",
        "01FF 1B 13 01FF 03 02",
    ] {
        let error = read_as_program(&bytes(text), &mut wide()).unwrap_err();
        assert!(is_invalid(&error), "{text}: {error}");
    }
}

// These are read to their end, since every limit is compared before.
#[test]
fn a_unit_outside_the_last_conditions_is_read_and_not_accepted() {
    for text in [
        "01FF 1B 03 'pi'",
        "01FF 1B 0A 'i' 02 02",
        "01FF 1B 0B 01FF 'undefined' 02 02",
        "01FF 1C 'pi' 02",
        "01FF 1E 'i' 02 01FF 1B 02",
        "01FF 1D 'sin' 00 FF 02",
        "01FF 1D 'h' 00 01FF 'pi' 02",
        "01FF 1B 08 'sin' 02FF 02 02",
        "01FF 1B 08 'rootn' 01FF 02",
        "01FF 1B 08 'list' FF",
        "01FF 1B 08 'not' 01FF 02",
        "01FF 1B 08 'true' FF",
        "01FF 1B 21 'sin' 01FF 02",
        "01FF 1B 22 'col-none' FF",
        "01FF 1B 22 'col-len' FF",
        "01FF 1B 22 'col-len' 01FF 01 'x'",
        "01FF 1B 22 'col-field' 02FF 00 00 02 02",
        "01FF 1B 22 'precision' 02FF 00 01 'middle' 02",
    ] {
        let (_, is_accepted, _) = read_as_program(&bytes(text), &mut wide()).unwrap();
        assert!(!is_accepted, "{text}");
    }
    for text in ["'sin' 00 FF 02", "'h' 00 01FF 'pi' 02"] {
        assert!(!read_as_function(&bytes(text), &mut wide()).unwrap().1);
    }
    // Names that only look like those: a field, a word, and a symbol.
    for text in [
        "01FF 1B 12 01FF 'pi' 02",
        "01FF 1B 22 'col-field' 02FF 00 01 'true' 02",
        "01FF 1B 03 'sin'",
        "01FF 1B 03 'true'",
        "01FF 1C 'list' 02",
        "01FF 1D 'h' 00 01FF 'sin' 02",
    ] {
        assert!(
            read_as_program(&bytes(text), &mut wide()).unwrap().1,
            "{text}"
        );
    }
}

// ---------------------------------------------------------------------------
// Limits

#[test]
fn a_unit_is_read_exactly_under_the_limits_that_it_needs() {
    for (source, depth) in [
        ("{ x^2*3 + 1 }", 5),
        ("{ let a = [1, \"abc\"]; fn h(x, y) := { x }; a }", 4),
        ("{ for k in x do { if k then { 1 } else { -k } } }", 5),
        ("{ run col-field(call h(r), name) }", 4),
    ] {
        let unit = program(source);
        let bytes = encoded_program(&unit);
        let Storage { nodes, bytes: size } =
            Value::from_program(unit, &mut wide()).unwrap().storage();
        let read = |limits| read_as_program(&bytes, &mut Context::new(limits, CancelFlag::new()));
        let exact = Limits::new()
            .with_max_depth(depth)
            .with_max_nodes(nodes)
            .with_max_storage_bytes(size);
        assert_eq!(
            read(exact).unwrap().2,
            Storage::new(nodes, size),
            "{source}"
        );
        for (limits, field) in [
            (exact.with_max_depth(depth - 1), LimitField::Depth),
            (exact.with_max_nodes(nodes - 1), LimitField::Nodes),
            (
                exact.with_max_storage_bytes(size - 1),
                LimitField::StorageBytes,
            ),
        ] {
            let error = read(limits).unwrap_err();
            assert_eq!(exceeded(&error), Some(field), "{source}");
        }
    }
}

// The code of a node is compared with its place before the depth, and a field
// with its limit before the fields after it.
#[test]
fn the_first_failure_on_the_wire_is_the_one_that_is_reported() {
    let under = |limits, text: &str| {
        let c = &mut Context::new(limits, CancelFlag::new());
        read_as_program(&bytes(text), c).unwrap_err()
    };
    let shallow = Limits::new().with_max_depth(1);
    assert!(is_invalid(&under(shallow, "01FF 1B 14 01")));
    for text in ["01FF 1B 0E 02", "01FF 1D 'h' 00 FF 14"] {
        let error = under(shallow, text);
        assert_eq!(exceeded(&error), Some(LimitField::Depth), "{text}");
    }
    let no_depth = under(Limits::new().with_max_depth(0), "FF");
    assert_eq!(exceeded(&no_depth), Some(LimitField::Depth));
    let narrow = Limits::new().with_max_integer_bits(4);
    let error = under(narrow, "01FF 1B 00 10FF FF");
    assert_eq!(exceeded(&error), Some(LimitField::IntegerBits));
    let short = Limits::new().with_max_input_bytes(2);
    let error = under(short, "01FF 1B 03 '1xy'");
    assert_eq!(exceeded(&error), Some(LimitField::InputBytes));
    // A number of parts is compared with the nodes that are left, which are 5
    // after the program, its block and the statement.
    let few = Limits::new().with_max_nodes(8);
    let error = under(few, "01FF 1B 10 06FF");
    assert_eq!(exceeded(&error), Some(LimitField::Nodes));
    assert!(is_invalid(&under(few, "01FF 1B 10 05FF")));
}

// A number of parts allocates nothing by itself.
#[test]
fn a_large_number_of_parts_is_not_allocated() {
    let limits = Limits::new()
        .with_max_nodes(u64::MAX)
        .with_max_storage_bytes(u64::MAX);
    for code in [
        "10",
        "11",
        "08 'c'",
        "21 'h'",
        "06",
        "12",
        "13",
        "22 'col-len'",
    ] {
        let text = format!("01FF 1B {code} FEFEFEFEFEFEFE0FFF");
        let c = &mut Context::new(limits, CancelFlag::new());
        assert!(is_invalid(&read_as_program(&bytes(&text), c).unwrap_err()));
    }
}

// ---------------------------------------------------------------------------
// Values

fn wrapped(inner: &Value) -> Value {
    function("fn f() = 1", &[("c", inner)])
}

// The captures stand behind the body, each with its name, in the order of the
// names.
#[test]
fn a_function_is_written_with_its_captures() {
    let one = decode_value(&bytes("01 17 00 01FF 01FF"), &mut wide()).unwrap();
    let value = function("fn f(x) = a*x", &[("b", &wrapped(&one)), ("a", &one)]);
    let inner = "4A 'f' 00 FF 00 01FF 01FF 01FF 'c' 17 00 01FF 01FF";
    let text = format!(
        "01 4A 'f' 00 01FF 'x' 07 02FF 00 03 'a' 03 'x' \
         02FF 'a' 17 00 01FF 01FF 'b' {inner}"
    );
    let found = encode_value(&value, &mut wide()).unwrap();
    assert_eq!(found, bytes(&text));
    let copy = decode_value(&found, &mut wide()).unwrap();
    assert!(copy.stored_eq(&value, &mut wide()).unwrap());
    assert_eq!(copy.storage(), value.storage());
    let names: Vec<_> = copy.as_user_function().unwrap().captures().collect();
    assert_eq!(names[0].0, "a");
    assert_eq!(names[1].1.kind_name(), "user-function");
}

#[test]
fn captures_out_of_order_and_bytes_behind_a_value_are_rejected() {
    let head = "01 4A 'f' 00 FF 00 01FF 01FF";
    for rest in [
        "",
        "01FF",
        "01FF 'a'",
        "01FF 'a' 4D",
        "01FF '1' 23 11",
        "02FF 'b' 23 11 'a' 23 11",
        "02FF 'a' 23 11 'a' 23 11",
        "FF 00",
    ] {
        let found = decode_value(&bytes(&format!("{head} {rest}")), &mut wide());
        assert!(is_invalid(&found.unwrap_err()), "{rest}");
    }
    let reserved = decode_value(&bytes(&format!("{head} 01FF 'a' C0")), &mut wide());
    let reserved = reserved.unwrap_err().kind();
    assert_eq!(reserved, ErrorKind::Fault(FaultKind::Unsupported));
    for name in ["pi", "sin", "f", "if"] {
        let text = format!("{head} 01FF '{name}' 23 11");
        assert!(decode_value(&bytes(&text), &mut wide()).is_ok(), "{name}");
    }
}

// A name that no function can have is reported last, after every limit that the
// input reaches, wherever the function stands.
#[test]
fn a_condition_that_is_checked_last_comes_after_the_limits() {
    let value = "4A 'sin' 00 FF 00 01FF 01FF FF";
    let program = "4B 01FF 1C 'pi' 00 01FF 01FF";
    for inner in [value, program] {
        for text in [
            format!("01 {inner}"),
            format!("01 45 02FF {inner} 44 03FF 616263"),
            format!("01 4A 'f' 00 FF 00 01FF 01FF 02FF 'a' {inner} 'b' 44 03FF 616263"),
            format!("01 49 01FF 07 {inner}"),
        ] {
            let found = decode_value(&bytes(&text), &mut wide()).unwrap_err();
            assert!(is_invalid(&found), "{text}");
        }
        let behind = bytes(&format!("01 45 02FF {inner} 44 03FF 616263"));
        let limits = Limits::new().with_max_input_bytes(behind.len() as u64);
        let narrow = limits.with_max_storage_bytes(32);
        let c = &mut Context::new(narrow, CancelFlag::new());
        let found = decode_value(&behind, c).unwrap_err();
        assert_eq!(exceeded(&found), Some(LimitField::StorageBytes), "{inner}");
    }
}

// A function and a program are values like any other inside a container, an iterator
// and a function that has captured them.
#[test]
fn every_container_holds_a_function_and_a_program() {
    let captured = int(3);
    let bound = function("fn f(x) = a*x + 1", &[("a", &captured)]);
    let every = function("fn all(x) := { true }", &[]);
    for inner in [bound, program_value("{ let t = 1; [t, t + 1] }")] {
        let own = encode_value(&inner, &mut wide()).unwrap();
        for outer in [
            list(std::slice::from_ref(&inner)),
            tuple(&[inner.clone(), inner.clone()]),
            record(&[("r", inner.clone())]),
            map(&[(MapKey::Bool(true), inner.clone())]),
            wrapped(&inner),
            valued(repeat(&inner)),
            valued(mapped(&repeat(&inner), &every)),
            list(&[record(&[(
                "r",
                map(&[(MapKey::Bool(false), inner.clone())]),
            )])]),
        ] {
            let written = encode_value(&outer, &mut wide()).unwrap();
            // The bytes of the value without the version in front of them.
            let inside = written.windows(own.len() - 1).any(|part| *part == own[1..]);
            assert!(inside, "{outer:?}");
            let copy = decode_value(&written, &mut wide()).unwrap();
            assert!(copy.stored_eq(&outer, &mut wide()).unwrap(), "{outer:?}");
            assert_eq!(copy.storage(), outer.storage(), "{outer:?}");
            assert_eq!(encode_value(&copy, &mut wide()).unwrap(), written);
        }
    }
}

// The levels of a function add to those of its captured values, and those of a
// container or an iterator around it to both. The body can be deeper than what is
// captured.
#[test]
fn the_depth_goes_through_functions_and_containers() {
    let list = |value: &Value| {
        let list = List::from_values(std::slice::from_ref(value), &mut wide()).unwrap();
        Value::from_list(list, &mut wide()).unwrap()
    };
    let repeat = |value: &Value| IteratorValue::repeat(value, &mut wide()).unwrap();
    let zip = |left: &IteratorValue, right: &IteratorValue| {
        let zip = left.zip(right, &mut wide()).unwrap();
        Value::from_iterator(zip, &mut wide()).unwrap()
    };
    let program = program_value("{ [x + 1] }");
    let text = Text::new("t", &mut wide()).unwrap();
    let text = repeat(&Value::from_text(text, &mut wide()).unwrap());
    let flat = function("fn h() = 1", &[]);
    let deep = function("fn h() = -(-(-x))", &[("a", &flat)]);
    let c = &mut wide();
    let term = Value::from_term(parse("(x + 1)^2*y", c).unwrap(), c).unwrap();
    for (value, depth) in [
        (wrapped(&term), 5),
        (list(&wrapped(&list(&term))), 7),
        (program.clone(), 4),
        (list(&program), 5),
        (wrapped(&program), 5),
        (wrapped(&list(&wrapped(&program))), 7),
        (wrapped(&list(&list(&wrapped(&program)))), 8),
        (function("fn f() = -(-(-x))", &[("a", &list(&program))]), 6),
        (function("fn f() = -(-(-(-(-x))))", &[("a", &program)]), 7),
        (zip(&repeat(&flat), &text), 4),
        (zip(&text, &repeat(&deep)), 7),
        (zip(&text, &repeat(&wrapped(&term))), 7),
        (list(&zip(&repeat(&list(&deep)), &text)), 9),
    ] {
        let bytes = encode_value(&value, &mut wide()).unwrap();
        let under = |depth| {
            let limits = Limits::new().with_max_depth(depth);
            let c = &mut Context::new(limits, CancelFlag::new());
            let written = encode_value(&value, c).map(|found| assert_eq!(found, bytes));
            (written, decode_value(&bytes, c).map(|_| ()))
        };
        let (written, read) = under(depth);
        assert!(written.is_ok() && read.is_ok(), "{value:?}");
        let (written, read) = under(depth - 1);
        for found in [written, read] {
            let found = exceeded(&found.unwrap_err());
            assert_eq!(found, Some(LimitField::Depth), "{value:?}");
        }
    }
}

#[test]
fn a_chain_of_100000_functions_is_written_and_read_on_a_2_mib_stack() {
    let thread = std::thread::Builder::new().stack_size(2 * 1024 * 1024);
    let test = || {
        let mut value = program_value("{ 1 }");
        for _ in 0..100_000 {
            value = wrapped(&value);
        }
        let bytes = encode_value(&value, &mut wide()).unwrap();
        let copy = decode_value(&bytes, &mut wide()).unwrap();
        assert!(copy.stored_eq(&value, &mut wide()).unwrap());
        // An input that ends inside the chain leaves the open functions.
        let half = &bytes[..bytes.len() / 2];
        assert!(is_invalid(&decode_value(half, &mut wide()).unwrap_err()));
    };
    thread.spawn(test).unwrap().join().unwrap();
}

// ---------------------------------------------------------------------------
// Round trips

#[test]
fn a_deep_unit_is_written_and_read_on_a_2_mib_stack() {
    let thread = std::thread::Builder::new().stack_size(2 * 1024 * 1024);
    let test = || {
        const COUNT: usize = 20_000;
        let source = format!("fn h(x) = {}x{}", "-(1 + ".repeat(COUNT), ")".repeat(COUNT));
        let unit = definition(&source);
        let bytes = encoded_function(&unit);
        assert!(read_as_function(&bytes, &mut wide()).unwrap().0 == unit);
    };
    thread.spawn(test).unwrap().join().unwrap();
}

#[test]
fn seeded_2000_written_units_read_back_from_their_bytes() {
    for (source, other) in written_sources(0x5EED_0000_0306_0102, 1_000) {
        let unit = program(&source);
        let bytes = encoded_program(&unit);
        let (read, is_accepted, cost) = read_as_program(&bytes, &mut wide()).unwrap();
        assert!(is_accepted, "{source:?}");
        assert_eq!(read, unit, "{source:?}");
        assert_eq!(encoded_program(&read), bytes, "{source:?}");
        let value = Value::from_program(unit, &mut wide()).unwrap();
        assert_eq!(cost, value.storage(), "{source:?}");

        let unit = definition(&other);
        let bytes = encoded_function(&unit);
        let (read, is_accepted, _) = read_as_function(&bytes, &mut wide()).unwrap();
        assert!(is_accepted, "{other:?}");
        assert_eq!(read, unit, "{other:?}");
        assert_eq!(encoded_function(&read), bytes, "{other:?}");
    }
}
