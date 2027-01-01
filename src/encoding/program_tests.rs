//! Unit tests of the syntax of functions and programs on the wire: the bytes of
//! every shape, what is rejected and where, the limits, deep nesting and random
//! units.

use super::containers::Input;
use super::pieces::write_pieces;
use super::programs::{
    SyntaxRead, is_accepted_head, list_head, list_syntax, read_body, read_head, read_program,
};
use super::reader::Reader;
use super::writer::Writer;
use crate::context::{CancelFlag, Storage, StorageCost};
use crate::program::function_tests::{definition, program, wide, written_sources};
use crate::program::{CompiledFunction, CompiledProgram};
use crate::value::Value;
use crate::{Context, Error, ErrorKind, FaultKind, LimitField, LimitId, Limits, Result};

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

#[test]
fn every_shape_has_its_bytes_and_reads_back() {
    let mut codes = [false; 0x23];
    for (source, expected) in SHAPES {
        let unit = program(&format!("{{ {source} }}"));
        let expected = bytes(&format!("01FF {expected}"));
        assert_eq!(encoded_program(&unit), expected, "{source}");
        let (read, is_accepted, _) = read_as_program(&expected, &mut wide()).unwrap();
        assert!(is_accepted, "{source}");
        assert_eq!(read, unit, "{source}");
        for code in &expected {
            if let Some(code) = codes.get_mut(usize::from(*code)) {
                *code = true;
            }
        }
    }
    assert!(codes.iter().all(|found| *found), "{codes:?}");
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
