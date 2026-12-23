//! Property tests of `parse_literal` from fixed seeds.
//!
//! - `random_texts_give_a_value_or_an_error_in_the_text` reads 10,000 random
//!   concatenations of characters and tokens of the literals.
//! - `random_literals_are_read_and_their_edits_never_panic` writes 2,000 random
//!   literals, in the brackets, in the constructors and with one edit. Both
//!   ways of writing give the value that the public constructors make, and the
//!   test states in how many of the literals each of the 18 productions occurs.
//! - `displays_read_back_as_the_same_values` reads the constructor form of 200
//!   random containers, which the test writes itself.
//!
//! Every reading checks that an error is of a kind that the contract lists and
//! has a span on character boundaries, and that the request retains afterwards
//! what it retained before.

#![allow(
    clippy::expect_used,
    clippy::unwrap_used,
    clippy::panic,
    reason = "the tests unwrap expected values and panic with the case that failed"
)]

#[allow(dead_code, reason = "the module also serves tests that draw integers")]
mod support;

use kalyx::context::{CancelFlag, Storage, StorageCost};
use kalyx::number::Integer;
use kalyx::syntax::parse_literal;
use kalyx::value::{List, Map, MapKey, Record, Text, Tuple, Value, truth_from_bool};
use kalyx::{Context, Error, ErrorKind, FaultKind, Limits, parse};
use support::{Sequence, case};

/// The temporary that a request holds while it reads a literal.
const HELD: Storage = Storage::new(2, 16);

fn context() -> Context {
    Context::new(Limits::new().with_max_work(1 << 24), CancelFlag::new())
}

/// Reads `source` and checks what holds for every result.
fn read(source: &str) -> Result<Value, Error> {
    let context = &mut context();
    let held = context.reserve(HELD).unwrap();
    let result = parse_literal(source, context);
    assert_eq!(context.retained(), HELD);
    context.release(held);
    if let Err(error) = &result {
        let span = error.span().expect("an error of a literal has a span");
        assert!(
            source.get(span.start()..span.end()).is_some(),
            "{error:?} is not on character boundaries"
        );
        assert!(
            matches!(
                error.kind(),
                ErrorKind::ResourceLimit
                    | ErrorKind::Fault(
                        FaultKind::Syntax
                            | FaultKind::Unsupported
                            | FaultKind::InvalidBinding
                            | FaultKind::OutsideDomain
                            | FaultKind::UnknownSymbol
                            | FaultKind::NonIntegerExponent
                            | FaultKind::DivisionByZero
                    )
            ),
            "{error:?}"
        );
    }
    result
}

fn same(left: &Value, right: &Value) -> bool {
    left.storage() == right.storage() && left.stored_eq(right, &mut context()).unwrap()
}

// ---------------------------------------------------------------------------
// Random literals

/// The productions of the literals, each with the number of the 2,000 random
/// literals that use it. A literal uses the production of an operator when it
/// has the operator, and `lit_primary` when it has a group in parentheses; the
/// derivations that only pass through them do not count.
const PRODUCTIONS: [(&str, u32); 18] = [
    ("literal_input", 2_000),
    ("lit_expr", 367),
    ("lit_term", 569),
    ("lit_unary", 385),
    ("lit_power", 384),
    ("lit_primary", 827),
    ("lit_call", 371),
    ("truth_lit", 797),
    ("integer_lit", 313),
    ("string_lit", 804),
    ("list_lit", 509),
    ("tuple_lit", 481),
    ("record_lit", 524),
    ("record_entry", 435),
    ("record_key", 435),
    ("map_lit", 497),
    ("map_entry", 404),
    ("map_key", 404),
];

/// The productions that a literal uses.
type Used = [bool; PRODUCTIONS.len()];

fn mark(used: &mut Used, production: &str) {
    let index = PRODUCTIONS.iter().position(|(name, _)| *name == production);
    used[index.unwrap()] = true;
}

/// A random literal: its text in brackets and in constructors, and the value
/// that the public constructors make of its parts.
struct Written {
    brackets: String,
    constructors: String,
    value: Value,
}

fn space(sequence: &mut Sequence) -> &'static str {
    sequence.pick(&["", "", "", " ", "\n", "\t "])
}

/// An expression over numbers and names, which has a value.
fn expression(sequence: &mut Sequence, used: &mut Used, depth: u32) -> String {
    if depth == 0 || sequence.index(3) == 0 {
        let leaves = [
            "0", "1", "2", "12", "1.5", "x", "y", "pi", "unknown", "list", "map",
        ];
        return (*sequence.pick(&leaves)).to_owned();
    }
    let inner = expression(sequence, used, depth - 1);
    match sequence.index(7) {
        0 => {
            mark(used, "lit_expr");
            let operator = sequence.pick(&["+", " - ", " +"]);
            format!("{inner}{operator}{}", expression(sequence, used, depth - 1))
        }
        1 => {
            mark(used, "lit_term");
            mark(used, "lit_primary");
            format!("({inner})*{}", sequence.pick(&["x", "3", "z "]))
        }
        2 => {
            mark(used, "lit_term");
            mark(used, "lit_primary");
            format!("({inner}) / {}", sequence.pick(&["4", "y", "2"]))
        }
        3 => {
            mark(used, "lit_unary");
            mark(used, "lit_primary");
            format!("-({inner})")
        }
        4 => {
            mark(used, "lit_power");
            mark(used, "lit_primary");
            format!("({inner})^{}", sequence.pick(&["2", "1", "3"]))
        }
        5 => {
            mark(used, "lit_primary");
            format!("({inner} )")
        }
        _ => {
            mark(used, "lit_call");
            format!("{}({inner})", sequence.pick(&["sin", "exp ", "cos"]))
        }
    }
}

/// A random string and a literal of it, in which some characters are escapes.
fn quoted(sequence: &mut Sequence, used: &mut Used) -> (String, String) {
    mark(used, "string_lit");
    let characters = [
        'a', 'b', ' ', '"', '\\', '\n', '\u{7f}', 'é', '中', '😀', ']', ';', ':', '1',
    ];
    let (mut text, mut source) = (String::new(), String::from("\""));
    for _ in 0..sequence.index(6) {
        let character = *sequence.pick(&characters);
        text.push(character);
        match character {
            '"' => source.push_str("\\\""),
            '\\' => source.push_str("\\\\"),
            '\n' if sequence.index(2) == 0 => source.push_str("\\n"),
            _ if character.is_control() || sequence.index(4) == 0 => {
                source.push_str(&format!("\\u{{{:x}}}", u32::from(character)));
            }
            _ => source.push(character),
        }
    }
    source.push('"');
    (text, source)
}

/// The name of a record entry; the names of one record are distinct.
fn name(sequence: &mut Sequence, position: usize) -> String {
    let start = sequence.pick(&["a", "_", "field", "pi", "list", "T"]);
    format!("{start}{position}")
}

/// A key of a map and its text; the keys of one map are distinct.
fn key(sequence: &mut Sequence, used: &mut Used, position: usize) -> (MapKey, String) {
    mark(used, "map_key");
    match sequence.index(3) {
        0 if position < 2 => {
            mark(used, "truth_lit");
            let value = position == 0;
            (MapKey::Bool(value), value.to_string())
        }
        1 => {
            mark(used, "string_lit");
            let text = format!("{}{position}", sequence.pick(&["é", "", "k "]));
            let source = format!("\"{text}\"");
            (MapKey::Text(text), source)
        }
        _ => {
            mark(used, "integer_lit");
            let negative = sequence.index(2) == 0;
            let digits = i64::try_from(position).unwrap() + 1;
            let (value, sign) = if negative {
                (-digits, "- ")
            } else {
                (digits, "0")
            };
            let key = MapKey::Integer(Integer::from(value));
            (key, format!("{sign}{digits}"))
        }
    }
}

/// `items` in the brackets `open` and `close`, separated by commas.
fn joined(sequence: &mut Sequence, open: &str, items: &[String], close: &str) -> String {
    let mut text = String::from(open);
    for (index, item) in items.iter().enumerate() {
        if index > 0 {
            text.push(',');
        }
        text.push_str(space(sequence));
        text.push_str(item);
        text.push_str(space(sequence));
    }
    text.push_str(close);
    text
}

/// A random literal with containers of at most `depth` levels.
fn literal(sequence: &mut Sequence, used: &mut Used, depth: u32) -> Written {
    let leaf = |text: String, value: Value| Written {
        brackets: text.clone(),
        constructors: text,
        value,
    };
    let context = &mut context();
    let choice = if depth == 0 { 0 } else { sequence.index(8) };
    match choice {
        0..=3 => match sequence.index(4) {
            0 => {
                mark(used, "truth_lit");
                let value = sequence.index(2) == 0;
                let truth = Value::from_truth(truth_from_bool(value), context).unwrap();
                leaf(value.to_string(), truth)
            }
            1 => {
                let (text, source) = quoted(sequence, used);
                let text = Text::new(&text, context).unwrap();
                leaf(source, Value::from_text(text, context).unwrap())
            }
            _ => {
                let source = expression(sequence, used, 3);
                let term = parse(&source, context).unwrap();
                leaf(source, Value::from_term(term, context).unwrap())
            }
        },
        4 | 5 => {
            let elements = elements(sequence, used, depth);
            let (values, brackets, constructors) = parts(&elements);
            if choice == 4 {
                mark(used, "list_lit");
                let list = List::from_values(&values, context).unwrap();
                return Written {
                    brackets: joined(sequence, "[", &brackets, "]"),
                    constructors: joined(sequence, "list(", &constructors, ")"),
                    value: Value::from_list(list, context).unwrap(),
                };
            }
            mark(used, "tuple_lit");
            let tuple = Tuple::from_values(&values, context).unwrap();
            let close = if values.len() == 1 { ",)" } else { ")" };
            Written {
                brackets: joined(sequence, "(", &brackets, close),
                constructors: joined(sequence, "tuple (", &constructors, ")"),
                value: Value::from_tuple(tuple, context).unwrap(),
            }
        }
        6 => {
            mark(used, "record_lit");
            let mut elements = elements(sequence, used, depth);
            let mut entries = Vec::new();
            for (position, element) in elements.iter_mut().enumerate() {
                mark(used, "record_entry");
                mark(used, "record_key");
                let name = name(sequence, position);
                prefix(element, &name);
                entries.push((name, element.value.clone()));
            }
            let (_, brackets, constructors) = parts(&elements);
            let record = Record::from_entries(&entries, context).unwrap();
            // Only the constructor writes a record without entries.
            let open = if entries.is_empty() { "record(" } else { "{" };
            let close = if entries.is_empty() { ")" } else { "}" };
            Written {
                brackets: joined(sequence, open, &brackets, close),
                constructors: joined(sequence, "record(", &constructors, ")"),
                value: Value::from_record(record, context).unwrap(),
            }
        }
        _ => {
            mark(used, "map_lit");
            let mut elements = elements(sequence, used, depth);
            let mut entries = Vec::new();
            for (position, element) in elements.iter_mut().enumerate() {
                mark(used, "map_entry");
                let (key, text) = key(sequence, used, position);
                prefix(element, &text);
                entries.push((key, element.value.clone()));
            }
            let (_, brackets, constructors) = parts(&elements);
            let map = Map::from_entries(&entries, context).unwrap();
            Written {
                brackets: joined(sequence, "{", &brackets, "}"),
                constructors: joined(sequence, "map(", &constructors, ")"),
                value: Value::from_map(map, context).unwrap(),
            }
        }
    }
}

fn elements(sequence: &mut Sequence, used: &mut Used, depth: u32) -> Vec<Written> {
    (0..sequence.index(5))
        .map(|_| literal(sequence, used, depth - 1))
        .collect()
}

/// The values, the texts in brackets and the texts in constructors.
fn parts(elements: &[Written]) -> (Vec<Value>, Vec<String>, Vec<String>) {
    (
        elements.iter().map(|item| item.value.clone()).collect(),
        elements.iter().map(|item| item.brackets.clone()).collect(),
        elements
            .iter()
            .map(|item| item.constructors.clone())
            .collect(),
    )
}

/// Writes the key `key` before both texts of `element`.
fn prefix(element: &mut Written, key: &str) {
    element.brackets.insert_str(0, &format!("{key}: "));
    element.constructors.insert_str(0, &format!("{key} :"));
}

// ---------------------------------------------------------------------------
// Random texts

/// Characters and tokens of the literals, and some that no literal has.
const PIECES: [&str; 52] = [
    "[",
    "]",
    "{",
    "}",
    "(",
    ")",
    "[",
    "]",
    "{",
    "}",
    "(",
    ")",
    "\"",
    "\"",
    "\\",
    ":",
    ",",
    ",",
    ";",
    ":=",
    "list(",
    "tuple(",
    "record(",
    "map(",
    "list",
    "map",
    "true",
    "false",
    "unknown",
    "undefined",
    "pi",
    "x",
    "a: ",
    "1",
    "20",
    "1.5",
    "0",
    " ",
    "\n",
    "+",
    "-",
    "*",
    "/",
    "^",
    "==",
    "<",
    "!",
    "sin(",
    "\\u{e9}",
    "é",
    "😀",
    "\u{1}",
];

fn soup(sequence: &mut Sequence) -> String {
    (0..sequence.index(24))
        .map(|_| *sequence.pick(&PIECES))
        .collect()
}

/// `source` with one character removed, one piece inserted or one character
/// replaced by a piece.
fn edited(sequence: &mut Sequence, source: &str) -> String {
    let characters: Vec<char> = source.chars().collect();
    let position = sequence.index(characters.len());
    let edit = sequence.index(3);
    let mut text: String = characters[..position].iter().collect();
    if edit > 0 {
        text.push_str(sequence.pick(&PIECES));
    }
    let rest = if edit == 1 { position } else { position + 1 };
    text.extend(&characters[rest..]);
    text
}

// ---------------------------------------------------------------------------
// The properties

#[test]
fn random_texts_give_a_value_or_an_error_in_the_text() {
    let mut sequence = Sequence::new(0x11FE_4A15);
    // The texts that are literals, and those of them that are no terms.
    let (mut values, mut containers) = (0, 0);
    for index in 0..10_000 {
        let source = soup(&mut sequence);
        case(format!("{index}: {source:?}"), || {
            if let Ok(value) = read(&source) {
                values += 1;
                containers += u32::from(value.as_term().is_none());
            }
        });
    }
    assert_eq!((values, containers), (129, 34));
}

#[test]
fn random_literals_are_read_and_their_edits_never_panic() {
    let mut sequence = Sequence::new(0x2FE4_4A15);
    let mut counts = [0_u32; PRODUCTIONS.len()];
    let mut refused = 0;
    for index in 0..2_000 {
        let mut used = [false; PRODUCTIONS.len()];
        mark(&mut used, "literal_input");
        let written = literal(&mut sequence, &mut used, 3);
        case(format!("{index}: {}", written.brackets), || {
            for source in [&written.brackets, &written.constructors] {
                let value = read(source).unwrap_or_else(|error| panic!("{source}: {error}"));
                assert!(same(&value, &written.value), "{source}");
            }
        });
        for (count, used) in counts.iter_mut().zip(used) {
            *count += u32::from(used);
        }
        let source = edited(&mut sequence, &written.brackets);
        case(format!("{index}: {source}"), || {
            refused += u32::from(read(&source).is_err());
        });
    }
    for ((production, expected), count) in PRODUCTIONS.into_iter().zip(counts) {
        assert_eq!(count, expected, "{production}");
        assert!(count >= 300, "{production}");
    }
    assert_eq!(refused, 1_382);
}

#[test]
fn displays_read_back_as_the_same_values() {
    let mut sequence = Sequence::new(0x5EED_C011);
    let mut containers = 0;
    while containers < 200 {
        let written = literal(&mut sequence, &mut [false; PRODUCTIONS.len()], 3);
        if written.value.as_term().is_some() || written.value.as_truth().is_some() {
            continue;
        }
        containers += 1;
        case(format!("{containers}: {}", written.constructors), || {
            let value = read(&written.constructors).unwrap();
            assert!(same(&value, &written.value));
        });
    }
}
