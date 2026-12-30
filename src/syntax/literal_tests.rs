//! Unit tests of the literals of `literal_input`: the trees and the errors of
//! the examples of the contract, the tokens and the strings, the keys, the
//! levels, the nodes and the charges, and the terms that the builder makes of
//! the elements.

use std::collections::BTreeMap;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use super::build::{SyntaxElement, SyntaxTerms, build};
use super::lexer::{LexMode, SyntaxTokenKind, next_token};
use super::parser::{
    read, read_binding, read_condition, read_field_element, read_literal, read_number_field,
    read_real_set, read_scope,
};
use super::tests::{check_postorder, context, tokens};
use super::tree::{
    SyntaxEntry, SyntaxLiteral, SyntaxNode, SyntaxOperator, SyntaxShape, SyntaxTree, text_at,
};
use super::{UserCallTable, parse_literal, read_literal_tree};
use crate::context::{CancelFlag, CancelProbe, MonotonicClock};
use crate::test_support::Sequence;
use crate::value::{MapKey, Value};
use crate::{Context, Error, ErrorKind, FaultKind, LimitAmount, LimitField, LimitId, Limits, Span};

// ---------------------------------------------------------------------------
// Helpers

fn literal(source: &str) -> SyntaxTree {
    match read_literal(source, &mut context()) {
        Ok(tree) => tree,
        Err(error) => panic!("{source}: {error}"),
    }
}

/// The kind and the span of the error that reading `source` ends with.
fn failure(source: &str) -> (ErrorKind, usize, usize) {
    match read_literal(source, &mut context()) {
        Ok(tree) => panic!("{source}: {}", shown(source, &tree)),
        Err(error) => place(&error),
    }
}

pub(super) fn place(error: &Error) -> (ErrorKind, usize, usize) {
    let span = error.span().unwrap();
    (error.kind(), span.start(), span.end())
}

/// The syntax error from byte `start` to byte `end`.
fn syntax(start: usize, end: usize) -> (ErrorKind, usize, usize) {
    (ErrorKind::Fault(FaultKind::Syntax), start, end)
}

/// What ends a reading: a fault, or the limit that the input exceeds.
#[derive(Debug, PartialEq, Eq)]
enum Stop {
    Fault(FaultKind),
    Limit(LimitField),
}

/// What ends the reading of `source` under `limits`, its span, and the work
/// charged before it.
fn stop(source: &str, limits: Limits) -> (Stop, usize, usize, u64) {
    let c = &mut Context::new(limits, CancelFlag::new());
    let error = read_literal(source, c).unwrap_err();
    let (kind, start, end) = place(&error);
    let stop = match (kind, error.exceeded().map(|exceeded| exceeded.id())) {
        (ErrorKind::Fault(kind), None) => Stop::Fault(kind),
        (ErrorKind::ResourceLimit, Some(LimitId::Field(field))) => Stop::Limit(*field),
        _ => panic!("{source}: {error}"),
    };
    (stop, start, end, c.work_used())
}

/// The tree of `source` as text: the kind, the value and the range of every
/// node, with the nodes that it holds between brackets.
fn shown(source: &str, tree: &SyntaxTree) -> String {
    node_text(source, &tree.nodes, tree.nodes.len() - 1)
}

pub(super) fn node_text(source: &str, nodes: &[SyntaxNode], index: usize) -> String {
    let node = &nodes[index];
    let range = format!("{}..{}", node.range.start, node.range.end);
    let list = |indices: &[usize]| {
        let texts: Vec<String> = indices
            .iter()
            .map(|index| node_text(source, nodes, *index))
            .collect();
        format!("{range} [{}]", texts.join(", "))
    };
    let chain = |operands: &[super::tree::SyntaxOperand]| {
        let texts: Vec<String> = operands
            .iter()
            .map(|operand| {
                let sign = match operand.operator {
                    SyntaxOperator::Leading => "",
                    SyntaxOperator::Add => "+ ",
                    SyntaxOperator::Subtract => "- ",
                    SyntaxOperator::Multiply => "* ",
                    SyntaxOperator::Divide => "/ ",
                };
                format!("{sign}{}", node_text(source, nodes, operand.node))
            })
            .collect();
        format!("{range} [{}]", texts.join(", "))
    };
    let entries = |entries: &[SyntaxEntry], key: fn(&MapKey) -> String| {
        let texts: Vec<String> = entries
            .iter()
            .map(|entry| {
                format!(
                    "{{{}..{} {} {}..{}: {}}}",
                    entry.range.start,
                    entry.range.end,
                    key(&entry.key),
                    entry.key_range.start,
                    entry.key_range.end,
                    node_text(source, nodes, entry.value)
                )
            })
            .collect();
        format!("{range} [{}]", texts.join(", "))
    };
    match &node.shape {
        SyntaxShape::Number(value) => format!("number {value} {range}"),
        SyntaxShape::Constant => format!("constant {} {range}", text_of(source, node)),
        SyntaxShape::Undefined => format!("undefined {range}"),
        SyntaxShape::Symbol => format!("symbol {} {range}", text_of(source, node)),
        SyntaxShape::Negate(operand) => format!("negate {}", list(&[*operand])),
        SyntaxShape::Reciprocal(operand) => format!("reciprocal {}", list(&[*operand])),
        SyntaxShape::Power { base, exponent, .. } => {
            format!("power {}", list(&[*base, *exponent]))
        }
        SyntaxShape::Sum(operands) => format!("sum {}", chain(operands)),
        SyntaxShape::Product(operands) => format!("product {}", chain(operands)),
        SyntaxShape::UserCall { head, arguments } => {
            format!(
                "user {} {}",
                text_at(source, *head).unwrap(),
                list(arguments)
            )
        }
        SyntaxShape::Call { head, arguments } => {
            format!(
                "call {} {}",
                text_at(source, *head).unwrap(),
                list(arguments)
            )
        }
        SyntaxShape::Piecewise {
            condition,
            then_branch,
            else_branch,
        } => format!(
            "piecewise {}",
            list(&[*condition, *then_branch, *else_branch])
        ),
        SyntaxShape::Derivative { expr, order, .. } => {
            format!("derivative {}", list(&[*expr, *order]))
        }
        SyntaxShape::Substitute { target, bindings } => {
            let mut held = vec![*target];
            held.extend(bindings.iter().map(|binding| binding.value));
            format!("substitute {}", list(&held))
        }
        SyntaxShape::RealRoot { polynomial, index } => {
            format!("root {}", list(&[*polynomial, *index]))
        }
        SyntaxShape::ComplexRoot { polynomial, index } => {
            format!("croot {}", list(&[*polynomial, *index]))
        }
        SyntaxShape::Truth(value) => format!("condition {value} {range}"),
        SyntaxShape::Comparison { left, right, .. } => {
            format!("comparison {}", list(&[*left, *right]))
        }
        SyntaxShape::Predicate { operand, .. } => format!("predicate {}", list(&[*operand])),
        SyntaxShape::Defined(operand) => format!("defined {}", list(&[*operand])),
        SyntaxShape::Not(operand) => format!("not {}", list(&[*operand])),
        SyntaxShape::And(operands) => format!("and {}", list(operands)),
        SyntaxShape::Or(operands) => format!("or {}", list(operands)),
        SyntaxShape::Literal(SyntaxLiteral::Truth(value)) => format!("truth {value} {range}"),
        SyntaxShape::Literal(SyntaxLiteral::Text(text)) => format!("text {text:?} {range}"),
        SyntaxShape::Literal(SyntaxLiteral::List(elements)) => format!("list {}", list(elements)),
        SyntaxShape::Literal(SyntaxLiteral::Tuple(elements)) => format!("tuple {}", list(elements)),
        SyntaxShape::Literal(SyntaxLiteral::Record(held)) => {
            format!("record {}", entries(held, record_key_text))
        }
        SyntaxShape::Literal(SyntaxLiteral::Map(held)) => {
            format!("map {}", entries(held, map_key_text))
        }
    }
}

fn text_of<'a>(source: &'a str, node: &SyntaxNode) -> &'a str {
    text_at(source, node.range).unwrap()
}

fn record_key_text(key: &MapKey) -> String {
    match key {
        MapKey::Text(name) => name.clone(),
        other => panic!("a record key: {other:?}"),
    }
}

fn map_key_text(key: &MapKey) -> String {
    match key {
        MapKey::Bool(value) => format!("truth {value}"),
        MapKey::Integer(value) => format!("integer {value}"),
        MapKey::Text(text) => format!("text {text:?}"),
    }
}

// ---------------------------------------------------------------------------
// The examples of the contract

/// The positive examples of the 18 productions of the literals, each with its
/// production and its tree. An example that is no whole input, such as an
/// entry, stands in the shortest literal that has it.
const TREES: [(&str, &str, &str); 43] = [
    (
        "literal_input",
        r#"[1, "ok", true]"#,
        r#"list 0..15 [number 1 1..2, text "ok" 4..8, truth true 10..14]"#,
    ),
    (
        "literal_input",
        r#"map("k": 2)"#,
        r#"map 0..11 [{4..10 text "k" 4..7: number 2 9..10}]"#,
    ),
    (
        "lit_expr",
        "1 + 2 - 3",
        "sum 0..9 [number 1 0..1, + number 2 4..5, - negate 0..9 [number 3 8..9]]",
    ),
    (
        "lit_expr",
        "x + 1",
        "sum 0..5 [symbol x 0..1, + number 1 4..5]",
    ),
    (
        "lit_term",
        "2 * 3 / 4",
        "product 0..9 [number 2 0..1, * number 3 4..5, / reciprocal 0..9 [number 4 8..9]]",
    ),
    (
        "lit_term",
        "x * y",
        "product 0..5 [symbol x 0..1, * symbol y 4..5]",
    ),
    ("lit_unary", "-x", "negate 0..2 [symbol x 1..2]"),
    (
        "lit_unary",
        "--2",
        "negate 0..3 [negate 1..3 [number 2 2..3]]",
    ),
    (
        "lit_power",
        "2^3^2",
        "power 0..5 [number 2 0..1, power 2..5 [number 3 2..3, number 2 4..5]]",
    ),
    (
        "lit_power",
        "x^-2",
        "power 0..4 [symbol x 0..1, negate 2..4 [number 2 3..4]]",
    ),
    (
        "lit_primary",
        "(1 + 2)",
        "sum 1..6 [number 1 1..2, + number 2 5..6]",
    ),
    ("lit_primary", r#""abc""#, r#"text "abc" 0..5"#),
    (
        "lit_primary",
        "[1, 2]",
        "list 0..6 [number 1 1..2, number 2 4..5]",
    ),
    ("lit_call", "sin(x)", "call sin 0..6 [symbol x 4..5]"),
    ("truth_lit", "true", "truth true 0..4"),
    ("truth_lit", "false", "truth false 0..5"),
    ("integer_lit", "0", "number 0 0..1"),
    ("integer_lit", "42", "number 42 0..2"),
    ("string_lit", r#""hello""#, r#"text "hello" 0..7"#),
    (
        "string_lit",
        r#""tab\there\u{1}\u{1f600}""#,
        r#"text "tab\there\u{1}😀" 0..25"#,
    ),
    ("list_lit", "[]", "list 0..2 []"),
    (
        "list_lit",
        "[1, 2, 3]",
        "list 0..9 [number 1 1..2, number 2 4..5, number 3 7..8]",
    ),
    (
        "list_lit",
        "list(1, [2, 3])",
        "list 0..15 [number 1 5..6, list 8..14 [number 2 9..10, number 3 12..13]]",
    ),
    ("tuple_lit", "()", "tuple 0..2 []"),
    ("tuple_lit", "(1,)", "tuple 0..4 [number 1 1..2]"),
    (
        "tuple_lit",
        "(1, 2)",
        "tuple 0..6 [number 1 1..2, number 2 4..5]",
    ),
    ("tuple_lit", "tuple(1)", "tuple 0..8 [number 1 6..7]"),
    (
        "record_lit",
        "{a: 1, b: 2}",
        "record 0..12 [{1..5 a 1..2: number 1 4..5}, {7..11 b 7..8: number 2 10..11}]",
    ),
    ("record_lit", "record()", "record 0..8 []"),
    (
        "record_lit",
        "record(true: 1)",
        "record 0..15 [{7..14 true 7..11: number 1 13..14}]",
    ),
    (
        "record_entry",
        "record(a: 1)",
        "record 0..12 [{7..11 a 7..8: number 1 10..11}]",
    ),
    (
        "record_entry",
        r#"record(name: "kalyx")"#,
        r#"record 0..21 [{7..20 name 7..11: text "kalyx" 13..20}]"#,
    ),
    (
        "record_key",
        "record(alpha: 1)",
        "record 0..16 [{7..15 alpha 7..12: number 1 14..15}]",
    ),
    (
        "record_key",
        "record(field_1: 1)",
        "record 0..18 [{7..17 field_1 7..14: number 1 16..17}]",
    ),
    ("map_lit", "{}", "map 0..2 []"),
    (
        "map_lit",
        r#"{true: 1, -2: "a", "k": 3}"#,
        r#"map 0..26 [{1..8 truth true 1..5: number 1 7..8}, {10..17 integer -2 10..12: text "a" 14..17}, {19..25 text "k" 19..22: number 3 24..25}]"#,
    ),
    ("map_lit", "map()", "map 0..5 []"),
    (
        "map_lit",
        "map(1: 2)",
        "map 0..9 [{4..8 integer 1 4..5: number 2 7..8}]",
    ),
    (
        "map_entry",
        r#"map("k": 1)"#,
        r#"map 0..11 [{4..10 text "k" 4..7: number 1 9..10}]"#,
    ),
    (
        "map_entry",
        "map(-1: true)",
        "map 0..13 [{4..12 integer -1 4..6: truth true 8..12}]",
    ),
    (
        "map_key",
        "map(true: 1)",
        "map 0..12 [{4..11 truth true 4..8: number 1 10..11}]",
    ),
    (
        "map_key",
        "map(-7: 1)",
        "map 0..10 [{4..9 integer -7 4..6: number 1 8..9}]",
    ),
    (
        "map_key",
        r#"map("key": 1)"#,
        r#"map 0..13 [{4..12 text "key" 4..9: number 1 11..12}]"#,
    ),
];

/// The negative examples of the same productions, each with the kind and the
/// span of its error. `f(1, 2)` is one of them here, since no literal names a
/// function of the user.
const ERRORS: [(&str, &str, FaultKind, usize, usize); 43] = {
    use FaultKind::{InvalidBinding, Syntax};
    [
        ("literal_input", "let x = 1", Syntax, 4, 5),
        ("literal_input", "[1, 2", Syntax, 5, 5),
        ("lit_expr", "+1", Syntax, 0, 1),
        ("lit_expr", "1 +", Syntax, 3, 3),
        ("lit_term", "2 *", Syntax, 3, 3),
        ("lit_term", "2 * / 3", Syntax, 4, 5),
        ("lit_unary", "-", Syntax, 1, 1),
        ("lit_unary", "-(1 + )", Syntax, 6, 7),
        ("lit_power", "2^", Syntax, 2, 2),
        ("lit_power", "2**3", Syntax, 2, 3),
        ("lit_primary", "r.field", Syntax, 1, 7),
        ("lit_primary", "1 2", Syntax, 2, 3),
        ("lit_call", "f(1, 2)", Syntax, 0, 1),
        ("lit_call", "sin()", Syntax, 0, 5),
        ("lit_call", "nope(1)", Syntax, 0, 4),
        ("truth_lit", "map(unknown: 1)", Syntax, 4, 11),
        ("truth_lit", "map(TRUE: 1)", Syntax, 4, 8),
        ("integer_lit", "map(1.5: 0)", Syntax, 4, 7),
        ("integer_lit", "map(1_000: 0)", Syntax, 5, 6),
        ("string_lit", r#""unterminated"#, Syntax, 0, 13),
        ("string_lit", r#""a\qb""#, Syntax, 2, 4),
        ("string_lit", r#""\u{d800}""#, Syntax, 1, 9),
        ("string_lit", r#""\0""#, Syntax, 1, 3),
        ("list_lit", "[1, 2; 3, 4]", Syntax, 5, 6),
        ("list_lit", "[1, 2,]", Syntax, 6, 7),
        ("list_lit", "list(1,)", Syntax, 7, 8),
        ("tuple_lit", "(1, 2,)", Syntax, 6, 7),
        ("tuple_lit", "tuple(1,)", Syntax, 8, 9),
        ("record_lit", "{a: 1, a: 2}", InvalidBinding, 7, 8),
        ("record_lit", r#"{a: 1, "b": 2}"#, Syntax, 7, 10),
        ("record_lit", "{a: 1,}", Syntax, 6, 7),
        ("record_entry", "record(a = 1)", Syntax, 9, 10),
        ("record_entry", "record(a:)", Syntax, 9, 10),
        ("record_key", "record(1a: 1)", Syntax, 7, 9),
        ("record_key", r#"record("a": 1)"#, Syntax, 7, 10),
        ("map_lit", "{0: 1, -0: 2}", InvalidBinding, 7, 9),
        ("map_lit", "map(unknown: 1)", Syntax, 4, 11),
        ("map_lit", "map(1: 2,)", Syntax, 9, 10),
        ("map_entry", r#"{"k" => 1}"#, Syntax, 5, 6),
        ("map_entry", r#"{"k":}"#, Syntax, 5, 6),
        ("map_key", "map(unknown: 1)", Syntax, 4, 11),
        ("map_key", "map(1.5: 1)", Syntax, 4, 7),
        ("map_key", "map(x: 1)", Syntax, 4, 5),
    ]
};

const PRODUCTIONS: [&str; 18] = [
    "literal_input",
    "lit_expr",
    "lit_term",
    "lit_unary",
    "lit_power",
    "lit_primary",
    "lit_call",
    "truth_lit",
    "integer_lit",
    "string_lit",
    "list_lit",
    "tuple_lit",
    "record_lit",
    "record_entry",
    "record_key",
    "map_lit",
    "map_entry",
    "map_key",
];

#[test]
fn the_positive_examples_of_the_contract_have_their_trees() {
    for (production, source, expected) in TREES {
        let tree = literal(source);
        assert_eq!(shown(source, &tree), expected, "{production}: {source}");
        check_postorder(source, &tree.nodes);
    }
}

#[test]
fn the_negative_examples_of_the_contract_fail_at_their_spans() {
    for (production, source, kind, start, end) in ERRORS {
        assert_eq!(
            failure(source),
            (ErrorKind::Fault(kind), start, end),
            "{production}: {source}"
        );
    }
}

#[test]
fn every_production_has_two_examples_of_each_sort() {
    for production in PRODUCTIONS {
        let trees = TREES.iter().filter(|case| case.0 == production).count();
        let errors = ERRORS.iter().filter(|case| case.0 == production).count();
        // The other positive example of a call names a function of the user.
        let least = if production == "lit_call" { 1 } else { 2 };
        assert!(trees >= least && errors >= 2, "{production}");
    }
}

// ---------------------------------------------------------------------------
// Tokens and strings

// The tokens of the literals are tokens of their mode alone: in the other
// modes each starts no token and charges nothing.
#[test]
fn the_extended_mode_adds_its_tokens_and_no_other_mode_has_them() {
    use SyntaxTokenKind::{
        Assign, CloseBrace, CloseBracket, Colon, Define, End, NotEqual, OpenBrace, OpenBracket,
        Semicolon, Text,
    };
    let source = "[ ]{};: := :=== !=\"a;b\"";
    let (read, work) = tokens(source, LexMode::Extended);
    assert_eq!(
        read,
        vec![
            (OpenBracket, 0, 1),
            (CloseBracket, 2, 3),
            (OpenBrace, 3, 4),
            (CloseBrace, 4, 5),
            (Semicolon, 5, 6),
            (Colon, 6, 7),
            (Define, 8, 10),
            (Define, 11, 13),
            (SyntaxTokenKind::Equal, 13, 15),
            (NotEqual, 16, 18),
            (Text, 18, 23),
            (End, 23, 23),
        ]
    );
    assert_eq!(work, source.len() as u64 + 1);
    assert_eq!(
        tokens(": =", LexMode::Extended).0,
        vec![(Colon, 0, 1), (Assign, 2, 3), (End, 3, 3)]
    );
    for (mode, sources) in [
        (
            LexMode::Core,
            &[" [", " ]", " {", " }", " ;", " \"a\"", " :="][..],
        ),
        (
            LexMode::Scope,
            &[" [", " ]", " {", " }", " ;", " \"a\""][..],
        ),
        (LexMode::Extended, &[" &", " !", " |", " @"][..]),
    ] {
        for source in sources {
            let c = &mut context();
            let error = next_token(source, &mut 0, mode, c).unwrap_err();
            assert_eq!(place(&error), syntax(1, 2), "{mode:?}: {source}");
            assert_eq!(c.work_used(), 0, "{mode:?}: {source}");
        }
    }
    // A scope still reads `:=` as a colon and a binding sign.
    assert_eq!(
        tokens(":=", LexMode::Scope).0,
        vec![(Colon, 0, 1), (Assign, 1, 2), (End, 2, 2)]
    );
}

#[test]
fn strings_end_after_their_closing_quote() {
    for (source, at, end) in [
        ("\"\"", 0, 2),
        ("x \"ab\" y", 2, 6),
        ("\"a\\\"b\"", 0, 6),
        ("\"a\\\\\"b\"", 0, 5),
        ("\"é;|{\" then", 0, 7),
    ] {
        let mut position = at;
        let token = next_token(source, &mut position, LexMode::Extended, &mut context()).unwrap();
        assert_eq!(token.kind, SyntaxTokenKind::Text, "{source}");
        assert_eq!((token.range.start, token.range.end), (at, end), "{source}");
        assert_eq!(position, end, "{source}");
    }
}

#[test]
fn unterminated_strings_are_syntax_errors_with_their_span() {
    for source in ["\"", "\"abc", "\"a\\\"", "\"a\\", "\"é"] {
        let c = &mut context();
        let error = next_token(source, &mut 0, LexMode::Extended, c).unwrap_err();
        assert_eq!(place(&error), syntax(0, source.len()), "{source}");
        assert_eq!(c.work_used(), 0, "{source}");
    }
}

// An unclosed literal fails at the end of the input, a trailing comma at the
// closing bracket, and other input after a literal at its first token.
#[test]
fn malformed_text_is_a_syntax_error_with_its_span() {
    for (source, start, end) in [
        // Unclosed literals.
        ("list(1, 2", 9, 9),
        ("tuple(list(1)", 13, 13),
        ("\"abc", 0, 4),
        ("list(\"a)", 5, 8),
        // Invalid escapes, a surrogate and other code points.
        (r#""a\qb""#, 2, 4),
        (r#""a\éb""#, 2, 5),
        (r#""\u{D800}""#, 1, 9),
        (r#""\u{110000}""#, 1, 11),
        (r#""\u{}""#, 1, 5),
        (r#""\u{1234567}""#, 1, 11),
        (r#""\u{12é}""#, 1, 8),
        (r#""\u{12"#, 1, 6),
        (r#""\u41""#, 1, 3),
        (r#""\u"#, 1, 3),
        (r#""\x41""#, 1, 3),
        // A raw control character.
        ("\"a\u{1}b\"", 2, 3),
        ("\"a\nb\"", 2, 3),
        ("\"a\u{85}b\"", 2, 4),
        // The first malformed place of a string that breaks two rules.
        ("\"\\q\n", 1, 3),
        // Trailing input, missing elements and separators.
        ("list(1) x", 8, 9),
        ("\"a\" \"b\"", 4, 7),
        ("list(1,)", 7, 8),
        ("list(,1)", 5, 6),
        ("list(\"a\" 1)", 9, 10),
        ("", 0, 0),
        ("list(1 2)", 7, 8),
    ] {
        assert_eq!(failure(source), syntax(start, end), "{source:?}");
    }
}

#[test]
fn a_string_literal_stands_for_its_decoded_text() {
    for (source, expected) in [
        (r#""q\"b\\n\nr\rt\tc""#, "q\"b\\n\nr\rt\tc"),
        (r#""\u{1}\u{7f}\u{0085}\u{1F600}""#, "\u{1}\u{7f}\u{85}😀"),
        (r#""\u{0}\u{10FFFF}\u{d7ff}""#, "\0\u{10FFFF}\u{d7ff}"),
        // Text is not normalized, and nothing in it is syntax.
        (
            "\"e\u{301} é [1; --work 2 then |\"",
            "e\u{301} é [1; --work 2 then |",
        ),
    ] {
        let tree = literal(source);
        let SyntaxShape::Literal(SyntaxLiteral::Text(text)) = &tree.nodes[0].shape else {
            panic!("a string: {source}");
        };
        assert_eq!(text, expected, "{source}");
    }
}

// Every other start symbol keeps its mode: where it reads an operand, a
// literal fails as before the grammar of literals was added, at the character
// that starts no token or at the head that is no function.
#[test]
fn no_other_start_symbol_reads_a_literal() {
    type Read = fn(&str, &mut Context) -> Option<Error>;
    let starts: [(&str, &str, Read); 7] = [
        ("", "", |source, c| read(source, c).err()),
        ("", " == 1", |source, c| read_condition(source, c).err()),
        ("y = ", "", |source, c| read_binding(source, c).err()),
        ("Icc(0, ", ")", |source, c| read_real_set(source, c).err()),
        ("field(", ", 0)", |source, c| {
            read_number_field(source, c).err()
        }),
        ("field_element(field(", ", 0), a)", |source, c| {
            read_field_element(source, c).err()
        }),
        ("field_element(field(x^2 + 1, 0), ", ")", |source, c| {
            read_field_element(source, c).err()
        }),
    ];
    for (before, after, read) in starts {
        for (literal, start, end) in [
            ("[x]", 0, 1),
            ("{}", 0, 1),
            ("\"a\"", 0, 1),
            ("()", 1, 2),
            ("(x, 1)", 2, 3),
            ("list(x)", 0, 4),
            ("tuple()", 0, 5),
            ("record(a: 1)", 0, 6),
            ("map()", 0, 3),
        ] {
            let source = format!("{before}{literal}{after}");
            let error = read(&source, &mut context()).unwrap();
            let expected = syntax(before.len() + start, before.len() + end);
            assert_eq!(place(&error), expected, "{source}");
        }
    }
    for (source, start, end) in [("x: \"a\"", 3, 4), ("x:=real", 2, 3)] {
        let error = read_scope(source, &mut context()).unwrap_err();
        assert_eq!(place(&error), syntax(start, end), "{source}");
    }
}

// ---------------------------------------------------------------------------
// The grammar

// `:=`, `;` and `:` are tokens that no literal has, except the `:` after a
// key, and a closing bracket closes only its own opening one. The calls keep
// the names, signs and parentheses that they have in `input`: a string is no
// name, and none of these tokens stands for a `(`, `,`, `=`, `)` or comparison
// operator.
#[test]
fn tokens_and_brackets_out_of_place_are_syntax_errors() {
    for (source, start, end) in [
        ("1 := 2", 2, 4),
        (":= 1", 0, 2),
        ("{a := 1}", 3, 5),
        ("{a; 1}", 2, 3),
        ("1; 2", 1, 2),
        ("[;]", 1, 2),
        ("{a: 1; b: 2}", 5, 6),
        ("[1: 2]", 2, 3),
        ("x = 1", 2, 3),
        ("[x < 1]", 3, 4),
        ("1, 2", 1, 2),
        ("1]", 1, 2),
        ("1}", 1, 2),
        ("(1]", 2, 3),
        ("(1, 2]", 5, 6),
        ("(1, 2}", 5, 6),
        ("[1)", 2, 3),
        ("[1 + 2}", 6, 7),
        ("{a: 1]", 5, 6),
        ("{a: 1)", 5, 6),
        ("list(1]", 6, 7),
        ("list(1}", 6, 7),
        ("[)", 1, 2),
        ("[}", 1, 2),
        ("(]", 1, 2),
        ("(}", 1, 2),
        ("{)", 1, 2),
        ("{]", 1, 2),
        ("list(]", 5, 6),
        ("list(}", 5, 6),
        ("sin(]", 4, 5),
        ("sin(}", 4, 5),
        ("sin(1]", 5, 6),
        ("sin(1}", 5, 6),
        ("sin((1})", 6, 7),
        ("1[2]", 1, 2),
        ("1{}", 1, 2),
        ("sin[x]", 3, 4),
        ("record{a: 1}", 6, 7),
        ("\"sin\"(x)", 5, 6),
        ("derivative(x, \"x\", 1)", 14, 17),
        ("derivative(x, x; 1)", 15, 16),
        ("derivative(x, x: 1)", 15, 16),
        ("derivative(x, x := 1)", 16, 18),
        ("derivative(x, x], 1)", 15, 16),
        ("derivative(x, x}, 1)", 15, 16),
        ("substitute(x, \"x\" = 1)", 14, 17),
        ("substitute(x, x := 1)", 16, 18),
        ("substitute(x, x: 1)", 15, 16),
        ("substitute(x, x; 1)", 15, 16),
        ("substitute(x, x = 1]", 19, 20),
        ("substitute(x, x = 1}", 19, 20),
        ("piecewise(x > 1], 1, 2)", 15, 16),
        ("piecewise(x > 1}, 1, 2)", 15, 16),
        ("piecewise([1], 1, 2)", 13, 14),
        ("piecewise(x], 1, 2)", 11, 12),
        ("piecewise(x}, 1, 2)", 11, 12),
        ("piecewise(x = 1, 1, 2)", 12, 13),
        ("piecewise(x := 1, 1, 2)", 12, 14),
        ("piecewise(x: 1, 1, 2)", 11, 12),
        ("piecewise(true; 1, 2)", 14, 15),
        ("piecewise(true: 1, 2)", 14, 15),
        ("piecewise(true := 1, 2)", 15, 17),
        ("piecewise(true], 1, 2)", 14, 15),
        ("piecewise(true}, 1, 2)", 14, 15),
        ("piecewise(true[1], 1, 2)", 14, 15),
        ("piecewise(defined[x], 1, 2)", 17, 18),
        ("piecewise(defined{x}, 1, 2)", 17, 18),
        ("piecewise(\"defined\"(x), 1, 2)", 19, 20),
        ("[", 1, 1),
        ("(", 1, 1),
        ("{", 1, 1),
        ("{a", 2, 2),
        ("{a: ", 4, 4),
        ("map(1: 2", 8, 8),
        ("true(1)", 0, 4),
        ("List(1)", 0, 4),
        ("matrix(1)", 0, 6),
        ("call f(1)", 5, 6),
        ("(1,,)", 3, 4),
        ("(,)", 1, 2),
    ] {
        assert_eq!(failure(source), syntax(start, end), "{source}");
    }
}

// A token that neither continues nor ends an operand fails before the
// operation that the operand belongs to is completed, and so before the check
// of its node; a `,`, a closing bracket, a comparison operator and the end of
// the input complete the operation first, in place or not.
#[test]
fn a_token_out_of_place_fails_before_the_node_that_it_follows() {
    let one_node = Limits::new().with_max_nodes(1);
    for next in [";", ":", ":=", "=", "1", "x", "(", "[", "{", "\"a\""] {
        let source = format!("[-1 {next}");
        let (found, start, end, _) = stop(&source, one_node);
        let expected = (Stop::Fault(FaultKind::Syntax), 4, source.len());
        assert_eq!((found, start, end), expected, "{source}");
    }
    for next in [",", ")", "]", "}", "==", "!=", "<", "<=", ">", ">=", ""] {
        let source = format!("[-1 {next}");
        let (found, start, end, _) = stop(&source, one_node);
        let expected = (Stop::Limit(LimitField::Nodes), 1, 3);
        assert_eq!((found, start, end), expected, "{source}");
    }
}

// Parentheses around one operand group it, whatever it is; without a `(`
// after them, the names of the constructors are symbols, and so is `unknown`.
#[test]
fn parentheses_group_and_names_stay_symbols() {
    for (source, expected) in [
        ("((x))", "symbol x 2..3"),
        ("([1])", "list 1..4 [number 1 2..3]"),
        ("((1),)", "tuple 0..6 [number 1 2..3]"),
        ("((), ())", "tuple 0..8 [tuple 1..3 [], tuple 5..7 []]"),
        ("(true)", "truth true 1..5"),
        (
            "[(1 + 2)*x]",
            "list 0..11 [product 1..10 [sum 2..7 [number 1 2..3, + number 2 6..7], * symbol x 9..10]]",
        ),
        (
            "list + map - unknown",
            "sum 0..20 [symbol list 0..4, + symbol map 7..10, - negate 0..20 [symbol unknown 13..20]]",
        ),
        (
            "[pi, i, undefined]",
            "list 0..18 [constant pi 1..3, constant i 5..6, undefined 8..17]",
        ),
        (
            "[1] + -\"a\"^true",
            "sum 0..15 [list 0..3 [number 1 1..2], + negate 6..15 [power 7..15 [text \"a\" 7..10, truth true 11..15]]]",
        ),
        (
            "rootn([1], (2, 3))",
            "call rootn 0..18 [list 6..9 [number 1 7..8], tuple 11..17 [number 2 12..13, number 3 15..16]]",
        ),
    ] {
        let tree = literal(source);
        assert_eq!(shown(source, &tree), expected, "{source}");
        check_postorder(source, &tree.nodes);
    }
}

// The special forms and the conditions keep the roles of their arguments; an
// operand in them may be a literal.
#[test]
fn special_forms_read_their_arguments_in_their_roles() {
    for (source, expected) in [
        (
            "piecewise([1] == list(1), \"a\", {})",
            "piecewise 0..34 [comparison 10..24 [list 10..13 [number 1 11..12], list 17..24 [number 1 22..23]], text \"a\" 26..29, map 31..33 []]",
        ),
        (
            "piecewise(list(1) == \"a\", 1, 2)",
            "piecewise 0..31 [comparison 10..24 [list 10..17 [number 1 15..16], text \"a\" 21..24], number 1 26..27, number 2 29..30]",
        ),
        (
            "piecewise(\"a\" == \"a\", 1, 2)",
            "piecewise 0..27 [comparison 10..20 [text \"a\" 10..13, text \"a\" 17..20], number 1 22..23, number 2 25..26]",
        ),
        (
            "piecewise(and(true, defined(\"a\"), {} != (1,)), true, 2)",
            "piecewise 0..55 [and 10..45 [condition true 14..18, defined 20..32 [text \"a\" 28..31], comparison 34..44 [map 34..36 [], tuple 40..44 [number 1 41..42]]], truth true 47..51, number 2 53..54]",
        ),
        (
            "derivative([x], x, 1)",
            "derivative 0..21 [list 11..14 [symbol x 12..13], number 1 19..20]",
        ),
        (
            "substitute(x, x = [1], y = true)",
            "substitute 0..32 [symbol x 11..12, list 18..21 [number 1 19..20], truth true 27..31]",
        ),
    ] {
        let tree = literal(source);
        assert_eq!(shown(source, &tree), expected, "{source}");
        check_postorder(source, &tree.nodes);
    }
    // The bare truth values start a condition, and no comparison.
    assert_eq!(failure("piecewise(true == x, 1, 2)"), syntax(15, 17));
    assert_eq!(
        failure("derivative(x, pi, 1)"),
        (ErrorKind::Fault(FaultKind::Unsupported), 14, 16)
    );
    assert_eq!(failure("substitute(x, y = 1, y = 2)"), syntax(21, 22));
}

// An input that `input` accepts has the same tree and the same work, unless an
// operand of it is named `true` or `false`. An error that is one in both
// grammars has the same place and work.
#[test]
fn an_expression_reads_as_in_input() {
    for source in [
        "-2^2 + 2^3^2",
        "((x + 1))*(y - 2)/3",
        "sin(pi*x) + rootn(x, 3) - i",
        "piecewise(and(x > 0, is_real(x)), (1), undefined)",
        "derivative(x^2 + 1, x, 2)",
        "substitute(x + y, x = 1, y = sin(z))",
        "root(x^2 - 2, 1) + croot(x^2 + 1, 0)",
        "fn + program + let + for + in + do + return + if + then + else + call",
        "",
        "1.",
        "2x",
        "(1",
        "1)",
        "(1 + )",
        "1 & 2",
        "sin()",
        "sin(x, y)",
        "sin(x,)",
        "foo(x)",
        "substitute(x, pi = 1)",
        "piecewise((x > 0), 1, 2)",
        "x == 1",
        "x = 1",
    ] {
        let [c, d] = &mut [context(), context()];
        let texts = [read(source, c), read_literal(source, d)].map(|result| match result {
            Ok(tree) => Ok(shown(source, &tree)),
            Err(error) => Err(place(&error)),
        });
        assert_eq!(texts[0], texts[1], "{source}");
        assert_eq!(c.work_used(), d.work_used(), "{source}");
    }
}

// ---------------------------------------------------------------------------
// The keys

#[test]
fn keys_are_names_of_records_and_typed_values_of_maps() {
    for (source, expected) in [
        (
            "record(pi: 1, i: 2, undefined: 3, list: 4)",
            "record 0..42 [{7..12 pi 7..9: number 1 11..12}, {14..18 i 14..15: number 2 17..18}, {20..32 undefined 20..29: number 3 31..32}, {34..41 list 34..38: number 4 40..41}]",
        ),
        (
            "{unknown: 1}",
            "record 0..12 [{1..11 unknown 1..8: number 1 10..11}]",
        ),
        (
            "{false: (1), -  02: x}",
            "map 0..22 [{1..11 truth false 1..6: number 1 9..10}, {13..21 integer -2 13..18: symbol x 20..21}]",
        ),
        // One integer, one text and one truth value are three keys.
        (
            r#"map(1: 1, "1": 2, true: 3, "true": 4, "": 5)"#,
            "map 0..44 [{4..8 integer 1 4..5: number 1 7..8}, {10..16 text \"1\" 10..13: number 2 15..16}, {18..25 truth true 18..22: number 3 24..25}, {27..36 text \"true\" 27..33: number 4 35..36}, {38..43 text \"\" 38..40: number 5 42..43}]",
        ),
        (
            "{a: {a: 1}, b: record(a: 1)}",
            "record 0..28 [{1..10 a 1..2: record 4..10 [{5..9 a 5..6: number 1 8..9}]}, {12..27 b 12..13: record 15..27 [{22..26 a 22..23: number 1 25..26}]}]",
        ),
    ] {
        let tree = literal(source);
        assert_eq!(shown(source, &tree), expected, "{source}");
        check_postorder(source, &tree.nodes);
    }
    for (source, start, end) in [
        // The first key between braces decides the kind of the others.
        ("{a: 1, true: 2}", 7, 11),
        ("{true: 1, a: 2}", 10, 11),
        ("{1: 1, a: 2}", 7, 8),
        ("{a: 1, 1: 2}", 7, 8),
        ("{a: 1, -1: 2}", 7, 8),
        ("{(1): 2}", 1, 2),
        ("{[1]: 2}", 1, 2),
        ("map(--2: 1)", 5, 6),
        ("map(-(2): 1)", 5, 6),
        ("map(-true: 1)", 5, 9),
        ("map(-\"1\": 1)", 5, 8),
        ("map(-: 1)", 5, 6),
        ("map(+1: 1)", 4, 5),
        ("map(1.0: 1)", 4, 7),
        ("map(-1.0: 1)", 5, 8),
        ("map(1.: 1)", 6, 6),
        ("map(.5: 1)", 4, 5),
        ("map(1 + 1: 1)", 6, 7),
        ("map(1)", 5, 6),
        ("record(a)", 8, 9),
        ("record(-1: 1)", 7, 8),
        ("map(: 1)", 4, 5),
        ("{a 1}", 3, 4),
        ("{,}", 1, 2),
    ] {
        assert_eq!(failure(source), syntax(start, end), "{source}");
    }
}

// The form of an integer key comes before its value: a number with a point is
// no key, whatever its value and the limits, and is not charged its digits.
// The digits of an integer are checked and charged, without the sign.
#[test]
fn the_form_of_an_integer_key_comes_before_its_value() {
    let default = Limits::new();
    let bits = |bits| Limits::new().with_max_integer_bits(bits);
    let work = |work| Limits::new().with_max_work(work);
    let long = format!("map(1.{}: 0)", "0".repeat(1_024));
    for (source, limits, start, end) in [
        (long.as_str(), default, 4, 1_030),
        ("map(1.5: 0)", default, 4, 7),
        ("map(1.5: 0)", bits(4), 4, 7),
        ("map(1.5: 0)", work(7), 4, 7),
        ("{-1.5: 0}", bits(4), 2, 5),
        ("{-1.5: 0}", work(5), 2, 5),
        ("map(1_0: 0)", bits(4), 5, 6),
        ("map(1.5.: 0)", bits(4), 7, 8),
    ] {
        let (found, from, to, _) = stop(source, limits);
        let expected = (Stop::Fault(FaultKind::Syntax), start, end);
        assert_eq!((found, from, to), expected, "{source}");
    }
    // Only the bytes of the tokens are charged.
    assert_eq!(stop(&long, default).3, 1_030);
    assert_eq!(stop("map(1.5: 0)", default).3, 7);
    for (source, start, end) in [("map(12345: 1)", 4, 9), ("map(-12345: 1)", 5, 10)] {
        read_literal(source, &mut Context::new(bits(20), CancelFlag::new())).unwrap();
        assert_eq!(
            stop(source, bits(19)),
            (Stop::Limit(LimitField::IntegerBits), start, end, end as u64),
            "{source}"
        );
    }
}

// Keys are compared by what they stand for, right after they are read: before
// their `:` and before the errors of anything after them.
#[test]
fn a_repeated_key_fails_at_its_second_place() {
    for (source, start, end) in [
        (r#"{"a": 1, "\u{61}": 2}"#, 9, 17),
        ("map(01: 1, 1: 2)", 11, 12),
        ("{-1: 1, - 1: 2}", 8, 11),
        ("{true: 1, false: 2, true: 3}", 20, 24),
        ("record(a: 1, b: 2, a: 3)", 19, 20),
        ("{a: 1, a", 7, 8),
        ("{a: 1, a = \"\\q\"}", 7, 8),
        ("[{a: 1}, {b: 1/0, b: 2}]", 18, 19),
    ] {
        assert_eq!(
            failure(source),
            (ErrorKind::Fault(FaultKind::InvalidBinding), start, end),
            "{source}"
        );
    }
    // An error before the repeated key comes first.
    assert_eq!(failure("{a: (, a: 1}"), syntax(5, 6));
    // `e` and an accent are not the accented letter.
    literal("{\"e\u{301}\": 1, \"\u{e9}\": 2}");
}

// ---------------------------------------------------------------------------
// The limits and the charges

/// A context whose request is cancelled at the charge after `charges` ones.
pub(super) fn cancelled_after(charges: u64) -> (Context, Arc<AtomicU64>) {
    #[derive(Clone)]
    struct Probe {
        polls: Arc<AtomicU64>,
        allowed: u64,
    }
    impl CancelProbe for Probe {
        fn is_cancelled(&mut self) -> bool {
            self.polls.fetch_add(1, Ordering::SeqCst) >= self.allowed
        }
        fn fork(&self) -> Box<dyn CancelProbe> {
            Box::new(self.clone())
        }
    }
    let polls = Arc::new(AtomicU64::new(0));
    let probe = Probe {
        polls: Arc::clone(&polls),
        allowed: charges,
    };
    let clock = Box::new(MonotonicClock::new());
    let context = Context::with_observers(Limits::new(), clock, Box::new(probe));
    (context, polls)
}

/// Inputs with their syntax nodes, their charges and the units charged beside
/// the bytes of the input: one per digit of a number, one per node, and for
/// every key one and its bytes.
const CHARGED: [(&str, u64, u64, u64); 7] = [
    ("\"aé中😀b\"", 1, 3, 1),
    ("[1, \"é\", [2, 3]]", 6, 21, 9),
    ("(1, \"é\", [2, 3])", 6, 21, 9),
    ("{a: 1, b: \"é\", c: [2, 3]}", 12, 36, 3 + 12 + 6),
    ("{true: 1, 2: \"é\", \"c\": [2, 3]}", 12, 37, 4 + 12 + 4),
    ("[[], (), record(), {}, \"\"]", 6, 23, 6),
    ("map(-12: 1, \"\\u{e9}\": 2)", 7, 24, 4 + 7 + 4),
];

#[test]
fn reading_charges_tokens_digits_nodes_and_keys() {
    for (source, nodes, charges, rest) in CHARGED {
        let work = source.len() as u64 + 1 + rest;
        let (mut c, polls) = cancelled_after(u64::MAX);
        read_literal(source, &mut c).unwrap();
        assert_eq!(c.work_used(), work, "{source}");
        assert_eq!(polls.load(Ordering::SeqCst), charges, "{source}");
        for allowed in 0..charges {
            let error = read_literal(source, &mut cancelled_after(allowed).0).unwrap_err();
            assert_eq!(error.kind(), ErrorKind::Cancelled, "{source}: {allowed}");
            assert!(error.span().is_some(), "{source}: {allowed}");
        }
        let limited = |limits| read_literal(source, &mut Context::new(limits, CancelFlag::new()));
        limited(Limits::new().with_max_work(work)).unwrap();
        for budget in 0..work {
            let error = limited(Limits::new().with_max_work(budget)).unwrap_err();
            assert_eq!(
                error.exceeded().unwrap().id(),
                &LimitId::Field(LimitField::Work),
                "{source}: {budget}"
            );
        }
        limited(Limits::new().with_max_nodes(nodes)).unwrap();
        for allowed in 0..nodes {
            let error = limited(Limits::new().with_max_nodes(allowed)).unwrap_err();
            let exceeded = error.exceeded().unwrap();
            assert_eq!(
                (exceeded.id(), exceeded.amount()),
                (
                    &LimitId::Field(LimitField::Nodes),
                    LimitAmount::Required(allowed + 1)
                ),
                "{source}: {allowed}"
            );
        }
        let bytes = source.len() as u64;
        limited(Limits::new().with_max_input_bytes(bytes)).unwrap();
        let error = limited(Limits::new().with_max_input_bytes(bytes - 1)).unwrap_err();
        assert_eq!(error.span(), Span::new(0, source.len()), "{source}");
    }
}

// A key is a node, then compared; an entry is a node after its value. The
// limits of the nodes and of the work fail at the range of the step.
#[test]
fn keys_and_entries_are_checked_as_they_are_completed() {
    let source = "{ab: 1}";
    for (nodes, start, end) in [(0, 1, 3), (1, 5, 6), (2, 1, 6), (3, 0, 7)] {
        let limits = Limits::new().with_max_nodes(nodes);
        let error = read_literal(source, &mut Context::new(limits, CancelFlag::new())).unwrap_err();
        assert_eq!(error.span(), Span::new(start, end), "{nodes} nodes");
    }
    // `{` and `ab` charge 3, the node 1 and the comparison 1 and 2 bytes.
    for (work, start, end) in [(3, 1, 3), (6, 1, 3), (7, 3, 4)] {
        let limits = Limits::new().with_max_work(work);
        let error = read_literal(source, &mut Context::new(limits, CancelFlag::new())).unwrap_err();
        assert_eq!(error.span(), Span::new(start, end), "{work} units");
    }
    // The node is checked before the comparison is charged, and the
    // comparison is charged before it is made: a repeated key that the work
    // does not reach is not found.
    let limits = Limits::new().with_max_nodes(0);
    assert_eq!(
        stop(source, limits),
        (Stop::Limit(LimitField::Nodes), 1, 3, 3)
    );
    assert_eq!(
        stop(source, limits.with_max_work(3)),
        (Stop::Limit(LimitField::Nodes), 1, 3, 3)
    );
    let source = "{a: 1, a: 2}";
    assert_eq!(
        stop(source, Limits::new()),
        (Stop::Fault(FaultKind::InvalidBinding), 7, 8, 17)
    );
    assert_eq!(
        stop(source, Limits::new().with_max_work(16)),
        (Stop::Limit(LimitField::Work), 7, 8, 15)
    );
    // A key is one node with its `-`, where its comparison is charged too,
    // and its digits are charged without the `-`. An entry ends with the
    // parentheses around its value, which the node of the value leaves out.
    let nodes = |nodes| Limits::new().with_max_nodes(nodes);
    let work = |work| Limits::new().with_max_work(work);
    for (source, limits, field, start, end) in [
        ("{-1: 1}", nodes(0), LimitField::Nodes, 1, 3),
        ("{-1: 1}", work(3), LimitField::Work, 2, 3),
        ("{-1: 1}", work(4), LimitField::Work, 1, 3),
        ("{-1: 1}", work(5), LimitField::Work, 1, 3),
        ("{a: (1)}", nodes(1), LimitField::Nodes, 5, 6),
        ("{a: (1)}", nodes(2), LimitField::Nodes, 1, 7),
        ("{a: (1)}", work(13), LimitField::Work, 1, 7),
    ] {
        let (found, from, to, _) = stop(source, limits);
        assert_eq!(
            (found, from, to),
            (Stop::Limit(field), start, end),
            "{source}: {limits:?}"
        );
    }
}

/// The span and the amount of the depth error of `source` under `max_depth`.
fn too_deep(source: &str, max_depth: u64) -> (Option<Span>, LimitAmount) {
    let limits = Limits::new().with_max_depth(max_depth);
    let error = read_literal(source, &mut Context::new(limits, CancelFlag::new())).unwrap_err();
    let exceeded = error.exceeded().unwrap();
    assert_eq!(
        exceeded.id(),
        &LimitId::Field(LimitField::Depth),
        "{source}"
    );
    (error.span(), exceeded.amount())
}

// Each open literal is one level, checked at its bracket before anything in
// it is read; the number of its elements adds none, and a closed literal or
// group is an operand at the level at which it was opened.
#[test]
fn every_open_literal_is_one_level() {
    let nested =
        |count: usize, inner: &str| format!("{}{inner}{}", "[".repeat(count), "]".repeat(count));
    literal(&nested(127, "1"));
    literal(&nested(127, ""));
    let refused = (Span::new(127, 128), LimitAmount::Required(129));
    assert_eq!(too_deep(&nested(128, "1"), 128), refused);
    assert_eq!(too_deep(&nested(128, ""), 128), refused);
    assert_eq!(too_deep(&"[".repeat(128), 128), refused);
    let levels = Limits::new().with_max_depth(2);
    for source in [
        "[]",
        "()",
        "{}",
        "(1)",
        "(1, 2, 3)",
        "record(a: 1, b: x, c: \"d\")",
        "{-1: 1, 2: 2}",
        "(1)+2",
        "(1)^2",
        "[1]+2",
        "{a: 1}^2",
        "(1, 2)/3",
        "list(1)*2",
        &format!("[{}1]", "1, ".repeat(999)),
    ] {
        read_literal(source, &mut Context::new(levels, CancelFlag::new())).unwrap();
        assert_eq!(too_deep(source, 1).1, LimitAmount::Required(2), "{source}");
    }
    for (source, start, end) in [
        ("[1, (2)]", 4, 5),
        ("[1, -2]", 4, 5),
        ("[1, 2 + 3]", 6, 7),
        ("{a: 1, b: {}}", 10, 11),
        ("map(1: list(2))", 11, 12),
        ("(1, tuple (2))", 10, 11),
        ("sin([1])", 4, 5),
    ] {
        assert_eq!(
            too_deep(source, 2),
            (Span::new(start, end), LimitAmount::Required(3)),
            "{source}"
        );
    }
}

#[test]
fn deep_literals_are_read_on_a_2_mib_stack() {
    const DEPTH: usize = 20_000;
    let thread = std::thread::Builder::new().stack_size(2 * 1024 * 1024);
    let handle = thread
        .spawn(|| {
            for (open, close) in [("[", "]"), ("(", ",)"), ("{a:", "}"), ("map(1:", ")")] {
                let source = format!("{}1{}", open.repeat(DEPTH), close.repeat(DEPTH));
                let limits = Limits::new()
                    .with_max_input_bytes(u64::MAX)
                    .with_max_depth(u64::MAX)
                    .with_max_nodes(u64::MAX)
                    .with_max_work(u64::MAX);
                let read =
                    |text: &str| read_literal(text, &mut Context::new(limits, CancelFlag::new()));
                read(&source).unwrap();
                let cut = source.len() - 1;
                let error = read(&source[..cut]).unwrap_err();
                assert_eq!(place(&error), syntax(cut, cut), "{open}");
            }
        })
        .unwrap();
    handle.join().unwrap();
}

// ---------------------------------------------------------------------------
// The terms of the elements

/// The indices of the elements, or of the values of the entries, of the root
/// of `terms`, which holds the tree of `source`.
fn elements(terms: &mut SyntaxTerms, source: &str, root: usize) -> Vec<usize> {
    match terms.element(source, root, &mut context()).unwrap() {
        SyntaxElement::Literal(
            SyntaxLiteral::List(elements) | SyntaxLiteral::Tuple(elements),
            _,
        ) => elements,
        SyntaxElement::Literal(SyntaxLiteral::Record(entries) | SyntaxLiteral::Map(entries), _) => {
            entries.iter().map(|entry| entry.value).collect()
        }
        other => panic!("a collection: {other:?}"),
    }
}

// The term of an element is the term of the same text as a whole input, at
// the same charge, and its errors keep their places in the source.
#[test]
fn the_terms_of_the_elements_are_those_of_their_text() {
    let source = "[x + 1, -(2^3), {a: sin(y)/2}, piecewise(x > 0, 1/2, undefined), \"a\", true]";
    let tree = literal(source);
    let root = tree.nodes.len() - 1;
    let mut terms = SyntaxTerms::new(tree);
    let mut open = elements(&mut terms, source, root);
    assert_eq!(open.len(), 6);
    open.reverse();
    let mut found = Vec::new();
    while let Some(index) = open.pop() {
        let c = &mut context();
        match terms.element(source, index, c) {
            Ok(SyntaxElement::Term(term, range)) => {
                let text = &source[range.start..range.end];
                let d = &mut context();
                let tree = read(text, d).unwrap();
                let read_work = d.work_used();
                let whole = build(text, tree, d).unwrap();
                assert_eq!(c.work_used(), d.work_used() - read_work, "{text}");
                assert!(term.equals(&whole, &mut context()).unwrap(), "{text}");
                found.push(text.to_owned());
            }
            Ok(SyntaxElement::Literal(SyntaxLiteral::Record(entries), _)) => {
                open.extend(entries.iter().map(|entry| entry.value));
            }
            Ok(SyntaxElement::Literal(literal, range)) => {
                assert_eq!(c.work_used(), 0);
                found.push(format!("{literal:?} {}..{}", range.start, range.end));
            }
            Err(error) => found.push(format!("{:?}", place(&error))),
        }
    }
    assert_eq!(
        found,
        [
            "x + 1",
            "-(2^3)",
            "sin(y)/2",
            "(Fault(OutsideDomain), 53, 62)",
            "Text(\"a\") 65..68",
            "Truth(true) 70..74",
        ]
    );
}

/// The kind and the span of the error of the first element of the list
/// `source`, and the work of building it.
fn element_failure(source: &str) -> ((ErrorKind, usize, usize), u64) {
    let tree = literal(source);
    let root = tree.nodes.len() - 1;
    let mut terms = SyntaxTerms::new(tree);
    let first = elements(&mut terms, source, root)[0];
    let c = &mut context();
    let error = terms.element(source, first, c).unwrap_err();
    (place(&error), c.work_used())
}

// A truth value, a string or a collection has no term, so it fails where the
// term of an expression reaches it, from left to right, and its elements are
// not built. A branch that `piecewise` does not select is not reached.
#[test]
fn a_literal_is_no_operand_of_a_term() {
    let unsupported = |start, end| (ErrorKind::Fault(FaultKind::Unsupported), start, end);
    for (source, start, end) in [
        ("[[1] + 1]", 1, 4),
        ("[true + 1]", 1, 5),
        ("[1 - \"a\"]", 5, 8),
        ("[2*(1, 2)]", 3, 9),
        ("[1/{}]", 3, 5),
        ("[\"a\"^2]", 1, 4),
        ("[2^false]", 3, 8),
        ("[-\"a\"]", 2, 5),
        ("[sin(\"a\")]", 5, 8),
        ("[rootn(x, [3])]", 10, 13),
        ("[1 + (((\"a\")))]", 8, 11),
        ("[root([x], 0)]", 6, 9),
        ("[croot(x, true)]", 10, 14),
        ("[derivative({a: 1}, x, 1)]", 12, 18),
        ("[derivative(x, x, [1])]", 18, 21),
        ("[substitute(\"a\", x = 1)]", 12, 15),
        ("[substitute(x, x = true)]", 19, 23),
        ("[piecewise([1] == [1], 1, 2)]", 11, 14),
        ("[piecewise(defined(\"a\"), 1, 2)]", 19, 22),
        ("[piecewise(is_real(true), 1, 2)]", 19, 23),
        ("[piecewise(true, [1], 2)]", 17, 20),
        ("[piecewise(x > 0, 1, \"a\")]", 21, 24),
        // The error of an earlier operand comes first.
        ("[[1/0] + 1/0]", 1, 6),
    ] {
        assert_eq!(
            element_failure(source).0,
            unsupported(start, end),
            "{source}"
        );
    }
    assert_eq!(
        element_failure("[1/0 + \"a\"]").0,
        (ErrorKind::Fault(FaultKind::DivisionByZero), 1, 4)
    );
    // The literal charges one unit, as `undefined` does, and a failure of
    // that charge comes first.
    assert_eq!(element_failure("[\"a\" + 1]").1, 1);
    let no_work = Context::new(Limits::new().with_max_work(0), CancelFlag::new());
    for (mut c, kind) in [
        (no_work, ErrorKind::ResourceLimit),
        (cancelled_after(0).0, ErrorKind::Cancelled),
    ] {
        let source = "[1] + 1";
        let tree = literal(source);
        let root = tree.nodes.len() - 1;
        let error = SyntaxTerms::new(tree)
            .term(source, root, &mut c)
            .unwrap_err();
        assert_eq!(place(&error), (kind, 0, 3));
        assert_eq!(c.work_used(), 0);
    }
    for source in ["piecewise(true, 1, \"a\")", "piecewise(false, [1/0], 1)"] {
        let tree = literal(source);
        let root = tree.nodes.len() - 1;
        let c = &mut context();
        let term = SyntaxTerms::new(tree).term(source, root, c).unwrap();
        assert_eq!(term.display(c).unwrap(), "1", "{source}");
    }
}

// A node is given out once, and an index beyond the tree is no node.
#[test]
fn a_node_is_taken_out_of_the_tree_once() {
    let source = "[x, \"a\"]";
    let tree = literal(source);
    let root = tree.nodes.len() - 1;
    let mut terms = SyntaxTerms::new(tree);
    let mut indices = elements(&mut terms, source, root);
    for index in &indices {
        terms.element(source, *index, &mut context()).unwrap();
    }
    indices.extend([root, root + 1]);
    for index in indices {
        let error = terms.element(source, index, &mut context()).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::Internal));
        let error = terms.term(source, index, &mut context()).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::Internal));
    }
}

// ---------------------------------------------------------------------------
// Random input

/// The kind of `error`, after the check that its span is a range of whole
/// characters of `source`.
fn checked_kind(source: &str, error: &Error) -> ErrorKind {
    let (kind, start, end) = place(error);
    assert!(
        source.get(start..end).is_some(),
        "{source:?}: {start}..{end}"
    );
    kind
}

/// Reads `source` and builds the term of its tree, and gives the kind of the
/// error of the reading, or else that of the building, if there is one. A
/// reading under the default limits fails with a fault of the contract, and
/// no building fails with `Internal`.
fn attempt(source: &str) -> Result<Option<ErrorKind>, FaultKind> {
    let tree = match read_literal(source, &mut context()) {
        Ok(tree) => tree,
        Err(error) => match checked_kind(source, &error) {
            ErrorKind::Fault(
                kind @ (FaultKind::Syntax | FaultKind::InvalidBinding | FaultKind::Unsupported),
            ) => return Err(kind),
            other => panic!("{source:?}: {other:?}"),
        },
    };
    check_postorder(source, &tree.nodes);
    let root = tree.nodes.len() - 1;
    match SyntaxTerms::new(tree).term(source, root, &mut context()) {
        Ok(_) => Ok(None),
        Err(error) => {
            let kind = checked_kind(source, &error);
            assert_ne!(kind, ErrorKind::Fault(FaultKind::Internal), "{source:?}");
            Ok(Some(kind))
        }
    }
}

/// Pieces of literals, whole tokens and parts of them.
const PIECES: [&str; 40] = [
    "[",
    "]",
    "(",
    ")",
    "{",
    "}",
    ",",
    ",",
    ":",
    ":",
    ":=",
    ";",
    "=",
    "==",
    "<",
    "+",
    "-",
    "*",
    "/",
    "^",
    " ",
    "\"",
    "\"a\"",
    "\"\\u{61}\"",
    "\\",
    "\\n",
    "\\u{",
    "é",
    "\u{1}",
    "1",
    "0",
    "1.5",
    "a",
    "true",
    "list(",
    "record(",
    "map(",
    "sin(",
    "piecewise(",
    "undefined",
];

/// `source` with one of the pieces in the place of one of its characters.
fn with_a_piece(random: &mut Sequence, source: &str) -> String {
    let characters: Vec<char> = source.chars().collect();
    let place = random.index(characters.len());
    let mut changed: String = characters[..place].iter().collect();
    changed.push_str(random.pick(&PIECES));
    changed.extend(&characters[place + 1..]);
    changed
}

// Inputs put together from pieces of literals, and examples of the contract
// with one piece put in the place of a character, read as a tree or fail, and
// their terms are built or fail, each with an error of the contract.
#[test]
fn seeded_20000_random_literals_never_panic() {
    let mut random = Sequence::new(0x4c17_e4a1);
    let mut outcomes = [0_u32; 3];
    for round in 0..20_000 {
        let source = if round % 2 == 0 {
            let mut pieces = String::new();
            for _ in 0..random.next_in(1, 12) {
                pieces.push_str(random.pick(&PIECES));
            }
            pieces
        } else {
            let example = random.pick(&TREES).1;
            with_a_piece(&mut random, example)
        };
        let outcome = match attempt(&source) {
            Err(_) => 0,
            Ok(None) => 1,
            Ok(Some(ErrorKind::Fault(_))) => 2,
            Ok(Some(other)) => panic!("{source:?}: {other:?}"),
        };
        outcomes[outcome] += 1;
    }
    assert!(outcomes.iter().all(|count| *count >= 500), "{outcomes:?}");
}

/// Writes inputs by the productions of literals. An input is in the grammar by
/// the way it is made, and the writer notes the productions that it uses and
/// counts the units that reading it charges.
struct Writer {
    random: Sequence,
    /// Whether the keys of a literal and the names of a `substitute` differ
    /// and no name of a variable is reserved; the grammar rules out nothing
    /// else that the writer makes.
    sound: bool,
    text: String,
    used: Vec<&'static str>,
    /// The units charged beside the bytes of `text` and its end.
    units: u64,
}

impl Writer {
    /// Writes one input; its nesting follows from `depth`.
    fn write(&mut self, sound: bool, depth: usize) -> String {
        self.sound = sound;
        self.text.clear();
        self.used.clear();
        self.units = 0;
        self.used.push("literal_input");
        self.expr(depth);
        self.text.clone()
    }

    /// A token, now and then after whitespace.
    fn put(&mut self, token: &str) {
        self.text
            .push_str(self.random.pick(&["", "", "", " ", "\n\t", "\r\x0C"]));
        self.text.push_str(token);
    }

    fn put_one(&mut self, tokens: &[&str]) {
        let token = self.random.pick(tokens);
        self.put(token);
    }

    /// A syntax node, one unit, by `production`.
    fn node(&mut self, production: &'static str) {
        self.used.push(production);
        self.units += 1;
    }

    fn coin(&mut self) -> bool {
        self.random.index(2) == 0
    }

    fn expr(&mut self, depth: usize) {
        self.term(depth);
        while self.random.index(4) == 0 {
            self.put_one(&["+", "-"]);
            self.node("lit_expr");
            self.term(depth);
        }
    }

    fn term(&mut self, depth: usize) {
        self.unary(depth);
        while self.random.index(4) == 0 {
            self.put_one(&["*", "/"]);
            self.node("lit_term");
            self.unary(depth);
        }
    }

    fn unary(&mut self, depth: usize) {
        if self.random.index(6) == 0 {
            self.put("-");
            self.node("lit_unary");
            self.unary(depth);
            return;
        }
        self.primary(depth);
        if self.random.index(6) == 0 {
            self.put("^");
            self.node("lit_power");
            self.unary(depth);
        }
    }

    /// An operand; at depth 0 it is one token.
    fn primary(&mut self, depth: usize) {
        let inner = depth.saturating_sub(1);
        match self.random.index(if depth == 0 { 4 } else { 16 }) {
            0 => {
                let number = *self.random.pick(&["0", "7", "042", "1.5", "0.250"]);
                self.put(number);
                self.node("number");
                self.units += number.bytes().filter(u8::is_ascii_digit).count() as u64;
            }
            1 => {
                self.put_one(&["x", "y", "unknown", "list", "fn", "pi", "i", "undefined"]);
                self.node("identifier");
            }
            2 => {
                self.put_one(&["true", "false"]);
                self.node("truth_lit");
            }
            3 => self.string(),
            4 => {
                self.used.push("lit_primary");
                self.put("(");
                self.expr(inner);
                self.put(")");
            }
            5 | 6 => self.list(inner),
            7 => self.tuple(inner),
            8 | 9 => self.record(inner),
            10 | 11 => self.map(inner),
            12 => {
                let calls = [("sin", 1), ("rootn", 2), ("root", 2), ("croot", 2)];
                let (head, arguments) = *self.random.pick(&calls);
                self.used.push("lit_call");
                self.node(head);
                self.put(head);
                self.put("(");
                self.items(arguments, ")", |writer, _| writer.expr(inner));
            }
            _ => self.special_form(inner),
        }
    }

    fn string(&mut self) {
        self.put_one(&["\"\"", "\"a\"", "\"é [;\\u{1F600}\\n\""]);
        self.node("string_lit");
    }

    /// `count` items, each written from its place, with commas between them,
    /// and `close`.
    fn items(&mut self, count: usize, close: &str, item: impl Fn(&mut Self, usize)) {
        for place in 0..count {
            if place > 0 {
                self.put(",");
            }
            item(self, place);
        }
        self.put(close);
    }

    /// The start of a collection of `production`: `open`, or the call of
    /// `constructor` in place of it when there is one.
    fn open(&mut self, production: &'static str, open: &str, constructor: Option<&'static str>) {
        self.node(production);
        match constructor {
            Some(name) => {
                self.used.push(name);
                self.put(name);
                self.put("(");
            }
            None => self.put(open),
        }
    }

    fn list(&mut self, depth: usize) {
        let named = self.coin();
        self.open("list_lit", "[", named.then_some("list"));
        let count = self.random.index(4);
        let close = if named { ")" } else { "]" };
        self.items(count, close, |writer, _| writer.expr(depth));
    }

    fn tuple(&mut self, depth: usize) {
        let named = self.coin();
        self.open("tuple_lit", "(", named.then_some("tuple"));
        let count = self.random.index(4);
        self.items(count, ")", |writer, _| {
            writer.expr(depth);
            if count == 1 && !named {
                writer.put(",");
            }
        });
    }

    fn record(&mut self, depth: usize) {
        let named = self.coin();
        self.open("record_lit", "{", named.then_some("record"));
        let count = self.random.index(3) + usize::from(!named);
        let close = if named { ")" } else { "}" };
        let last = if named { "true" } else { "undefined" };
        self.items(count, close, |writer, place| {
            let mut key = String::from(*writer.random.pick(&["a", "pi", last]));
            match writer.key_place(place) {
                0 => {}
                place => key.push_str(&place.to_string()),
            }
            writer.put(&key);
            writer.entry("record_key", "record_entry", key.len(), depth);
        });
    }

    fn map(&mut self, depth: usize) {
        let named = self.coin();
        self.open("map_lit", "{", named.then_some("map"));
        let count = self.random.index(4);
        let close = if named { ")" } else { "}" };
        self.items(count, close, |writer, place| {
            let place = writer.key_place(place);
            let bytes = match writer.random.index(3) {
                0 if place < 2 => {
                    writer.put(["true", "false"][place]);
                    0
                }
                1 => {
                    writer.put(&format!("\"\\u{{e9}}{place}\""));
                    "é0".len()
                }
                _ => {
                    if writer.coin() {
                        writer.put("-");
                    }
                    writer.put(&format!("0{place}"));
                    writer.used.push("integer_lit");
                    writer.units += 2;
                    0
                }
            };
            writer.entry("map_key", "map_entry", bytes, depth);
        });
    }

    /// The place of a key, which makes it another key than those before it, or
    /// often not when the input is not sound.
    fn key_place(&mut self, place: usize) -> usize {
        if self.sound {
            place
        } else {
            self.random.index(2)
        }
    }

    /// The rest of an entry after its key, whose text has `bytes` bytes.
    fn entry(&mut self, key: &'static str, entry: &'static str, bytes: usize, depth: usize) {
        self.node(key);
        self.units += 1 + bytes as u64;
        self.put(":");
        self.expr(depth);
        self.node(entry);
    }

    fn special_form(&mut self, depth: usize) {
        let name = *self.random.pick(&["piecewise", "derivative", "substitute"]);
        self.node(name);
        self.put(name);
        self.put("(");
        match name {
            "piecewise" => {
                self.condition(depth);
                self.put(",");
                self.items(2, ")", |writer, _| writer.expr(depth));
            }
            "derivative" => {
                self.expr(depth);
                self.put(",");
                self.variable(0);
                self.put(",");
                self.expr(depth);
                self.put(")");
            }
            _ => {
                self.expr(depth);
                self.put(",");
                let count = 1 + self.random.index(2);
                self.items(count, ")", |writer, place| {
                    writer.variable(place);
                    writer.put("=");
                    writer.expr(depth);
                    // The binding, and its comparison with the others.
                    writer.units += 2;
                });
            }
        }
    }

    /// The name of a variable, a node.
    fn variable(&mut self, place: usize) {
        if self.sound {
            self.put(["x", "y"][place]);
        } else {
            self.put_one(&["x", "y", "pi"]);
        }
        self.units += 1;
    }

    fn condition(&mut self, depth: usize) {
        let inner = depth.saturating_sub(1);
        match self.random.index(if depth == 0 { 2 } else { 6 }) {
            0 => {
                self.put_one(&["true", "false"]);
                self.node("condition");
            }
            1 => {
                // The left side starts with no name, so with no truth literal.
                match self.random.index(4) {
                    0 => self.string(),
                    1 => self.list(inner),
                    2 => self.map(inner),
                    _ => {
                        self.put("-");
                        self.node("lit_unary");
                        self.unary(inner);
                    }
                }
                self.put_one(&["==", "!=", "<", "<=", ">", ">="]);
                self.expr(inner);
                self.node("comparison");
            }
            2 | 3 => {
                let (head, count) = *self.random.pick(&[("not", 1), ("and", 2), ("or", 3)]);
                self.node(head);
                self.put(head);
                self.put("(");
                self.items(count, ")", |writer, _| writer.condition(inner));
            }
            _ => {
                let head = *self.random.pick(&["defined", "is_real"]);
                self.node(head);
                self.put(head);
                self.put("(");
                self.expr(inner);
                self.put(")");
            }
        }
    }
}

// Every input that the productions make is read, with the units that they
// count, and each production and special form is used by many of them. The
// same inputs with a piece in the place of a character, and inputs whose keys
// repeat and whose variables may be reserved, read or fail with an error of
// the contract.
#[test]
fn seeded_15000_written_literals_use_every_production() {
    let mut writer = Writer {
        random: Sequence::new(0x71e6_0b2d),
        sound: true,
        text: String::new(),
        used: Vec::new(),
        units: 0,
    };
    let mut uses: BTreeMap<&'static str, u32> = BTreeMap::new();
    let [mut changed, mut repeated, mut reserved, mut bound_twice] = [0_u32; 4];
    for round in 0..5_000 {
        let source = writer.write(true, 1 + round % 3);
        let c = &mut context();
        let tree = match read_literal(&source, c) {
            Ok(tree) => tree,
            Err(error) => panic!("{source:?}: {error}"),
        };
        check_postorder(&source, &tree.nodes);
        let work = source.len() as u64 + 1 + writer.units;
        assert_eq!(c.work_used(), work, "{source:?}");
        writer.used.sort_unstable();
        writer.used.dedup();
        for production in &writer.used {
            *uses.entry(production).or_default() += 1;
        }
        assert!(attempt(&source).is_ok(), "{source:?}");
        let source = with_a_piece(&mut writer.random, &source);
        changed += u32::from(attempt(&source).is_ok());
        match attempt(&writer.write(false, 1 + round % 3)) {
            Err(FaultKind::InvalidBinding) => repeated += 1,
            Err(FaultKind::Unsupported) => reserved += 1,
            // Nothing else in such an input breaks the grammar.
            Err(_) => bound_twice += 1,
            Ok(_) => {}
        }
    }
    let others = [
        "list",
        "tuple",
        "record",
        "map",
        "root",
        "croot",
        "piecewise",
        "derivative",
        "substitute",
        "condition",
        "comparison",
        "not",
        "and",
        "or",
        "defined",
        "is_real",
    ];
    for production in PRODUCTIONS.iter().chain(&others) {
        let count = uses.get(production).copied().unwrap_or_default();
        assert!(count >= 100, "{production}: {count}");
    }
    let outcomes = [changed, repeated, reserved, bound_twice];
    assert!(outcomes.iter().all(|count| *count >= 100), "{outcomes:?}");
}

// ---------------------------------------------------------------------------
// `read_literal_tree`

// Reading a tree without a table or with an empty one and building a value from
// it matches `parse_literal` in value, error kind and span, and work charged.
#[test]
fn a_literal_built_from_its_tree_is_the_parsed_one() {
    let empty = UserCallTable::new();
    for source in [
        "true",
        r#""hello\n""#,
        "[1, 2 + x, true]",
        "(1,)",
        "()",
        r#"{a: [1, 2], b: "ok"}"#,
        r#"{1: "one", true: 2}"#,
        "sin(x) + 1",
        "[1, 1/0]",
        "[1, 2] + 1",
        "{a: 1, a: 2}",
        "[1,",
        "f(1)",
        r#""a"#,
        "",
        "[f(1)]",
        "piecewise(f(x) == 1, 1, 2)",
        r#"["a"#,
    ] {
        for limits in [
            Limits::new(),
            Limits::new().with_max_work(5),
            Limits::new().with_max_nodes(2),
            Limits::new().with_max_depth(1),
        ] {
            let mut whole = Context::new(limits, CancelFlag::new());
            let expected = parse_literal(source, &mut whole);
            for calls in [None, Some(&empty)] {
                let mut staged = Context::new(limits, CancelFlag::new());
                let built = match read_literal_tree(source, calls, &mut staged) {
                    Ok(tree) => {
                        check_postorder(source, &tree.nodes);
                        Value::from_literal(source, tree, &mut staged)
                    }
                    Err(error) => Err(error),
                };
                assert_eq!(staged.work_used(), whole.work_used(), "{source}");
                match (&expected, &built) {
                    (Ok(left), Ok(right)) => {
                        assert!(left.stored_eq(right, &mut context()).unwrap(), "{source}");
                    }
                    (Err(left), Err(right)) => {
                        assert_eq!(left.kind(), right.kind(), "{source}");
                        assert_eq!(left.span(), right.span(), "{source}");
                    }
                    _ => panic!("{source}"),
                }
            }
        }
    }
}

#[test]
fn read_literal_tree_recognizes_user_calls_and_checks_arity() {
    let mut calls = UserCallTable::new();
    calls.insert("f", 2);

    let direct_source = "f(1, 2)";
    let mut direct_ctx = context();
    let direct_tree = read_literal_tree(direct_source, Some(&calls), &mut direct_ctx).unwrap();
    check_postorder(direct_source, &direct_tree.nodes);
    assert_eq!(
        shown(direct_source, &direct_tree),
        "user f 0..7 [number 1 2..3, number 2 5..6]"
    );

    let container_source = r#"[f(1, "a"), record(k: f(x, true))]"#;
    let mut ctx = context();
    let container_tree = read_literal_tree(container_source, Some(&calls), &mut ctx).unwrap();
    check_postorder(container_source, &container_tree.nodes);
    assert_eq!(
        shown(container_source, &container_tree),
        r#"list 0..34 [user f 1..10 [number 1 3..4, text "a" 6..9], record 12..33 [{19..32 k 19..20: user f 22..32 [symbol x 24..25, truth true 27..31]}]]"#
    );

    let expr_source = "f(1, x) + 1";
    let mut expr_ctx = context();
    let expr_tree = read_literal_tree(expr_source, Some(&calls), &mut expr_ctx).unwrap();
    check_postorder(expr_source, &expr_tree.nodes);
    assert_eq!(
        shown(expr_source, &expr_tree),
        "sum 0..11 [user f 0..7 [number 1 2..3, symbol x 5..6], + number 1 10..11]"
    );

    // Without a call table, or with an empty one, `f(...)` is an unknown call head.
    let err_none = read_literal_tree("f(1, 2)", None, &mut context()).unwrap_err();
    assert_eq!(place(&err_none), syntax(0, 1));
    let empty = UserCallTable::new();
    let err_empty = read_literal_tree("f(1, 2)", Some(&empty), &mut context()).unwrap_err();
    assert_eq!(place(&err_empty), syntax(0, 1));

    // Wrong arity against the call table fails with Syntax over the call span.
    let err_arity = read_literal_tree("[f(1)]", Some(&calls), &mut context()).unwrap_err();
    assert_eq!(place(&err_arity), syntax(1, 5));

    // Built-in collection constructors remain constructors even if the table holds a name.
    let mut built_in = UserCallTable::new();
    built_in.insert("list", 1);
    let list_source = "list(1, 2)";
    let list_tree = read_literal_tree(list_source, Some(&built_in), &mut context()).unwrap();
    check_postorder(list_source, &list_tree.nodes);
    assert_eq!(
        shown(list_source, &list_tree),
        "list 0..10 [number 1 5..6, number 2 8..9]"
    );
}

#[test]
fn read_literal_tree_malformed_string_fails_before_first_charge() {
    let flag = CancelFlag::new();
    flag.cancel();
    let mut ctx = Context::new(Limits::new(), flag.clone());
    let err = read_literal_tree("\"a", None, &mut ctx).unwrap_err();
    assert_eq!(place(&err), syntax(0, 2));
    assert_eq!(ctx.work_used(), 0);

    // The length and level 1 are checked before any token is charged.
    for limits in [
        Limits::new().with_max_input_bytes(1),
        Limits::new().with_max_depth(0),
    ] {
        let mut ctx = Context::new(limits, flag.clone());
        let err = read_literal_tree("[]", None, &mut ctx).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::ResourceLimit);
        assert_eq!(ctx.work_used(), 0);
    }

    let mut ctx_open = Context::new(Limits::new(), flag);
    let err_open = read_literal_tree("[\"a", None, &mut ctx_open).unwrap_err();
    assert_eq!(err_open.kind(), ErrorKind::Cancelled);
}
