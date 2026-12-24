//! The words of user functions and programs in the start symbols that read
//! neither.
//!
//! `fn`, `program`, `call`, `run`, `let`, `for`, `in`, `do`, `return`, `if`,
//! `then` and `else` are words of functions and programs, and `true` and
//! `false` are truth values there. The start symbols of expressions,
//! conditions, bindings, scopes and literals read the first twelve as names,
//! and `input` the other two as well. The outcomes and the work below were
//! measured on `kalyx@0b7154792`, whose grammar had neither functions nor
//! programs, so they show that the addition changed nothing for these inputs.
//! They are not to be updated for a change of the grammar.

use super::parser::read_literal;
use super::tests::context;
use super::tree::{SyntaxLiteral, SyntaxShape, text_at};
use super::{parse, parse_binding, parse_condition, parse_scope};
use crate::term::Term;
use crate::{ErrorKind, FaultKind, Span};

/// The names of the symbols of `term`, in order, and its display text.
fn shown(term: &Term) -> (Vec<String>, String) {
    let names = term.free_symbols(&mut context()).unwrap();
    (names, term.display(&mut context()).unwrap())
}

/// Expressions with the names of their symbols, their display text and the
/// work of `parse`.
const EXPRESSIONS: [(&str, &[&str], &str, u64); 18] = [
    (
        "fn + program + let + for + in + do + return + if + then + else + call",
        &[
            "call", "do", "else", "fn", "for", "if", "in", "let", "program", "return", "then",
        ],
        "call + do + else + fn + for + if + in + let + program + return + then",
        404,
    ),
    ("fn", &["fn"], "fn", 8),
    ("program", &["program"], "program", 18),
    ("call", &["call"], "call", 12),
    ("let", &["let"], "let", 10),
    ("for", &["for"], "for", 10),
    ("in", &["in"], "in", 8),
    ("do", &["do"], "do", 8),
    ("return", &["return"], "return", 16),
    ("if", &["if"], "if", 8),
    ("then", &["then"], "then", 12),
    ("else", &["else"], "else", 12),
    ("true", &["true"], "true", 12),
    ("false", &["false"], "false", 14),
    ("let + 1", &["let"], "1 + let", 28),
    ("for * x", &["for", "x"], "for*x", 35),
    ("fn + 1", &["fn"], "1 + fn", 26),
    ("run", &["run"], "run", 10),
];

#[test]
fn the_words_of_programs_are_symbols_of_an_expression() {
    for (source, names, display, work) in EXPRESSIONS {
        let c = &mut context();
        let term = parse(source, c).unwrap();
        assert_eq!(c.work_used(), work, "{source}");
        let (found, text) = shown(&term);
        assert_eq!(found, names, "{source}");
        assert_eq!(text, display, "{source}");
    }
}

#[test]
fn the_words_of_programs_are_names_of_conditions_bindings_and_scopes() {
    let c = &mut context();
    let condition = parse_condition("call == 1", c).unwrap();
    assert_eq!(c.work_used(), 26);
    let (names, text) = shown(&condition);
    assert_eq!(
        (names, text.as_str()),
        (vec!["call".to_owned()], "call == 1")
    );

    let c = &mut context();
    let (name, value) = parse_binding("let = for + 1", c).unwrap();
    assert_eq!(c.work_used(), 37);
    assert_eq!(name, "let");
    let (names, text) = shown(&value);
    assert_eq!((names, text.as_str()), (vec!["for".to_owned()], "1 + for"));

    let c = &mut context();
    let scope = parse_scope("for: real, in: integer", c).unwrap();
    assert_eq!(c.work_used(), 34);
    assert_eq!(
        scope.format_scope(&mut context()).unwrap(),
        "for: real, in: integer"
    );
}

#[test]
fn the_words_of_programs_are_symbols_of_a_literal() {
    let source = "[let, for, program]";
    let c = &mut context();
    let tree = read_literal(source, c).unwrap();
    assert_eq!(c.work_used(), 24);
    let [first, second, third, root] = &tree.nodes[..] else {
        panic!("three elements and their list: {tree:?}");
    };
    for (node, name) in [(first, "let"), (second, "for"), (third, "program")] {
        assert!(matches!(node.shape, SyntaxShape::Symbol), "{name}");
        assert_eq!(text_at(source, node.range).unwrap(), name);
    }
    let SyntaxShape::Literal(SyntaxLiteral::List(elements)) = &root.shape else {
        panic!("a list: {root:?}");
    };
    assert_eq!(elements, &[0, 1, 2]);
    assert_eq!((root.range.start, root.range.end), (0, 19));
}

// None of the words is a function, and an expression calls no command.
#[test]
fn the_words_of_programs_head_no_call_of_an_expression() {
    for (source, start, end, work) in [
        ("let(1)", 0, 3, 4),
        ("fn(x)", 0, 2, 3),
        ("call(1)", 0, 4, 5),
        ("run(1)", 0, 3, 4),
        ("run iter-range(0, 3)", 4, 8, 9),
    ] {
        let c = &mut context();
        let error = parse(source, c).unwrap_err();
        assert_eq!(
            error.kind(),
            ErrorKind::Fault(FaultKind::Syntax),
            "{source}"
        );
        assert_eq!(error.span(), Span::new(start, end), "{source}");
        assert_eq!(c.work_used(), work, "{source}");
    }
}
