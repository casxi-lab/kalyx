//! Unit tests of the start symbols of user functions, programs and calls and
//! of the table of user functions: the examples of the grammar with their
//! trees and errors, the places where the words of programs are names, the
//! built-in names, the names that hide functions of the table, the commands
//! that a program may run, and the levels, the nodes and the charges.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::atomic::Ordering;

use super::literal_tests::{cancelled_after, node_text, place};
use super::tests::{context, held_nodes};
use super::tree::program::{
    SyntaxCommandOperand, SyntaxFunctionBody, SyntaxProgramCondition, SyntaxProgramShape,
    SyntaxProgramTree, SyntaxProgramValue,
};
use super::tree::{SyntaxRange, SyntaxTree, text_at};
use super::{
    UserCallTable, build, read_call_tree, read_program_tree, read_tree, read_tree_with_calls,
    read_user_function_tree,
};
use crate::context::{CancelFlag, Storage};
use crate::registry;
use crate::test_support::Sequence;
use crate::{Context, Error, ErrorKind, FaultKind, LimitAmount, LimitField, LimitId, Limits};

use FaultKind::{InvalidBinding, Syntax, Unsupported};
use Start::{Call, Expression, Function, Program};

// ---------------------------------------------------------------------------
// Helpers

/// The start symbols that read a table of user functions: `input`, `fn_input`,
/// `program_input` and `call_input`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Start {
    Expression,
    Function,
    Program,
    Call,
}

/// The names and arities of a table of user functions.
type Calls = &'static [(&'static str, usize)];

const NONE: Calls = &[];

/// An input that is read, with its tree as text.
type Read = (Start, Calls, &'static str, &'static str);

/// An input that is refused, with the kind and the place of the error.
type Refused = (Start, Calls, &'static str, FaultKind, usize, usize);

/// The tree that a start symbol gives.
#[derive(Debug)]
enum Tree {
    Expression(SyntaxTree),
    Program(SyntaxProgramTree),
}

fn table(calls: &[(&str, usize)]) -> UserCallTable {
    let mut table = UserCallTable::new();
    for (name, arity) in calls {
        table.insert(name, *arity);
    }
    table
}

fn read_with(
    start: Start,
    calls: &UserCallTable,
    source: &str,
    context: &mut Context,
) -> crate::Result<Tree> {
    match start {
        Expression => read_tree_with_calls(source, calls, context).map(Tree::Expression),
        Function => read_user_function_tree(source, calls, context).map(Tree::Program),
        Program => read_program_tree(source, calls, context).map(Tree::Program),
        Call => read_call_tree(source, calls, context).map(Tree::Program),
    }
}

/// The tree of `source` as text, or the kind and the place of its error.
fn outcome(
    start: Start,
    calls: &UserCallTable,
    source: &str,
) -> Result<String, (ErrorKind, usize, usize)> {
    match read_with(start, calls, source, &mut context()) {
        Ok(tree) => {
            check_nodes(source, &tree);
            Ok(shown(source, &tree))
        }
        Err(error) => Err(place(&error)),
    }
}

fn check_read(cases: &[Read]) {
    for (start, calls, source, tree) in cases {
        let read = outcome(*start, &table(calls), source);
        assert_eq!(read.as_deref(), Ok(*tree), "{source}");
    }
}

fn check_refused(cases: &[Refused]) {
    for (start, calls, source, kind, from, to) in cases {
        let read = outcome(*start, &table(calls), source);
        let expected = (ErrorKind::Fault(*kind), *from, *to);
        assert_eq!(read, Err(expected), "{source}");
    }
}

/// The tree as text: the kind and the range of every node, with the names, the
/// values and the nodes that it holds. A value of a program is written as its
/// node.
fn shown(source: &str, tree: &Tree) -> String {
    match tree {
        Tree::Expression(tree) => node_text(source, &tree.nodes, tree.nodes.len() - 1),
        Tree::Program(tree) => program_text(source, tree, tree.nodes.len() - 1),
    }
}

fn program_text(source: &str, tree: &SyntaxProgramTree, index: usize) -> String {
    let node = &tree.nodes[index];
    let range = format!("{}..{}", node.range.start, node.range.end);
    let name = |range: &SyntaxRange| text_at(source, *range).unwrap().to_owned();
    let program = |index: &usize| program_text(source, tree, *index);
    let expression = |index: &usize| node_text(source, &tree.expressions.nodes, *index);
    let value = |value: &SyntaxProgramValue| match value {
        SyntaxProgramValue::Expression(index) => expression(index),
        SyntaxProgramValue::Form(index) => program(index),
    };
    match &node.shape {
        SyntaxProgramShape::Expression(held) => format!("value {range} [{}]", value(held)),
        SyntaxProgramShape::Let {
            name: bound,
            value: held,
        } => {
            format!("let {} {range} [{}]", name(bound), value(held))
        }
        SyntaxProgramShape::Return(held) => format!("return {range} [{}]", value(held)),
        SyntaxProgramShape::Function {
            name: function,
            parameters,
            body,
        } => {
            let parameters: Vec<String> = parameters.iter().map(name).collect();
            let body = match body {
                SyntaxFunctionBody::Immediate(index) => format!("= [{}]", expression(index)),
                SyntaxFunctionBody::Delayed(index) => format!(":= [{}]", program(index)),
            };
            let head = name(function);
            format!("fn {head}({}) {range} {body}", parameters.join(", "))
        }
        SyntaxProgramShape::For {
            variable,
            source: held,
            body,
        } => {
            let (held, body) = (value(held), program(body));
            format!("for {} {range} [{held}, {body}]", name(variable))
        }
        SyntaxProgramShape::If {
            condition,
            then_block,
            else_block,
        } => {
            let condition = match condition {
                SyntaxProgramCondition::Condition(index) => {
                    format!("cond {range} [{}", expression(index))
                }
                SyntaxProgramCondition::Value(held) => format!("value {range} [{}", value(held)),
            };
            let blocks = (program(then_block), program(else_block));
            format!("if {condition}, {}, {}]", blocks.0, blocks.1)
        }
        SyntaxProgramShape::Block(statements) => {
            let statements: Vec<String> = statements.iter().map(program).collect();
            format!("block {range} [{}]", statements.join(", "))
        }
        SyntaxProgramShape::CallForm {
            name: function,
            arguments,
        } => {
            let arguments: Vec<String> = arguments.iter().map(value).collect();
            let head = name(function);
            format!("call form {head} {range} [{}]", arguments.join(", "))
        }
        SyntaxProgramShape::Command {
            name: command,
            operands,
        } => {
            let operand = |operand: &SyntaxCommandOperand| match operand {
                SyntaxCommandOperand::Value(held) => value(held),
                SyntaxCommandOperand::Word(word) => {
                    format!("word {} {}..{}", name(word), word.start, word.end)
                }
            };
            let operands: Vec<String> = operands.iter().map(operand).collect();
            format!("run {} {range} [{}]", name(command), operands.join(", "))
        }
    }
}

/// Checks that every node comes after the nodes that it holds, that every
/// node but the root is held once, and that the root is the last node.
fn check_nodes(source: &str, tree: &Tree) {
    let (program, expressions) = match tree {
        Tree::Expression(tree) => {
            super::tests::check_postorder(source, &tree.nodes);
            return;
        }
        Tree::Program(tree) => (&tree.nodes, &tree.expressions.nodes),
    };
    let mut held = vec![0_u32; program.len()];
    let mut roots = Vec::new();
    for (index, node) in program.iter().enumerate() {
        let mut nodes = Vec::new();
        let mut value = |value: &SyntaxProgramValue| match value {
            SyntaxProgramValue::Expression(root) => roots.push(*root),
            SyntaxProgramValue::Form(node) => nodes.push(*node),
        };
        match &node.shape {
            SyntaxProgramShape::Expression(held)
            | SyntaxProgramShape::Let { value: held, .. }
            | SyntaxProgramShape::Return(held) => value(held),
            SyntaxProgramShape::Function { body, .. } => match body {
                SyntaxFunctionBody::Immediate(root) => roots.push(*root),
                SyntaxFunctionBody::Delayed(block) => nodes.push(*block),
            },
            SyntaxProgramShape::For { source, body, .. } => {
                value(source);
                nodes.push(*body);
            }
            SyntaxProgramShape::If {
                condition,
                then_block,
                else_block,
            } => {
                match condition {
                    SyntaxProgramCondition::Condition(root) => roots.push(*root),
                    SyntaxProgramCondition::Value(held) => value(held),
                }
                nodes.extend([*then_block, *else_block]);
            }
            SyntaxProgramShape::Block(statements) => {
                assert!(!statements.is_empty(), "{source}");
                nodes.extend(statements);
            }
            SyntaxProgramShape::CallForm { arguments, .. } => arguments.iter().for_each(value),
            SyntaxProgramShape::Command { operands, .. } => {
                for operand in operands {
                    if let SyntaxCommandOperand::Value(held) = operand {
                        value(held);
                    }
                }
            }
        }
        for node in nodes {
            assert!(node < index, "{source}");
            held[node] += 1;
        }
    }
    for (index, count) in held.iter().enumerate() {
        assert_eq!(*count, u32::from(index != program.len() - 1), "{source}");
    }
    let mut held = held_nodes(source, expressions);
    for root in roots {
        held[root] += 1;
    }
    assert!(held.iter().all(|count| *count == 1), "{source}");
}

// ---------------------------------------------------------------------------
// The examples of the grammar

/// The positive examples of the productions, each with its tree.
const TREES: [(&str, Start, Calls, &str, &str); 49] = [
    (
        "fn_input",
        Function,
        NONE,
        "fn sq(x) = x^2",
        "fn sq(x) 0..14 = [power 11..14 [symbol x 11..12, number 2 13..14]]",
    ),
    (
        "fn_input",
        Function,
        NONE,
        "fn step(x) := { return x + 1 }",
        "fn step(x) 0..30 := [block 14..30 [return 16..28 [sum 23..28 [symbol x 23..24, + number 1 27..28]]]]",
    ),
    (
        "program_input",
        Program,
        NONE,
        "program { let x = 1; return x + 2 }",
        "block 8..35 [let x 10..19 [number 1 18..19], return 21..33 [sum 28..33 [symbol x 28..29, + number 2 32..33]]]",
    ),
    (
        "program_input",
        Program,
        NONE,
        "{ return 42 }",
        "block 0..13 [return 2..11 [number 42 9..11]]",
    ),
    (
        "call_input",
        Call,
        NONE,
        "call sq(3)",
        "call form sq 0..10 [number 3 8..9]",
    ),
    (
        "call_input",
        Call,
        NONE,
        "call mix(1, call sq(2))",
        "call form mix 0..23 [number 1 9..10, call form sq 12..22 [number 2 20..21]]",
    ),
    (
        "user_call",
        Expression,
        &[("f", 2), ("c", 0)],
        "f(x, 1)",
        "user f 0..7 [symbol x 2..3, number 1 5..6]",
    ),
    (
        "user_call",
        Expression,
        &[("f", 2), ("c", 0)],
        "c()",
        "user c 0..3 []",
    ),
    (
        "fn_def",
        Function,
        NONE,
        "fn f(x) = x + 1",
        "fn f(x) 0..15 = [sum 10..15 [symbol x 10..11, + number 1 14..15]]",
    ),
    (
        "fn_def",
        Function,
        NONE,
        "fn g() := { return 0 }",
        "fn g() 0..22 := [block 10..22 [return 12..20 [number 0 19..20]]]",
    ),
    (
        "fn_def",
        Function,
        NONE,
        "fn h(x, y) := { let z = x + y; return z }",
        "fn h(x, y) 0..41 := [block 14..41 [let z 16..29 [sum 24..29 [symbol x 24..25, + symbol y 28..29]], return 31..39 [symbol z 38..39]]]",
    ),
    (
        "param_list",
        Function,
        NONE,
        "fn f(x) = 1",
        "fn f(x) 0..11 = [number 1 10..11]",
    ),
    (
        "param_list",
        Function,
        NONE,
        "fn f(x, y, z) = 1",
        "fn f(x, y, z) 0..17 = [number 1 16..17]",
    ),
    (
        "block",
        Program,
        NONE,
        "{ 1 }",
        "block 0..5 [value 2..3 [number 1 2..3]]",
    ),
    (
        "block",
        Program,
        NONE,
        "{ let x = 2; return x * x }",
        "block 0..27 [let x 2..11 [number 2 10..11], return 13..25 [product 20..25 [symbol x 20..21, * symbol x 24..25]]]",
    ),
    (
        "stmt",
        Program,
        NONE,
        "{ let x = 1 }",
        "block 0..13 [let x 2..11 [number 1 10..11]]",
    ),
    (
        "stmt",
        Program,
        NONE,
        "{ return x }",
        "block 0..12 [return 2..10 [symbol x 9..10]]",
    ),
    (
        "stmt",
        Program,
        NONE,
        "{ x + 1 }",
        "block 0..9 [value 2..7 [sum 2..7 [symbol x 2..3, + number 1 6..7]]]",
    ),
    (
        "let_stmt",
        Program,
        NONE,
        "{ let a = 1 + 2 }",
        "block 0..17 [let a 2..15 [sum 10..15 [number 1 10..11, + number 2 14..15]]]",
    ),
    (
        "let_stmt",
        Program,
        NONE,
        "{ let m = {true: 1} }",
        "block 0..21 [let m 2..19 [map 10..19 [{11..18 truth true 11..15: number 1 17..18}]]]",
    ),
    (
        "for_stmt",
        Program,
        NONE,
        "{ for x in [1, 2, 3] do { x + 1 } }",
        "block 0..35 [for x 2..33 [list 11..20 [number 1 12..13, number 2 15..16, number 3 18..19], block 24..33 [value 26..31 [sum 26..31 [symbol x 26..27, + number 1 30..31]]]]]",
    ),
    (
        "for_stmt",
        Program,
        NONE,
        "{ for k in list(1, 2) do { let y = k; y } }",
        "block 0..43 [for k 2..41 [list 11..21 [number 1 16..17, number 2 19..20], block 25..41 [let y 27..36 [symbol k 35..36], value 38..39 [symbol y 38..39]]]]",
    ),
    (
        "return_stmt",
        Program,
        NONE,
        "{ return x + 1 }",
        "block 0..16 [return 2..14 [sum 9..14 [symbol x 9..10, + number 1 13..14]]]",
    ),
    (
        "return_stmt",
        Program,
        NONE,
        "{ return call f(2) }",
        "block 0..20 [return 2..18 [call form f 9..18 [number 2 16..17]]]",
    ),
    (
        "if_stmt",
        Program,
        NONE,
        "{ if x == 0 then { 1 } else { 2 } }",
        "block 0..35 [if cond 2..33 [comparison 5..11 [symbol x 5..6, number 0 10..11], block 17..22 [value 19..20 [number 1 19..20]], block 28..33 [value 30..31 [number 2 30..31]]]]",
    ),
    (
        "if_stmt",
        Program,
        NONE,
        "{ if true then { return 1 } else { return 0 } }",
        "block 0..47 [if cond 2..45 [condition true 5..9, block 15..27 [return 17..25 [number 1 24..25]], block 33..45 [return 35..43 [number 0 42..43]]]]",
    ),
    ("call_form", Call, NONE, "call f()", "call form f 0..8 []"),
    (
        "call_form",
        Call,
        NONE,
        "call g(1, call f(2))",
        "call form g 0..20 [number 1 7..8, call form f 10..19 [number 2 17..18]]",
    ),
    (
        "prog_expr",
        Program,
        NONE,
        "{ call f(x) }",
        "block 0..13 [value 2..11 [call form f 2..11 [symbol x 9..10]]]",
    ),
    (
        "prog_expr",
        Program,
        NONE,
        "{ [1, 2] }",
        "block 0..10 [value 2..8 [list 2..8 [number 1 3..4, number 2 6..7]]]",
    ),
    (
        "prog_expr",
        Program,
        NONE,
        "{ x + 1 }",
        "block 0..9 [value 2..7 [sum 2..7 [symbol x 2..3, + number 1 6..7]]]",
    ),
    (
        "prog_cond",
        Program,
        NONE,
        "{ if x == 0 then { 1 } else { 2 } }",
        "block 0..35 [if cond 2..33 [comparison 5..11 [symbol x 5..6, number 0 10..11], block 17..22 [value 19..20 [number 1 19..20]], block 28..33 [value 30..31 [number 2 30..31]]]]",
    ),
    (
        "prog_cond",
        Program,
        NONE,
        "{ if and(x > 0, is_integer(x)) then { 1 } else { 2 } }",
        "block 0..54 [if cond 2..52 [and 5..30 [comparison 9..14 [symbol x 9..10, number 0 13..14], predicate 16..29 [symbol x 27..28]], block 36..41 [value 38..39 [number 1 38..39]], block 47..52 [value 49..50 [number 2 49..50]]]]",
    ),
    (
        "prog_cond",
        Program,
        NONE,
        "{ if call pred(x) then { 1 } else { 2 } }",
        "block 0..41 [if value 2..39 [call form pred 5..17 [symbol x 15..16], block 23..28 [value 25..26 [number 1 25..26]], block 34..39 [value 36..37 [number 2 36..37]]]]",
    ),
    (
        "lit_condition",
        Program,
        NONE,
        "{ if true then { 1 } else { 2 } }",
        "block 0..33 [if cond 2..31 [condition true 5..9, block 15..20 [value 17..18 [number 1 17..18]], block 26..31 [value 28..29 [number 2 28..29]]]]",
    ),
    (
        "lit_condition",
        Program,
        NONE,
        "{ if not(x == 0) then { 1 } else { 2 } }",
        "block 0..40 [if cond 2..38 [not 5..16 [comparison 9..15 [symbol x 9..10, number 0 14..15]], block 22..27 [value 24..25 [number 1 24..25]], block 33..38 [value 35..36 [number 2 35..36]]]]",
    ),
    (
        "lit_condition",
        Program,
        NONE,
        r#"{ if defined("a") then { 1 } else { 2 } }"#,
        r#"block 0..41 [if cond 2..39 [defined 5..17 [text "a" 13..16], block 23..28 [value 25..26 [number 1 25..26]], block 34..39 [value 36..37 [number 2 36..37]]]]"#,
    ),
    (
        "lit_condition",
        Program,
        NONE,
        "{ if [1, 2] == list(1, 2) then { 1 } else { 2 } }",
        "block 0..49 [if cond 2..47 [comparison 5..25 [list 5..11 [number 1 6..7, number 2 9..10], list 15..25 [number 1 20..21, number 2 23..24]], block 31..36 [value 33..34 [number 1 33..34]], block 42..47 [value 44..45 [number 2 44..45]]]]",
    ),
    (
        "user_call",
        Program,
        &[("f", 2)],
        "{ f(1, 2) }",
        "block 0..11 [value 2..9 [user f 2..9 [number 1 4..5, number 2 7..8]]]",
    ),
    (
        "prog_expr",
        Program,
        NONE,
        "{ return run col-len(s) }",
        "block 0..25 [return 2..23 [run col-len 9..23 [symbol s 21..22]]]",
    ),
    (
        "command_form",
        Program,
        NONE,
        "{ run iter-range(0, 3) }",
        "block 0..24 [value 2..22 [run iter-range 2..22 [number 0 17..18, number 3 20..21]]]",
    ),
    (
        "command_form",
        Program,
        NONE,
        "{ run col-elem(run iter-collect(s), 0) }",
        "block 0..40 [value 2..38 [run col-elem 2..38 [run iter-collect 15..34 [symbol s 32..33], number 0 36..37]]]",
    ),
    (
        "command_form",
        Program,
        NONE,
        "{ run iter-product() }",
        "block 0..22 [value 2..20 [run iter-product 2..20 []]]",
    ),
    (
        "command_name",
        Program,
        NONE,
        "{ run col-len(s) }",
        "block 0..18 [value 2..16 [run col-len 2..16 [symbol s 14..15]]]",
    ),
    (
        "command_name",
        Program,
        NONE,
        "{ run precision(40, nearest) }",
        "block 0..30 [value 2..28 [run precision 2..28 [number 40 16..18, word nearest 20..27]]]",
    ),
    (
        "command_operand",
        Program,
        NONE,
        "{ run iter-map(s, inc) }",
        "block 0..24 [value 2..22 [run iter-map 2..22 [symbol s 15..16, symbol inc 18..21]]]",
    ),
    (
        "command_operand",
        Program,
        NONE,
        "{ run approx(sin(t), call f(8)) }",
        "block 0..33 [value 2..31 [run approx 2..31 [call sin 13..19 [symbol t 17..18], call form f 21..30 [number 8 28..29]]]]",
    ),
    (
        "operand_word",
        Program,
        NONE,
        "{ run col-field(r, then) }",
        "block 0..26 [value 2..24 [run col-field 2..24 [symbol r 16..17, word then 19..23]]]",
    ),
    (
        "operand_word",
        Program,
        NONE,
        "{ run precision(8, down) }",
        "block 0..26 [value 2..24 [run precision 2..24 [number 8 16..17, word down 19..23]]]",
    ),
];

/// The negative examples of the productions, each with its error.
const ERRORS: [(&str, Start, Calls, &str, FaultKind, usize, usize); 57] = [
    (
        "fn_input",
        Function,
        NONE,
        "fn sin(x) = x",
        InvalidBinding,
        3,
        6,
    ),
    (
        "fn_input",
        Function,
        NONE,
        "fn pi(x) = x",
        Unsupported,
        3,
        5,
    ),
    ("program_input", Program, NONE, "{}", Syntax, 1, 2),
    ("program_input", Program, NONE, "program 1", Syntax, 8, 9),
    ("call_input", Call, NONE, "call sq; 3", Syntax, 7, 8),
    ("call_input", Call, NONE, "call sq(3,)", Syntax, 10, 11),
    (
        "user_call",
        Expression,
        &[("f", 2), ("c", 0)],
        "f(x)",
        Syntax,
        0,
        4,
    ),
    (
        "user_call",
        Expression,
        &[("f", 2), ("c", 0)],
        "unknown_fn(1)",
        Syntax,
        0,
        10,
    ),
    (
        "fn_def",
        Function,
        NONE,
        "fn f(x) = { return x }",
        Syntax,
        10,
        11,
    ),
    ("fn_def", Function, NONE, "fn f(x) := x + 1", Syntax, 11, 12),
    (
        "fn_def",
        Function,
        NONE,
        "fn root(x) = x",
        InvalidBinding,
        3,
        7,
    ),
    (
        "fn_def",
        Function,
        NONE,
        "fn list(x) = x",
        InvalidBinding,
        3,
        7,
    ),
    (
        "fn_def",
        Function,
        NONE,
        "fn not(x) = x",
        InvalidBinding,
        3,
        6,
    ),
    (
        "param_list",
        Function,
        NONE,
        "fn f(x, x) = x",
        InvalidBinding,
        8,
        9,
    ),
    ("param_list", Function, NONE, "fn f(x,) = x", Syntax, 7, 8),
    (
        "param_list",
        Function,
        NONE,
        "fn f(pi) = 1",
        Unsupported,
        5,
        7,
    ),
    (
        "param_list",
        Function,
        NONE,
        "fn f(f) = f",
        InvalidBinding,
        5,
        6,
    ),
    ("block", Program, NONE, "{}", Syntax, 1, 2),
    ("block", Program, NONE, "{ 1; }", Syntax, 5, 6),
    ("block", Program, NONE, "{ 1;; 2 }", Syntax, 4, 5),
    ("block", Program, NONE, "{ 1 | 2 }", Syntax, 4, 5),
    ("stmt", Program, NONE, "{ return 1; 2 }", Syntax, 10, 11),
    (
        "stmt",
        Program,
        NONE,
        "{ if x == 0 then { 1 } else { 2 }; 3 }",
        Syntax,
        33,
        34,
    ),
    (
        "let_stmt",
        Program,
        NONE,
        "{ let pi = 1 }",
        Unsupported,
        6,
        8,
    ),
    ("let_stmt", Program, NONE, "{ let a := 1 }", Syntax, 8, 10),
    ("let_stmt", Program, NONE, "{ let a = }", Syntax, 10, 11),
    (
        "for_stmt",
        Program,
        NONE,
        "{ for pi in [1] do { 1 } }",
        Unsupported,
        6,
        8,
    ),
    (
        "for_stmt",
        Program,
        NONE,
        "{ for x in [1] { 1 } }",
        Syntax,
        15,
        16,
    ),
    (
        "for_stmt",
        Program,
        NONE,
        "{ for x in [1] do 1 }",
        Syntax,
        18,
        19,
    ),
    ("return_stmt", Program, NONE, "{ return }", Syntax, 9, 10),
    (
        "return_stmt",
        Program,
        NONE,
        "{ return 1; return 2 }",
        Syntax,
        10,
        11,
    ),
    (
        "if_stmt",
        Program,
        NONE,
        "{ if-zero x then { 1 } else { 2 } }",
        Syntax,
        10,
        11,
    ),
    (
        "if_stmt",
        Program,
        NONE,
        "{ if (x == 0) then { 1 } else { 2 } }",
        Syntax,
        8,
        10,
    ),
    (
        "if_stmt",
        Program,
        NONE,
        "{ if x == 0 then { 1 } }",
        Syntax,
        23,
        24,
    ),
    ("call_form", Call, NONE, "call f; 1", Syntax, 6, 7),
    ("call_form", Call, NONE, "call 1(2)", Syntax, 5, 6),
    ("call_form", Call, NONE, "call f(1,)", Syntax, 9, 10),
    (
        "prog_expr",
        Program,
        NONE,
        "{ return let x = 1 }",
        Syntax,
        13,
        14,
    ),
    (
        "prog_expr",
        Program,
        NONE,
        "{ return r.field }",
        Syntax,
        10,
        16,
    ),
    (
        "prog_cond",
        Program,
        NONE,
        "{ if (x == 0) then { 1 } else { 2 } }",
        Syntax,
        8,
        10,
    ),
    (
        "prog_cond",
        Program,
        NONE,
        "{ if 0 < x < 1 then { 1 } else { 2 } }",
        Syntax,
        11,
        12,
    ),
    (
        "lit_condition",
        Program,
        NONE,
        "{ if (x == 0) then { 1 } else { 2 } }",
        Syntax,
        8,
        10,
    ),
    (
        "lit_condition",
        Program,
        NONE,
        "{ if is_prime(x) then { 1 } else { 2 } }",
        Syntax,
        5,
        13,
    ),
    (
        "lit_condition",
        Program,
        NONE,
        "{ if and(true) then { 1 } else { 2 } }",
        Syntax,
        5,
        14,
    ),
    (
        "prog_expr",
        Program,
        NONE,
        "{ return (run col-len(s)) }",
        Syntax,
        14,
        17,
    ),
    (
        "command_form",
        Program,
        NONE,
        "{ run iter-range 0; 3 }",
        Syntax,
        6,
        10,
    ),
    (
        "command_form",
        Program,
        NONE,
        "{ run iter-range(0,) }",
        Syntax,
        19,
        20,
    ),
    (
        "command_form",
        Program,
        NONE,
        "{ run iter-range(0) }",
        Syntax,
        6,
        19,
    ),
    (
        "command_form",
        Program,
        NONE,
        "{ 1 + run col-len(s) }",
        Syntax,
        10,
        13,
    ),
    (
        "command_name",
        Program,
        NONE,
        "{ run simplify(x) }",
        Unsupported,
        6,
        14,
    ),
    (
        "command_name",
        Program,
        NONE,
        "{ run iter - range(0, 3) }",
        Syntax,
        6,
        10,
    ),
    ("command_name", Program, NONE, "{ run 1(2) }", Syntax, 6, 7),
    (
        "command_operand",
        Program,
        NONE,
        "{ run col-len({ 1 }) }",
        Syntax,
        18,
        19,
    ),
    (
        "command_operand",
        Program,
        NONE,
        "{ run col-len(let x = 1) }",
        Syntax,
        18,
        19,
    ),
    (
        "operand_word",
        Program,
        NONE,
        r#"{ run col-field(r, "x") }"#,
        Syntax,
        19,
        22,
    ),
    (
        "operand_word",
        Program,
        NONE,
        "{ run precision(8, closest) }",
        Syntax,
        19,
        26,
    ),
    (
        "operand_word",
        Program,
        NONE,
        "{ run col-field(r, run col-len(s)) }",
        Syntax,
        23,
        26,
    ),
];

/// The productions of user functions, programs, calls and commands.
const PRODUCTIONS: [&str; 20] = [
    "fn_input",
    "program_input",
    "call_input",
    "user_call",
    "fn_def",
    "param_list",
    "block",
    "stmt",
    "let_stmt",
    "for_stmt",
    "return_stmt",
    "if_stmt",
    "call_form",
    "prog_expr",
    "prog_cond",
    "lit_condition",
    "command_form",
    "command_name",
    "command_operand",
    "operand_word",
];

#[test]
fn the_positive_examples_of_the_grammar_have_their_trees() {
    for (production, start, calls, source, tree) in TREES {
        let read = outcome(start, &table(calls), source);
        assert_eq!(read.as_deref(), Ok(tree), "{production}: {source}");
    }
}

#[test]
fn the_negative_examples_of_the_grammar_fail_at_their_spans() {
    for (production, start, calls, source, kind, from, to) in ERRORS {
        let read = outcome(start, &table(calls), source);
        let expected = (ErrorKind::Fault(kind), from, to);
        assert_eq!(read, Err(expected), "{production}: {source}");
    }
}

#[test]
fn every_production_has_two_examples_of_each_sort() {
    let mut examples: BTreeMap<&str, (u32, u32)> = BTreeMap::new();
    for (production, ..) in TREES {
        examples.entry(production).or_default().0 += 1;
    }
    for (production, ..) in ERRORS {
        examples.entry(production).or_default().1 += 1;
    }
    for production in PRODUCTIONS {
        let (positive, negative) = examples.remove(production).unwrap_or_default();
        assert!(positive >= 2 && negative >= 2, "{production}");
    }
    assert!(examples.is_empty(), "{examples:?}");
}

// ---------------------------------------------------------------------------
// The places of the words of programs

/// Words where they are names, or words of a program in a place of their own.
const PLACES: [Read; 30] = [
    (
        Program,
        NONE,
        "{ (let) + 1 }",
        "block 0..13 [value 2..11 [sum 2..11 [symbol let 3..6, + number 1 10..11]]]",
    ),
    (
        Program,
        NONE,
        "{ in }",
        "block 0..6 [value 2..4 [symbol in 2..4]]",
    ),
    (
        Program,
        NONE,
        "{ call }",
        "block 0..8 [value 2..6 [symbol call 2..6]]",
    ),
    (
        Program,
        NONE,
        "{ call + 1 }",
        "block 0..12 [value 2..10 [sum 2..10 [symbol call 2..6, + number 1 9..10]]]",
    ),
    (
        Program,
        NONE,
        "{ program }",
        "block 0..11 [value 2..9 [symbol program 2..9]]",
    ),
    (
        Program,
        NONE,
        "{ for in in in do { in } }",
        "block 0..26 [for in 2..24 [symbol in 12..14, block 18..24 [value 20..22 [symbol in 20..22]]]]",
    ),
    (
        Program,
        NONE,
        "{ if then == 1 then { then } else { else } }",
        "block 0..44 [if cond 2..42 [comparison 5..14 [symbol then 5..9, number 1 13..14], block 20..28 [value 22..26 [symbol then 22..26]], block 34..42 [value 36..40 [symbol else 36..40]]]]",
    ),
    (
        Program,
        NONE,
        "{ let then = 1; then }",
        "block 0..22 [let then 2..14 [number 1 13..14], value 16..20 [symbol then 16..20]]",
    ),
    (
        Program,
        NONE,
        "{ if x then { 1 } else { 2 } }",
        "block 0..30 [if value 2..28 [symbol x 5..6, block 12..17 [value 14..15 [number 1 14..15]], block 23..28 [value 25..26 [number 2 25..26]]]]",
    ),
    (
        Program,
        NONE,
        "{ if x + y then { 1 } else { 2 } }",
        "block 0..34 [if value 2..32 [sum 5..10 [symbol x 5..6, + symbol y 9..10], block 16..21 [value 18..19 [number 1 18..19]], block 27..32 [value 29..30 [number 2 29..30]]]]",
    ),
    (
        Program,
        NONE,
        "{ if sin(x) then { 1 } else { 2 } }",
        "block 0..35 [if value 2..33 [call sin 5..11 [symbol x 9..10], block 17..22 [value 19..20 [number 1 19..20]], block 28..33 [value 30..31 [number 2 30..31]]]]",
    ),
    (
        Program,
        NONE,
        "{ if (true) then { 1 } else { 2 } }",
        "block 0..35 [if value 2..33 [truth true 6..10, block 17..22 [value 19..20 [number 1 19..20]], block 28..33 [value 30..31 [number 2 30..31]]]]",
    ),
    (
        Program,
        NONE,
        "{ if (true) == x then { 1 } else { 2 } }",
        "block 0..40 [if cond 2..38 [comparison 5..16 [truth true 6..10, symbol x 15..16], block 22..27 [value 24..25 [number 1 24..25]], block 33..38 [value 35..36 [number 2 35..36]]]]",
    ),
    (
        Program,
        NONE,
        "{ {a: 1} }",
        "block 0..10 [value 2..8 [record 2..8 [{3..7 a 3..4: number 1 6..7}]]]",
    ),
    (
        Program,
        NONE,
        r#"{ [1]; "a"; true }"#,
        r#"block 0..18 [value 2..5 [list 2..5 [number 1 3..4]], value 7..10 [text "a" 7..10], value 12..16 [truth true 12..16]]"#,
    ),
    (
        Function,
        NONE,
        "fn f(x) = true",
        "fn f(x) 0..14 = [symbol true 10..14]",
    ),
    (
        Function,
        NONE,
        "fn f(then) = then",
        "fn f(then) 0..17 = [symbol then 13..17]",
    ),
    (
        Program,
        NONE,
        "{ if call then { 1 } else { 2 } }",
        "block 0..33 [if value 2..31 [symbol call 5..9, block 15..20 [value 17..18 [number 1 17..18]], block 26..31 [value 28..29 [number 2 28..29]]]]",
    ),
    (
        Program,
        NONE,
        "{ run }",
        "block 0..7 [value 2..5 [symbol run 2..5]]",
    ),
    (
        Program,
        NONE,
        "{ run + 1 }",
        "block 0..11 [value 2..9 [sum 2..9 [symbol run 2..5, + number 1 8..9]]]",
    ),
    (
        Program,
        NONE,
        "{ let run = 1; run + 1 }",
        "block 0..24 [let run 2..13 [number 1 12..13], value 15..22 [sum 15..22 [symbol run 15..18, + number 1 21..22]]]",
    ),
    (
        Program,
        NONE,
        "{ for x in run do { x } }",
        "block 0..25 [for x 2..23 [symbol run 11..14, block 18..23 [value 20..21 [symbol x 20..21]]]]",
    ),
    (
        Program,
        NONE,
        "{ if run then { 1 } else { 2 } }",
        "block 0..32 [if value 2..30 [symbol run 5..8, block 14..19 [value 16..17 [number 1 16..17]], block 25..30 [value 27..28 [number 2 27..28]]]]",
    ),
    (
        Program,
        NONE,
        "{ call run(3) }",
        "block 0..15 [value 2..13 [call form run 2..13 [number 3 11..12]]]",
    ),
    (
        Program,
        NONE,
        "{ for x in call do { x } }",
        "block 0..26 [for x 2..24 [symbol call 11..15, block 19..24 [value 21..22 [symbol x 21..22]]]]",
    ),
    (
        Program,
        NONE,
        "{ let run = 1; run col-len(s) }",
        "block 0..31 [let run 2..13 [number 1 12..13], value 15..29 [run col-len 15..29 [symbol s 27..28]]]",
    ),
    (
        Program,
        NONE,
        "{ if run col-equal(a, b) then { 1 } else { 2 } }",
        "block 0..48 [if value 2..46 [run col-equal 5..24 [symbol a 19..20, symbol b 22..23], block 30..35 [value 32..33 [number 1 32..33]], block 41..46 [value 43..44 [number 2 43..44]]]]",
    ),
    (
        Program,
        NONE,
        "{ run\niter-range (0, 3) }",
        "block 0..25 [value 2..23 [run iter-range 2..23 [number 0 18..19, number 3 21..22]]]",
    ),
    (
        Function,
        NONE,
        "fn f(x) := { return run col-len(x) }",
        "fn f(x) 0..36 := [block 11..36 [return 13..34 [run col-len 20..34 [symbol x 32..33]]]]",
    ),
    (
        Call,
        NONE,
        "call f(run col-len(s), 1)",
        "call form f 0..25 [run col-len 7..21 [symbol s 19..20], number 1 23..24]",
    ),
];

/// Words and brackets out of place.
const OUT_OF_PLACE: [Refused; 34] = [
    (Program, NONE, "{ let + 1 }", Syntax, 6, 7),
    (Program, NONE, "{ call f }", Syntax, 7, 8),
    (Program, NONE, "{ call f(1) + 1 }", Syntax, 12, 13),
    (
        Program,
        NONE,
        "{ if call f(x) == 1 then { 1 } else { 2 } }",
        Syntax,
        15,
        17,
    ),
    (Program, NONE, "{ [call f(1)] }", Syntax, 8, 9),
    (Program, NONE, "{ return (call f(1)) }", Syntax, 15, 16),
    (
        Program,
        NONE,
        "{ if true == x then { 1 } else { 2 } }",
        Syntax,
        10,
        12,
    ),
    (
        Program,
        NONE,
        "{ if not(x) then { 1 } else { 2 } }",
        Syntax,
        10,
        11,
    ),
    (Program, NONE, "{ [1; 2] }", Syntax, 4, 5),
    (
        Program,
        NONE,
        "{ for x in [1] do { 1 } trailing }",
        Syntax,
        24,
        32,
    ),
    (Program, NONE, "{ for x [1] do { 1 } }", Syntax, 8, 9),
    (Program, NONE, "{ 1 --work 999 }", Syntax, 11, 14),
    (Program, NONE, "{ let y = return 1 }", Syntax, 17, 18),
    (Program, NONE, "{ 1 } 2", Syntax, 6, 7),
    (Program, NONE, "{ defined(x) }", Syntax, 2, 9),
    (Program, NONE, "{ :clear }", Syntax, 2, 3),
    (Program, NONE, r#"{ "abc }"#, Syntax, 2, 8),
    (Function, NONE, "fn f(x) = [x]", Syntax, 10, 11),
    (Function, NONE, "fn f(x) = list(x)", Syntax, 10, 14),
    (Function, NONE, "fn f(x) = 1; 2", Syntax, 11, 12),
    (Function, NONE, "fn f(x) = (x, 1)", Syntax, 12, 13),
    (Function, NONE, "fn f(x) = ()", Syntax, 11, 12),
    (Program, NONE, "{ (run f(1)) }", Syntax, 7, 8),
    (Program, NONE, "{ [run f(1)] }", Syntax, 7, 8),
    (Program, NONE, "{ run x }", Syntax, 6, 7),
    (Program, NONE, "{ let a = run\nlet b = 1 }", Syntax, 14, 17),
    (Program, NONE, "{ run (x) }", Syntax, 2, 5),
    (Program, NONE, "{ run iter- range(0, 3) }", Syntax, 6, 10),
    (Program, NONE, "{ run col-len(s) == 0 }", Syntax, 17, 19),
    (
        Program,
        NONE,
        "{ if run col-len(s) == 0 then { 1 } else { 2 } }",
        Syntax,
        20,
        22,
    ),
    (
        Program,
        NONE,
        "{ if and(run col-equal(a, b), true) then { 1 } else { 2 } }",
        Syntax,
        13,
        16,
    ),
    (Function, NONE, "fn f(x) = run col-len(x)", Syntax, 14, 17),
    (
        Program,
        NONE,
        "{ for x in run do (x) }",
        Unsupported,
        15,
        17,
    ),
    (
        Program,
        NONE,
        "{ run iter_range(0, 3) }",
        Unsupported,
        6,
        16,
    ),
];

#[test]
fn a_word_is_a_name_where_it_means_nothing() {
    check_read(&PLACES);
}

#[test]
fn a_word_out_of_place_fails_at_the_token_that_does_not_fit() {
    check_refused(&OUT_OF_PLACE);
}

// The literals that an immediate body does not read are read again after it.
#[test]
fn a_statement_after_an_immediate_function_reads_literals() {
    check_read(&[
        (
            Program,
            NONE,
            "{ fn g(x) = x; [1] }",
            "block 0..20 [fn g(x) 2..13 = [symbol x 12..13], value 15..18 [list 15..18 [number 1 16..17]]]",
        ),
        (
            Program,
            NONE,
            "{ fn g(x) = x; true }",
            "block 0..21 [fn g(x) 2..13 = [symbol x 12..13], value 15..19 [truth true 15..19]]",
        ),
    ]);
}

// A delayed body reads literals, as a program does. An immediate body reads
// none, neither inside its parentheses nor after them, so `true` is a symbol
// there, but a truth value still where a condition starts.
#[test]
fn a_delayed_body_reads_literals_and_an_immediate_body_none() {
    check_read(&[
        (
            Function,
            NONE,
            "fn f() := { [1] }",
            "fn f() 0..17 := [block 10..17 [value 12..15 [list 12..15 [number 1 13..14]]]]",
        ),
        (
            Function,
            NONE,
            "fn f() := { true }",
            "fn f() 0..18 := [block 10..18 [value 12..16 [truth true 12..16]]]",
        ),
        (
            Function,
            NONE,
            "fn f(x) = (true)",
            "fn f(x) 0..16 = [symbol true 11..15]",
        ),
        (
            Function,
            NONE,
            "fn f(x) = piecewise(true, 1, 2)",
            "fn f(x) 0..31 = [piecewise 10..31 [condition true 20..24, number 1 26..27, number 2 29..30]]",
        ),
    ]);
    check_refused(&[
        (Function, NONE, "fn f(x) = ([x])", Syntax, 11, 12),
        (Function, NONE, "fn f(x) = (x) + [1]", Syntax, 16, 17),
    ]);
}

// A call form and a command are values of a program wherever one is read.
#[test]
fn a_let_and_a_loop_take_a_call_form_or_a_command() {
    check_read(&[
        (
            Program,
            NONE,
            "{ let a = call f(1); a }",
            "block 0..24 [let a 2..19 [call form f 10..19 [number 1 17..18]], value 21..22 [symbol a 21..22]]",
        ),
        (
            Program,
            NONE,
            "{ let n = run col-len(s); n }",
            "block 0..29 [let n 2..24 [run col-len 10..24 [symbol s 22..23]], value 26..27 [symbol n 26..27]]",
        ),
        (
            Program,
            NONE,
            "{ for x in run iter-range(0, 3) do { x } }",
            "block 0..42 [for x 2..40 [run iter-range 11..31 [number 0 26..27, number 3 29..30], block 35..40 [value 37..38 [symbol x 37..38]]]]",
        ),
        (
            Program,
            NONE,
            "{ for x in call f(1) do { x } }",
            "block 0..31 [for x 2..29 [call form f 11..20 [number 1 18..19], block 24..29 [value 26..27 [symbol x 26..27]]]]",
        ),
    ]);
}

// Only the name of a function has to differ from the built-in names. A truth
// value stays one whatever a `let` binds to its name, and `call` a word.
#[test]
fn a_let_and_a_loop_bind_built_in_names_and_words() {
    check_read(&[
        (
            Program,
            NONE,
            "{ let sin = 1; sin }",
            "block 0..20 [let sin 2..13 [number 1 12..13], value 15..18 [symbol sin 15..18]]",
        ),
        (
            Program,
            NONE,
            "{ for list in [1] do { list } }",
            "block 0..31 [for list 2..29 [list 14..17 [number 1 15..16], block 21..29 [value 23..27 [symbol list 23..27]]]]",
        ),
        (
            Program,
            NONE,
            "{ let true = 1; true }",
            "block 0..22 [let true 2..14 [number 1 13..14], value 16..20 [truth true 16..20]]",
        ),
        (
            Program,
            NONE,
            "{ let call = 1; call f(2) }",
            "block 0..27 [let call 2..14 [number 1 13..14], value 16..25 [call form f 16..25 [number 2 23..24]]]",
        ),
    ]);
}

// The range of a statement holds the parentheses around its value, and that of
// an immediate function those around its body. They are no node.
#[test]
fn a_statement_holds_the_parentheses_of_its_value() {
    check_read(&[
        (
            Program,
            NONE,
            "{ return (x) }",
            "block 0..14 [return 2..12 [symbol x 10..11]]",
        ),
        (
            Program,
            NONE,
            "{ (x); 1 }",
            "block 0..10 [value 2..5 [symbol x 3..4], value 7..8 [number 1 7..8]]",
        ),
        (
            Function,
            NONE,
            "fn f(x) = (x)",
            "fn f(x) 0..13 = [symbol x 11..12]",
        ),
    ]);
}

#[test]
fn the_right_side_of_a_comparison_may_be_a_truth_value() {
    check_read(&[(
        Program,
        NONE,
        "{ if x == true then { 1 } else { 2 } }",
        "block 0..38 [if cond 2..36 [comparison 5..14 [symbol x 5..6, truth true 10..14], block 20..25 [value 22..23 [number 1 22..23]], block 31..36 [value 33..34 [number 2 33..34]]]]",
    )]);
}

// A `;` and an awaited word end every operator that is still open.
#[test]
fn the_end_of_a_value_ends_all_its_operators() {
    check_read(&[
        (
            Program,
            NONE,
            "{ 1 + x^-y; 1 }",
            "block 0..15 [value 2..10 [sum 2..10 [number 1 2..3, + power 6..10 [symbol x 6..7, negate 8..10 [symbol y 9..10]]]], value 12..13 [number 1 12..13]]",
        ),
        (
            Program,
            NONE,
            "{ for x in 1 - 2*-y do { 1 } }",
            "block 0..30 [for x 2..28 [sum 11..19 [number 1 11..12, - negate 11..19 [product 15..19 [number 2 15..16, * negate 17..19 [symbol y 18..19]]]], block 23..28 [value 25..26 [number 1 25..26]]]]",
        ),
    ]);
}

#[test]
fn the_text_of_a_string_ends_nothing_in_a_program() {
    check_read(&[(
        Program,
        NONE,
        r#"{ "a;b}|then" }"#,
        r#"block 0..15 [value 2..13 [text "a;b}|then" 2..13]]"#,
    )]);
}

// A `do` or a `then` ends a value only where a `for` or an `if` awaits it.
#[test]
fn a_word_that_nothing_awaits_ends_no_statement() {
    check_refused(&[
        (Program, NONE, "{ 1 do 2 }", Syntax, 4, 6),
        (Program, NONE, "{ let a = 1 then a }", Syntax, 12, 16),
    ]);
}

// A `-` is part of the name of a command only before a letter, a digit or `_`.
// Otherwise the name ends before it, no `(` follows, and `run` is a name.
#[test]
fn a_hyphen_joins_a_letter_or_a_digit_to_the_name_of_a_command() {
    check_refused(&[
        (Program, NONE, "{ run iter-(0) }", Syntax, 6, 10),
        (Program, NONE, "{ run iter-2(0) }", Unsupported, 6, 12),
    ]);
}

// A start symbol begins with its word, or its block, and ends with the input.
// Every token that stands for an operand in a program stands for none in an
// immediate body, where a bracket out of place is a syntax error as well. An
// input may also end where the parser looks past `call` or `run`.
#[test]
fn the_start_symbols_and_the_immediate_body_refuse_what_they_do_not_read() {
    check_refused(&[
        (Function, NONE, "", Syntax, 0, 0),
        (Function, NONE, "f(x) = x", Syntax, 0, 1),
        (Function, NONE, "fn 1(x) = x", Syntax, 3, 4),
        (Function, NONE, "fn f x = x", Syntax, 5, 6),
        (Function, NONE, "fn f(1) = x", Syntax, 5, 6),
        (Function, NONE, "fn f(x y) = x", Syntax, 7, 8),
        (Function, NONE, "fn f(x) x", Syntax, 8, 9),
        (Function, NONE, "fn f(x) == x", Syntax, 8, 10),
        (Function, NONE, "fn f() := { 1 } 2", Syntax, 16, 17),
        (Function, NONE, "fn f(x) = x)", Syntax, 11, 12),
        (Function, NONE, "fn f(x) = x == 1", Syntax, 12, 14),
        (Function, NONE, "fn f(x) = \"a\"", Syntax, 10, 13),
        (Function, NONE, "fn f(x) = (x]", Syntax, 12, 13),
        (Function, NONE, "fn f(x) = (x;", Syntax, 12, 13),
        (Program, NONE, "{ fn f(x) = (x }", Syntax, 15, 16),
        (Program, NONE, "{ fn f(x) = (x; 1) }", Syntax, 14, 15),
        (Program, NONE, "{ fn f(x) = {x} }", Syntax, 12, 13),
        (Program, NONE, "", Syntax, 0, 0),
        (Program, NONE, "1", Syntax, 0, 1),
        (Program, NONE, "program", Syntax, 7, 7),
        (Program, NONE, "program program { 1 }", Syntax, 8, 15),
        (Program, NONE, "{ 1", Syntax, 3, 3),
        (Program, NONE, "{ 1 ]", Syntax, 4, 5),
        (Program, NONE, "{ 1 )", Syntax, 4, 5),
        (Program, NONE, "{ 1, 2 }", Syntax, 3, 4),
        (Program, NONE, "{ let 1 = x }", Syntax, 6, 7),
        (Program, NONE, "{ let x = 1, 2 }", Syntax, 11, 12),
        (Program, NONE, "{ return x == 1 }", Syntax, 11, 13),
        (Program, NONE, "{ return 1; }", Syntax, 10, 11),
        (
            Program,
            NONE,
            "{ if x then { 1 } else { 2 }; }",
            Syntax,
            28,
            29,
        ),
        (Program, NONE, "{ call a-b(1) }", Syntax, 7, 8),
        (Program, NONE, "{ call", Syntax, 6, 6),
        (Program, NONE, "{ run iter-range", Syntax, 6, 10),
        (Program, NONE, "{ for 1 in l do { 1 } }", Syntax, 6, 7),
        (Program, NONE, "{ for x in l; 1 }", Syntax, 12, 13),
        (Program, NONE, "{ for x in l, { 1 } }", Syntax, 12, 13),
        (
            Program,
            NONE,
            "{ for x in call f(1) { 1 } }",
            Syntax,
            21,
            22,
        ),
        (
            Program,
            NONE,
            "{ for x in 1 + l then { 1 } }",
            Syntax,
            17,
            21,
        ),
        (Program, NONE, "{ if x do { 1 } else { 2 } }", Syntax, 7, 9),
        (Program, NONE, "{ if x; 1 }", Syntax, 6, 7),
        (Program, NONE, "{ if x == 1; 1 }", Syntax, 11, 12),
        (Program, NONE, "{ if true; 1 }", Syntax, 9, 10),
        (
            Program,
            NONE,
            "{ if x then { 1 } then { 2 } }",
            Syntax,
            18,
            22,
        ),
        (
            Program,
            NONE,
            "{ if x then { 1 } do { 2 } }",
            Syntax,
            18,
            20,
        ),
        (
            Program,
            NONE,
            "{ if (x then { 1 } else { 2 } }",
            Syntax,
            8,
            12,
        ),
        (
            Program,
            NONE,
            "{ if sin(x then { 1 } else { 2 } }",
            Syntax,
            11,
            15,
        ),
        (Program, NONE, "{ let y = [x; 1 }", Syntax, 12, 13),
        (Program, NONE, "{ call f(x; 1) }", Syntax, 10, 11),
        (Program, NONE, "{ run col-len(x; 1) }", Syntax, 15, 16),
        (Call, NONE, "", Syntax, 0, 0),
        (Call, NONE, "f(1)", Syntax, 0, 1),
        (Call, NONE, "run col-len(s)", Syntax, 0, 3),
        (Call, NONE, "call f(1) + 1", Syntax, 10, 11),
        (Call, NONE, "call f(1", Syntax, 8, 8),
        (Call, NONE, "call f(1]", Syntax, 8, 9),
    ]);
}

// ---------------------------------------------------------------------------
// The names of functions

/// The names that no user function has, each with the kind of the error of its
/// definition: the reserved names, the registered functions, the special forms
/// and the algebraic numbers, the collections, and the heads of conditions
/// with the truth values.
const BUILT_IN: [(&str, FaultKind); 38] = [
    ("pi", Unsupported),
    ("i", Unsupported),
    ("undefined", Unsupported),
    ("sin", InvalidBinding),
    ("cos", InvalidBinding),
    ("tan", InvalidBinding),
    ("asin", InvalidBinding),
    ("acos", InvalidBinding),
    ("atan", InvalidBinding),
    ("exp", InvalidBinding),
    ("log", InvalidBinding),
    ("sqrt", InvalidBinding),
    ("rootn", InvalidBinding),
    ("abs", InvalidBinding),
    ("piecewise", InvalidBinding),
    ("derivative", InvalidBinding),
    ("substitute", InvalidBinding),
    ("root", InvalidBinding),
    ("croot", InvalidBinding),
    ("list", InvalidBinding),
    ("tuple", InvalidBinding),
    ("record", InvalidBinding),
    ("map", InvalidBinding),
    ("not", InvalidBinding),
    ("and", InvalidBinding),
    ("or", InvalidBinding),
    ("defined", InvalidBinding),
    ("is_complex", InvalidBinding),
    ("is_real", InvalidBinding),
    ("is_integer", InvalidBinding),
    ("is_positive", InvalidBinding),
    ("is_negative", InvalidBinding),
    ("is_nonnegative", InvalidBinding),
    ("is_nonpositive", InvalidBinding),
    ("is_zero", InvalidBinding),
    ("is_nonzero", InvalidBinding),
    ("true", InvalidBinding),
    ("false", InvalidBinding),
];

#[test]
fn no_user_function_has_a_built_in_name() {
    for (name, kind) in BUILT_IN {
        let source = format!("fn {name}(x) = x");
        let read = outcome(Function, &table(NONE), &source);
        let expected = (ErrorKind::Fault(kind), 3, 3 + name.len());
        assert_eq!(read, Err(expected), "{source}");
    }
    check_refused(&[(Program, NONE, "{ fn sin(x) = x; 1 }", InvalidBinding, 5, 8)]);
}

#[test]
fn every_other_name_may_be_that_of_a_function() {
    for name in ["is_prime", "unknown", "call", "let", "run"] {
        let source = format!("fn {name}(x) = x");
        let end = source.len();
        let tree = format!(
            "fn {name}(x) 0..{end} = [symbol x {}..{end}]",
            source.len() - 1
        );
        assert_eq!(outcome(Function, &table(NONE), &source), Ok(tree));
    }
}

// After `call`, a reserved name is refused as in every place of a name, and any
// other built-in name as that of no user function.
#[test]
fn a_call_form_takes_no_built_in_name() {
    let mut refused = 0;
    for (name, kind) in BUILT_IN {
        let source = format!("{{ call {name}(1) }}");
        let kind = match kind {
            Unsupported => Unsupported,
            _ => Syntax,
        };
        let expected = (ErrorKind::Fault(kind), 7, 7 + name.len());
        let read = outcome(Program, &table(NONE), &source);
        assert_eq!(read, Err(expected), "{source}");
        refused += 1;
    }
    assert_eq!(refused, 38);
}

// A parameter differs from the function and from every parameter before it,
// not only from its neighbour, and is no reserved name.
#[test]
fn a_parameter_has_a_name_of_its_own() {
    check_refused(&[
        (Function, NONE, "fn f(x, y, x) = 1", InvalidBinding, 11, 12),
        (Function, NONE, "fn f(x, f) = 1", InvalidBinding, 8, 9),
        (Function, NONE, "fn f(i) = 1", Unsupported, 5, 6),
        (Function, NONE, "fn f(undefined) = 1", Unsupported, 5, 14),
    ]);
}

// ---------------------------------------------------------------------------
// The table of user functions

/// Calls that the table or the names around them decide.
const LOOKED_UP: [Read; 23] = [
    (
        Expression,
        &[("sin", 2)],
        "sin(1)",
        "call sin 0..6 [number 1 4..5]",
    ),
    (
        Expression,
        &[("f", 2), ("g", 1)],
        "f(g(x), 2)",
        "user f 0..10 [user g 2..6 [symbol x 4..5], number 2 8..9]",
    ),
    (
        Program,
        &[("is_prime", 1)],
        "{ if is_prime(x) then { 1 } else { 2 } }",
        "block 0..40 [if value 2..38 [user is_prime 5..16 [symbol x 14..15], block 22..27 [value 24..25 [number 1 24..25]], block 33..38 [value 35..36 [number 2 35..36]]]]",
    ),
    (
        Call,
        &[("f", 2)],
        "call f(1, 2)",
        "call form f 0..12 [number 1 7..8, number 2 10..11]",
    ),
    (
        Call,
        NONE,
        "call f(1, 2)",
        "call form f 0..12 [number 1 7..8, number 2 10..11]",
    ),
    (
        Program,
        &[("f", 1)],
        "{ fn f(x, y) = x; call f(1, 2) }",
        "block 0..32 [fn f(x, y) 2..16 = [symbol x 15..16], value 18..30 [call form f 18..30 [number 1 25..26, number 2 28..29]]]",
    ),
    (
        Function,
        &[("f", 1)],
        "fn f(x) = f(x) + 1",
        "fn f(x) 0..18 = [sum 10..18 [user f 10..14 [symbol x 12..13], + number 1 17..18]]",
    ),
    (
        Program,
        &[("f", 2)],
        r#"{ f([1], "a") }"#,
        r#"block 0..15 [value 2..13 [user f 2..13 [list 4..7 [number 1 5..6], text "a" 9..12]]]"#,
    ),
    (
        Expression,
        &[("let", 1)],
        "let(1)",
        "user let 0..6 [number 1 4..5]",
    ),
    (
        Expression,
        &[("union", 1)],
        "union(1)",
        "user union 0..8 [number 1 6..7]",
    ),
    (
        Program,
        &[("run", 1)],
        "{ run(3) }",
        "block 0..10 [value 2..8 [user run 2..8 [number 3 6..7]]]",
    ),
    (
        Program,
        &[("run", 1), ("col", 1)],
        "{ run col-len(s) }",
        "block 0..18 [value 2..16 [run col-len 2..16 [symbol s 14..15]]]",
    ),
    // In every part of a program, a call is looked up in the table.
    (
        Program,
        &[("f", 1)],
        "{ fn g(x) := { f(x) }; 1 }",
        "block 0..26 [fn g(x) 2..21 := [block 13..21 [value 15..19 [user f 15..19 [symbol x 17..18]]]], value 23..24 [number 1 23..24]]",
    ),
    (
        Program,
        &[("f", 1)],
        "{ run col-len(f(1)) }",
        "block 0..21 [value 2..19 [run col-len 2..19 [user f 14..18 [number 1 16..17]]]]",
    ),
    (
        Program,
        &[("f", 1)],
        "{ call g(f(1)) }",
        "block 0..16 [value 2..14 [call form g 2..14 [user f 9..13 [number 1 11..12]]]]",
    ),
    // A scope gives back all that its names hid.
    (
        Program,
        &[("f", 1), ("g", 1)],
        "{ fn h(f, g) = 1; f(2) }",
        "block 0..24 [fn h(f, g) 2..16 = [number 1 15..16], value 18..22 [user f 18..22 [number 2 20..21]]]",
    ),
    // A parameter, and the name of a delayed function in its body, hide the
    // number of arguments in the table from a call form.
    (
        Function,
        &[("f", 1)],
        "fn g(f) := { call f(1, 2) }",
        "fn g(f) 0..27 := [block 11..27 [value 13..25 [call form f 13..25 [number 1 20..21, number 2 23..24]]]]",
    ),
    (
        Function,
        &[("f", 1)],
        "fn f(x) := { call f(1, 2) }",
        "fn f(x) 0..27 := [block 11..27 [value 13..25 [call form f 13..25 [number 1 20..21, number 2 23..24]]]]",
    ),
    // The names that a substitution binds, the variable of a derivative and
    // that of the polynomial of a root hide no function, neither before nor
    // after the place that names them.
    (
        Expression,
        &[("f", 1)],
        "substitute(f(x), f = 1)",
        "substitute 0..23 [user f 11..15 [symbol x 13..14], number 1 21..22]",
    ),
    (
        Expression,
        &[("f", 1)],
        "derivative(f(x), f, 1)",
        "derivative 0..22 [user f 11..15 [symbol x 13..14], number 1 20..21]",
    ),
    (
        Expression,
        &[("f", 1)],
        "root(f(f), 1)",
        "root 0..13 [user f 5..9 [symbol f 7..8], number 1 11..12]",
    ),
    (
        Expression,
        &[("f", 1)],
        "substitute(x, f = 1, y = f(2))",
        "substitute 0..30 [symbol x 11..12, number 1 18..19, user f 25..29 [number 2 27..28]]",
    ),
    (
        Expression,
        &[("f", 1)],
        "derivative(x, f, f(1))",
        "derivative 0..22 [symbol x 11..12, user f 17..21 [number 1 19..20]]",
    ),
];

/// Calls that the table or the names around them refuse.
const NOT_FOUND: [Refused; 16] = [
    (Expression, &[("c", 0)], "c(1)", Syntax, 0, 4),
    (Call, &[("f", 1)], "call f(1, 2)", Syntax, 5, 12),
    (Program, &[("f", 1)], "{ let f = 1; f(2) }", Syntax, 13, 14),
    (Function, &[("f", 1)], "fn f(x) := { f(x) }", Syntax, 13, 14),
    (Function, &[("f", 1)], "fn h(f) = f(1)", Syntax, 10, 11),
    (Function, &[("f", 1)], "fn g(x, f) = f(1)", Syntax, 13, 14),
    (Expression, &[("f", 1)], "f(1,)", Syntax, 4, 5),
    (Expression, &[("f", 1)], "f([1])", Syntax, 2, 3),
    (Call, NONE, "call sin(1)", Syntax, 5, 8),
    (Call, NONE, "call pi(1)", Unsupported, 5, 7),
    (
        Function,
        NONE,
        "fn g(list) := { call list(1) }",
        Syntax,
        21,
        25,
    ),
    (Program, &[("is_real", 1)], "{ is_real(1) }", Syntax, 2, 9),
    (Program, &[("true", 1)], "{ true(1) }", Syntax, 2, 6),
    (
        Program,
        &[("true", 1)],
        "{ if true(1) then { 1 } else { 2 } }",
        Syntax,
        5,
        9,
    ),
    (Expression, &[("pi", 1)], "pi(1)", Syntax, 0, 2),
    (Expression, &[("list", 1)], "list(1)", Syntax, 0, 4),
];

#[test]
fn a_call_names_a_function_of_the_table() {
    check_read(&LOOKED_UP);
}

#[test]
fn a_call_with_another_name_or_arity_is_refused() {
    check_refused(&NOT_FOUND);
}

#[test]
fn a_call_without_arguments_needs_a_function_without_parameters() {
    check_refused(&[
        (Expression, &[("f", 1)], "f()", Syntax, 0, 3),
        (Program, &[("f", 1)], "{ call f() }", Syntax, 7, 10),
    ]);
}

#[test]
fn a_table_holds_the_last_arity_of_each_name() {
    let mut calls = UserCallTable::new();
    assert!(calls.is_empty());
    assert_eq!((calls.len(), calls.arity("f")), (0, None));
    calls.insert("f", 1);
    calls.insert("g", 0);
    calls.insert("f", 2);
    assert!(!calls.is_empty());
    assert_eq!(calls.len(), 2);
    assert_eq!((calls.arity("f"), calls.arity("g")), (Some(2), Some(0)));
    assert_eq!(calls, table(&[("g", 0), ("f", 2)]));
}

// Each built-in name is in the table with one parameter; a call of it reads as
// without the table in a statement, in the condition of an `if` and in an
// expression.
#[test]
fn a_built_in_name_in_the_table_changes_nothing() {
    let empty = table(NONE);
    let mut compared = 0;
    for (name, _) in BUILT_IN {
        let calls = table(&[(name, 1)]);
        for (start, source) in [
            (Program, format!("{{ {name}(a) }}")),
            (
                Program,
                format!("{{ if {name}(a) then {{ 1 }} else {{ 2 }} }}"),
            ),
            (Expression, format!("{name}(a)")),
        ] {
            assert_eq!(
                outcome(start, &calls, &source),
                outcome(start, &empty, &source),
                "{source}"
            );
            compared += 1;
        }
    }
    assert_eq!(compared, 114);
}

#[test]
fn a_user_function_is_no_registered_function() {
    let registered = || {
        BUILT_IN
            .iter()
            .filter(|(name, _)| registry::lookup(name.as_bytes()).is_some())
            .count()
    };
    assert_eq!((registry::lookup(b"f"), registered()), (None, 11));
    outcome(Function, &table(&[("f", 1)]), "fn f(x) = x").unwrap();
    assert_eq!((registry::lookup(b"f"), registered()), (None, 11));
}

// A local name hides the function from the statement after its declaration to
// the end of its block, the loop variable in the body of the loop, and the
// parameters, with the name of a delayed function, in its body.
#[test]
fn a_local_name_hides_a_function_up_to_the_end_of_its_scope() {
    let calls = table(&[("f", 1)]);
    for source in [
        "{ let f = f(1); 2 }",
        "{ for f in f(1) do { 1 }; f(2) }",
        "{ for x in l do { let f = 1; f }; f(2) }",
        "{ if x then { let f = 1; f } else { f(2) } }",
        "{ fn g(f) := { f }; f(2) }",
        "{ fn g(f) = f; f(2) }",
        "{ fn f(x) = f(x); 1 }",
        "{ let g = 1; f(2) }",
    ] {
        if let Err(error) = outcome(Program, &calls, source) {
            panic!("{source}: {error:?}");
        }
    }
    for (source, at) in [
        ("{ let f = 1; let y = f(2); y }", 21),
        ("{ for f in l do { f(2) } }", 18),
        ("{ let f = 1; for x in l do { let f = 2 }; f(3) }", 42),
        ("{ let f = 1; for f in l do { 1 }; f(3) }", 34),
        ("{ let f = 1; fn g(f) = f; f(3) }", 26),
        ("{ fn f(x) = x; f(2) }", 15),
        ("{ fn f(x) := { f(x) }; 1 }", 15),
        ("{ fn f(x) := { 1 }; f(2) }", 20),
        ("{ fn g(f) = f(1); 1 }", 12),
        ("{ if f(1) then { let f = 1; f(2) } else { 3 } }", 28),
    ] {
        let expected = (ErrorKind::Fault(Syntax), at, at + 1);
        assert_eq!(outcome(Program, &calls, source), Err(expected), "{source}");
    }
}

// With an empty table, an expression is read as `input` reads it, with the
// same charges and the same messages, whatever they say.
#[test]
fn an_empty_table_reads_an_expression_as_without_one() {
    for source in [
        "x + sin(y)^2*3 - 1/2",
        "piecewise(is_real(x), 1, (undefined))",
        "derivative(x^2, x, 1)",
        "substitute(x, x = root(t^2 - 2, 1))",
        "f(1)",
        "is_prime(1)",
        "piecewise(is_prime(x), 1, 2)",
        "piecewise(f(x), 1, 2)",
        "1 + (2",
        "x y",
        "x; y",
        "[1]",
    ] {
        let (with, without) = (&mut context(), &mut context());
        let read = read_with(Expression, &table(NONE), source, with);
        let expected = read_tree(source, without).map(Tree::Expression);
        let text = |read: Result<Tree, Error>| match read {
            Ok(tree) => shown(source, &tree),
            Err(error) => format!("{:?} {}", place(&error), error.message()),
        };
        assert_eq!(text(read), text(expected), "{source}");
        assert_eq!(with.work_used(), without.work_used(), "{source}");
    }
}

// The builder of terms knows no user function: the call has no term, and the
// error is at the call, whatever its arguments are.
#[test]
fn a_call_of_a_user_function_has_no_term() {
    let calls = table(&[("f", 1)]);
    for (source, start, end) in [
        ("f(1/0)", 0, 6),
        ("2*x + f(x)", 6, 10),
        ("f(x) + 1/0", 0, 4),
    ] {
        let tree = read_tree_with_calls(source, &calls, &mut context()).unwrap();
        let error = build::build(source, tree, &mut context()).unwrap_err();
        let expected = (ErrorKind::Fault(Unsupported), start, end);
        assert_eq!(place(&error), expected, "{source}");
    }
}

// ---------------------------------------------------------------------------
// The commands

/// Commands with their operands.
const COMMANDS_READ: [Read; 34] = [
    (
        Program,
        NONE,
        "{ run iter-range(0, 3) }",
        "block 0..24 [value 2..22 [run iter-range 2..22 [number 0 17..18, number 3 20..21]]]",
    ),
    (
        Program,
        NONE,
        "{ run iter-range(0, 10, 2) }",
        "block 0..28 [value 2..26 [run iter-range 2..26 [number 0 17..18, number 10 20..22, number 2 24..25]]]",
    ),
    (
        Program,
        NONE,
        "{ run iter-counter(1) }",
        "block 0..23 [value 2..21 [run iter-counter 2..21 [number 1 19..20]]]",
    ),
    (
        Program,
        NONE,
        "{ run iter-counter(1, 2) }",
        "block 0..26 [value 2..24 [run iter-counter 2..24 [number 1 19..20, number 2 22..23]]]",
    ),
    (
        Program,
        NONE,
        "{ run iter-repeat(x) }",
        "block 0..22 [value 2..20 [run iter-repeat 2..20 [symbol x 18..19]]]",
    ),
    (
        Program,
        NONE,
        "{ run iter-list([1, 2]) }",
        "block 0..25 [value 2..23 [run iter-list 2..23 [list 16..22 [number 1 17..18, number 2 20..21]]]]",
    ),
    (
        Program,
        NONE,
        "{ run iter-collect(s) }",
        "block 0..23 [value 2..21 [run iter-collect 2..21 [symbol s 19..20]]]",
    ),
    (
        Program,
        NONE,
        "{ run iter-step(s) }",
        "block 0..20 [value 2..18 [run iter-step 2..18 [symbol s 16..17]]]",
    ),
    (
        Program,
        NONE,
        "{ run iter-map(s, inc) }",
        "block 0..24 [value 2..22 [run iter-map 2..22 [symbol s 15..16, symbol inc 18..21]]]",
    ),
    (
        Program,
        NONE,
        "{ run iter-filter(s, even) }",
        "block 0..28 [value 2..26 [run iter-filter 2..26 [symbol s 18..19, symbol even 21..25]]]",
    ),
    (
        Program,
        NONE,
        "{ run iter-zip(s, t) }",
        "block 0..22 [value 2..20 [run iter-zip 2..20 [symbol s 15..16, symbol t 18..19]]]",
    ),
    (
        Program,
        NONE,
        "{ run iter-permutations([1, 2], 2) }",
        "block 0..36 [value 2..34 [run iter-permutations 2..34 [list 24..30 [number 1 25..26, number 2 28..29], number 2 32..33]]]",
    ),
    (
        Program,
        NONE,
        "{ run iter-combinations(l, k) }",
        "block 0..31 [value 2..29 [run iter-combinations 2..29 [symbol l 24..25, symbol k 27..28]]]",
    ),
    (
        Program,
        NONE,
        "{ run iter-product() }",
        "block 0..22 [value 2..20 [run iter-product 2..20 []]]",
    ),
    (
        Program,
        NONE,
        "{ run iter-product([1], [2], [3]) }",
        "block 0..35 [value 2..33 [run iter-product 2..33 [list 19..22 [number 1 20..21], list 24..27 [number 2 25..26], list 29..32 [number 3 30..31]]]]",
    ),
    (
        Program,
        NONE,
        r#"{ run col-len("ab") }"#,
        r#"block 0..21 [value 2..19 [run col-len 2..19 [text "ab" 14..18]]]"#,
    ),
    (
        Program,
        NONE,
        "{ run col-elem(l, 0) }",
        "block 0..22 [value 2..20 [run col-elem 2..20 [symbol l 15..16, number 0 18..19]]]",
    ),
    (
        Program,
        NONE,
        "{ run col-concat(a, b) }",
        "block 0..24 [value 2..22 [run col-concat 2..22 [symbol a 17..18, symbol b 20..21]]]",
    ),
    (
        Program,
        NONE,
        "{ run col-equal(a, b) }",
        "block 0..23 [value 2..21 [run col-equal 2..21 [symbol a 16..17, symbol b 19..20]]]",
    ),
    (
        Program,
        NONE,
        r#"{ run col-lookup(m, "k") }"#,
        r#"block 0..26 [value 2..24 [run col-lookup 2..24 [symbol m 17..18, text "k" 20..23]]]"#,
    ),
    (
        Program,
        NONE,
        "{ run col-contains(m, 1) }",
        "block 0..26 [value 2..24 [run col-contains 2..24 [symbol m 19..20, number 1 22..23]]]",
    ),
    (
        Program,
        NONE,
        "{ run col-slice(l, 0, 2) }",
        "block 0..26 [value 2..24 [run col-slice 2..24 [symbol l 16..17, number 0 19..20, number 2 22..23]]]",
    ),
    (
        Program,
        NONE,
        "{ run col-field(r, x) }",
        "block 0..23 [value 2..21 [run col-field 2..21 [symbol r 16..17, word x 19..20]]]",
    ),
    (
        Program,
        NONE,
        "{ run precision(8, up) }",
        "block 0..24 [value 2..22 [run precision 2..22 [number 8 16..17, word up 19..21]]]",
    ),
    (
        Program,
        NONE,
        "{ run precision(8, down, 0, 1/2) }",
        "block 0..34 [value 2..32 [run precision 2..32 [number 8 16..17, word down 19..23, number 0 25..26, product 28..31 [number 1 28..29, / reciprocal 28..31 [number 2 30..31]]]]]",
    ),
    (
        Program,
        NONE,
        "{ run precision(8, zero, 0, 1/2, 4, 16) }",
        "block 0..41 [value 2..39 [run precision 2..39 [number 8 16..17, word zero 19..23, number 0 25..26, product 28..31 [number 1 28..29, / reciprocal 28..31 [number 2 30..31]], number 4 33..34, number 16 36..38]]]",
    ),
    (
        Program,
        NONE,
        "{ run precision(8, away, 0, 1/2, 4, 16, 9) }",
        "block 0..44 [value 2..42 [run precision 2..42 [number 8 16..17, word away 19..23, number 0 25..26, product 28..31 [number 1 28..29, / reciprocal 28..31 [number 2 30..31]], number 4 33..34, number 16 36..38, number 9 40..41]]]",
    ),
    (
        Program,
        NONE,
        "{ run approx(x, 20) }",
        "block 0..21 [value 2..19 [run approx 2..19 [symbol x 13..14, number 20 16..18]]]",
    ),
    (
        Program,
        NONE,
        "{ run col-field(r, pi) }",
        "block 0..24 [value 2..22 [run col-field 2..22 [symbol r 16..17, word pi 19..21]]]",
    ),
    (
        Program,
        NONE,
        "{ run col-field(r, true) }",
        "block 0..26 [value 2..24 [run col-field 2..24 [symbol r 16..17, word true 19..23]]]",
    ),
    (
        Program,
        NONE,
        "{ run col-field(r, run) }",
        "block 0..25 [value 2..23 [run col-field 2..23 [symbol r 16..17, word run 19..22]]]",
    ),
    (
        Program,
        NONE,
        "{ run col-len(then) }",
        "block 0..21 [value 2..19 [run col-len 2..19 [symbol then 14..18]]]",
    ),
    (
        Program,
        NONE,
        "{ run iter-map(run iter-range(0, call f(2)), g) }",
        "block 0..49 [value 2..47 [run iter-map 2..47 [run iter-range 15..43 [number 0 30..31, call form f 33..42 [number 2 40..41]], symbol g 45..46]]]",
    ),
    (
        Program,
        NONE,
        "{ run iter-product(1, 2, 3, 4, 5, 6, 7, 8, 9) }",
        "block 0..47 [value 2..45 [run iter-product 2..45 [number 1 19..20, number 2 22..23, number 3 25..26, number 4 28..29, number 5 31..32, number 6 34..35, number 7 37..38, number 8 40..41, number 9 43..44]]]",
    ),
];

/// Commands with operands that they do not take.
const COMMANDS_REFUSED: [Refused; 7] = [
    (Program, NONE, "{ run eval(1,) }", Unsupported, 6, 10),
    (
        Program,
        NONE,
        "{ run precision(40, nearest, 0) }",
        Syntax,
        6,
        31,
    ),
    (Program, NONE, "{ run col-field() }", Syntax, 6, 17),
    (
        Program,
        NONE,
        "{ run approx(sin(t), {}, 20) }",
        Syntax,
        6,
        28,
    ),
    (
        Program,
        NONE,
        "{ run precision(8, closest, 1) }",
        Syntax,
        19,
        26,
    ),
    (Program, NONE, "{ run col-field(r, 1) }", Syntax, 19, 20),
    (Program, NONE, "{ run col-field(r, a + b) }", Syntax, 21, 22),
];

#[test]
fn a_command_is_read_with_its_operands() {
    check_read(&COMMANDS_READ);
}

#[test]
fn a_command_with_other_operands_is_refused() {
    check_refused(&COMMANDS_REFUSED);
}

/// The commands that a program may run, with the numbers of operands of each,
/// up to 8, and a word that it takes as its second operand.
const OPEN: [(&str, &[usize], Option<&str>); 22] = [
    ("iter-range", &[2, 3], None),
    ("iter-counter", &[1, 2], None),
    ("iter-repeat", &[1], None),
    ("iter-list", &[1], None),
    ("iter-collect", &[1], None),
    ("iter-step", &[1], None),
    ("iter-map", &[2], None),
    ("iter-filter", &[2], None),
    ("iter-zip", &[2], None),
    ("iter-permutations", &[2], None),
    ("iter-combinations", &[2], None),
    ("iter-product", &[0, 1, 2, 3, 4, 5, 6, 7, 8], None),
    ("col-len", &[1], None),
    ("col-elem", &[2], None),
    ("col-concat", &[2], None),
    ("col-equal", &[2], None),
    ("col-lookup", &[2], None),
    ("col-contains", &[2], None),
    ("col-slice", &[3], None),
    ("col-field", &[2], Some("name")),
    ("precision", &[2, 4, 6, 7], Some("nearest")),
    ("approx", &[2], None),
];

// Each command with each number of operands from 0 to 8.
#[test]
fn the_number_of_operands_decides_whether_a_command_is_read() {
    let (mut read, mut refused) = (0, 0);
    for (command, counts, word) in OPEN {
        for count in 0..=8 {
            let operands: Vec<&str> = (0..count)
                .map(|index| match word {
                    Some(word) if index == 1 => word,
                    _ => "x",
                })
                .collect();
            let source = format!("{{ run {command}({}) }}", operands.join(", "));
            let end = source.len() - 2;
            match outcome(Program, &table(NONE), &source) {
                Ok(_) => {
                    assert!(counts.contains(&count), "{source}");
                    read += 1;
                }
                Err(error) => {
                    assert!(!counts.contains(&count), "{source}");
                    assert_eq!(error, (ErrorKind::Fault(Syntax), 6, end), "{source}");
                    refused += 1;
                }
            }
        }
    }
    assert_eq!((read, refused), (35, 163));
}

/// The names of the operations of the command entry that a program may not
/// run, and those planned for release 0.3 that it may not run either.
const NOT_OPEN: [&str; 85] = [
    "session-set",
    "session-get",
    "session-clear",
    "alg-at",
    "contains",
    "rel-and",
    "rel-or",
    "rel-not",
    "field-value",
    "expand",
    "diff",
    "divrem",
    "gcd",
    "gcdex",
    "resultant",
    "discriminant",
    "compose",
    "squarefree",
    "roots",
    "count-roots",
    "refine",
    "factor",
    "apart",
    "mdiff",
    "f-diff",
    "rat-diff",
    "f-series",
    "alg-root",
    "minpoly",
    "at",
    "complex-roots",
    "complex-root",
    "complex-minpoly",
    "complex-at",
    "ineq",
    "number-field",
    "fexpr",
    "f-refine",
    "ask",
    "f-ask",
    "poly-ring",
    "mpoly",
    "mdiv",
    "mgcd",
    "mfactor",
    "mp-at",
    "msubs",
    "f-subs",
    "subs",
    "interval",
    "set",
    "set-union",
    "set-intersect",
    "set-difference",
    "set-complement",
    "field-element",
    "eval",
    "simplify",
    "alg",
    "radical",
    "alg-compare",
    "complex",
    "conjugate",
    "norm2",
    "principal-root",
    "complex-equal",
    "complex-real",
    "complex-imag",
    "ball",
    "round",
    "session-vars",
    "col-specialized",
    "assume",
    "assumptions",
    "series-coeff",
    "fn",
    "call",
    "rand-stream",
    "rand-fork",
    "rand-int",
    "rand-permute",
    "encode-value",
    "decode-value",
    "value-digest",
    "deps",
];

// The name is not in the message, which is the same for every name.
#[test]
fn a_command_that_a_program_may_not_run_is_unsupported() {
    let mut names = NOT_OPEN.to_vec();
    names.sort_unstable();
    names.dedup();
    assert_eq!(names.len(), 85);
    let mut messages = BTreeSet::new();
    for name in NOT_OPEN {
        let source = format!("{{ run {name}(x) }}");
        let error = read_program_tree(&source, &table(NONE), &mut context()).unwrap_err();
        let expected = (ErrorKind::Fault(Unsupported), 6, 6 + name.len());
        assert_eq!(place(&error), expected, "{source}");
        assert!(!error.message().is_empty(), "{source}");
        assert!(!error.message().contains(name), "{}", error.message());
        messages.insert(String::from(error.message()));
    }
    assert_eq!(messages.len(), 1, "one message for every command");
}

// ---------------------------------------------------------------------------
// The limits and the charges

/// The limit that the reading of `source` under `limits` exceeds, the amount
/// that it needs and the place of the error.
fn exceeded(start: Start, source: &str, limits: Limits) -> (LimitField, LimitAmount, usize, usize) {
    let context = &mut Context::new(limits, CancelFlag::new());
    let error = read_with(start, &table(NONE), source, context).unwrap_err();
    let (kind, from, to) = place(&error);
    assert_eq!(kind, ErrorKind::ResourceLimit, "{source}");
    let exceeded = error.exceeded().unwrap();
    match exceeded.id() {
        LimitId::Field(field) => (*field, exceeded.amount(), from, to),
        other => panic!("{source}: {other:?}"),
    }
}

/// Reads `source` under `limits`.
fn read_under(start: Start, source: &str, limits: Limits) {
    let context = &mut Context::new(limits, CancelFlag::new());
    if let Err(error) = read_with(start, &table(NONE), source, context) {
        panic!("{source}: {error}");
    }
}

// A statement, a function definition, a call form, a command, a parameter and
// a word are one node each. A block, a program, the names after `let`, `for`
// and `fn`, the word `run` and the name of a command are none, and a local
// function is the node of its definition alone.
#[test]
fn the_syntax_nodes_of_a_program_are_counted() {
    for (start, source, nodes) in [
        (Program, "{ let x = 1; return x + 2 }", 6),
        (Function, "fn f(x, y) = x + y", 6),
        (Program, "{ a - b }", 4),
        (
            Program,
            "{ for j in l do { if j == 0 then { 1 } else { call g(-j) } } }",
            12,
        ),
        (Program, "{ run col-field(r, then) }", 4),
        (Program, "{ fn g(x) = x^2; call g(3) }", 8),
    ] {
        read_under(start, source, Limits::new().with_max_nodes(nodes));
        let (field, amount, ..) = exceeded(start, source, Limits::new().with_max_nodes(nodes - 1));
        assert_eq!(
            (field, amount),
            (LimitField::Nodes, LimitAmount::Required(nodes)),
            "{source}"
        );
    }
}

// A `for`, an `if` and a delayed function, in a block or as the whole input,
// are complete at the `}` of their last block. Under one node less than they
// need, they fail there, before the character after them is read, which starts
// no token.
#[test]
fn a_statement_that_ends_with_a_block_is_complete_at_its_brace() {
    for (start, source, nodes, from, to) in [
        (Program, "{ for x in l do { 1 } $", 4, 2, 21),
        (Program, "{ if x then { 1 } else { 2 } $", 6, 2, 28),
        (Program, "{ fn f(x) := { 1 } $", 4, 2, 18),
        (Function, "fn f(x) := { 1 } $", 4, 0, 16),
    ] {
        assert_eq!(
            exceeded(start, source, Limits::new().with_max_nodes(nodes - 1)),
            (LimitField::Nodes, LimitAmount::Required(nodes), from, to),
            "{source}"
        );
        let context = &mut Context::new(Limits::new().with_max_nodes(nodes), CancelFlag::new());
        let error = read_with(start, &table(NONE), source, context).unwrap_err();
        let expected = (ErrorKind::Fault(Syntax), to + 1, to + 2);
        assert_eq!(place(&error), expected, "{source}");
    }
}

// What a reading reports first where a limit and an error of the grammar, or
// two of the latter, are both due: a form and a word are complete at their last
// token, before the next one is read; a statement that ends with a value, and
// an immediate function, only at the token after it, once it fits there, but
// before that token is refused for another reason; and the name of a function,
// of a command or after `call` is checked before its `(`. The number of the
// operands of a command, the word that it asks for and a repeated parameter are
// checked before the node. A `;` or a `do` that the innermost open construct
// does not await is refused before the operation in front of it is a node.
#[test]
fn a_node_a_level_or_a_name_is_checked_at_its_token() {
    let nodes = |allowed| Limits::new().with_max_nodes(allowed);
    for (start, source, allowed, from, to) in [
        (Program, "{ call f(1) $", 1, 2, 11),
        (Call, "call f(1) $", 1, 0, 9),
        (Program, "{ run col-len(x) $", 1, 2, 16),
        (Program, "{ run col-field(r, x $", 1, 19, 20),
        (Program, "{ return 1; 2 }", 1, 2, 10),
        (Function, "fn f(x, y) = 1", 1, 8, 9),
    ] {
        let expected = LimitAmount::Required(allowed + 1);
        assert_eq!(
            exceeded(start, source, nodes(allowed)),
            (LimitField::Nodes, expected, from, to),
            "{source}"
        );
    }
    // `{` and `run` charge 5, and the name of the command 11 more at its span.
    assert_eq!(
        exceeded(
            Program,
            "{ run iter-range(0, 3) }",
            Limits::new().with_max_work(15)
        ),
        (LimitField::Work, LimitAmount::Required(16), 6, 16)
    );
    let (depth, all) = (Limits::new().with_max_depth(2), Limits::new());
    for (start, source, limits, kind, from, to) in [
        (Program, "{ let x = 1, 2 }", nodes(1), Syntax, 11, 12),
        (Function, "fn f(x) = -x;", nodes(2), Syntax, 12, 13),
        (Function, "fn f() = 1)", nodes(1), Syntax, 10, 11),
        (Program, "{ run eval(x) }", depth, Unsupported, 6, 10),
        (Program, "{ call sin(1) }", depth, Syntax, 7, 10),
        (Function, "fn sin(1) = 1", all, InvalidBinding, 3, 6),
        (Function, "fn pi = 1", all, Unsupported, 3, 5),
        (Program, "{ run col-len() }", nodes(0), Syntax, 6, 15),
        (Program, "{ run col-field(r, 1) }", nodes(1), Syntax, 19, 20),
        (Function, "fn f(x, x) = 1", nodes(1), InvalidBinding, 8, 9),
        (Program, "{ if x + 1 do { 1 }", nodes(2), Syntax, 11, 13),
        (Program, "{ run col-len(-x; 1) }", nodes(1), Syntax, 16, 17),
        (Program, "{ [-x; 1] }", nodes(1), Syntax, 5, 6),
    ] {
        let context = &mut Context::new(limits, CancelFlag::new());
        let error = read_with(start, &table(NONE), source, context).unwrap_err();
        let expected = (ErrorKind::Fault(kind), from, to);
        assert_eq!(place(&error), expected, "{source}");
    }
}

// Each source is read under the depth, and under one level less it fails at
// the token that opens the last level.
#[test]
fn blocks_forms_and_binding_signs_open_a_level() {
    for (start, source, depth, from, to) in [
        (Program, "{ 1 }", 2, 0, 1),
        (Program, "program { 1 }", 2, 8, 9),
        (Program, "{ return x }", 2, 0, 1),
        (Program, "{ return -1 }", 3, 9, 10),
        (Program, "{ let x = 1 }", 3, 8, 9),
        (Program, "{ let x = -1 }", 4, 10, 11),
        (Program, "{ for x in l do { 1 } }", 3, 16, 17),
        (Program, "{ for x in -y do { 1 } }", 3, 11, 12),
        (Program, "{ if x then { 1 } else { 2 } }", 3, 12, 13),
        (Program, "{ if x == 1 then { 1 } else { 2 } }", 3, 7, 9),
        (Program, "{ if call f(x) then { 1 } else { 2 } }", 3, 11, 12),
        (Program, "{ if x then { 1 } else { -2 } }", 4, 25, 26),
        (Program, "{ fn f(x) = 1 }", 3, 10, 11),
        (Program, "{ fn f(x) := { 1 } }", 3, 13, 14),
        (Program, "{ call f(1, x) }", 3, 8, 9),
        (Program, "{ run col-len(run iter-collect(s)) }", 4, 30, 31),
        (Program, "{ run col-field(r, then) }", 3, 15, 16),
        (Function, "fn f(x) = 1", 2, 8, 9),
        (Function, "fn f(x) = -x", 3, 10, 11),
        (Function, "fn f(x) := { 1 }", 2, 11, 12),
        (Call, "call f()", 2, 6, 7),
        (Call, "call f(call g(1))", 3, 13, 14),
    ] {
        read_under(start, source, Limits::new().with_max_depth(depth));
        assert_eq!(
            exceeded(start, source, Limits::new().with_max_depth(depth - 1)),
            (LimitField::Depth, LimitAmount::Required(depth), from, to),
            "{source}"
        );
    }
}

// A `;` takes the level back to that of the block, so the number of
// statements adds none.
#[test]
fn the_number_of_statements_adds_no_level() {
    for (statement, depth) in [("1", 2), ("let x = 1", 3), ("call f(x)", 3)] {
        let statements = vec![statement; 1000];
        let source = format!("{{ {} }}", statements.join("; "));
        read_under(Program, &source, Limits::new().with_max_depth(depth));
        let (field, ..) = exceeded(Program, &source, Limits::new().with_max_depth(depth - 1));
        assert_eq!(field, LimitField::Depth, "{statement}");
    }
}

/// `count` blocks, each but the innermost with a loop over the next.
fn nested_blocks(count: usize) -> String {
    let open = "{ for x in l do ".repeat(count - 1);
    format!("{open}{{ 1 }}{}", " }".repeat(count - 1))
}

#[test]
fn a_program_nests_127_blocks_under_the_default_depth() {
    read_under(Program, &nested_blocks(127), Limits::new());
    let last = 127 * "{ for x in l do ".len();
    assert_eq!(
        exceeded(Program, &nested_blocks(128), Limits::new()),
        (
            LimitField::Depth,
            LimitAmount::Required(129),
            last,
            last + 1
        )
    );
}

#[test]
fn deep_programs_are_read_on_a_2_mib_stack() {
    const DEPTH: usize = 20_000;
    let thread = std::thread::Builder::new().stack_size(2 * 1024 * 1024);
    let handle = thread
        .spawn(|| {
            for (start, open, inner, close) in [
                (Program, "{ for x in l do ", "{ 1 }", " }"),
                (Program, "{ if x then ", "{ 1 }", " else { 2 } }"),
                (Program, "{ if x then { 1 } else ", "{ 2 }", " }"),
                (Program, "{ fn f() := ", "{ 1 }", " }"),
                (Call, "call f(", "1", ")"),
                (Call, "call f(run iter-list(", "1", "))"),
            ] {
                let source = format!("{}{inner}{}", open.repeat(DEPTH), close.repeat(DEPTH));
                let limits = Limits::new()
                    .with_max_input_bytes(u64::MAX)
                    .with_max_depth(u64::MAX)
                    .with_max_nodes(u64::MAX)
                    .with_max_work(u64::MAX);
                let read = |text: &str| {
                    let context = &mut Context::new(limits, CancelFlag::new());
                    read_with(start, &table(NONE), text, context)
                };
                read(&source).unwrap();
                let cut = source.len() - 1;
                let error = read(&source[..cut]).unwrap_err();
                assert_eq!(place(&error).0, ErrorKind::Fault(Syntax), "{open}");
            }
        })
        .unwrap();
    handle.join().unwrap();
}

/// Inputs with a table, their syntax nodes, their charges and the units
/// charged beside the bytes of the input: one per digit of a number and one
/// per node. A token, a number and a node are one charge each.
const CHARGED: [(Start, Calls, &str, u64, u64, u64); 4] = [
    (
        Expression,
        &[("f", 2), ("c", 0)],
        "f(x, 1) + c()",
        5,
        11 + 1 + 5,
        1 + 5,
    ),
    (
        Function,
        NONE,
        "fn f(x, y) := { let z = x + y; return z }",
        9,
        20 + 9,
        9,
    ),
    (
        Program,
        NONE,
        "program { for x in l do { if x == 1 then { run col-field(r, x) } else { call g(-x) } } }",
        14,
        34 + 1 + 14,
        1 + 14,
    ),
    (
        Call,
        NONE,
        "call f(run iter-range(0, 3), [1])",
        6,
        16 + 3 + 6,
        3 + 6,
    ),
];

/// The temporary that a request holds while it reads.
const HELD: Storage = Storage::new(2, 16);

/// Reads `source` in `context`, with the temporary `HELD` reserved, and checks
/// that what the request retains is the same afterwards.
fn request(start: Start, calls: Calls, source: &str, context: &mut Context) -> crate::Result<Tree> {
    let held = context.reserve(HELD).unwrap();
    let read = read_with(start, &table(calls), source, context);
    assert_eq!(context.retained(), HELD, "{source}");
    context.release(held);
    read
}

// Under one unit or one node less than it needs, and when it is cancelled at
// any of its charges, a reading fails with the span of a token or a node, and
// the request retains what it did before.
#[test]
fn reading_charges_tokens_digits_and_nodes() {
    for (start, calls, source, nodes, charges, rest) in CHARGED {
        let work = source.len() as u64 + 1 + rest;
        let (mut c, polls) = cancelled_after(u64::MAX);
        request(start, calls, source, &mut c).unwrap();
        assert_eq!(c.work_used(), work, "{source}");
        assert_eq!(polls.load(Ordering::SeqCst), charges, "{source}");
        for allowed in 0..charges {
            let c = &mut cancelled_after(allowed).0;
            let error = request(start, calls, source, c).unwrap_err();
            assert_eq!(error.kind(), ErrorKind::Cancelled, "{source}: {allowed}");
            assert!(error.span().is_some(), "{source}: {allowed}");
        }
        let limited = |limits| {
            let context = &mut Context::new(limits, CancelFlag::new());
            request(start, calls, source, context)
        };
        limited(Limits::new().with_max_work(work)).unwrap();
        for budget in 0..work {
            let error = limited(Limits::new().with_max_work(budget)).unwrap_err();
            let field = LimitId::Field(LimitField::Work);
            assert_eq!(error.exceeded().unwrap().id(), &field, "{source}: {budget}");
        }
        limited(Limits::new().with_max_nodes(nodes + HELD.nodes)).unwrap();
        for allowed in 0..nodes {
            let error = limited(Limits::new().with_max_nodes(allowed + HELD.nodes)).unwrap_err();
            let field = LimitId::Field(LimitField::Nodes);
            assert_eq!(
                error.exceeded().unwrap().id(),
                &field,
                "{source}: {allowed}"
            );
        }
        let bytes = source.len() as u64;
        limited(Limits::new().with_max_input_bytes(bytes)).unwrap();
        let error = limited(Limits::new().with_max_input_bytes(bytes - 1)).unwrap_err();
        assert_eq!(
            place(&error),
            (ErrorKind::ResourceLimit, 0, source.len()),
            "{source}"
        );
    }
}

// The bytes after `run` and `call` decide what the word is; looking at them
// charges nothing.
#[test]
fn looking_past_a_word_charges_nothing() {
    for (word, name) in [
        ("{ run + x }", "{ ran + x }"),
        ("{ run }", "{ ran }"),
        ("{ call + x }", "{ cell + x }"),
    ] {
        let work = |source| {
            let context = &mut context();
            read_program_tree(source, &table(NONE), context).unwrap();
            context.work_used()
        };
        assert_eq!(work(word), work(name), "{word}");
    }
}

// ---------------------------------------------------------------------------
// Random input

/// Pieces of programs, whole tokens and parts of them.
const PIECES: [&str; 44] = [
    "{ ",
    " }",
    "{",
    "}",
    "(",
    ")",
    "[",
    "]",
    ",",
    ";",
    "; ",
    "=",
    ":=",
    "==",
    "<",
    "+",
    "-",
    "*",
    "^",
    " ",
    "let x = ",
    "for x in ",
    "do",
    " do ",
    "if ",
    " then ",
    " else ",
    "return ",
    "fn f(",
    "fn f(x) = ",
    "fn f(x) := ",
    "call ",
    "call f(",
    "run ",
    "run iter-range(",
    "run col-field(",
    "f(",
    "x",
    "f",
    "true",
    "1",
    "\"a\"",
    "sin(",
    "not(",
];

// Inputs put together from pieces of programs, and examples of the grammar
// with one piece in the place of a character, are read as a tree in postorder
// or fail with a fault of the grammar at whole characters.
#[test]
fn seeded_20000_random_programs_never_panic() {
    let mut random = Sequence::new(0x51ed_270b);
    let calls = table(&[("f", 1)]);
    let mut read = 0;
    for round in 0..20_000 {
        let (start, source) = if round % 2 == 0 {
            let mut pieces = String::from("{ ");
            for _ in 0..random.next_in(1, 12) {
                pieces.push_str(random.pick(&PIECES));
            }
            pieces.push_str(" }");
            (Program, pieces)
        } else {
            let (_, start, _, example, _) = random.pick(&TREES);
            let place = random.index(example.len());
            let mut changed = example[..place].to_owned();
            changed.push_str(random.pick(&PIECES));
            changed.push_str(&example[place + 1..]);
            (*start, changed)
        };
        match outcome(start, &calls, &source) {
            Ok(_) => read += 1,
            Err((ErrorKind::Fault(Syntax | InvalidBinding | Unsupported), from, to)) => {
                assert!(source.get(from..to).is_some(), "{source:?}: {from}..{to}");
            }
            Err(other) => panic!("{source:?}: {other:?}"),
        }
    }
    assert!((500..10_000).contains(&read), "{read}");
}
