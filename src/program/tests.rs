//! Unit tests of the compiled units and of the four public functions that read
//! them: the node that each construct compiles to, what makes two units equal,
//! the depth, the nodes and the charges, deep nesting, the operands of the
//! releases before, and random input.

use std::collections::BTreeMap;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use super::{
    ChainOperand, CommandOperand, CompiledCall, CompiledExpr, CompiledFunction, CompiledNode,
    CompiledProgram, FnBody, FunctionDefinition, LitCondition, LiteralExpr, ProgCond, ProgExpr,
    Stmt, SyntaxExpr,
};
use crate::assumptions::Assumptions;
use crate::context::{CancelFlag, CancelProbe, MonotonicClock, Storage};
use crate::functions::FunctionValue;
use crate::syntax::commands::{PROGRAM_COMMANDS, ProgramCommand, ProgramOperandKind};
use crate::syntax::tree::SyntaxOperator;
use crate::syntax::{
    SyntaxTerms, UserCallTable, parse_call, parse_program, parse_user_function, parse_with_calls,
    read_call_tree, read_program_tree, read_tree, read_tree_with_calls, read_user_function_tree,
};
use crate::test_support::Sequence;
use crate::value::MapKey;
use crate::{
    Context, Error, ErrorKind, FaultKind, LimitAmount, LimitField, LimitId, LimitScope, Limits,
    Request, Result, execute,
};

use Entry::{Call, Expression, Function, Program};
use FaultKind::{InvalidBinding, Syntax, Unsupported};

#[path = "../../tests/support/syntax_operands.rs"]
mod syntax_operands;

// ---------------------------------------------------------------------------
// Helpers

/// The four functions that read a table of user functions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Entry {
    Expression,
    Function,
    Program,
    Call,
}

pub(super) const ENTRIES: [Entry; 4] = [Expression, Function, Program, Call];

/// What one of them returns.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Unit {
    Expression(CompiledExpr),
    Function(CompiledFunction),
    Program(CompiledProgram),
    Call(CompiledCall),
}

fn context() -> Context {
    under(Limits::new())
}

pub(super) fn under(limits: Limits) -> Context {
    Context::new(limits, CancelFlag::new())
}

/// The table of every test: `f` of two parameters, `g` of one and `c` of none.
fn table() -> UserCallTable {
    let mut table = UserCallTable::new();
    for (name, arity) in [("f", 2), ("g", 1), ("c", 0)] {
        table.insert(name, arity);
    }
    table
}

pub(super) fn parse(entry: Entry, source: &str, context: &mut Context) -> Result<Unit> {
    parse_with(entry, &table(), source, context)
}

pub(super) fn parse_with(
    entry: Entry,
    calls: &UserCallTable,
    source: &str,
    context: &mut Context,
) -> Result<Unit> {
    match entry {
        Expression => parse_with_calls(source, calls, context).map(Unit::Expression),
        Function => parse_user_function(source, calls, context).map(Unit::Function),
        Program => parse_program(source, calls, context).map(Unit::Program),
        Call => parse_call(source, calls, context).map(Unit::Call),
    }
}

/// Reads `source` as [`parse`] does, and compiles nothing.
fn read(entry: Entry, source: &str, context: &mut Context) -> Result<()> {
    let calls = &table();
    match entry {
        Expression => read_tree_with_calls(source, calls, context).map(drop),
        Function => read_user_function_tree(source, calls, context).map(drop),
        Program => read_program_tree(source, calls, context).map(drop),
        Call => read_call_tree(source, calls, context).map(drop),
    }
}

fn unit(entry: Entry, source: &str) -> Unit {
    match parse(entry, source, &mut context()) {
        Ok(unit) => unit,
        Err(error) => panic!("{source}: {error}"),
    }
}

/// The kind and the span of `error`.
fn place(error: &Error) -> (ErrorKind, usize, usize) {
    let span = error.span().unwrap();
    (error.kind(), span.start(), span.end())
}

/// The limit that `source` exceeds under `limits`, the amount that it needs and
/// the span of the error. The nodes are counted as those of one value.
fn exceeded(entry: Entry, source: &str, limits: Limits) -> (LimitField, LimitAmount, usize, usize) {
    let error = parse(entry, source, &mut under(limits)).unwrap_err();
    let (kind, from, to) = place(&error);
    assert_eq!(kind, ErrorKind::ResourceLimit, "{source}");
    let exceeded = error.exceeded().unwrap();
    match exceeded.id() {
        LimitId::Field(field) => {
            let scope = (*field == LimitField::Nodes).then_some(LimitScope::Value);
            assert_eq!(exceeded.scope(), scope, "{source}");
            (*field, exceeded.amount(), from, to)
        }
        other => panic!("{source}: {other:?}"),
    }
}

/// What `node` is, with everything in it but the nodes that it holds, and
/// these.
pub(super) fn described(node: &CompiledNode) -> (String, Vec<usize>) {
    match node {
        CompiledNode::Value(ProgExpr::Lit(LiteralExpr::Expr(node))) => described_expression(node),
        CompiledNode::Value(ProgExpr::Lit(node)) => described_literal(node),
        CompiledNode::Value(ProgExpr::Call { name, args }) => {
            (format!("call form {name}"), args.clone())
        }
        CompiledNode::Value(ProgExpr::CommandCall { command, operands }) => {
            let mut values = Vec::new();
            let operands: Vec<&str> = operands
                .iter()
                .map(|operand| match operand {
                    CommandOperand::Value(value) => {
                        values.push(*value);
                        "_"
                    }
                    CommandOperand::Word(word) => word.as_str(),
                })
                .collect();
            (format!("run {command}({})", operands.join(", ")), values)
        }
        CompiledNode::Condition(node) => match node {
            LitCondition::Truth(value) => (format!("condition {value}"), vec![]),
            LitCondition::Not(operand) => ("not".to_owned(), vec![*operand]),
            LitCondition::And(operands) => ("and".to_owned(), operands.clone()),
            LitCondition::Or(operands) => ("or".to_owned(), operands.clone()),
            LitCondition::Defined(operand) => ("defined".to_owned(), vec![*operand]),
            LitCondition::Predicate { property, operand } => {
                (format!("is {property:?}"), vec![*operand])
            }
            LitCondition::Comparison {
                relation,
                left,
                right,
            } => (format!("compare {relation:?}"), vec![*left, *right]),
        },
        CompiledNode::Statement(node) => match node {
            Stmt::Expr(value) => ("value".to_owned(), vec![*value]),
            Stmt::Let { name, value } => (format!("let {name}"), vec![*value]),
            Stmt::LocalFn(definition) => described_function(definition),
            Stmt::For { var, source, body } => (format!("for {var}"), vec![*source, *body]),
            Stmt::Return(value) => ("return".to_owned(), vec![*value]),
            Stmt::If {
                cond,
                then_body,
                else_body,
            } => {
                let (kind, cond) = match cond {
                    ProgCond::Cond(cond) => ("condition", cond),
                    ProgCond::Expr(cond) => ("value", cond),
                };
                (format!("if {kind}"), vec![*cond, *then_body, *else_body])
            }
        },
        CompiledNode::Block(body) => ("block".to_owned(), body.statements.clone()),
    }
}

fn described_function(definition: &FunctionDefinition) -> (String, Vec<usize>) {
    let (sign, body) = match definition.body {
        FnBody::Immediate(body) => ("=", body),
        FnBody::Delayed(body) => (":=", body),
    };
    let params = definition.params.join(", ");
    (
        format!("fn {}({params}) {sign}", definition.name),
        vec![body],
    )
}

fn described_expression(node: &SyntaxExpr) -> (String, Vec<usize>) {
    let chain = |name: &str, operands: &[ChainOperand]| {
        let sign = |operand: &ChainOperand| match operand.operator {
            SyntaxOperator::Leading => '_',
            SyntaxOperator::Add => '+',
            SyntaxOperator::Subtract => '-',
            SyntaxOperator::Multiply => '*',
            SyntaxOperator::Divide => '/',
        };
        let signs: String = operands.iter().map(sign).collect();
        let nodes = operands.iter().map(|operand| operand.node).collect();
        (format!("{name} {signs}"), nodes)
    };
    match node {
        SyntaxExpr::Number(value) => (format!("number {value}"), vec![]),
        SyntaxExpr::Constant(name) => (format!("constant {name}"), vec![]),
        SyntaxExpr::Undefined => ("undefined".to_owned(), vec![]),
        SyntaxExpr::Symbol(name) => (format!("symbol {name}"), vec![]),
        SyntaxExpr::Negate(operand) => ("negate".to_owned(), vec![*operand]),
        SyntaxExpr::Power { base, exponent } => ("power".to_owned(), vec![*base, *exponent]),
        SyntaxExpr::Sum(operands) => chain("sum", operands),
        SyntaxExpr::Product(operands) => chain("product", operands),
        SyntaxExpr::Call { name, args } => (format!("call {name}"), args.clone()),
        SyntaxExpr::Piecewise {
            condition,
            then_branch,
            else_branch,
        } => {
            let held = vec![*condition, *then_branch, *else_branch];
            ("piecewise".to_owned(), held)
        }
        SyntaxExpr::Derivative {
            expr,
            variable,
            order,
        } => (format!("derivative {variable}"), vec![*expr, *order]),
        SyntaxExpr::Substitute { target, bindings } => {
            let names: Vec<&str> = bindings.iter().map(|(name, _)| name.as_str()).collect();
            let mut held = vec![*target];
            held.extend(bindings.iter().map(|(_, value)| value));
            (format!("substitute {}", names.join(", ")), held)
        }
        SyntaxExpr::RealRoot { polynomial, index } => {
            ("root".to_owned(), vec![*polynomial, *index])
        }
        SyntaxExpr::ComplexRoot { polynomial, index } => {
            ("croot".to_owned(), vec![*polynomial, *index])
        }
    }
}

fn described_literal(node: &LiteralExpr) -> (String, Vec<usize>) {
    match node {
        LiteralExpr::Expr(node) => described_expression(node),
        LiteralExpr::Truth(value) => (format!("truth {value}"), vec![]),
        LiteralExpr::Text(text) => (format!("text {text:?}"), vec![]),
        LiteralExpr::List(elements) => ("list".to_owned(), elements.clone()),
        LiteralExpr::Tuple(elements) => ("tuple".to_owned(), elements.clone()),
        LiteralExpr::Record(fields) => {
            let names: Vec<&str> = fields.iter().map(|(name, _)| name.as_str()).collect();
            let held = fields.iter().map(|(_, value)| *value).collect();
            (format!("record {}", names.join(", ")), held)
        }
        LiteralExpr::Map(entries) => {
            let key = |(key, _): &(MapKey, usize)| match key {
                MapKey::Bool(value) => value.to_string(),
                MapKey::Integer(value) => value.to_string(),
                MapKey::Text(text) => format!("{text:?}"),
            };
            let keys: Vec<String> = entries.iter().map(key).collect();
            let held = entries.iter().map(|(_, value)| *value).collect();
            (format!("map {}", keys.join(", ")), held)
        }
    }
}

/// The nodes of `unit`, the levels and the nodes that the unit adds to them,
/// and the nodes that it holds itself, with what it is.
fn parts(unit: &Unit) -> (&[CompiledNode], usize, usize, (String, Vec<usize>)) {
    let last = |nodes: &[CompiledNode]| vec![nodes.len() - 1];
    match unit {
        Unit::Expression(unit) => {
            let held = last(&unit.nodes);
            (&unit.nodes, 0, 0, (String::from("expression"), held))
        }
        Unit::Function(unit) => {
            let held = described_function(&unit.definition);
            (&unit.nodes, 1, 1 + unit.params().len(), held)
        }
        Unit::Program(unit) => {
            let held = last(&unit.nodes);
            (&unit.nodes, 0, 1, (String::from("program"), held))
        }
        Unit::Call(unit) => {
            let held = (format!("call {}", unit.name()), unit.args.clone());
            (&unit.nodes, 1, 1, held)
        }
    }
}

/// The nodes of `unit` in their order and the unit itself, each as what it is
/// and the places of the nodes that it holds.
fn shown(unit: &Unit) -> String {
    let (nodes, _, _, itself) = parts(unit);
    let mut lines: Vec<(String, Vec<usize>)> = nodes.iter().map(described).collect();
    lines.push(itself);
    let line = |(what, held): (String, Vec<usize>)| {
        let held: String = held.iter().map(|node| format!(" {node}")).collect();
        format!("{what}{held}")
    };
    let lines: Vec<String> = lines.into_iter().map(line).collect();
    lines.join("; ")
}

/// The nodes and the depth of `unit`, counted from its nodes, after the check
/// that they are in postorder and that each is held once.
fn measured(source: &str, unit: &Unit) -> (u64, u64) {
    let (nodes, levels, own, (_, held)) = parts(unit);
    let mut count = nodes.len() + own;
    let mut deepest = levels;
    // The levels around each node, once something holds it.
    let mut outer = vec![None; nodes.len()];
    for node in held {
        assert_eq!(outer[node].replace(levels), None, "{source}");
    }
    for (index, node) in nodes.iter().enumerate().rev() {
        let level = match node {
            CompiledNode::Statement(Stmt::LocalFn(_)) => 1,
            CompiledNode::Statement(_) => 0,
            _ => 1,
        };
        let depth = outer[index].unwrap() + level;
        deepest = deepest.max(depth);
        let (_, held) = described(node);
        assert!(held.iter().all(|node| *node < index), "{source}");
        assert!(held.is_sorted(), "{source}");
        count += match node {
            CompiledNode::Statement(Stmt::LocalFn(definition)) => definition.params.len(),
            CompiledNode::Value(ProgExpr::CommandCall { operands, .. }) => {
                operands.len() - held.len()
            }
            _ => 0,
        };
        for node in held {
            assert_eq!(outer[node].replace(depth), None, "{source}");
        }
    }
    (count as u64, deepest as u64)
}

/// Checks that `source` compiles to `expected`, as [`shown`] writes it.
fn check(cases: &[(Entry, &str, &str)]) {
    for (entry, source, expected) in cases {
        let unit = unit(*entry, source);
        assert_eq!(shown(&unit), *expected, "{source}");
        measured(source, &unit);
    }
}

// ---------------------------------------------------------------------------
// The nodes

#[test]
fn every_construct_compiles_to_its_node() {
    check(&[
        (
            Expression,
            "f(pi, -x) + undefined*c()^1.50",
            "constant pi; symbol x; negate 1; call f 0 2; undefined; call c; number 3/2; \
             power 5 6; product _* 4 7; sum _+ 3 8; expression 9",
        ),
        (
            Expression,
            "piecewise(is_real(x), derivative(sin(x), x, 1), substitute(y, y = 1, x = i))",
            "symbol x; is Real 0; symbol x; call sin 2; number 1; derivative x 3 4; symbol y; \
             number 1; constant i; substitute y, x 6 7 8; piecewise 1 5 9; expression 10",
        ),
        (
            Expression,
            "root(x^2, 0) - croot(x, 1)",
            "symbol x; number 2; power 0 1; number 0; root 2 3; symbol x; number 1; croot 5 6; \
             sum _- 4 7; expression 8",
        ),
        (
            Expression,
            "piecewise(or(x < 1, and(true, false), is_zero(y)), x, 2)",
            "symbol x; number 1; compare Lt 0 1; condition true; condition false; and 3 4; \
             symbol y; is Zero 6; or 2 5 7; symbol x; number 2; piecewise 8 9 10; expression 11",
        ),
        (
            Function,
            "fn mix(a, b) = f(a, b)",
            "symbol a; symbol b; call f 0 1; fn mix(a, b) = 2",
        ),
        (
            Function,
            "fn one() := { 1 }",
            "number 1; value 0; block 1; fn one() := 2",
        ),
        (
            Program,
            r#"{ let l = [1, "a\n"]; for k in l do { call g(k); fn h(x) = x }; return (k, ()) }"#,
            "number 1; text \"a\\n\"; list 0 1; let l 2; symbol l; symbol k; call form g 5; \
             value 6; symbol x; fn h(x) = 8; block 7 9; for k 4 10; symbol k; tuple; tuple 12 13; \
             return 14; block 3 11 15; program 16",
        ),
        (
            Program,
            r#"{ {b: 1, a: true}; {2: x, false: y, -1: 1, "é": {}} }"#,
            "number 1; truth true; record b, a 0 1; value 2; symbol x; symbol y; number 1; map ; \
             map 2, false, -1, \"é\" 4 5 6 7; value 8; block 3 9; program 10",
        ),
        (
            Program,
            "{ fn h() := { {true: 1} }; call h() }",
            "number 1; map true 0; value 1; block 2; fn h() := 3; call form h; value 5; \
             block 4 6; program 7",
        ),
        (
            Program,
            "{ if and(x == true, not(defined([]))) then { 1 } else { if x then { 2 } else { 3 } } }",
            "symbol x; truth true; compare Eq 0 1; list; defined 3; not 4; and 2 5; number 1; \
             value 7; block 8; symbol x; number 2; value 11; block 12; number 3; value 14; \
             block 15; if value 10 13 16; block 17; if condition 6 9 18; block 19; program 20",
        ),
        (
            Call,
            "call new(run precision(n, nearest, 1, 2), run iter-product(), call f(x, y))",
            "symbol n; number 1; number 2; run precision(_, nearest, _, _) 0 1 2; \
             run iter-product(); symbol x; symbol y; call form f 5 6; call new 3 4 7",
        ),
        (Call, "call new()", "call new"),
    ]);
}

// Each property, relation, registered function, command and word of a command
// is kept as the input names it.
#[test]
fn every_property_relation_function_command_and_word_is_kept_in_its_node() {
    let properties = [
        ("is_complex", "Complex"),
        ("is_real", "Real"),
        ("is_integer", "Integer"),
        ("is_positive", "Positive"),
        ("is_negative", "Negative"),
        ("is_nonnegative", "Nonnegative"),
        ("is_nonpositive", "Nonpositive"),
        ("is_zero", "Zero"),
        ("is_nonzero", "Nonzero"),
    ];
    let relations = [
        ("==", "Eq"),
        ("!=", "Ne"),
        ("<", "Lt"),
        ("<=", "Le"),
        (">", "Gt"),
        (">=", "Ge"),
    ];
    let conditions = properties
        .map(|(head, node)| (format!("{head}(x)"), format!("symbol x; is {node} 0"), 1))
        .into_iter()
        .chain(relations.map(|(sign, node)| {
            let nodes = format!("symbol x; symbol y; compare {node} 0 1");
            (format!("x {sign} y"), nodes, 2)
        }));
    for (condition, nodes, root) in conditions {
        let source = format!("piecewise({condition}, 1, 2)");
        let (first, second, whole) = (root + 1, root + 2, root + 3);
        let expected = format!(
            "{nodes}; number 1; number 2; piecewise {root} {first} {second}; expression {whole}"
        );
        check(&[(Expression, &source, &expected)]);
    }
    for function in [
        "sin", "cos", "tan", "asin", "acos", "atan", "exp", "log", "sqrt", "abs",
    ] {
        let expected = format!("symbol x; call {function} 0; expression 1");
        check(&[(Expression, &format!("{function}(x)"), &expected)]);
    }
    check(&[(
        Expression,
        "rootn(x, 3)",
        "symbol x; number 3; call rootn 0 1; expression 2",
    )]);
    for (operands, before, after, commands) in [
        (
            "(x)",
            "symbol x",
            "(_) 0; call g 1",
            "iter-counter iter-repeat iter-list iter-collect iter-step iter-product col-len",
        ),
        (
            "(x, y)",
            "symbol x; symbol y",
            "(_, _) 0 1; call g 2",
            "iter-range iter-map iter-filter iter-zip iter-permutations iter-combinations \
             col-elem col-concat col-equal col-lookup col-contains approx",
        ),
        (
            "(x, y, z)",
            "symbol x; symbol y; symbol z",
            "(_, _, _) 0 1 2; call g 3",
            "col-slice",
        ),
    ] {
        for command in commands.split(' ') {
            let source = format!("call g(run {command}{operands})");
            let expected = format!("{before}; run {command}{after}");
            check(&[(Call, &source, &expected)]);
        }
    }
    for (command, words) in [
        ("precision", "nearest down up zero away"),
        ("col-field", "x pi true list"),
    ] {
        for word in words.split(' ') {
            let source = format!("call g(run {command}(x, {word}))");
            let expected = format!("symbol x; run {command}(_, {word}) 0; call g 1");
            check(&[(Call, &source, &expected)]);
        }
    }
}

// The operand of a chain is the operand itself; a unary minus is a node of its
// own, also right after the `-` of a chain, and a chain in parentheses is an
// operand of the chain around it.
#[test]
fn a_chain_holds_its_operands_with_the_operators_in_front_of_them() {
    check(&[
        (
            Program,
            "{ a - b }",
            "symbol a; symbol b; sum _- 0 1; value 2; block 3; program 4",
        ),
        (
            Expression,
            "a - -b/c + d",
            "symbol a; symbol b; negate 1; symbol c; product _/ 2 3; symbol d; sum _-+ 0 4 5; \
             expression 6",
        ),
        (
            Expression,
            "a/(b/c)*(d - e)",
            "symbol a; symbol b; symbol c; product _/ 1 2; symbol d; symbol e; sum _- 4 5; \
             product _/* 0 3 6; expression 7",
        ),
    ]);
}

// `true` where a condition may start is one, and anywhere else it is a value:
// as the operand of a comparison, in parentheses, and in a literal. In an
// expression without literals it is a symbol there.
#[test]
fn a_truth_value_is_a_condition_or_a_value_by_its_place() {
    check(&[
        (
            Program,
            "{ if true then { true } else { false } }",
            "condition true; truth true; value 1; block 2; truth false; value 4; block 5; \
             if condition 0 3 6; block 7; program 8",
        ),
        (
            Program,
            "{ if (true) then { 1 } else { piecewise(false, x, true) } }",
            "truth true; number 1; value 1; block 2; condition false; symbol x; truth true; \
             piecewise 4 5 6; value 7; block 8; if value 0 3 9; block 10; program 11",
        ),
        (
            Expression,
            "piecewise(true, true, x)",
            "condition true; symbol true; symbol x; piecewise 0 1 2; expression 3",
        ),
        (Function, "fn h(x) = true", "symbol true; fn h(x) = 0"),
    ]);
}

// An `if` decides on a value when `then` follows its first operand at once:
// also on a literal, a negation and a power.
#[test]
fn an_if_decides_on_a_literal_a_negation_and_a_power() {
    for (cond, nodes, root) in [
        ("[1, x]", "number 1; symbol x; list 0 1", 2),
        ("\"a\"", "text \"a\"", 0),
        ("{a: 1}", "number 1; record a 0", 1),
        ("()", "tuple", 0),
        ("1.5", "number 3/2", 0),
        ("-x", "symbol x; negate 0", 1),
        ("--1", "number 1; negate 0; negate 1", 2),
        ("x^2", "symbol x; number 2; power 0 1", 2),
        (
            "-x^-y",
            "symbol x; symbol y; negate 1; power 0 2; negate 3",
            4,
        ),
    ] {
        let source = format!("{{ if {cond} then {{ 1 }} else {{ 2 }} }}");
        let at = |place: usize| root + place;
        let expected = format!(
            "{nodes}; number 1; value {}; block {}; number 2; value {}; block {}; \
             if value {root} {} {}; block {}; program {}",
            at(1),
            at(2),
            at(4),
            at(5),
            at(3),
            at(6),
            at(7),
            at(8),
        );
        check(&[(Program, &source, &expected)]);
        let function = format!("fn h(x, y) := {source}");
        let expected = expected.replace("program", "fn h(x, y) :=");
        check(&[(Function, &function, &expected)]);
    }
}

// The heads of real sets, number fields and field elements are no built-in
// names of the grammar that programs use, so a user function may have one.
#[test]
fn a_function_may_have_the_name_of_a_real_set_or_a_number_field() {
    let names = [
        "reals",
        "union",
        "Icc",
        "Ico",
        "Ioc",
        "Ioo",
        "Ici",
        "Iic",
        "Ioi",
        "Iio",
        "field",
        "field_element",
    ];
    for name in names {
        check(&[
            (
                Function,
                &format!("fn {name}(x) = x"),
                &format!("symbol x; fn {name}(x) = 0"),
            ),
            (
                Program,
                &format!("{{ fn {name}(x) = x; call {name}({name}) }}"),
                &format!(
                    "symbol x; fn {name}(x) = 0; symbol {name}; call form {name} 2; value 3; \
                     block 1 4; program 5"
                ),
            ),
        ]);
    }
}

// ---------------------------------------------------------------------------
// Equality

/// Programs that differ in spelling alone.
const EQUAL: [(&str, &str); 8] = [
    ("{ [1] }", "{ list(1) }"),
    ("program { 1.50 }", "{ 1.5 }"),
    ("{ (x + 1) }", "{ x + 1 }"),
    ("{ run col-len(s) }", "{ run  col-len ( s ) }"),
    ("{ {a: 1}; (1,); {} }", "{ record(a: 1); tuple(1); map() }"),
    ("{ \"\\u{e9}\"; {01: 007} }", "{ \"é\"; {1: 7} }"),
    ("{ (a - b)/c }", "{(a-b) / (c)}"),
    (
        "{ if (x) == 1 then { 1 } else { 2 } }",
        "{\n\tif x == (1) then {1} else {(2)}\n}",
    ),
];

/// Programs that the grammar keeps apart.
const DIFFERENT: [(&str, &str); 14] = [
    ("{ call f(2, 1) }", "{ f(2, 1) }"),
    ("{ {a: 1, b: 2} }", "{ {b: 2, a: 1} }"),
    ("{ a - b }", "{ a + -b }"),
    ("{ (a + b) + c }", "{ a + b + c }"),
    ("{ run col-field(r, x) }", "{ run col-field(r, y) }"),
    ("{ a/b }", "{ a*b^-1 }"),
    ("{ {1: a, 2: b} }", "{ {2: b, 1: a} }"),
    ("{ [1, 2] }", "{ (1, 2) }"),
    ("{ {a: 1} }", "{ {\"a\": 1} }"),
    ("{ x + 1 }", "{ 1 + x }"),
    ("{ fn h(x) = x }", "{ fn h(x) := { x } }"),
    ("{ fn h(x) = x }", "{ fn h(y) = y }"),
    ("{ return x }", "{ x }"),
    (
        "{ if true then { 1 } else { 2 } }",
        "{ if (true) then { 1 } else { 2 } }",
    ),
];

#[test]
fn units_are_equal_when_they_differ_in_spelling_alone() {
    for (left, right) in EQUAL {
        assert_eq!(unit(Program, left), unit(Program, right), "{left} {right}");
    }
    for (left, right) in DIFFERENT {
        assert_ne!(unit(Program, left), unit(Program, right), "{left} {right}");
    }
    for (entry, left, right, other) in [
        (Expression, "x+(1)", "x + 1", "x + 2"),
        (Function, "fn h(x)=x", "fn h ( x ) = (x)", "fn k(x) = x"),
        (Call, "call h([1])", "call h ( list(1) )", "call k([1])"),
        (Call, "call h(1, 2)", "call h((1),2)", "call h(1)"),
    ] {
        assert_eq!(unit(entry, left), unit(entry, right), "{left} {right}");
        assert_ne!(unit(entry, left), unit(entry, other), "{left} {other}");
    }
}

// Both name the function of the table, and they are two constructs.
#[test]
fn a_call_form_is_not_equal_to_a_call() {
    let calls = &mut UserCallTable::new();
    calls.insert("f", 1);
    let program = |source| parse_program(source, calls, &mut context()).unwrap();
    assert_ne!(program("{ call f(2) }"), program("{ f(2) }"));
    assert_eq!(program("{ call f(2) }"), program("{ call f((2)) }"));
}

// ---------------------------------------------------------------------------
// Literals and calls in a function value

// A function value is built of terms, and neither a literal nor a call of a
// user function has one. It fails at that node as the term of an expression
// does, after the one unit of the node.
#[test]
fn a_literal_or_a_user_call_in_a_function_value_is_unsupported() {
    for (source, from, to) in [
        ("{ \"a\" }", 2, 5),
        ("{ true }", 2, 6),
        ("{ g(x) }", 2, 6),
        ("{ derivative([x], x, 1) }", 13, 16),
        ("{ substitute(g(x), x = 1) }", 13, 17),
    ] {
        let tree = || {
            let read = read_program_tree(source, &table(), &mut context());
            read.unwrap().expressions
        };
        let value = |context: &mut Context| {
            let scope = Assumptions::new();
            FunctionValue::build_from_syntax_tree(source, tree(), scope, context).unwrap_err()
        };
        let term = |context: &mut Context| {
            let tree = tree();
            let root = tree.nodes.len() - 1;
            let built = SyntaxTerms::new(tree).term(source, root, context);
            built.unwrap_err()
        };
        let builders: [&dyn Fn(&mut Context) -> Error; 2] = [&value, &term];
        for build in builders {
            let c = &mut context();
            let expected = (ErrorKind::Fault(Unsupported), from, to);
            assert_eq!(place(&build(c)), expected, "{source}");
            assert_eq!(c.work_used(), 1, "{source}");
            let c = &mut under(Limits::new().with_max_work(0));
            let expected = (ErrorKind::ResourceLimit, from, to);
            assert_eq!(place(&build(c)), expected, "{source}");
        }
    }
}

// ---------------------------------------------------------------------------
// The nodes, the depth and the charges

/// `count` nodes of `source` are admitted and one less is not.
fn check_nodes(entry: Entry, source: &str, count: u64) {
    let limits = |nodes| Limits::new().with_max_nodes(nodes);
    parse(entry, source, &mut under(limits(count))).unwrap();
    let (field, amount, ..) = exceeded(entry, source, limits(count - 1));
    let expected = (LimitField::Nodes, LimitAmount::Required(count));
    assert_eq!((field, amount), expected, "{source}");
}

// A program, a block, a statement, a function, a parameter, a call form, a
// command and a word are one node each, and so is a chain of any length. The
// statement that defines a local function is the function. The nodes that the
// parser adds to a chain are none.
#[test]
fn the_nodes_of_a_unit_are_counted() {
    for (entry, source, count) in [
        (Program, "{ 1; 2; 3 }", 8),
        (Program, "{ let x = 1; return x + 2 }", 8),
        (Function, "fn f(x, y) = x + y", 6),
        (Program, "{ a - b }", 6),
        (
            Program,
            "{ for j in l do { if j == 0 then { 1 } else { call g(-j) } } }",
            17,
        ),
        (Program, "{ run col-field(r, then) }", 6),
        (Program, "{ fn g(x) = x^2; call g(3) }", 10),
        (Function, "fn h(x, y) := { 1 }", 6),
        (Call, "call h(1, x - y)", 5),
    ] {
        check_nodes(entry, source, count);
        assert_eq!(measured(source, &unit(entry, source)).0, count, "{source}");
    }
    let chain = format!("x{}", " - x".repeat(500));
    let compiled = unit(Expression, &chain);
    assert_eq!(measured("a chain", &compiled), (502, 2));
}

// The contract of the parser states these numbers.
#[test]
fn the_examples_of_the_contract_have_their_nodes_depth_and_charges() {
    for (entry, source, nodes, depth) in [
        (Expression, "((x))", 1, 1),
        (Expression, "1+1+1+1", 5, 2),
        (Expression, "a - b", 3, 2),
        (Expression, "a + -b", 4, 3),
        (Program, "{ 1 }", 4, 2),
        (Program, "{ run col-len(run iter-collect(s)) }", 6, 4),
        (Function, "fn f(x) = x + 1", 5, 3),
    ] {
        let compiled = unit(entry, source);
        assert_eq!(measured(source, &compiled), (nodes, depth), "{source}");
    }
    for (entry, source, work) in [
        (Expression, "f(x, 1) + c()", 25),
        (Function, "fn f(x, y) := { let z = x + y; return z }", 61),
    ] {
        let c = &mut context();
        parse(entry, source, c).unwrap();
        assert_eq!(c.work_used(), work, "{source}");
    }
}

// The first node in postorder that is too deep is the one that the error
// names, though the reading admits the text.
#[test]
fn the_depth_is_checked_at_the_first_node_that_exceeds_it() {
    for (entry, source, depth, from, to) in [
        (Program, "{ x^2*3 + 1 }", 5, 2, 3),
        (
            Program,
            "{ run col-len(run iter-collect(x^2*3 + 1)) }",
            7,
            31,
            32,
        ),
        (Expression, "1 + x^2*3", 4, 4, 5),
        (Expression, "-x*2", 3, 1, 2),
        (Expression, "sin(x)*2", 3, 4, 5),
        (Program, "{ let y = x^2*3 + 1 }", 5, 10, 11),
        (Program, "{ return x^2*3 + 1 }", 5, 9, 10),
        (Program, "{ for k in x^2*3 + 1 do { 1 } }", 5, 11, 12),
        (Program, "{ if x^2*3 + 1 then { 1 } else { 1 } }", 5, 5, 6),
        (Function, "fn h(x) = x^2*3 + 1", 5, 10, 11),
        (Program, "{ fn h(x) = x*2*3 + 1 }", 5, 12, 13),
        (Program, "{ fn h() := { x } }", 4, 14, 15),
        (
            Program,
            "{ if not(x*2 == 1) then { 1 } else { 1 } }",
            5,
            9,
            10,
        ),
        (Call, "call h(1, {a: x*2 + 1})", 5, 14, 15),
    ] {
        let limits = |depth| Limits::new().with_max_depth(depth);
        read(entry, source, &mut under(limits(depth - 1))).unwrap();
        parse(entry, source, &mut under(limits(depth))).unwrap();
        assert_eq!(
            exceeded(entry, source, limits(depth - 1)),
            (LimitField::Depth, LimitAmount::Required(depth), from, to),
            "{source}"
        );
        assert_eq!(measured(source, &unit(entry, source)).1, depth, "{source}");
    }
}

// `parse` reads the same syntax tree, and its term is a number. The expression
// is deeper than its syntax: 4 against 2, and 129 against 66.
#[test]
fn an_expression_can_be_too_deep_where_its_term_is_not() {
    let nested = nested("(", 64, "1", "*2 + 1)");
    for (source, depth, value) in [
        ("1^2*3 + 1", 4, "4"),
        (nested.as_str(), 129, "36893488147419103231"),
    ] {
        let limits = Limits::new().with_max_depth(depth - 1);
        let term = crate::parse(source, &mut under(limits)).unwrap();
        assert_eq!(term.display(&mut context()).unwrap(), value);
        let first = source.find('1').unwrap();
        assert_eq!(
            exceeded(Expression, source, limits),
            (
                LimitField::Depth,
                LimitAmount::Required(depth),
                first,
                first + 1
            )
        );
    }
}

// Under a depth of 1 the reading fails at the `{`.
#[test]
fn the_number_of_statements_adds_no_depth() {
    let source = format!("{{ {} }}", ["1"; 1000].join("; "));
    let limits = |depth| Limits::new().with_max_depth(depth);
    parse(Program, &source, &mut under(limits(2))).unwrap();
    assert_eq!(
        exceeded(Program, &source, limits(1)),
        (LimitField::Depth, LimitAmount::Required(2), 0, 1)
    );
}

// The ranges of the nodes in the order in which they are checked and charged:
// a node after those in it, the parameters of a function and the words of a
// command right before it, and a program, over the range of its block, last.
#[test]
fn a_node_is_checked_and_charged_at_its_own_range() {
    let cases: [(Entry, &str, &[&str]); 4] = [
        (
            Expression,
            "f(a, (b - c)) + -d",
            &[
                "a",
                "b",
                "c",
                "b - c",
                "f(a, (b - c))",
                "d",
                "-d",
                "f(a, (b - c)) + -d",
            ],
        ),
        (
            Function,
            "fn h(x, y) = 2/z",
            &["2", "z", "2/z", "x", "y", "fn h(x, y) = 2/z"],
        ),
        (
            Program,
            "program { fn h(v) := { 7 }; return run precision(q, down, 3, 4) }",
            &[
                "7",
                "7",
                "{ 7 }",
                "v",
                "fn h(v) := { 7 }",
                "q",
                "3",
                "4",
                "down",
                "run precision(q, down, 3, 4)",
                "return run precision(q, down, 3, 4)",
                "{ fn h(v) := { 7 }; return run precision(q, down, 3, 4) }",
                "{ fn h(v) := { 7 }; return run precision(q, down, 3, 4) }",
            ],
        ),
        (Call, "call h([p], q)", &["p", "[p]", "q", "call h([p], q)"]),
    ];
    for (entry, source, ranges) in cases {
        let c = &mut context();
        read(entry, source, c).unwrap();
        let (reading, c) = (c.work_used(), &mut context());
        parse(entry, source, c).unwrap();
        let count = ranges.len() as u64;
        assert_eq!(c.work_used(), reading + count, "{source}");
        for (place, range) in ranges.iter().enumerate() {
            let start = source.find(range).unwrap();
            let work = reading + place as u64;
            assert_eq!(
                exceeded(entry, source, Limits::new().with_max_work(work)),
                (
                    LimitField::Work,
                    LimitAmount::Required(work + 1),
                    start,
                    start + range.len()
                ),
                "{source}: {range}"
            );
        }
    }
}

// Eight loops have more compiled nodes than syntax nodes: the block of each is
// one more. So the reading admits 40 nodes, and the `x` after the loops, which
// is too deep under a depth of 4, is the 41st to compile.
#[test]
fn a_node_is_checked_for_its_depth_then_counted_then_charged() {
    let source = format!("{{ {}x^2*3 + 1 }}", "for a in l do { 1 }; ".repeat(8));
    let c = &mut context();
    read(Program, &source, c).unwrap();
    let work = c.work_used() + 40;
    let limits = Limits::new().with_max_nodes(40).with_max_work(work);
    let deep = exceeded(Program, &source, limits.with_max_depth(4));
    assert_eq!(
        (deep.0, deep.1),
        (LimitField::Depth, LimitAmount::Required(5))
    );
    let many = exceeded(Program, &source, limits);
    assert_eq!(
        (many.0, many.1),
        (LimitField::Nodes, LimitAmount::Required(41))
    );
    let costly = exceeded(Program, &source, Limits::new().with_max_work(work));
    assert_eq!(costly.0, LimitField::Work);
    let start = 2 + 21 * 8;
    for (_, _, from, to) in [deep, many, costly] {
        assert_eq!((from, to), (start, start + 1));
    }
}

/// A context whose request is cancelled at the charge after `charges` ones,
/// and the count of its charges.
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

/// Inputs with the tokens, the end of the input among them, the numbers of one
/// digit and the syntax nodes that their reading charges, and with their
/// compiled nodes.
const CHARGED: [(Entry, &str, u64, u64, u64, u64); 5] = [
    (Expression, "f(x, 1) + sin(y)", 12, 1, 6, 6),
    (
        Function,
        "fn h(x, y) := { let z = x + y; return z }",
        20,
        0,
        9,
        10,
    ),
    (
        Program,
        "program { for k in list(1, 2) do { let y = k; y }; call g(1) }",
        28,
        3,
        11,
        14,
    ),
    (Call, "call g(1, call f(2), [3])", 16, 3, 6, 6),
    (
        Program,
        "{ let n = run col-len(run iter-collect(s)); run precision(n, nearest) }",
        23,
        0,
        8,
        10,
    ),
];

/// The temporary that a request holds while it reads.
const HELD: Storage = Storage::new(2, 16);

/// Reads `source` in `context`, with the temporary `HELD` reserved and only the
/// function `f` of an expression in the table, and checks that what the request
/// retains is the same afterwards.
fn request(entry: Entry, source: &str, context: &mut Context) -> Result<Unit> {
    let calls = &mut UserCallTable::new();
    if entry == Expression {
        calls.insert("f", 2);
    }
    let held = context.reserve(HELD).unwrap();
    let read = parse_with(entry, calls, source, context);
    assert_eq!(context.retained(), HELD, "{source}");
    context.release(held);
    read
}

// Under one unit or one node less than it needs, and when it is cancelled at
// any of its charges, an entry point fails with a span, and the request
// retains what it did before. A token charges a unit per byte.
#[test]
fn the_entry_points_charge_the_reading_and_then_every_node() {
    for (entry, source, tokens, digits, syntax, nodes) in CHARGED {
        let work = source.len() as u64 + 1 + digits + syntax + nodes;
        let charges = tokens + digits + syntax + nodes;
        let (mut c, polls) = cancelled_after(u64::MAX);
        request(entry, source, &mut c).unwrap();
        assert_eq!(c.work_used(), work, "{source}");
        assert_eq!(polls.load(Ordering::SeqCst), charges, "{source}");
        for allowed in 0..charges {
            let error = request(entry, source, &mut cancelled_after(allowed).0).unwrap_err();
            assert_eq!(error.kind(), ErrorKind::Cancelled, "{source}: {allowed}");
            assert!(error.span().is_some(), "{source}: {allowed}");
        }
        let limited = |limits| request(entry, source, &mut under(limits));
        limited(Limits::new().with_max_work(work)).unwrap();
        for budget in 0..work {
            let error = limited(Limits::new().with_max_work(budget)).unwrap_err();
            let field = LimitId::Field(LimitField::Work);
            assert_eq!(error.exceeded().unwrap().id(), &field, "{source}: {budget}");
            assert!(error.span().is_some(), "{source}: {budget}");
        }
        limited(Limits::new().with_max_nodes(nodes + HELD.nodes)).unwrap();
        for allowed in 0..nodes {
            let error = limited(Limits::new().with_max_nodes(allowed + HELD.nodes)).unwrap_err();
            let field = LimitId::Field(LimitField::Nodes);
            let exceeded = error.exceeded().unwrap();
            assert_eq!(exceeded.id(), &field, "{source}: {allowed}");
        }
    }
}

// ---------------------------------------------------------------------------
// Deep nesting

/// `count` times `open`, `inner`, and as many times `close`.
pub(super) fn nested(open: &str, count: usize, inner: &str, close: &str) -> String {
    format!("{}{inner}{}", open.repeat(count), close.repeat(count))
}

/// Runs `test` on a thread with a stack of 2 MiB.
pub(super) fn on_a_small_stack(test: impl FnOnce() + Send + 'static) {
    let thread = std::thread::Builder::new().stack_size(2 * 1024 * 1024);
    thread.spawn(test).unwrap().join().unwrap();
}

// Loops and commands are as deep as their text; a local function and an
// operation of an expression are deeper.
#[test]
fn deep_units_are_compiled_compared_cloned_and_dropped_on_a_2_mib_stack() {
    const DEPTH: usize = 20_000;
    on_a_small_stack(|| {
        let commands = nested("run iter-list(", DEPTH, "x", ")");
        for (entry, source, depth) in [
            (
                Program,
                nested("{ for x in l do ", DEPTH - 1, "{ 1 }", " }"),
                20_001,
            ),
            (Program, format!("{{ {commands} }}"), 20_002),
            (
                Program,
                nested("{ fn h() := ", DEPTH, "{ 1 }", " }"),
                40_002,
            ),
            (
                Program,
                nested("{ if x then ", DEPTH, "{ 1 }", " else { 2 } }"),
                20_002,
            ),
            (Expression, nested("(", DEPTH, "x", "*2 + 1)"), 40_001),
            (
                Function,
                format!("fn h(x) = {}1", "-".repeat(DEPTH)),
                20_002,
            ),
            (Call, nested("call h(", DEPTH, "1", ")"), 20_001),
        ] {
            let limits = Limits::new()
                .with_max_input_bytes(u64::MAX)
                .with_max_nodes(u64::MAX)
                .with_max_work(u64::MAX);
            let deep = limits.with_max_depth(depth);
            let compiled = parse(entry, &source, &mut under(deep)).unwrap();
            let start = &source[..source.len().min(40)];
            let copy = compiled.clone();
            assert!(copy == compiled, "{start}");
            let place = source.rfind(['1', 'x']).unwrap();
            let other = format!("{}3{}", &source[..place], &source[place + 1..]);
            let other = parse(entry, &other, &mut under(deep)).unwrap();
            assert!(other != compiled, "{start}");
            drop((copy, compiled, other));
            let (field, amount, ..) = exceeded(entry, &source, limits.with_max_depth(depth - 1));
            assert_eq!(
                (field, amount),
                (LimitField::Depth, LimitAmount::Required(depth)),
                "{start}"
            );
        }
    });
}

// The default `max_depth` is 128. The value inside 127 blocks, or inside a
// block and 126 commands, is at that depth.
#[test]
fn the_default_depth_admits_127_blocks_and_126_commands() {
    on_a_small_stack(|| {
        let blocks = |count: usize| nested("{ for x in l do ", count - 1, "{ 1 }", " }");
        let commands = |count| format!("{{ {} }}", nested("run iter-list(", count, "x", ")"));
        for (admitted, rejected, last) in [
            (blocks(127), blocks(128), 127 * 16),
            (commands(126), commands(127), 2 + 126 * 14 + 13),
        ] {
            assert_eq!(measured("deep", &unit(Program, &admitted)).1, 128);
            assert_eq!(
                exceeded(Program, &rejected, Limits::new()),
                (
                    LimitField::Depth,
                    LimitAmount::Required(129),
                    last,
                    last + 1
                )
            );
        }
    });
}

// ---------------------------------------------------------------------------
// The operands of the releases before

// Every operand of `input` in the vectors and the fixtures is read with an
// empty table as without one: to the same tree or the same error, with the
// same work. Every one that is read compiles under the default limits too.
#[test]
fn an_empty_table_reads_every_operand_of_the_earlier_releases_as_without_one() {
    use syntax_operands::{Start, command_line_cases, fixtures};
    let sources = [
        syntax_operands::answer_vectors(),
        command_line_cases(),
        syntax_operands::library_observations(),
        syntax_operands::root_calls(),
        fixtures(),
    ];
    let operands = sources.iter().flatten().flatten();
    let inputs: Vec<&str> = operands
        .filter(|(start, _)| *start == Start::Input)
        .map(|(_, text)| text.as_str())
        .collect();
    assert_eq!(inputs.len(), 21_337);
    let empty = &UserCallTable::new();
    let mut compiled = 0;
    for source in inputs {
        let (without, with) = (&mut context(), &mut context());
        let expected = read_tree(source, without);
        let read = read_tree_with_calls(source, empty, with);
        assert_eq!(with.work_used(), without.work_used(), "{source}");
        let c = &mut context();
        let unit = parse_with_calls(source, empty, c);
        match (expected, read, unit) {
            (Ok(expected), Ok(read), Ok(unit)) => {
                assert_eq!(format!("{read:?}"), format!("{expected:?}"), "{source}");
                let (count, _) = measured(source, &Unit::Expression(unit));
                assert_eq!(c.work_used(), with.work_used() + count, "{source}");
                compiled += 1;
            }
            (Err(expected), Err(read), Err(unit)) => {
                for error in [read, unit] {
                    assert_eq!(place(&error), place(&expected), "{source}");
                    let limits = (error.exceeded(), expected.exceeded());
                    assert_eq!(format!("{:?}", limits.0), format!("{:?}", limits.1));
                }
                assert_eq!(c.work_used(), with.work_used(), "{source}");
            }
            (expected, read, unit) => panic!("{source}: {expected:?} {read:?} {unit:?}"),
        }
    }
    // Among the others are the two whose text is too deep.
    assert_eq!(compiled, 20_740);
}

// ---------------------------------------------------------------------------
// Operations that this release does not have

#[test]
fn member_and_promote_are_no_operations() {
    for (operation, input) in [("member", "Q"), ("promote", "lo")] {
        let outcome = execute(&Request::new(operation, "x", input), &mut context());
        let error = outcome.into_result().unwrap_err();
        assert_eq!(error.kind(), ErrorKind::Fault(Unsupported), "{operation}");
        assert_eq!(error.span(), None, "{operation}");
    }
}

// ---------------------------------------------------------------------------
// Random input

/// Tokens of the grammars, whole and in parts, their words, short pieces of
/// programs, and characters outside ASCII: letters, combining characters and
/// spaces that no one sees. The names of the commands come beside them.
const PIECES: [&str; 122] = [
    "+",
    "-",
    "*",
    "/",
    "^",
    "(",
    ")",
    ",",
    "=",
    "==",
    "!=",
    "<",
    "<=",
    ">",
    ">=",
    "[",
    "]",
    "{",
    "}",
    ":",
    ":=",
    ";",
    "!",
    "&",
    ".",
    "\"",
    "\\",
    " ",
    " ",
    "\n",
    "\t",
    "{ ",
    " }",
    "; ",
    ", ",
    "0",
    "1",
    "2.50",
    "007",
    "\"a\"",
    "\"\\u{e9}\"",
    "\"\\",
    "\\u{",
    "x",
    "y",
    "f",
    "g",
    "c",
    "_",
    "f(",
    "g(x)",
    "c()",
    "f(1, x)",
    "pi",
    "i",
    "undefined",
    "unknown",
    "true",
    "false",
    "sin",
    "sin(x)",
    "abs(",
    "piecewise(",
    "derivative(",
    "substitute(",
    "root(",
    "croot(",
    "list(",
    "tuple(",
    "record(",
    "map(",
    "not(",
    "and(",
    "or(",
    "defined(",
    "is_real(",
    "reals",
    "union",
    "field_element",
    "fn ",
    "program ",
    "let ",
    "for ",
    " in ",
    " do ",
    "return ",
    "if ",
    " then ",
    " else ",
    "call ",
    "run ",
    "nearest",
    "away",
    "fn h(x) = ",
    "fn h(x, y) := { ",
    "let x = ",
    "for k in x do { ",
    "if x then { 1 } else { ",
    "x == 1",
    "return x",
    "call f(",
    "call g(1)",
    "call h()",
    "[1, 2]",
    "{a: 1}",
    "{1: x}",
    "(1, x)",
    "{a: 1, a: x}",
    "fn h(x, x) = 1",
    "let pi = 1",
    "run iter-sum(x)",
    "é",
    "名",
    "𝕏",
    "😀",
    "e\u{301}",
    "\u{301}",
    "\u{a0}",
    "\u{200b}",
    "\u{2028}",
    "\u{feff}",
    "\u{0}",
];

/// The place in a count of outcomes of reading `source` from `entry` under
/// `limits`: it is read, or it fails at whole characters of its text with one
/// of four kinds.
fn outcome(entry: Entry, source: &str, limits: Limits) -> usize {
    let error = match parse(entry, source, &mut under(limits)) {
        Ok(_) => return 0,
        Err(error) => error,
    };
    let (kind, from, to) = place(&error);
    let at = source.get(from..to);
    assert!(at.is_some(), "{entry:?} {source:?}: {from}..{to}");
    match kind {
        ErrorKind::Fault(Syntax) => 1,
        ErrorKind::Fault(InvalidBinding) => 2,
        ErrorKind::Fault(Unsupported) => 3,
        ErrorKind::ResourceLimit => 4,
        other => panic!("{entry:?} {source:?}: {other:?}"),
    }
}

/// The limits of a round: small ones in every fourth.
fn limits_of(round: usize) -> Limits {
    match round % 16 {
        3 => Limits::new().with_max_nodes(3),
        7 => Limits::new().with_max_depth(3),
        11 => Limits::new().with_max_work(20),
        15 => Limits::new().with_max_input_bytes(20),
        _ => Limits::new(),
    }
}

/// One of the pieces or of the names of the commands.
fn piece(random: &mut Sequence) -> &'static str {
    let place = random.index(PIECES.len() + PROGRAM_COMMANDS.len());
    match PIECES.get(place) {
        Some(piece) => piece,
        None => PROGRAM_COMMANDS[place - PIECES.len()].name,
    }
}

#[test]
fn seeded_10000_random_texts_are_read_or_fail_at_whole_characters() {
    let mut random = Sequence::new(0x5EED_0000_0306_0002);
    let frames = [
        ("", ""),
        ("", ""),
        ("{ ", " }"),
        ("fn h(x) = ", ""),
        ("fn h(x) := { ", " }"),
        ("call h(", ")"),
    ];
    let mut outcomes = [0_u32; 5];
    for round in 0..10_000 {
        let (open, close) = *random.pick(&frames);
        let mut source = String::from(open);
        for _ in 0..random.next_in(1, 12) {
            source.push_str(piece(&mut random));
        }
        source.push_str(close);
        for entry in ENTRIES {
            outcomes[outcome(entry, &source, limits_of(round))] += 1;
        }
    }
    assert!(outcomes.iter().all(|count| *count >= 20), "{outcomes:?}");
}

/// Writes inputs by the productions of programs. An input is in the grammar by
/// the way it is made, and the writer counts the productions and the commands
/// that it uses.
pub(super) struct Writer {
    random: Sequence,
    text: String,
    /// Whether an operand may be a literal: not in an expression, which is
    /// also what the body of an immediate function is.
    literals: bool,
    uses: BTreeMap<&'static str, u32>,
}

impl Writer {
    pub(super) fn new(seed: u64) -> Self {
        Self {
            random: Sequence::new(seed),
            text: String::new(),
            literals: true,
            uses: BTreeMap::new(),
        }
    }

    /// Writes one input of `entry`.
    pub(super) fn write(&mut self, entry: Entry, depth: usize) -> String {
        self.text.clear();
        self.literals = entry != Expression;
        match entry {
            Expression => self.expr(depth),
            Function => {
                self.used("fn_input");
                self.function(depth);
            }
            Program => {
                self.used("program_input");
                if self.coin() {
                    self.put("program");
                }
                self.block(depth);
            }
            Call => {
                self.used("call_input");
                self.call_form(depth);
            }
        }
        self.text.clone()
    }

    fn used(&mut self, production: &'static str) {
        *self.uses.entry(production).or_default() += 1;
    }

    /// A token, now and then after whitespace, and always where it would run
    /// into the word before it.
    fn put(&mut self, token: &str) {
        let part = |character: char| character.is_ascii_alphanumeric() || character == '_';
        let joined = self.text.ends_with(part) && token.starts_with(part);
        let spaces = if joined {
            &[" ", "\n", " \t "][..]
        } else {
            &["", "", "", " ", "\n\t"][..]
        };
        self.text.push_str(self.random.pick(spaces));
        self.text.push_str(token);
    }

    fn put_one(&mut self, tokens: &[&str]) {
        let token = self.random.pick(tokens);
        self.put(token);
    }

    fn coin(&mut self) -> bool {
        self.random.index(2) == 0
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

    fn function(&mut self, depth: usize) {
        self.used("fn_def");
        self.put("fn");
        self.put_one(&["h", "do", "is_prime", "union"]);
        self.put("(");
        let count = self.random.index(4);
        if count > 0 {
            self.used("param_list");
        }
        self.items(count, ")", |writer, place| {
            writer.put(["x", "in", "sin"][place]);
        });
        if self.coin() {
            self.put(":=");
            self.block(depth.saturating_sub(1));
        } else {
            self.put("=");
            let literals = std::mem::take(&mut self.literals);
            self.expr(depth);
            self.literals = literals;
        }
    }

    fn block(&mut self, depth: usize) {
        self.used("block");
        self.put("{");
        let count = 1 + self.random.index(3);
        self.statement(depth, count == 1);
        for place in 1..count {
            self.put(";");
            self.statement(depth, place == count - 1);
        }
        self.put("}");
    }

    /// A statement; only the last one of a block returns or branches.
    fn statement(&mut self, depth: usize, last: bool) {
        self.used("stmt");
        let inner = depth.saturating_sub(1);
        match self.random.index(if last { 8 } else { 5 }) {
            0 => {
                self.used("let_stmt");
                self.put("let");
                self.put_one(&["x", "then", "let", "list"]);
                self.put("=");
                self.value(depth, true);
            }
            1 if depth > 0 => self.function(inner),
            2 if depth > 0 => {
                self.used("for_stmt");
                self.put("for");
                self.put_one(&["k", "in", "run", "true"]);
                self.put("in");
                self.value(depth, true);
                self.put("do");
                self.block(inner);
            }
            5 => {
                self.used("return_stmt");
                self.put("return");
                self.value(depth, true);
            }
            6 | 7 if depth > 0 => {
                self.used("if_stmt");
                self.put("if");
                self.used("prog_cond");
                if self.coin() {
                    self.condition(depth);
                } else {
                    self.value(depth, false);
                }
                self.put("then");
                self.block(inner);
                self.put("else");
                self.block(inner);
            }
            _ => self.value(depth, true),
        }
    }

    /// A value of a program, which starts with a truth value only if `truth`.
    fn value(&mut self, depth: usize, truth: bool) {
        self.used("prog_expr");
        match self.random.index(if depth == 0 { 1 } else { 5 }) {
            1 => self.call_form(depth - 1),
            2 | 3 => self.command(depth - 1),
            _ => self.chain(depth, truth),
        }
    }

    /// A call form, with the arguments that the table asks for.
    fn call_form(&mut self, depth: usize) {
        self.used("call_form");
        let count = self.random.index(4);
        let calls = [("f", 2), ("g", 1), ("c", 0), ("h", count), ("call", count)];
        let (name, count) = *self.random.pick(&calls);
        self.put("call");
        self.put(name);
        self.put("(");
        self.items(count, ")", |writer, _| writer.value(depth, true));
    }

    fn command(&mut self, depth: usize) {
        self.used("command_form");
        self.used("command_name");
        let command: ProgramCommand = *self.random.pick(&PROGRAM_COMMANDS);
        self.used(command.name);
        self.put("run");
        self.put(command.name);
        self.put("(");
        let count = match command.counts {
            Some(counts) => *self.random.pick(counts),
            None => self.random.index(4),
        };
        self.items(count, ")", |writer, place| {
            writer.used("command_operand");
            let words: &[&str] = match command.operand(place) {
                ProgramOperandKind::Value => return writer.value(depth, true),
                ProgramOperandKind::AnyWord => &["name", "pi", "true", "then", "f"],
                ProgramOperandKind::Word(words) => words,
            };
            writer.used("operand_word");
            writer.put_one(words);
        });
    }

    fn expr(&mut self, depth: usize) {
        self.chain(depth, true);
    }

    /// An expression or a literal, which starts with a truth value only if
    /// `truth`.
    fn chain(&mut self, depth: usize, truth: bool) {
        self.unary(depth, truth);
        while self.random.index(3) == 0 {
            self.put_one(&["+", "-", "*", "/"]);
            self.unary(depth, true);
        }
    }

    fn unary(&mut self, depth: usize, truth: bool) {
        if self.random.index(6) == 0 {
            self.put("-");
            return self.unary(depth, true);
        }
        self.primary(depth, truth);
        if self.random.index(6) == 0 {
            self.put("^");
            self.unary(depth, true);
        }
    }

    /// An operand; at depth 0 it is one token.
    fn primary(&mut self, depth: usize, truth: bool) {
        let inner = depth.saturating_sub(1);
        let kinds = match (depth, self.literals) {
            (0, _) => 4,
            (_, false) => 10,
            (_, true) => 15,
        };
        match self.random.index(kinds) {
            0 | 1 => self.put_one(&["0", "7", "042", "1.5", "0.250"]),
            2 if truth => self.put_one(&["true", "false"]),
            2 | 3 => self.put_one(&["x", "y", "k", "f", "in", "then", "run", "pi", "undefined"]),
            4 => {
                self.put("(");
                self.expr(inner);
                self.put(")");
            }
            5 | 6 => {
                self.used("user_call");
                self.call(&[("f", 2), ("g", 1), ("c", 0)], inner);
            }
            7 => self.call(
                &[("sin", 1), ("rootn", 2), ("root", 2), ("croot", 2)],
                inner,
            ),
            8 | 9 => self.special_form(inner),
            10 => self.put_one(&["\"\"", "\"a\"", "\"é {;\\u{1F600}\\n\""]),
            11 => {
                self.put("[");
                let count = self.random.index(4);
                self.items(count, "]", |writer, _| writer.expr(inner));
            }
            12 => {
                let count = self.random.index(4);
                let head = ["list", "tuple"][self.random.index(2)];
                self.call(&[(head, count)], inner);
            }
            13 => {
                self.put("{");
                let count = 1 + self.random.index(3);
                self.items(count, "}", |writer, place| {
                    writer.put(["a", "pi", "true_"][place]);
                    writer.put(":");
                    writer.expr(inner);
                });
            }
            _ => {
                self.put("{");
                let count = self.random.index(4);
                self.items(count, "}", |writer, place| {
                    let key = [["true", "-01"], ["\"a\"", "2"], ["false", "\"\""]][place];
                    writer.put_one(&key);
                    writer.put(":");
                    writer.expr(inner);
                });
            }
        }
    }

    /// A call of one of `heads`, each with the number of its arguments.
    fn call(&mut self, heads: &[(&str, usize)], depth: usize) {
        let (head, count) = *self.random.pick(heads);
        self.put(head);
        self.put("(");
        self.items(count, ")", |writer, _| writer.expr(depth));
    }

    fn special_form(&mut self, depth: usize) {
        match self.random.index(3) {
            0 => {
                self.put("piecewise");
                self.put("(");
                self.condition(depth);
                self.put(",");
                self.items(2, ")", |writer, _| writer.expr(depth));
            }
            1 => {
                self.put("derivative");
                self.put("(");
                self.expr(depth);
                self.put(",");
                self.put("x");
                self.put(",");
                self.expr(depth);
                self.put(")");
            }
            _ => {
                self.put("substitute");
                self.put("(");
                self.expr(depth);
                self.put(",");
                let count = 1 + self.random.index(2);
                self.items(count, ")", |writer, place| {
                    writer.put(["x", "f"][place]);
                    writer.put("=");
                    writer.expr(depth);
                });
            }
        }
    }

    /// A condition; one in an expression is of the grammar of expressions.
    fn condition(&mut self, depth: usize) {
        if self.literals {
            self.used("lit_condition");
        }
        let inner = depth.saturating_sub(1);
        match self.random.index(if depth == 0 { 3 } else { 6 }) {
            0 => self.put_one(&["true", "false"]),
            3 | 4 => {
                let (head, count) = *self.random.pick(&[("not", 1), ("and", 2), ("or", 3)]);
                self.put(head);
                self.put("(");
                self.items(count, ")", |writer, _| writer.condition(inner));
            }
            5 => self.call(&[("defined", 1), ("is_real", 1)], inner),
            _ => {
                self.chain(inner, false);
                self.put_one(&["==", "!=", "<", "<=", ">", ">="]);
                self.expr(inner);
            }
        }
    }
}

/// The productions of programs and user functions.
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
    "prog_expr",
    "prog_cond",
    "lit_condition",
    "call_form",
    "command_form",
    "command_name",
    "command_operand",
    "operand_word",
];

/// `source` with a piece put in at a random character, that character taken
/// out, or the one put in the place of the other, by `round`.
fn with_a_change(random: &mut Sequence, source: &str, round: usize) -> String {
    let characters: Vec<char> = source.chars().collect();
    let place = random.index(characters.len());
    let mut changed: String = characters[..place].iter().collect();
    if !round.is_multiple_of(3) {
        changed.push_str(piece(random));
    }
    let rest = if round % 3 == 1 { place } else { place + 1 };
    changed.extend(&characters[rest..]);
    changed
}

// Every input that the productions make is read and compiled. Its nodes and
// its depth are those that its unit has, each node costs one unit, and a limit
// admits it exactly when it admits the reading and the unit.
#[test]
fn seeded_2000_written_programs_use_every_production_and_command() {
    let mut writer = Writer::new(0x5EED_0000_0306_0003);
    let mut outcomes = [0_u32; 5];
    for round in 0..2_000 {
        let entry = ENTRIES[round % 4];
        let source = writer.write(entry, 1 + round / 4 % 3);
        let c = &mut context();
        if let Err(error) = read(entry, &source, c) {
            panic!("{entry:?} {source:?}: {error}");
        }
        let (reading, c) = (c.work_used(), &mut context());
        let unit = parse(entry, &source, c).unwrap();
        let (count, depth) = measured(&source, &unit);
        assert_eq!(c.work_used(), reading + count, "{source:?}");
        let nodes = |nodes| Limits::new().with_max_nodes(nodes);
        let levels = |depth| Limits::new().with_max_depth(depth);
        for (limits, admitted) in [
            (nodes(count), true),
            (nodes(count - 1), false),
            (levels(depth), true),
            (levels(depth - 1), false),
        ] {
            let admitted = admitted && read(entry, &source, &mut under(limits)).is_ok();
            let parsed = parse(entry, &source, &mut under(limits));
            assert_eq!(parsed.is_ok(), admitted, "{source:?}: {limits:?}");
        }
        let changed = with_a_change(&mut writer.random, &source, round);
        // By `round / 4`, for `round % 4` gives the entry.
        outcomes[outcome(entry, &changed, limits_of(round / 4))] += 1;
    }
    let commands = PROGRAM_COMMANDS.iter().map(|command| (command.name, 20));
    let productions = PRODUCTIONS.iter().map(|production| (*production, 100));
    for (name, least) in productions.chain(commands) {
        let count = writer.uses.get(name).copied().unwrap_or_default();
        assert!(count >= least, "{name}: {count}");
    }
    assert!(outcomes.iter().all(|count| *count > 0), "{outcomes:?}");
}
