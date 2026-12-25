//! Unit tests of the stages of the parser: the tokens and their charges, the
//! shape of the syntax tree, the operation spans that the builder puts on the
//! errors of the term core, and the terms put in the place of nodes.

use std::collections::BTreeSet;
use std::sync::atomic::Ordering;

use super::build::{SyntaxElement, SyntaxTerms};
use super::lexer::{LexMode, SyntaxTokenKind, next_token};
use super::literal_tests::cancelled_after;
use super::parser::{read, read_binding, read_condition, read_literal, read_scope};
use super::tree::{
    SyntaxEntry, SyntaxLiteral, SyntaxOperator, SyntaxRange, SyntaxShape, SyntaxTree, text_at,
};
use super::{
    UserCallTable, parse, parse_condition, parse_scope, read_condition_tree, read_tree_with_calls,
};
use crate::assumptions::Property;
use crate::context::CancelFlag;
use crate::term::Term;
use crate::{Context, Error, ErrorKind, FaultKind, LimitField, LimitId, Limits, Result, Span};

pub(super) fn context() -> Context {
    Context::new(Limits::new(), CancelFlag::new())
}

/// The kinds and ranges of the tokens of `source`, up to the end, and the
/// work that reading them charged.
pub(super) fn tokens(source: &str, mode: LexMode) -> (Vec<(SyntaxTokenKind, usize, usize)>, u64) {
    let mut context = context();
    let mut position = 0;
    let mut read = Vec::new();
    loop {
        let token = next_token(source, &mut position, mode, &mut context).unwrap();
        read.push((token.kind, token.range.start, token.range.end));
        if matches!(token.kind, SyntaxTokenKind::End) {
            return (read, context.work_used());
        }
    }
}

fn tree(source: &str) -> SyntaxTree {
    read(source, &mut context()).unwrap()
}

fn cond_tree(source: &str) -> SyntaxTree {
    read_condition(source, &mut context()).unwrap()
}

/// How many nodes of `nodes` hold each of them, after the check that every
/// node comes after those that it holds.
pub(super) fn held_nodes(label: &str, nodes: &[super::tree::SyntaxNode]) -> Vec<u32> {
    let mut held = vec![0_u32; nodes.len()];
    for (index, node) in nodes.iter().enumerate() {
        let operands: Vec<usize> = match &node.shape {
            SyntaxShape::Number(_)
            | SyntaxShape::Constant
            | SyntaxShape::Undefined
            | SyntaxShape::Symbol
            | SyntaxShape::Truth(_)
            | SyntaxShape::Literal(SyntaxLiteral::Truth(_) | SyntaxLiteral::Text(_)) => Vec::new(),
            SyntaxShape::Negate(operand)
            | SyntaxShape::Reciprocal(operand)
            | SyntaxShape::Predicate { operand, .. }
            | SyntaxShape::Defined(operand)
            | SyntaxShape::Not(operand) => vec![*operand],
            SyntaxShape::Power { base, exponent, .. } => vec![*base, *exponent],
            SyntaxShape::Sum(operands) | SyntaxShape::Product(operands) => {
                operands.iter().map(|operand| operand.node).collect()
            }
            SyntaxShape::Call { arguments, .. }
            | SyntaxShape::UserCall { arguments, .. }
            | SyntaxShape::And(arguments)
            | SyntaxShape::Or(arguments)
            | SyntaxShape::Literal(
                SyntaxLiteral::List(arguments) | SyntaxLiteral::Tuple(arguments),
            ) => arguments.clone(),
            SyntaxShape::Literal(SyntaxLiteral::Record(entries) | SyntaxLiteral::Map(entries)) => {
                entries
                    .iter()
                    .map(|entry: &SyntaxEntry| entry.value)
                    .collect()
            }
            SyntaxShape::Piecewise {
                condition,
                then_branch,
                else_branch,
            } => vec![*condition, *then_branch, *else_branch],
            SyntaxShape::Derivative { expr, order, .. } => vec![*expr, *order],
            SyntaxShape::Substitute { target, bindings } => {
                let mut list = vec![*target];
                list.extend(bindings.iter().map(|binding| binding.value));
                list
            }
            SyntaxShape::Comparison { left, right, .. } => vec![*left, *right],
            SyntaxShape::RealRoot { polynomial, index }
            | SyntaxShape::ComplexRoot { polynomial, index } => vec![*polynomial, *index],
        };
        for operand in operands {
            assert!(operand < index, "{label}");
            held[operand] += 1;
        }
    }
    held
}

pub(super) fn check_postorder(label: &str, nodes: &[super::tree::SyntaxNode]) {
    let held = held_nodes(label, nodes);
    let root = nodes.len() - 1;
    for (index, count) in held.iter().enumerate() {
        assert_eq!(*count, u32::from(index != root), "{label}");
    }
}

// A literal runs over letters, digits, `_` and points; an identifier over
// letters, digits and `_`; whitespace separates tokens; reading the whole
// input charges its bytes and one unit for its end.
#[test]
fn tokens_cover_the_input_and_charge_its_bytes() {
    use SyntaxTokenKind::{
        Assign, Caret, Close, Colon, Comma, End, Equal, Greater, GreaterEqual, Identifier, Less,
        LessEqual, Minus, NotEqual, Number, Open, Plus, Slash, Star,
    };
    let source = " x_1+(2.5e3)*-y^\t2/ 1.x ";
    let (read, work) = tokens(source, LexMode::Core);
    assert_eq!(
        read,
        vec![
            (Identifier, 1, 4),
            (Plus, 4, 5),
            (Open, 5, 6),
            (Number, 6, 11),
            (Close, 11, 12),
            (Star, 12, 13),
            (Minus, 13, 14),
            (Identifier, 14, 15),
            (Caret, 15, 16),
            (Number, 17, 18),
            (Slash, 18, 19),
            (Number, 20, 23),
            (End, 24, 24),
        ]
    );
    assert_eq!(work, source.len() as u64 + 1);
    assert_eq!(tokens("", LexMode::Core), (vec![(End, 0, 0)], 1));

    // Extended operators, comma, assignment, comparisons and scope-only colon.
    let extended = ", = == != < <= > >= :";
    let (read, work) = tokens(extended, LexMode::Scope);
    assert_eq!(
        read,
        vec![
            (Comma, 0, 1),
            (Assign, 2, 3),
            (Equal, 4, 6),
            (NotEqual, 7, 9),
            (Less, 10, 11),
            (LessEqual, 12, 14),
            (Greater, 15, 16),
            (GreaterEqual, 17, 19),
            (Colon, 20, 21),
            (End, 21, 21),
        ]
    );
    assert_eq!(work, extended.len() as u64 + 1);

    // In `LexMode::Core`, a colon and a bare `!` fail without a charge.
    for source in ["  :", "  !x"] {
        let mut c = context();
        let mut pos = 0;
        let error = next_token(source, &mut pos, LexMode::Core, &mut c).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::Syntax));
        assert_eq!(error.span(), Span::new(2, 3));
        assert_eq!(c.work_used(), 0);
    }
}

// `&` and a `!` that no `=` follows are tokens of a scope, of one byte and one
// unit each, and start no token in the other two modes; `!=` is one token in
// all three.
#[test]
fn an_ampersand_and_a_bare_bang_are_tokens_of_a_scope_alone() {
    use SyntaxTokenKind::{Ampersand, Assign, Bang, End, Identifier, NotEqual};
    for (source, expected) in [
        ("&", vec![(Ampersand, 0, 1), (End, 1, 1)]),
        ("!", vec![(Bang, 0, 1), (End, 1, 1)]),
        (
            "a &\t!b",
            vec![
                (Identifier, 0, 1),
                (Ampersand, 2, 3),
                (Bang, 4, 5),
                (Identifier, 5, 6),
                (End, 6, 6),
            ],
        ),
        ("!=", vec![(NotEqual, 0, 2), (End, 2, 2)]),
        ("! =", vec![(Bang, 0, 1), (Assign, 2, 3), (End, 3, 3)]),
        (
            "&&!!=",
            vec![
                (Ampersand, 0, 1),
                (Ampersand, 1, 2),
                (Bang, 2, 3),
                (NotEqual, 3, 5),
                (End, 5, 5),
            ],
        ),
    ] {
        let (read, work) = tokens(source, LexMode::Scope);
        assert_eq!(read, expected, "{source}");
        assert_eq!(work, source.len() as u64 + 1, "{source}");
    }
    for mode in [LexMode::Core, LexMode::Extended] {
        assert_eq!(tokens("!=", mode).0, vec![(NotEqual, 0, 2), (End, 2, 2)]);
        for source in [" &", " !", " ! =", " &x"] {
            let c = &mut context();
            let error = next_token(source, &mut 0, mode, c).unwrap_err();
            assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::Syntax));
            assert_eq!(error.span(), Span::new(1, 2), "{mode:?}: {source}");
            assert_eq!(c.work_used(), 0, "{mode:?}: {source}");
        }
    }
}

// Each property of a fact is one entry of the list, with the name of the fact,
// its sign, and the range from that name to its own end.
#[test]
fn a_scope_has_one_entry_for_each_property() {
    let source = "x: real & !integer, y:!zero&complex";
    let facts = read_scope(source, &mut context()).unwrap();
    let found: Vec<_> = facts
        .iter()
        .map(|fact| (fact.name, fact.property, fact.holds, fact.range))
        .collect();
    let (x, y) = (SyntaxRange::new(0, 1), SyntaxRange::new(20, 21));
    assert_eq!(
        found,
        vec![
            (x, Property::Real, true, SyntaxRange::new(0, 7)),
            (x, Property::Integer, false, SyntaxRange::new(0, 18)),
            (y, Property::Zero, false, SyntaxRange::new(20, 27)),
            (y, Property::Complex, true, SyntaxRange::new(20, 35)),
        ]
    );
}

// A scope with negations is read, built and written with exactly the work, the
// syntax nodes, the bytes of the scope and the bytes of output that it needs. It
// fails with one less of each, and stops at each of its charges.
#[test]
fn a_scope_with_negations_needs_exactly_its_limits() {
    type Limited = fn(Limits, u64) -> Limits;
    let source = "x: positive&!integer, y: !real";
    let run = |c: &mut Context| {
        let scope = parse_scope(source, c)?;
        let read = c.work_used();
        Ok::<_, Error>((read, scope.format_scope(c)?))
    };
    let (mut c, polls) = cancelled_after(u64::MAX);
    let (read, text) = run(&mut c).unwrap();
    assert_eq!(text, "x: positive, x: !integer, y: !real");
    // 30 bytes and the end, a node for each of three properties, and for each
    // of them one unit to build it and two for a name of one byte.
    assert_eq!(read, 31 + 3 + 3 * 3);
    let output = c.output_used();
    assert_eq!(output, text.len() as u64);
    let work = c.work_used();
    // Three nodes, of the syntax and of the scope, and the 12 bytes of the scope.
    for (exact, field, limited) in [
        (work, LimitField::Work, Limits::with_max_work as Limited),
        (3, LimitField::Nodes, Limits::with_max_nodes),
        (12, LimitField::StorageBytes, Limits::with_max_storage_bytes),
        (
            output,
            LimitField::OutputBytes,
            Limits::with_max_output_bytes,
        ),
    ] {
        let c = &mut Context::new(limited(Limits::new(), exact), CancelFlag::new());
        assert!(run(c).is_ok(), "{field:?}");
        let c = &mut Context::new(limited(Limits::new(), exact - 1), CancelFlag::new());
        let error = run(c).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::ResourceLimit, "{field:?}");
        assert_eq!(error.exceeded().unwrap().id(), &LimitId::Field(field));
    }
    // 12 tokens, 3 nodes, 3 properties with two charges each, and 5 pieces of
    // the text: three facts and two separators.
    let charges = polls.load(Ordering::SeqCst);
    assert_eq!(charges, 12 + 3 + 6 + 5);
    for allowed in 0..charges {
        let (mut c, polls) = cancelled_after(allowed);
        let error = run(&mut c).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::Cancelled, "{allowed}");
        assert_eq!(polls.load(Ordering::SeqCst), allowed + 1);
    }
}

// The count of the nodes goes on from one fact to the next, and the node of a
// property is charged before the token after it is read.
#[test]
fn the_nodes_of_a_scope_are_counted_over_all_its_facts() {
    for (source, limits, field, (start, end)) in [
        (
            "x: real, x: real, x: real",
            Limits::new().with_max_nodes(2),
            LimitField::Nodes,
            (18, 25),
        ),
        (
            "x: real",
            Limits::new().with_max_work(7),
            LimitField::Work,
            (0, 7),
        ),
    ] {
        let c = &mut Context::new(limits, CancelFlag::new());
        let error = parse_scope(source, c).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::ResourceLimit, "{source:?}");
        assert_eq!(error.exceeded().unwrap().id(), &LimitId::Field(field));
        assert_eq!(error.span(), Span::new(start, end), "{source:?}");
    }
}

// The nodes are in postorder: every operand comes before the node that holds
// it, each node is held once, and the root is the last node.
#[test]
fn the_tree_is_in_postorder_with_the_root_last() {
    for source in [
        "-2^2 + 2^3^2",
        "((x))",
        "a*b/c - -d^-e",
        "(1 + 2) * x / (3 - y)^2",
        "sin(pi*x) + rootn(x, 3) + i",
        "piecewise(and(x > 0, is_real(x)), 1, 2)",
        "derivative(x^2 + 1, x, 2)",
        "substitute(x + y, x = 1, y = sin(z))",
    ] {
        check_postorder(source, &tree(source).nodes);
    }
    for source in [
        "true",
        "x + 1 <= 2*y",
        "(true) == x",
        "not(and(is_positive(x), defined(1/x), or(x == 1, y != 0)))",
    ] {
        check_postorder(source, &cond_tree(source).nodes);
    }
    let binding = read_binding("x = sin(y) + 1", &mut context()).unwrap();
    check_postorder("binding", &binding.tree.nodes);
    let facts = read_scope("x: positive, y: integer", &mut context()).unwrap();
    assert_eq!(facts.len(), 2);
    assert_eq!(facts[0].property, Property::Positive);
    assert_eq!(facts[1].property, Property::Integer);
}

// Parentheses widen `outer` without adding a node, so `(undefined)` inside
// `piecewise` still points directly to `SyntaxShape::Undefined` in Stage 1.
#[test]
fn parenthesized_undefined_in_piecewise_keeps_undefined_shape() {
    let nodes = tree("piecewise(x > 0, 1, (undefined))").nodes;
    check_postorder("piecewise(x > 0, 1, (undefined))", &nodes);
    let SyntaxShape::Piecewise { else_branch, .. } = &nodes[nodes.len() - 1].shape else {
        panic!("expected piecewise root: {:?}", nodes.last());
    };
    assert!(matches!(nodes[*else_branch].shape, SyntaxShape::Undefined));
    assert_eq!(nodes[*else_branch].range, SyntaxRange::new(21, 30));
}

// A chain is one node; each operand after the first carries the range of
// the operation it completes, from the start of the chain, and parentheses
// widen the range of an operand but not the range of its node. The operand
// after a `/` or a `-` is its reciprocal or its negation, a node over the
// range of the operation right after the nodes of the operand, before the
// nodes of the next operand.
#[test]
fn chains_keep_the_ranges_of_their_operations() {
    let nodes = tree("(a)*b/c*d").nodes;
    let SyntaxShape::Product(operands) = &nodes[5].shape else {
        panic!("a product chain: {:?}", nodes[5]);
    };
    let operations: Vec<(SyntaxOperator, usize, SyntaxRange)> = operands
        .iter()
        .map(|operand| (operand.operator, operand.node, operand.range))
        .collect();
    assert_eq!(
        operations,
        vec![
            (SyntaxOperator::Leading, 0, SyntaxRange::new(0, 3)),
            (SyntaxOperator::Multiply, 1, SyntaxRange::new(0, 5)),
            (SyntaxOperator::Divide, 3, SyntaxRange::new(0, 7)),
            (SyntaxOperator::Multiply, 4, SyntaxRange::new(0, 9)),
        ]
    );
    assert!(matches!(nodes[3].shape, SyntaxShape::Reciprocal(2)));
    assert_eq!(nodes[3].range, SyntaxRange::new(0, 7));
    assert_eq!(nodes[0].range, SyntaxRange::new(1, 2));
    assert_eq!(nodes[5].range, SyntaxRange::new(0, 9));
    let nodes = tree("1 - (2 + 3)").nodes;
    let SyntaxShape::Sum(operands) = &nodes[5].shape else {
        panic!("a sum chain: {:?}", nodes[5]);
    };
    assert_eq!(operands[1].operator, SyntaxOperator::Subtract);
    assert_eq!(operands[1].node, 4);
    assert_eq!(operands[1].range, SyntaxRange::new(0, 11));
    assert!(matches!(nodes[4].shape, SyntaxShape::Negate(3)));
    assert_eq!(nodes[4].range, SyntaxRange::new(0, 11));
    assert_eq!(nodes[3].range, SyntaxRange::new(5, 10));
}

// The exponent of a power keeps its range with its parentheses, for the
// errors of the exponent; a unary minus runs from its sign to the end of its
// operand.
#[test]
fn powers_and_negations_keep_their_ranges() {
    let nodes = tree("x^(-1)").nodes;
    assert_eq!(nodes[2].range, SyntaxRange::new(3, 5));
    let SyntaxShape::Power { exponent_range, .. } = &nodes[3].shape else {
        panic!("a power: {:?}", nodes[3]);
    };
    assert_eq!(*exponent_range, SyntaxRange::new(2, 6));
    assert_eq!(nodes[3].range, SyntaxRange::new(0, 6));
}

#[test]
fn real_set_stage_one_tree_tracks_shapes_and_ranges() {
    use super::parser;
    use super::tree::{SyntaxIntervalKind, SyntaxSetShape};

    let c = &mut Context::new(Limits::new(), CancelFlag::new());
    let reals_tree = parser::read_real_set("reals()", c).unwrap();
    assert!(matches!(
        reals_tree.shape,
        SyntaxSetShape::Reals {
            range: SyntaxRange { start: 0, end: 7 }
        }
    ));
    assert!(reals_tree.tree.nodes.is_empty());

    let empty_tree = parser::read_real_set("union()", c).unwrap();
    let SyntaxSetShape::Union { intervals, range } = empty_tree.shape else {
        panic!("expected Union shape");
    };
    assert!(intervals.is_empty());
    assert_eq!(range, SyntaxRange::new(0, 7));
    assert!(empty_tree.tree.nodes.is_empty());

    let single_tree = parser::read_real_set("Icc((1 + 2), 4)", c).unwrap();
    let SyntaxSetShape::Interval(interval) = single_tree.shape else {
        panic!("expected Interval shape");
    };
    assert_eq!(interval.kind, SyntaxIntervalKind::Icc);
    assert_eq!(interval.range, SyntaxRange::new(0, 15));
    assert_eq!(interval.first_range, SyntaxRange::new(4, 11));
    assert_eq!(interval.second_range, Some(SyntaxRange::new(13, 14)));
    assert!(interval.second.is_some());
    assert_eq!(single_tree.tree.nodes.len(), 4);

    let union_tree = parser::read_real_set("union(Iic(0), Ioi(-3))", c).unwrap();
    let SyntaxSetShape::Union { intervals, range } = union_tree.shape else {
        panic!("expected Union shape");
    };
    assert_eq!(range, SyntaxRange::new(0, 22));
    assert_eq!(intervals.len(), 2);
    assert_eq!(intervals[0].kind, SyntaxIntervalKind::Iic);
    assert_eq!(intervals[0].range, SyntaxRange::new(6, 12));
    assert_eq!(intervals[0].second, None);
    assert_eq!(intervals[1].kind, SyntaxIntervalKind::Ioi);
    assert_eq!(intervals[1].range, SyntaxRange::new(14, 21));
    assert_eq!(intervals[1].first_range, SyntaxRange::new(18, 20));
    assert_eq!(intervals[1].second, None);
}

#[test]
fn number_field_and_element_stage_one_trees_track_ranges() {
    use super::parser;

    let c = &mut Context::new(Limits::new(), CancelFlag::new());
    let field_tree = parser::read_number_field("field((x^2 + 1), 1)", c).unwrap();
    assert_eq!(field_tree.field.range, SyntaxRange::new(0, 19));
    assert_eq!(field_tree.field.polynomial_range, SyntaxRange::new(6, 15));
    assert_eq!(field_tree.field.index_range, SyntaxRange::new(17, 18));
    assert_eq!(field_tree.tree.nodes.len(), 6);

    let elem_tree =
        parser::read_field_element("field_element(field(x^2 + 1, 0), (a + 1))", c).unwrap();
    assert_eq!(elem_tree.element.range, SyntaxRange::new(0, 41));
    assert_eq!(elem_tree.element.field.range, SyntaxRange::new(14, 31));
    assert_eq!(
        elem_tree.element.field.polynomial_range,
        SyntaxRange::new(20, 27)
    );
    assert_eq!(
        elem_tree.element.field.index_range,
        SyntaxRange::new(29, 30)
    );
    assert_eq!(elem_tree.element.expr_range, SyntaxRange::new(33, 40));
    assert_eq!(elem_tree.tree.nodes.len(), 9);
}

// ---------------------------------------------------------------------------
// Terms in the place of nodes

/// Expressions with every shape of node that one can have.
const EXPRESSIONS: [&str; 18] = [
    "x",
    "-2^2 + 2^3^2",
    "a*b/c - -d^-e",
    "(1 + 2) * x / (3 - y)^2",
    "sin(pi*x) + rootn(x, 3) + i",
    "piecewise(and(x > 0, is_real(x)), 1, y)",
    "piecewise(true, x, 1/0 + y)",
    "piecewise(false, undefined*x, y + z)",
    "piecewise(x == x, x, piecewise(x > 0, y, z))",
    "derivative(x^2 + y, x, 2)",
    "substitute(x + y, x = 1, y = sin(z))",
    "root(x^2 - 2, 1)*x + croot(y^2 + 1, 0)",
    "x - x + 0*y",
    "x/0 + y",
    "y + undefined",
    "x^y",
    "x^(1/2)",
    "derivative(x, x, -1) + y",
];

/// Conditions that `condition_input` has, and texts that it does not have,
/// the examples of the contract for the condition of an `if` among them.
const CONDITIONS: [&str; 32] = [
    "true",
    "x == 0",
    "and(x > 0, is_integer(x))",
    "not(x == 0)",
    "(x == 0)",
    "0 < x < 1",
    "is_prime(x)",
    "and(true)",
    "defined(\"a\")",
    "[1, 2] == list(1, 2)",
    "call pred(x)",
    "x + 1 <= 2*y",
    "(true) == x",
    "not(and(is_positive(x), defined(1/x), or(x == 1, y != 0)))",
    "and(x > 0, or(true, y >= z), false)",
    "piecewise(true, x, 1/0) == y",
    "piecewise(x > 0, y, z) < 1",
    "is_zero(x - x)",
    "defined(derivative(x^2, x, 1))",
    "1/0 > x",
    "y != x^z",
    "is_real(log(0))",
    "defined(undefined)",
    "substitute(x, x = 1, x = 2) == 1",
    "pi(x) > 0",
    "x > 0 y",
    "x >",
    "x",
    "",
    "x: real",
    "!x == 1",
    "x & y",
];

/// The conditions in the answers of the library observations, each once.
fn observed_conditions() -> BTreeSet<&'static str> {
    include_str!("../../vectors/library.tsv")
        .lines()
        .filter_map(|line| line.rsplit('\t').next()?.split_once(" where "))
        .map(|(_, condition)| condition.trim())
        .collect()
}

/// The inputs of the library observations, each once.
fn observed_inputs() -> BTreeSet<&'static str> {
    include_str!("../../vectors/library.tsv")
        .lines()
        .skip(1)
        .filter_map(|line| line.split('\t').nth(3))
        .collect()
}

/// The display text of the term that `run` gives under `limits`, or all that
/// its error says, and the work that it used.
fn outcome(
    limits: Limits,
    run: impl FnOnce(&mut Context) -> Result<Term>,
) -> (std::result::Result<String, String>, u64) {
    let c = &mut Context::new(limits, CancelFlag::new());
    let shown = match run(c) {
        Ok(term) => Ok(term.display(&mut context()).unwrap()),
        Err(error) => Err(format!("{error:?}")),
    };
    (shown, c.work_used())
}

/// The term of the root of `tree`.
fn root_term(source: &str, tree: SyntaxTree, c: &mut Context) -> Result<Term> {
    let root = tree.nodes.len() - 1;
    SyntaxTerms::new(tree).term(source, root, c)
}

/// The indices and the names of the symbols of `tree`.
fn symbols<'a>(source: &'a str, tree: &SyntaxTree) -> Vec<(usize, &'a str)> {
    tree.nodes
        .iter()
        .enumerate()
        .filter(|(_, node)| matches!(node.shape, SyntaxShape::Symbol))
        .map(|(index, node)| (index, text_at(source, node.range).unwrap()))
        .collect()
}

fn assert_internal(error: &Error) {
    assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::Internal));
}

// The tree that is read from a condition builds what `parse_condition` gives:
// the same term or the same error, for the same work, whatever the limits.
#[test]
fn a_condition_builds_from_its_tree_as_it_parses() {
    let observed = observed_conditions();
    assert_eq!(observed.len(), 48);
    let mut terms = 0;
    for source in CONDITIONS.into_iter().chain(observed) {
        let both = |limits: Limits| {
            let parsed = outcome(limits, |c| parse_condition(source, c));
            let built = outcome(limits, |c| {
                let tree = read_condition_tree(source, c)?;
                root_term(source, tree, c)
            });
            assert_eq!(parsed, built, "{source}: {limits:?}");
            (parsed.0.is_ok(), parsed.1)
        };
        let (is_term, work) = both(Limits::new());
        terms += usize::from(is_term);
        for less in [work.saturating_sub(1), work / 2, 0] {
            both(Limits::new().with_max_work(less));
        }
        for few in 0..5 {
            both(Limits::new().with_max_nodes(few));
            both(Limits::new().with_max_depth(few));
        }
        both(Limits::new().with_max_input_bytes(source.len().saturating_sub(1) as u64));
    }
    assert!(terms >= 25, "{terms}");
}

// A symbol in its own place changes neither the term, or the error, nor the
// nodes that are built. The work is the same as well, when that of making the
// symbols that are built is added to it.
#[test]
fn a_symbol_in_its_own_place_changes_nothing() {
    type Read = fn(&str, &mut Context) -> Result<SyntaxTree>;
    let expressions = EXPRESSIONS.into_iter().chain(observed_inputs());
    let conditions = CONDITIONS.into_iter().chain(observed_conditions());
    let sources = expressions
        .map(|source| (source, read as Read))
        .chain(conditions.map(|source| (source, read_condition as Read)));
    let (mut placed_symbols, mut unbuilt) = (0, 0);
    for (source, read) in sources {
        let Ok(tree) = read(source, &mut context()) else {
            continue;
        };
        let count = tree.nodes.len();
        let mut plain = SyntaxTerms::new(tree);
        let expected = outcome(Limits::new(), |c| plain.term(source, count - 1, c));
        let tree = read(source, &mut context()).unwrap();
        let names = symbols(source, &tree);
        let mut placed = SyntaxTerms::new(tree);
        let mut outside = 0;
        for (index, name) in names {
            let c = &mut context();
            placed.place(index, Term::symbol(name, c)).unwrap();
            placed_symbols += 1;
            if plain.is_built(index) {
                outside += c.work_used();
            } else {
                unbuilt += 1;
            }
        }
        let (shown, work) = outcome(Limits::new(), |c| placed.term(source, count - 1, c));
        assert_eq!((shown, work + outside), expected, "{source}");
        for index in 0..count {
            let built = (plain.is_built(index), placed.is_built(index));
            assert_eq!(built.0, built.1, "{source}: node {index}");
        }
    }
    assert!(
        placed_symbols >= 300 && unbuilt >= 5,
        "{placed_symbols} {unbuilt}"
    );
}

// A term in the place of every `f` gives the term, or the kind of error, that
// the text gives with the text of the term in parentheses for each `f`: also
// where `f` cancels, in an exponent, an order or an index, and in a branch.
#[test]
fn a_term_in_the_place_of_a_name_acts_as_if_it_were_written_there() {
    type Read = fn(&str, &mut Context) -> Result<SyntaxTree>;
    let values = [
        "x + 1",
        "0",
        "3",
        "1/2",
        "-2",
        "x^2 - 2",
        "log(x)",
        "1/x",
        "piecewise(x > 0, 1, 2)",
        "pi",
    ];
    let expressions = [
        "f",
        "0*f",
        "f^0",
        "f - f",
        "2*f + y - f",
        "f^2/f",
        "x^f",
        "1/f",
        "-f",
        "sin(f)",
        "rootn(x, f)",
        "piecewise(true, f, 1)",
        "piecewise(true, 1, f)",
        "piecewise(y > 0, f, f^2)",
        "piecewise(f > 0, f, 1)",
        "derivative(f, x, 1)",
        "derivative(x^2, x, f)",
        "substitute(f + x, x = y)",
        "substitute(x^2, x = f)",
        "root(f, 0)",
        "root(x^2 - 2, f)",
        "croot(f, 0)",
    ];
    let conditions = [
        "f > 0",
        "f == f",
        "is_real(f)",
        "defined(1/f)",
        "and(f == 1, y > 0)",
        "or(true, f > 0)",
        "not(f < x)",
    ];
    let templates = expressions
        .map(|source| (source, read as Read))
        .into_iter()
        .chain(conditions.map(|source| (source, read_condition as Read)));
    let (mut terms, mut errors) = (0, 0);
    for (template, read) in templates {
        for value in values {
            let tree = read(template, &mut context()).unwrap();
            let mut written = String::from(template);
            let mut indices = Vec::new();
            for (index, name) in symbols(template, &tree).into_iter().rev() {
                if name == "f" {
                    let SyntaxRange { start, end } = tree.nodes[index].range;
                    written.replace_range(start..end, &format!("({value})"));
                    indices.push(index);
                }
            }
            let root = tree.nodes.len() - 1;
            let mut placed = SyntaxTerms::new(tree);
            let c = &mut context();
            let term = parse(value, c).unwrap();
            for index in indices {
                placed.place(index, Ok(term.clone())).unwrap();
            }
            let written_tree = read(&written, c).unwrap();
            match (
                root_term(&written, written_tree, c),
                placed.term(template, root, c),
            ) {
                (Ok(expected), Ok(found)) => {
                    assert!(expected.equals(&found, c).unwrap(), "{written}");
                    assert_eq!(expected.display(c).unwrap(), found.display(c).unwrap());
                    terms += 1;
                }
                (Err(expected), Err(found)) => {
                    assert_eq!(expected.kind(), found.kind(), "{written}");
                    errors += 1;
                }
                (expected, found) => panic!("{written}: {expected:?} and {found:?}"),
            }
        }
    }
    assert!(terms >= 150 && errors >= 20, "{terms} {errors}");
}

// The term of any one node, built by itself and put back in the place of that
// node, gives the term of the whole, whatever the node is.
#[test]
fn the_term_of_any_node_can_stand_in_its_place() {
    type Read = fn(&str, &mut Context) -> Result<SyntaxTree>;
    let expressions = EXPRESSIONS.map(|source| (source, read as Read));
    let conditions = CONDITIONS.map(|source| (source, read_condition as Read));
    let mut nodes = 0;
    for (source, read) in expressions.into_iter().chain(conditions) {
        let c = &mut context();
        let Ok(tree) = read(source, c) else {
            continue;
        };
        let count = tree.nodes.len();
        let Ok(expected) = root_term(source, tree, c) else {
            continue;
        };
        for index in 0..count {
            let tree = read(source, c).unwrap();
            // A node in a branch that is not selected may have no term.
            let Ok(own) = SyntaxTerms::new(tree).term(source, index, c) else {
                continue;
            };
            let mut placed = SyntaxTerms::new(read(source, c).unwrap());
            placed.place(index, Ok(own)).unwrap();
            let found = placed.term(source, count - 1, c).unwrap();
            assert!(
                found.equals(&expected, c).unwrap(),
                "{source}: node {index}"
            );
            nodes += 1;
        }
    }
    assert!(nodes >= 100, "{nodes}");
}

// The operands of a node can be built one by one, with terms in the place of
// names, before the term that they make goes in the place of the node. The
// nodes under a node with a term in its place are not built with it.
#[test]
fn a_special_form_is_built_from_its_operands_and_put_back() {
    let source = "derivative(f*x, x, 2) + f";
    let c = &mut context();
    let tree = read(source, c).unwrap();
    let root = tree.nodes.len() - 1;
    let (index, expr, order) = tree
        .nodes
        .iter()
        .enumerate()
        .find_map(|(index, node)| match node.shape {
            SyntaxShape::Derivative { expr, order, .. } => Some((index, expr, order)),
            _ => None,
        })
        .unwrap();
    let names = symbols(source, &tree);
    let value = parse("x^2", c).unwrap();
    let mut terms = SyntaxTerms::new(tree);
    for (index, name) in names {
        if name == "f" {
            terms.place(index, Ok(value.clone())).unwrap();
        }
    }
    let expr_term = terms.term(source, expr, c).unwrap();
    let order_term = terms.term(source, order, c).unwrap();
    assert!(terms.is_built(expr) && terms.is_built(order) && !terms.is_built(index));
    let form = Term::derivative(&expr_term, "x", &order_term, c).unwrap();
    terms.place(index, Ok(form)).unwrap();
    let found = terms.term(source, root, c).unwrap();
    let expected = parse("derivative((x^2)*x, x, 2) + (x^2)", c).unwrap();
    assert!(found.equals(&expected, c).unwrap());

    let mut terms = SyntaxTerms::new(read(source, c).unwrap());
    terms.place(index, Ok(value)).unwrap();
    let found = terms.term(source, root, c).unwrap();
    assert_eq!(found.display(c).unwrap(), "f + x^2");
    assert!(terms.is_built(index) && terms.is_built(root));
    assert!((0..index).all(|below| !terms.is_built(below)));
}

/// The tree of `source` under `input`, where `f` is a user function of one
/// parameter.
fn read_with_f(source: &str, context: &mut Context) -> Result<SyntaxTree> {
    let mut calls = UserCallTable::new();
    calls.insert("f", 1);
    read_tree_with_calls(source, &calls, context)
}

// The nodes of the branch that is not selected, and those after an error, are
// not built, with or without a term in their place. A `piecewise` leaves the
// tree before its condition is built, and a node that has no term never does.
// Every node that is still in the tree afterwards can take a term, once.
#[test]
fn is_built_tells_the_nodes_that_were_reached() {
    type Read = fn(&str, &mut Context) -> Result<SyntaxTree>;
    let expressions = [
        ("piecewise(true, x, y*z)", "110001"),
        ("piecewise(false, x, y*z)", "101111"),
        ("piecewise(x > 0, y, z)", "111111"),
        // The nodes of `1/0 + y`: 1, 0, the reciprocal, the product, y, the sum.
        ("1/0 + y", "111000"),
        // The nodes of `1/0`, 0, the comparison, x, y, the `piecewise`.
        ("piecewise(1/0 > 0, x, y)", "111000001"),
        ("undefined + y", "100"),
        // x, the call, 1, the sum.
        ("f(x) + 1", "0000"),
    ]
    .map(|(source, expected)| (read_with_f as Read, source, expected));
    let literals = [
        ("true + 1", "000"),
        ("\"a\" + 1", "000"),
        ("[x] + 1", "0000"),
        ("[1] + 2", "0000"),
    ]
    .map(|(source, expected)| (read_literal as Read, source, expected));
    for (read, source, expected) in expressions.into_iter().chain(literals) {
        for with_terms in [false, true] {
            let c = &mut context();
            let tree = read(source, c).unwrap();
            let count = tree.nodes.len();
            let names = symbols(source, &tree);
            let mut terms = SyntaxTerms::new(tree);
            assert!((0..count).all(|index| !terms.is_built(index)), "{source}");
            if with_terms {
                for &(index, name) in &names {
                    terms.place(index, Term::symbol(name, c)).unwrap();
                    assert!(!terms.is_built(index), "{source}");
                }
            }
            let _ = terms.term(source, count - 1, c);
            let built: String = (0..count)
                .map(|index| if terms.is_built(index) { '1' } else { '0' })
                .collect();
            assert_eq!(built, expected, "{source}");
            assert!(!terms.is_built(count) && !terms.is_built(usize::MAX));
            let one = parse("1", &mut context()).unwrap();
            for index in 0..count {
                let has_term = with_terms && names.iter().any(|&(name, _)| name == index);
                let free = !terms.is_built(index) && !has_term;
                let placed = terms.place(index, Ok(one.clone()));
                assert_eq!(placed.is_ok(), free, "{source}: node {index}");
            }
        }
    }
}

// A term finds a place at a node that waits to be built, once.
#[test]
fn a_term_has_no_place_at_a_missing_a_built_or_a_replaced_node() {
    let source = "x + y";
    let c = &mut context();
    let one = parse("1", c).unwrap();
    let two = parse("2", c).unwrap();
    let mut terms = SyntaxTerms::new(read(source, c).unwrap());
    for index in [3, usize::MAX] {
        assert_internal(&terms.place(index, Ok(two.clone())).unwrap_err());
    }
    terms.place(0, Ok(one)).unwrap();
    assert_internal(&terms.place(0, Ok(two.clone())).unwrap_err());
    // The refused terms left no trace.
    let found = terms.term(source, 2, c).unwrap();
    assert_eq!(found.display(c).unwrap(), "1 + y");
    for index in 0..3 {
        assert_internal(&terms.place(index, Ok(two.clone())).unwrap_err());
        assert_internal(&terms.term(source, index, c).unwrap_err());
    }
}

// The node of a term in its place charges one unit at its own span, and a
// failure of this charge is reported there.
#[test]
fn a_term_in_the_place_of_a_node_charges_that_node() {
    let source = "  sin(x)";
    let placed = || {
        let tree = read(source, &mut context()).unwrap();
        let mut terms = SyntaxTerms::new(tree);
        let one = parse("1", &mut context()).unwrap();
        terms.place(1, Ok(one)).unwrap();
        terms
    };
    let c = &mut context();
    let mut terms = placed();
    assert_eq!(terms.term(source, 1, c).unwrap().display(c).unwrap(), "1");
    let c = &mut Context::new(Limits::new().with_max_work(1), CancelFlag::new());
    assert!(placed().term(source, 1, c).is_ok());
    assert_eq!(c.work_used(), 1);

    let c = &mut Context::new(Limits::new().with_max_work(0), CancelFlag::new());
    let mut terms = placed();
    let error = terms.term(source, 1, c).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::ResourceLimit);
    assert_eq!(error.span(), Span::new(2, 8));
    assert!(terms.is_built(1));
    let flag = CancelFlag::new();
    flag.cancel();
    let error = placed()
        .term(source, 1, &mut Context::new(Limits::new(), flag))
        .unwrap_err();
    assert_eq!(error.kind(), ErrorKind::Cancelled);
    assert_eq!(error.span(), Span::new(2, 8));
}

// An error in the place of a node is that of every term that comes to the node,
// after the charge of the node and as it was put there. A node before it that
// fails is reported first, and a branch that is not selected never comes to it.
#[test]
fn an_error_in_the_place_of_a_node_is_reported_when_its_turn_comes() {
    type Read = fn(&str, &mut Context) -> Result<SyntaxTree>;
    let error = |span| Error::new(FaultKind::Unsupported, span, "no term for this name");
    let cases = [
        (read as Read, "f", true),
        (read, "0*f + 1", true),
        (read, "f + 1/0", true),
        (read, "1/0 + f", false),
        (read, "piecewise(x > 0, 1, f)", true),
        (read, "piecewise(false, f, 1)", false),
        (read, "derivative(piecewise(true, x, f), x, 1)", false),
        (read_condition, "or(true, 0*f < 1)", true),
        (read_condition, "and(1/0 > 0, f > 0)", false),
    ];
    for (read, source, reached) in cases {
        for span in [None, Span::new(1, 2)] {
            let c = &mut context();
            let tree = read(source, c).unwrap();
            let root = tree.nodes.len() - 1;
            let names = symbols(source, &tree);
            let (index, _) = names.into_iter().find(|(_, name)| *name == "f").unwrap();
            let mut terms = SyntaxTerms::new(tree);
            terms.place(index, Err(error(span))).unwrap();
            assert!(terms.node(index).is_some());
            let found = terms.term(source, root, c);
            assert_eq!(terms.is_built(index), reached, "{source}");
            assert_eq!(terms.node(index).is_none(), reached, "{source}");
            if reached {
                let found = found.unwrap_err();
                assert_eq!(found.kind(), ErrorKind::Fault(FaultKind::Unsupported));
                assert_eq!(
                    (found.span(), found.message()),
                    (span, error(span).message())
                );
            } else if let Err(found) = found {
                assert_eq!(found.kind(), ErrorKind::Fault(FaultKind::DivisionByZero));
            }
        }
    }
    // The charge of the node comes before the error.
    let mut terms = SyntaxTerms::new(read("f", &mut context()).unwrap());
    terms.place(0, Err(error(None))).unwrap();
    let c = &mut Context::new(Limits::new().with_max_work(0), CancelFlag::new());
    let found = terms.term("f", 0, c).unwrap_err();
    assert_eq!(found.kind(), ErrorKind::ResourceLimit);
    assert_eq!(found.span(), Span::new(0, 1));
}

// An element of a literal with a term in its place is that term, even where
// a collection was written.
#[test]
fn a_term_can_stand_in_the_place_of_an_element() {
    let source = "[x, [1, 2]]";
    let c = &mut context();
    let tree = read_literal(source, c).unwrap();
    let inner = tree.nodes.len() - 2;
    let mut terms = SyntaxTerms::new(tree);
    for index in [0, inner] {
        terms.place(index, parse("y + 1", c)).unwrap();
        let SyntaxElement::Term(term, _) = terms.element(source, index, c).unwrap() else {
            panic!("a term: node {index}");
        };
        assert_eq!(term.display(c).unwrap(), "1 + y");
        assert!(terms.is_built(index));
    }
}

// The call of a user function has no term of its own, but one can stand in its
// place. The arguments of the call are then not built.
#[test]
fn a_term_can_stand_in_the_place_of_a_user_call() {
    let source = "f(x) + 1";
    let c = &mut context();
    let mut plain = SyntaxTerms::new(read_with_f(source, c).unwrap());
    let error = plain.term(source, 3, c).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::Unsupported));
    assert_eq!(error.span(), Span::new(0, 4));

    let mut placed = SyntaxTerms::new(read_with_f(source, c).unwrap());
    placed.place(1, parse("y^2", c)).unwrap();
    let found = placed.term(source, 3, c).unwrap();
    let expected = parse("y^2 + 1", c).unwrap();
    assert!(found.equals(&expected, c).unwrap());
    let built = [0, 1, 2, 3].map(|index| placed.is_built(index));
    assert_eq!(built, [false, true, true, true]);
}

// Terms in the place of nodes keep the building free of native recursion.
#[test]
fn ten_thousand_levels_with_a_term_in_place_need_a_small_stack() {
    let levels = 10_000;
    let test = move || {
        let limits = Limits::new()
            .with_max_input_bytes(1 << 20)
            .with_max_depth(levels + 2)
            .with_max_nodes(1 << 20)
            .with_max_storage_bytes(1 << 30)
            .with_max_work(u64::MAX);
        let c = &mut Context::new(limits, CancelFlag::new());
        let count = usize::try_from(levels).unwrap();
        let source = format!("{}f{}", "sin(".repeat(count), ")".repeat(count));
        let mut terms = SyntaxTerms::new(read(&source, c).unwrap());
        terms.place(0, parse("x + 1", c)).unwrap();
        let term = terms.term(&source, count, c).unwrap();
        assert_eq!(term.depth(), levels + 2);
        assert!((0..=count).all(|index| terms.is_built(index)));
    };
    std::thread::Builder::new()
        .stack_size(2 << 20)
        .spawn(test)
        .unwrap()
        .join()
        .unwrap();
}
