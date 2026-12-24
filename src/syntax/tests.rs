//! Unit tests of the stages of the parser: the tokens and their charges, the
//! shape of the syntax tree, and the operation spans that the builder puts on
//! the errors of the term core.

use std::sync::atomic::Ordering;

use super::lexer::{LexMode, SyntaxTokenKind, next_token};
use super::literal_tests::cancelled_after;
use super::parse_scope;
use super::parser::{read, read_binding, read_condition, read_scope};
use super::tree::{
    SyntaxEntry, SyntaxLiteral, SyntaxOperator, SyntaxRange, SyntaxShape, SyntaxTree,
};
use crate::assumptions::Property;
use crate::context::CancelFlag;
use crate::{Context, Error, ErrorKind, FaultKind, LimitField, LimitId, Limits, Span};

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

    // Colon outside scope_input and bare `!` fail in the lexer without charging.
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
