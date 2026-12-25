//! The builder: turns the parsed syntax tree or scope into canonical terms or
//! an assumption scope through the constructors of the term core and
//! assumptions module.
//!
//! The nodes of a syntax tree are in postorder, and the builder drives
//! evaluation from an explicit heap stack without native recursion. Every
//! construct except `piecewise` evaluates its children from left to right
//! before building its node. `piecewise` evaluates its condition first; when
//! that condition canonicalizes to `true` or `false`, the unselected branch is
//! skipped completely without building or charging any of its nodes. The truth
//! values, strings and collections of a literal are no terms: [`SyntaxTerms`]
//! gives them out as they were read, and an expression that evaluates one
//! fails. A term that was built elsewhere, or an error, can stand in the place
//! of a node of [`SyntaxTerms`], and the node and those below it are then not
//! evaluated.
//!
//! Each evaluated syntax node charges one unit before the builder calls the
//! term core or assumptions module for it, and an error without a span gets
//! the span of the syntax node whose construction failed.

use crate::assumptions::Assumptions;
use crate::coefficient::{NumberField, Rationals};
use crate::polynomial::PolynomialRing;
use crate::real_roots::{
    ComplexAlgebraic, FieldElement, RealAlgebraic, evaluate_algebraic_term,
    number_field_from_polynomial,
};
use crate::real_sets::{Endpoint, RealSet};
use crate::term::{CondShape, Term, integer_exponent};
use crate::{Context, Error, ErrorKind, FaultKind, LimitField, Result};

use super::tree::{
    SyntaxBindingNode, SyntaxBindingTree, SyntaxFact, SyntaxFieldElementTree, SyntaxFieldNode,
    SyntaxFieldTree, SyntaxIntervalKind, SyntaxIntervalNode, SyntaxLiteral, SyntaxNode,
    SyntaxOperand, SyntaxOperator, SyntaxRange, SyntaxSetShape, SyntaxSetTree, SyntaxShape,
    SyntaxTree, text_at,
};

/// The work units charged for each syntax node, before its term or scope fact
/// is built.
const BUILD_CHARGE: u64 = 1;

/// One step on the explicit heap stack of the builder.
#[derive(Clone, Copy, Debug)]
enum SyntaxBuildStep {
    /// Evaluate the syntax node at this index and store its term in `terms`.
    Eval(usize),
    /// Build the composite syntax node at this index from its evaluated children.
    Finish(usize),
    /// Dispatch the branches of a `piecewise` node after its condition is built.
    PiecewiseBranch {
        index: usize,
        range: SyntaxRange,
        condition: usize,
        then_branch: usize,
        else_branch: usize,
    },
    /// Charge and return the chosen branch of a reduced `piecewise` node.
    PiecewiseSelected {
        index: usize,
        range: SyntaxRange,
        selected: usize,
    },
    /// Build a formal `piecewise` node after condition and both branches are built.
    PiecewiseBoth {
        index: usize,
        range: SyntaxRange,
        condition: usize,
        then_branch: usize,
        else_branch: usize,
    },
}

/// The canonical term of the syntax tree `tree` of `source`.
///
/// # Errors
///
/// The errors of the term core and of the charges, each with the span of the
/// syntax node whose term failed; `Fault(OutsideDomain)` when an `undefined`
/// node is evaluated; `Fault(NonIntegerExponent)` and `ResourceLimit` with
/// `LimitField::Exponent` for an exponent that is not an integer within the
/// limits; and `Fault(Internal)` when the tree is not in postorder.
pub(super) fn build(source: &str, tree: SyntaxTree, context: &mut Context) -> Result<Term> {
    let count = tree.nodes.len();
    if count == 0 {
        return Err(no_root(SyntaxRange::new(0, source.len())));
    }
    SyntaxTerms::new(tree).term(source, count - 1, context)
}

/// A syntax tree whose terms are built one at a time, each from the index of
/// its root node.
///
/// Every node is held by one other node or is the root of the tree, so it is
/// built at most once: building a term takes its nodes out of the tree, and a
/// second use of any of them fails with `Fault(Internal)`.
pub(crate) struct SyntaxTerms {
    nodes: Vec<Option<SyntaxNode>>,
    terms: Vec<Option<Result<Term>>>,
}

/// A node of a literal, taken out of its [`SyntaxTerms`] with its range.
#[derive(Debug)]
pub(crate) enum SyntaxElement {
    /// A truth value, a string or a collection, whose elements and values are
    /// still in the tree.
    Literal(SyntaxLiteral, SyntaxRange),
    /// The canonical term of any other node.
    Term(Term, SyntaxRange),
}

impl SyntaxTerms {
    /// The nodes of `tree`, with none of their terms built.
    pub(crate) fn new(tree: SyntaxTree) -> Self {
        let count = tree.nodes.len();
        Self {
            nodes: into_slots(tree.nodes),
            terms: empty_terms(count),
        }
    }

    /// The canonical term of the node at `index` of the tree of `source`, with
    /// the charges and the errors that the same expression has as the whole
    /// input.
    ///
    /// # Errors
    ///
    /// As [`build`], and `Fault(Unsupported)` at a truth value, a string or a
    /// collection that the term reaches: none of them is a term, so none is an
    /// operand or an argument of one.
    pub(crate) fn term(
        &mut self,
        source: &str,
        index: usize,
        context: &mut Context,
    ) -> Result<Term> {
        let whole = SyntaxRange::new(0, source.len());
        run_build_into(
            source,
            whole,
            index,
            &mut self.nodes,
            &mut self.terms,
            context,
        )
    }

    /// The node at `index` of the tree of `source` as an element of a literal:
    /// a truth value, a string or a collection as it was read, without a
    /// charge, unless a term stands [in its place](SyntaxTerms::place), and the
    /// [term](SyntaxTerms::term) of any other node.
    ///
    /// # Errors
    ///
    /// As [`SyntaxTerms::term`].
    pub(crate) fn element(
        &mut self,
        source: &str,
        index: usize,
        context: &mut Context,
    ) -> Result<SyntaxElement> {
        let whole = SyntaxRange::new(0, source.len());
        let (range, literal) = match self.nodes.get(index) {
            Some(Some(node)) => (node.range, matches!(node.shape, SyntaxShape::Literal(_))),
            _ => return Err(missing_node(whole)),
        };
        if !literal || has_term(&self.terms, index) {
            let term = self.term(source, index, context)?;
            return Ok(SyntaxElement::Term(term, range));
        }
        match take_node(&mut self.nodes, index, whole)?.shape {
            SyntaxShape::Literal(literal) => Ok(SyntaxElement::Literal(literal, range)),
            _ => Err(missing_node(range)),
        }
    }

    /// Puts `value` in the place of the node at `index`, which may be of any
    /// kind. A term that reaches the node then takes the term of `value`, or
    /// fails with its error, for the charge of one node, as a symbol has it, and
    /// leaves the nodes below it as they are. What `value` was built from, and
    /// what that cost, is up to the caller.
    ///
    /// # Errors
    ///
    /// `Fault(Internal)`, without a span, when the tree has no node at `index`,
    /// or when that node [is built](SyntaxTerms::is_built) or has a value in its
    /// place already.
    pub(crate) fn place(&mut self, index: usize, value: Result<Term>) -> Result<()> {
        match (self.nodes.get(index), self.terms.get_mut(index)) {
            (Some(Some(_)), Some(slot @ None)) => {
                *slot = Some(value);
                Ok(())
            }
            _ => Err(Error::new(
                FaultKind::Internal,
                None,
                "a term for a syntax node that is missing, built or replaced already",
            )),
        }
    }

    /// The node at `index`, unless it [is built](SyntaxTerms::is_built).
    pub(crate) fn node(&self, index: usize) -> Option<&SyntaxNode> {
        self.nodes.get(index)?.as_ref()
    }

    /// Whether the node at `index` has left the tree: a leaf and a node with a
    /// term [in its place](SyntaxTerms::place) when their turn comes, a
    /// `piecewise` before its condition is built, a literal when it is given out
    /// as an [element](SyntaxTerms::element), and every other node once its
    /// operands are built. A failure after that does not put it back. A node
    /// that the building does not come to stays, as in a branch that is not
    /// selected, and so does a literal or a user call at which a term fails.
    pub(crate) fn is_built(&self, index: usize) -> bool {
        matches!(self.nodes.get(index), Some(None))
    }
}

/// The `(name, term)` pair of the parsed binding `binding` of `source`.
pub(super) fn build_binding(
    source: &str,
    binding: SyntaxBindingTree,
    context: &mut Context,
) -> Result<(String, Term)> {
    let value = build(source, binding.tree, context)?;
    context.charge_at(BUILD_CHARGE, binding.range.span())?;
    let name = text_at(source, binding.name)?;
    Ok((String::from(name), value))
}

/// The assumption scope of the parsed `facts` of `source`.
pub(super) fn build_scope(
    source: &str,
    facts: &[SyntaxFact],
    context: &mut Context,
) -> Result<Assumptions> {
    let mut scope = Assumptions::new();
    let mut index = 0;
    while index < facts.len() {
        let fact = facts[index];
        context.charge_at(BUILD_CHARGE, fact.range.span())?;
        let name = text_at(source, fact.name)?;
        scope = spanned(
            scope.with(name, fact.property, fact.holds, context),
            fact.range,
        )?;
        index += 1;
    }
    Ok(scope)
}

/// The canonical real set of the parsed `set_tree` of `source`.
pub(super) fn build_real_set(
    source: &str,
    set_tree: SyntaxSetTree,
    context: &mut Context,
) -> Result<RealSet> {
    let mark = context.mark();
    let result = build_real_set_inner(source, set_tree, context);
    context.restore(mark);
    result
}

/// The embedded number field of the parsed `field_tree` of `source`.
pub(super) fn build_number_field(
    source: &str,
    field_tree: SyntaxFieldTree,
    context: &mut Context,
) -> Result<NumberField> {
    let mark = context.mark();
    let result = build_number_field_inner(source, field_tree, context);
    context.restore(mark);
    result
}

/// Builds a [`NumberField`] from `field_tree` without native recursion.
fn build_number_field_inner(
    source: &str,
    field_tree: SyntaxFieldTree,
    context: &mut Context,
) -> Result<NumberField> {
    let whole = SyntaxRange::new(0, source.len());
    let count = field_tree.tree.nodes.len();
    let mut nodes = into_slots(field_tree.tree.nodes);
    let mut terms = empty_terms(count);
    build_field_node(
        source,
        whole,
        field_tree.field,
        &mut nodes,
        &mut terms,
        context,
    )
}

/// The self-contained number-field element of the parsed `element_tree` of
/// `source`.
pub(super) fn build_field_element(
    source: &str,
    element_tree: SyntaxFieldElementTree,
    context: &mut Context,
) -> Result<FieldElement> {
    let mark = context.mark();
    let result = build_field_element_inner(source, element_tree, context);
    context.restore(mark);
    result
}

/// Builds a [`FieldElement`] from `element_tree` without native recursion.
fn build_field_element_inner(
    source: &str,
    element_tree: SyntaxFieldElementTree,
    context: &mut Context,
) -> Result<FieldElement> {
    let whole = SyntaxRange::new(0, source.len());
    let count = element_tree.tree.nodes.len();
    let mut nodes = into_slots(element_tree.tree.nodes);
    let mut terms = empty_terms(count);
    let field = build_field_node(
        source,
        whole,
        element_tree.element.field,
        &mut nodes,
        &mut terms,
        context,
    )?;
    let expr_term = run_build_into(
        source,
        whole,
        element_tree.element.expr,
        &mut nodes,
        &mut terms,
        context,
    )?;
    context.charge_at(BUILD_CHARGE, element_tree.element.range.span())?;
    spanned(
        FieldElement::from_term(field, &expr_term, context),
        element_tree.element.expr_range,
    )
}

/// Builds one `field(p, k)` node into an embedded [`NumberField`].
fn build_field_node(
    source: &str,
    whole: SyntaxRange,
    field: SyntaxFieldNode,
    nodes: &mut [Option<SyntaxNode>],
    terms: &mut [Option<Result<Term>>],
    context: &mut Context,
) -> Result<NumberField> {
    let poly_term = run_build_into(source, whole, field.polynomial, nodes, terms, context)?;
    let index_term = run_build_into(source, whole, field.index, nodes, terms, context)?;
    let free = spanned(poly_term.free_symbols(context), field.polynomial_range)?;
    if free.is_empty() {
        return Err(Error::new(
            FaultKind::OutsideDomain,
            field.polynomial_range.span(),
            "number field polynomial must contain one variable",
        ));
    }
    if free.len() > 1 {
        return Err(Error::new(
            FaultKind::OutsideDomain,
            field.polynomial_range.span(),
            "number field polynomial must contain only one variable",
        ));
    }
    let ring = spanned(
        PolynomialRing::new(Rationals, &free[0], context),
        field.polynomial_range,
    )?;
    let poly = spanned(ring.expand(&poly_term, context), field.polynomial_range)?;
    if matches!(poly.degree(), None | Some(0)) {
        return Err(Error::new(
            FaultKind::OutsideDomain,
            field.polynomial_range.span(),
            "number field polynomial must have degree at least 1",
        ));
    }
    let embedding = algebraic_root_index(&index_term, field.index_range, context)?;
    context.charge_at(BUILD_CHARGE, field.range.span())?;
    spanned(
        number_field_from_polynomial(&poly, embedding, context),
        field.range,
    )
}

/// Builds a canonical [`RealSet`] from `set_tree` without native recursion.
fn build_real_set_inner(
    source: &str,
    set_tree: SyntaxSetTree,
    context: &mut Context,
) -> Result<RealSet> {
    let whole = SyntaxRange::new(0, source.len());
    match set_tree.shape {
        SyntaxSetShape::Reals { range } => {
            context.charge_at(BUILD_CHARGE, range.span())?;
            spanned(RealSet::reals(context), range)
        }
        SyntaxSetShape::Interval(interval) => {
            let count = set_tree.tree.nodes.len();
            let mut nodes = into_slots(set_tree.tree.nodes);
            let mut terms = empty_terms(count);
            build_interval(source, whole, interval, &mut nodes, &mut terms, context)
        }
        SyntaxSetShape::Union { intervals, range } => {
            if intervals.is_empty() {
                context.charge_at(BUILD_CHARGE, range.span())?;
                return spanned(RealSet::empty(context), range);
            }
            let count = set_tree.tree.nodes.len();
            let mut nodes = into_slots(set_tree.tree.nodes);
            let mut terms = empty_terms(count);
            build_union_intervals(
                source, whole, range, &intervals, &mut nodes, &mut terms, context,
            )
        }
    }
}

/// Builds each interval in `intervals` left to right and folds them into one
/// canonical [`RealSet`].
fn build_union_intervals(
    source: &str,
    whole: SyntaxRange,
    range: SyntaxRange,
    intervals: &[SyntaxIntervalNode],
    nodes: &mut [Option<SyntaxNode>],
    terms: &mut [Option<Result<Term>>],
    context: &mut Context,
) -> Result<RealSet> {
    let mut acc = spanned(RealSet::empty(context), range)?;
    let mut index = 0;
    while index < intervals.len() {
        let piece = build_interval(source, whole, intervals[index], nodes, terms, context)?;
        acc = spanned(acc.union(&piece, context), range)?;
        index += 1;
    }
    context.charge_at(BUILD_CHARGE, range.span())?;
    Ok(acc)
}

/// Builds one interval constructor node into a canonical [`RealSet`].
fn build_interval(
    source: &str,
    whole: SyntaxRange,
    interval: SyntaxIntervalNode,
    nodes: &mut [Option<SyntaxNode>],
    terms: &mut [Option<Result<Term>>],
    context: &mut Context,
) -> Result<RealSet> {
    let first_term = run_build_into(source, whole, interval.first, nodes, terms, context)?;
    let first_val = spanned(
        evaluate_algebraic_term(&first_term, context),
        interval.first_range,
    )?;
    match interval.kind {
        SyntaxIntervalKind::Icc
        | SyntaxIntervalKind::Ico
        | SyntaxIntervalKind::Ioc
        | SyntaxIntervalKind::Ioo => {
            let second_index = match interval.second {
                Some(index) => index,
                None => return Err(missing_node(interval.range)),
            };
            let second_range = match interval.second_range {
                Some(range) => range,
                None => return Err(missing_node(interval.range)),
            };
            let second_term = run_build_into(source, whole, second_index, nodes, terms, context)?;
            let second_val = spanned(evaluate_algebraic_term(&second_term, context), second_range)?;
            context.charge_at(BUILD_CHARGE, interval.range.span())?;
            let (lower_closed, upper_closed) = match interval.kind {
                SyntaxIntervalKind::Icc => (true, true),
                SyntaxIntervalKind::Ico => (true, false),
                SyntaxIntervalKind::Ioc => (false, true),
                SyntaxIntervalKind::Ioo => (false, false),
                _ => return Err(missing_node(interval.range)),
            };
            spanned(
                RealSet::interval(
                    Endpoint::Finite(first_val),
                    Endpoint::Finite(second_val),
                    lower_closed,
                    upper_closed,
                    context,
                ),
                interval.range,
            )
        }
        SyntaxIntervalKind::Ici => {
            context.charge_at(BUILD_CHARGE, interval.range.span())?;
            spanned(
                RealSet::interval(
                    Endpoint::Finite(first_val),
                    Endpoint::PositiveInfinity,
                    true,
                    false,
                    context,
                ),
                interval.range,
            )
        }
        SyntaxIntervalKind::Iic => {
            context.charge_at(BUILD_CHARGE, interval.range.span())?;
            spanned(
                RealSet::interval(
                    Endpoint::NegativeInfinity,
                    Endpoint::Finite(first_val),
                    false,
                    true,
                    context,
                ),
                interval.range,
            )
        }
        SyntaxIntervalKind::Ioi => {
            context.charge_at(BUILD_CHARGE, interval.range.span())?;
            spanned(
                RealSet::interval(
                    Endpoint::Finite(first_val),
                    Endpoint::PositiveInfinity,
                    false,
                    false,
                    context,
                ),
                interval.range,
            )
        }
        SyntaxIntervalKind::Iio => {
            context.charge_at(BUILD_CHARGE, interval.range.span())?;
            spanned(
                RealSet::interval(
                    Endpoint::NegativeInfinity,
                    Endpoint::Finite(first_val),
                    false,
                    false,
                    context,
                ),
                interval.range,
            )
        }
    }
}

/// Wraps each node in `Some`, preserving indices.
fn into_slots(mut nodes: Vec<SyntaxNode>) -> Vec<Option<SyntaxNode>> {
    nodes.reverse();
    let mut slots = Vec::with_capacity(nodes.len());
    while let Some(node) = nodes.pop() {
        slots.push(Some(node));
    }
    slots
}

/// Allocates `count` empty term slots.
fn empty_terms(count: usize) -> Vec<Option<Result<Term>>> {
    let mut terms = Vec::with_capacity(count);
    while terms.len() < count {
        terms.push(None);
    }
    terms
}

/// Drives the explicit heap stack of the builder over borrowed node and term
/// slices until `root_index` is built.
fn run_build_into(
    source: &str,
    whole: SyntaxRange,
    root_index: usize,
    nodes: &mut [Option<SyntaxNode>],
    terms: &mut [Option<Result<Term>>],
    context: &mut Context,
) -> Result<Term> {
    let mut stack = vec![SyntaxBuildStep::Eval(root_index)];
    while let Some(step) = stack.pop() {
        build_step(source, whole, step, nodes, terms, &mut stack, context)?;
    }
    take(terms, root_index, whole)
}

/// Executes one step of the builder stack.
fn build_step(
    source: &str,
    whole: SyntaxRange,
    step: SyntaxBuildStep,
    nodes: &mut [Option<SyntaxNode>],
    terms: &mut [Option<Result<Term>>],
    stack: &mut Vec<SyntaxBuildStep>,
    context: &mut Context,
) -> Result<()> {
    match step {
        SyntaxBuildStep::Eval(index) => {
            eval_node(source, whole, index, nodes, terms, stack, context)
        }
        SyntaxBuildStep::Finish(index) => {
            let node = take_node(nodes, index, whole)?;
            let range = node.range;
            let term = finish_node(source, node, terms, context)?;
            store_term(terms, index, term, range)
        }
        SyntaxBuildStep::PiecewiseBranch {
            index,
            range,
            condition,
            then_branch,
            else_branch,
        } => dispatch_piecewise(
            index,
            range,
            condition,
            then_branch,
            else_branch,
            terms,
            stack,
        ),
        SyntaxBuildStep::PiecewiseSelected {
            index,
            range,
            selected,
        } => {
            context.charge_at(BUILD_CHARGE, range.span())?;
            let term = take(terms, selected, range)?;
            store_term(terms, index, term, range)
        }
        SyntaxBuildStep::PiecewiseBoth {
            index,
            range,
            condition,
            then_branch,
            else_branch,
        } => {
            context.charge_at(BUILD_CHARGE, range.span())?;
            let cond_term = take(terms, condition, range)?;
            let then_term = take(terms, then_branch, range)?;
            let else_term = take(terms, else_branch, range)?;
            let term = spanned(
                Term::piecewise(&cond_term, &then_term, &else_term, context),
                range,
            )?;
            store_term(terms, index, term, range)
        }
    }
}

/// Evaluates a leaf node directly, schedules lazy branching for `piecewise`,
/// or schedules child evaluations before `Finish` for composite nodes. Of a
/// node with a value in its place, only the charge and the error of the value
/// remain.
fn eval_node(
    source: &str,
    whole: SyntaxRange,
    index: usize,
    nodes: &mut [Option<SyntaxNode>],
    terms: &mut [Option<Result<Term>>],
    stack: &mut Vec<SyntaxBuildStep>,
    context: &mut Context,
) -> Result<()> {
    if has_term(terms, index) {
        let node = take_node(nodes, index, whole)?;
        context.charge_at(BUILD_CHARGE, node.range.span())?;
        return match terms.get(index) {
            Some(Some(Err(error))) => Err(error.clone()),
            _ => Ok(()),
        };
    }
    let leaf_or_piecewise = match nodes.get(index) {
        Some(Some(node)) => match &node.shape {
            SyntaxShape::Number(_)
            | SyntaxShape::Constant
            | SyntaxShape::Undefined
            | SyntaxShape::Symbol
            | SyntaxShape::Truth(_) => Some(None),
            SyntaxShape::Piecewise {
                condition,
                then_branch,
                else_branch,
            } => Some(Some((node.range, *condition, *then_branch, *else_branch))),
            SyntaxShape::Literal(_) => {
                let message =
                    "a truth value, a string or a collection is no operand of an expression";
                return Err(not_a_term(node.range, message, context));
            }
            SyntaxShape::UserCall { .. } => {
                let message = "a call of a user function has no term";
                return Err(not_a_term(node.range, message, context));
            }
            _ => None,
        },
        _ => return Err(missing_node(whole)),
    };
    match leaf_or_piecewise {
        Some(None) => {
            let node = take_node(nodes, index, whole)?;
            let range = node.range;
            let term = build_leaf(source, node, context)?;
            store_term(terms, index, term, range)
        }
        Some(Some((range, condition, then_branch, else_branch))) => {
            let _ = take_node(nodes, index, whole)?;
            check_child(condition, index, range)?;
            check_child(then_branch, index, range)?;
            check_child(else_branch, index, range)?;
            stack.push(SyntaxBuildStep::PiecewiseBranch {
                index,
                range,
                condition,
                then_branch,
                else_branch,
            });
            stack.push(SyntaxBuildStep::Eval(condition));
            Ok(())
        }
        None => {
            stack.push(SyntaxBuildStep::Finish(index));
            match nodes.get(index) {
                Some(Some(node)) => push_children(node, index, stack),
                _ => Err(missing_node(whole)),
            }
        }
    }
}

/// Builds a leaf node (`Number`, `Constant`, `Undefined`, `Symbol`, `Truth`).
fn build_leaf(source: &str, node: SyntaxNode, context: &mut Context) -> Result<Term> {
    let range = node.range;
    match node.shape {
        SyntaxShape::Number(value) => {
            context.charge_at(BUILD_CHARGE, range.span())?;
            spanned(Term::number(value, context), range)
        }
        SyntaxShape::Constant => {
            context.charge_at(BUILD_CHARGE, range.span())?;
            let name = text_at(source, range)?;
            spanned(Term::constant(name, context), range)
        }
        SyntaxShape::Undefined => {
            context.charge_at(BUILD_CHARGE, range.span())?;
            Err(Error::new(
                FaultKind::OutsideDomain,
                range.span(),
                "`undefined` has no value",
            ))
        }
        SyntaxShape::Symbol => {
            context.charge_at(BUILD_CHARGE, range.span())?;
            let name = text_at(source, range)?;
            spanned(Term::symbol(name, context), range)
        }
        SyntaxShape::Truth(value) => {
            context.charge_at(BUILD_CHARGE, range.span())?;
            spanned(Term::truth(value, context), range)
        }
        _ => Err(missing_node(range)),
    }
}

/// The error of the literal at `range`, which a term reaches as an operand or
/// an argument: the failure of the charge of its node, as `undefined` has, or
/// `Fault(Unsupported)`.
fn not_a_term(range: SyntaxRange, message: &str, context: &mut Context) -> Error {
    match context.charge_at(BUILD_CHARGE, range.span()) {
        Ok(()) => Error::new(FaultKind::Unsupported, range.span(), message),
        Err(error) => error,
    }
}

/// Pushes child `Eval` steps in reverse order onto `stack` so they evaluate
/// from left to right.
fn push_children(node: &SyntaxNode, parent: usize, stack: &mut Vec<SyntaxBuildStep>) -> Result<()> {
    let range = node.range;
    match &node.shape {
        SyntaxShape::Negate(operand)
        | SyntaxShape::Reciprocal(operand)
        | SyntaxShape::Predicate { operand, .. }
        | SyntaxShape::Defined(operand)
        | SyntaxShape::Not(operand) => {
            check_child(*operand, parent, range)?;
            stack.push(SyntaxBuildStep::Eval(*operand));
            Ok(())
        }
        SyntaxShape::Power { base, exponent, .. } => {
            check_child(*base, parent, range)?;
            check_child(*exponent, parent, range)?;
            stack.push(SyntaxBuildStep::Eval(*exponent));
            stack.push(SyntaxBuildStep::Eval(*base));
            Ok(())
        }
        SyntaxShape::Derivative { expr, order, .. } => {
            check_child(*expr, parent, range)?;
            check_child(*order, parent, range)?;
            stack.push(SyntaxBuildStep::Eval(*order));
            stack.push(SyntaxBuildStep::Eval(*expr));
            Ok(())
        }
        SyntaxShape::RealRoot { polynomial, index }
        | SyntaxShape::ComplexRoot { polynomial, index } => {
            check_child(*polynomial, parent, range)?;
            check_child(*index, parent, range)?;
            stack.push(SyntaxBuildStep::Eval(*index));
            stack.push(SyntaxBuildStep::Eval(*polynomial));
            Ok(())
        }
        SyntaxShape::Comparison { left, right, .. } => {
            check_child(*left, parent, range)?;
            check_child(*right, parent, range)?;
            stack.push(SyntaxBuildStep::Eval(*right));
            stack.push(SyntaxBuildStep::Eval(*left));
            Ok(())
        }
        SyntaxShape::Sum(operands) | SyntaxShape::Product(operands) => {
            push_reversed_operands(operands, parent, range, stack)
        }
        SyntaxShape::Call { arguments, .. }
        | SyntaxShape::And(arguments)
        | SyntaxShape::Or(arguments) => push_reversed_indices(arguments, parent, range, stack),
        SyntaxShape::Substitute { target, bindings } => {
            check_child(*target, parent, range)?;
            push_reversed_bindings(bindings, parent, range, stack)?;
            stack.push(SyntaxBuildStep::Eval(*target));
            Ok(())
        }
        SyntaxShape::Number(_)
        | SyntaxShape::Constant
        | SyntaxShape::Undefined
        | SyntaxShape::Symbol
        | SyntaxShape::Truth(_)
        | SyntaxShape::Piecewise { .. }
        | SyntaxShape::UserCall { .. }
        | SyntaxShape::Literal(_) => Err(missing_node(range)),
    }
}

/// Pushes `Eval(operands[k].node)` from last to first.
fn push_reversed_operands(
    operands: &[SyntaxOperand],
    parent: usize,
    range: SyntaxRange,
    stack: &mut Vec<SyntaxBuildStep>,
) -> Result<()> {
    let mut index = operands.len();
    while index > 0 {
        index -= 1;
        let child = operands[index].node;
        check_child(child, parent, range)?;
        stack.push(SyntaxBuildStep::Eval(child));
    }
    Ok(())
}

/// Pushes `Eval(indices[k])` from last to first.
fn push_reversed_indices(
    indices: &[usize],
    parent: usize,
    range: SyntaxRange,
    stack: &mut Vec<SyntaxBuildStep>,
) -> Result<()> {
    let mut index = indices.len();
    while index > 0 {
        index -= 1;
        let child = indices[index];
        check_child(child, parent, range)?;
        stack.push(SyntaxBuildStep::Eval(child));
    }
    Ok(())
}

/// Pushes `Eval(bindings[k].value)` from last to first.
fn push_reversed_bindings(
    bindings: &[SyntaxBindingNode],
    parent: usize,
    range: SyntaxRange,
    stack: &mut Vec<SyntaxBuildStep>,
) -> Result<()> {
    let mut index = bindings.len();
    while index > 0 {
        index -= 1;
        let child = bindings[index].value;
        check_child(child, parent, range)?;
        stack.push(SyntaxBuildStep::Eval(child));
    }
    Ok(())
}

/// Decides which branch(es) of a `piecewise` node to evaluate after its
/// condition is built.
fn dispatch_piecewise(
    index: usize,
    range: SyntaxRange,
    condition: usize,
    then_branch: usize,
    else_branch: usize,
    terms: &mut [Option<Result<Term>>],
    stack: &mut Vec<SyntaxBuildStep>,
) -> Result<()> {
    match condition_truth(terms, condition) {
        Some(true) => {
            let _ = take(terms, condition, range)?;
            stack.push(SyntaxBuildStep::PiecewiseSelected {
                index,
                range,
                selected: then_branch,
            });
            stack.push(SyntaxBuildStep::Eval(then_branch));
            Ok(())
        }
        Some(false) => {
            let _ = take(terms, condition, range)?;
            stack.push(SyntaxBuildStep::PiecewiseSelected {
                index,
                range,
                selected: else_branch,
            });
            stack.push(SyntaxBuildStep::Eval(else_branch));
            Ok(())
        }
        None => {
            stack.push(SyntaxBuildStep::PiecewiseBoth {
                index,
                range,
                condition,
                then_branch,
                else_branch,
            });
            stack.push(SyntaxBuildStep::Eval(else_branch));
            stack.push(SyntaxBuildStep::Eval(then_branch));
            Ok(())
        }
    }
}

/// Returns `Some(true)` or `Some(false)` if `terms[index]` is a truth
/// condition literal.
fn condition_truth(terms: &[Option<Result<Term>>], index: usize) -> Option<bool> {
    match terms.get(index) {
        Some(Some(Ok(term))) => match term.as_condition() {
            Some((CondShape::Truth(value), _)) => Some(*value),
            _ => None,
        },
        _ => None,
    }
}

/// Builds a composite node whose children have already been evaluated into
/// `terms`.
fn finish_node(
    source: &str,
    node: SyntaxNode,
    terms: &mut [Option<Result<Term>>],
    context: &mut Context,
) -> Result<Term> {
    let range = node.range;
    match node.shape {
        SyntaxShape::Negate(operand) => {
            context.charge_at(BUILD_CHARGE, range.span())?;
            let operand = take(terms, operand, range)?;
            spanned(operand.negate(context), range)
        }
        SyntaxShape::Reciprocal(operand) => {
            context.charge_at(BUILD_CHARGE, range.span())?;
            let operand = take(terms, operand, range)?;
            spanned(operand.power(-1, context), range)
        }
        SyntaxShape::Power {
            base,
            exponent,
            exponent_range,
        } => power(terms, base, exponent, exponent_range, range, context),
        SyntaxShape::Sum(operands) => {
            let summands = chain_terms(&operands, terms, context)?;
            spanned(Term::sum(&summands, context), range)
        }
        SyntaxShape::Product(operands) => {
            let factors = chain_terms(&operands, terms, context)?;
            spanned(Term::product(&factors, context), range)
        }
        SyntaxShape::Call { head, arguments } => {
            context.charge_at(BUILD_CHARGE, range.span())?;
            let args = take_list(&arguments, terms, range)?;
            let name = text_at(source, head)?;
            spanned(Term::call(name, &args, context), range)
        }
        SyntaxShape::Derivative {
            expr,
            variable,
            order,
        } => {
            context.charge_at(BUILD_CHARGE, range.span())?;
            let expr_term = take(terms, expr, range)?;
            let order_term = take(terms, order, range)?;
            let var_name = text_at(source, variable)?;
            spanned(
                Term::derivative(&expr_term, var_name, &order_term, context),
                range,
            )
        }
        SyntaxShape::Substitute { target, bindings } => {
            context.charge_at(BUILD_CHARGE, range.span())?;
            let target_term = take(terms, target, range)?;
            let pairs = take_bindings(source, &bindings, terms)?;
            spanned(Term::substitute(&target_term, &pairs, context), range)
        }
        SyntaxShape::RealRoot { polynomial, index } => {
            context.charge_at(BUILD_CHARGE, range.span())?;
            let poly_term = take(terms, polynomial, range)?;
            let index_term = take(terms, index, range)?;
            build_real_root(&poly_term, &index_term, range, context)
        }
        SyntaxShape::ComplexRoot { polynomial, index } => {
            context.charge_at(BUILD_CHARGE, range.span())?;
            let poly_term = take(terms, polynomial, range)?;
            let index_term = take(terms, index, range)?;
            build_complex_root(&poly_term, &index_term, range, context)
        }
        SyntaxShape::Comparison {
            relation,
            left,
            right,
        } => {
            context.charge_at(BUILD_CHARGE, range.span())?;
            let left_term = take(terms, left, range)?;
            let right_term = take(terms, right, range)?;
            spanned(
                Term::comparison(relation, &left_term, &right_term, context),
                range,
            )
        }
        SyntaxShape::Predicate { property, operand } => {
            context.charge_at(BUILD_CHARGE, range.span())?;
            let operand_term = take(terms, operand, range)?;
            let prop_name = text_at(source, property)?;
            spanned(Term::property(prop_name, &operand_term, context), range)
        }
        SyntaxShape::Defined(operand) => {
            context.charge_at(BUILD_CHARGE, range.span())?;
            let operand_term = take(terms, operand, range)?;
            spanned(Term::defined(&operand_term, context), range)
        }
        SyntaxShape::Not(operand) => {
            context.charge_at(BUILD_CHARGE, range.span())?;
            let operand_term = take(terms, operand, range)?;
            spanned(Term::not(&operand_term, context), range)
        }
        SyntaxShape::And(operands) => {
            context.charge_at(BUILD_CHARGE, range.span())?;
            let args = take_list(&operands, terms, range)?;
            spanned(Term::and(&args, context), range)
        }
        SyntaxShape::Or(operands) => {
            context.charge_at(BUILD_CHARGE, range.span())?;
            let args = take_list(&operands, terms, range)?;
            spanned(Term::or(&args, context), range)
        }
        SyntaxShape::Number(_)
        | SyntaxShape::Constant
        | SyntaxShape::Undefined
        | SyntaxShape::Symbol
        | SyntaxShape::Truth(_)
        | SyntaxShape::Piecewise { .. }
        | SyntaxShape::UserCall { .. }
        | SyntaxShape::Literal(_) => Err(missing_node(range)),
    }
}

/// Builds a real algebraic literal `root(poly_term, index_term)` and embeds
/// it as a canonical term.
pub(crate) fn build_real_root(
    poly_term: &Term,
    index_term: &Term,
    range: SyntaxRange,
    context: &mut Context,
) -> Result<Term> {
    let mark = context.mark();
    let result = build_algebraic_root_inner(poly_term, index_term, false, range, context);
    context.restore(mark);
    result
}

/// Builds a complex algebraic literal `croot(poly_term, index_term)` and embeds
/// it as a canonical term.
pub(crate) fn build_complex_root(
    poly_term: &Term,
    index_term: &Term,
    range: SyntaxRange,
    context: &mut Context,
) -> Result<Term> {
    let mark = context.mark();
    let result = build_algebraic_root_inner(poly_term, index_term, true, range, context);
    context.restore(mark);
    result
}

/// Validates the univariate polynomial `poly_term` and 0-based index
/// `index_term`, isolates the real (`complex == false`) or complex
/// (`complex == true`) root, and embeds it into a canonical term.
fn build_algebraic_root_inner(
    poly_term: &Term,
    index_term: &Term,
    complex: bool,
    range: SyntaxRange,
    context: &mut Context,
) -> Result<Term> {
    let free = spanned(poly_term.free_symbols(context), range)?;
    if free.is_empty() {
        return Err(Error::new(
            FaultKind::OutsideDomain,
            range.span(),
            "algebraic root polynomial must contain one variable",
        ));
    }
    if free.len() > 1 {
        return Err(Error::new(
            FaultKind::UnknownSymbol,
            range.span(),
            "algebraic root polynomial must contain only one variable",
        ));
    }
    let ring = spanned(PolynomialRing::new(Rationals, &free[0], context), range)?;
    let poly = match ring.expand(poly_term, context) {
        Ok(poly) => poly,
        Err(error) => {
            if matches!(error.kind(), ErrorKind::Fault(FaultKind::NotPolynomial)) {
                return Err(Error::new(
                    FaultKind::OutsideDomain,
                    range.span(),
                    "algebraic root polynomial must be a univariate rational polynomial",
                ));
            }
            return Err(error.with_default_span(range.span()));
        }
    };
    if matches!(poly.degree(), None | Some(0)) {
        return Err(Error::new(
            FaultKind::OutsideDomain,
            range.span(),
            "algebraic root polynomial must have degree at least 1",
        ));
    }
    let root_index = algebraic_root_index(index_term, range, context)?;
    if complex {
        let algebraic = spanned(
            ComplexAlgebraic::from_root(&poly, root_index, context),
            range,
        )?;
        spanned(Term::from_complex_algebraic(&algebraic, context), range)
    } else {
        let algebraic = spanned(RealAlgebraic::from_root(&poly, root_index, context), range)?;
        spanned(Term::from_real_algebraic(&algebraic, context), range)
    }
}

/// Reads the 0-based algebraic root index from the canonical term `index_term`,
/// rejecting negative, non-integer or non-numeric terms with `OutsideDomain`
/// and indices above `max_exponent` (capped at `u32::MAX`, matching
/// [`RealAlgebraic::from_root`] and [`ComplexAlgebraic::from_root`]) with
/// `ResourceLimit(Exponent)`.
fn algebraic_root_index(index_term: &Term, range: SyntaxRange, context: &Context) -> Result<u64> {
    match index_term.as_number() {
        Some(value) => {
            if value.is_integer() && !value.is_negative() {
                let magnitude = value.numerator().magnitude_u64();
                context.check_width_at(
                    LimitField::Exponent,
                    u32::MAX as u64,
                    magnitude,
                    range.span(),
                )?;
                match magnitude {
                    Some(index) => Ok(index),
                    None => Err(Error::new(
                        FaultKind::Internal,
                        range.span(),
                        "root index beyond u64 was admitted",
                    )),
                }
            } else {
                Err(Error::new(
                    FaultKind::OutsideDomain,
                    range.span(),
                    "algebraic root index must be a non-negative integer",
                ))
            }
        }
        None => Err(Error::new(
            FaultKind::OutsideDomain,
            range.span(),
            "algebraic root index must be a non-negative integer",
        )),
    }
}

/// The power of the node over `range`: the term of `base` raised to the
/// term of `exponent`, which must be an integer number.
fn power(
    terms: &mut [Option<Result<Term>>],
    base: usize,
    exponent: usize,
    exponent_range: SyntaxRange,
    range: SyntaxRange,
    context: &mut Context,
) -> Result<Term> {
    context.charge_at(BUILD_CHARGE, range.span())?;
    let base = take(terms, base, range)?;
    let exponent = take(terms, exponent, range)?;
    let value = exponent_value(&exponent, exponent_range, context)?;
    spanned(base.power(value, context), range)
}

/// The integer value of the exponent term `exponent`, written at `range`.
///
/// # Errors
///
/// `Fault(NonIntegerExponent)` when the term is not a number or not an
/// integer; `ResourceLimit` with `LimitField::Exponent` when its magnitude
/// exceeds `max_exponent` or $2^{63} - 1$; both with the span of `range`.
fn exponent_value(exponent: &Term, range: SyntaxRange, context: &Context) -> Result<i64> {
    match exponent.as_number() {
        Some(value) => {
            if value.is_integer() {
                spanned(
                    integer_exponent(value.numerator(), range.span(), context),
                    range,
                )
            } else {
                Err(not_an_integer(range))
            }
        }
        None => Err(not_an_integer(range)),
    }
}

/// The fault of an exponent at `range` that is not an integer constant.
fn not_an_integer(range: SyntaxRange) -> Error {
    Error::new(
        FaultKind::NonIntegerExponent,
        range.span(),
        "an exponent is an integer constant",
    )
}

/// The terms of the operands of a chain, in order; the operand after a `-`
/// or a `/` is the term of its negation or its reciprocal, which is built.
fn chain_terms(
    operands: &[SyntaxOperand],
    terms: &mut [Option<Result<Term>>],
    context: &mut Context,
) -> Result<Vec<Term>> {
    let mut list = Vec::with_capacity(operands.len());
    let mut index = 0;
    while index < operands.len() {
        let term = chain_term(operands[index], terms, context)?;
        list.push(term);
        index += 1;
    }
    Ok(list)
}

/// The term of one operand of a chain. The syntax node of a `+` or a `*`
/// is charged here; that of a `-` or a `/` was charged with the negation or
/// the reciprocal of its operand.
fn chain_term(
    operand: SyntaxOperand,
    terms: &mut [Option<Result<Term>>],
    context: &mut Context,
) -> Result<Term> {
    let range = operand.range;
    match operand.operator {
        SyntaxOperator::Add | SyntaxOperator::Multiply => {
            context.charge_at(BUILD_CHARGE, range.span())?;
            take(terms, operand.node, range)
        }
        SyntaxOperator::Leading | SyntaxOperator::Subtract | SyntaxOperator::Divide => {
            take(terms, operand.node, range)
        }
    }
}

/// Takes the terms at `indices` out of `terms`, in order.
fn take_list(
    indices: &[usize],
    terms: &mut [Option<Result<Term>>],
    range: SyntaxRange,
) -> Result<Vec<Term>> {
    let mut list = Vec::with_capacity(indices.len());
    let mut index = 0;
    while index < indices.len() {
        let term = take(terms, indices[index], range)?;
        list.push(term);
        index += 1;
    }
    Ok(list)
}

/// Takes the `(name, term)` pairs of `bindings` out of `terms`, in order.
fn take_bindings<'a>(
    source: &'a str,
    bindings: &[SyntaxBindingNode],
    terms: &mut [Option<Result<Term>>],
) -> Result<Vec<(&'a str, Term)>> {
    let mut list = Vec::with_capacity(bindings.len());
    let mut index = 0;
    while index < bindings.len() {
        let binding = bindings[index];
        let name = text_at(source, binding.name)?;
        let value = take(terms, binding.value, binding.range)?;
        list.push((name, value));
        index += 1;
    }
    Ok(list)
}

/// Verifies that `child` precedes `parent` in postorder.
fn check_child(child: usize, parent: usize, range: SyntaxRange) -> Result<()> {
    if child < parent {
        Ok(())
    } else {
        Err(Error::new(
            FaultKind::Internal,
            range.span(),
            "a syntax tree is not in postorder",
        ))
    }
}

/// Takes the syntax node `index` out of `nodes`.
fn take_node(
    nodes: &mut [Option<SyntaxNode>],
    index: usize,
    range: SyntaxRange,
) -> Result<SyntaxNode> {
    let taken = match nodes.get_mut(index) {
        Some(slot) => slot.take(),
        None => None,
    };
    match taken {
        Some(node) => Ok(node),
        None => Err(missing_node(range)),
    }
}

/// Takes the term of the node `index` out of `terms`, where it waits for the
/// one node that holds it.
fn take(terms: &mut [Option<Result<Term>>], index: usize, range: SyntaxRange) -> Result<Term> {
    let taken = match terms.get_mut(index) {
        Some(slot) => slot.take(),
        None => None,
    };
    match taken {
        Some(term) => term,
        None => Err(Error::new(
            FaultKind::Internal,
            range.span(),
            "a syntax node whose operand is not built or already taken",
        )),
    }
}

/// Whether `terms` holds a term or an error for the node `index`: one that was
/// put in the place of the node, or that waits for the node that holds this one.
fn has_term(terms: &[Option<Result<Term>>], index: usize) -> bool {
    matches!(terms.get(index), Some(Some(_)))
}

/// Stores `term` into `terms[index]`.
fn store_term(
    terms: &mut [Option<Result<Term>>],
    index: usize,
    term: Term,
    range: SyntaxRange,
) -> Result<()> {
    match terms.get_mut(index) {
        Some(slot) => {
            *slot = Some(Ok(term));
            Ok(())
        }
        None => Err(Error::new(
            FaultKind::Internal,
            range.span(),
            "a syntax node index is out of range",
        )),
    }
}

/// The fault of an empty syntax tree.
fn no_root(whole: SyntaxRange) -> Error {
    Error::new(
        FaultKind::Internal,
        whole.span(),
        "a syntax tree without a root",
    )
}

/// The fault of a missing or already visited syntax node.
fn missing_node(range: SyntaxRange) -> Error {
    Error::new(
        FaultKind::Internal,
        range.span(),
        "a syntax node is missing or already visited",
    )
}

/// `result`, with the span of `range` on an error that has no span.
fn spanned<T>(result: Result<T>, range: SyntaxRange) -> Result<T> {
    match result {
        Ok(value) => Ok(value),
        Err(error) => Err(error.with_default_span(range.span())),
    }
}
