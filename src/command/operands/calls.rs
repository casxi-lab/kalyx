//! The calls of user functions in an operand that `input` or `literal_input` reads.
//!
//! Only an operand of a session that binds a user function can have one. Such an
//! operand with a `(` in its text is read with the functions of the session. Where it
//! then has a call, the machine of a program finds the value of each call, and another
//! text is read in place of the operand, in which a new name stands for each of these
//! values. All else of the operand stays as it is written, so it means what it does
//! without a call, and the value of a call means what that of a bound name does.
//!
//! Which calls of a `piecewise` or a `derivative` run can depend on a condition or an
//! order in the operand. [`decide`] finds it as the building of the operand does.

use std::collections::BTreeSet;

use crate::assumptions::Assumptions;
use crate::context::Context;
use crate::functions::{Within, build_part};
use crate::number::Rational;
use crate::program::{CAPTURED, CompiledExpr, Decided, Grammar, run_calls};
use crate::session::NamedValues;
use crate::syntax::tree::SyntaxShape;
use crate::syntax::{self, SyntaxTree};
use crate::term::Term;
use crate::{Error, FaultKind, Result, Settled};

use super::super::program::with_host;
use super::places::{Places, Read};
use super::terms::Takes;
use super::{Binds, Names, Reading, Stop, Table, fault_apart, user_calls};

/// The tree of `text`, in which the functions of the session of `table` are called;
/// `None`, without a charge, where `text` has no such call at first sight. The caller
/// reads it then as the text of a session without functions.
///
/// # Errors
///
/// Those of the parser, with their spans, and the request failures of the charge for the
/// names of the session, which is that of a program.
pub(super) fn read(
    table: &Table<'_>,
    text: &str,
    grammar: Grammar,
    context: &mut Context,
) -> Result<Option<SyntaxTree>> {
    let Some(names) = table.bindings.filter(|names| names.has_functions()) else {
        return Ok(None);
    };
    if !text.contains('(') {
        return Ok(None);
    }
    let calls = user_calls(names, context)?;
    let tree = match grammar {
        Grammar::Expression => syntax::read_tree_with_calls(text, &calls, context),
        Grammar::Literal => syntax::read_literal_tree(text, Some(&calls), context),
    };
    tree.map(Some)
}

/// Whether `tree` has the call of a user function.
pub(super) fn has_call(tree: &SyntaxTree) -> bool {
    let mut nodes = tree.nodes.iter();
    nodes.any(|node| matches!(node.shape, SyntaxShape::UserCall { .. }))
}

/// What `read` gives for the text that stands for `text` once its calls have run, and for
/// a table of the names of that text. `tree` is the tree of `text` by `grammar`, and the
/// names of the operand stand for values of the kinds of `takes`.
///
/// # Errors
///
/// Those of the calls and of `read`, without a span, since nobody wrote the text; those
/// of the compiling of the expression, which are request failures, with theirs; and the
/// state in which a call ended.
pub(super) fn read_without<T>(
    table: &Table<'_>,
    (text, tree): (&str, SyntaxTree),
    (grammar, takes): (Grammar, Takes<'_>),
    context: &mut Context,
    read: impl FnOnce(&Table<'_>, &str, &mut Context) -> Result<T>,
) -> Reading<T> {
    let expr = CompiledExpr::from_tree(text, tree, context)?;
    let mark = context.mark();
    let result = inside(table, context, |table, context| {
        with_host(table, |host| {
            run_calls(&expr, grammar, host.reading(takes.in_part()), context)
        })
    });
    let result = match result {
        Ok(Settled::Value(new)) => {
            let nothing = Assumptions::new();
            let facts = table.bindings.map_or(&nothing, NamedValues::assumptions);
            let names = NamedValues::new(&new.names, facts).with_open(&new.open);
            read(&Table::naming(names), &new.text, context).map_err(Stop::Error)
        }
        Ok(Settled::State(state)) => Err(Stop::State(state)),
        Err(error) => Err(Stop::Error(error)),
    };
    context.restore(mark);
    result.map_err(|stop| match stop {
        Stop::Error(error) => Stop::Error(Error::without_span(error)),
        Stop::State(state) => Stop::State(state),
    })
}

/// What `run` gives for the names of the session of `table` without the facts about the
/// symbols that the operation binds in this operand.
fn inside<T>(
    table: &Table<'_>,
    context: &mut Context,
    run: impl FnOnce(&Table<'_>, &mut Context) -> Result<T>,
) -> Result<T> {
    let names = table
        .bindings
        .filter(|names| !names.assumptions().is_empty());
    let (Some(names), false) = (names, matches!(table.binds, Binds::Nothing)) else {
        return run(table, context);
    };
    let symbols = table.bound_symbols(context)?;
    let facts = names.assumptions().without(&symbols, context)?;
    run(&Table::naming(names.under(&facts)), context)
}

/// What `text` is, the order of a `derivative` or the expression of a condition in an
/// operand that takes `takes`. The calls around it bind the symbols `bound`, and it is
/// `within` the operand. It is read and built as the operand is.
///
/// # Errors
///
/// `Fault(Unsupported)` where a value of `names` has a symbol of `bound`, which would not
/// be told apart here from the one that is bound, and the request failures.
pub(in crate::command) fn decide(
    names: NamedValues<'_>,
    text: &str,
    takes: Takes<'_>,
    (bound, within): (&BTreeSet<String>, Within),
    context: &mut Context,
) -> Result<Decided> {
    let mark = context.mark();
    let term = build_apart(names, text, takes, (bound, within), context);
    context.restore(mark);
    Ok(match term?.as_ref().map(Term::as_number) {
        Ok(Some(number)) if Rational::is_zero(number) => Decided::Zero,
        Ok(Some(_)) => Decided::NonZero,
        Ok(None) => Decided::Open,
        Err(_) => Decided::Fault,
    })
}

/// The term of `text`, or the fault that it has, for [`decide`].
fn build_apart(
    bindings: NamedValues<'_>,
    text: &str,
    takes: Takes<'_>,
    (bound, within): (&BTreeSet<String>, Within),
    context: &mut Context,
) -> Result<Result<Term>> {
    let read: Read = syntax::read_tree;
    let tree = read(text, context)?;
    let places = Places::find(text, &tree.nodes, 0)?;
    let (names, apart) = Names::read(bindings, places, (read, read), takes, context)?;
    if !bound.is_empty() && names.has_symbol_of(bindings, bound, context)? {
        return Err(Error::new(FaultKind::Unsupported, None, CAPTURED));
    }
    let (text, tree) = apart.unwrap_or((text.into(), tree));
    fault_apart(match takes {
        Takes::Function | Takes::Numeric => build_part(&text, tree, &names, within, context),
        Takes::Term | Takes::Ring(_) => names.build(&text, tree, context),
    })
}
