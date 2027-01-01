//! The calls of user functions in an operand that `input` or `literal_input` reads.
//!
//! Only an operand of a session that binds a user function can have one. Such an
//! operand with a `(` in its text is read with the functions of the session. Where it
//! then has a call, the machine of a program finds the value of each call, and of each
//! `derivative`, `substitute` and `piecewise` whose meaning a call in it decides, and
//! another text is read in place of the operand, in which a new name stands for each of
//! these values. So a call means in an operand what it means in an expression of a
//! program, and the value of a call means there what a bound name does.

use crate::assumptions::Assumptions;
use crate::context::Context;
use crate::program::{CompiledExpr, Grammar, run_calls};
use crate::session::NamedValues;
use crate::syntax::tree::SyntaxShape;
use crate::syntax::{self, SyntaxTree};
use crate::{Error, Result, Settled};

use super::super::program::with_host;
use super::{Reading, Stop, Table, user_calls};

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
/// a table of the names of that text. `tree` is the tree of `text` by `grammar`.
///
/// # Errors
///
/// Those of the calls and of `read`, without a span, since nobody wrote the text; the
/// limits of a compiled expression, with theirs; and the state in which a call ended.
pub(super) fn read_without<T>(
    table: &Table<'_>,
    (text, tree): (&str, SyntaxTree),
    grammar: Grammar,
    context: &mut Context,
    read: impl FnOnce(&Table<'_>, &str, &mut Context) -> Result<T>,
) -> Reading<T> {
    let expr = CompiledExpr::from_tree(text, tree, context)?;
    let mark = context.mark();
    let result = with_host(table, |host| run_calls(&expr, grammar, host, context));
    let result = match result {
        Ok(Settled::Value((text, names))) => {
            let nothing = Assumptions::new();
            let facts = table.bindings.map_or(&nothing, NamedValues::assumptions);
            let table = Table::naming(NamedValues::new(&names, facts));
            read(&table, &text, context).map_err(Stop::Error)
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
