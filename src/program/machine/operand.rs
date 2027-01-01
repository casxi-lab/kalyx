//! The calls in an operand of a session.
//!
//! The machine runs the calls of an operand and builds nothing else of it: whoever
//! reads the operand knows what it is, such as a function value with the points where
//! it has a value. So [`run_calls`] leaves a text of the operand in which a new name
//! stands for each outermost call, and the values of these names.
//!
//! The operand is walked from the left to the right. Two things in it decide what the
//! walk does, and the host tells what they are by the rules of the operand, once the
//! calls in them have run: the condition of a `piecewise` with a call in a branch, and
//! the order of a `derivative` with a call in its first operand. A call in a branch that
//! is not chosen does not run. Its name then has a value that no expression takes, so an
//! operand that came to it all the same would fail and not have a wrong value.

use std::collections::{BTreeMap, BTreeSet};

use crate::functions::Within;
use crate::value::Value;
use crate::{Context, Error, LimitField, LimitId, Result, Settled, Truth};

use super::super::calls::{expression, is_user_function};
use super::super::display::expression_text;
use super::super::{CompiledExpr, CompiledNode, LitCondition, SyntaxExpr};
use super::{Grammar, Host, Machine, ScopeKind, Step, internal, run_steps, unsupported};

/// A text of an operand, or of a part of one, in which names stand for its calls.
pub(crate) struct WithoutCalls {
    pub(crate) text: String,
    /// The values of the names in the text, and of the variables of its `derivative`s.
    pub(crate) names: BTreeMap<String, Value>,
    /// The names of the calls in the first operand of a `derivative` or a `substitute`.
    /// What this binds is bound in their values too.
    pub(crate) open: BTreeSet<String>,
}

/// What the order of a `derivative` is, or the expression of a condition, which is 1
/// where this holds and 0 where it does not.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Decided {
    /// The number 0.
    Zero,
    /// Another number.
    NonZero,
    /// No number.
    Open,
    /// It has a fault, and so has the operand, since its building comes there.
    Fault,
}

/// A part of an operand.
#[derive(Clone, Copy)]
pub(super) struct Part {
    node: usize,
    /// What is around it, and `None` when it is in a branch that is not chosen.
    within: Option<Within>,
}

/// What the walk of an operand has found.
#[derive(Default)]
pub(super) struct Found {
    /// The names of the calls, by their nodes.
    names: BTreeMap<usize, String>,
    /// The positions of their values among those that wait. A call that does not run
    /// has none.
    values: BTreeMap<usize, usize>,
    open: BTreeSet<String>,
}

/// The text of the operand `expr`, which was read by `grammar`, with a name for each
/// outermost call of a user function, and the values of its names; or the state in which
/// a call ended. What is reserved for the values stays reserved.
///
/// # Errors
///
/// Those of the calls, as [`run_call`](super::run_call); `Fault(Unsupported)` for a call
/// in the polynomial of a root; and the request failures of the walk and the text.
pub(crate) fn run_calls(
    expr: &CompiledExpr,
    grammar: Grammar,
    host: &mut impl Host,
    context: &mut Context,
) -> Result<Settled<WithoutCalls>> {
    let root = expr.nodes.len().saturating_sub(1);
    run_steps(
        &expr.nodes,
        grammar,
        host,
        context,
        |machine, _| {
            machine.scan_next(root, Some(Within::default()));
            Ok(())
        },
        |machine, context| machine.written(root, context),
    )
}

impl<H: Host> Machine<'_, H> {
    /// Schedules the walk of `node`, if it holds a call.
    fn scan_next(&mut self, node: usize, within: Option<Within>) {
        if self.frame.code.calls().holds(node) {
            self.steps.push(Step::Scan(Part { node, within }));
        }
    }

    /// Schedules the steps for the calls in `part`.
    pub(super) fn scan(&mut self, part: Part, context: &mut Context) -> Result<()> {
        let code = self.frame.code.clone();
        let Part { node, within } = part;
        let holds = |node: &usize| code.calls().holds(*node);
        let this = code.nodes().get(node).ok_or_else(internal)?;
        match (expression(this), within) {
            (Some(SyntaxExpr::Call { name, .. }), _) if is_user_function(name) => {
                if within.is_some() {
                    self.steps.extend([Step::Keep(node), Step::Value(node)]);
                } else {
                    self.found.names.insert(node, code.calls().name(node));
                }
                return Ok(());
            }
            (Some(SyntaxExpr::Derivative { expr, order, .. }), Some(within)) if holds(expr) => {
                self.steps.push(Step::Decide(part));
                self.scan_next(*order, Some(number(within)));
                return Ok(());
            }
            (
                Some(SyntaxExpr::Piecewise {
                    condition,
                    then_branch,
                    else_branch,
                }),
                Some(_),
            ) if holds(then_branch) || holds(else_branch) => {
                self.steps.push(Step::Decide(part));
                self.scan_next(*condition, within);
                return Ok(());
            }
            (Some(SyntaxExpr::Substitute { target, bindings }), Some(around)) if holds(target) => {
                for (_, value) in bindings.iter().rev() {
                    self.scan_next(*value, within);
                }
                let names = bindings.iter().map(|(name, _)| name);
                return self.scan_bound(*target, names, around, context);
            }
            (
                Some(
                    SyntaxExpr::RealRoot { polynomial, .. }
                    | SyntaxExpr::ComplexRoot { polynomial, .. },
                ),
                Some(_),
            ) if holds(polynomial) => {
                return Err(unsupported(
                    "the polynomial of a root takes no call of a user function",
                ));
            }
            _ => {}
        }
        for below in this.held().into_iter().rev() {
            let within = within.map(|within| within_part(this, *below, within));
            self.scan_next(*below, within);
        }
        Ok(())
    }

    /// Schedules the walk of `node`, the first operand of a `derivative` or a
    /// `substitute` that is `around` it and binds `names`.
    fn scan_bound<'n>(
        &mut self,
        node: usize,
        names: impl Iterator<Item = &'n String>,
        around: Within,
        context: &mut Context,
    ) -> Result<()> {
        self.frame.enter(ScopeKind::Binder);
        for name in names {
            self.frame.declare(name, None, context)?;
        }
        self.steps.push(Step::Leave);
        let within = Within {
            opaque: true,
            in_term: true,
            ..around
        };
        self.scan_next(node, Some(within));
        Ok(())
    }

    /// Schedules the walk of the first operand of the `derivative` `part`, whose order is
    /// found, or of the branches of the `piecewise` `part`, whose condition is found.
    pub(super) fn decide(&mut self, part: Part, context: &mut Context) -> Result<()> {
        let code = self.frame.code.clone();
        let around = part.within.ok_or_else(internal)?;
        match code.expression(part.node)? {
            SyntaxExpr::Derivative {
                expr,
                variable,
                order,
            } => match self.order(*order, number(around), context)? {
                // The call is its first operand and binds nothing.
                Decided::Zero => {
                    let within = Within {
                        opaque: true,
                        ..around
                    };
                    self.scan_next(*expr, Some(within));
                }
                // The operand comes to a fault of the order behind its first operand.
                Decided::NonZero | Decided::Open | Decided::Fault => {
                    self.scan_bound(*expr, std::iter::once(variable), around, context)?;
                }
            },
            SyntaxExpr::Piecewise {
                condition,
                then_branch,
                else_branch,
            } => {
                let decided = self.decided(*condition, around, context)?;
                let chosen = |is_chosen: bool| is_chosen.then_some(around);
                let is_open = decided == Decided::Open;
                let second = chosen(is_open || decided == Decided::Zero);
                let first = chosen(is_open || decided == Decided::NonZero);
                self.scan_next(*else_branch, second);
                self.scan_next(*then_branch, first);
            }
            _ => return Err(internal()),
        }
        Ok(())
    }

    /// What the order `node` is, which is `within` the operand. A limit of a value is none
    /// here, as for every order that is built only to see whether it is 0: the operand comes
    /// to the order again, with no less reserved.
    fn order(&mut self, node: usize, within: Within, context: &mut Context) -> Result<Decided> {
        let order = self.decided(node, within, context);
        let is_of_a_value = |error: &Error| {
            let work = LimitId::Field(LimitField::Work);
            error
                .exceeded()
                .is_some_and(|exceeded| *exceeded.id() != work)
        };
        match order {
            Err(error) if is_of_a_value(&error) => Ok(Decided::Fault),
            order => order,
        }
    }

    /// What the order or the condition `node` is, which is `within` the operand.
    fn decided(&mut self, node: usize, within: Within, context: &mut Context) -> Result<Decided> {
        let part = self.written(node, context)?;
        let mut bound = BTreeSet::new();
        for scope in self.frame.binders() {
            context.charge(scope.names.len() as u64)?;
            bound.extend(scope.names.keys().cloned());
        }
        self.host.decide(&part, &bound, within, context)
    }

    /// Gives the call `node` its name, for which the last value stands.
    pub(super) fn keep(&mut self, node: usize) -> Result<()> {
        let name = self.frame.code.calls().name(node);
        if self.frame.binders().next().is_some() {
            self.found.open.insert(name.clone());
        }
        let position = self.values.len().checked_sub(1).ok_or_else(internal)?;
        self.found.values.insert(node, position);
        self.found.names.insert(node, name);
        Ok(())
    }

    /// The text of `node`, the calls in which are found. A name that a `derivative` or a
    /// `substitute` around it binds has no value there.
    fn written(&self, node: usize, context: &mut Context) -> Result<WithoutCalls> {
        let code = &self.frame.code;
        let written = expression_text(code.nodes(), node, &self.found.names, context)?;
        let (mut names, mut open) = (BTreeMap::new(), BTreeSet::new());
        for name in written.symbols.union(&written.variables) {
            let value = match self.frame.find(name, false, context)? {
                Some(local) => local,
                None => self.host.outer(name),
            };
            if let Some(value) = value {
                names.insert(String::from(*name), value);
            }
        }
        for part in written.parts {
            let name = self.found.names.get(&part).ok_or_else(internal)?;
            let value = match self.found.values.get(&part) {
                Some(position) => {
                    let (value, _) = self.values.get(*position).ok_or_else(internal)?;
                    value.clone()
                }
                // No expression takes a truth value.
                None => Value::from_truth(Truth::True, context)?,
            };
            if self.found.open.contains(name) {
                open.insert(name.clone());
            }
            names.insert(name.clone(), value);
        }
        Ok(WithoutCalls {
            text: written.text,
            names,
            open,
        })
    }
}

/// What is around a number that is no term of its own, such as an exponent, in a part
/// that is `within` the operand.
const fn number(within: Within) -> Within {
    Within {
        in_term: false,
        ..within
    }
}

/// What is around `below`, which `node` holds, where `within` is around `node`.
fn within_part(node: &CompiledNode, below: usize, within: Within) -> Within {
    if let CompiledNode::Condition(LitCondition::Defined(_)) = node {
        return Within {
            opaque: true,
            defined: true,
            in_term: false,
        };
    }
    match expression(node) {
        Some(
            SyntaxExpr::Power { exponent: last, .. }
            | SyntaxExpr::Derivative { order: last, .. }
            | SyntaxExpr::RealRoot { index: last, .. }
            | SyntaxExpr::ComplexRoot { index: last, .. },
        ) if *last == below => number(within),
        _ => within,
    }
}
