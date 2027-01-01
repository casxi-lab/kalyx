//! The operations `program`, `fn` and `call`, and what a program needs from the
//! command entry: the values of its expressions, the truth of its conditions and
//! the results of its commands.
//!
//! An expression is read by the rules of the operand of `literal`, with the names
//! of the program as the bindings, so an expression means the same in a program
//! and in a session. A command gets the values of its operands and takes the half
//! of its operation that knows no text. An error of either has neither a span nor
//! an entry frame of its own: the source of a program is no operand of the
//! command.

#[cfg(test)]
mod function_tests;
#[cfg(test)]
mod iterator_tests;
#[cfg(test)]
mod tests;

use std::collections::{BTreeMap, BTreeSet};

use crate::assumptions::Assumptions;
use crate::context::StorageCost;
use crate::functions::{FunctionValue, Within};
use crate::program::{
    Decided, Grammar, Host, WithoutCalls, define, iterate, run_call, run_program,
};
use crate::session::NamedValues;
use crate::term::{CondShape, Term};
use crate::value::{Iterated, Iteration, Value};
use crate::{Context, Error, FaultKind, Result, Settled, Truth};

use super::operands::given::{Compute, Given};
use super::operands::{self, Reading, Table, Takes, program_term, read_program_text};
use super::values::{answer_of, value_of};
use super::{Answer, Request, collection, iterator, numerical};

/// `program`: the result of the program of the input. It reads the bindings and the
/// assumptions of the session, if there is one, and changes neither.
pub(super) fn program(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    run_input(name, table, request, context, |text, host, context| {
        let program = operands::read_program(host.outer, text, context)?;
        run_program(&program, host, context)
    })
}

/// `call`: the result of the call of the input. The function is the one that the
/// session binds to its name, and the arguments are expressions of a program.
pub(super) fn call(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    run_input(name, table, request, context, |text, host, context| {
        let call = operands::read_call(host.outer, text, context)?;
        run_call(&call, host, context)
    })
}

/// The function that `text` defines, with the values that `names` give to its free
/// names, and its name.
pub(super) fn definition(
    text: &str,
    names: NamedValues<'_>,
    context: &mut Context,
) -> Result<(String, Value)> {
    let definition = operands::read_user_function(names, text, context)?;
    let name = String::from(definition.name());
    let value_of = |name: &str, context: &mut Context| {
        context.charge((name.len() as u64).saturating_add(1))?;
        Ok(names.get(name).cloned())
    };
    let value = define(definition, value_of, context)?;
    Ok((name, value))
}

/// What `run` gives with the host of the session of `table`, and without one with a host
/// that has no names.
pub(super) fn with_host<T>(table: &Table<'_>, run: impl FnOnce(&mut ProgramHost<'_>) -> T) -> T {
    let (none, nothing) = (BTreeMap::new(), Assumptions::new());
    let names = table.bindings.unwrap_or(NamedValues::new(&none, &nothing));
    run(&mut ProgramHost::new(names))
}

/// What `iteration` makes outside a session, as [`iterate`].
///
/// # Errors
///
/// As [`iterate`].
pub(crate) fn iterate_alone(
    iteration: Iteration,
    context: &mut Context,
) -> Result<Settled<Iterated>> {
    let (none, nothing) = (BTreeMap::new(), Assumptions::new());
    let mut host = ProgramHost::new(NamedValues::new(&none, &nothing));
    iterate(iteration, &mut host, context)
}

/// The answer of what `run` gives for the input with the host of the session of `table`.
fn run_input(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
    run: impl FnOnce(&str, &mut ProgramHost<'_>, &mut Context) -> Result<Settled<Value>>,
) -> Reading<Settled<Answer>> {
    operands::start(name, table, request, context)?;
    let result = with_host(table, |host| run(&request.input, host, context));
    match operands::in_operand(result, name, 0)? {
        Settled::Value(value) => {
            let answer = operands::in_operand(answer_of(value, context), name, 0)?;
            Ok(Settled::Value(answer))
        }
        Settled::State(state) => Ok(Settled::State(state)),
    }
}

/// The command entry for a program that runs with the names `outer` around it.
pub(crate) struct ProgramHost<'a> {
    outer: NamedValues<'a>,
    /// What the names in the operand stand for whose calls run.
    takes: Takes<'static>,
}

impl<'a> ProgramHost<'a> {
    pub(crate) const fn new(outer: NamedValues<'a>) -> Self {
        Self {
            outer,
            takes: Takes::Term,
        }
    }

    /// This host for the calls in an operand that takes `takes`.
    pub(super) const fn reading(&mut self, takes: Takes<'static>) -> &mut Self {
        self.takes = takes;
        self
    }

    const fn scope(&self) -> &'a Assumptions {
        self.outer.assumptions()
    }
}

impl Host for ProgramHost<'_> {
    fn outer(&self, name: &str) -> Option<Value> {
        self.outer.get(name).cloned()
    }

    fn expression(
        &mut self,
        text: &str,
        grammar: Grammar,
        names: &BTreeMap<String, Value>,
        context: &mut Context,
    ) -> Result<Value> {
        read_program_text(
            NamedValues::new(names, self.scope()),
            text,
            grammar,
            context,
        )
    }

    /// The condition as its constructors decide it, and otherwise as `f-refine`
    /// does under the assumptions, which may be none.
    fn condition(
        &mut self,
        text: &str,
        names: &BTreeMap<String, Value>,
        bound: &BTreeSet<String>,
        context: &mut Context,
    ) -> Result<Truth> {
        let value = self.expression(text, Grammar::Literal, names, context)?;
        let Some(term) = value.as_term() else {
            return Err(no_result());
        };
        let truth = truth_of(term);
        if truth != Truth::Unknown {
            return Ok(truth);
        }
        // A `derivative` or a `substitute` binds the names of `bound`, so they are other
        // symbols than those that the facts are about.
        let scope = if bound.is_empty() {
            charge_scope(self.scope(), context)?;
            self.scope().clone()
        } else {
            self.scope().without(bound, context)?
        };
        let function = FunctionValue::from_term(term, scope, context)?;
        let refined = function.refine(&Assumptions::new(), context)?;
        // Where the condition of the value is open, so is whether it has one.
        match refined.condition().as_condition() {
            Some((CondShape::Truth(true), _)) => Ok(truth_of(refined.term())),
            _ => Ok(Truth::Unknown),
        }
    }

    fn term(&self, value: &Value, context: &mut Context) -> Result<Term> {
        program_term(value, context)
    }

    fn decide(
        &mut self,
        part: &WithoutCalls,
        bound: &BTreeSet<String>,
        within: Within,
        context: &mut Context,
    ) -> Result<Decided> {
        let names = NamedValues::new(&part.names, self.scope()).with_open(&part.open);
        operands::decide(names, &part.text, self.takes, (bound, within), context)
    }

    fn command(
        &mut self,
        command: &str,
        given: &[Value],
        word: Option<&str>,
        context: &mut Context,
    ) -> Result<Settled<Value>> {
        let given = Given::all(given);
        let result = match (command, word, given.as_slice()) {
            ("col-field", Some(field), [target]) => collection::field_of(target, field, context),
            ("precision", Some(rounding), _) => numerical::precision_of(&given, rounding, context),
            // It uses the facts only with a function value that has facts of its own, and
            // no call that a `derivative` or a `substitute` is around gets one. Where the
            // operation binds a symbol, a fact of the value about it fails either way,
            // since the symbol has no number here.
            ("approx", None, _) => numerical::approx_of(&given, self.scope(), context),
            (_, None, _) => match compute(command) {
                Some(compute) => compute(&given, context),
                None => return Err(no_result()),
            },
            _ => return Err(no_result()),
        };
        match result.map_err(|error| error.in_program())? {
            Settled::Value(answer) => value_of(&answer, context).map(Settled::Value),
            Settled::State(state) => Ok(Settled::State(state)),
        }
    }

    fn iterated(&mut self, done: Iterated, context: &mut Context) -> Result<Value> {
        value_of(&iterator::answer_of(done, context)?, context)
    }
}

/// Charges for a copy of `scope`.
pub(super) fn charge_scope(scope: &Assumptions, context: &mut Context) -> Result<()> {
    let cost = scope.storage();
    context.charge(cost.nodes.saturating_add(cost.bytes))
}

/// What the expression of a condition says, which is 1 or 0 where the condition
/// is decided.
fn truth_of(term: &Term) -> Truth {
    match term.as_number() {
        Some(number) if number.is_zero() => Truth::False,
        Some(_) => Truth::True,
        None => Truth::Unknown,
    }
}

/// The function of a command whose operands are all values of any kind. The machine runs
/// `iter-collect` and `iter-step` itself.
fn compute(command: &str) -> Option<Compute> {
    let compute: Compute = match command {
        "col-len" => collection::length,
        "col-elem" => collection::element,
        "col-slice" => collection::slice,
        "col-concat" => collection::concatenation,
        "col-equal" => collection::equality,
        "col-lookup" => collection::lookup,
        "col-contains" => collection::membership,
        "iter-range" => iterator::range,
        "iter-counter" => iterator::counter,
        "iter-repeat" => iterator::repetition,
        "iter-list" => iterator::elements,
        "iter-map" => iterator::mapping,
        "iter-filter" => iterator::filtering,
        "iter-zip" => iterator::pairs,
        "iter-product" => iterator::product,
        "iter-permutations" => iterator::arrangements,
        "iter-combinations" => iterator::selections,
        _ => return None,
    };
    Some(compute)
}

/// The fault of a command or a condition that the compiler does not make.
fn no_result() -> Error {
    Error::new(
        FaultKind::Internal,
        None,
        "a program runs a command or decides a condition that the compiler does not make",
    )
}
