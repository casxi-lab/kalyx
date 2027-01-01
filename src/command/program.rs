//! What a program needs from the command entry: the values of its expressions,
//! the truth of its conditions and the results of its commands.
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
mod tests;

use std::collections::BTreeMap;

use crate::assumptions::Assumptions;
use crate::functions::FunctionValue;
use crate::program::Host;
use crate::session::NamedValues;
use crate::term::{CondShape, Term};
use crate::value::Value;
use crate::{Context, Error, FaultKind, Result, Settled, Truth};

use super::operands::given::{Compute, Given};
use super::operands::{program_term, read_program_text};
use super::values::value_of;
use super::{collection, iterator, numerical};

/// The command entry for a program that runs with the names `outer` around it.
pub(crate) struct ProgramHost<'a> {
    outer: NamedValues<'a>,
}

impl<'a> ProgramHost<'a> {
    pub(crate) const fn new(outer: NamedValues<'a>) -> Self {
        Self { outer }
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
        names: &BTreeMap<String, Value>,
        context: &mut Context,
    ) -> Result<Value> {
        read_program_text(NamedValues::new(names, self.scope()), text, context)
    }

    /// The condition as its constructors decide it, and otherwise as `f-refine`
    /// does under the assumptions, which may be none.
    fn condition(
        &mut self,
        text: &str,
        names: &BTreeMap<String, Value>,
        context: &mut Context,
    ) -> Result<Truth> {
        let value = self.expression(text, names, context)?;
        let Some(term) = value.as_term() else {
            return Err(no_result());
        };
        let truth = truth_of(term);
        if truth != Truth::Unknown {
            return Ok(truth);
        }
        let function = FunctionValue::from_term(term, self.scope().clone(), context)?;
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

/// The function of a command whose operands are all values of any kind.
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
        "iter-zip" => iterator::pairs,
        "iter-product" => iterator::product,
        "iter-permutations" => iterator::arrangements,
        "iter-combinations" => iterator::selections,
        "iter-collect" => iterator::collection,
        "iter-step" => iterator::step,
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
