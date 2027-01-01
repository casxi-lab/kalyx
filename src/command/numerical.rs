//! Command-entry handlers, byte-charged P0 display formatters, and pure-integer
//! field-9 decimal approximation for the numerical operations (`precision`,
//! `ball`, `round`, and `approx`) and value kinds (`precision`, `real-ball`,
//! `complex-ball`, and `rounded-real`).

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};

use crate::assumptions::Assumptions;
use crate::functions::FunctionValue;
use crate::number::{Integer, Rational};
use crate::numerical::driver::check_total_bits;
use crate::numerical::framework::{ApproxInput, approximate_function_value};
use crate::numerical::{
    ComplexBall, NumericMethod, Precision, RealBall, RoundedReal, Rounding, round_rational,
};
use crate::session::NamedValues;
use crate::term::{CondShape, Term};
use crate::value::Value;
use crate::{Context, Error, FaultKind, Guarantee, LimitField, Result, Settled, Span};

use super::bindings::{ascii_trim_bounds, split_binding_entry};
use super::dispatch::{extract_number, number_of};
use super::operands::given::{Given, GivenResult, miscounted};
use super::operands::{self, Entry, FunctionText, Reading, Stop, Table};
use super::program::charge_scope;
use super::{Answer, ComplexBallAnswer, RealBallAnswer, Request, guarantee_keyword};

/// `floor(log10(2) * 10^27)`, used to compute exact midpoint significant digits
/// `d(b) = max(1, floor(b * C27 / 10^27))` for all `b: u32`.
const C27: u128 = 301_029_995_663_981_195_213_738_894;

/// Denominator `10^27` for `C27`.
const DEN27: u128 = 1_000_000_000_000_000_000_000_000_000;

/// `floor(log10(2) * 10^18)`, used for the initial `floor_log10` estimate from
/// integer bit lengths.
const C18: i128 = 301_029_995_663_981_195;

/// Denominator `10^18` for `C18`.
const DEN18: i128 = 1_000_000_000_000_000_000;

// ---------------------------------------------------------------------------
// Command handlers

/// `precision`: constructs a [`Precision`] value from `input` (`bits`),
/// required role `rounding`, and optional nested pairs (`abs_tolerance` and
/// `rel_tolerance`; `initial_guard_bits` and `max_guard_bits`; and
/// `max_iterations`), accepting arities 2, 4, 6, and 7. `request.variable` is
/// not read.
pub(super) fn precision(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    operands::start(name, table, request, context)?;
    let bits = parse_u32_operand(name, 0, &request.input, context)?;
    let rounding_entry = required_role_entry(table, 0, "precision")?;
    let abs_entry = optional_role_entry(table, 1, "precision")?;
    let rel_entry = optional_role_entry(table, 2, "precision")?;
    let init_guard_entry = optional_role_entry(table, 3, "precision")?;
    let max_guard_entry = optional_role_entry(table, 4, "precision")?;
    let iter_entry = optional_role_entry(table, 5, "precision")?;

    let valid_arity = matches!(
        (
            abs_entry.is_some(),
            rel_entry.is_some(),
            init_guard_entry.is_some(),
            max_guard_entry.is_some(),
            iter_entry.is_some(),
        ),
        (false, false, false, false, false)
            | (true, true, false, false, false)
            | (true, true, true, true, false)
            | (true, true, true, true, true)
    );
    if !valid_arity {
        return Err(Error::new(
            FaultKind::Syntax,
            None,
            "precision requires 2, 4, 6 or 7 operands: bits, rounding, optional tolerance pair, optional guard-bit pair and optional max_iterations",
        ).into());
    }

    let rounding = parse_rounding_operand(name, rounding_entry, context)?;
    let tolerances = match (abs_entry, rel_entry) {
        (Some(abs), Some(rel)) => Some((
            parse_rational_operand(name, table, abs, context)?,
            parse_rational_operand(name, table, rel, context)?,
        )),
        _ => None,
    };
    let guards = match (init_guard_entry, max_guard_entry) {
        (Some(init), Some(max)) => Some((
            parse_u32_operand(name, init.index, init.text, context)?,
            parse_u32_operand(name, max.index, max.text, context)?,
        )),
        _ => None,
    };
    let iterations = match iter_entry {
        Some(entry) => Some(parse_usize_operand(name, entry.index, entry.text, context)?),
        None => None,
    };

    let parts = PrecisionParts {
        bits,
        rounding,
        tolerances,
        guards,
        iterations,
    };
    let value = operands::in_operand(parts.build(context), name, 0)?;
    Ok(Settled::Value(Answer::Precision(value)))
}

/// What the operands of `precision` say, with `None` for a part that they leave
/// at its default.
struct PrecisionParts {
    bits: u32,
    rounding: Rounding,
    /// The absolute tolerance and the relative one.
    tolerances: Option<(Rational, Rational)>,
    /// The initial number of guard bits and the largest one.
    guards: Option<(u32, u32)>,
    iterations: Option<usize>,
}

impl PrecisionParts {
    /// The precision with these parts.
    ///
    /// # Errors
    ///
    /// Those of [`Precision::new`] and of its methods that set a part, in the
    /// order of the parts.
    fn build(&self, context: &mut Context) -> Result<Precision> {
        let mut value = Precision::new(self.bits, self.rounding, context)?;
        if let Some((absolute, relative)) = &self.tolerances {
            value = value.with_tolerances(absolute, relative, context)?;
        }
        if let Some((initial, maximum)) = self.guards {
            value = value.with_guard_bits(initial, maximum, context)?;
        }
        if let Some(maximum) = self.iterations {
            value = value.with_max_iterations(maximum, context)?;
        }
        Ok(value)
    }
}

/// `ball`: constructs a certified [`RealBall`] (arity 3: `input`=`bits`,
/// `real_lower`, `real_upper`) or [`ComplexBall`] (arity 5: adding
/// `imag_lower`, `imag_upper`), returning [`Answer::RealBall`] or
/// [`Answer::ComplexBall`] with `guarantee: certified`, `working_bits == bits`,
/// and `method: ball`. `request.variable` is not read.
pub(super) fn ball(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    operands::start(name, table, request, context)?;
    let bits = parse_u32_operand(name, 0, &request.input, context)?;
    let real_lo_entry = required_role_entry(table, 0, "ball")?;
    let real_hi_entry = required_role_entry(table, 1, "ball")?;
    let imag_lo_entry = optional_role_entry(table, 2, "ball")?;
    let imag_hi_entry = optional_role_entry(table, 3, "ball")?;

    let imaginary_entries = match (imag_lo_entry, imag_hi_entry) {
        (None, None) => None,
        (Some(lo), Some(hi)) => Some((lo, hi)),
        _ => {
            return Err(Error::new(
                FaultKind::Syntax,
                None,
                "ball requires 3 or 5 operands: bits, real_lower, real_upper, and optional imag_lower and imag_upper pair",
            ).into());
        }
    };

    let real_lower = parse_rational_operand(name, table, real_lo_entry, context)?;
    let real_upper = parse_rational_operand(name, table, real_hi_entry, context)?;
    let imaginary_bounds = match imaginary_entries {
        Some((lo, hi)) => Some((
            parse_rational_operand(name, table, lo, context)?,
            parse_rational_operand(name, table, hi, context)?,
        )),
        None => None,
    };

    let real = operands::in_operand(
        RealBall::from_bounds(&real_lower, &real_upper, bits, context),
        name,
        0,
    )?;
    match imaginary_bounds {
        None => Ok(Settled::Value(Answer::RealBall(RealBallAnswer::new(
            real,
            Guarantee::Certified,
            bits,
            bits,
            NumericMethod::Ball,
        )))),
        Some((imag_lower, imag_upper)) => {
            let imaginary = operands::in_operand(
                RealBall::from_bounds(&imag_lower, &imag_upper, bits, context),
                name,
                0,
            )?;
            let complex =
                operands::in_operand(ComplexBall::new(&real, &imaginary, context), name, 0)?;
            Ok(Settled::Value(Answer::ComplexBall(ComplexBallAnswer::new(
                complex,
                Guarantee::Certified,
                bits,
                bits,
                NumericMethod::Ball,
            ))))
        }
    }
}

/// `round`: rounds the closed rational `input` to `bits` binary significand
/// digits under `rounding` (arity 3), returning [`Answer::RoundedReal`].
/// `request.variable` is not read.
pub(super) fn round(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    operands::start(name, table, request, context)?;
    let value = parse_rational_text(name, table, 0, &request.input, context)?;
    let bits_entry = required_role_entry(table, 0, "round")?;
    let rounding_entry = required_role_entry(table, 1, "round")?;
    let bits = parse_u32_operand(name, bits_entry.index, bits_entry.text, context)?;
    let rounding = parse_rounding_operand(name, rounding_entry, context)?;
    let rounded = operands::in_operand(round_rational(&value, bits, rounding, context), name, 0)?;
    Ok(Settled::Value(Answer::RoundedReal(rounded)))
}

/// `approx`: evaluates `input` numerically to a certified enclosure under
/// required `precision` (`bits`, `precision` display grammar, or in a session the
/// name of a stored precision), required `scope` (`-` for empty scope,
/// `scope_input`, or in a session the name of a stored scope), and repeatable
/// `binding` operands (`NAME = EXPR`, `NAME = [lo, hi]`, or
/// `NAME = ([rlo, rhi], [ilo, ihi])`), giving arity >= 3.
///
/// What the session of the request assumes is merged with `scope`, `-`
/// included, and checked as `scope` is, but only for the symbols that the
/// request names or gives a value: [`with_needed_facts`] drops the others,
/// which have no value to check. The assumptions of the stored function values
/// that `binding` operands name join this scope and are all checked, as are those
/// of the ones that `input` names.
///
/// Converged results return [`Answer::RealBall`] (when the enclosure has zero
/// point imaginary part) or [`Answer::ComplexBall`], carrying
/// [`Guarantee::Certified`] and echoed [`NumericMethod::Evaluation`].
/// Non-converged outcomes settle to [`Settled::State`] without returning an
/// error. `request.variable` is not read.
pub(super) fn approx(
    name: &'static str,
    table: &Table<'_>,
    request: &Request,
    context: &mut Context,
) -> Reading<Settled<Answer>> {
    operands::start(name, table, request, context)?;
    let function =
        operands::in_operand(FunctionText::read(table, &request.input, context), name, 0)?;
    let precision_entry = required_role_entry(table, 0, "approx")?;
    let scope_entry = required_role_entry(table, 1, "approx")?;
    let binding_entries = table.roles.get(2).map_or(&[][..], Vec::as_slice);

    let precision = parse_precision_operand(name, table, precision_entry, context)?;
    let scope = parse_approx_scope_operand(name, table, scope_entry, context)?;
    let (mut bindings, stored) =
        parse_approx_bindings(name, table, binding_entries, precision.bits(), context)?;

    let mut named: BTreeSet<String> = bindings.keys().cloned().collect();
    named.extend(scope.entries().map(|(symbol, _)| String::from(symbol)));
    let merged = operands::with_session_scope(table, scope, context);
    let mut merged = operands::in_operand(merged, name, scope_entry.index)?;
    for (index, facts) in stored {
        named.extend(facts.entries().map(|(symbol, _)| String::from(symbol)));
        merged = operands::in_operand(merged.merge(&facts, context), name, index)?;
    }
    let mut taken = named.clone();
    taken.extend(merged.entries().map(|(symbol, _)| String::from(symbol)));
    let value = function.build_numeric(table, merged, Some(&taken), context);
    let (mut value, balls, facts) = operands::in_operand(value, name, 0)?;
    bindings.extend(balls);
    if operands::session_scope(table).is_some() {
        named.extend(facts);
        value = operands::in_operand(with_needed_facts(&value, &named, context), name, 0)?;
    }
    let enclosed = enclosure(&value, &bindings, &precision, context);
    Ok(operands::in_operand(enclosed, name, 0)?)
}

/// The ball around `value` at `bindings`, which are values of its symbols, or the
/// state in which the evaluation ended.
///
/// # Errors
///
/// Those of [`approximate_function_value`].
fn enclosure(
    value: &FunctionValue,
    bindings: &BTreeMap<String, ApproxInput>,
    precision: &Precision,
    context: &mut Context,
) -> Result<Settled<Answer>> {
    let result = approximate_function_value(value, bindings, precision, context)?;
    let guarantee = result.guarantee();
    let requested_bits = result.requested_bits();
    let working_bits = result.working_bits();
    let method = result.method();
    match result.into_settled_enclosure() {
        Settled::Value(ball) => {
            if ball.is_real() {
                Ok(Settled::Value(Answer::RealBall(RealBallAnswer::new(
                    ball.real().clone(),
                    guarantee,
                    requested_bits,
                    working_bits,
                    method,
                ))))
            } else {
                Ok(Settled::Value(Answer::ComplexBall(ComplexBallAnswer::new(
                    ball,
                    guarantee,
                    requested_bits,
                    working_bits,
                    method,
                ))))
            }
        }
        Settled::State(state) => Ok(Settled::State(state)),
    }
}

/// `precision` for the values `given` and the rounding mode `rounding`.
///
/// # Errors
///
/// `Fault(Unsupported)` for a value that is no number of its place,
/// `Fault(UnknownSymbol)` for a tolerance that is a term and no number, and those of
/// [`PrecisionParts::build`].
pub(super) fn precision_of(
    given: &[Given],
    rounding: &str,
    context: &mut Context,
) -> GivenResult<Settled<Answer>> {
    let (Some(bits), Ok(rounding)) = (given.first(), rounding.parse::<Rounding>()) else {
        return Err(miscounted());
    };
    let count = integer_of(bits)?;
    let (tolerances, guards, iterations) = match &given[1..] {
        [] => (None, None, None),
        [absolute, relative, rest @ ..] => {
            let tolerances = (
                rational_of(absolute, context)?,
                rational_of(relative, context)?,
            );
            match rest {
                [] => (Some(tolerances), None, None),
                [initial, maximum, rest @ ..] if rest.len() < 2 => {
                    let guards = (integer_of(initial)?, integer_of(maximum)?);
                    let iterations = rest.first().map(integer_of).transpose()?;
                    (Some(tolerances), Some(guards), iterations)
                }
                _ => return Err(miscounted()),
            }
        }
        [_] => return Err(miscounted()),
    };
    let parts = PrecisionParts {
        bits: count,
        rounding,
        tolerances,
        guards,
        iterations,
    };
    let value = bits.check(parts.build(context))?;
    Ok(Settled::Value(Answer::Precision(value)))
}

/// `approx` for the value and the precision that `given` are, under the
/// assumptions `scope`. An integer is a precision of as many bits.
///
/// # Errors
///
/// `Fault(Unsupported)` for a value that is no precision, and those of an operand
/// of `approx` that is one name with the value.
pub(super) fn approx_of(
    given: &[Given],
    scope: &Assumptions,
    context: &mut Context,
) -> GivenResult<Settled<Answer>> {
    let [function, precision] = given else {
        return Err(miscounted());
    };
    let precision = match precision.value.downcast_atom::<Precision>() {
        Some(stored) => {
            precision.check(check_total_bits(stored, context))?;
            stored.clone()
        }
        None => {
            let bits = integer_of(precision)?;
            precision.check(Precision::new(bits, Rounding::NearestEven, context))?
        }
    };
    function.check(named_enclosure(&function.value, &precision, scope, context))
}

/// The ball around `value`, as `approx` finds it for an input that is one name
/// with this value.
fn named_enclosure(
    value: &Value,
    precision: &Precision,
    scope: &Assumptions,
    context: &mut Context,
) -> Result<Settled<Answer>> {
    const NAME: &str = "v";
    let names = BTreeMap::from([(String::from(NAME), value.clone())]);
    let table = Table::naming(NamedValues::new(&names, scope));
    charge_scope(scope, context)?;
    let taken: BTreeSet<String> = scope
        .entries()
        .map(|(symbol, _)| String::from(symbol))
        .collect();
    let function = FunctionText::read_text(NAME, context)?;
    let built = function.build_text(&table, scope.clone(), Some(&taken), context);
    let (value, balls, facts) = built.map_err(Error::without_span)?;
    let value = with_needed_facts(&value, &facts, context)?;
    enclosure(&value, &balls, precision, context)
}

/// The rational number for which the name of `given` stands in an expression.
fn rational_of(given: &Given, context: &mut Context) -> GivenResult<Rational> {
    let term = given.check(operands::program_term(&given.value, context))?;
    given.check(number_of(&term))
}

/// The integer that `given` is, in the range of `T`.
fn integer_of<T: TryFrom<u64>>(given: &Given) -> GivenResult<T> {
    let number = given.value.as_term().and_then(Term::as_number);
    let integer = number.filter(|number| number.is_integer() && !number.is_negative());
    let integer = integer.and_then(|number| number.numerator().magnitude_u64());
    match integer.map(T::try_from) {
        Some(Ok(integer)) => Ok(integer),
        _ => Err(given.unsupported("expected a nonnegative bounded integer")),
    }
}

/// `value` with the assumptions about the symbols of `named` alone.
fn with_needed_facts(
    value: &FunctionValue,
    named: &BTreeSet<String>,
    context: &mut Context,
) -> Result<FunctionValue> {
    let mut unneeded = BTreeSet::new();
    for (symbol, _) in value.assumptions().entries() {
        if !named.contains(symbol) {
            unneeded.insert(String::from(symbol));
        }
    }
    let needed = value.assumptions().without(&unneeded, context)?;
    value.with_assumptions(needed, context)
}

// ---------------------------------------------------------------------------
// Operand parsing helpers

fn parse_precision_operand(
    name: &'static str,
    table: &Table<'_>,
    entry: Entry<'_>,
    context: &mut Context,
) -> Reading<Precision> {
    let charge = (entry.text.len() as u64).saturating_add(1);
    operands::in_operand(context.charge(charge), name, entry.index)?;
    let stored = operands::stored::stored_copy::<Precision>(table, entry.text, context);
    if let Some(precision) = operands::in_operand(stored, name, entry.index)? {
        // The session can have made it under a larger limit.
        let checked = check_total_bits(&precision, context);
        return Ok(operands::in_operand(checked, name, entry.index).map(|()| precision)?);
    }
    let (start, end) = ascii_trim_bounds(entry.text, 0, entry.text.len());
    if start == end {
        return Err(operands::at_operand(
            Error::new(
                FaultKind::Syntax,
                Span::new(entry.text.len(), entry.text.len()),
                "expected a positive bit count or precision specification",
            )
            .into(),
            name,
            entry.index,
        ));
    }
    let Some(trimmed) = entry.text.get(start..end) else {
        return Err(operands::at_operand(
            Error::new(
                FaultKind::Internal,
                None,
                "invalid UTF-8 boundary while parsing precision operand",
            )
            .into(),
            name,
            entry.index,
        ));
    };
    if trimmed.starts_with("bits:") {
        return parse_precision_display_spec(
            name,
            table,
            entry.index,
            start,
            end,
            trimmed,
            context,
        );
    }
    if !trimmed.bytes().all(|byte| byte.is_ascii_digit()) {
        return Err(operands::at_operand(
            Error::new(
                FaultKind::Syntax,
                Span::new(start, end),
                "expected a positive bit count or precision specification",
            )
            .into(),
            name,
            entry.index,
        ));
    }
    let Ok(bits) = trimmed.parse::<u32>() else {
        return Err(operands::at_operand(
            Error::new(
                FaultKind::Syntax,
                Span::new(start, end),
                "expected a positive bit count or precision specification",
            )
            .into(),
            name,
            entry.index,
        ));
    };
    Ok(operands::in_operand(
        Precision::new(bits, Rounding::NearestEven, context),
        name,
        entry.index,
    )?)
}

fn parse_precision_display_spec(
    name: &'static str,
    table: &Table<'_>,
    index: u64,
    start: usize,
    end: usize,
    trimmed: &str,
    context: &mut Context,
) -> Reading<Precision> {
    let syntax_err = || {
        operands::at_operand(
            Error::new(
                FaultKind::Syntax,
                Span::new(start, end),
                "expected precision specification `bits: <b>; rounding: <r>; abs: <a>; rel: <rel>; guards: <i>..<m>; iterations: <n>`",
            ),
            name,
            index,
        )
    };
    // Each part without the white space around it, with its offset in the
    // operand.
    let mut parts = Vec::with_capacity(6);
    let mut offset = start;
    for part in trimmed.split(';') {
        parts.push(trim_with_offset(part, offset));
        offset = offset.saturating_add(part.len()).saturating_add(1);
    }
    if parts.len() != 6 {
        return Err(syntax_err().into());
    }
    let Some((bits_str, _)) = labelled_part(parts[0], "bits:") else {
        return Err(syntax_err().into());
    };
    let Some((rounding_str, _)) = labelled_part(parts[1], "rounding:") else {
        return Err(syntax_err().into());
    };
    let Some((abs_str, abs_offset)) = labelled_part(parts[2], "abs:") else {
        return Err(syntax_err().into());
    };
    let Some((rel_str, rel_offset)) = labelled_part(parts[3], "rel:") else {
        return Err(syntax_err().into());
    };
    let Some((guards_str, _)) = labelled_part(parts[4], "guards:") else {
        return Err(syntax_err().into());
    };
    let Some((iters_str, _)) = labelled_part(parts[5], "iterations:") else {
        return Err(syntax_err().into());
    };
    let Some((init_str, max_str)) = guards_str.split_once("..") else {
        return Err(syntax_err().into());
    };
    let (Ok(bits), Ok(rounding), Ok(init_guard), Ok(max_guard), Ok(max_iters)) = (
        bits_str.parse::<u32>(),
        rounding_str.parse::<Rounding>(),
        init_str.trim().parse::<u32>(),
        max_str.trim().parse::<u32>(),
        iters_str.parse::<usize>(),
    ) else {
        return Err(syntax_err().into());
    };
    let abs_tol = parse_shifted_rational(name, table, index, abs_str, abs_offset, context)?;
    let rel_tol = parse_shifted_rational(name, table, index, rel_str, rel_offset, context)?;
    let p = operands::in_operand(Precision::new(bits, rounding, context), name, index)?;
    let p = operands::in_operand(p.with_tolerances(&abs_tol, &rel_tol, context), name, index)?;
    let p = operands::in_operand(
        p.with_guard_bits(init_guard, max_guard, context),
        name,
        index,
    )?;
    Ok(operands::in_operand(
        p.with_max_iterations(max_iters, context),
        name,
        index,
    )?)
}

/// `text` without the white space around it, and the offset of what is left,
/// where `offset` is that of `text`.
fn trim_with_offset(text: &str, offset: usize) -> (&str, usize) {
    let rest = text.trim_start();
    let removed = text.len().saturating_sub(rest.len());
    (rest.trim_end(), offset.saturating_add(removed))
}

/// The text after `label` in `part`, a trimmed part with its offset, without
/// the white space around it and with its own offset, or `None` when the part
/// does not start with `label`.
fn labelled_part<'a>((part, offset): (&'a str, usize), label: &str) -> Option<(&'a str, usize)> {
    let text = part.strip_prefix(label)?;
    Some(trim_with_offset(text, offset.saturating_add(label.len())))
}

fn parse_approx_scope_operand(
    name: &'static str,
    table: &Table<'_>,
    entry: Entry<'_>,
    context: &mut Context,
) -> Result<Assumptions> {
    let charge = (entry.text.len() as u64).saturating_add(1);
    operands::in_operand(context.charge(charge), name, entry.index)?;
    let (start, end) = ascii_trim_bounds(entry.text, 0, entry.text.len());
    if let Some(trimmed) = entry.text.get(start..end)
        && trimmed == "-"
    {
        return Ok(Assumptions::new());
    }
    let scope = operands::read_scope(table, entry.text, context);
    operands::in_operand(scope, name, entry.index)
}

/// The inputs of the `binding` operands by their names, and the assumptions of the
/// stored values in them with the indices of these operands.
type ApproxBindings = (BTreeMap<String, ApproxInput>, Vec<(u64, Assumptions)>);

fn parse_approx_bindings(
    name: &'static str,
    table: &Table<'_>,
    entries: &[Entry<'_>],
    bits: u32,
    context: &mut Context,
) -> Reading<ApproxBindings> {
    let mut seen = BTreeSet::new();
    let mut bindings = BTreeMap::new();
    let mut stored = Vec::new();
    for &entry in entries {
        let parsed = split_binding_entry(name, entry, &mut seen, context)?;
        let (input, facts) = parse_approx_binding_rhs(
            name,
            table,
            entry.index,
            parsed.rhs_text,
            parsed.rhs_offset,
            bits,
            context,
        )?;
        bindings.insert(String::from(parsed.name), input);
        if !facts.is_empty() {
            stored.push((entry.index, facts));
        }
    }
    Ok((bindings, stored))
}

/// The input that the right side `rhs` of a `binding` gives, without the
/// assumptions of the stored values in it, and these.
fn parse_approx_binding_rhs(
    name: &'static str,
    table: &Table<'_>,
    index: u64,
    rhs: &str,
    rhs_offset: usize,
    bits: u32,
    context: &mut Context,
) -> Reading<(ApproxInput, Assumptions)> {
    let enclosure = |ball| (ApproxInput::Enclosure(Box::new(ball)), Assumptions::new());
    if rhs.starts_with('[') {
        let real = parse_real_ball_literal(name, table, index, rhs, rhs_offset, bits, context)?;
        let complex = operands::in_operand(ComplexBall::from_real(&real, context), name, index)?;
        return Ok(enclosure(complex));
    }
    if let Some(after_open) = rhs.strip_prefix('(')
        && after_open.trim_start().starts_with('[')
    {
        let complex =
            parse_complex_ball_literal(name, table, index, rhs, rhs_offset, bits, context)?;
        return Ok(enclosure(complex));
    }
    let (scope, taken) = (Assumptions::new(), BTreeSet::new());
    let read = FunctionText::read(table, rhs, context)
        .map_err(Stop::from)
        .and_then(|read| read.build_numeric(table, scope, Some(&taken), context))
        .map_err(|error| error.with_span_offset(rhs_offset));
    let (mut fv, balls, _) = operands::in_operand(read, name, index)?;
    let facts = fv.assumptions().clone();
    if !facts.is_empty() {
        let unscoped = fv.with_assumptions(Assumptions::new(), context);
        fv = operands::in_operand(unscoped, name, index)?;
    }
    if let Some(q) = fv.term().as_number()
        && matches!(
            fv.condition().as_condition(),
            Some((CondShape::Truth(true), _))
        )
    {
        return Ok((ApproxInput::Rational(q.clone()), facts));
    }
    Ok((ApproxInput::Expression(fv, balls), facts))
}

fn parse_real_ball_literal(
    name: &'static str,
    table: &Table<'_>,
    index: u64,
    text: &str,
    base_offset: usize,
    bits: u32,
    context: &mut Context,
) -> Reading<RealBall> {
    let invalid = || {
        operands::at_operand(
            Error::new(
                FaultKind::InvalidBinding,
                Span::new(base_offset, base_offset.saturating_add(text.len())),
                "ball literal must have the form `[lower, upper]`",
            ),
            name,
            index,
        )
    };
    let Some(inner) = text.strip_prefix('[').and_then(|s| s.strip_suffix(']')) else {
        return Err(invalid().into());
    };
    let mut parts = inner.split(',');
    let (Some(lo_raw), Some(hi_raw), None) = (parts.next(), parts.next(), parts.next()) else {
        return Err(invalid().into());
    };
    let (lo_s, lo_e) = ascii_trim_bounds(lo_raw, 0, lo_raw.len());
    let (hi_s, hi_e) = ascii_trim_bounds(hi_raw, 0, hi_raw.len());
    if lo_s == lo_e || hi_s == hi_e {
        return Err(invalid().into());
    }
    let lo_offset = base_offset.saturating_add(1).saturating_add(lo_s);
    let hi_offset = base_offset
        .saturating_add(1)
        .saturating_add(lo_raw.len())
        .saturating_add(1)
        .saturating_add(hi_s);
    let lo_text = &lo_raw[lo_s..lo_e];
    let hi_text = &hi_raw[hi_s..hi_e];
    let lo = parse_shifted_rational(name, table, index, lo_text, lo_offset, context)?;
    let hi = parse_shifted_rational(name, table, index, hi_text, hi_offset, context)?;
    Ok(operands::in_operand(
        RealBall::from_bounds(&lo, &hi, bits, context),
        name,
        index,
    )?)
}

fn parse_complex_ball_literal(
    name: &'static str,
    table: &Table<'_>,
    index: u64,
    text: &str,
    base_offset: usize,
    bits: u32,
    context: &mut Context,
) -> Reading<ComplexBall> {
    let invalid = || {
        operands::at_operand(
            Error::new(
                FaultKind::InvalidBinding,
                Span::new(base_offset, base_offset.saturating_add(text.len())),
                "complex ball literal must have the form `([re_lo, re_hi], [im_lo, im_hi])`",
            ),
            name,
            index,
        )
    };
    let Some(inner) = text.strip_prefix('(').and_then(|s| s.strip_suffix(')')) else {
        return Err(invalid().into());
    };
    let inner_offset = base_offset.saturating_add(1);
    let (re_s, inner_end) = ascii_trim_bounds(inner, 0, inner.len());
    if re_s == inner_end {
        return Err(invalid().into());
    }
    let rest = &inner[re_s..inner_end];
    let Some(close_re) = rest.find(']') else {
        return Err(invalid().into());
    };
    let re_slice = &rest[..=close_re];
    let after_re = &rest[close_re + 1..];
    let after_re_offset = inner_offset
        .saturating_add(re_s)
        .saturating_add(close_re)
        .saturating_add(1);
    let (comma_pos, after_end) = ascii_trim_bounds(after_re, 0, after_re.len());
    if comma_pos == after_end || !after_re[comma_pos..after_end].starts_with(',') {
        return Err(invalid().into());
    }
    let after_comma = &after_re[comma_pos + 1..after_end];
    let (im_s, im_e) = ascii_trim_bounds(after_comma, 0, after_comma.len());
    if im_s == im_e {
        return Err(invalid().into());
    }
    let im_slice = &after_comma[im_s..im_e];
    let re_offset = inner_offset.saturating_add(re_s);
    let im_offset = after_re_offset
        .saturating_add(comma_pos)
        .saturating_add(1)
        .saturating_add(im_s);

    let re = parse_real_ball_literal(name, table, index, re_slice, re_offset, bits, context)?;
    let im = parse_real_ball_literal(name, table, index, im_slice, im_offset, bits, context)?;
    Ok(operands::in_operand(
        ComplexBall::new(&re, &im, context),
        name,
        index,
    )?)
}

fn parse_shifted_rational(
    name: &'static str,
    table: &Table<'_>,
    index: u64,
    text: &str,
    offset: usize,
    context: &mut Context,
) -> Reading<Rational> {
    let term = match operands::read_term(table, text, context) {
        Ok(term) => term,
        Err(error) => {
            return Err(operands::at_operand(
                error.with_span_offset(offset),
                name,
                index,
            ));
        }
    };
    Ok(extract_number(name, index, &term)?)
}

fn required_role_entry<'a>(
    table: &Table<'a>,
    role_index: usize,
    op_name: &'static str,
) -> Result<Entry<'a>> {
    let Some(entries) = table.roles.get(role_index) else {
        return Err(Error::new(
            FaultKind::Internal,
            None,
            format!("missing role table slot for {op_name}"),
        ));
    };
    let Some(entry) = entries.first() else {
        return Err(Error::new(
            FaultKind::Internal,
            None,
            format!("missing required operand for {op_name}"),
        ));
    };
    Ok(*entry)
}

fn optional_role_entry<'a>(
    table: &Table<'a>,
    role_index: usize,
    op_name: &'static str,
) -> Result<Option<Entry<'a>>> {
    let Some(entries) = table.roles.get(role_index) else {
        return Err(Error::new(
            FaultKind::Internal,
            None,
            format!("missing role table slot for {op_name}"),
        ));
    };
    Ok(entries.first().copied())
}

fn parse_u32_operand(
    name: &'static str,
    index: u64,
    text: &str,
    context: &mut Context,
) -> Result<u32> {
    let charge = (text.len() as u64).saturating_add(1);
    operands::in_operand(context.charge(charge), name, index)?;
    let (start, end) = ascii_trim_bounds(text, 0, text.len());
    if start == end {
        return Err(operands::at_operand(
            Error::new(
                FaultKind::Syntax,
                Span::new(text.len(), text.len()),
                "expected a nonnegative bounded integer",
            ),
            name,
            index,
        ));
    }
    let Some(trimmed) = text.get(start..end) else {
        return Err(operands::at_operand(
            Error::new(
                FaultKind::Internal,
                None,
                "invalid UTF-8 boundary while parsing integer operand",
            ),
            name,
            index,
        ));
    };
    if !trimmed.bytes().all(|byte| byte.is_ascii_digit()) {
        return Err(operands::at_operand(
            Error::new(
                FaultKind::Syntax,
                Span::new(start, end),
                "expected a nonnegative bounded integer",
            ),
            name,
            index,
        ));
    }
    match trimmed.parse::<u32>() {
        Ok(value) => Ok(value),
        Err(_) => Err(operands::at_operand(
            Error::new(
                FaultKind::Syntax,
                Span::new(start, end),
                "expected a nonnegative bounded integer",
            ),
            name,
            index,
        )),
    }
}

fn parse_usize_operand(
    name: &'static str,
    index: u64,
    text: &str,
    context: &mut Context,
) -> Result<usize> {
    let charge = (text.len() as u64).saturating_add(1);
    operands::in_operand(context.charge(charge), name, index)?;
    let (start, end) = ascii_trim_bounds(text, 0, text.len());
    if start == end {
        return Err(operands::at_operand(
            Error::new(
                FaultKind::Syntax,
                Span::new(text.len(), text.len()),
                "expected a nonnegative bounded integer",
            ),
            name,
            index,
        ));
    }
    let Some(trimmed) = text.get(start..end) else {
        return Err(operands::at_operand(
            Error::new(
                FaultKind::Internal,
                None,
                "invalid UTF-8 boundary while parsing integer operand",
            ),
            name,
            index,
        ));
    };
    if !trimmed.bytes().all(|byte| byte.is_ascii_digit()) {
        return Err(operands::at_operand(
            Error::new(
                FaultKind::Syntax,
                Span::new(start, end),
                "expected a nonnegative bounded integer",
            ),
            name,
            index,
        ));
    }
    match trimmed.parse::<usize>() {
        Ok(value) => Ok(value),
        Err(_) => Err(operands::at_operand(
            Error::new(
                FaultKind::Syntax,
                Span::new(start, end),
                "expected a nonnegative bounded integer",
            ),
            name,
            index,
        )),
    }
}

fn parse_rounding_operand(
    name: &'static str,
    entry: Entry<'_>,
    context: &mut Context,
) -> Result<Rounding> {
    let charge = (entry.text.len() as u64).saturating_add(1);
    operands::in_operand(context.charge(charge), name, entry.index)?;
    let (start, end) = ascii_trim_bounds(entry.text, 0, entry.text.len());
    let Some(trimmed) = entry.text.get(start..end) else {
        return Err(operands::at_operand(
            Error::new(
                FaultKind::Internal,
                None,
                "invalid UTF-8 boundary while trimming rounding mode",
            ),
            name,
            entry.index,
        ));
    };
    match trimmed.parse::<Rounding>() {
        Ok(mode) => Ok(mode),
        Err(_) => Err(operands::at_operand(
            Error::new(
                FaultKind::Syntax,
                Span::new(start, end),
                "expected nearest, down, up, zero or away rounding",
            ),
            name,
            entry.index,
        )),
    }
}

fn parse_rational_operand(
    name: &'static str,
    table: &Table<'_>,
    entry: Entry<'_>,
    context: &mut Context,
) -> Reading<Rational> {
    parse_rational_text(name, table, entry.index, entry.text, context)
}

fn parse_rational_text(
    name: &'static str,
    table: &Table<'_>,
    index: u64,
    text: &str,
    context: &mut Context,
) -> Reading<Rational> {
    let term = operands::in_operand(operands::read_term(table, text, context), name, index)?;
    Ok(extract_number(name, index, &term)?)
}

// ---------------------------------------------------------------------------
// Byte-charged P0 display formatters (Field 6)

const fn rounding_keyword(rounding: Rounding) -> &'static str {
    match rounding {
        Rounding::NearestEven => "nearest",
        Rounding::Down => "down",
        Rounding::Up => "up",
        Rounding::TowardZero => "zero",
        Rounding::AwayFromZero => "away",
    }
}

const fn relation_keyword(relation: Ordering) -> &'static str {
    match relation {
        Ordering::Less => "Less",
        Ordering::Equal => "Equal",
        Ordering::Greater => "Greater",
    }
}

fn write_charged(out: &mut String, piece: &str, context: &mut Context) -> Result<()> {
    context.charge_output(piece.len() as u64)?;
    out.push_str(piece);
    Ok(())
}

fn write_rational_charged(out: &mut String, value: &Rational, context: &mut Context) -> Result<()> {
    context.check(LimitField::IntegerBits, value.bit_length())?;
    let text = value.to_string();
    write_charged(out, &text, context)
}

/// Formats a [`Precision`] value as printable ASCII
/// `"bits: <b>; rounding: <r>; abs: <a>; rel: <rel>; guards: <i>..<m>; iterations: <n>"`,
/// charging every output byte via [`Context::charge_output`].
pub(crate) fn format_precision(precision: &Precision, context: &mut Context) -> Result<String> {
    context.check(
        LimitField::IntegerBits,
        precision.absolute_tolerance().bit_length(),
    )?;
    context.check(
        LimitField::IntegerBits,
        precision.relative_tolerance().bit_length(),
    )?;
    let text = precision.to_string();
    context.charge_output(text.len() as u64)?;
    Ok(text)
}

/// Formats a [`RoundedReal`] value as printable ASCII
/// `"<v>; bits: <b>; rounding: <r>; relation: <Less|Equal|Greater>"`,
/// charging every output byte via [`Context::charge_output`].
pub(crate) fn format_rounded_real(rounded: &RoundedReal, context: &mut Context) -> Result<String> {
    let mut out = String::new();
    write_rational_charged(&mut out, rounded.value(), context)?;
    write_charged(&mut out, "; bits: ", context)?;
    write_charged(&mut out, &rounded.bits().to_string(), context)?;
    write_charged(&mut out, "; rounding: ", context)?;
    write_charged(&mut out, rounding_keyword(rounded.rounding()), context)?;
    write_charged(&mut out, "; relation: ", context)?;
    write_charged(&mut out, relation_keyword(rounded.relation()), context)?;
    Ok(out)
}

fn write_ball_metadata_suffix(
    out: &mut String,
    guarantee: Guarantee,
    bits: u32,
    working_bits: u32,
    method: NumericMethod,
    context: &mut Context,
) -> Result<()> {
    write_charged(out, "; guarantee: ", context)?;
    write_charged(out, guarantee_keyword(guarantee), context)?;
    write_charged(out, "; bits: ", context)?;
    write_charged(out, &bits.to_string(), context)?;
    write_charged(out, "; working_bits: ", context)?;
    write_charged(out, &working_bits.to_string(), context)?;
    write_charged(out, "; method: ", context)?;
    write_charged(out, method.keyword(), context)
}

/// Formats field 6 of a [`RealBallAnswer`]:
/// `"[<lo>, <hi>]; guarantee: <g>; bits: <b>; working_bits: <w>; method: <m>"`,
/// charging every output byte via [`Context::charge_output`].
pub(super) fn format_real_ball_text(
    answer: &RealBallAnswer,
    context: &mut Context,
) -> Result<String> {
    let mut out = String::new();
    write_charged(&mut out, "[", context)?;
    write_rational_charged(&mut out, answer.ball().lower(), context)?;
    write_charged(&mut out, ", ", context)?;
    write_rational_charged(&mut out, answer.ball().upper(), context)?;
    write_charged(&mut out, "]", context)?;
    write_ball_metadata_suffix(
        &mut out,
        answer.guarantee(),
        answer.bits(),
        answer.working_bits(),
        answer.method(),
        context,
    )?;
    Ok(out)
}

/// Formats field 6 of a [`ComplexBallAnswer`]:
/// `"([<rlo>, <rhi>], [<ilo>, <ihi>]); guarantee: <g>; bits: <b>; working_bits: <w>; method: <m>"`,
/// charging every output byte via [`Context::charge_output`].
pub(super) fn format_complex_ball_text(
    answer: &ComplexBallAnswer,
    context: &mut Context,
) -> Result<String> {
    let mut out = String::new();
    write_charged(&mut out, "([", context)?;
    write_rational_charged(&mut out, answer.ball().real().lower(), context)?;
    write_charged(&mut out, ", ", context)?;
    write_rational_charged(&mut out, answer.ball().real().upper(), context)?;
    write_charged(&mut out, "], [", context)?;
    write_rational_charged(&mut out, answer.ball().imaginary().lower(), context)?;
    write_charged(&mut out, ", ", context)?;
    write_rational_charged(&mut out, answer.ball().imaginary().upper(), context)?;
    write_charged(&mut out, "])", context)?;
    write_ball_metadata_suffix(
        &mut out,
        answer.guarantee(),
        answer.bits(),
        answer.working_bits(),
        answer.method(),
        context,
    )?;
    Ok(out)
}

// ---------------------------------------------------------------------------
// Pure-integer Field 9 trailing decimal approximation (zero floating point)

/// Midpoint significant digits `d(b) = max(1, floor(b * C27 / 10^27))`.
pub(crate) const fn midpoint_significant_digits(bits: u32) -> u64 {
    let raw = ((bits as u128) * C27) / DEN27;
    if raw < 1 { 1 } else { raw as u64 }
}

/// Compares `num / den` against `10^exp` for positive scratch integers `num`,
/// `den`, charging every scratch operation to `context`.
fn cmp_ratio_pow10(
    num: &Integer,
    den: &Integer,
    exp: i64,
    context: &mut Context,
) -> Result<Ordering> {
    if exp >= 0 {
        let p = Integer::pow10_scratch(exp as u64, context)?;
        let rhs = den.mul_scratch(&p, context)?;
        num.cmp_scratch(&rhs, context)
    } else {
        let p = Integer::pow10_scratch(exp.unsigned_abs(), context)?;
        let lhs = num.mul_scratch(&p, context)?;
        lhs.cmp_scratch(den, context)
    }
}

/// Exact `floor(log10(num / den))` for positive integers `num`, `den` using
/// pure integer arithmetic (zero floating point).
fn floor_log10_pos(num: &Integer, den: &Integer, context: &mut Context) -> Result<i64> {
    context.charge(1)?;
    let delta = i128::from(num.bits()) - i128::from(den.bits());
    let mut e = (delta * C18).div_euclid(DEN18) as i64;
    while matches!(cmp_ratio_pow10(num, den, e, context)?, Ordering::Less) {
        e -= 1;
    }
    while !matches!(cmp_ratio_pow10(num, den, e + 1, context)?, Ordering::Less) {
        e += 1;
    }
    Ok(e)
}

/// Formats `(-1)^neg * q * 10^(e - k + 1)` from the `k`-digit ASCII decimal
/// representation `q_digits` of `q` (`10^(k-1) <= q < 10^k`) according to the
/// canonical fixed-point (`-4 <= e <= 6`) / scientific (`e < -4 || e > 6`)
/// grammar with trailing fractional zeros stripped.
fn format_scaled_decimal(neg: bool, q_digits: &str, e: i64) -> Result<String> {
    let digits = q_digits.trim_end_matches('0');
    if digits.is_empty() {
        return Err(Error::new(
            FaultKind::Internal,
            None,
            "nonzero decimal mantissa had no significant digits",
        ));
    }
    let mut body = String::new();
    if (-4..=6).contains(&e) {
        if e >= 0 {
            let int_len = (e + 1) as usize;
            if digits.len() <= int_len {
                body.push_str(digits);
                let mut zeros = int_len - digits.len();
                while zeros > 0 {
                    body.push('0');
                    zeros -= 1;
                }
            } else {
                let (Some(int_part), Some(frac_part)) =
                    (digits.get(..int_len), digits.get(int_len..))
                else {
                    return Err(Error::new(
                        FaultKind::Internal,
                        None,
                        "invalid decimal split boundary",
                    ));
                };
                body.push_str(int_part);
                body.push('.');
                body.push_str(frac_part);
            }
        } else {
            body.push_str("0.");
            let mut zeros = (-e - 1) as usize;
            while zeros > 0 {
                body.push('0');
                zeros -= 1;
            }
            body.push_str(digits);
        }
    } else {
        let Some(first) = digits.get(..1) else {
            return Err(Error::new(
                FaultKind::Internal,
                None,
                "missing leading decimal digit",
            ));
        };
        body.push_str(first);
        if digits.len() > 1 {
            let Some(rest) = digits.get(1..) else {
                return Err(Error::new(
                    FaultKind::Internal,
                    None,
                    "invalid scientific mantissa boundary",
                ));
            };
            body.push('.');
            body.push_str(rest);
        }
        body.push('e');
        body.push(if e >= 0 { '+' } else { '-' });
        body.push_str(&e.unsigned_abs().to_string());
    }
    if neg {
        let mut signed = String::with_capacity(body.len() + 1);
        signed.push('-');
        signed.push_str(&body);
        Ok(signed)
    } else {
        Ok(body)
    }
}

/// Computes `(mid_str, rad_str)` for one real interval `[lo, hi]` with `d`
/// midpoint significant digits using pure integer arithmetic charged to
/// `context`.
pub(crate) fn compute_real_component_decimal(
    lo: &Rational,
    hi: &Rational,
    d: u64,
    context: &mut Context,
) -> Result<(String, String)> {
    let n_lo = lo.numerator();
    let d_lo = lo.denominator();
    let n_hi = hi.numerator();
    let d_hi = hi.denominator();

    // Unreduced sum `lo + hi = (n_lo * d_hi + n_hi * d_lo) / (d_lo * d_hi)`.
    let t1 = n_lo.mul_scratch(d_hi, context)?;
    let t2 = n_hi.mul_scratch(d_lo, context)?;
    let sum_num = t1.add_scratch(&t2, context)?;
    let sum_den = d_lo.mul_scratch(d_hi, context)?;

    // Determine rounded midpoint `M = m_num / m_den` (with `m_den > 0`) and
    // its canonical decimal text `mid_str`.
    let (m_num, m_den, mid_str) = if sum_num.is_zero() {
        (
            Integer::from(0_u64),
            Integer::from(1_u64),
            String::from("0"),
        )
    } else {
        let absorbed = if n_lo.is_negative() && n_hi.is_positive() {
            // Cross-zero zero absorption: |lo + hi| * 10^d < 2 * (hi - lo),
            // equivalently |sum_num| * 10^d < 2 * (t2 - t1) since sum_den > 0.
            let abs_sum = sum_num.abs_scratch(context)?;
            let pow_d = Integer::pow10_scratch(d, context)?;
            let lhs = abs_sum.mul_scratch(&pow_d, context)?;
            let diff_num = t2.sub_scratch(&t1, context)?;
            let rhs = diff_num.mul_scratch(&Integer::from(2_u64), context)?;
            matches!(lhs.cmp_scratch(&rhs, context)?, Ordering::Less)
        } else {
            false
        };

        if absorbed {
            (
                Integer::from(0_u64),
                Integer::from(1_u64),
                String::from("0"),
            )
        } else {
            let neg = sum_num.is_negative();
            let am_num = sum_num.abs_scratch(context)?;
            let am_den = sum_den.mul_scratch(&Integer::from(2_u64), context)?;
            let mut e_m = floor_log10_pos(&am_num, &am_den, context)?;
            let mut s = e_m - (d as i64) + 1;
            let (a_m, b_m) = if s <= 0 {
                let p = Integer::pow10_scratch(s.unsigned_abs(), context)?;
                (am_num.mul_scratch(&p, context)?, am_den)
            } else {
                let p = Integer::pow10_scratch(s as u64, context)?;
                (am_num, am_den.mul_scratch(&p, context)?)
            };
            let (mut q, r) = a_m.div_rem_scratch(&b_m, context)?;
            let two_r = r.mul_scratch(&Integer::from(2_u64), context)?;
            let cmp = two_r.cmp_scratch(&b_m, context)?;
            if matches!(cmp, Ordering::Greater) || (matches!(cmp, Ordering::Equal) && q.is_odd()) {
                q = q.add_scratch(&Integer::from(1_u64), context)?;
            }
            let pow10_d = Integer::pow10_scratch(d, context)?;
            if matches!(q.cmp_scratch(&pow10_d, context)?, Ordering::Equal) {
                q = Integer::pow10_scratch(d - 1, context)?;
                e_m += 1;
                s += 1;
            }
            let q_digits = q.to_decimal_scratch(context)?;
            let text = format_scaled_decimal(neg, &q_digits, e_m)?;
            let (exact_num, exact_den) = if s >= 0 {
                let scale = Integer::pow10_scratch(s as u64, context)?;
                let mag = q.mul_scratch(&scale, context)?;
                let signed = if neg { mag.negated() } else { mag };
                (signed, Integer::from(1_u64))
            } else {
                let scale = Integer::pow10_scratch(s.unsigned_abs(), context)?;
                let signed = if neg { q.negated() } else { q };
                (signed, scale)
            };
            (exact_num, exact_den, text)
        }
    };

    // Exact radius `R_exact = max(hi - M, M - lo)` as unreduced pairs.
    let hi_m_left = n_hi.mul_scratch(&m_den, context)?;
    let hi_m_right = m_num.mul_scratch(d_hi, context)?;
    let r1_num = hi_m_left.sub_scratch(&hi_m_right, context)?;
    let r1_den = d_hi.mul_scratch(&m_den, context)?;

    let m_lo_left = m_num.mul_scratch(d_lo, context)?;
    let m_lo_right = n_lo.mul_scratch(&m_den, context)?;
    let r2_num = m_lo_left.sub_scratch(&m_lo_right, context)?;
    let r2_den = d_lo.mul_scratch(&m_den, context)?;

    let cross_1 = r1_num.mul_scratch(&r2_den, context)?;
    let cross_2 = r2_num.mul_scratch(&r1_den, context)?;
    let (r_num, r_den) = match cross_1.cmp_scratch(&cross_2, context)? {
        Ordering::Less => (r2_num, r2_den),
        Ordering::Equal | Ordering::Greater => (r1_num, r1_den),
    };

    let rad_str = if !r_num.is_positive() {
        String::from("0")
    } else {
        let mut e_r = floor_log10_pos(&r_num, &r_den, context)?;
        let s_r = e_r - 1;
        let (a_r, b_r) = if s_r <= 0 {
            let p = Integer::pow10_scratch(s_r.unsigned_abs(), context)?;
            (r_num.mul_scratch(&p, context)?, r_den)
        } else {
            let p = Integer::pow10_scratch(s_r as u64, context)?;
            (r_num, r_den.mul_scratch(&p, context)?)
        };
        let (mut q_r, rem_r) = a_r.div_rem_scratch(&b_r, context)?;
        if !rem_r.is_zero() {
            q_r = q_r.add_scratch(&Integer::from(1_u64), context)?;
        }
        let hundred = Integer::from(100_u64);
        if matches!(q_r.cmp_scratch(&hundred, context)?, Ordering::Equal) {
            q_r = Integer::from(10_u64);
            e_r += 1;
        }
        let qr_digits = q_r.to_decimal_scratch(context)?;
        format_scaled_decimal(false, &qr_digits, e_r)?
    };

    Ok((mid_str, rad_str))
}

/// Formats field 9 of a [`RealBallAnswer`] as `"<mid> +/- <rad>"`, charging
/// all scratch integer work to `max_work` and every emitted byte via
/// [`Context::charge_output`].
pub(super) fn format_real_ball_decimal(
    answer: &RealBallAnswer,
    context: &mut Context,
) -> Result<String> {
    let d = midpoint_significant_digits(answer.bits());
    let (mid, rad) =
        compute_real_component_decimal(answer.ball().lower(), answer.ball().upper(), d, context)?;
    let mut out = String::with_capacity(mid.len() + 5 + rad.len());
    write_charged(&mut out, &mid, context)?;
    write_charged(&mut out, " +/- ", context)?;
    write_charged(&mut out, &rad, context)?;
    Ok(out)
}

/// Formats field 9 of a [`ComplexBallAnswer`] as
/// `"(<mid_re> +/- <rad_re>, <mid_im> +/- <rad_im>)"` (unconditionally
/// parenthesized, real part computed before imaginary part), charging all
/// scratch integer work to `max_work` and every emitted byte via
/// [`Context::charge_output`].
pub(super) fn format_complex_ball_decimal(
    answer: &ComplexBallAnswer,
    context: &mut Context,
) -> Result<String> {
    let d = midpoint_significant_digits(answer.bits());
    let (mid_re, rad_re) = compute_real_component_decimal(
        answer.ball().real().lower(),
        answer.ball().real().upper(),
        d,
        context,
    )?;
    let (mid_im, rad_im) = compute_real_component_decimal(
        answer.ball().imaginary().lower(),
        answer.ball().imaginary().upper(),
        d,
        context,
    )?;
    let mut out =
        String::with_capacity(mid_re.len() + rad_re.len() + mid_im.len() + rad_im.len() + 14);
    write_charged(&mut out, "(", context)?;
    write_charged(&mut out, &mid_re, context)?;
    write_charged(&mut out, " +/- ", context)?;
    write_charged(&mut out, &rad_re, context)?;
    write_charged(&mut out, ", ", context)?;
    write_charged(&mut out, &mid_im, context)?;
    write_charged(&mut out, " +/- ", context)?;
    write_charged(&mut out, &rad_im, context)?;
    write_charged(&mut out, ")", context)?;
    Ok(out)
}
