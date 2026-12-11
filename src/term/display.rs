//! The display text of terms: deterministic, byte-stable, charged, and
//! written from one loop over one stack of owned steps.
//!
//! The grammar, with minimal parentheses, is stated in the contract of the
//! term core:
//!
//! - a number is its decimal integer or fraction, `-3/4`;
//! - a named constant is its name, `pi` or `i`, and a symbol is its name;
//! - a power is its base, `^` and its exponent, as `x^2` or `x^(-1)`, with
//!   the base in parentheses unless it is a constant, a symbol or a call;
//! - a product is its factors in their stored order, joined by `*`, each sum
//!   among them in parentheses, after the prefix of its coefficient: nothing
//!   for 1, `-` for -1, and the number and `*` otherwise;
//! - a sum is its constant when that is not 0, then its monomials in their
//!   stored order, each after ` + `, or ` - ` and the magnitude of a negative
//!   coefficient; a first monomial takes no separator, only `-` when its
//!   coefficient is negative; a coefficient whose magnitude is not 1 is
//!   written before its core with `*`; a core is never a sum, so it needs no
//!   parentheses;
//! - a call is its name and its arguments in parentheses, joined by `, `.
//!
//! Each step charges one unit, and each piece of text charges its bytes with
//! `charge_output` before it is written, so a failure leaves no output: the
//! text is returned only when the whole term was written.

use crate::number::Rational;
use crate::{Context, LimitField, Result};

use super::exponent;
use super::formal;
use super::node::{
    ConstantShape, TermShape, internal, is_minus_one, is_one, is_sum, rational_bits,
};
use super::{CondShape, Relation, Term};

/// A pending step of the display.
enum TermDisplayStep {
    /// A term, in parentheses when the flag is set.
    Term(Term, bool),
    /// A fixed piece of text.
    Token(TermDisplayToken),
    /// The exponent of a power, with its `^`.
    Exponent(i64),
    /// The separator, the coefficient and the core of the monomial at this
    /// position of a sum.
    Monomial(Term, usize),
    /// One coefficient position `deg` of an algebraic constant's minimal
    /// polynomial in `x`, with whether an earlier nonzero term was written.
    AlgebraicTerm(Term, usize, bool),
    /// The `, <index>)` suffix of an algebraic constant.
    AlgebraicSuffix(u64),
}

/// A fixed piece of text.
#[derive(Clone, Copy)]
enum TermDisplayToken {
    /// `)`.
    Close,
    /// `*`, between two factors.
    Times,
    /// `, `, between two arguments.
    Comma,
    /// ` = `, between a binding name and its value in `substitute`.
    BindingEquals,
    /// A comparison operator with spaces, such as ` == `.
    Relation(Relation),
}

/// The display text of `term`.
pub(super) fn display(term: &Term, context: &mut Context) -> Result<String> {
    let mut text = String::new();
    let mut stack = Vec::new();
    stack.push(TermDisplayStep::Term(term.clone(), false));
    while let Some(step) = stack.pop() {
        context.charge(1)?;
        display_step(step, &mut stack, &mut text, context)?;
    }
    Ok(text)
}

/// Takes one step: writes its text, or pushes the steps that write it.
fn display_step(
    step: TermDisplayStep,
    stack: &mut Vec<TermDisplayStep>,
    text: &mut String,
    context: &mut Context,
) -> Result<()> {
    match step {
        TermDisplayStep::Term(term, parenthesized) => {
            if parenthesized {
                write(text, "(", context)?;
                stack.push(TermDisplayStep::Token(TermDisplayToken::Close));
            }
            display_term(&term, stack, text, context)
        }
        TermDisplayStep::Token(token) => write_token(text, token, context),
        TermDisplayStep::Exponent(exponent) => write(text, &exponent_text(exponent), context),
        TermDisplayStep::Monomial(sum, index) => {
            display_monomial(&sum, index, stack, text, context)
        }
        TermDisplayStep::AlgebraicTerm(term, degree, written) => {
            display_algebraic_term(&term, degree, written, stack, text, context)
        }
        TermDisplayStep::AlgebraicSuffix(index) => display_algebraic_suffix(index, text, context),
    }
}

/// Writes a fixed piece of text.
fn write_token(text: &mut String, token: TermDisplayToken, context: &mut Context) -> Result<()> {
    match token {
        TermDisplayToken::Close => write(text, ")", context),
        TermDisplayToken::Times => write(text, "*", context),
        TermDisplayToken::Comma => write(text, ", ", context),
        TermDisplayToken::BindingEquals => write(text, " = ", context),
        TermDisplayToken::Relation(relation) => write_relation(text, relation, context),
    }
}

/// Writes a comparison relation surrounded by single spaces.
fn write_relation(text: &mut String, relation: Relation, context: &mut Context) -> Result<()> {
    let operator = match relation {
        Relation::Eq => " == ",
        Relation::Ne => " != ",
        Relation::Lt => " < ",
        Relation::Le => " <= ",
        Relation::Gt => " > ",
        Relation::Ge => " >= ",
    };
    write(text, operator, context)
}

/// Writes the text of one node and pushes the steps of its children.
fn display_term(
    term: &Term,
    stack: &mut Vec<TermDisplayStep>,
    text: &mut String,
    context: &mut Context,
) -> Result<()> {
    match &term.0.shape {
        TermShape::Number(value) => write(text, &number_text(value, context)?, context),
        TermShape::Constant(constant) => match constant {
            ConstantShape::Named(named) => write(text, named.name(), context),
            ConstantShape::RealAlgebraic(id) => {
                write(text, "root(", context)?;
                stack.push(TermDisplayStep::AlgebraicSuffix(id.index));
                stack.push(TermDisplayStep::AlgebraicTerm(term.clone(), 0, false));
                Ok(())
            }
            ConstantShape::ComplexAlgebraic(id) => {
                write(text, "croot(", context)?;
                stack.push(TermDisplayStep::AlgebraicSuffix(id.index));
                stack.push(TermDisplayStep::AlgebraicTerm(term.clone(), 0, false));
                Ok(())
            }
        },
        TermShape::Symbol(name) => write(text, name, context),
        TermShape::Call(head) => {
            if formal::is_substitute_call(term) {
                write(text, "substitute(", context)?;
                stack.push(TermDisplayStep::Token(TermDisplayToken::Close));
                push_substitute_bindings(stack, &term.0.children);
                stack.push(TermDisplayStep::Term(term.0.children[0].clone(), false));
                return Ok(());
            }
            write(text, &head.name, context)?;
            write(text, "(", context)?;
            stack.push(TermDisplayStep::Token(TermDisplayToken::Close));
            push_joined(stack, &term.0.children, TermDisplayToken::Comma);
            Ok(())
        }
        TermShape::Power(exponent) => {
            let base = match term.0.children.first() {
                Some(base) => base,
                None => return Err(internal("a power without a base")),
            };
            stack.push(TermDisplayStep::Exponent(*exponent));
            stack.push(TermDisplayStep::Term(base.clone(), !is_atom(base)));
            Ok(())
        }
        TermShape::Product(coefficient) => {
            let prefix = coefficient_prefix(coefficient, context)?;
            write(text, &prefix, context)?;
            push_joined(stack, &term.0.children, TermDisplayToken::Times);
            Ok(())
        }
        TermShape::Sum(constant, _) => {
            if !constant.is_zero() {
                write(text, &number_text(constant, context)?, context)?;
            }
            push_monomials(stack, term);
            Ok(())
        }
        TermShape::Condition(condition) => {
            display_condition(condition, &term.0.children, stack, text, context)
        }
    }
}

/// Writes one term of an algebraic constant's minimal polynomial in `x`
/// (in canonical ascending-degree order) and pushes the next degree step.
fn display_algebraic_term(
    term: &Term,
    degree: usize,
    written: bool,
    stack: &mut Vec<TermDisplayStep>,
    text: &mut String,
    context: &mut Context,
) -> Result<()> {
    let id = match &term.0.shape {
        TermShape::Constant(
            ConstantShape::RealAlgebraic(id) | ConstantShape::ComplexAlgebraic(id),
        ) => id,
        _ => {
            return Err(internal(
                "algebraic display step without algebraic constant",
            ));
        }
    };
    let coefficient = match id.coefficients.get(degree) {
        Some(coefficient) => coefficient,
        None => return Ok(()),
    };
    let next_degree = degree + 1;
    if coefficient.is_zero() {
        stack.push(TermDisplayStep::AlgebraicTerm(
            term.clone(),
            next_degree,
            written,
        ));
        return Ok(());
    }
    if degree == 0 {
        write(text, &number_text(coefficient, context)?, context)?;
    } else {
        write_algebraic_monomial(coefficient, degree, written, text, context)?;
    }
    stack.push(TermDisplayStep::AlgebraicTerm(
        term.clone(),
        next_degree,
        true,
    ));
    Ok(())
}

/// Writes `coefficient * x^degree` (with canonical sum separator and minimal
/// coefficient prefix) for `degree >= 1`.
fn write_algebraic_monomial(
    coefficient: &Rational,
    degree: usize,
    written: bool,
    text: &mut String,
    context: &mut Context,
) -> Result<()> {
    let negative = coefficient.is_negative();
    if written {
        write(text, if negative { " - " } else { " + " }, context)?;
    } else if negative {
        write(text, "-", context)?;
    }
    if !is_one(coefficient) && !is_minus_one(coefficient) {
        let number = number_text(coefficient, context)?;
        write(text, without_sign(&number), context)?;
        write(text, "*", context)?;
    }
    write(text, "x", context)?;
    if degree > 1 {
        write(text, "^", context)?;
        write(text, &(degree as u64).to_string(), context)?;
    }
    Ok(())
}

/// Writes the `, <index>)` suffix of a real algebraic constant.
fn display_algebraic_suffix(index: u64, text: &mut String, context: &mut Context) -> Result<()> {
    write(text, ", ", context)?;
    write(text, &index.to_string(), context)?;
    write(text, ")", context)
}

/// Writes a condition node and pushes the display steps of its children.
fn display_condition(
    condition: &CondShape,
    children: &[Term],
    stack: &mut Vec<TermDisplayStep>,
    text: &mut String,
    context: &mut Context,
) -> Result<()> {
    match condition {
        CondShape::Truth(value) => write(text, if *value { "true" } else { "false" }, context),
        CondShape::Comparison(relation) => {
            let (Some(left), Some(right)) = (children.first(), children.get(1)) else {
                return Err(internal("a comparison without two operands"));
            };
            let parenthesize = starts_with_truth_keyword(left, context)?;
            stack.push(TermDisplayStep::Term(right.clone(), false));
            stack.push(TermDisplayStep::Token(TermDisplayToken::Relation(
                *relation,
            )));
            stack.push(TermDisplayStep::Term(left.clone(), parenthesize));
            Ok(())
        }
        CondShape::Predicate(property) => {
            let Some(operand) = children.first() else {
                return Err(internal("a predicate without an operand"));
            };
            let mut prefix = String::from("is_");
            prefix.push_str(property);
            prefix.push('(');
            write(text, &prefix, context)?;
            stack.push(TermDisplayStep::Token(TermDisplayToken::Close));
            stack.push(TermDisplayStep::Term(operand.clone(), false));
            Ok(())
        }
        CondShape::Defined => {
            let Some(operand) = children.first() else {
                return Err(internal("a defined predicate without an operand"));
            };
            write(text, "defined(", context)?;
            stack.push(TermDisplayStep::Token(TermDisplayToken::Close));
            stack.push(TermDisplayStep::Term(operand.clone(), false));
            Ok(())
        }
        CondShape::Not => {
            let Some(operand) = children.first() else {
                return Err(internal("a negation without an operand"));
            };
            write(text, "not(", context)?;
            stack.push(TermDisplayStep::Token(TermDisplayToken::Close));
            stack.push(TermDisplayStep::Term(operand.clone(), false));
            Ok(())
        }
        CondShape::And => {
            write(text, "and(", context)?;
            stack.push(TermDisplayStep::Token(TermDisplayToken::Close));
            push_joined(stack, children, TermDisplayToken::Comma);
            Ok(())
        }
        CondShape::Or => {
            write(text, "or(", context)?;
            stack.push(TermDisplayStep::Token(TermDisplayToken::Close));
            push_joined(stack, children, TermDisplayToken::Comma);
            Ok(())
        }
    }
}

/// Returns `true` when the leftmost display token of `term` is `true` or
/// `false`, so a comparison wraps its left side in parentheses to stay
/// unambiguous.
fn starts_with_truth_keyword(term: &Term, context: &mut Context) -> Result<bool> {
    let mut current = term.clone();
    loop {
        context.charge(1)?;
        match &current.0.shape {
            TermShape::Symbol(name) => {
                return Ok(name.as_ref() == "true" || name.as_ref() == "false");
            }
            TermShape::Power(_) => match current.0.children.first() {
                Some(base) if is_atom(base) => current = base.clone(),
                _ => return Ok(false),
            },
            TermShape::Product(coefficient) => {
                if !is_one(coefficient) {
                    return Ok(false);
                }
                match current.0.children.first() {
                    Some(first) if !is_sum(first) => current = first.clone(),
                    _ => return Ok(false),
                }
            }
            TermShape::Sum(constant, coefficients) => {
                if !constant.is_zero() {
                    return Ok(false);
                }
                match (coefficients.first(), current.0.children.first()) {
                    (Some(first_coeff), Some(first_core)) if is_one(first_coeff) => {
                        current = first_core.clone();
                    }
                    _ => return Ok(false),
                }
            }
            TermShape::Number(_)
            | TermShape::Constant(_)
            | TermShape::Call(_)
            | TermShape::Condition(_) => return Ok(false),
        }
    }
}

/// Pushes `, x1 = v1, ..., xk = vk` in reverse onto `stack`.
fn push_substitute_bindings(stack: &mut Vec<TermDisplayStep>, children: &[Term]) {
    let mut index = children.len();
    while index >= 3 {
        index -= 2;
        stack.push(TermDisplayStep::Term(children[index + 1].clone(), false));
        stack.push(TermDisplayStep::Token(TermDisplayToken::BindingEquals));
        stack.push(TermDisplayStep::Term(children[index].clone(), false));
        stack.push(TermDisplayStep::Token(TermDisplayToken::Comma));
    }
}

/// Writes the separator and the coefficient of the monomial at `index` of
/// `sum`, and pushes its core, which is never a sum.
fn display_monomial(
    sum: &Term,
    index: usize,
    stack: &mut Vec<TermDisplayStep>,
    text: &mut String,
    context: &mut Context,
) -> Result<()> {
    let (constant, coefficients) = match &sum.0.shape {
        TermShape::Sum(constant, coefficients) => (constant, coefficients),
        TermShape::Number(_)
        | TermShape::Constant(_)
        | TermShape::Symbol(_)
        | TermShape::Call(_)
        | TermShape::Power(_)
        | TermShape::Product(_)
        | TermShape::Condition(_) => {
            return Err(internal("a monomial of a term that is not a sum"));
        }
    };
    let (coefficient, core) = match (coefficients.get(index), sum.0.children.get(index)) {
        (Some(coefficient), Some(core)) => (coefficient, core),
        _ => return Err(internal("a monomial without a coefficient")),
    };
    let first = index == 0 && constant.is_zero();
    let mut piece = String::new();
    push_separator(&mut piece, first, coefficient.is_negative());
    if !is_one(coefficient) && !is_minus_one(coefficient) {
        let magnitude = number_text(coefficient, context)?;
        piece.push_str(without_sign(&magnitude));
        piece.push('*');
    }
    write(text, &piece, context)?;
    stack.push(TermDisplayStep::Term(core.clone(), false));
    Ok(())
}

/// Appends the separator before a monomial: nothing or `-` for the first
/// monomial, ` + ` or ` - ` for the others.
fn push_separator(piece: &mut String, first: bool, negative: bool) {
    if first {
        if negative {
            piece.push('-');
        }
    } else if negative {
        piece.push_str(" - ");
    } else {
        piece.push_str(" + ");
    }
}

/// `text` without a leading `-`.
fn without_sign(text: &str) -> &str {
    match text.strip_prefix('-') {
        Some(rest) => rest,
        None => text,
    }
}

/// The prefix of a product: nothing for the coefficient 1, `-` for -1, and
/// the number and `*` otherwise.
fn coefficient_prefix(coefficient: &Rational, context: &Context) -> Result<String> {
    if is_one(coefficient) {
        return Ok(String::new());
    }
    if is_minus_one(coefficient) {
        return Ok(String::from("-"));
    }
    let mut prefix = number_text(coefficient, context)?;
    prefix.push('*');
    Ok(prefix)
}

/// The decimal text of a number, after checking its bits against
/// `max_integer_bits` of the receiving context, which bounds the work of
/// the conversion.
fn number_text(value: &Rational, context: &Context) -> Result<String> {
    context.check(LimitField::IntegerBits, rational_bits(value))?;
    Ok(value.to_string())
}

/// The text of an exponent with its `^`: `^k`, or `^(-k)` for a negative
/// exponent.
fn exponent_text(exponent: i64) -> String {
    let magnitude = exponent::magnitude(exponent).to_string();
    let mut text = String::from("^");
    if exponent < 0 {
        text.push_str("(-");
        text.push_str(&magnitude);
        text.push(')');
    } else {
        text.push_str(&magnitude);
    }
    text
}

/// Pushes `terms`, so that they are written in order, with `token` between
/// two of them. Between factors, a sum is in parentheses; between
/// arguments, nothing is.
fn push_joined(stack: &mut Vec<TermDisplayStep>, terms: &[Term], token: TermDisplayToken) {
    let factors = matches!(token, TermDisplayToken::Times);
    let mut index = terms.len();
    while index > 0 {
        index -= 1;
        let term = &terms[index];
        stack.push(TermDisplayStep::Term(term.clone(), factors && is_sum(term)));
        if index > 0 {
            stack.push(TermDisplayStep::Token(token));
        }
    }
}

/// Pushes the monomials of `sum`, so that they are written in order.
fn push_monomials(stack: &mut Vec<TermDisplayStep>, sum: &Term) {
    let mut index = sum.0.children.len();
    while index > 0 {
        index -= 1;
        stack.push(TermDisplayStep::Monomial(sum.clone(), index));
    }
}

/// Writes `piece`, after charging its bytes as output.
fn write(text: &mut String, piece: &str, context: &mut Context) -> Result<()> {
    if piece.is_empty() {
        return Ok(());
    }
    context.charge_output(piece.len() as u64)?;
    text.push_str(piece);
    Ok(())
}

/// Whether `term` is written without parentheses as the base of a power: a
/// constant, a symbol or a call.
fn is_atom(term: &Term) -> bool {
    matches!(
        term.0.shape,
        TermShape::Constant(_) | TermShape::Symbol(_) | TermShape::Call(_)
    )
}
