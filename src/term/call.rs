//! The call constructor: calls of the functions of the function registry.
//!
//! A call `f(args)` is built in one pass of fixed steps, each of which reads
//! its data from the record of `f` in the registry:
//!
//! 1. the name is checked as a symbol name and looked up in the registry, and
//!    the number of arguments is compared with the arity of the record, both
//!    failing with `Syntax`;
//! 2. the degree of a root, the argument of the role `Degree`, is checked by
//!    the class of its canonical form: 0, a negative integer, a rational that
//!    is not an integer, $\pi$ and $i$ fail with `OutsideDomain`, and a
//!    positive integer beyond `max_exponent` with `ResourceLimit`; any other
//!    degree builds the call, and no rule on the degree applies to it;
//! 3. a literal degree 1 gives the operand, and a literal degree 2 the call
//!    of `sqrt`, by the identities `rootn_one` and `sqrt_eq_rootn`;
//! 4. the operand fails with `OutsideDomain` where the undefined points of
//!    the record name it, a zero witness counting as 0;
//! 5. an operand that is a negative number, a product with a negative
//!    coefficient or a sum with a negative content is negated by the parity
//!    of the record: $f(u) = -f(-u)$, $f(-u)$ or $\pi - f(-u)$;
//! 6. the value tables: the point values at 0, 1, $-1$ and $i$, the quarter
//!    turns, the principal roots of rationals and the modulus, in this order;
//! 7. $\lvert \lvert u \rvert \rvert = \lvert u \rvert$, by the identity
//!    `abs_abs`.
//!
//! Every step continues in the same pass, so no step is repeated and the
//! constructor never calls itself. The tables match the shape of the
//! operand only: a number, $\pi$, $i$, or a product of a rational and the
//! single factor $\pi$ or $i$; a zero witness matches none of them. An
//! identity of the registry applies only when its entry is unconditional and
//! names the record. The templates of the registry, the point values, the
//! quarter turns and the parities, become terms by the exhaustive `match`es
//! of this module; it holds no table of functions of its own. The checks of
//! the name, the arguments, the degree and the shapes charge nothing; the
//! terms that a step builds charge as their constructors do.

use crate::number::{Integer, Rational};
use crate::registry::{
    self, FunctionFamily, FunctionId, FunctionIdentityClass, FunctionIdentityCondition,
    FunctionIdentityId, FunctionItems, FunctionParity, FunctionPointValue, FunctionQuarterValue,
    FunctionRecord, FunctionRole, FunctionUndefinedPoints,
};
use crate::{Context, Error, FaultKind, Result, Span};

use super::exponent;
use super::node::{
    self, CallHead, ConstantShape, NamedConstant, TermShape, internal, is_minus_one, is_one,
};
use super::product;
use super::root;
use super::sum;
use super::symbol;
use super::{CallClass, Term};

/// The canonical term of the call of the registered function `name` with
/// `arguments`, in their given order.
pub(super) fn call(name: &str, arguments: &[Term], context: &mut Context) -> Result<Term> {
    let id = function_of(name)?;
    let record = registry::record(id);
    if arguments.len() != record.arity {
        return Err(Error::new(
            FaultKind::Syntax,
            None,
            "the number of arguments is not the arity of the function",
        ));
    }
    check_value_arguments(arguments)?;
    match degree_position(&record) {
        Some(position) => match arguments.get(position) {
            Some(degree) => match literal_degree(id, degree, context)? {
                Some(value) => with_literal_degree(id, value, arguments, context),
                None => rules(id, arguments, None, context),
            },
            None => Err(internal("a degree position beyond the arguments")),
        },
        None => rules(id, arguments, implicit_degree(id), context),
    }
}

/// Rejects any condition argument to a registered call with `Fault(Syntax)`.
fn check_value_arguments(arguments: &[Term]) -> Result<()> {
    let mut index = 0;
    while index < arguments.len() {
        if node::is_condition(&arguments[index]) {
            return Err(node::syntax_class_error(
                "a condition cannot be an argument of a registered call",
            ));
        }
        index += 1;
    }
    Ok(())
}

/// The record of the function `name`: the name is checked as a symbol name,
/// with the span of its first character that the form does not allow, and
/// then looked up in the registry, with the span of the whole name.
fn function_of(name: &str) -> Result<FunctionId> {
    match symbol::invalid_span(name.as_bytes()) {
        Some(span) => Err(Error::new(
            FaultKind::Syntax,
            Some(span),
            "a function name is a letter or `_` followed by letters, digits and `_`",
        )),
        None => registry::resolve(name.as_bytes(), Span::new(0, name.len())),
    }
}

/// The position of the argument of the role `Degree` among the arguments
/// of `record`, if it has one.
pub(super) fn degree_position(record: &FunctionRecord) -> Option<usize> {
    let mut index = 0;
    while index < record.arity && index < record.roles.len() {
        let role = record.roles[index];
        if matches!(role, FunctionRole::Degree) {
            return Some(index);
        }
        index += 1;
    }
    None
}

/// The degree 2 of `sqrt`, which has no degree argument: the function that
/// the identity `sqrt_eq_rootn` writes for `rootn(u, 2)`.
pub(super) fn implicit_degree(id: FunctionId) -> Option<i64> {
    if id == FunctionId::Sqrt && applies(FunctionIdentityId::SqrtEqRootn, id) {
        Some(2)
    } else {
        None
    }
}

/// The literal degree of a call of `id`, read from its canonical form
/// `degree`: a positive integer, checked as an exponent against
/// `max_exponent` and the width of `i64`. The classes that the undefined
/// points of the record exclude, 0, a negative integer, a rational that is
/// not an integer, $\pi$ and $i$, fail with `OutsideDomain` before the
/// size is checked; any other degree is not literal and gives `None`.
fn literal_degree(id: FunctionId, degree: &Term, context: &Context) -> Result<Option<i64>> {
    let excluded = matches!(
        registry::items(id).undefined_points,
        FunctionUndefinedPoints::ExcludedDegrees
    );
    match &degree.0.shape {
        TermShape::Number(value) => {
            if value.is_integer() && value.is_positive() {
                let checked = exponent::integer_exponent(value.numerator(), None, context)?;
                Ok(Some(checked))
            } else if excluded {
                Err(outside_domain())
            } else {
                Ok(None)
            }
        }
        TermShape::Constant(_) => {
            if excluded {
                Err(outside_domain())
            } else {
                Ok(None)
            }
        }
        TermShape::Symbol(_)
        | TermShape::Call(_)
        | TermShape::Power(_)
        | TermShape::Product(_)
        | TermShape::Sum(_, _)
        | TermShape::Condition(_) => Ok(None),
    }
}

/// The rules of `rootn(u, n)` for a literal degree `degree`: the degree 1
/// gives the operand $u$, the degree 2 continues as $\sqrt{u}$, and any
/// other degree continues as it is.
fn with_literal_degree(
    id: FunctionId,
    degree: i64,
    arguments: &[Term],
    context: &mut Context,
) -> Result<Term> {
    if degree == 1 && applies(FunctionIdentityId::RootnOne, id) {
        return match arguments.first() {
            Some(operand) => Ok(operand.clone()),
            None => Err(internal("a root without its operand")),
        };
    }
    if degree == 2 && applies(FunctionIdentityId::SqrtEqRootn, id) {
        return match arguments.first() {
            Some(operand) => rules(
                FunctionId::Sqrt,
                std::slice::from_ref(operand),
                Some(2),
                context,
            ),
            None => Err(internal("a root without its operand")),
        };
    }
    rules(id, arguments, Some(degree), context)
}

/// Whether the entry `entry` of the identity list applies to calls of `id`:
/// it is unconditional, without a condition, and names the record of `id`.
pub(super) fn applies(entry: FunctionIdentityId, id: FunctionId) -> bool {
    let identity = registry::identity(entry);
    if !matches!(identity.class, FunctionIdentityClass::Unconditional) {
        return false;
    }
    if !matches!(identity.condition, FunctionIdentityCondition::NoCondition) {
        return false;
    }
    names_record(&identity.records, identity.count, id)
}

/// Whether the first `count` of `records` hold `id`.
fn names_record(records: &[FunctionId], count: usize, id: FunctionId) -> bool {
    let mut index = 0;
    while index < count && index < records.len() {
        if records[index] == id {
            return true;
        }
        index += 1;
    }
    false
}

/// Steps 4 to 7 for the call of `id` with `arguments`, whose literal degree,
/// if it has one, is `degree`: the domain, the parity, then the value tables
/// and the absolute value of an absolute value.
fn rules(
    id: FunctionId,
    arguments: &[Term],
    degree: Option<i64>,
    context: &mut Context,
) -> Result<Term> {
    let items = registry::items(id);
    let operand = match arguments.first() {
        Some(operand) => operand,
        None => return Err(internal("a call without its operand")),
    };
    check_domain(items.undefined_points, operand, context)?;
    if !is_negative(operand)? {
        return valued(id, &items, arguments, degree, context);
    }
    match items.parity {
        FunctionParity::Empty | FunctionParity::NoParity => {
            valued(id, &items, arguments, degree, context)
        }
        FunctionParity::Odd => {
            let inner = reflected(id, &items, arguments, degree, context)?;
            inner.negate(context)
        }
        FunctionParity::Even => reflected(id, &items, arguments, degree, context),
        FunctionParity::Reflection => {
            let inner = reflected(id, &items, arguments, degree, context)?;
            let negated = inner.negate(context)?;
            let pi = node::make_constant(NamedConstant::Pi, context)?;
            sum::sum(&[pi, negated], context)
        }
    }
}

/// $f(-u)$: the call of `id` on the negation of its operand, through the
/// value tables and the absolute value of an absolute value. The negation
/// is computed first and then written into a copy of the arguments.
fn reflected(
    id: FunctionId,
    items: &FunctionItems,
    arguments: &[Term],
    degree: Option<i64>,
    context: &mut Context,
) -> Result<Term> {
    let flipped = match arguments.first() {
        Some(operand) => operand.negate(context)?,
        None => return Err(internal("a call without its operand")),
    };
    let negated = with_operand(arguments, flipped)?;
    valued(id, items, &negated, degree, context)
}

/// A copy of `arguments` whose first argument is `operand`: the mutable
/// borrow of the first argument lasts for one assignment, in a `match`
/// whose arms both end the function.
fn with_operand(arguments: &[Term], operand: Term) -> Result<Vec<Term>> {
    let mut copy = arguments.to_vec();
    match copy.first_mut() {
        Some(first) => {
            *first = operand;
            Ok(copy)
        }
        None => Err(internal("a call without its operand")),
    }
}

/// Steps 6 and 7: the value of the call from the value tables, the
/// operand for the absolute value of an absolute value, and otherwise the
/// call node.
fn valued(
    id: FunctionId,
    items: &FunctionItems,
    arguments: &[Term],
    degree: Option<i64>,
    context: &mut Context,
) -> Result<Term> {
    let operand = match arguments.first() {
        Some(operand) => operand,
        None => return Err(internal("a call without its operand")),
    };
    if let Some(value) = table_value(items, operand, degree, context)? {
        return Ok(value);
    }
    if is_call_of(operand, id) && applies(FunctionIdentityId::AbsAbs, id) {
        return Ok(operand.clone());
    }
    call_node(id, arguments, context)
}

/// The call node of `id` with `arguments`, whose head is the name of the
/// record and the class `Registered`.
pub(super) fn call_node(id: FunctionId, arguments: &[Term], context: &mut Context) -> Result<Term> {
    let record = registry::record(id);
    let name = match record.name.get(..record.length) {
        Some(bytes) => match std::str::from_utf8(bytes) {
            Ok(name) => name,
            Err(_) => return Err(internal("a registered name that is not UTF-8")),
        },
        None => return Err(internal("a registered name beyond its capacity")),
    };
    let head = CallHead {
        name: Box::from(name),
        class: CallClass::Registered,
    };
    node::make(TermShape::Call(head), arguments.to_vec(), context)
}

/// Whether `term` is a registered call of the function `id`.
fn is_call_of(term: &Term, id: FunctionId) -> bool {
    match &term.0.shape {
        TermShape::Call(head) => {
            matches!(head.class, CallClass::Registered)
                && matches!(registry::lookup(head.name.as_bytes()), Some(found) if found == id)
        }
        TermShape::Number(_)
        | TermShape::Constant(_)
        | TermShape::Symbol(_)
        | TermShape::Power(_)
        | TermShape::Product(_)
        | TermShape::Sum(_, _)
        | TermShape::Condition(_) => false,
    }
}

// ---------------------------------------------------------------------------
// Step 4: the domain

/// The error of an argument outside the domain of its function.
fn outside_domain() -> Error {
    Error::new(
        FaultKind::OutsideDomain,
        None,
        "the argument is outside the domain of the function",
    )
}

/// Fails with `OutsideDomain` when `operand` is one of the undefined points
/// `points`: a zero witness counts as 0. The magnitude of a negative number
/// compared with 1 is that of `Integer::absolute`, which charges.
fn check_domain(
    points: FunctionUndefinedPoints,
    operand: &Term,
    context: &mut Context,
) -> Result<()> {
    match points {
        FunctionUndefinedPoints::Empty
        | FunctionUndefinedPoints::NoPoints
        | FunctionUndefinedPoints::ExcludedDegrees => Ok(()),
        FunctionUndefinedPoints::Zero => outside_if(is_zero_or_witness(operand)),
        FunctionUndefinedPoints::OddHalfPiMultiples => outside_if(is_odd_half_pi(operand)),
        FunctionUndefinedPoints::ImaginaryMultiples => outside_if(is_imaginary_multiple(operand)),
        FunctionUndefinedPoints::BeyondOneOrImaginary => {
            if is_imaginary_multiple(operand) {
                return Err(outside_domain());
            }
            outside_if(is_beyond_one(operand, context)?)
        }
    }
}

/// `OutsideDomain` when `outside` holds.
fn outside_if(outside: bool) -> Result<()> {
    if outside {
        Err(outside_domain())
    } else {
        Ok(())
    }
}

/// Whether `term` is the number 0 or a zero witness, a product with the
/// coefficient 0.
fn is_zero_or_witness(term: &Term) -> bool {
    match &term.0.shape {
        TermShape::Number(value) | TermShape::Product(value) => value.is_zero(),
        TermShape::Constant(_)
        | TermShape::Symbol(_)
        | TermShape::Call(_)
        | TermShape::Power(_)
        | TermShape::Sum(_, _)
        | TermShape::Condition(_) => false,
    }
}

/// The rational $q$ of `term` when it is $q \pi$ for `constant` $\pi$, or
/// $q i$ for $i$: the constant itself for $q = 1$, or a product of the
/// coefficient $q$ and the single factor `constant`.
fn multiple_of(term: &Term, constant: NamedConstant) -> Option<Rational> {
    match &term.0.shape {
        TermShape::Constant(ConstantShape::Named(found)) => {
            if *found == constant {
                Some(Rational::from(1))
            } else {
                None
            }
        }
        TermShape::Constant(
            ConstantShape::RealAlgebraic(_) | ConstantShape::ComplexAlgebraic(_),
        ) => None,
        TermShape::Product(coefficient) => {
            if term.0.children.len() == 1
                && matches!(node::constant_of(&term.0.children[0]), Some(found) if found == constant)
            {
                Some(coefficient.clone())
            } else {
                None
            }
        }
        TermShape::Number(_)
        | TermShape::Symbol(_)
        | TermShape::Call(_)
        | TermShape::Power(_)
        | TermShape::Sum(_, _)
        | TermShape::Condition(_) => None,
    }
}

/// Whether `term` is $q \pi$ with $2q$ an odd integer: its denominator is 2.
fn is_odd_half_pi(term: &Term) -> bool {
    match multiple_of(term, NamedConstant::Pi) {
        Some(q) => matches!(q.denominator().magnitude_u64(), Some(2)),
        None => false,
    }
}

/// Whether `term` is $c i$ with a rational $c \ne 0$.
fn is_imaginary_multiple(term: &Term) -> bool {
    match multiple_of(term, NamedConstant::ImaginaryUnit) {
        Some(c) => !c.is_zero(),
        None => false,
    }
}

/// Whether `term` is a rational $q$ with $\lvert q \rvert \gt 1$: its
/// numerator is larger in magnitude than its denominator.
fn is_beyond_one(term: &Term, context: &mut Context) -> Result<bool> {
    match &term.0.shape {
        TermShape::Number(value) => {
            if value.is_negative() {
                let magnitude = value.numerator().absolute(context)?;
                Ok(magnitude > *value.denominator())
            } else {
                Ok(*value.numerator() > *value.denominator())
            }
        }
        TermShape::Constant(_)
        | TermShape::Symbol(_)
        | TermShape::Call(_)
        | TermShape::Power(_)
        | TermShape::Product(_)
        | TermShape::Sum(_, _)
        | TermShape::Condition(_) => Ok(false),
    }
}

// ---------------------------------------------------------------------------
// Step 5: the shapes that parity negates

/// Whether `term` is a negative number, a product with a negative
/// coefficient or a sum whose content is negative; a zero witness has the
/// coefficient 0 and is none of them.
fn is_negative(term: &Term) -> Result<bool> {
    match &term.0.shape {
        TermShape::Number(value) | TermShape::Product(value) => Ok(value.is_negative()),
        TermShape::Sum(_, _) => sum::has_negative_content(term),
        TermShape::Constant(_)
        | TermShape::Symbol(_)
        | TermShape::Call(_)
        | TermShape::Power(_)
        | TermShape::Condition(_) => Ok(false),
    }
}

// ---------------------------------------------------------------------------
// Step 6: the value tables

/// The value of the call from the value tables of `items`, in their order:
/// the point values, then the family of the record, the quarter turns, the
/// principal roots of rationals or the modulus.
fn table_value(
    items: &FunctionItems,
    operand: &Term,
    degree: Option<i64>,
    context: &mut Context,
) -> Result<Option<Term>> {
    if let Some(value) = point_value(items, operand, degree, context)? {
        return Ok(Some(value));
    }
    match items.family {
        FunctionFamily::Empty | FunctionFamily::NoFamily => Ok(None),
        FunctionFamily::QuarterTurns => match quarter_index(operand) {
            Some(index) => match items.quarter_turns.get(index) {
                Some(entry) => quarter_term(*entry, context),
                None => Err(internal("a quarter turn beyond the table")),
            },
            None => Ok(None),
        },
        FunctionFamily::PrincipalRoots => match (&operand.0.shape, degree) {
            (TermShape::Number(value), Some(degree)) => {
                root::principal_root(value, operand, degree, context)
            }
            _ => Ok(None),
        },
        FunctionFamily::Modulus => modulus(operand, context),
    }
}

/// The point value of `items` at `operand`, if the record has one there.
fn point_value(
    items: &FunctionItems,
    operand: &Term,
    degree: Option<i64>,
    context: &mut Context,
) -> Result<Option<Term>> {
    match point_slot(items, operand) {
        Some(slot) => point_term(slot, operand, degree, context),
        None => Ok(None),
    }
}

/// The point-value slot of `items` for `operand`: `at_zero`, `at_one` and
/// `at_minus_one` for the numbers 0, 1 and $-1$, and `at_unit` for $i$.
///
/// Two slots give no value that another step would not give: the records
/// with a value at $-1$, `asin`, `acos` and `atan`, have a parity, which
/// negates $-1$ before this step, so their value comes from `at_one`; and
/// the one value at $i$, $\lvert i \rvert = 1$, is also the modulus
/// $\lvert 1 \cdot i \rvert$. Both are read as the records hold them.
fn point_slot(items: &FunctionItems, operand: &Term) -> Option<FunctionPointValue> {
    match &operand.0.shape {
        TermShape::Number(value) => {
            if value.is_zero() {
                Some(items.at_zero)
            } else if is_one(value) {
                Some(items.at_one)
            } else if is_minus_one(value) {
                Some(items.at_minus_one)
            } else {
                None
            }
        }
        TermShape::Constant(ConstantShape::Named(constant)) => {
            if *constant == NamedConstant::ImaginaryUnit {
                Some(items.at_unit)
            } else {
                None
            }
        }
        TermShape::Constant(
            ConstantShape::RealAlgebraic(_) | ConstantShape::ComplexAlgebraic(_),
        ) => None,
        TermShape::Symbol(_)
        | TermShape::Call(_)
        | TermShape::Power(_)
        | TermShape::Product(_)
        | TermShape::Sum(_, _)
        | TermShape::Condition(_) => None,
    }
}

/// The term of the point value `slot` at `operand`: the integers 0 and 1,
/// the operand itself, which a root of a literal degree `degree` returns at
/// its fixed points, and the multiples $q \pi$ of the inverse trigonometric
/// functions, of which $0 \pi$ is the number 0 and $1 \pi$ the constant
/// $\pi$. `None` for no value, and for the operand of a root whose degree is
/// not literal.
pub(super) fn point_term(
    slot: FunctionPointValue,
    operand: &Term,
    degree: Option<i64>,
    context: &mut Context,
) -> Result<Option<Term>> {
    match slot {
        FunctionPointValue::Empty | FunctionPointValue::NoValue => Ok(None),
        FunctionPointValue::Zero | FunctionPointValue::ZeroPi => integer(0, context),
        FunctionPointValue::One => integer(1, context),
        FunctionPointValue::Argument => match degree {
            Some(_) => Ok(Some(operand.clone())),
            None => Ok(None),
        },
        FunctionPointValue::Pi => Ok(Some(node::make_constant(NamedConstant::Pi, context)?)),
        FunctionPointValue::HalfPi => pi_multiple(1, 2, context),
        FunctionPointValue::MinusHalfPi => pi_multiple(-1, 2, context),
        FunctionPointValue::QuarterPi => pi_multiple(1, 4, context),
        FunctionPointValue::MinusQuarterPi => pi_multiple(-1, 4, context),
    }
}

/// The number `value`.
fn integer(value: i64, context: &mut Context) -> Result<Option<Term>> {
    Ok(Some(node::number(Rational::from(value), context)?))
}

/// The product $\frac{n}{d} \pi$.
fn pi_multiple(numerator: i64, denominator: i64, context: &mut Context) -> Result<Option<Term>> {
    let coefficient = Rational::new(
        Integer::from(numerator),
        Integer::from(denominator),
        context,
    )?;
    Ok(Some(times_pi(coefficient, context)?))
}

/// The product $q \pi$ of the rational `coefficient` $= q$, built by the
/// product constructor, which checks the exponent 1 of $\pi$ against
/// `max_exponent` as it does for every product.
fn times_pi(coefficient: Rational, context: &mut Context) -> Result<Term> {
    let pi = node::make_constant(NamedConstant::Pi, context)?;
    product::product(coefficient, &[pi], context)
}

/// The quarter turn $k = 2q \bmod 4$ of an operand $q \pi$ with an integer
/// $2q$, read from the low bits of the numerator of $q$ without a charge;
/// `None` for any other operand, the number 0 included, whose value is a
/// point value.
fn quarter_index(operand: &Term) -> Option<usize> {
    let q = multiple_of(operand, NamedConstant::Pi)?;
    let residue = crate::number::residue_remainder(q.numerator(), &Integer::from(4_i64));
    let low = residue.magnitude_u64()?;
    match q.denominator().magnitude_u64() {
        // 2q mod 4 = 2 (n mod 2) for an integer q = n.
        Some(1) => match low {
            0 | 2 => Some(0),
            _ => Some(2),
        },
        // 2q = n, odd, for q = n / 2.
        Some(2) => match low {
            1 => Some(1),
            3 => Some(3),
            _ => None,
        },
        _ => None,
    }
}

/// The term of the quarter-turn value `entry`: the integers 0, 1 and $-1$.
/// An argument outside the domain was rejected in step 4.
pub(super) fn quarter_term(
    entry: FunctionQuarterValue,
    context: &mut Context,
) -> Result<Option<Term>> {
    match entry {
        FunctionQuarterValue::Empty | FunctionQuarterValue::NoQuarterTurns => Ok(None),
        FunctionQuarterValue::Zero => integer(0, context),
        FunctionQuarterValue::One => integer(1, context),
        FunctionQuarterValue::MinusOne => integer(-1, context),
        FunctionQuarterValue::Undefined => Err(internal(
            "a quarter turn outside the domain passed the domain check",
        )),
    }
}

/// The modulus of an exact constant: $\lvert q \rvert$ for a number,
/// $\lvert c \rvert \pi$ for $c \pi$ and $\lvert c \rvert$ for $c i$;
/// `None` for any other operand. Only `abs` has this family, and its parity
/// negates a negative $q$ or $c$ before this step, so the branches of a
/// negative $q$ or $c$ are not reached from the constructor; they keep the
/// modulus whole.
fn modulus(operand: &Term, context: &mut Context) -> Result<Option<Term>> {
    if let TermShape::Number(value) = &operand.0.shape {
        if value.is_negative() {
            return Ok(Some(node::number(value.negate(context)?, context)?));
        }
        return Ok(Some(operand.clone()));
    }
    if let Some(c) = multiple_of(operand, NamedConstant::Pi) {
        if c.is_negative() {
            return Ok(Some(times_pi(c.negate(context)?, context)?));
        }
        return Ok(Some(operand.clone()));
    }
    match multiple_of(operand, NamedConstant::ImaginaryUnit) {
        Some(c) => {
            if c.is_negative() {
                Ok(Some(node::number(c.negate(context)?, context)?))
            } else {
                Ok(Some(node::number(c, context)?))
            }
        }
        None => Ok(None),
    }
}
