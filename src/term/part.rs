//! The parts of a term: what a node holds itself, apart from its child nodes,
//! and the way back from the parts to the canonical term.
//!
//! [`TermPart::split`] reads the own data of a node and its children;
//! [`TermPart::join`] gives the parts to the constructor that builds nodes of
//! this shape. A canonical term joins to itself. Parts that no canonical term
//! has join to another term or fail as the constructor does, so a caller that
//! compares the result with the parts knows whether they were canonical.
//!
//! The variable and the order of a `derivative` and the names of a
//! `substitute` are nodes of the library, but no other node can stand in their
//! place, so they belong to the own data here: a part of such a call is
//! several nodes, which [`TermPart::cost`] and [`TermPart::levels`] count.

use crate::context::{Storage, StorageCost};
use crate::number::Rational;
use crate::real_roots::{ComplexAlgebraic, RealAlgebraic, RootIdentity};
use crate::{Context, Result};

use super::algebraic;
use super::call;
use super::condition;
use super::exponent;
use super::formal;
use super::node::{self, AlgebraicId, ConstantShape, NamedConstant, TermShape, internal};
use super::power;
use super::product;
use super::sum;
use super::{CallClass, CondShape, Term};

/// The bytes of a coefficient 0 of an algebraic constant: those of the
/// rational 0 and 4 for its operator.
const ZERO_COEFFICIENT_BYTES: u64 = 8;

/// The own data of a node, without its child nodes.
#[derive(Clone, Debug)]
pub(crate) enum TermPart {
    /// A number.
    Number(Rational),
    /// $\pi$ or $i$.
    Named(NamedConstant),
    /// A real algebraic constant, by the index among the real roots.
    RealRoot(RootIdentity),
    /// A complex algebraic constant, by the index among all roots.
    ComplexRoot(RootIdentity),
    /// A symbol, by its name.
    Symbol(String),
    /// A call of a registered function with this name and number of arguments.
    Call(String, usize),
    /// A `piecewise`: the condition, then the values where it holds and where
    /// it does not.
    Piecewise,
    /// A `derivative` in this variable of this order, at least 1; the child is
    /// the function.
    Derivative(String, u64),
    /// A `substitute` for these names, in ascending order; the children are the
    /// target and then the value of each name.
    Substitute(Vec<String>),
    /// A power with this exponent; the child is the base.
    Power(i64),
    /// A product with this coefficient and number of factors.
    Product(Rational, usize),
    /// A sum with this constant and the coefficient of each core.
    Sum(Rational, Vec<Rational>),
    /// A condition of this shape with this number of operands.
    Condition(CondShape, usize),
}

impl TermPart {
    /// The own data of `term` and its children in the order of
    /// [`TermPart`]; charges nothing.
    ///
    /// # Errors
    ///
    /// `Fault(Internal)` for a formal call that no constructor builds.
    pub(crate) fn split(term: &Term) -> Result<(Self, Vec<Term>)> {
        let children = &term.0.children;
        let part = match &term.0.shape {
            TermShape::Number(value) => Self::Number(value.clone()),
            TermShape::Constant(constant) => constant_part(constant),
            TermShape::Symbol(name) => Self::Symbol(String::from(&**name)),
            TermShape::Call(head) => {
                return match head.class {
                    CallClass::Registered => Ok((
                        Self::Call(String::from(&*head.name), children.len()),
                        children.clone(),
                    )),
                    CallClass::Formal => split_formal(term),
                };
            }
            TermShape::Power(exponent) => Self::Power(*exponent),
            TermShape::Product(coefficient) => Self::Product(coefficient.clone(), children.len()),
            TermShape::Sum(constant, coefficients) => {
                Self::Sum(constant.clone(), coefficients.clone())
            }
            TermShape::Condition(shape) => Self::Condition(shape.clone(), children.len()),
        };
        Ok((part, children.clone()))
    }

    /// The number of child nodes.
    pub(crate) fn children(&self) -> usize {
        match self {
            Self::Call(_, arguments) => *arguments,
            Self::Piecewise => 3,
            Self::Derivative(_, _) | Self::Power(_) => 1,
            Self::Substitute(names) => names.len().saturating_add(1),
            Self::Product(_, factors) => *factors,
            Self::Sum(_, coefficients) => coefficients.len(),
            Self::Condition(shape, operands) => condition_operands(shape, *operands),
            _ => 0,
        }
    }

    /// The levels of nodes that the part takes: 2 for a `derivative` and a
    /// `substitute`, whose names and order are nodes below the call, and 1
    /// otherwise.
    pub(crate) const fn levels(&self) -> u64 {
        match self {
            Self::Derivative(_, _) | Self::Substitute(_) => 2,
            _ => 1,
        }
    }

    /// What the part adds to the storage cost of a term besides its children:
    /// the formulas of the nodes, saturating at `u64::MAX`.
    pub(crate) fn cost(&self) -> Storage {
        match self {
            Self::Number(value) => value.storage(),
            Self::Named(constant) => Storage::new(1, constant.name().len() as u64),
            Self::RealRoot(root) => Storage::new(1, root_bytes(4, root)),
            Self::ComplexRoot(root) => Storage::new(1, root_bytes(5, root)),
            Self::Symbol(name) => Storage::new(1, name.len() as u64),
            Self::Call(name, arguments) => own_cost(node::call_bytes(name, *arguments)),
            Self::Piecewise => own_cost(node::call_bytes("piecewise", 3)),
            Self::Derivative(variable, order) => own_cost(node::call_bytes("derivative", 3))
                .saturating_add(Storage::new(1, variable.len() as u64))
                .saturating_add(Storage::new(1, exponent::rendered_unsigned_bytes(*order))),
            Self::Substitute(names) => {
                let arguments = names.len().saturating_mul(2).saturating_add(1);
                own_cost(node::call_bytes("substitute", arguments))
                    .saturating_add(names_cost(names))
            }
            Self::Power(exponent) => {
                Storage::new(1, exponent::rendered_bytes(*exponent).saturating_add(4))
            }
            Self::Product(coefficient, factors) => {
                own_cost(node::product_bytes(coefficient, *factors))
            }
            Self::Sum(constant, coefficients) => own_cost(node::sum_bytes(constant, coefficients)),
            Self::Condition(shape, operands) => own_cost(node::condition_bytes(shape, *operands)),
        }
    }

    /// The term that the constructor of this shape builds from the part and
    /// `children`, or `None` for an algebraic constant whose polynomial is
    /// reducible or has no root of its index.
    ///
    /// # Errors
    ///
    /// The errors of the constructor, and `Fault(Internal)` for a wrong number
    /// of children.
    pub(crate) fn join(&self, children: &[Term], context: &mut Context) -> Result<Option<Term>> {
        if children.len() != self.children() {
            return Err(internal("a part with the wrong number of children"));
        }
        let term = match self {
            Self::Number(value) => node::number(value.clone(), context)?,
            Self::Named(constant) => node::make_constant(*constant, context)?,
            Self::RealRoot(root) => match RealAlgebraic::from_identity(root, context)? {
                Some(number) => algebraic::from_real_algebraic(&number, context)?,
                None => return Ok(None),
            },
            Self::ComplexRoot(root) => match ComplexAlgebraic::from_identity(root, context)? {
                Some(number) => algebraic::from_complex_algebraic(&number, context)?,
                None => return Ok(None),
            },
            Self::Symbol(name) => Term::symbol(name, context)?,
            Self::Call(name, _) => call::call(name, children, context)?,
            Self::Piecewise => {
                formal::piecewise(&children[0], &children[1], &children[2], context)?
            }
            Self::Derivative(variable, order) => {
                derivative(&children[0], variable, *order, context)?
            }
            Self::Substitute(names) => {
                formal::substitute(&children[0], &bindings(names, children), context)?
            }
            Self::Power(exponent) => power::power(&children[0], *exponent, context)?,
            Self::Product(coefficient, _) => {
                product::product(coefficient.clone(), children, context)?
            }
            Self::Sum(constant, coefficients) => {
                let summands = summands(constant, coefficients, children, context)?;
                sum::sum(&summands, context)?
            }
            Self::Condition(shape, _) => condition(shape, children, context)?,
        };
        Ok(Some(term))
    }
}

/// The own data of a constant.
fn constant_part(constant: &ConstantShape) -> TermPart {
    match constant {
        ConstantShape::Named(named) => TermPart::Named(*named),
        ConstantShape::RealAlgebraic(id) => TermPart::RealRoot(sparse_identity(id)),
        ConstantShape::ComplexAlgebraic(id) => TermPart::ComplexRoot(sparse_identity(id)),
    }
}

/// The identity of an algebraic constant, which holds all coefficients of its
/// minimal polynomial, those that are 0 included.
fn sparse_identity(id: &AlgebraicId) -> RootIdentity {
    let mut degrees = Vec::new();
    let mut coefficients = Vec::new();
    let mut degree = 0;
    while degree < id.coefficients.len() {
        let coefficient = &id.coefficients[degree];
        if !coefficient.is_zero() {
            degrees.push(degree as u64);
            coefficients.push(coefficient.clone());
        }
        degree += 1;
    }
    RootIdentity {
        degrees,
        coefficients,
        index: id.index,
    }
}

/// The own data and the children of a formal call.
fn split_formal(term: &Term) -> Result<(TermPart, Vec<Term>)> {
    if let Some((function, variable, order)) = formal::as_derivative(term) {
        let order = match order.as_number() {
            Some(order) => order.numerator().magnitude_u64(),
            None => None,
        };
        return match order {
            Some(order) => Ok((
                TermPart::Derivative(String::from(variable), order),
                vec![function.clone()],
            )),
            None => Err(internal("a derivative whose order is not an exponent")),
        };
    }
    if let Some(target) = formal::as_substitute_target(term) {
        let mut children = vec![target.clone()];
        let names = split_bindings(term, &mut children);
        return Ok((TermPart::Substitute(names), children));
    }
    if term.0.children.len() == 3 {
        return Ok((TermPart::Piecewise, term.0.children.clone()));
    }
    Err(internal("a formal call of an unknown form"))
}

/// The names of the bindings of `term`, after pushing the bound values onto
/// `values`.
fn split_bindings(term: &Term, values: &mut Vec<Term>) -> Vec<String> {
    let mut names = Vec::new();
    while let Some((name, value)) = formal::substitute_binding(term, names.len()) {
        names.push(String::from(name));
        values.push(value.clone());
    }
    names
}

/// One node of `bytes`, `None` for an amount beyond `u64::MAX`.
fn own_cost(bytes: Option<u64>) -> Storage {
    match bytes {
        Some(bytes) => Storage::new(1, bytes),
        None => Storage::new(1, u64::MAX),
    }
}

/// The cost of one symbol node per name.
fn names_cost(names: &[String]) -> Storage {
    let mut cost = Storage::ZERO;
    let mut index = 0;
    while index < names.len() {
        cost = cost.saturating_add(Storage::new(1, names[index].len() as u64));
        index += 1;
    }
    cost
}

/// The bytes of an algebraic constant with the head of `head` bytes, by the
/// formula of [`node::algebraic_bytes`] without the list of all coefficients:
/// each costs its own bytes and 4 for its operator, and one that is 0 costs
/// [`ZERO_COEFFICIENT_BYTES`].
fn root_bytes(head: u64, root: &RootIdentity) -> u64 {
    let all = root.degree().saturating_add(1);
    let zeros = all.saturating_sub(root.coefficients.len() as u64);
    let mut bytes = zeros
        .saturating_mul(ZERO_COEFFICIENT_BYTES)
        .saturating_add(exponent::rendered_unsigned_bytes(root.index))
        .saturating_add(head);
    let mut index = 0;
    while index < root.coefficients.len() {
        bytes = bytes
            .saturating_add(root.coefficients[index].storage().bytes)
            .saturating_add(4);
        index += 1;
    }
    bytes
}

/// The `derivative` of `function` with the order as a number node.
fn derivative(function: &Term, variable: &str, order: u64, context: &mut Context) -> Result<Term> {
    exponent::check_unsigned(order, context)?;
    let order = node::number(Rational::from(order as i64), context)?;
    formal::derivative(function, variable, &order, context)
}

/// The bindings of `names` to the children after the first; there is one more
/// child than there are names.
fn bindings<'a>(names: &'a [String], children: &[Term]) -> Vec<(&'a str, Term)> {
    let mut bindings = Vec::with_capacity(names.len());
    let mut index = 0;
    while index < names.len() {
        bindings.push((names[index].as_str(), children[index + 1].clone()));
        index += 1;
    }
    bindings
}

/// The constant and the monomials of a sum as summands, one unit each; there
/// is one coefficient per core.
fn summands(
    constant: &Rational,
    coefficients: &[Rational],
    cores: &[Term],
    context: &mut Context,
) -> Result<Vec<Term>> {
    let mut summands = Vec::with_capacity(cores.len().saturating_add(1));
    let mut index = 0;
    while index < cores.len() {
        context.charge(1)?;
        summands.push(product::product(
            coefficients[index].clone(),
            &cores[index..=index],
            context,
        )?);
        index += 1;
    }
    summands.push(node::number(constant.clone(), context)?);
    Ok(summands)
}

/// The number of operands of a condition: `declared` for `and` and `or`, and
/// fixed for every other shape.
const fn condition_operands(shape: &CondShape, declared: usize) -> usize {
    match shape {
        CondShape::Truth(_) => 0,
        CondShape::Comparison(_) => 2,
        CondShape::Predicate(_) | CondShape::Defined | CondShape::Not => 1,
        CondShape::And | CondShape::Or => declared,
    }
}

/// The condition of `shape` over `operands`, whose number fits the shape.
fn condition(shape: &CondShape, operands: &[Term], context: &mut Context) -> Result<Term> {
    match shape {
        CondShape::Truth(value) => condition::truth(*value, context),
        CondShape::Comparison(relation) => {
            condition::comparison(*relation, &operands[0], &operands[1], context)
        }
        CondShape::Predicate(property) => condition::property(property, &operands[0], context),
        CondShape::Defined => condition::defined(&operands[0], context),
        CondShape::Not => condition::not(&operands[0], context),
        CondShape::And => condition::and(operands, context),
        CondShape::Or => condition::or(operands, context),
    }
}
