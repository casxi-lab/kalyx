//! The expansion of a term into a polynomial of $\mathbb{Q}[x_1, \ldots, x_n]$.
//!
//! The expansion walks the term with an explicit stack on the heap: each
//! node is entered before its children, which follow in their stored order,
//! and its polynomial is formed after theirs.

use crate::coefficient::Rationals;
use crate::term::{Term, TermKind};
use crate::{Context, Error, FaultKind, LimitField, Result};

use super::arithmetic;
use super::ring;
use super::terms::internal;
use super::{MultivariatePolynomial, MultivariateRing};

/// The work units charged for each occurrence of a node when entered, before
/// its children.
const NODE_CHARGE: u64 = 1;

/// A frame of the expansion stack.
enum MultivariateFrame {
    /// A term to visit.
    Enter(Term),
    /// A power waiting for the polynomial of its base.
    Raise(i64),
    /// A product waiting for the polynomial of the factor at `index`;
    /// `total` is the product of its coefficient and the factors before it.
    Factor {
        product: Term,
        index: usize,
        total: MultivariatePolynomial<Rationals>,
    },
    /// A sum waiting for the polynomial of the core of the monomial at
    /// `index`; `total` is the sum of its constant and the monomials before it.
    Monomial {
        sum: Term,
        index: usize,
        total: MultivariatePolynomial<Rationals>,
    },
}

/// The explicit stack and result register of an expansion.
struct MultivariateExpansion {
    stack: Vec<MultivariateFrame>,
    result: Option<MultivariatePolynomial<Rationals>>,
}

/// Expands `term` into a polynomial of `ring`. Checks `term.depth()` against
/// `max_depth` first before any charge, then walks the term top-down.
pub(super) fn expand(
    ring: &MultivariateRing<Rationals>,
    term: &Term,
    context: &mut Context,
) -> Result<MultivariatePolynomial<Rationals>> {
    context.check(LimitField::Depth, term.depth())?;
    visit(ring, term, context)
}

/// Runs the explicit-stack traversal loop.
fn visit(
    ring: &MultivariateRing<Rationals>,
    root: &Term,
    context: &mut Context,
) -> Result<MultivariatePolynomial<Rationals>> {
    let mut expansion = MultivariateExpansion {
        stack: vec![MultivariateFrame::Enter(root.clone())],
        result: None,
    };
    while let Some(frame) = expansion.stack.pop() {
        step(ring, frame, &mut expansion, context)?;
    }
    finish(expansion.result)
}

/// Extracts the finished polynomial from the register once the stack is empty.
fn finish(
    result: Option<MultivariatePolynomial<Rationals>>,
) -> Result<MultivariatePolynomial<Rationals>> {
    match result {
        Some(polynomial) => Ok(polynomial),
        None => Err(internal("a multivariate expansion without a result")),
    }
}

/// Processes one frame popped from the stack.
fn step(
    ring: &MultivariateRing<Rationals>,
    frame: MultivariateFrame,
    expansion: &mut MultivariateExpansion,
    context: &mut Context,
) -> Result<()> {
    match frame {
        MultivariateFrame::Enter(term) => enter(ring, &term, expansion, context),
        MultivariateFrame::Raise(exponent) => raise(ring, exponent, expansion, context),
        MultivariateFrame::Factor {
            product,
            index,
            total,
        } => next_factor(ring, product, (index, total), expansion, context),
        MultivariateFrame::Monomial { sum, index, total } => {
            next_monomial(ring, sum, (index, total), expansion, context)
        }
    }
}

/// Enters `term`: charges one unit, then delivers a leaf or opens a compound
/// frame and pushes its first child.
fn enter(
    ring: &MultivariateRing<Rationals>,
    term: &Term,
    expansion: &mut MultivariateExpansion,
    context: &mut Context,
) -> Result<()> {
    context.charge(NODE_CHARGE)?;
    match term.kind() {
        TermKind::Number => number(ring, term, expansion, context),
        TermKind::Symbol => symbol(ring, term, expansion, context),
        TermKind::Power => open_power(term, expansion),
        TermKind::Product => open_product(ring, term, expansion, context),
        TermKind::Sum => open_sum(ring, term, expansion, context),
        TermKind::Call => Err(Error::new(
            FaultKind::NotPolynomial,
            None,
            "a function call is not a polynomial",
        )),
        TermKind::Constant => Err(Error::new(
            FaultKind::NotPolynomial,
            None,
            "a constant is not a polynomial over the rationals",
        )),
        TermKind::Condition => Err(Error::new(
            FaultKind::NotPolynomial,
            None,
            "a condition is not a polynomial",
        )),
    }
}

/// Delivers the constant polynomial of a numeric term.
fn number(
    ring: &MultivariateRing<Rationals>,
    term: &Term,
    expansion: &mut MultivariateExpansion,
    context: &mut Context,
) -> Result<()> {
    let constant = match term.as_number() {
        Some(value) => ring.constant(value, context)?,
        None => return Err(internal("a number without a value")),
    };
    deliver(expansion, constant)
}

/// Looks up a symbol in `ring.variables()` and delivers its generator, or
/// fails with `Fault(UnknownSymbol)`.
fn symbol(
    ring: &MultivariateRing<Rationals>,
    term: &Term,
    expansion: &mut MultivariateExpansion,
    context: &mut Context,
) -> Result<()> {
    let name = match term.as_symbol() {
        Some(name) => name,
        None => return Err(internal("a symbol without a name")),
    };
    let index = ring::lookup_variable(&ring.variables, name, context)?;
    let generator = ring.generator(index, context)?;
    deliver(expansion, generator)
}

/// Opens a power: pushes `Raise(exponent)` and then `Enter(base)`.
fn open_power(term: &Term, expansion: &mut MultivariateExpansion) -> Result<()> {
    let (base, exponent) = match term.as_power() {
        Some(power) => power,
        None => return Err(internal("a power without a base")),
    };
    expansion.stack.push(MultivariateFrame::Raise(exponent));
    expansion.stack.push(MultivariateFrame::Enter(base.clone()));
    Ok(())
}

/// Raises the expanded base polynomial to `exponent`, rejecting negative
/// exponents with `Fault(NotPolynomial)`.
fn raise(
    ring: &MultivariateRing<Rationals>,
    exponent: i64,
    expansion: &mut MultivariateExpansion,
    context: &mut Context,
) -> Result<()> {
    let base = take(expansion)?;
    if exponent < 0 {
        return Err(Error::new(
            FaultKind::NotPolynomial,
            None,
            "a negative power is not a polynomial",
        ));
    }
    let power = ring.power(&base, exponent as u64, context)?;
    deliver(expansion, power)
}

/// Opens a product: builds the constant of its coefficient and pushes the
/// first factor.
fn open_product(
    ring: &MultivariateRing<Rationals>,
    term: &Term,
    expansion: &mut MultivariateExpansion,
    context: &mut Context,
) -> Result<()> {
    let (coefficient, factors) = match term.as_product() {
        Some(product) => product,
        None => return Err(internal("a product without factors")),
    };
    let first = match factors.first() {
        Some(factor) => factor.clone(),
        None => return Err(internal("a product without factors")),
    };
    let total = ring.constant(coefficient, context)?;
    expansion.stack.push(MultivariateFrame::Factor {
        product: term.clone(),
        index: 0,
        total,
    });
    expansion.stack.push(MultivariateFrame::Enter(first));
    Ok(())
}

/// Multiplies the product total by the finished factor at `index` and pushes
/// the next factor or delivers the total.
fn next_factor(
    ring: &MultivariateRing<Rationals>,
    product: Term,
    progress: (usize, MultivariatePolynomial<Rationals>),
    expansion: &mut MultivariateExpansion,
    context: &mut Context,
) -> Result<()> {
    let (index, total) = progress;
    let factor = take(expansion)?;
    let total = ring.multiply(&total, &factor, context)?;
    let next = index + 1;
    let following = match product.as_product() {
        Some((_, factors)) => term_at(factors, next),
        None => return Err(internal("a product without factors")),
    };
    match following {
        Some(factor) => {
            expansion.stack.push(MultivariateFrame::Factor {
                product,
                index: next,
                total,
            });
            expansion.stack.push(MultivariateFrame::Enter(factor));
            Ok(())
        }
        None => deliver(expansion, total),
    }
}

/// Opens a sum: builds the constant of its constant term and pushes the first
/// monomial core.
fn open_sum(
    ring: &MultivariateRing<Rationals>,
    term: &Term,
    expansion: &mut MultivariateExpansion,
    context: &mut Context,
) -> Result<()> {
    let (constant, _, cores) = match term.as_sum() {
        Some(sum) => sum,
        None => return Err(internal("a sum without monomials")),
    };
    let first = match cores.first() {
        Some(core) => core.clone(),
        None => return Err(internal("a sum without monomials")),
    };
    let total = ring.constant(constant, context)?;
    expansion.stack.push(MultivariateFrame::Monomial {
        sum: term.clone(),
        index: 0,
        total,
    });
    expansion.stack.push(MultivariateFrame::Enter(first));
    Ok(())
}

/// Adds the scaled monomial at `index` to `total` and pushes the next core or
/// delivers the total.
fn next_monomial(
    ring: &MultivariateRing<Rationals>,
    sum: Term,
    progress: (usize, MultivariatePolynomial<Rationals>),
    expansion: &mut MultivariateExpansion,
    context: &mut Context,
) -> Result<()> {
    let (index, total) = progress;
    let core = take(expansion)?;
    let next = index + 1;
    let (scale, following) = match sum.as_sum() {
        Some((_, coefficients, cores)) => match coefficients.get(index) {
            Some(coefficient) => (ring.constant(coefficient, context)?, term_at(cores, next)),
            None => return Err(internal("a monomial without a coefficient")),
        },
        None => return Err(internal("a sum without monomials")),
    };
    let monomial = ring.multiply(&scale, &core, context)?;
    let total = arithmetic::accumulate(ring, total, monomial, context)?;
    match following {
        Some(core) => {
            expansion.stack.push(MultivariateFrame::Monomial {
                sum,
                index: next,
                total,
            });
            expansion.stack.push(MultivariateFrame::Enter(core));
            Ok(())
        }
        None => deliver(expansion, total),
    }
}

/// An owned copy of `terms[index]`, or `None` past the end.
fn term_at(terms: &[Term], index: usize) -> Option<Term> {
    if index < terms.len() {
        Some(terms[index].clone())
    } else {
        None
    }
}

/// Places a finished subterm polynomial in the result register.
fn deliver(
    expansion: &mut MultivariateExpansion,
    polynomial: MultivariatePolynomial<Rationals>,
) -> Result<()> {
    match expansion.result.replace(polynomial) {
        None => Ok(()),
        Some(_) => Err(internal("an expansion result that no frame took")),
    }
}

/// Takes the finished subterm polynomial from the result register.
fn take(expansion: &mut MultivariateExpansion) -> Result<MultivariatePolynomial<Rationals>> {
    match expansion.result.take() {
        Some(polynomial) => Ok(polynomial),
        None => Err(internal("a frame without the result of its child")),
    }
}
