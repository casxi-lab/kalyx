//! Canonical integer powers.
//!
//! The exponent is checked against `max_exponent` before anything else. A
//! numeric base is evaluated strictly with the exact power of the number:
//! $0^0 = 1$, and a negative power of zero fails with `DivisionByZero`. For
//! any other base, the exponent 1 returns the base and the exponent 0 gives
//! one, or the witness of the open poles that would be lost. An integer power
//! distributes over a product, $(c \prod f)^k = c^k \prod f^k$. A sum
//! $s = c \cdot p$, with its content $c$ and its primitive part $p$, gives
//! $s^k = c^k p^k$ with $c^k$ computed strictly, so
//! $(2x + 2y)^2 = 4 (x + y)^2$ and $(1 - x)^{-1} = -(x - 1)^{-1}$; a power of
//! a sum is not expanded. A power of a power $(b^j)^k$ becomes $b^{jk}$ only
//! when $jk \lt 0$, when $j, k \ge 0$, or when $j = 0$; every integer power
//! of a one, $(b^{-1})^0$ or $p^0$, is therefore the one itself. A constant is
//! a base like a symbol, except that a power of $i$ reduces by its exponent
//! modulo 4 to 1, $i$, $-1$ or $(-1) \cdot i$, and that a constant is never
//! a base of $N$, so $c^0 = 1$. A power $k \ge n$ of a root of a literal
//! degree $n$, `sqrt(u)` or `rootn(u, n)`, reduces as the products do,
//! $(\sqrt[n]{u})^k = u^{\lfloor k/n \rfloor} (\sqrt[n]{u})^{k \bmod n}$, so
//! $\mathrm{rootn}(x, 3)^6 = x^2$; a negative power of a root stays.

use crate::number::Rational;
use crate::{Context, Result};

use super::Term;
use super::exponent;
use super::node::{self, TermShape, first_child, is_one};
use super::product;
use super::root;
use super::sum;
use super::witness;

/// The canonical power `base^exponent`.
pub(super) fn power(base: &Term, exponent: i64, context: &mut Context) -> Result<Term> {
    exponent::check(exponent, context)?;
    context.charge(1)?;
    match &base.0.shape {
        TermShape::Number(value) => {
            let value = value.power(exponent, context)?;
            node::number(value, context)
        }
        TermShape::Condition(_) => Err(node::syntax_class_error(
            "a condition cannot be the base of a power",
        )),
        TermShape::Constant(_)
        | TermShape::Symbol(_)
        | TermShape::Call(_)
        | TermShape::Power(_)
        | TermShape::Product(_)
        | TermShape::Sum(_, _) => power_of_term(base, exponent, context),
    }
}

/// The power of a base that is not a number.
fn power_of_term(base: &Term, exponent: i64, context: &mut Context) -> Result<Term> {
    if exponent == 1 {
        return Ok(base.clone());
    }
    if exponent == 0 {
        return witness::power_zero(base, context);
    }
    match &base.0.shape {
        TermShape::Product(coefficient) => {
            power_of_product(coefficient, &base.0.children, exponent, context)
        }
        TermShape::Sum(_, _) => power_of_sum(base, exponent, context),
        TermShape::Number(_)
        | TermShape::Constant(_)
        | TermShape::Symbol(_)
        | TermShape::Call(_)
        | TermShape::Power(_)
        | TermShape::Condition(_) => power_of_atom(base.clone(), exponent, context),
    }
}

/// $(c \prod f)^k = c^k \prod f^k$, for $k \ne 0, 1$. The power of the
/// coefficient is strict: a zero coefficient with a negative exponent fails
/// with `DivisionByZero`. A factor that is a sum is primitive already.
fn power_of_product(
    coefficient: &Rational,
    factors: &[Term],
    exponent: i64,
    context: &mut Context,
) -> Result<Term> {
    let scaled = coefficient.power(exponent, context)?;
    let parts = factor_powers(factors, exponent, context)?;
    product::product(scaled, &parts, context)
}

/// The powers $f^k$ of the factors, one unit each. The loop is in a helper
/// of its own, which leaves through no `?` before it.
fn factor_powers(factors: &[Term], exponent: i64, context: &mut Context) -> Result<Vec<Term>> {
    let mut parts = Vec::with_capacity(factors.len());
    let mut index = 0;
    while index < factors.len() {
        context.charge(1)?;
        parts.push(power_of_atom(factors[index].clone(), exponent, context)?);
        index += 1;
    }
    Ok(parts)
}

/// $s^k = c^k p^k$ for the content $c$ and the primitive part $p$ of the sum
/// $s$, for $k \ne 0, 1$: a sum whose content is 1 is its own primitive
/// part and gives the power node $s^k$; otherwise $c^k$, which is not 0, is
/// computed strictly, and the product of $c^k$ and the power node $p^k$ is
/// assembled, which is $p^k$ alone when $c^k = 1$.
fn power_of_sum(base: &Term, exponent: i64, context: &mut Context) -> Result<Term> {
    let (content, part) = sum::primitive(base, context)?;
    if is_one(&content) {
        return power_of_atom(part, exponent, context);
    }
    let scale = content.power(exponent, context)?;
    let power = power_of_atom(part, exponent, context)?;
    product::assemble(scale, vec![power], context)
}

/// The power of a base that is neither a number nor a product, for an
/// exponent that is not 0: merges $(b^j)^k$ into $b^{jk}$ as long as the
/// merge condition allows it, one unit per merge. A base that is a sum is
/// primitive.
fn power_of_atom(base: Term, exponent: i64, context: &mut Context) -> Result<Term> {
    let mut base = base;
    let mut exponent = exponent;
    while let Some((inner, merged)) = merge_step(&base, exponent, context)? {
        context.charge(1)?;
        base = inner;
        exponent = merged;
    }
    finish(base, exponent, context)
}

/// The base and exponent after merging `base^exponent` once, or `None` when
/// the base is not a power or the merge condition does not hold.
fn merge_step(base: &Term, exponent: i64, context: &Context) -> Result<Option<(Term, i64)>> {
    let inner = match &base.0.shape {
        TermShape::Power(inner) => *inner,
        TermShape::Number(_)
        | TermShape::Constant(_)
        | TermShape::Symbol(_)
        | TermShape::Call(_)
        | TermShape::Product(_)
        | TermShape::Sum(_, _)
        | TermShape::Condition(_) => return Ok(None),
    };
    if !exponent::mergeable(inner, exponent) {
        return Ok(None);
    }
    let merged = exponent::product(inner, exponent, context)?;
    Ok(Some((first_child(base)?, merged)))
}

/// The power node of a base that is not a number or a product and does not
/// merge with the exponent; a power of $i$ reduces instead, and so does a
/// power of a root of a literal degree $n$ with an exponent $k \ge n$, as
/// the product of the one item $(b, k)$.
fn finish(base: Term, exponent: i64, context: &mut Context) -> Result<Term> {
    if exponent == 1 {
        return Ok(base);
    }
    if exponent == 0 {
        return witness::power_zero(&base, context);
    }
    if node::is_imaginary_unit(&base) {
        return power_of_i(base, exponent, context);
    }
    if root::reduces(&base, exponent) {
        return product::power_of_root(base, exponent, context);
    }
    node::make(TermShape::Power(exponent), vec![base], context)
}

/// $i^k$ for $k \ne 0, 1$, by $k \bmod 4$: the number 1, the constant $i$
/// itself, the number $-1$, or the product $(-1) \cdot i$.
fn power_of_i(i: Term, exponent: i64, context: &mut Context) -> Result<Term> {
    match exponent::residue_modulo_four(exponent) {
        0 => node::number(Rational::from(1), context),
        1 => Ok(i),
        2 => node::number(Rational::from(-1), context),
        _ => product::assemble(Rational::from(-1), vec![i], context),
    }
}

/// The body of `power_of_product` from before its loop moved into
/// `factor_powers`, copied verbatim with only its name changed, and the
/// differential test of the rewrite.
#[cfg(test)]
mod rewrite_copies {
    use super::*;
    use crate::term::tests::{agree_under_every_budget, sample_terms, text};

    fn power_of_product_before(
        coefficient: &Rational,
        factors: &[Term],
        exponent: i64,
        context: &mut Context,
    ) -> Result<Term> {
        let scaled = coefficient.power(exponent, context)?;
        let mut parts = Vec::with_capacity(factors.len());
        let mut index = 0;
        while index < factors.len() {
            context.charge(1)?;
            parts.push(power_of_atom(factors[index].clone(), exponent, context)?);
            index += 1;
        }
        product::product(scaled, &parts, context)
    }

    // The rewritten `power_of_product` and its copy agree on coefficients
    // of both signs and zero, on no factor, one and several, sums and powers
    // of both signs among them, and on exponents of both signs, under every
    // work budget.
    #[test]
    fn power_of_product_agrees_with_its_copy() {
        let terms = sample_terms();
        let lists: [&[Term]; 4] = [&[], &terms[..1], &terms[..4], &terms[..]];
        let coefficients = [
            Rational::from(1_i64),
            Rational::from(-2_i64),
            Rational::from(0_i64),
        ];
        for coefficient in &coefficients {
            for factors in lists {
                for exponent in [2, 3, -1, -2] {
                    agree_under_every_budget(
                        &format!("{coefficient:?} {} ^ {exponent}", factors.len()),
                        &|c| power_of_product_before(coefficient, factors, exponent, c),
                        &|c| power_of_product(coefficient, factors, exponent, c),
                        &|t| text(t),
                    );
                }
            }
        }
    }
}
