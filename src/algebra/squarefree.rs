//! Yun's square-free factorization of univariate polynomials over $\mathbb{Q}$
//! and its single-line factored display formatter.

use std::boxed::Box;
use std::fmt::Write as _;

use crate::coefficient::Rationals;
use crate::context::{Storage, StorageCost};
use crate::number::Rational;
use crate::polynomial::{Polynomial, PolynomialRing};
use crate::term::Term;
use crate::{Context, LimitField, LimitScope, Result};

use super::gcd::multimodular_gcd;
use super::primitive::{check_polynomial, internal};

#[cfg(test)]
mod call_counter {
    use std::cell::Cell;

    thread_local! {
        static CALL_COUNT: Cell<u64> = const { Cell::new(0) };
    }

    pub(super) fn record() {
        CALL_COUNT.with(|count| count.set(count.get().saturating_add(1)));
    }

    pub(crate) fn get() -> u64 {
        CALL_COUNT.with(Cell::get)
    }

    pub(crate) fn reset() {
        CALL_COUNT.with(|count| count.set(0));
    }
}

#[cfg(test)]
pub(crate) fn yun_squarefree_call_count() -> u64 {
    call_counter::get()
}

#[cfg(test)]
pub(crate) fn reset_yun_squarefree_call_count() {
    call_counter::reset();
}

/// One monic square-free factor with its multiplicity in a
/// [`SquarefreeDecomposition`].
#[derive(Clone, Debug)]
pub struct SquarefreeFactor {
    factor: Polynomial<Rationals>,
    multiplicity: u64,
}

impl SquarefreeFactor {
    /// The monic square-free factor, of degree at least `1`.
    #[must_use]
    pub const fn factor(&self) -> &Polynomial<Rationals> {
        &self.factor
    }

    /// The positive multiplicity of this factor.
    #[must_use]
    pub const fn multiplicity(&self) -> u64 {
        self.multiplicity
    }
}

/// The square-free decomposition of a polynomial $f \in \mathbb{Q}[x]$:
/// $$f(x) = c \prod_{i} f_i(x)^{m_i},$$
/// where $c$ is the leading coefficient (`0` when $f = 0$), and the $f_i$ are
/// pairwise coprime monic square-free polynomials of degree $\ge 1$ sorted by
/// strictly ascending multiplicity $m_i \ge 1$.
///
/// Like [`Polynomial`](crate::polynomial::Polynomial), this type does not
/// implement `PartialEq` or `Eq` so arbitrarily large decompositions are never
/// compared without charging a [`Context`].
#[derive(Clone, Debug)]
pub struct SquarefreeDecomposition {
    variable: Box<str>,
    leading: Rational,
    factors: Vec<SquarefreeFactor>,
}

impl SquarefreeDecomposition {
    /// The decomposition in `ring` with the constant `leading` and `factors`,
    /// monic polynomials of degree at least 1, each with one of the strictly
    /// ascending `multiplicities`, or `None` when there is none: a factor is not
    /// square-free or two have a common factor, which one test of their product
    /// shows.
    ///
    /// # Errors
    ///
    /// Those of the products and of [`multimodular_gcd`].
    pub(crate) fn from_factors(
        ring: &PolynomialRing<Rationals>,
        leading: Rational,
        multiplicities: &[u64],
        factors: Vec<Polynomial<Rationals>>,
        context: &mut Context,
    ) -> Result<Option<Self>> {
        let mut product = ring.one(context)?;
        for factor in &factors {
            product = ring.multiply(&product, factor, context)?;
        }
        if !factors.is_empty() {
            let derivative = ring.derivative(&product, context)?;
            if multimodular_gcd(ring, &product, &derivative, context)?.degree() != Some(0) {
                return Ok(None);
            }
        }
        Ok(Some(Self {
            variable: Box::from(ring.variable()),
            leading,
            factors: factors
                .into_iter()
                .zip(multiplicities)
                .map(|(factor, &multiplicity)| SquarefreeFactor {
                    factor,
                    multiplicity,
                })
                .collect(),
        }))
    }

    /// The variable name of the polynomial ring in which this decomposition
    /// was computed.
    #[must_use]
    pub fn variable(&self) -> &str {
        &self.variable
    }

    /// The leading coefficient $c$ (`0` for the zero polynomial, the constant
    /// value for a nonzero constant polynomial).
    #[must_use]
    pub const fn leading(&self) -> &Rational {
        &self.leading
    }

    /// The monic square-free factors sorted by strictly ascending multiplicity.
    #[must_use]
    pub fn factors(&self) -> &[SquarefreeFactor] {
        &self.factors
    }

    /// Formats the decomposition as a single-line printable ASCII string in
    /// [`variable`](SquarefreeDecomposition::variable), keeping the factored
    /// primitive form strictly in the display layer without distributing the
    /// leading coefficient over sums:
    ///
    /// - if `factors` is empty, returns the canonical string of `leading`
    ///   (`"0"`, `"5"`, `"-2/3"`);
    /// - if `leading == 1` and there is a single factor of multiplicity `1`,
    ///   returns the canonical term display of that factor (for example,
    ///   `"1 + x^2"`);
    /// - otherwise prefixes `<leading>*` when `leading != 1`, parenthesizes
    ///   each factor `(<f_i>)`, appends `^<m_i>` when `m_i > 1`, and joins
    ///   factors with `*` (for example, `"108*(1/2 + x)^2*(-2/3 + x)^3"`).
    ///
    /// Every output byte is charged to `context` via `charge_output`, so
    /// exceeding `max_output_bytes` returns `ResourceLimit` with no partial
    /// output.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit` when `max_output_bytes`, `max_work`,
    /// `max_integer_bits`, `max_nodes`, or `max_storage_bytes` is exceeded, and
    /// `Cancelled` or `DeadlineExceeded` on request interruption.
    pub fn format_display(&self, context: &mut Context) -> Result<String> {
        if self.factors.is_empty() {
            let lead_term = Term::number(self.leading.clone(), context)?;
            return lead_term.display(context);
        }

        let ring = PolynomialRing::new(Rationals, &self.variable, context)?;
        let one = Rational::from(1_i64);
        let has_leading = self.leading != one;
        if self.factors.len() == 1 && !has_leading && self.factors[0].multiplicity == 1 {
            let term = ring.to_term(self.factors[0].factor(), context)?;
            return term.display(context);
        }

        let mut out = String::new();
        if has_leading {
            let lead_term = Term::number(self.leading.clone(), context)?;
            let lead_text = lead_term.display(context)?;
            out.push_str(&lead_text);
            context.charge_output(1)?;
            out.push('*');
        }

        let mut index = 0;
        while index < self.factors.len() {
            if index > 0 {
                context.charge_output(1)?;
                out.push('*');
            }
            let entry = &self.factors[index];
            let term = ring.to_term(entry.factor(), context)?;
            let poly_text = term.display(context)?;
            context.charge_output(1)?;
            out.push('(');
            out.push_str(&poly_text);
            context.charge_output(1)?;
            out.push(')');
            if entry.multiplicity > 1 {
                let exp_len = 1_u64.saturating_add(decimal_digits(entry.multiplicity));
                context.charge_output(exp_len)?;
                let _ = write!(out, "^{}", entry.multiplicity);
            }
            index += 1;
        }

        Ok(out)
    }
}

/// Computes the Yun square-free decomposition of `polynomial` in `ring`
/// ($\mathbb{Q}[x]$).
///
/// # Errors
///
/// Returns `ResourceLimit` when `max_work`, `max_integer_bits`, `max_exponent`,
/// `max_nodes`, or `max_storage_bytes` is exceeded, and `Cancelled` or
/// `DeadlineExceeded` on request interruption.
pub fn yun_squarefree(
    ring: &PolynomialRing<Rationals>,
    polynomial: &Polynomial<Rationals>,
    context: &mut Context,
) -> Result<SquarefreeDecomposition> {
    #[cfg(test)]
    let () = call_counter::record();
    check_polynomial(ring, polynomial, context)?;

    let variable: Box<str> = Box::from(ring.variable());

    if polynomial.is_zero() {
        let leading = Rational::from(0_i64);
        context.check(LimitField::IntegerBits, 1)?;
        context.charge(1)?;
        check_decomposition_storage(ring, &leading, &[], context)?;
        return Ok(SquarefreeDecomposition {
            variable,
            leading,
            factors: Vec::new(),
        });
    }

    if polynomial.degree() == Some(0) {
        let leading = match polynomial.coefficients().first() {
            Some(c) => c.clone(),
            None => return Err(internal("degree-0 polynomial has no coefficient")),
        };
        let bits = leading.numerator().bits().max(leading.denominator().bits());
        context.check(LimitField::IntegerBits, bits)?;
        context.charge(1)?;
        check_decomposition_storage(ring, &leading, &[], context)?;
        return Ok(SquarefreeDecomposition {
            variable,
            leading,
            factors: Vec::new(),
        });
    }

    let leading = match polynomial.coefficients().last() {
        Some(c) => c.clone(),
        None => return Err(internal("positive-degree polynomial has no leading term")),
    };
    let u = ring.monic(polynomial, context)?;
    let du = ring.derivative(&u, context)?;
    let g = multimodular_gcd(ring, &u, &du, context)?;

    let factors = if g.degree() == Some(0) {
        vec![SquarefreeFactor {
            factor: u,
            multiplicity: 1,
        }]
    } else {
        yun_iterate(ring, &u, &du, &g, context)?
    };

    check_decomposition_storage(ring, &leading, &factors, context)?;
    Ok(SquarefreeDecomposition {
        variable,
        leading,
        factors,
    })
}

/// Runs Yun's iteration for a monic polynomial `u` with nonconstant
/// `g = gcd(u, u')`.
fn yun_iterate(
    ring: &PolynomialRing<Rationals>,
    u: &Polynomial<Rationals>,
    du: &Polynomial<Rationals>,
    g: &Polynomial<Rationals>,
    context: &mut Context,
) -> Result<Vec<SquarefreeFactor>> {
    let mut w = divide_exact(ring, u, g, context)?;
    let mut y = divide_exact(ring, du, g, context)?;
    let dw = ring.derivative(&w, context)?;
    let mut z = ring.subtract(&y, &dw, context)?;
    let mut multiplicity: u64 = 1;
    let mut factors = Vec::new();

    loop {
        context.charge(1)?;
        if w.degree() == Some(0) {
            break;
        }
        let a = multimodular_gcd(ring, &w, &z, context)?;
        if let Some(deg) = a.degree()
            && deg >= 1
        {
            factors.push(SquarefreeFactor {
                factor: a.clone(),
                multiplicity,
            });
        }
        w = divide_exact(ring, &w, &a, context)?;
        if w.degree() == Some(0) {
            break;
        }
        y = divide_exact(ring, &z, &a, context)?;
        let dw_next = ring.derivative(&w, context)?;
        z = ring.subtract(&y, &dw_next, context)?;
        multiplicity = multiplicity.saturating_add(1);
    }

    Ok(factors)
}

/// Exact division in $\mathbb{Q}[x]$, returning `Internal` on nonzero remainder.
fn divide_exact(
    ring: &PolynomialRing<Rationals>,
    dividend: &Polynomial<Rationals>,
    divisor: &Polynomial<Rationals>,
    context: &mut Context,
) -> Result<Polynomial<Rationals>> {
    let div = ring.divide_with_remainder(dividend, divisor, context)?;
    if !div.remainder().is_zero() {
        return Err(internal("square-free division left a nonzero remainder"));
    }
    Ok(div.quotient().clone())
}

/// Checks the aggregate storage cost of a [`SquarefreeDecomposition`] at scope
/// `Value`. Without a factor, the name of the variable is counted by itself.
fn check_decomposition_storage(
    ring: &PolynomialRing<Rationals>,
    leading: &Rational,
    factors: &[SquarefreeFactor],
    context: &Context,
) -> Result<()> {
    let lead_storage = leading.storage();
    let mut nodes = Some(lead_storage.nodes);
    let mut bytes = Some(lead_storage.bytes);
    if factors.is_empty() {
        bytes = bytes.and_then(|b| b.checked_add(ring.variable().len() as u64));
    }

    for entry in factors {
        let factor_storage = ring.storage(entry.factor());
        let mult_bytes = bit_length(entry.multiplicity).saturating_add(4);
        nodes = nodes
            .and_then(|n| n.checked_add(factor_storage.nodes))
            .and_then(|n| n.checked_add(1));
        bytes = bytes
            .and_then(|b| b.checked_add(factor_storage.bytes))
            .and_then(|b| b.checked_add(mult_bytes));
    }

    match (nodes, bytes) {
        (Some(n), Some(b)) => context.check_storage(Storage::new(n, b), LimitScope::Value),
        (None, _) => context.check_bound_at(LimitField::Nodes, None, None),
        (Some(n), None) => {
            context.check_storage(Storage::new(n, 0), LimitScope::Value)?;
            context.check_bound_at(LimitField::StorageBytes, None, None)
        }
    }
}

/// Bit length of `value`: `0` for `0`, otherwise $\lfloor \log_2 v \rfloor + 1$.
const fn bit_length(value: u64) -> u64 {
    let mut rest = value;
    let mut bits = 0;
    while rest > 0 {
        rest >>= 1;
        bits += 1;
    }
    bits
}

/// Number of decimal digits in `value` (at least `1`).
const fn decimal_digits(value: u64) -> u64 {
    let mut rest = value / 10;
    let mut digits = 1;
    while rest > 0 {
        rest /= 10;
        digits += 1;
    }
    digits
}
