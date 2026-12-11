//! Deterministic single-line display for [`RealAlgebraic`] with exact per-byte
//! [`Context::charge_output`] accounting.

use std::fmt::Write as _;

use crate::coefficient::Rationals;
use crate::polynomial::PolynomialRing;
use crate::term::Term;
use crate::{Context, Result};

use super::super::decimal_digits;
use super::{RealAlgebraic, RealAlgebraicRepr};

impl RealAlgebraic {
    /// Formats this canonical real algebraic number as a single-line printable
    /// ASCII string, charging every byte to `context` via
    /// [`Context::charge_output`] before constructing the output:
    ///
    /// - degree $1$ (rational $q$): canonical rational text (`"0"`, `"-2"`, `"3/5"`);
    /// - degree $\ge 2$ (irrational `(m, k)`): `"root(<poly>, <index>)"` where
    ///   `<poly>` is the canonical term display of the monic irreducible minimal
    ///   polynomial $m$ in the canonical variable `"x"`, and `<index>` is the
    ///   0-based unsigned decimal root index.
    ///
    /// Exceeding `max_output_bytes` or `max_work`, or hitting cancellation or
    /// a deadline, returns an error with no partial output.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit` when `max_output_bytes`, `max_work`,
    /// `max_integer_bits`, `max_exponent`, `max_nodes`, `max_storage_bytes`, or
    /// `max_depth` is exceeded, `Cancelled` or `DeadlineExceeded` on request
    /// interruption, and `Fault(Internal)` if an internal invariant fails.
    pub fn format_display(&self, context: &mut Context) -> Result<String> {
        let mark = context.mark();
        let result = self.format_display_inner(context);
        context.restore(mark);
        result
    }

    fn format_display_inner(&self, context: &mut Context) -> Result<String> {
        const PREFIX: &str = "root(";
        const SEP: &str = ", ";
        const SUFFIX: &str = ")";

        self.check(context)?;
        match &self.repr {
            RealAlgebraicRepr::Rational(q) => {
                let term = Term::number(q.clone(), context)?;
                term.display(context)
            }
            RealAlgebraicRepr::Irrational { minpoly, index, .. } => {
                let ring = PolynomialRing::new(Rationals, "x", context)?;
                let poly_term = ring.to_term(minpoly, context)?;
                let mut out = String::new();
                context.charge_output(PREFIX.len() as u64)?;
                out.push_str(PREFIX);
                let poly_text = poly_term.display(context)?;
                out.push_str(&poly_text);
                context.charge_output(SEP.len() as u64)?;
                out.push_str(SEP);
                let idx_len = decimal_digits(*index as u64);
                context.charge_output(idx_len)?;
                let _ = write!(out, "{index}");
                context.charge_output(SUFFIX.len() as u64)?;
                out.push_str(SUFFIX);
                Ok(out)
            }
        }
    }
}
