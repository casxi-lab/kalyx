//! Deterministic single-line display for [`ComplexAlgebraic`] and
//! [`ComplexRoots`] with exact per-byte [`Context::charge_output`] accounting.

use std::fmt::Write as _;

use crate::coefficient::Rationals;
use crate::polynomial::PolynomialRing;
use crate::{Context, Result};

use super::super::decimal_digits;
use super::{ComplexAlgebraic, ComplexAlgebraicRepr, ComplexRoots};

impl ComplexAlgebraic {
    /// Formats this canonical complex algebraic number as a single-line
    /// printable ASCII string, charging every byte to `context` via
    /// [`Context::charge_output`] before constructing the output:
    ///
    /// - real values delegate to [`RealAlgebraic::format_display`] (exact
    ///   rational text or `root(<poly>, <k_r>)`);
    /// - non-real values write `croot(<poly>, <k_c>)` where `<poly>` is the
    ///   canonical term display of the monic irreducible minimal polynomial in
    ///   canonical variable `"x"` and `<k_c>` is the 0-based unsigned decimal
    ///   all-root index in `(Re, Im)` ascending order.
    ///
    /// Exceeding `max_output_bytes` or `max_work`, or hitting cancellation or
    /// a deadline, returns an error with no partial output.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit`, `Cancelled`, `DeadlineExceeded`, or
    /// `Fault(Internal)` if an internal invariant fails.
    pub fn format_display(&self, context: &mut Context) -> Result<String> {
        let mark = context.mark();
        let result = self.format_display_inner(context);
        context.restore(mark);
        result
    }

    fn format_display_inner(&self, context: &mut Context) -> Result<String> {
        const PREFIX: &str = "croot(";
        const SEP: &str = ", ";
        const SUFFIX: &str = ")";

        self.check(context)?;
        match &self.repr {
            ComplexAlgebraicRepr::Real(r) => r.format_display(context),
            ComplexAlgebraicRepr::NonReal { minpoly, index, .. } => {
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

impl ComplexRoots {
    /// Formats the isolated complex root list as a single-line printable ASCII
    /// string:
    ///
    /// - `"[]"` when the list is empty;
    /// - otherwise `entry; entry; ...`, where each entry is
    ///   `<complex>; multiplicity: <N>`.
    ///
    /// Every byte is charged via [`Context::charge_output`] before being
    /// appended, so exceeding `max_output_bytes` or `max_work`, or hitting
    /// cancellation or a deadline, fails with no partial output.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit`, `Cancelled`, `DeadlineExceeded`, or
    /// `Fault(Internal)` if an internal invariant fails.
    pub fn format_display(&self, context: &mut Context) -> Result<String> {
        let mark = context.mark();
        let result = self.format_display_inner(context);
        context.restore(mark);
        result
    }

    fn format_display_inner(&self, context: &mut Context) -> Result<String> {
        const ENTRY_SEP: &str = "; ";
        const MULT_PREFIX: &str = "; multiplicity: ";

        self.check(context)?;
        if self.roots.is_empty() {
            context.charge_output(2)?;
            return Ok(String::from("[]"));
        }

        let mut out = String::new();
        let mut idx = 0_usize;
        while idx < self.roots.len() {
            if idx > 0 {
                context.charge_output(ENTRY_SEP.len() as u64)?;
                out.push_str(ENTRY_SEP);
            }
            let root = &self.roots[idx];
            let val_text = root.value.format_display(context)?;
            out.push_str(&val_text);
            context.charge_output(MULT_PREFIX.len() as u64)?;
            out.push_str(MULT_PREFIX);
            let mult_len = decimal_digits(root.multiplicity);
            context.charge_output(mult_len)?;
            let _ = write!(out, "{}", root.multiplicity);
            idx += 1;
        }
        Ok(out)
    }
}
