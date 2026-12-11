//! Deterministic single-line printable ASCII display for [`RealInterval`],
//! [`RealSet`], and [`RealRelation`] with exact per-byte
//! [`Context::charge_output`] accounting and zero partial output on failure.

use crate::{Completeness, Context, Result};

use super::interval::{RealInterval, RealSet};
use super::relation::RealRelation;
use super::{Endpoint, internal};

impl RealInterval {
    /// Formats this canonical interval as a single-line printable ASCII string
    /// in the additive interval syntax (`reals()`, `Icc`, `Ico`, `Ioc`, `Ioo`,
    /// `Ici`, `Iic`, `Ioi`, `Iio`), charging every byte via
    /// [`Context::charge_output`] before emitting it.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit` when `max_output_bytes`, `max_work`,
    /// `max_integer_bits`, `max_exponent`, `max_nodes`, `max_storage_bytes`,
    /// or `max_depth` is exceeded, `Cancelled` or `DeadlineExceeded` on
    /// request interruption, and `Fault(Internal)` on a broken invariant.
    pub fn format_display(&self, context: &mut Context) -> Result<String> {
        let mark = context.mark();
        let result = self.format_display_inner(context);
        context.restore(mark);
        result
    }

    pub(crate) fn format_display_inner(&self, context: &mut Context) -> Result<String> {
        self.check(context)?;
        let mut out = String::new();
        write_interval_into(self, &mut out, context)?;
        Ok(out)
    }
}

impl RealSet {
    /// Formats this canonical real set as a single-line printable ASCII string:
    ///
    /// - empty set: `"union()"`;
    /// - whole real line: `"reals()"`;
    /// - single interval: that interval's canonical head (`Icc(a, b)`, `Ioi(a)`, etc.);
    /// - two or more intervals: `"union(I1, I2, ...)"` in ascending lower-endpoint order.
    ///
    /// Every byte is charged via [`Context::charge_output`] before being
    /// appended; any limit or interruption error returns no partial output.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit`, `Cancelled`, `DeadlineExceeded`, or
    /// `Fault(Internal)`.
    pub fn format_display(&self, context: &mut Context) -> Result<String> {
        let mark = context.mark();
        let result = self.format_display_inner(context);
        context.restore(mark);
        result
    }

    pub(crate) fn format_display_inner(&self, context: &mut Context) -> Result<String> {
        self.check(context)?;
        let mut out = String::new();
        write_set_into(self, &mut out, context)?;
        Ok(out)
    }
}

impl RealRelation {
    /// Formats this real relation as a single-line printable ASCII string:
    ///
    /// - complete: `"completeness=complete; solutions=<set>; domain=<set>"`;
    /// - partial: `"completeness=partial; solutions=<set>; domain=<set>; residual=<cond>"`;
    /// - unsolved: `"completeness=unsolved; solutions=<set>; domain=<set>; residual=<cond>"`.
    ///
    /// Every byte is charged via [`Context::charge_output`] before being
    /// appended; any limit or interruption error returns no partial output.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit`, `Cancelled`, `DeadlineExceeded`, or
    /// `Fault(Internal)`.
    pub fn format_display(&self, context: &mut Context) -> Result<String> {
        let mark = context.mark();
        let result = self.format_display_inner(context);
        context.restore(mark);
        result
    }

    fn format_display_inner(&self, context: &mut Context) -> Result<String> {
        const PREFIX: &str = "completeness=";
        const SOLUTIONS_SEP: &str = "; solutions=";
        const DOMAIN_SEP: &str = "; domain=";
        const RESIDUAL_SEP: &str = "; residual=";

        self.check(context)?;
        let label = match self.completeness() {
            Completeness::Complete => "complete",
            Completeness::PartialWithResidual => "partial",
            Completeness::Unsolved => "unsolved",
        };

        let mut out = String::new();
        write_literal(&mut out, PREFIX, context)?;
        write_literal(&mut out, label, context)?;
        write_literal(&mut out, SOLUTIONS_SEP, context)?;
        write_set_into(self.solutions(), &mut out, context)?;
        write_literal(&mut out, DOMAIN_SEP, context)?;
        write_set_into(self.domain(), &mut out, context)?;
        if let Some(residual) = self.residual() {
            write_literal(&mut out, RESIDUAL_SEP, context)?;
            let residual_text = residual.display(context)?;
            out.push_str(&residual_text);
        }
        Ok(out)
    }
}

fn write_literal(out: &mut String, literal: &str, context: &mut Context) -> Result<()> {
    context.charge_output(literal.len() as u64)?;
    out.push_str(literal);
    Ok(())
}

fn write_set_into(set: &RealSet, out: &mut String, context: &mut Context) -> Result<()> {
    let intervals = set.intervals();
    match intervals {
        [] => write_literal(out, "union()", context),
        [single] => write_interval_into(single, out, context),
        many => {
            write_literal(out, "union(", context)?;
            for (idx, interval) in many.iter().enumerate() {
                if idx > 0 {
                    write_literal(out, ", ", context)?;
                }
                write_interval_into(interval, out, context)?;
            }
            write_literal(out, ")", context)
        }
    }
}

fn write_interval_into(
    interval: &RealInterval,
    out: &mut String,
    context: &mut Context,
) -> Result<()> {
    match (interval.lower(), interval.upper()) {
        (Endpoint::NegativeInfinity, Endpoint::PositiveInfinity) => {
            write_literal(out, "reals()", context)
        }
        (Endpoint::NegativeInfinity, Endpoint::Finite(b)) => {
            let head = if interval.upper_closed() {
                "Iic("
            } else {
                "Iio("
            };
            write_literal(out, head, context)?;
            let b_text = b.format_display(context)?;
            out.push_str(&b_text);
            write_literal(out, ")", context)
        }
        (Endpoint::Finite(a), Endpoint::PositiveInfinity) => {
            let head = if interval.lower_closed() {
                "Ici("
            } else {
                "Ioi("
            };
            write_literal(out, head, context)?;
            let a_text = a.format_display(context)?;
            out.push_str(&a_text);
            write_literal(out, ")", context)
        }
        (Endpoint::Finite(a), Endpoint::Finite(b)) => {
            let head = match (interval.lower_closed(), interval.upper_closed()) {
                (true, true) => "Icc(",
                (true, false) => "Ico(",
                (false, true) => "Ioc(",
                (false, false) => "Ioo(",
            };
            write_literal(out, head, context)?;
            let a_text = a.format_display(context)?;
            out.push_str(&a_text);
            write_literal(out, ", ", context)?;
            let b_text = b.format_display(context)?;
            out.push_str(&b_text);
            write_literal(out, ")", context)
        }
        _ => Err(internal("interval has invalid infinite endpoint direction")),
    }
}
