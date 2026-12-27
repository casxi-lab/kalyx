//! Iterative, registry-driven Taylor and Laurent series expansion for
//! [`FunctionValue`].
//!
//! Dispatches every registered function's regular-point expansion method and
//! pole expansion method exclusively through [`registry::record`] and
//! [`registry::items`] via single reader helpers (`read_series_slots` and
//! `read_pole_expansion`), with zero separate per-function tables and zero
//! native recursion over term trees. Domain conditions are simplified strictly
//! via [`super::refine::simplify_condition_only`] so series expansion never
//! invokes [`FunctionValue::refine`]'s value-rewriting rules.

use std::collections::BTreeMap;

use crate::assumptions::{Assumptions, Property};
use crate::context::{Storage, StorageCost};
use crate::number::{Integer, Rational};
use crate::registry::{
    self, FunctionAnalyticity, FunctionCut, FunctionExpansion, FunctionId, FunctionPoleExpansion,
    FunctionRecord, FunctionRole, FunctionSupport,
};
use crate::term::{CallClass, Relation, Term, TermKind};
use crate::{Context, Error, Evidence, FaultKind, LimitField, LimitScope, Result, Truth};

use super::FunctionValue;
use super::domain;
use super::refine;
use super::witness;

/// Work units charged per traversal or series step.
const SERIES_CHARGE: u64 = 1;

/// Sentinel truncation order representing an exact finite Laurent polynomial.
pub(super) const EXACT: i64 = i64::MAX / 4;

/// Maximum series order or exponent magnitude permitted by machine width.
pub(crate) const MAX_SERIES_POWER: u64 = (i64::MAX / 8) as u64;

/// Fixed logical storage overhead per stored `(exponent, term)` coefficient
/// entry: 1 node and 16 bytes.
const ENTRY_OVERHEAD: Storage = Storage::new(1, 16);

/// A truncated Taylor or Laurent series expansion of a [`FunctionValue`] about
/// a closed [`Term`] center up to an explicit remainder order $O((x - c)^N)$,
/// or an explicit unevaluated expansion when analyticity or a nonzero leading
/// coefficient cannot be proved.
///
/// When evaluated ([`is_evaluated`](SeriesExpansion::is_evaluated) is `true`),
/// [`coefficients`](SeriesExpansion::coefficients) holds `(k, c_k)` pairs in
/// strictly ascending order of exponent `k`, with every `c_k` nonzero and every
/// `k < order`.
///
/// The [`condition`](SeriesExpansion::condition) also says that the base of a
/// negative power of the expanded value is not 0 where the expansion does not
/// show this power: every such base without the variable that no coefficient
/// writes, and every base when the expansion is unevaluated, unless the
/// condition of that value covers the power already.
///
/// A `SeriesExpansion` cannot be compared with `==`: comparing terms walks
/// their trees, so [`equals`](SeriesExpansion::equals) takes the context and
/// charges each step.
///
/// ```compile_fail,E0369
/// use kalyx::assumptions::Assumptions;
/// use kalyx::context::CancelFlag;
/// use kalyx::functions::FunctionValue;
/// use kalyx::number::Rational;
/// use kalyx::term::Term;
/// use kalyx::{Context, Limits};
///
/// let mut context = Context::new(Limits::new(), CancelFlag::new());
/// let fv = FunctionValue::parse("sin(x)", Assumptions::new(), &mut context).unwrap();
/// let zero = Term::number(Rational::from(0_i64), &mut context).unwrap();
/// let s = fv.series("x", &zero, 4, &mut context).unwrap();
/// let _same = s == s.clone();
/// ```
///
/// Because `SeriesExpansion` holds reference-counted [`Term`] handles, it is
/// not `Send`:
///
/// ```compile_fail,E0277
/// use kalyx::assumptions::Assumptions;
/// use kalyx::context::CancelFlag;
/// use kalyx::functions::FunctionValue;
/// use kalyx::number::Rational;
/// use kalyx::term::Term;
/// use kalyx::{Context, Limits};
///
/// let mut context = Context::new(Limits::new(), CancelFlag::new());
/// let fv = FunctionValue::parse("sin(x)", Assumptions::new(), &mut context).unwrap();
/// let zero = Term::number(Rational::from(0_i64), &mut context).unwrap();
/// let s = fv.series("x", &zero, 4, &mut context).unwrap();
/// std::thread::spawn(move || drop(s));
/// ```
#[derive(Clone, Debug)]
pub struct SeriesExpansion {
    source: FunctionValue,
    variable: String,
    center: Term,
    order: u64,
    coefficients: Option<Vec<(i64, Term)>>,
    condition: Term,
    assumptions: Assumptions,
}

impl SeriesExpansion {
    /// The expansion with these parts, whose scope is that of `source`. The
    /// caller passes a condition as `condition` and coefficients with strictly
    /// ascending exponents below `order`. Whether the coefficients are those of
    /// `source` is not checked.
    ///
    /// # Errors
    ///
    /// The faults of a variable that is not a symbol name;
    /// `Fault(UnknownSymbol)` for a center with a free symbol;
    /// `Fault(OutsideDomain)` for a coefficient 0 or $0 \cdot u$ and for the
    /// condition `false`; `ResourceLimit` when the expansion does not fit; and
    /// the request failures of the charges.
    pub(crate) fn from_parts(
        source: FunctionValue,
        variable: String,
        center: Term,
        order: u64,
        coefficients: Option<Vec<(i64, Term)>>,
        condition: Term,
        context: &mut Context,
    ) -> Result<Self> {
        let rejected = |kind, message| Err(Error::new(kind, None, message));
        context.charge(SERIES_CHARGE)?;
        crate::term::check_name(&variable)?;
        if center.has_free_symbol(context)? {
            return rejected(FaultKind::UnknownSymbol, "a series center has a symbol");
        }
        for (_, coefficient) in coefficients.iter().flatten() {
            context.charge(SERIES_CHARGE)?;
            if is_exact_zero(coefficient) {
                return rejected(FaultKind::OutsideDomain, "a series holds no coefficient 0");
            }
        }
        if domain::is_truth(&condition) == Some(false) {
            return rejected(FaultKind::OutsideDomain, "a series condition is false");
        }
        let assumptions = source.assumptions().clone();
        let result = Self {
            source,
            variable,
            center,
            order,
            coefficients,
            condition,
            assumptions,
        };
        context.check_storage(result.storage(), LimitScope::Value)?;
        Ok(result)
    }

    /// The expansion variable name.
    #[must_use]
    pub fn variable(&self) -> &str {
        &self.variable
    }

    /// The closed expansion center term.
    #[must_use]
    pub const fn center(&self) -> &Term {
        &self.center
    }

    /// The remainder order $N$ in $O((x - c)^N)$.
    #[must_use]
    pub const fn order(&self) -> u64 {
        self.order
    }

    /// The nonzero `(exponent, coefficient)` pairs in strictly ascending
    /// exponent order when evaluated, or `None` when unevaluated.
    #[must_use]
    pub fn coefficients(&self) -> Option<&[(i64, Term)]> {
        self.coefficients.as_deref()
    }

    /// The canonical rank-7 domain condition of this expansion: that of the
    /// expanded value, simplified, and the poles that the expansion does not
    /// show.
    #[must_use]
    pub const fn condition(&self) -> &Term {
        &self.condition
    }

    /// The explicit assumption scope of this expansion.
    #[must_use]
    pub const fn assumptions(&self) -> &Assumptions {
        &self.assumptions
    }

    /// The original [`FunctionValue`] that was expanded.
    #[must_use]
    pub const fn source(&self) -> &FunctionValue {
        &self.source
    }

    /// Whether the expansion produced a proved truncated coefficient list.
    #[must_use]
    pub const fn is_evaluated(&self) -> bool {
        self.coefficients.is_some()
    }

    /// The coefficient of $(x - c)^k$ for `power` $k$ below the order: the stored
    /// term, or 0 when the expansion has none of that power, with the condition
    /// and the whole assumption scope of the expansion. The condition is joined
    /// with `b != 0` for the base `b` of every negative power that the other
    /// coefficients write and this one does not. Charges one unit for the binary
    /// search, the reading of the coefficients, and the nodes and bytes of the
    /// scope, whose storage is checked first, before it is copied.
    ///
    /// # Errors
    ///
    /// `Fault(Unsupported)` for a power that is not below the order, which the
    /// remainder covers, and then for an unevaluated expansion; those of
    /// [`Term::number`] and [`FunctionValue::new`]; and the limits, cancellation
    /// and the deadline at the copy of the scope.
    pub(crate) fn coefficient(&self, power: i64, context: &mut Context) -> Result<FunctionValue> {
        let unsupported = |message| Err(Error::new(FaultKind::Unsupported, None, message));
        context.charge(SERIES_CHARGE)?;
        if u64::try_from(power).is_ok_and(|power| power >= self.order) {
            return unsupported("the power is not below the order of the series");
        }
        let Some(coefficients) = &self.coefficients else {
            return unsupported("the series has no computed coefficients");
        };
        let term = match coefficients.binary_search_by_key(&power, |(exponent, _)| *exponent) {
            Ok(position) => coefficients[position].1.clone(),
            Err(_) => Term::number(Rational::from(0_i64), context)?,
        };
        let shown = std::slice::from_ref(&term);
        let bases = unshown_bases(&terms_of(coefficients), shown, context)?;
        let condition = with_nonzero_bases(self.condition.clone(), &bases, context)?;
        let scope = self.assumptions.storage();
        context.check_storage(scope, LimitScope::Value)?;
        context.charge(scope.nodes.saturating_add(scope.bytes))?;
        FunctionValue::new(term, condition, self.assumptions.clone(), context)
    }

    /// Formats the expansion as a deterministic single-line visible ASCII
    /// string, charging every emitted byte against `max_output_bytes` and
    /// `max_work` before appending it so a limit failure or cancellation
    /// produces no partial output.
    ///
    /// - Evaluated:
    ///   `series(<var>, center: <C>, order: <N>; coefficients: [<k1>: <t1>, ...]; O((<var>-(<C>))^<N>))`
    /// - Unevaluated:
    ///   `series(<var>, center: <C>, order: <N>; unevaluated)`
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit` when `max_output_bytes`, `max_work`, or
    /// `max_integer_bits` is exceeded, `Cancelled` or `DeadlineExceeded` on
    /// request interruption, and `Fault(Internal)` on a broken internal
    /// invariant.
    pub fn display(&self, context: &mut Context) -> Result<String> {
        let mut out = String::new();
        push_charged(&mut out, "series(", context)?;
        push_charged(&mut out, &self.variable, context)?;
        push_charged(&mut out, ", center: ", context)?;
        let center_text = self.center.display(context)?;
        out.push_str(&center_text);
        push_charged(&mut out, ", order: ", context)?;
        let order_text = self.order.to_string();
        push_charged(&mut out, &order_text, context)?;

        if let Some(coeffs) = &self.coefficients {
            push_charged(&mut out, "; coefficients: [", context)?;
            for (idx, (power, coeff)) in coeffs.iter().enumerate() {
                if idx > 0 {
                    push_charged(&mut out, ", ", context)?;
                }
                let power_text = power.to_string();
                push_charged(&mut out, &power_text, context)?;
                push_charged(&mut out, ": ", context)?;
                let coeff_text = coeff.display(context)?;
                out.push_str(&coeff_text);
            }
            push_charged(&mut out, "]; O((", context)?;
            push_charged(&mut out, &self.variable, context)?;
            push_charged(&mut out, "-(", context)?;
            push_charged(&mut out, &center_text, context)?;
            push_charged(&mut out, "))^", context)?;
            push_charged(&mut out, &order_text, context)?;
            push_charged(&mut out, "))", context)?;
        } else {
            push_charged(&mut out, "; unevaluated)", context)?;
        }
        Ok(out)
    }

    /// Structural equality of `self` and `other` across variable, order,
    /// center, condition, assumptions, source, and coefficients, charged to
    /// `context`.
    ///
    /// # Errors
    ///
    /// As [`Term::equals`] and [`FunctionValue::equals`], plus the request
    /// failures of the charges.
    pub fn equals(&self, other: &Self, context: &mut Context) -> Result<bool> {
        let name_work =
            (self.variable.len().min(other.variable.len()) as u64).saturating_add(SERIES_CHARGE);
        context.charge(name_work)?;
        if self.variable != other.variable || self.order != other.order {
            return Ok(false);
        }
        if !self.center.equals(&other.center, context)? {
            return Ok(false);
        }
        if !self.condition.equals(&other.condition, context)? {
            return Ok(false);
        }
        if self.assumptions.len() != other.assumptions.len() {
            return Ok(false);
        }
        if !self.assumptions.is_empty() {
            context.charge(self.assumptions.len() as u64)?;
        }
        if self.assumptions != other.assumptions {
            return Ok(false);
        }
        if !self.source.equals(&other.source, context)? {
            return Ok(false);
        }
        match (&self.coefficients, &other.coefficients) {
            (None, None) => Ok(true),
            (Some(left), Some(right)) => {
                if left.len() != right.len() {
                    return Ok(false);
                }
                for ((lk, lt), (rk, rt)) in left.iter().zip(right.iter()) {
                    context.charge(SERIES_CHARGE)?;
                    if lk != rk || !lt.equals(rt, context)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            (Some(_), None) | (None, Some(_)) => Ok(false),
        }
    }
}

impl StorageCost for SeriesExpansion {
    /// The combined logical storage of `source`, `variable` bytes, `center`,
    /// `condition`, `assumptions`, and every stored `(exponent, term)` entry
    /// (`term.storage() + (1 node, 16 bytes)`), saturating at `u64::MAX`.
    fn storage(&self) -> Storage {
        let mut total = self
            .source
            .storage()
            .saturating_add(Storage::new(0, self.variable.len() as u64))
            .saturating_add(self.center.storage())
            .saturating_add(self.condition.storage())
            .saturating_add(self.assumptions.storage());
        if let Some(coeffs) = &self.coefficients {
            for (_, term) in coeffs {
                total = total
                    .saturating_add(term.storage())
                    .saturating_add(ENTRY_OVERHEAD);
            }
        }
        total
    }
}

/// Charges `text.len()` output bytes to `context` and appends `text` to `out`.
fn push_charged(out: &mut String, text: &str, context: &mut Context) -> Result<()> {
    context.charge_output(text.len() as u64)?;
    out.push_str(text);
    Ok(())
}

// ---------------------------------------------------------------------------
// Single registry readers

/// Single registry reader for expansion, support, branch-cut, and analyticity
/// slots, recording per-function expansion hits under `#[cfg(test)]`.
fn read_series_slots(
    id: FunctionId,
) -> (
    FunctionExpansion,
    FunctionSupport,
    FunctionCut,
    FunctionAnalyticity,
) {
    #[cfg(test)]
    series_counters::record_expansion(id);
    let items = registry::items(id);
    (items.expansion, items.support, items.cut, items.analyticity)
}

/// Single registry reader for pole expansion slots, recording per-function
/// pole hits under `#[cfg(test)]` only when a pole expansion is dispatched.
fn read_pole_expansion(id: FunctionId) -> FunctionPoleExpansion {
    #[cfg(test)]
    series_counters::record_pole(id);
    registry::items(id).pole_expansion
}

/// Extracts the UTF-8 name slice of a registry record.
fn record_name(record: &FunctionRecord) -> Result<&str> {
    let bytes = record
        .name
        .get(..record.length)
        .ok_or_else(|| domain::internal("registered function name exceeds capacity"))?;
    std::str::from_utf8(bytes)
        .map_err(|_| domain::internal("registered function name is not UTF-8"))
}

/// Builds a canonical registered call using the name from `registry::record(id)`.
fn call_registered(id: FunctionId, args: &[Term], context: &mut Context) -> Result<Term> {
    let record = registry::record(id);
    let name = record_name(&record)?;
    Term::call(name, args, context)
}

/// Locates the argument with `target` role by scanning `record.roles[..record.arity]`.
fn role_arg<'a>(
    record: &FunctionRecord,
    args: &'a [Term],
    target: FunctionRole,
) -> Result<&'a Term> {
    optional_role_arg(record, args, target)?
        .ok_or_else(|| domain::internal("function registry record missing expected argument role"))
}

/// Optionally locates the argument with `target` role in `record.roles[..record.arity]`.
fn optional_role_arg<'a>(
    record: &FunctionRecord,
    args: &'a [Term],
    target: FunctionRole,
) -> Result<Option<&'a Term>> {
    let limit = record.arity.min(record.roles.len());
    let mut index = 0;
    while index < limit {
        if record.roles[index] == target {
            let arg = args
                .get(index)
                .ok_or_else(|| domain::internal("call arguments shorter than registry role"))?;
            return Ok(Some(arg));
        }
        index += 1;
    }
    Ok(None)
}

/// Classification of a `rootn` degree argument.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LiteralPositiveDegree {
    /// Exact literal `1`.
    One,
    /// Exact literal integer `n >= 2` fitting in `u64`.
    Small(u64),
    /// Exact literal positive integer exceeding `u64::MAX`.
    ExceedsU64,
}

/// Classifies `term` if it is an exact literal positive integer `>= 1`.
fn classify_literal_positive_degree(term: &Term) -> Option<LiteralPositiveDegree> {
    let q = term.as_number()?;
    if !q.is_integer() || !q.is_positive() {
        return None;
    }
    match q.numerator().magnitude_u64() {
        Some(1) => Some(LiteralPositiveDegree::One),
        Some(n) => Some(LiteralPositiveDegree::Small(n)),
        None => Some(LiteralPositiveDegree::ExceedsU64),
    }
}

/// Returns `true` if `term` is an exact zero literal or a zero witness `0 * ...`.
fn is_exact_zero(term: &Term) -> bool {
    if let Some(q) = term.as_number() {
        return q.is_zero();
    }
    if let Some((coeff, _)) = term.as_product() {
        return coeff.is_zero();
    }
    false
}

/// Returns `true` if `term` is proved nonzero under `scope`.
fn proved_nonzero(term: &Term, scope: &Assumptions, context: &mut Context) -> Result<bool> {
    if is_exact_zero(term) {
        return Ok(false);
    }
    if term.as_number().is_some() {
        return Ok(true);
    }
    Ok(scope.query(term, Property::Nonzero, context)? == (Truth::True, Evidence::Proved))
}

/// Returns `true` if `u0` is proved off the principal negative-real branch cut
/// $(-\infty, 0]$ (either proved strictly positive or proved non-real).
fn is_off_cut(u0: &Term, scope: &Assumptions, context: &mut Context) -> Result<bool> {
    if scope.query(u0, Property::Positive, context)? == (Truth::True, Evidence::Proved) {
        return Ok(true);
    }
    if scope.query(u0, Property::Real, context)? == (Truth::False, Evidence::Refuted) {
        return Ok(true);
    }
    Ok(false)
}

/// Returns `true` if `u0` is proved strictly inside the real open unit interval
/// $(-1, 1)$ under `scope` using condition-only simplification.
fn is_in_open_unit_interval(u0: &Term, scope: &Assumptions, context: &mut Context) -> Result<bool> {
    let minus_one = Term::number(Rational::from(-1_i64), context)?;
    let one = Term::number(Rational::from(1_i64), context)?;
    let gt_low = Term::comparison(Relation::Gt, u0, &minus_one, context)?;
    let lt_high = Term::comparison(Relation::Lt, u0, &one, context)?;
    let cond = Term::and(&[gt_low, lt_high], context)?;
    let simplified = refine::simplify_condition_only(&cond, scope, context)?;
    Ok(domain::is_truth(&simplified) == Some(true))
}

// ---------------------------------------------------------------------------
// Iterative term predicates (zero native recursion)

/// Iteratively checks whether `root` contains any `Formal` call node
/// (`piecewise`, `derivative`, `substitute`) anywhere in its subtree.
pub(super) fn contains_formal(root: &Term, context: &mut Context) -> Result<bool> {
    let mut stack = vec![root];
    while let Some(node) = stack.pop() {
        context.charge(SERIES_CHARGE)?;
        match node.kind() {
            TermKind::Number | TermKind::Constant | TermKind::Symbol => {}
            TermKind::Call => {
                if node.call_class() == Some(CallClass::Formal) {
                    return Ok(true);
                }
                for child in node.children().iter().rev() {
                    stack.push(child);
                }
            }
            TermKind::Power | TermKind::Product | TermKind::Sum | TermKind::Condition => {
                for child in node.children().iter().rev() {
                    stack.push(child);
                }
            }
        }
    }
    Ok(false)
}

/// One step on the explicit heap stack of [`depends_on_variable`].
enum DependStep<'a> {
    Visit(&'a Term),
    Unbind(usize),
}

/// Iteratively checks whether `variable` occurs free in `root`, skipping the
/// variable slot of `derivative` and respecting bound variables of `substitute`.
fn depends_on_variable(root: &Term, variable: &str, context: &mut Context) -> Result<bool> {
    let mut stack = vec![DependStep::Visit(root)];
    let mut bound: Vec<&str> = Vec::new();
    let var_bytes = variable.as_bytes();

    while let Some(step) = stack.pop() {
        context.charge(SERIES_CHARGE)?;
        match step {
            DependStep::Unbind(count) => {
                bound.truncate(bound.len().saturating_sub(count));
            }
            DependStep::Visit(node) => match node.kind() {
                TermKind::Number | TermKind::Constant => {}
                TermKind::Symbol => {
                    let Some(name) = node.as_symbol() else {
                        return Err(domain::internal("symbol term without name"));
                    };
                    if name.as_bytes() == var_bytes {
                        let mut is_bound = false;
                        for b in bound.iter().rev() {
                            context.charge(SERIES_CHARGE)?;
                            if b.as_bytes() == var_bytes {
                                is_bound = true;
                                break;
                            }
                        }
                        if !is_bound {
                            return Ok(true);
                        }
                    }
                }
                TermKind::Power | TermKind::Product | TermKind::Sum | TermKind::Condition => {
                    for child in node.children().iter().rev() {
                        stack.push(DependStep::Visit(child));
                    }
                }
                TermKind::Call => {
                    if node.call_class() == Some(CallClass::Formal) {
                        let head = node.as_call();
                        let children = node.children();
                        if head == Some("derivative") && children.len() == 3 {
                            stack.push(DependStep::Visit(&children[2]));
                            stack.push(DependStep::Visit(&children[0]));
                        } else if head == Some("substitute")
                            && children.len() >= 3
                            && children.len() % 2 == 1
                        {
                            let mut idx = children.len();
                            while idx >= 3 {
                                idx -= 2;
                                stack.push(DependStep::Visit(&children[idx + 1]));
                            }
                            let count = (children.len() - 1) / 2;
                            stack.push(DependStep::Unbind(count));
                            stack.push(DependStep::Visit(&children[0]));
                            let mut b_idx = 1;
                            while b_idx + 1 < children.len() {
                                let Some(b_name) = children[b_idx].as_symbol() else {
                                    return Err(domain::internal(
                                        "substitute binding key is not a symbol",
                                    ));
                                };
                                bound.push(b_name);
                                b_idx += 2;
                            }
                        } else {
                            for child in children.iter().rev() {
                                stack.push(DependStep::Visit(child));
                            }
                        }
                    } else {
                        for child in node.children().iter().rev() {
                            stack.push(DependStep::Visit(child));
                        }
                    }
                }
            },
        }
    }
    Ok(false)
}

// ---------------------------------------------------------------------------
// Truncated Laurent series (`Jet`) and exact order propagation

/// Shared environment threaded through `Jet` operations for one expansion pass.
pub(super) struct JetEnv<'a> {
    pub(super) scope: &'a Assumptions,
    pub(super) extra_conds: Vec<Term>,
}

impl<'a> JetEnv<'a> {
    pub(super) const fn new(scope: &'a Assumptions) -> Self {
        Self {
            scope,
            extra_conds: Vec::new(),
        }
    }

    /// Removes cancelled negative-exponent witnesses from a coefficient term
    /// and records any emitted nonzero conditions for later simplification.
    fn clean_coeff(&mut self, term: Term, context: &mut Context) -> Result<Term> {
        if !term.has_negative_power() {
            return Ok(term);
        }
        let (clean, cond) = witness::remove_negative_exponents(&term, context)?;
        if domain::is_truth(&cond) != Some(true) {
            self.extra_conds.push(cond);
        }
        Ok(clean)
    }
}

/// Outcome of a `Jet` operation or expansion step.
#[derive(Clone, Debug)]
pub(super) enum JetOutcome {
    /// Produced a truncated Laurent series with proved remainder order.
    Ready(Jet),
    /// A cancellation or pole order exhausted the working truncation cap;
    /// lifting the working cap may succeed.
    NeedMoreOrder,
    /// Expansion cannot be proved (essential singularity, branch cut/point,
    /// hidden zero, real-path failure, or formal call).
    Unevaluated,
}

/// A truncated Laurent series $\sum_{k < \mathrm{order}} c_k t^k + O(t^{\mathrm{order}})$
/// storing only nonzero coefficients in ascending exponent order.
#[derive(Clone, Debug)]
pub(super) struct Jet {
    pub(super) terms: BTreeMap<i64, Term>,
    pub(super) order: i64,
}

impl Jet {
    /// Lowest exponent present in `self`, or `self.order` when empty.
    pub(super) fn valuation(&self) -> i64 {
        self.terms.first_key_value().map_or(self.order, |(&k, _)| k)
    }

    /// Truncates `self` to at most `order`, dropping terms with `k >= order`.
    pub(super) fn truncated(mut self, order: i64) -> Self {
        self.order = self.order.min(order);
        self.terms.retain(|&k, _| k < self.order);
        self
    }

    /// Checks all exponents, depths, and combined temporary storage of `self`.
    pub(super) fn check(&self, context: &mut Context) -> Result<()> {
        let mut total = Storage::ZERO;
        for (&k, term) in &self.terms {
            context.charge(SERIES_CHARGE)?;
            context.check_width_at(
                LimitField::Exponent,
                MAX_SERIES_POWER,
                Some(k.unsigned_abs()),
                None,
            )?;
            context.check(LimitField::Depth, term.depth())?;
            total = total
                .saturating_add(term.storage())
                .saturating_add(ENTRY_OVERHEAD);
            context.check_storage(total, LimitScope::Temporary)?;
        }
        Ok(())
    }

    /// Exact constant series `term` with `order = EXACT`.
    pub(super) fn constant(term: Term) -> Self {
        let mut terms = BTreeMap::new();
        if !is_exact_zero(&term) {
            terms.insert(0, term);
        }
        Self {
            terms,
            order: EXACT,
        }
    }

    /// Whether `self` is exact zero (`0` with `order = EXACT`).
    fn is_exact_zero(&self) -> bool {
        self.terms.is_empty() && self.order == EXACT
    }

    /// Whether `self` is an exact constant (`order = EXACT` and no `k != 0`).
    fn is_exact_constant(&self) -> bool {
        self.order == EXACT && self.terms.keys().all(|&k| k == 0)
    }

    /// Coefficient of $t^k$, or exact `0` if absent.
    pub(super) fn coefficient(&self, k: i64, context: &mut Context) -> Result<Term> {
        match self.terms.get(&k) {
            Some(term) => Ok(term.clone()),
            None => Term::number(Rational::from(0_i64), context),
        }
    }

    /// Negation `-self`.
    pub(super) fn negate(&self, env: &mut JetEnv<'_>, context: &mut Context) -> Result<Self> {
        let mut terms = BTreeMap::new();
        for (&k, term) in &self.terms {
            context.charge(SERIES_CHARGE)?;
            let neg = env.clean_coeff(term.negate(context)?, context)?;
            if !is_exact_zero(&neg) {
                terms.insert(k, neg);
            }
        }
        let out = Self {
            terms,
            order: self.order,
        };
        out.check(context)?;
        Ok(out)
    }

    /// Sum `self + other`, with `order = min(self.order, other.order)`.
    pub(super) fn add(
        &self,
        other: &Self,
        env: &mut JetEnv<'_>,
        context: &mut Context,
    ) -> Result<Self> {
        let order = self.order.min(other.order);
        let mut result = self.clone().truncated(order);
        for (&k, term) in &other.terms {
            if k >= order {
                continue;
            }
            context.charge(SERIES_CHARGE)?;
            let old = result.coefficient(k, context)?;
            let next = env.clean_coeff(Term::sum(&[old, term.clone()], context)?, context)?;
            if is_exact_zero(&next) {
                result.terms.remove(&k);
            } else {
                result.terms.insert(k, next);
            }
        }
        result.check(context)?;
        Ok(result)
    }

    /// Product `self * other` with exact valuation-aware order propagation:
    /// `order = min(self.order + v(other), other.order + v(self), cap)`.
    pub(super) fn multiply(
        &self,
        other: &Self,
        cap: i64,
        env: &mut JetEnv<'_>,
        context: &mut Context,
    ) -> Result<Self> {
        if self.is_exact_zero() || other.is_exact_zero() {
            return Ok(Self {
                terms: BTreeMap::new(),
                order: EXACT,
            });
        }
        let va = self.valuation();
        let vb = other.valuation();
        let ao = if self.order == EXACT {
            EXACT
        } else {
            self.order.saturating_add(vb)
        };
        let bo = if other.order == EXACT {
            EXACT
        } else {
            other.order.saturating_add(va)
        };
        let order = ao.min(bo).min(cap);
        let mut result = Self {
            terms: BTreeMap::new(),
            order,
        };
        let mut lost = false;
        for (&i, a) in &self.terms {
            for (&j, b) in &other.terms {
                context.charge(SERIES_CHARGE)?;
                let k = i.saturating_add(j);
                if k >= order {
                    lost = true;
                    continue;
                }
                context.check_width_at(
                    LimitField::Exponent,
                    MAX_SERIES_POWER,
                    Some(k.unsigned_abs()),
                    None,
                )?;
                let prod =
                    env.clean_coeff(Term::product(&[a.clone(), b.clone()], context)?, context)?;
                let old = result.coefficient(k, context)?;
                let sum = env.clean_coeff(Term::sum(&[old, prod], context)?, context)?;
                if is_exact_zero(&sum) {
                    result.terms.remove(&k);
                } else {
                    result.terms.insert(k, sum);
                }
            }
            result.check(context)?;
        }
        if self.order == EXACT && other.order == EXACT && !lost {
            result.order = EXACT;
        }
        result.check(context)?;
        Ok(result)
    }

    /// Reciprocal `1 / self` with hidden-zero gate on the leading coefficient
    /// and exact order propagation `order = min(self.order - 2 * v, cap)`.
    pub(super) fn inverse(
        &self,
        cap: i64,
        env: &mut JetEnv<'_>,
        context: &mut Context,
    ) -> Result<JetOutcome> {
        let Some((&v, a0)) = self.terms.first_key_value() else {
            return Ok(if self.order == EXACT {
                JetOutcome::Unevaluated
            } else {
                JetOutcome::NeedMoreOrder
            });
        };
        if !proved_nonzero(a0, env.scope, context)? {
            return Ok(JetOutcome::Unevaluated);
        }
        let neg_v = v
            .checked_neg()
            .ok_or_else(|| domain::internal("series valuation overflow during inversion"))?;
        context.check_width_at(
            LimitField::Exponent,
            MAX_SERIES_POWER,
            Some(neg_v.unsigned_abs()),
            None,
        )?;

        let b0 = env.clean_coeff(a0.power(-1, context)?, context)?;
        if self.order == EXACT && self.terms.len() == 1 {
            if neg_v < cap {
                let mut terms = BTreeMap::new();
                if !is_exact_zero(&b0) {
                    terms.insert(neg_v, b0);
                }
                let out = Self {
                    terms,
                    order: EXACT,
                };
                out.check(context)?;
                return Ok(JetOutcome::Ready(out));
            }
            return Ok(JetOutcome::Ready(Self {
                terms: BTreeMap::new(),
                order: cap,
            }));
        }

        let inv_order = if self.order == EXACT {
            cap
        } else {
            self.order.saturating_sub(2_i64.saturating_mul(v)).min(cap)
        };
        let mut result = Self {
            terms: BTreeMap::new(),
            order: inv_order,
        };
        if neg_v < inv_order && !is_exact_zero(&b0) {
            result.terms.insert(neg_v, b0.clone());
        }
        let steps = inv_order.saturating_add(v);
        if steps > 1 {
            let mut n = 1_i64;
            while n < steps {
                context.charge(SERIES_CHARGE)?;
                let mut acc_terms: Vec<Term> = Vec::new();
                let lo = v.saturating_add(1);
                let hi = v.saturating_add(n);
                for (&k, g_k) in self.terms.range(lo..=hi) {
                    context.charge(SERIES_CHARGE)?;
                    let r_idx = n.saturating_sub(k);
                    if let Some(r_coeff) = result.terms.get(&r_idx) {
                        let prod = env.clean_coeff(
                            Term::product(&[g_k.clone(), r_coeff.clone()], context)?,
                            context,
                        )?;
                        acc_terms.push(prod);
                    }
                }
                if !acc_terms.is_empty() {
                    let sum = env.clean_coeff(Term::sum(&acc_terms, context)?, context)?;
                    if !is_exact_zero(&sum) {
                        let neg_sum = sum.negate(context)?;
                        let coeff = env.clean_coeff(
                            Term::product(&[b0.clone(), neg_sum], context)?,
                            context,
                        )?;
                        let exp = n.saturating_sub(v);
                        context.check_width_at(
                            LimitField::Exponent,
                            MAX_SERIES_POWER,
                            Some(exp.unsigned_abs()),
                            None,
                        )?;
                        if !is_exact_zero(&coeff) {
                            result.terms.insert(exp, coeff);
                        }
                    }
                }
                result.check(context)?;
                n += 1;
            }
        }
        result.check(context)?;
        Ok(JetOutcome::Ready(result))
    }

    /// Integer power `self^exponent` via binary exponentiation.
    pub(super) fn power(
        &self,
        exponent: i64,
        cap: i64,
        env: &mut JetEnv<'_>,
        context: &mut Context,
    ) -> Result<JetOutcome> {
        context.check_width_at(
            LimitField::Exponent,
            MAX_SERIES_POWER,
            Some(exponent.unsigned_abs()),
            None,
        )?;
        if exponent == 0 {
            let one = Term::number(Rational::from(1_i64), context)?;
            return Ok(JetOutcome::Ready(Self::constant(one)));
        }
        let mut base = if exponent < 0 {
            match self.inverse(cap, env, context)? {
                JetOutcome::Ready(inv) => inv,
                other => return Ok(other),
            }
        } else {
            self.clone()
        };
        let one = Term::number(Rational::from(1_i64), context)?;
        let mut result = Self::constant(one);
        let mut remaining = exponent.unsigned_abs();
        while remaining > 0 {
            context.charge(SERIES_CHARGE)?;
            if remaining & 1 == 1 {
                result = result.multiply(&base, cap, env, context)?;
            }
            remaining >>= 1;
            if remaining > 0 {
                base = base.multiply(&base, cap, env, context)?;
            }
        }
        Ok(JetOutcome::Ready(result))
    }

    /// Termwise formal derivative $d/dt$.
    pub(super) fn derivative(&self, env: &mut JetEnv<'_>, context: &mut Context) -> Result<Self> {
        let mut terms = BTreeMap::new();
        for (&k, coeff) in &self.terms {
            context.charge(SERIES_CHARGE)?;
            if k == 0 {
                continue;
            }
            let next_k = k.saturating_sub(1);
            context.check_width_at(
                LimitField::Exponent,
                MAX_SERIES_POWER,
                Some(next_k.unsigned_abs()),
                None,
            )?;
            let k_term = Term::number(Rational::from(k), context)?;
            let scaled =
                env.clean_coeff(Term::product(&[k_term, coeff.clone()], context)?, context)?;
            if !is_exact_zero(&scaled) {
                terms.insert(next_k, scaled);
            }
        }
        let order = if self.order == EXACT {
            EXACT
        } else {
            self.order.saturating_sub(1)
        };
        let out = Self { terms, order };
        out.check(context)?;
        Ok(out)
    }

    /// Termwise formal integral of a non-negative-power series anchored at
    /// constant term `c0`, capped to `target_order`.
    pub(super) fn integrate(
        &self,
        c0: Term,
        target_order: i64,
        env: &mut JetEnv<'_>,
        context: &mut Context,
    ) -> Result<Self> {
        let order = if self.order == EXACT {
            target_order
        } else {
            self.order.saturating_add(1).min(target_order)
        };
        let mut result = Self::constant(c0).truncated(order);
        for (&k, coeff) in &self.terms {
            context.charge(SERIES_CHARGE)?;
            if k < 0 {
                return Err(domain::internal(
                    "formal series integration encountered negative exponent",
                ));
            }
            let next_k = k.saturating_add(1);
            if next_k >= order {
                continue;
            }
            context.check_width_at(
                LimitField::Exponent,
                MAX_SERIES_POWER,
                Some(next_k.unsigned_abs()),
                None,
            )?;
            let inv_next = Rational::new(Integer::from(1_i64), Integer::from(next_k), context)?;
            let factor = Term::number(inv_next, context)?;
            let scaled =
                env.clean_coeff(Term::product(&[factor, coeff.clone()], context)?, context)?;
            if !is_exact_zero(&scaled) {
                result.terms.insert(next_k, scaled);
            }
        }
        result.check(context)?;
        Ok(result)
    }
}

// ---------------------------------------------------------------------------
// Analytic composition helpers (non-recursive, operating on `Jet`)

/// Computes $\exp(u)$ via the recurrence $k f_k = \sum_{j=1}^k j u_j f_{k-j}$.
pub(super) fn exp_jet(
    u: &Jet,
    cap: i64,
    env: &mut JetEnv<'_>,
    context: &mut Context,
) -> Result<Jet> {
    let u0 = u.coefficient(0, context)?;
    let f0 = call_registered(FunctionId::Exp, std::slice::from_ref(&u0), context)?;
    if u.is_exact_constant() {
        return Ok(Jet::constant(f0));
    }
    let out_order = u.order.min(cap);
    let mut s = Jet::constant(f0).truncated(out_order);
    let mut k = 1_i64;
    while k < out_order {
        context.charge(SERIES_CHARGE)?;
        let mut acc: Vec<Term> = Vec::new();
        for (&j, u_j) in u.terms.range(1..=k) {
            context.charge(SERIES_CHARGE)?;
            if let Some(prev) = s.terms.get(&(k - j)) {
                let j_term = Term::number(Rational::from(j), context)?;
                let prod = env.clean_coeff(
                    Term::product(&[j_term, u_j.clone(), prev.clone()], context)?,
                    context,
                )?;
                acc.push(prod);
            }
        }
        if !acc.is_empty() {
            let sum = env.clean_coeff(Term::sum(&acc, context)?, context)?;
            if !is_exact_zero(&sum) {
                let inv_k = Rational::new(Integer::from(1_i64), Integer::from(k), context)?;
                let factor = Term::number(inv_k, context)?;
                let next = env.clean_coeff(Term::product(&[factor, sum], context)?, context)?;
                if !is_exact_zero(&next) {
                    s.terms.insert(k, next);
                }
            }
        }
        s.check(context)?;
        k += 1;
    }
    Ok(s)
}

/// Computes $(\sin(u), \cos(u))$ via the coupled recurrences
/// $s' = u' c$ and $c' = -u' s$.
pub(super) fn sin_cos_jets(
    u: &Jet,
    cap: i64,
    env: &mut JetEnv<'_>,
    context: &mut Context,
) -> Result<(Jet, Jet)> {
    let u0 = u.coefficient(0, context)?;
    let s0 = call_registered(FunctionId::Sin, std::slice::from_ref(&u0), context)?;
    let c0 = call_registered(FunctionId::Cos, std::slice::from_ref(&u0), context)?;
    if u.is_exact_constant() {
        return Ok((Jet::constant(s0), Jet::constant(c0)));
    }
    let out_order = u.order.min(cap);
    let mut s = Jet::constant(s0).truncated(out_order);
    let mut c = Jet::constant(c0).truncated(out_order);
    let mut k = 1_i64;
    while k < out_order {
        context.charge(SERIES_CHARGE)?;
        let mut s_acc: Vec<Term> = Vec::new();
        let mut c_acc: Vec<Term> = Vec::new();
        for (&j, u_j) in u.terms.range(1..=k) {
            context.charge(SERIES_CHARGE)?;
            let j_term = Term::number(Rational::from(j), context)?;
            if let Some(prev_c) = c.terms.get(&(k - j)) {
                let prod = env.clean_coeff(
                    Term::product(&[j_term.clone(), u_j.clone(), prev_c.clone()], context)?,
                    context,
                )?;
                s_acc.push(prod);
            }
            if let Some(prev_s) = s.terms.get(&(k - j)) {
                let prod = env.clean_coeff(
                    Term::product(&[j_term, u_j.clone(), prev_s.clone()], context)?,
                    context,
                )?;
                c_acc.push(prod);
            }
        }
        let inv_k = Rational::new(Integer::from(1_i64), Integer::from(k), context)?;
        if !s_acc.is_empty() {
            let sum = env.clean_coeff(Term::sum(&s_acc, context)?, context)?;
            if !is_exact_zero(&sum) {
                let factor = Term::number(inv_k.clone(), context)?;
                let next = env.clean_coeff(Term::product(&[factor, sum], context)?, context)?;
                if !is_exact_zero(&next) {
                    s.terms.insert(k, next);
                }
            }
        }
        if !c_acc.is_empty() {
            let sum = env.clean_coeff(Term::sum(&c_acc, context)?, context)?;
            if !is_exact_zero(&sum) {
                let neg_inv_k = inv_k.negate(context)?;
                let factor = Term::number(neg_inv_k, context)?;
                let next = env.clean_coeff(Term::product(&[factor, sum], context)?, context)?;
                if !is_exact_zero(&next) {
                    c.terms.insert(k, next);
                }
            }
        }
        s.check(context)?;
        c.check(context)?;
        k += 1;
    }
    Ok((s, c))
}

/// Computes $\log(u)$ anchored at $\log(u_0)$ plus the integral of $u' / u$.
/// Caller must have verified that $u_0$ is off the principal branch cut.
fn log_jet(u: &Jet, cap: i64, env: &mut JetEnv<'_>, context: &mut Context) -> Result<JetOutcome> {
    let u0 = u.coefficient(0, context)?;
    let f0 = call_registered(FunctionId::Log, std::slice::from_ref(&u0), context)?;
    if u.is_exact_constant() {
        return Ok(JetOutcome::Ready(Jet::constant(f0)));
    }
    let inv_u = match u.inverse(cap, env, context)? {
        JetOutcome::Ready(inv) => inv,
        other => return Ok(other),
    };
    let du = u.derivative(env, context)?;
    let integrand = du.multiply(&inv_u, cap, env, context)?;
    let target_order = u.order.min(cap);
    Ok(JetOutcome::Ready(integrand.integrate(
        f0,
        target_order,
        env,
        context,
    )?))
}

/// Computes the principal $n$-th root $u^{1/n}$ anchored at `f0` by factoring
/// out `u0`: `f0 * exp(log(u / u0) / n)`, so `log(w)` has constant term `0`
/// and `exp(log(w) / n)` has constant term `1` without relying on `refine`.
/// Caller must have verified that $u_0$ is off the principal branch cut.
fn root_jet(
    u: &Jet,
    f0: Term,
    degree: u64,
    cap: i64,
    env: &mut JetEnv<'_>,
    context: &mut Context,
) -> Result<JetOutcome> {
    if u.is_exact_constant() {
        return Ok(JetOutcome::Ready(Jet::constant(f0)));
    }
    let u0 = u.coefficient(0, context)?;
    if !proved_nonzero(&u0, env.scope, context)? {
        return Ok(JetOutcome::Unevaluated);
    }
    let inv_u0 = env.clean_coeff(u0.power(-1, context)?, context)?;
    let one = Term::number(Rational::from(1_i64), context)?;
    let mut w_terms = BTreeMap::new();
    w_terms.insert(0, one);
    for (&k, u_k) in u.terms.range(1..) {
        context.charge(SERIES_CHARGE)?;
        let scaled = env.clean_coeff(
            Term::product(&[u_k.clone(), inv_u0.clone()], context)?,
            context,
        )?;
        if !is_exact_zero(&scaled) {
            w_terms.insert(k, scaled);
        }
    }
    let w = Jet {
        terms: w_terms,
        order: u.order,
    };
    w.check(context)?;

    let log_w = match log_jet(&w, cap, env, context)? {
        JetOutcome::Ready(j) => j,
        other => return Ok(other),
    };
    let deg_i64 = i64::try_from(degree)
        .map_err(|_| domain::internal("root degree exceeds i64 after limit check"))?;
    let inv_n = Rational::new(Integer::from(1_i64), Integer::from(deg_i64), context)?;
    let scaled = log_w.multiply(
        &Jet::constant(Term::number(inv_n, context)?),
        cap,
        env,
        context,
    )?;
    let g = exp_jet(&scaled, cap, env, context)?;
    Ok(JetOutcome::Ready(
        Jet::constant(f0).multiply(&g, cap, env, context)?,
    ))
}

/// Checks whether a real-path function (`FunctionSupport::Real`) satisfies all
/// real-path prerequisites: `variable`, `center`, `operand_term`, and every
/// coefficient of `u` must be proved `Real` under `scope`.
fn real_path_holds(
    var_term: &Term,
    center: &Term,
    operand_term: &Term,
    u: &Jet,
    scope: &Assumptions,
    context: &mut Context,
) -> Result<bool> {
    if scope.query(var_term, Property::Real, context)? != (Truth::True, Evidence::Proved) {
        return Ok(false);
    }
    if scope.query(center, Property::Real, context)? != (Truth::True, Evidence::Proved) {
        return Ok(false);
    }
    if scope.query(operand_term, Property::Real, context)? != (Truth::True, Evidence::Proved) {
        return Ok(false);
    }
    for coeff in u.terms.values() {
        context.charge(SERIES_CHARGE)?;
        if scope.query(coeff, Property::Real, context)? != (Truth::True, Evidence::Proved) {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Dispatches a registered function call on operand series `u`, strictly
/// through `registry::items(id)` via [`read_series_slots`] and
/// [`read_pole_expansion`].
#[allow(
    clippy::too_many_arguments,
    reason = "explicit context parameters avoid bundling mutable request state into closures or globals"
)]
fn expand_registered_call(
    id: FunctionId,
    variable: &str,
    var_term: &Term,
    center: &Term,
    operand_term: &Term,
    degree_term: Option<&Term>,
    u: Jet,
    cap: i64,
    env: &mut JetEnv<'_>,
    context: &mut Context,
) -> Result<JetOutcome> {
    let (expansion_slot, support_slot, cut_slot, analyticity_slot) = read_series_slots(id);

    // Every registered expansion method requires a non-negative operand
    // valuation (negative valuation yields an essential singularity or branch)
    // and at least a constant term.
    if u.valuation() < 0 {
        return Ok(JetOutcome::Unevaluated);
    }
    if u.order <= 0 {
        return Ok(JetOutcome::NeedMoreOrder);
    }

    // Real-path support and analyticity gate (`asin`, `acos`, `atan`, `abs`).
    let requires_real_path = match (support_slot, analyticity_slot) {
        (FunctionSupport::Empty, _) | (_, FunctionAnalyticity::Empty) => {
            return Err(domain::internal(
                "function registry record has empty support or analyticity slot",
            ));
        }
        (FunctionSupport::Real, _)
        | (
            _,
            FunctionAnalyticity::NotAnalytic
            | FunctionAnalyticity::RealAnalyticOnOpenUnitInterval
            | FunctionAnalyticity::RealAnalyticOnReals,
        ) => true,
        (
            FunctionSupport::Complex,
            FunctionAnalyticity::Entire
            | FunctionAnalyticity::Meromorphic
            | FunctionAnalyticity::OffCut,
        ) => false,
    };
    if requires_real_path
        && !real_path_holds(var_term, center, operand_term, &u, env.scope, context)?
    {
        return Ok(JetOutcome::Unevaluated);
    }

    // Resolve optional `rootn` degree before checking branch cuts.
    let root_degree = if let Some(deg_term) = degree_term {
        if depends_on_variable(deg_term, variable, context)? {
            return Ok(JetOutcome::Unevaluated);
        }
        match classify_literal_positive_degree(deg_term) {
            Some(LiteralPositiveDegree::One) => Some(1_u64),
            Some(LiteralPositiveDegree::Small(n)) => {
                context.check_width_at(LimitField::Exponent, MAX_SERIES_POWER, Some(n), None)?;
                Some(n)
            }
            Some(LiteralPositiveDegree::ExceedsU64) => {
                context.check_width_at(LimitField::Exponent, MAX_SERIES_POWER, None, None)?;
                return Err(domain::internal(
                    "exceeded exponent width did not fail limit check",
                ));
            }
            None => return Ok(JetOutcome::Unevaluated),
        }
    } else {
        None
    };

    let u0 = u.coefficient(0, context)?;

    // Branch-cut gate (`log`, `sqrt`, `rootn` with degree >= 2).
    let has_cut = match cut_slot {
        FunctionCut::Empty => {
            return Err(domain::internal(
                "function registry record has empty cut slot",
            ));
        }
        FunctionCut::NoCut => false,
        FunctionCut::Logarithm | FunctionCut::Root => true,
        FunctionCut::RootFromDegreeTwo => !matches!(root_degree, Some(1)),
    };
    if has_cut && !is_off_cut(&u0, env.scope, context)? {
        return Ok(JetOutcome::Unevaluated);
    }

    match expansion_slot {
        FunctionExpansion::Empty => Err(domain::internal(
            "function registry record has empty expansion slot",
        )),
        FunctionExpansion::ExponentialRecurrence => {
            Ok(JetOutcome::Ready(exp_jet(&u, cap, env, context)?))
        }
        FunctionExpansion::SineRecurrence => {
            let (s, _) = sin_cos_jets(&u, cap, env, context)?;
            Ok(JetOutcome::Ready(s))
        }
        FunctionExpansion::CosineRecurrence => {
            let (_, c) = sin_cos_jets(&u, cap, env, context)?;
            Ok(JetOutcome::Ready(c))
        }
        FunctionExpansion::TangentQuotient => {
            let c0 = call_registered(FunctionId::Cos, std::slice::from_ref(&u0), context)?;
            if is_exact_zero(&c0) {
                match read_pole_expansion(id) {
                    FunctionPoleExpansion::TangentQuotient => {}
                    FunctionPoleExpansion::NoPoles => return Ok(JetOutcome::Unevaluated),
                    FunctionPoleExpansion::Empty => {
                        return Err(domain::internal(
                            "function registry record has empty pole expansion slot",
                        ));
                    }
                }
                let (s, c) = sin_cos_jets(&u, cap, env, context)?;
                let inv_c = match c.inverse(cap, env, context)? {
                    JetOutcome::Ready(inv) => inv,
                    other => return Ok(other),
                };
                Ok(JetOutcome::Ready(s.multiply(&inv_c, cap, env, context)?))
            } else if proved_nonzero(&c0, env.scope, context)? {
                if u.is_exact_constant() {
                    let f0 = call_registered(id, std::slice::from_ref(&u0), context)?;
                    return Ok(JetOutcome::Ready(Jet::constant(f0)));
                }
                let (s, c) = sin_cos_jets(&u, cap, env, context)?;
                let inv_c = match c.inverse(cap, env, context)? {
                    JetOutcome::Ready(inv) => inv,
                    other => return Ok(other),
                };
                Ok(JetOutcome::Ready(s.multiply(&inv_c, cap, env, context)?))
            } else {
                Ok(JetOutcome::Unevaluated)
            }
        }
        FunctionExpansion::LogarithmIntegral => log_jet(&u, cap, env, context),
        FunctionExpansion::RootComposition => {
            let degree = root_degree.unwrap_or(2);
            if degree == 1 {
                return Ok(JetOutcome::Ready(u));
            }
            let f0 = if let Some(deg_term) = degree_term {
                call_registered(id, &[u0, deg_term.clone()], context)?
            } else {
                call_registered(id, std::slice::from_ref(&u0), context)?
            };
            root_jet(&u, f0, degree, cap, env, context)
        }
        FunctionExpansion::ArcsineIntegral | FunctionExpansion::ArccosineIntegral => {
            if !is_in_open_unit_interval(&u0, env.scope, context)? {
                return Ok(JetOutcome::Unevaluated);
            }
            let f0 = call_registered(id, std::slice::from_ref(&u0), context)?;
            if u.is_exact_constant() {
                return Ok(JetOutcome::Ready(Jet::constant(f0)));
            }
            let one = Term::number(Rational::from(1_i64), context)?;
            let u2 = u.multiply(&u, cap, env, context)?;
            let neg_u2 = u2.negate(env, context)?;
            let one_minus_u2 = Jet::constant(one).add(&neg_u2, env, context)?;
            let rad_u0 = one_minus_u2.coefficient(0, context)?;
            if !is_off_cut(&rad_u0, env.scope, context)? {
                return Ok(JetOutcome::Unevaluated);
            }
            let rad_f0 = call_registered(FunctionId::Sqrt, std::slice::from_ref(&rad_u0), context)?;
            let rad = match root_jet(&one_minus_u2, rad_f0, 2, cap, env, context)? {
                JetOutcome::Ready(j) => j,
                other => return Ok(other),
            };
            let inv_rad = match rad.inverse(cap, env, context)? {
                JetOutcome::Ready(j) => j,
                other => return Ok(other),
            };
            let du = u.derivative(env, context)?;
            let signed_du = if matches!(expansion_slot, FunctionExpansion::ArccosineIntegral) {
                du.negate(env, context)?
            } else {
                du
            };
            let integrand = signed_du.multiply(&inv_rad, cap, env, context)?;
            let target_order = u.order.min(cap);
            Ok(JetOutcome::Ready(integrand.integrate(
                f0,
                target_order,
                env,
                context,
            )?))
        }
        FunctionExpansion::ArctangentIntegral => {
            let f0 = call_registered(id, std::slice::from_ref(&u0), context)?;
            if u.is_exact_constant() {
                return Ok(JetOutcome::Ready(Jet::constant(f0)));
            }
            let one = Term::number(Rational::from(1_i64), context)?;
            let u2 = u.multiply(&u, cap, env, context)?;
            let one_plus_u2 = Jet::constant(one).add(&u2, env, context)?;
            let inv = match one_plus_u2.inverse(cap, env, context)? {
                JetOutcome::Ready(j) => j,
                other => return Ok(other),
            };
            let du = u.derivative(env, context)?;
            let integrand = du.multiply(&inv, cap, env, context)?;
            let target_order = u.order.min(cap);
            Ok(JetOutcome::Ready(integrand.integrate(
                f0,
                target_order,
                env,
                context,
            )?))
        }
        FunctionExpansion::ModulusSign => {
            if env.scope.query(&u0, Property::Positive, context)? == (Truth::True, Evidence::Proved)
            {
                Ok(JetOutcome::Ready(u))
            } else if env.scope.query(&u0, Property::Negative, context)?
                == (Truth::True, Evidence::Proved)
            {
                Ok(JetOutcome::Ready(u.negate(env, context)?))
            } else {
                Ok(JetOutcome::Unevaluated)
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Iterative expression-to-Jet evaluator (zero native recursion)

/// One step on the explicit heap stack of [`expand_term`].
enum ExpandStep<'a> {
    Visit(&'a Term),
    FinishSum {
        constant: &'a Rational,
        coeffs: &'a [Rational],
    },
    FinishProduct {
        coeff: &'a Rational,
        count: usize,
    },
    FinishPower {
        exponent: i64,
    },
    FinishRegisteredCall {
        id: FunctionId,
        operand_term: &'a Term,
        degree_term: Option<&'a Term>,
    },
}

/// Iteratively expands `root` around `center` in `variable` up to working cap
/// `cap` using an explicit heap stack with zero native recursion.
#[allow(
    clippy::too_many_arguments,
    reason = "explicit context parameters avoid bundling mutable request state into closures or globals"
)]
fn expand_term(
    root: &Term,
    variable: &str,
    var_term: &Term,
    center: &Term,
    center_has_formal: bool,
    cap: i64,
    env: &mut JetEnv<'_>,
    context: &mut Context,
) -> Result<JetOutcome> {
    let mut steps = vec![ExpandStep::Visit(root)];
    let mut results: Vec<JetOutcome> = Vec::new();

    while let Some(step) = steps.pop() {
        context.charge(SERIES_CHARGE)?;
        match step {
            ExpandStep::Visit(node) => {
                match node.kind() {
                    TermKind::Number | TermKind::Constant => {
                        results.push(JetOutcome::Ready(Jet::constant(node.clone())));
                        continue;
                    }
                    TermKind::Condition => {
                        return Err(domain::internal("cannot expand a condition term"));
                    }
                    TermKind::Symbol => {
                        let Some(name) = node.as_symbol() else {
                            return Err(domain::internal("symbol term without name"));
                        };
                        if name == variable {
                            if center_has_formal {
                                return Ok(JetOutcome::Unevaluated);
                            }
                            if cap == 0 {
                                results.push(JetOutcome::Ready(Jet {
                                    terms: BTreeMap::new(),
                                    order: 0,
                                }));
                            } else {
                                let mut terms = BTreeMap::new();
                                if !is_exact_zero(center) {
                                    terms.insert(0, center.clone());
                                }
                                terms.insert(1, Term::number(Rational::from(1_i64), context)?);
                                let jet = Jet {
                                    terms,
                                    order: EXACT,
                                };
                                jet.check(context)?;
                                results.push(JetOutcome::Ready(jet));
                            }
                        } else {
                            results.push(JetOutcome::Ready(Jet::constant(node.clone())));
                        }
                        continue;
                    }
                    TermKind::Sum | TermKind::Product | TermKind::Power | TermKind::Call => {}
                }

                // Short-circuit subterms independent of `variable` once verified
                // free of formal calls.
                if !depends_on_variable(node, variable, context)? {
                    if contains_formal(node, context)? {
                        return Ok(JetOutcome::Unevaluated);
                    }
                    results.push(JetOutcome::Ready(Jet::constant(node.clone())));
                    continue;
                }

                match node.kind() {
                    TermKind::Sum => {
                        let Some((constant, coeffs, cores)) = node.as_sum() else {
                            return Err(domain::internal("sum term without parts"));
                        };
                        if coeffs.len() != cores.len() {
                            return Err(domain::internal(
                                "sum coefficients and cores differ in length",
                            ));
                        }
                        steps.push(ExpandStep::FinishSum { constant, coeffs });
                        for core in cores.iter().rev() {
                            steps.push(ExpandStep::Visit(core));
                        }
                    }
                    TermKind::Product => {
                        let Some((coeff, factors)) = node.as_product() else {
                            return Err(domain::internal("product term without parts"));
                        };
                        steps.push(ExpandStep::FinishProduct {
                            coeff,
                            count: factors.len(),
                        });
                        for factor in factors.iter().rev() {
                            steps.push(ExpandStep::Visit(factor));
                        }
                    }
                    TermKind::Power => {
                        let Some((base, exponent)) = node.as_power() else {
                            return Err(domain::internal("power term without parts"));
                        };
                        steps.push(ExpandStep::FinishPower { exponent });
                        steps.push(ExpandStep::Visit(base));
                    }
                    TermKind::Call => match node.call_class() {
                        Some(CallClass::Formal) => return Ok(JetOutcome::Unevaluated),
                        Some(CallClass::Registered) => {
                            let Some(head) = node.as_call() else {
                                return Err(domain::internal("registered call without head"));
                            };
                            let Some(id) = registry::lookup(head.as_bytes()) else {
                                return Err(domain::internal(
                                    "registered call head missing from registry",
                                ));
                            };
                            let record = registry::record(id);
                            let args = node.children();
                            let operand = role_arg(&record, args, FunctionRole::Operand)?;
                            let degree = optional_role_arg(&record, args, FunctionRole::Degree)?;
                            steps.push(ExpandStep::FinishRegisteredCall {
                                id,
                                operand_term: operand,
                                degree_term: degree,
                            });
                            steps.push(ExpandStep::Visit(operand));
                        }
                        None => return Err(domain::internal("call term without call class")),
                    },
                    TermKind::Number
                    | TermKind::Constant
                    | TermKind::Symbol
                    | TermKind::Condition => {
                        return Err(domain::internal("unreachable leaf kind in expand_term"));
                    }
                }
            }
            ExpandStep::FinishSum { constant, coeffs } => {
                let count = coeffs.len();
                let children = pop_outcomes(&mut results, count)?;
                let mut need_more = false;
                for outcome in &children {
                    match outcome {
                        JetOutcome::Unevaluated => return Ok(JetOutcome::Unevaluated),
                        JetOutcome::NeedMoreOrder => need_more = true,
                        JetOutcome::Ready(_) => {}
                    }
                }
                if need_more {
                    results.push(JetOutcome::NeedMoreOrder);
                    continue;
                }
                let mut acc = Jet::constant(Term::number(constant.clone(), context)?);
                for (coeff, outcome) in coeffs.iter().zip(children) {
                    let JetOutcome::Ready(core_jet) = outcome else {
                        return Err(domain::internal("non-ready outcome in FinishSum"));
                    };
                    let scaled = Jet::constant(Term::number(coeff.clone(), context)?)
                        .multiply(&core_jet, cap, env, context)?;
                    acc = acc.add(&scaled, env, context)?;
                }
                results.push(JetOutcome::Ready(acc));
            }
            ExpandStep::FinishProduct { coeff, count } => {
                let children = pop_outcomes(&mut results, count)?;
                let mut need_more = false;
                for outcome in &children {
                    match outcome {
                        JetOutcome::Unevaluated => return Ok(JetOutcome::Unevaluated),
                        JetOutcome::NeedMoreOrder => need_more = true,
                        JetOutcome::Ready(_) => {}
                    }
                }
                if need_more {
                    results.push(JetOutcome::NeedMoreOrder);
                    continue;
                }
                let mut acc = Jet::constant(Term::number(coeff.clone(), context)?);
                for outcome in children {
                    let JetOutcome::Ready(factor_jet) = outcome else {
                        return Err(domain::internal("non-ready outcome in FinishProduct"));
                    };
                    acc = acc.multiply(&factor_jet, cap, env, context)?;
                }
                results.push(JetOutcome::Ready(acc));
            }
            ExpandStep::FinishPower { exponent } => {
                let Some(base_outcome) = results.pop() else {
                    return Err(domain::internal("underflow on series stack in FinishPower"));
                };
                match base_outcome {
                    JetOutcome::Unevaluated => return Ok(JetOutcome::Unevaluated),
                    JetOutcome::NeedMoreOrder => results.push(JetOutcome::NeedMoreOrder),
                    JetOutcome::Ready(base_jet) => {
                        let out = base_jet.power(exponent, cap, env, context)?;
                        if matches!(out, JetOutcome::Unevaluated) {
                            return Ok(JetOutcome::Unevaluated);
                        }
                        results.push(out);
                    }
                }
            }
            ExpandStep::FinishRegisteredCall {
                id,
                operand_term,
                degree_term,
            } => {
                let Some(op_outcome) = results.pop() else {
                    return Err(domain::internal(
                        "underflow on series stack in FinishRegisteredCall",
                    ));
                };
                match op_outcome {
                    JetOutcome::Unevaluated => return Ok(JetOutcome::Unevaluated),
                    JetOutcome::NeedMoreOrder => results.push(JetOutcome::NeedMoreOrder),
                    JetOutcome::Ready(u) => {
                        let out = expand_registered_call(
                            id,
                            variable,
                            var_term,
                            center,
                            operand_term,
                            degree_term,
                            u,
                            cap,
                            env,
                            context,
                        )?;
                        if matches!(out, JetOutcome::Unevaluated) {
                            return Ok(JetOutcome::Unevaluated);
                        }
                        results.push(out);
                    }
                }
            }
        }
    }

    if results.len() != 1 {
        return Err(domain::internal(
            "series expansion stack did not produce a single root outcome",
        ));
    }
    results
        .pop()
        .ok_or_else(|| domain::internal("missing root outcome on series stack"))
}

/// Pops `count` [`JetOutcome`] values preserving left-to-right order.
fn pop_outcomes(results: &mut Vec<JetOutcome>, count: usize) -> Result<Vec<JetOutcome>> {
    if results.len() < count {
        return Err(domain::internal("underflow on series expansion stack"));
    }
    let start = results.len() - count;
    Ok(results.drain(start..).collect())
}

// ---------------------------------------------------------------------------
// Public entry worker for `FunctionValue::series`

/// The coefficients without their exponents.
fn terms_of(coefficients: &[(i64, Term)]) -> Vec<Term> {
    coefficients.iter().map(|(_, term)| term.clone()).collect()
}

/// The bases of the negative powers that `written` writes and `shown` does not.
fn unshown_bases(written: &[Term], shown: &[Term], context: &mut Context) -> Result<Vec<Term>> {
    let written = witness::strict_negative_bases(written, context)?;
    if written.is_empty() {
        return Ok(written);
    }
    let shown = witness::strict_negative_bases(shown, context)?;
    witness::subtract_sorted_terms(&written, &shown, context)
}

/// `condition` joined with `base != 0` for each of `bases`.
fn with_nonzero_bases(condition: Term, bases: &[Term], context: &mut Context) -> Result<Term> {
    if bases.is_empty() {
        return Ok(condition);
    }
    let mut parts = vec![condition];
    parts.extend(domain::nonzero_conditions(bases, context)?);
    domain::conjoin(&parts, context)
}

/// The bases without `variable` of the negative powers that `term` writes and no
/// coefficient writes.
///
/// A base that holds `variable` needs no condition: the expansion has proved that
/// its leading coefficient is not 0. A term with coefficients holds no formal
/// call, so that each such power is at a strict position.
fn hidden_poles(
    term: &Term,
    coefficients: &[(i64, Term)],
    variable: &str,
    context: &mut Context,
) -> Result<Vec<Term>> {
    if !term.has_negative_power() {
        return Ok(Vec::new());
    }
    let mut hidden = Vec::new();
    let written = std::slice::from_ref(term);
    for base in unshown_bases(written, &terms_of(coefficients), context)? {
        if !depends_on_variable(&base, variable, context)? {
            hidden.push(base);
        }
    }
    Ok(hidden)
}

/// Expands `value` around `center` in `variable` up to remainder order `order`.
pub(super) fn series(
    value: &FunctionValue,
    variable: &str,
    center: &Term,
    order: u64,
    context: &mut Context,
) -> Result<SeriesExpansion> {
    context.charge(SERIES_CHARGE)?;
    crate::term::check_name(variable)?;
    if center.is_condition() {
        return Err(Error::new(
            FaultKind::Syntax,
            None,
            "series center must be a value term",
        ));
    }
    if center.has_free_symbol(context)? {
        return Err(Error::new(
            FaultKind::UnknownSymbol,
            None,
            "series center must not contain free symbols",
        ));
    }
    context.check_width_at(LimitField::Exponent, MAX_SERIES_POWER, Some(order), None)?;

    let scope = value.assumptions();
    let (expanded_term, base_cond) = witness::separate_witnesses(value, context)?;
    let simplified_cond = refine::simplify_condition_only(&base_cond, scope, context)?;
    if domain::is_truth(&simplified_cond) == Some(false) {
        return Err(Error::new(
            FaultKind::OutsideDomain,
            None,
            "the domain condition is false before series expansion",
        ));
    }

    let var_term = Term::symbol(variable, context)?;
    let center_has_formal = contains_formal(center, context)?;

    let target =
        i64::try_from(order).map_err(|_| domain::internal("validated series order exceeds i64"))?;
    let max_cap_u64 = context.limits().max_exponent.min(MAX_SERIES_POWER);
    let max_cap = i64::try_from(max_cap_u64)
        .map_err(|_| domain::internal("bounded max_exponent exceeds i64"))?;
    let mut cap = target.saturating_add(2).max(2).min(max_cap);
    let mut env = JetEnv::new(scope);

    loop {
        context.charge(SERIES_CHARGE)?;
        env.extra_conds.clear();
        let outcome = expand_term(
            &expanded_term,
            variable,
            &var_term,
            center,
            center_has_formal,
            cap,
            &mut env,
            context,
        )?;
        match outcome {
            JetOutcome::Unevaluated => {
                let result = SeriesExpansion {
                    source: value.clone(),
                    variable: String::from(variable),
                    center: center.clone(),
                    order,
                    coefficients: None,
                    condition: refine::with_written_poles(
                        &simplified_cond,
                        &expanded_term,
                        context,
                    )?,
                    assumptions: scope.clone(),
                };
                context.check_storage(result.storage(), LimitScope::Value)?;
                return Ok(result);
            }
            JetOutcome::Ready(jet) if jet.order >= target => {
                let mut coeffs = Vec::new();
                for (k, term) in jet.terms {
                    context.charge(SERIES_CHARGE)?;
                    if k >= target || is_exact_zero(&term) {
                        continue;
                    }
                    context.check_width_at(
                        LimitField::Exponent,
                        MAX_SERIES_POWER,
                        Some(k.unsigned_abs()),
                        None,
                    )?;
                    coeffs.push((k, term));
                }

                let final_cond = if env.extra_conds.is_empty() {
                    simplified_cond
                } else {
                    let mut parts = Vec::with_capacity(env.extra_conds.len().saturating_add(1));
                    parts.push(simplified_cond);
                    parts.append(&mut env.extra_conds);
                    let joined = domain::conjoin(&parts, context)?;
                    let cond = refine::simplify_condition_only(&joined, scope, context)?;
                    if domain::is_truth(&cond) == Some(false) {
                        return Err(Error::new(
                            FaultKind::OutsideDomain,
                            None,
                            "the domain condition became false during series expansion",
                        ));
                    }
                    cond
                };

                let hidden = hidden_poles(&expanded_term, &coeffs, variable, context)?;
                let condition = with_nonzero_bases(final_cond, &hidden, context)?;

                let result = SeriesExpansion {
                    source: value.clone(),
                    variable: String::from(variable),
                    center: center.clone(),
                    order,
                    coefficients: Some(coeffs),
                    condition,
                    assumptions: scope.clone(),
                };
                context.check_storage(result.storage(), LimitScope::Value)?;
                return Ok(result);
            }
            JetOutcome::NeedMoreOrder | JetOutcome::Ready(_) => {
                if cap >= max_cap {
                    context.check_width_at(
                        LimitField::Exponent,
                        MAX_SERIES_POWER,
                        Some(max_cap_u64.saturating_add(1)),
                        None,
                    )?;
                    return Err(domain::internal(
                        "series precision lifting reached cap without returning limit error",
                    ));
                }
                cap = cap
                    .saturating_mul(2)
                    .max(cap.saturating_add(1))
                    .min(max_cap);
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Test-only 11-slot registry read counters

#[cfg(test)]
pub(crate) fn reset_series_counters() {
    series_counters::reset();
}

#[cfg(test)]
pub(crate) fn series_registry_expansion_counts() -> [u64; 11] {
    series_counters::expansion_counts()
}

#[cfg(test)]
pub(crate) fn series_registry_pole_counts() -> [u64; 11] {
    series_counters::pole_counts()
}

#[cfg(test)]
mod series_counters {
    use std::cell::RefCell;

    use crate::registry::FunctionId;

    thread_local! {
        static EXPANSION_SLOTS: RefCell<[u64; 11]> = const { RefCell::new([0; 11]) };
        static POLE_SLOTS: RefCell<[u64; 11]> = const { RefCell::new([0; 11]) };
    }

    const fn slot_index(id: FunctionId) -> usize {
        match id {
            FunctionId::Sin => 0,
            FunctionId::Cos => 1,
            FunctionId::Tan => 2,
            FunctionId::Asin => 3,
            FunctionId::Acos => 4,
            FunctionId::Atan => 5,
            FunctionId::Exp => 6,
            FunctionId::Log => 7,
            FunctionId::Sqrt => 8,
            FunctionId::Rootn => 9,
            FunctionId::Abs => 10,
        }
    }

    pub(super) fn record_expansion(id: FunctionId) {
        let idx = slot_index(id);
        EXPANSION_SLOTS.with(|slots| {
            let mut counts = slots.borrow_mut();
            counts[idx] = counts[idx].saturating_add(1);
        });
    }

    pub(super) fn record_pole(id: FunctionId) {
        let idx = slot_index(id);
        POLE_SLOTS.with(|slots| {
            let mut counts = slots.borrow_mut();
            counts[idx] = counts[idx].saturating_add(1);
        });
    }

    pub(super) fn reset() {
        EXPANSION_SLOTS.with(|slots| {
            *slots.borrow_mut() = [0; 11];
        });
        POLE_SLOTS.with(|slots| {
            *slots.borrow_mut() = [0; 11];
        });
    }

    pub(super) fn expansion_counts() -> [u64; 11] {
        EXPANSION_SLOTS.with(|slots| *slots.borrow())
    }

    pub(super) fn pole_counts() -> [u64; 11] {
        POLE_SLOTS.with(|slots| *slots.borrow())
    }
}
