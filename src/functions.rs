//! Function values: a canonical [`Term`] paired with its accumulated domain
//! condition and explicit [`Assumptions`] scope, together with negative-exponent
//! witness removal under conditions.
//!
//! The term core keeps no domain condition and no assumption scope; calls of
//! registered functions stay total uninterpreted atoms there, and negative
//! exponents keep explicit witnesses so bases are never lost. A
//! [`FunctionValue`] pairs a value term $t$, a canonical rank-7 condition $C$,
//! and an explicit assumption scope $S$. The scope $S$ is the premise of the
//! value and is never read while building a [`FunctionValue`].
//!
//! [`FunctionValue::parse`] parses an expression in the input grammar,
//! accumulates call domains and branch conditions bottom-up (evaluating
//! `piecewise` lazily when its condition reduces to `true` or `false`,
//! handling `undefined` branches, and collapsing equal branches while keeping
//! the condition's domain), and finishes with [`remove_negative_exponents`].
//! [`FunctionValue::from_term`] accumulates domains from an already-built
//! canonical term and applies [`remove_negative_exponents`].
//!
//! ```
//! use kalyx::assumptions::Assumptions;
//! use kalyx::context::CancelFlag;
//! use kalyx::functions::{FunctionValue, remove_negative_exponents};
//! use kalyx::{Context, Limits, parse};
//!
//! let mut context = Context::new(Limits::new(), CancelFlag::new());
//! let empty = Assumptions::new();
//!
//! let ratio = FunctionValue::parse("x / x", empty.clone(), &mut context)?;
//! assert_eq!(ratio.display(&mut context)?, "1");
//! assert_eq!(ratio.condition().display(&mut context)?, "x != 0");
//!
//! let absorbed = FunctionValue::parse("0 * log(x)", empty.clone(), &mut context)?;
//! assert_eq!(absorbed.display(&mut context)?, "0");
//! assert_eq!(absorbed.condition().display(&mut context)?, "x != 0");
//!
//! let raw = parse("x^2 / x", &mut context)?;
//! let (clean, cond) = remove_negative_exponents(&raw, &mut context)?;
//! assert_eq!(clean.display(&mut context)?, "x");
//! assert_eq!(cond.display(&mut context)?, "x != 0");
//!
//! let from_bare = FunctionValue::from_term(&raw, empty, &mut context)?;
//! assert_eq!(from_bare.display(&mut context)?, "x");
//! assert_eq!(from_bare.condition().display(&mut context)?, "x != 0");
//! # Ok::<(), kalyx::Error>(())
//! ```
//!
//! The rules of this module are stated in the component contract,
//! `docs/components/functions/contract.md`.

mod build;
mod differentiate;
mod domain;
mod refine;
mod series;
mod substitute;
#[cfg(test)]
mod tests;
mod witness;

pub(crate) use build::{NamedValue, Names, build_from_syntax};
pub(crate) use series::MAX_SERIES_POWER;
pub use series::SeriesExpansion;
pub(crate) use substitute::substitute_operand;
pub use substitute::substitute_term;

#[cfg(test)]
pub(crate) use differentiate::{differentiate_registry_slot_counts, reset_differentiate_counters};
#[cfg(test)]
pub(crate) use refine::{
    refine_assumptions_query_count, refine_registry_identity_count, refine_registry_items_count,
    reset_refine_counters,
};
#[cfg(test)]
pub(crate) use series::{
    reset_series_counters, series_registry_expansion_counts, series_registry_pole_counts,
};

use crate::assumptions::Assumptions;
use crate::context::{Storage, StorageCost};
use crate::term::Term;
use crate::{Context, Error, FaultKind, LimitScope, Result};

/// A function value $(t, C, S)$ pairing a canonical value [`Term`] $t$, its
/// canonical rank-7 domain condition $C$, and its explicit [`Assumptions`]
/// scope $S$.
///
/// All fields are private and every public constructor validates that `term`
/// is a value, `condition` is a condition that is not the literal `false`, and
/// the combined storage fits `LimitScope::Value`.
///
/// A `FunctionValue` cannot be compared with `==`: comparing terms walks both
/// trees, so [`equals`](FunctionValue::equals) takes the context and charges
/// each step.
///
/// ```compile_fail,E0369
/// use kalyx::assumptions::Assumptions;
/// use kalyx::context::CancelFlag;
/// use kalyx::functions::FunctionValue;
/// use kalyx::{Context, Limits};
///
/// let mut context = Context::new(Limits::new(), CancelFlag::new());
/// let a = FunctionValue::parse("x", Assumptions::new(), &mut context).unwrap();
/// let same = a == a.clone();
/// ```
///
/// Because `FunctionValue` holds reference-counted [`Term`] handles, it is not
/// `Send`:
///
/// ```compile_fail,E0277
/// use kalyx::assumptions::Assumptions;
/// use kalyx::context::CancelFlag;
/// use kalyx::functions::FunctionValue;
/// use kalyx::{Context, Limits};
///
/// let mut context = Context::new(Limits::new(), CancelFlag::new());
/// let value = FunctionValue::parse("x", Assumptions::new(), &mut context).unwrap();
/// std::thread::spawn(move || drop(value));
/// ```
#[derive(Clone, Debug)]
pub struct FunctionValue {
    term: Term,
    condition: Term,
    assumptions: Assumptions,
    /// Whether [`remove_negative_exponents`] has moved the witnesses of the term
    /// into the condition, which then also says where a condition in the term
    /// has no truth value. A condition that a caller gives need not say it.
    separated: bool,
}

impl FunctionValue {
    /// Constructs a validated function value from `term`, `condition`, and
    /// `assumptions`.
    ///
    /// The condition is taken as it is given: whether it covers the domain of
    /// `term` is up to the caller, and a part of the domain that it leaves out can
    /// be lost when an operation drops the part of `term` that needs it.
    /// [`FunctionValue::parse`] and [`FunctionValue::from_term`] compute the
    /// domain.
    ///
    /// Checks the syntax classes of `term` and `condition`, charges one work
    /// unit, rejects a literal `false` condition with `Fault(OutsideDomain)`,
    /// and validates the three-part combined storage against `LimitScope::Value`.
    ///
    /// # Errors
    ///
    /// - `Fault(Syntax)` when `term` is a condition or `condition` is not a
    ///   condition;
    /// - `Fault(OutsideDomain)` when `condition` is the truth literal `false`;
    /// - `ResourceLimit` when `max_work`, `max_nodes`, or `max_storage_bytes`
    ///   is exceeded;
    /// - `Cancelled` or `DeadlineExceeded` from the context.
    pub fn new(
        term: Term,
        condition: Term,
        assumptions: Assumptions,
        context: &mut Context,
    ) -> Result<Self> {
        if term.is_condition() {
            return Err(Error::new(
                FaultKind::Syntax,
                None,
                "the term of a function value must be a value",
            ));
        }
        if !condition.is_condition() {
            return Err(Error::new(
                FaultKind::Syntax,
                None,
                "the condition of a function value must be a condition",
            ));
        }
        context.charge(1)?;
        if domain::is_truth(&condition) == Some(false) {
            return Err(Error::new(
                FaultKind::OutsideDomain,
                None,
                "the domain condition of a function value is false",
            ));
        }
        let storage = term
            .storage()
            .saturating_add(condition.storage())
            .saturating_add(assumptions.storage());
        context.check_storage(storage, LimitScope::Value)?;
        Ok(Self {
            term,
            condition,
            assumptions,
            separated: false,
        })
    }

    /// Whether the term or the condition holds a scoped call. A witness can lie
    /// inside the call then.
    fn holds_scoped_call(&self) -> bool {
        self.term.holds_scoped_call() || self.condition.holds_scoped_call()
    }

    /// [`FunctionValue::new`] for a term that [`remove_negative_exponents`]
    /// returned and a condition that holds its witnesses.
    fn separated(
        term: Term,
        condition: Term,
        assumptions: Assumptions,
        context: &mut Context,
    ) -> Result<Self> {
        let mut value = Self::new(term, condition, assumptions, context)?;
        value.separated = true;
        Ok(value)
    }

    /// The value with `assumptions` in place of its own, checked and charged as
    /// [`FunctionValue::new`] does.
    pub(crate) fn with_assumptions(
        &self,
        assumptions: Assumptions,
        context: &mut Context,
    ) -> Result<Self> {
        let (term, condition) = (self.term.clone(), self.condition.clone());
        let mut value = Self::new(term, condition, assumptions, context)?;
        value.separated = self.separated;
        Ok(value)
    }

    /// Parses `source` in the input expression grammar, accumulates domain
    /// conditions and resolves `piecewise` branches, removes cancelled
    /// negative-exponent witnesses, and pairs the result with `assumptions`.
    ///
    /// `assumptions` is stored as the premise of the returned value and is
    /// never consulted during parsing or domain construction.
    ///
    /// # Errors
    ///
    /// - `Fault(Syntax)` for input outside the grammar;
    /// - `Fault(Unsupported)` for reserved names in symbol-name slots;
    /// - `Fault(OutsideDomain)` for exact out-of-domain call arguments,
    ///   evaluated `undefined` outside a single-branch `piecewise`, `undefined`
    ///   branches escaping into `derivative`, `substitute`, or `defined`, or a
    ///   resulting `false` domain condition;
    /// - `Fault(NonIntegerExponent)` and `Fault(DivisionByZero)` from strict
    ///   term construction;
    /// - `ResourceLimit`, `Cancelled`, `DeadlineExceeded`, and `Fault(Internal)`.
    pub fn parse(source: &str, assumptions: Assumptions, context: &mut Context) -> Result<Self> {
        let tree = crate::syntax::read_tree(source, context)?;
        build::build_from_syntax(source, tree, &mut Names::default(), assumptions, context)
    }

    /// Builds a [`FunctionValue`] from an already-parsed syntax tree and
    /// explicit `assumptions` scope.
    pub(crate) fn build_from_syntax_tree(
        source: &str,
        tree: crate::syntax::SyntaxTree,
        assumptions: Assumptions,
        context: &mut Context,
    ) -> Result<Self> {
        build::build_from_syntax(source, tree, &mut Names::default(), assumptions, context)
    }

    /// Builds a function value from an already-constructed canonical value
    /// `term` and `assumptions`, accumulating domain conditions over `term`
    /// and removing cancelled negative-exponent witnesses.
    ///
    /// Note that calls already annihilated by bare [`Term`] constructors
    /// (for example `0 * log(x)` collapsed to `0`, or `log(x) - log(x)`
    /// collapsed to `0`) are no longer present in `term` and cannot be
    /// recovered here; use [`FunctionValue::parse`] when domain conditions of
    /// cancelled subexpressions must be preserved.
    ///
    /// # Errors
    ///
    /// - `Fault(Syntax)` when `term` is a condition;
    /// - `Fault(OutsideDomain)` when `term` contains a call at an exact
    ///   out-of-domain point or yields a `false` domain condition;
    /// - `Fault(DivisionByZero)`, `ResourceLimit`, `Cancelled`,
    ///   `DeadlineExceeded`, and `Fault(Internal)`.
    pub fn from_term(term: &Term, assumptions: Assumptions, context: &mut Context) -> Result<Self> {
        if term.is_condition() {
            return Err(Error::new(
                FaultKind::Syntax,
                None,
                "the term of a function value must be a value",
            ));
        }
        build::build_from_term(term, assumptions, context)
    }

    /// The canonical value term of this function value.
    #[must_use]
    pub const fn term(&self) -> &Term {
        &self.term
    }

    /// The canonical rank-7 domain condition of this function value.
    #[must_use]
    pub const fn condition(&self) -> &Term {
        &self.condition
    }

    /// The condition joined with `b != 0` for the base `b` of every negative power
    /// that the term still writes.
    pub(crate) fn condition_with_written_poles(&self, context: &mut Context) -> Result<Term> {
        refine::with_written_poles(&self.condition, &self.term, context)
    }

    /// The explicit assumption scope of this function value.
    #[must_use]
    pub const fn assumptions(&self) -> &Assumptions {
        &self.assumptions
    }

    /// The display text of the value term, charged and bounded against
    /// `max_output_bytes`.
    ///
    /// Delegates to [`Term::display`] on [`term`](FunctionValue::term).
    ///
    /// # Errors
    ///
    /// As [`Term::display`].
    pub fn display(&self, context: &mut Context) -> Result<String> {
        self.term.display(context)
    }

    /// Refines `self` under the merged assumption scope
    /// `self.assumptions().merge(extra, context)`.
    ///
    /// Performs iterative bottom-up local normalization driven exclusively by
    /// the function registry slots and [`Assumptions::query`]: canonical
    /// half-open periodic shifts (`(-pi, pi]` for period $2\pi$,
    /// `(-pi/2, pi/2]` for period $\pi$, and `(-pi*i, pi*i]` for period
    /// $2\pi i$), proved modulus sign rules, scoped identities
    /// (`sqrt(u^2) = abs(u)` for proved real `u`, and `log(exp(u)) = u` on the
    /// upper-closed principal strip $-\pi < \operatorname{Im} u \le \pi$),
    /// domain-preserving inverse compositions (`exp(log(u))`, `sin(asin(u))`,
    /// `cos(acos(u))`, `tan(atan(u))`), `piecewise` branch refinement,
    /// negative-exponent witness removal for any newly exposed cancellations,
    /// and scoped simplification of the domain condition. Formal `derivative`,
    /// `substitute`, and `defined(...)` nodes remain opaque.
    ///
    /// `self` is immutable; any error or cancellation leaves `self` and
    /// `context.retained()` unchanged.
    ///
    /// ```
    /// use kalyx::assumptions::{Assumptions, Property};
    /// use kalyx::context::CancelFlag;
    /// use kalyx::functions::FunctionValue;
    /// use kalyx::{Context, Limits};
    ///
    /// let mut context = Context::new(Limits::new(), CancelFlag::new());
    /// let empty = Assumptions::new();
    /// let pos = Assumptions::new().with("x", Property::Positive, true, &mut context)?;
    ///
    /// let fv = FunctionValue::parse("sin(2*pi + exp(log(sqrt(x^2))))", empty, &mut context)?;
    /// let refined = fv.refine(&pos, &mut context)?;
    /// assert_eq!(refined.display(&mut context)?, "sin(x)");
    /// assert_eq!(refined.condition().display(&mut context)?, "true");
    /// # Ok::<(), kalyx::Error>(())
    /// ```
    ///
    /// # Errors
    ///
    /// - `Fault(ContradictoryAssumptions)` when `self.assumptions()` and
    ///   `extra` conflict on any symbol;
    /// - `Fault(OutsideDomain)` when a refined call hits an out-of-domain
    ///   point or the simplified domain condition refutes to `false`;
    /// - `Fault(DivisionByZero)` when rebuilding a refined subterm reveals an
    ///   exact zero divisor;
    /// - `ResourceLimit`, `Cancelled`, `DeadlineExceeded`, and
    ///   `Fault(Internal)`.
    pub fn refine(&self, extra: &Assumptions, context: &mut Context) -> Result<Self> {
        refine::refine(self, extra, context)
    }

    /// Differentiates `self` with respect to `variable` `order` times under
    /// `self.assumptions()`.
    ///
    /// Every registered function's derivative formula and differentiability
    /// region are read strictly from the function registry slots, without
    /// applying [`FunctionValue::refine`]'s value-rewriting rules. Traversal
    /// runs iteratively over explicit heap stacks with zero native recursion,
    /// retains domain and existence conditions across sums, products (including
    /// zero coefficients and zero derivatives), `piecewise` local constancy,
    /// domain/assumption interiors, and negative-exponent witness removal after
    /// each differentiation step, and falls back to formal `derivative(...)`
    /// with `defined(...)` wherever differentiability cannot be established.
    ///
    /// When `order == 0`, validates `variable` and returns a validated copy of
    /// `self`.
    ///
    /// ```
    /// use kalyx::assumptions::{Assumptions, Property};
    /// use kalyx::context::CancelFlag;
    /// use kalyx::functions::FunctionValue;
    /// use kalyx::{Context, Limits};
    ///
    /// let mut context = Context::new(Limits::new(), CancelFlag::new());
    /// let pos = Assumptions::new().with("x", Property::Positive, true, &mut context)?;
    ///
    /// let fv = FunctionValue::parse("x * log(x)", pos, &mut context)?;
    /// let d1 = fv.differentiate("x", 1, &mut context)?;
    /// assert_eq!(d1.display(&mut context)?, "1 + log(x)");
    /// assert_eq!(d1.condition().display(&mut context)?, "true");
    ///
    /// let d2 = fv.differentiate("x", 2, &mut context)?;
    /// assert_eq!(d2.display(&mut context)?, "x^(-1)");
    /// assert_eq!(d2.condition().display(&mut context)?, "true");
    /// # Ok::<(), kalyx::Error>(())
    /// ```
    ///
    /// # Errors
    ///
    /// - `Fault(Syntax)` when `variable` is not a valid symbol identifier;
    /// - `Fault(Unsupported)` when `variable` is a reserved name (`pi`, `i`, or
    ///   `undefined`);
    /// - `Fault(OutsideDomain)` when the domain condition simplifies to `false`
    ///   before or after a differentiation step;
    /// - `Fault(DivisionByZero)` if a strict term construction divides by zero;
    /// - `ResourceLimit` when `order` or an intermediate exponent exceeds
    ///   `max_exponent`, or when work, node, storage, depth, or bit limits are
    ///   exceeded;
    /// - `Cancelled`, `DeadlineExceeded`, and `Fault(Internal)`.
    pub fn differentiate(&self, variable: &str, order: u64, context: &mut Context) -> Result<Self> {
        differentiate::differentiate(self, variable, order, context)
    }

    /// Expands `self` as a truncated Taylor or Laurent series in `variable`
    /// about the closed [`Term`] `center` up to remainder order
    /// $O((\mathrm{variable} - \mathrm{center})^{\mathrm{order}})$.
    ///
    /// Every registered function's regular-point and pole expansion rules are
    /// read strictly from the function registry slots, without invoking
    /// [`FunctionValue::refine`]'s value-rewriting rules. Traversal runs
    /// iteratively over an explicit heap stack with zero native recursion,
    /// tracks exact remainder orders through arithmetic, inversion, and
    /// composition, and returns an unevaluated [`SeriesExpansion`] whenever
    /// analyticity (branch cuts, branch points, essential singularities, real
    /// support) or a nonzero leading coefficient cannot be proved under
    /// `self.assumptions()`.
    ///
    /// The condition of the result is that of `self`, simplified under
    /// `self.assumptions()`, joined with `b != 0` for the poles that the result
    /// does not show, which are not simplified. With coefficients, these are
    /// the bases without `variable` of the negative powers that `self` writes
    /// and no coefficient does. Unevaluated, they are the bases of all negative
    /// powers that `self` writes, by branch in a `piecewise`, unless the
    /// condition covers the power already, as below an `and` or in a
    /// `substitute`.
    ///
    /// ```
    /// use kalyx::assumptions::Assumptions;
    /// use kalyx::context::CancelFlag;
    /// use kalyx::functions::FunctionValue;
    /// use kalyx::number::Rational;
    /// use kalyx::term::Term;
    /// use kalyx::{Context, Limits};
    ///
    /// let mut context = Context::new(Limits::new(), CancelFlag::new());
    /// let fv = FunctionValue::parse("sin(x)", Assumptions::new(), &mut context)?;
    /// let zero = Term::number(Rational::from(0_i64), &mut context)?;
    /// let s = fv.series("x", &zero, 4, &mut context)?;
    /// assert!(s.is_evaluated());
    /// assert_eq!(
    ///     s.display(&mut context)?,
    ///     "series(x, center: 0, order: 4; coefficients: [1: 1, 3: -1/6]; O((x-(0))^4))"
    /// );
    /// # Ok::<(), kalyx::Error>(())
    /// ```
    ///
    /// # Errors
    ///
    /// - `Fault(Syntax)` when `variable` is not a valid symbol identifier or
    ///   `center` is a condition term;
    /// - `Fault(Unsupported)` when `variable` is a reserved name (`pi`, `i`, or
    ///   `undefined`);
    /// - `Fault(UnknownSymbol)` when `center` contains any free symbol;
    /// - `Fault(OutsideDomain)` when the domain condition simplifies to
    ///   `false`;
    /// - `ResourceLimit` when `order` or an intermediate exponent exceeds
    ///   `max_exponent`, or when work, node, storage, depth, or bit limits are
    ///   exceeded;
    /// - `Cancelled`, `DeadlineExceeded`, and `Fault(Internal)`.
    pub fn series(
        &self,
        variable: &str,
        center: &Term,
        order: u64,
        context: &mut Context,
    ) -> Result<SeriesExpansion> {
        series::series(self, variable, center, order, context)
    }

    /// Substitutes `bindings` simultaneously in a single pass into `self`,
    /// converting all six-class assumption facts on replaced symbols into
    /// canonical condition predicates, dropping replaced symbols from the
    /// scope, and merging all replacement values' scopes.
    ///
    /// Traversal runs iteratively over explicit heap stacks (zero native
    /// recursion), respects formal `substitute` shadowing and capture-free
    /// formal `derivative` wrapping, removes newly exposed negative-exponent
    /// witnesses, and simplifies only conditions (never invoking
    /// [`FunctionValue::refine`]). Passing an empty binding slice re-validates
    /// `self` and simplifies its condition under `self.assumptions()`.
    ///
    /// The condition of the result holds the condition of every replacement and
    /// `b != 0` for the base `b` of every negative power that it writes, by
    /// branch in a `piecewise`, unless the condition of the replacement covers
    /// the power already, as below an `and` or in a `substitute`. This holds
    /// whether or not the result still holds the replacement. Inside `defined`,
    /// a part without a value makes the `defined` false instead of failing. In
    /// the first operand of a formal `substitute` or `derivative`, one branch of
    /// an undecided `piecewise` may be without a value, and the facts about the
    /// symbols that the call binds, or differentiates by, decide no condition.
    /// Such a branch is also allowed where the condition still holds another
    /// `piecewise` inside `defined`, a `substitute` or a `derivative`.
    ///
    /// `self` is immutable; any error or cancellation leaves `self` and
    /// `context.retained()` unchanged.
    ///
    /// ```
    /// use kalyx::assumptions::{Assumptions, Property};
    /// use kalyx::context::CancelFlag;
    /// use kalyx::functions::FunctionValue;
    /// use kalyx::{Context, Limits};
    ///
    /// let mut context = Context::new(Limits::new(), CancelFlag::new());
    /// let pos = Assumptions::new().with("x", Property::Positive, true, &mut context)?;
    /// let fv = FunctionValue::parse("sqrt(x^2)", pos, &mut context)?;
    /// let replacement = FunctionValue::parse("a + 1", Assumptions::new(), &mut context)?;
    /// let out = fv.substitute(&[(String::from("x"), replacement)], &mut context)?;
    /// assert_eq!(out.display(&mut context)?, "sqrt((1 + a)^2)");
    /// assert_eq!(out.condition().display(&mut context)?, "is_positive(1 + a)");
    /// assert!(out.assumptions().is_empty());
    /// # Ok::<(), kalyx::Error>(())
    /// ```
    ///
    /// # Errors
    ///
    /// - `Fault(InvalidBinding)` when any binding name is empty, not a valid
    ///   identifier, reserved (`pi`, `i`, `undefined`), or repeated;
    /// - `Fault(ContradictoryAssumptions)` when merging remaining and
    ///   replacement assumption scopes conflicts on any symbol;
    /// - `Fault(OutsideDomain)` when substitution evaluates a pole or
    ///   out-of-domain call outside `defined` and such a branch, when both
    ///   branches there have no value, or when the simplified domain condition is
    ///   `false`;
    /// - `Fault(DivisionByZero)` or `Fault(NonIntegerExponent)` from strict
    ///   term reconstruction;
    /// - `ResourceLimit`, `Cancelled`, `DeadlineExceeded`, and
    ///   `Fault(Internal)`.
    pub fn substitute(&self, bindings: &[(String, Self)], context: &mut Context) -> Result<Self> {
        substitute::substitute_function(self, bindings, true, context)
    }

    /// [`Self::substitute`] for the names of stored values, of which only those
    /// that a text comes to are read: the condition does not say where a negative
    /// power that a replacement writes has no value.
    pub(crate) fn substitute_names(
        &self,
        bindings: &[(String, Self)],
        context: &mut Context,
    ) -> Result<Self> {
        substitute::substitute_function(self, bindings, false, context)
    }

    /// Structural equality of `self` and `other` across `term`, `condition`,
    /// and `assumptions`, charged to `context`.
    ///
    /// Charges one work unit up front, compares `term` and `condition` with
    /// [`Term::equals`], and when both match and the assumption scopes have
    /// the same length, charges `self.assumptions.len()` work units before
    /// comparing the canonical assumption maps.
    ///
    /// # Errors
    ///
    /// As [`Term::equals`], plus the request failures of the charges.
    pub fn equals(&self, other: &Self, context: &mut Context) -> Result<bool> {
        context.charge(1)?;
        if !self.term.equals(&other.term, context)? {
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
        Ok(self.assumptions == other.assumptions)
    }
}

impl StorageCost for FunctionValue {
    /// The combined storage of `term`, `condition`, and `assumptions`,
    /// saturating at `u64::MAX`.
    fn storage(&self) -> Storage {
        self.term
            .storage()
            .saturating_add(self.condition.storage())
            .saturating_add(self.assumptions.storage())
    }
}

/// Removes cancelled negative-exponent witnesses from strict positions of
/// `term`, returning `(rewritten_term, condition)` where `condition` records
/// $b \ne 0$ for every non-constant strict negative base $b$ cancelled out of
/// `term` (and branch-scoped conditions for `piecewise`), and the whole domain
/// of every call that a removed witness kept as a whole.
///
/// Uncancelled negative powers remain as written without emitting a redundant
/// condition: `1/x` returns `(x^(-1), true)`, whereas `x/x` returns
/// `(1, x != 0)` and `0 * x^(-1)` returns `(0, x != 0)`. Formal `derivative`
/// and `substitute` calls are treated as opaque atoms, so
/// `0 * substitute(1/t, t = x)` returns
/// `(0, defined(substitute(t^(-1), t = x)))`.
///
/// The rewriting can make further parts cancel, as in `sin(0/x)*log(y)`, which
/// becomes 0. The condition holds the whole domain of such a part only when
/// `term` holds a `piecewise` with a negative power or a `substitute` with one in
/// its first operand; otherwise it holds the strict negative bases of the part,
/// and not that `log(y)` needs `y != 0`. The condition of a [`FunctionValue`]
/// that is parsed or built from a term holds these domains in either case.
///
/// # Errors
///
/// - `Fault(Syntax)` when `term` is a condition;
/// - `Fault(DivisionByZero)` or `Fault(OutsideDomain)` when rewriting reveals
///   an exact zero divisor or out-of-domain call argument;
/// - `ResourceLimit`, `Cancelled`, `DeadlineExceeded`, and `Fault(Internal)`.
pub fn remove_negative_exponents(term: &Term, context: &mut Context) -> Result<(Term, Term)> {
    if term.is_condition() {
        return Err(Error::new(
            FaultKind::Syntax,
            None,
            "cannot remove negative exponents from a condition",
        ));
    }
    witness::remove_negative_exponents(term, context)
}

mod send_guard {
    pub(super) trait AmbiguousIfSend<A> {}
    impl<T: ?Sized> AmbiguousIfSend<()> for T {}
    impl<T: ?Sized + Send> AmbiguousIfSend<u8> for T {}

    pub(super) const fn not_send<T: ?Sized + AmbiguousIfSend<A>, A>() {}
}
const _: () = send_guard::not_send::<FunctionValue, _>();
const _: () = send_guard::not_send::<SeriesExpansion, _>();
