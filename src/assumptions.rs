//! Explicit assumption scopes, mathematical symbol properties, and iterative
//! property inference over canonical terms.
//!
//! An [`Assumptions`] value is an explicit, immutable scope mapping symbol names
//! to non-empty subsets of the six disjoint witness classes of $\mathbb{C}$:
//! zero (`1`), positive integer (`2`), negative integer (`4`), positive
//! non-integer real (`8`), negative non-integer real (`16`), and non-real
//! complex (`32`). There is no global or thread-local assumption state; scopes
//! are passed explicitly, combined deterministically, and metered against the
//! request [`Context`].
//!
//! The rules of this module are stated in the component contract,
//! `docs/components/assumptions/contract.md`.

mod infer;
#[cfg(test)]
mod tests;

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::str::FromStr;

use crate::context::{Storage, StorageCost};
use crate::number::Rational;
use crate::registry::{self, FunctionId, FunctionInference, FunctionRole};
use crate::term::{CallClass, Term, TermKind};
use crate::{Context, Error, Evidence, FaultKind, LimitScope, Result, Truth};

use infer::{ALL_CLASSES, group_masks, infer_call, power_mask};

#[cfg(test)]
mod query_counter {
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
pub(crate) fn query_call_count() -> u64 {
    query_counter::get()
}

#[cfg(test)]
pub(crate) fn reset_query_call_count() {
    query_counter::reset();
}

/// A mathematical property of a symbol or expression over $\mathbb{C}$.
///
/// Each variant corresponds to an exact union of the six disjoint witness
/// classes of $\mathbb{C}$: zero (`1`), positive integer (`2`), negative
/// integer (`4`), positive non-integer real (`8`), negative non-integer real
/// (`16`), and non-real complex (`32`).
///
/// ```
/// use kalyx::assumptions::Property;
///
/// assert_eq!(Property::ALL.len(), 9);
/// assert_eq!("nonnegative".parse::<Property>()?, Property::Nonnegative);
/// assert_eq!(Property::Nonnegative.to_string(), "nonnegative");
/// # Ok::<(), kalyx::Error>(())
/// ```
///
/// The enum is `#[non_exhaustive]`, so code outside the library matches it
/// with a wildcard arm; a `match` that lists all nine variants and nothing
/// else does not compile:
///
/// ```compile_fail,E0004
/// use kalyx::assumptions::Property;
///
/// fn label(property: Property) -> &'static str {
///     match property {
///         Property::Complex => "complex",
///         Property::Real => "real",
///         Property::Integer => "integer",
///         Property::Positive => "positive",
///         Property::Negative => "negative",
///         Property::Nonnegative => "nonnegative",
///         Property::Nonpositive => "nonpositive",
///         Property::Zero => "zero",
///         Property::Nonzero => "nonzero",
///     }
/// }
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum Property {
    /// Any complex number ($\mathbb{C}$, mask `63`).
    Complex,
    /// Any real number ($\mathbb{R}$, mask `31`).
    Real,
    /// Any integer ($\mathbb{Z}$, mask `7`).
    Integer,
    /// A strictly positive real number ($\mathbb{R}_{>0}$, mask `10`).
    Positive,
    /// A strictly negative real number ($\mathbb{R}_{<0}$, mask `20`).
    Negative,
    /// A nonnegative real number ($\mathbb{R}_{\ge 0}$, mask `11`).
    Nonnegative,
    /// A nonpositive real number ($\mathbb{R}_{\le 0}$, mask `21`).
    Nonpositive,
    /// Zero ($\{0\}$, mask `1`).
    Zero,
    /// Any nonzero complex number ($\mathbb{C} \setminus \{0\}$, mask `62`).
    Nonzero,
}

impl Property {
    /// All nine properties in their canonical declaration order.
    pub const ALL: [Self; 9] = [
        Self::Complex,
        Self::Real,
        Self::Integer,
        Self::Positive,
        Self::Negative,
        Self::Nonnegative,
        Self::Nonpositive,
        Self::Zero,
        Self::Nonzero,
    ];

    /// The lowercase ASCII keyword name of this property.
    #[must_use]
    pub(crate) const fn as_str(self) -> &'static str {
        match self {
            Self::Complex => "complex",
            Self::Real => "real",
            Self::Integer => "integer",
            Self::Positive => "positive",
            Self::Negative => "negative",
            Self::Nonnegative => "nonnegative",
            Self::Nonpositive => "nonpositive",
            Self::Zero => "zero",
            Self::Nonzero => "nonzero",
        }
    }

    /// The six-class bitmask of this property.
    #[must_use]
    pub(crate) const fn mask(self) -> u8 {
        match self {
            Self::Complex => 63,
            Self::Real => 31,
            Self::Integer => 7,
            Self::Positive => 10,
            Self::Negative => 20,
            Self::Nonnegative => 11,
            Self::Nonpositive => 21,
            Self::Zero => 1,
            Self::Nonzero => 62,
        }
    }
}

impl fmt::Display for Property {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

impl FromStr for Property {
    type Err = Error;

    fn from_str(name: &str) -> Result<Self> {
        match name {
            "complex" => Ok(Self::Complex),
            "real" => Ok(Self::Real),
            "integer" => Ok(Self::Integer),
            "positive" => Ok(Self::Positive),
            "negative" => Ok(Self::Negative),
            "nonnegative" => Ok(Self::Nonnegative),
            "nonpositive" => Ok(Self::Nonpositive),
            "zero" => Ok(Self::Zero),
            "nonzero" => Ok(Self::Nonzero),
            _ => Err(Error::new(
                FaultKind::Syntax,
                None,
                "unknown assumption property",
            )),
        }
    }
}

/// An explicit, immutable scope of symbol assumptions.
///
/// Unconstrained symbols (`Complex`, mask `63`) are omitted from the internal
/// canonical map so structural equality agrees with logical equivalence over
/// the six-class model. Every stored key is a valid symbol name per the term
/// core (`pi`, `i`, and `undefined` are rejected).
///
/// ```
/// use kalyx::assumptions::{Assumptions, Property};
/// use kalyx::context::CancelFlag;
/// use kalyx::{Context, Evidence, Limits, Truth};
///
/// let mut context = Context::new(Limits::new(), CancelFlag::new());
/// let scope = Assumptions::new()
///     .with("x", Property::Real, true, &mut context)?
///     .with("x", Property::Nonnegative, true, &mut context)?
///     .with("x", Property::Zero, false, &mut context)?;
/// assert_eq!(
///     scope.ask_symbol("x", Property::Positive, &mut context)?,
///     (Truth::True, Evidence::Proved),
/// );
/// # Ok::<(), kalyx::Error>(())
/// ```
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Assumptions {
    // Invariant: keys pass `crate::term::check_name`; values satisfy `1 <= mask < ALL_CLASSES`.
    masks: BTreeMap<String, u8>,
}

impl Assumptions {
    /// An empty assumption scope in which every symbol is unconstrained.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            masks: BTreeMap::new(),
        }
    }

    /// Whether the scope carries no constraints on any symbol.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.masks.is_empty()
    }

    /// The number of symbols with non-trivial constraints in the scope.
    #[must_use]
    pub fn len(&self) -> usize {
        self.masks.len()
    }

    /// Whether `name` has a non-trivial constraint recorded in the scope.
    #[must_use]
    pub fn contains_symbol(&self, name: &str) -> bool {
        self.masks.contains_key(name)
    }

    /// The six-class possibility mask for `name`, defaulting to `ALL_CLASSES` (`63`).
    fn mask(&self, name: &str) -> u8 {
        self.masks.get(name).copied().unwrap_or(ALL_CLASSES)
    }

    /// Crate-internal accessor for the six-class possibility mask of `name`
    /// (`1..=63`, where `63` denotes an unconstrained symbol).
    #[must_use]
    pub(crate) fn symbol_mask(&self, name: &str) -> u8 {
        self.mask(name)
    }

    /// Crate-internal iterator over all constrained `(symbol, mask)` entries
    /// in deterministic `BTreeMap` byte order.
    pub(crate) fn entries(&self) -> impl Iterator<Item = (&str, u8)> {
        self.masks.iter().map(|(name, &mask)| (name.as_str(), mask))
    }

    /// The entries `(name, class mask)` as a list, in strictly ascending order
    /// of the names.
    pub(crate) fn entry_list(&self) -> Vec<(String, u8)> {
        self.entries()
            .map(|(name, mask)| (String::from(name), mask))
            .collect()
    }

    /// The scope of the entries `(name, class mask)`, whose names are
    /// distinct. Charges one unit per entry.
    ///
    /// # Errors
    ///
    /// The faults of a name that is not a symbol name; `Fault(Internal)` for a
    /// mask that no scope holds or a repeated name; `ResourceLimit` when the
    /// scope does not fit; and the request failures of the charges.
    pub(crate) fn from_entries(entries: &[(String, u8)], context: &mut Context) -> Result<Self> {
        let mut masks = BTreeMap::new();
        for (name, mask) in entries {
            context.charge(1)?;
            crate::term::check_name(name)?;
            if Self::mask_basis(*mask).is_none() {
                return Err(internal("a class mask that no assumption scope holds"));
            }
            if masks.insert(name.clone(), *mask).is_some() {
                return Err(internal("a name with two entries in an assumption scope"));
            }
        }
        let scope = Self { masks };
        context.check_storage(scope.storage(), LimitScope::Value)?;
        Ok(scope)
    }

    /// Returns a new scope equal to `self` with every symbol in `removed` dropped.
    ///
    /// Charges one header unit plus one unit per symbol entry in `self`, and
    /// checks the resulting storage against `LimitScope::Value`. On error or
    /// cancellation, `self` and `context.retained()` remain unchanged.
    pub(crate) fn without(
        &self,
        removed: &BTreeSet<String>,
        context: &mut Context,
    ) -> Result<Self> {
        context.charge(1)?;
        let mut kept = BTreeMap::new();
        let mut nodes: u64 = 1;
        let mut bytes: u64 = 8;
        for (key, &mask) in &self.masks {
            context.charge(1)?;
            if removed.contains(key) {
                continue;
            }
            nodes = nodes.saturating_add(1);
            bytes = bytes.saturating_add((key.len() as u64).saturating_add(1));
            context.check_storage(Storage::new(nodes, bytes), LimitScope::Value)?;
            kept.insert(key.clone(), mask);
        }
        context.check_storage(Storage::new(nodes, bytes), LimitScope::Value)?;
        Ok(Self { masks: kept })
    }

    /// Decomposes any constructible non-trivial six-class mask (`1..=62`) into
    /// its canonical shortest conjunction of `(Property, holds)` literals,
    /// ordered positive-before-negative and then by [`Property::ALL`].
    ///
    /// Every mask reachable by `Assumptions::with` and `Assumptions::merge`
    /// (all 26 non-trivial masks: the 14 positive-intersection masks plus the
    /// 12 negated-literal masks, written with a `!`) has a unique exact
    /// 1- or 2-literal basis returned here. Returns `None` for `0`, `63`, or
    /// masks that cannot be expressed as a conjunction of property literals.
    #[must_use]
    pub(crate) const fn mask_basis(mask: u8) -> Option<&'static [(Property, bool)]> {
        match mask {
            1 => Some(&[(Property::Zero, true)]),
            2 => Some(&[(Property::Integer, true), (Property::Positive, true)]),
            3 => Some(&[(Property::Integer, true), (Property::Nonnegative, true)]),
            4 => Some(&[(Property::Integer, true), (Property::Negative, true)]),
            5 => Some(&[(Property::Integer, true), (Property::Nonpositive, true)]),
            6 => Some(&[(Property::Integer, true), (Property::Nonzero, true)]),
            7 => Some(&[(Property::Integer, true)]),
            8 => Some(&[(Property::Positive, true), (Property::Integer, false)]),
            10 => Some(&[(Property::Positive, true)]),
            11 => Some(&[(Property::Nonnegative, true)]),
            16 => Some(&[(Property::Negative, true), (Property::Integer, false)]),
            20 => Some(&[(Property::Negative, true)]),
            21 => Some(&[(Property::Nonpositive, true)]),
            24 => Some(&[(Property::Real, true), (Property::Integer, false)]),
            30 => Some(&[(Property::Real, true), (Property::Nonzero, true)]),
            31 => Some(&[(Property::Real, true)]),
            32 => Some(&[(Property::Real, false)]),
            33 => Some(&[(Property::Positive, false), (Property::Negative, false)]),
            40 => Some(&[(Property::Integer, false), (Property::Negative, false)]),
            42 => Some(&[(Property::Nonpositive, false)]),
            43 => Some(&[(Property::Negative, false)]),
            48 => Some(&[(Property::Integer, false), (Property::Positive, false)]),
            52 => Some(&[(Property::Nonnegative, false)]),
            53 => Some(&[(Property::Positive, false)]),
            56 => Some(&[(Property::Integer, false)]),
            62 => Some(&[(Property::Nonzero, true)]),
            _ => None,
        }
    }

    /// Returns a new scope extending `self` with `property` asserted (`holds == true`)
    /// or negated (`holds == false`) for symbol `name`.
    ///
    /// Charges `1 + name.len()` work units, validates `name`, checks consistency,
    /// and validates the resulting storage against `LimitScope::Value`. On any
    /// error or cancellation, `self` and `context.retained()` are unchanged.
    ///
    /// # Errors
    ///
    /// `Fault(Syntax)` when `name` is not a valid symbol name; `Fault(Unsupported)`
    /// for reserved names (`pi`, `i`, `undefined`); `Fault(ContradictoryAssumptions)`
    /// when the resulting six-class mask for `name` is empty; `ResourceLimit`
    /// when `max_work`, `max_nodes`, or `max_storage_bytes` is exceeded; and
    /// `Cancelled` or `DeadlineExceeded` from the context.
    pub fn with(
        &self,
        name: &str,
        property: Property,
        holds: bool,
        context: &mut Context,
    ) -> Result<Self> {
        context.charge((name.len() as u64).saturating_add(1))?;
        crate::term::check_name(name)?;
        let selected = if holds {
            property.mask()
        } else {
            ALL_CLASSES ^ property.mask()
        };
        let current = self.mask(name);
        let next = current & selected;
        if next == 0 {
            return Err(Error::new(
                FaultKind::ContradictoryAssumptions,
                None,
                "contradictory assumptions for symbol",
            ));
        }
        let self_storage = self.storage();
        let candidate = if next == current || self.masks.contains_key(name) {
            self_storage
        } else {
            Storage::new(
                self_storage.nodes.saturating_add(1),
                self_storage
                    .bytes
                    .saturating_add((name.len() as u64).saturating_add(1)),
            )
        };
        context.check_storage(candidate, LimitScope::Value)?;
        if next == current {
            return Ok(self.clone());
        }
        let mut masks = self.masks.clone();
        masks.insert(String::from(name), next);
        Ok(Self { masks })
    }

    /// Merges two assumption scopes by intersecting their six-class masks per symbol.
    ///
    /// Performs a deterministic sorted merge over both maps, charging one unit
    /// for header work and one unit per distinct symbol visited. Validates the
    /// resulting storage against `LimitScope::Value`. On error or cancellation,
    /// both inputs and `context.retained()` remain unchanged.
    ///
    /// # Errors
    ///
    /// `Fault(ContradictoryAssumptions)` when any symbol present in both scopes
    /// has an empty mask intersection; `ResourceLimit` when `max_work`,
    /// `max_nodes`, or `max_storage_bytes` is exceeded; and `Cancelled` or
    /// `DeadlineExceeded` from the context.
    pub fn merge(&self, other: &Self, context: &mut Context) -> Result<Self> {
        context.charge(1)?;
        let mut merged = BTreeMap::new();
        let mut nodes: u64 = 1;
        let mut bytes: u64 = 8;
        let mut left = self.masks.iter().peekable();
        let mut right = other.masks.iter().peekable();
        loop {
            match (left.peek(), right.peek()) {
                (None, None) => break,
                (Some(&(key, &mask)), None) => {
                    context.charge(1)?;
                    nodes = nodes.saturating_add(1);
                    bytes = bytes.saturating_add((key.len() as u64).saturating_add(1));
                    context.check_storage(Storage::new(nodes, bytes), LimitScope::Value)?;
                    merged.insert(key.clone(), mask);
                    left.next();
                }
                (None, Some(&(key, &mask))) => {
                    context.charge(1)?;
                    nodes = nodes.saturating_add(1);
                    bytes = bytes.saturating_add((key.len() as u64).saturating_add(1));
                    context.check_storage(Storage::new(nodes, bytes), LimitScope::Value)?;
                    merged.insert(key.clone(), mask);
                    right.next();
                }
                (Some(&(left_key, &left_mask)), Some(&(right_key, &right_mask))) => {
                    context.charge(1)?;
                    match left_key.cmp(right_key) {
                        Ordering::Less => {
                            nodes = nodes.saturating_add(1);
                            bytes = bytes.saturating_add((left_key.len() as u64).saturating_add(1));
                            context.check_storage(Storage::new(nodes, bytes), LimitScope::Value)?;
                            merged.insert(left_key.clone(), left_mask);
                            left.next();
                        }
                        Ordering::Greater => {
                            nodes = nodes.saturating_add(1);
                            bytes =
                                bytes.saturating_add((right_key.len() as u64).saturating_add(1));
                            context.check_storage(Storage::new(nodes, bytes), LimitScope::Value)?;
                            merged.insert(right_key.clone(), right_mask);
                            right.next();
                        }
                        Ordering::Equal => {
                            let intersected = left_mask & right_mask;
                            if intersected == 0 {
                                return Err(Error::new(
                                    FaultKind::ContradictoryAssumptions,
                                    None,
                                    "contradictory assumptions for symbol",
                                ));
                            }
                            nodes = nodes.saturating_add(1);
                            bytes = bytes.saturating_add((left_key.len() as u64).saturating_add(1));
                            context.check_storage(Storage::new(nodes, bytes), LimitScope::Value)?;
                            merged.insert(left_key.clone(), intersected);
                            left.next();
                            right.next();
                        }
                    }
                }
            }
        }
        context.check_storage(Storage::new(nodes, bytes), LimitScope::Value)?;
        Ok(Self { masks: merged })
    }

    /// Queries whether symbol `name` satisfies `property` under `self`.
    ///
    /// Charges `1 + name.len()` work units, validates `name`, and decides
    /// `(Truth::True, Evidence::Proved)`, `(Truth::False, Evidence::Refuted)`,
    /// or `(Truth::Unknown, Evidence::Unknown)`. Never produces or upgrades
    /// `Evidence::NumericEvidence`.
    ///
    /// # Errors
    ///
    /// `Fault(Syntax)` when `name` is not a valid symbol name; `Fault(Unsupported)`
    /// for reserved names (`pi`, `i`, `undefined`); and the request failures
    /// of the context charge.
    pub fn ask_symbol(
        &self,
        name: &str,
        property: Property,
        context: &mut Context,
    ) -> Result<(Truth, Evidence)> {
        context.charge((name.len() as u64).saturating_add(1))?;
        crate::term::check_name(name)?;
        Ok(decide(self.mask(name), property.mask()))
    }

    /// Formats `self` in canonical `scope_input` syntax (`name: prop, ...`),
    /// iterating symbols in `BTreeMap` byte order and writing the literals of
    /// [`Assumptions::mask_basis`] of each mask as facts of their own, a negated
    /// property with a `!` in front, as in `x: positive, x: !integer`.
    ///
    /// Returns an empty string when `self` is empty. Charges every output byte
    /// via [`Context::charge_output`] before appending so any limit failure or
    /// cancellation leaves no partial output.
    ///
    /// # Errors
    ///
    /// `Fault(Internal)` when an internal invariant is broken and a symbol
    /// carries a mask that no scope holds; `ResourceLimit` (`max_output_bytes`
    /// or `max_work`), `Cancelled`, or `DeadlineExceeded` from the context.
    pub(crate) fn format_scope(&self, context: &mut Context) -> Result<String> {
        if self.is_empty() {
            return Ok(String::new());
        }
        let mut out = String::new();
        let mut first = true;
        for (name, &mask) in &self.masks {
            let Some(basis) = Self::mask_basis(mask) else {
                return Err(internal("a class mask that no assumption scope holds"));
            };
            for &(property, holds) in basis {
                if !first {
                    context.charge_output(2)?;
                    out.push_str(", ");
                }
                let sign = if holds { "" } else { "!" };
                let prop = property.as_str();
                let bytes = (name.len() as u64)
                    .saturating_add(2)
                    .saturating_add(sign.len() as u64)
                    .saturating_add(prop.len() as u64);
                context.charge_output(bytes)?;
                out.push_str(name);
                out.push_str(": ");
                out.push_str(sign);
                out.push_str(prop);
                first = false;
            }
        }
        Ok(out)
    }

    /// The text of `self` where it stands as a value of its own: that of
    /// [`Assumptions::format_scope`], or `-` for a scope without facts, for which
    /// the grammar has no text. Charges every output byte before it is written.
    ///
    /// # Errors
    ///
    /// As [`Assumptions::format_scope`].
    pub(crate) fn format_display(&self, context: &mut Context) -> Result<String> {
        if self.is_empty() {
            context.charge_output(1)?;
            return Ok(String::from("-"));
        }
        self.format_scope(context)
    }

    /// Queries whether `term` satisfies `property` under `self`.
    ///
    /// Traverses `term` iteratively using an explicit heap stack (no native
    /// recursion), charging one work unit per node visited, and decides
    /// `(Truth::True, Evidence::Proved)`, `(Truth::False, Evidence::Refuted)`,
    /// or `(Truth::Unknown, Evidence::Unknown)`. Never produces or upgrades
    /// `Evidence::NumericEvidence`.
    ///
    /// # Errors
    ///
    /// `Fault(Internal)` if an internal term or stack invariant fails, and the
    /// request failures (`ResourceLimit`, `Cancelled`, `DeadlineExceeded`) of
    /// the context charges.
    pub fn query(
        &self,
        term: &Term,
        property: Property,
        context: &mut Context,
    ) -> Result<(Truth, Evidence)> {
        #[cfg(test)]
        let () = query_counter::record();
        let mask = self.eval_term_mask(term, context)?;
        Ok(decide(mask, property.mask()))
    }

    /// Iteratively evaluates the six-class possibility mask of `root` on an
    /// explicit heap stack.
    fn eval_term_mask(&self, root: &Term, context: &mut Context) -> Result<u8> {
        let mut stack = vec![EvalStep::Visit(root)];
        let mut values: Vec<u8> = Vec::new();
        while let Some(step) = stack.pop() {
            match step {
                EvalStep::Visit(node) => {
                    context.charge(1)?;
                    self.visit_node(node, &mut stack, &mut values)?;
                }
                EvalStep::CombinePower(exponent) => {
                    let Some(base_mask) = values.pop() else {
                        return Err(internal("missing base mask on assumption stack"));
                    };
                    values.push(power_mask(base_mask, exponent));
                }
                EvalStep::CombineProduct(coeff_mask, factor_count) => {
                    if values.len() < factor_count {
                        return Err(internal("missing factor mask on assumption stack"));
                    }
                    let start = values.len() - factor_count;
                    let mut masks = Vec::with_capacity(factor_count.saturating_add(1));
                    masks.push(coeff_mask);
                    masks.extend_from_slice(&values[start..]);
                    values.truncate(start);
                    values.push(group_masks(&masks, true));
                }
                EvalStep::CombineSum(constant_mask, coeff_masks) => {
                    let count = coeff_masks.len();
                    if values.len() < count {
                        return Err(internal("missing core mask on assumption stack"));
                    }
                    let start = values.len() - count;
                    let mut masks = Vec::with_capacity(count.saturating_add(1));
                    if let Some(c_mask) = constant_mask {
                        masks.push(c_mask);
                    }
                    for (idx, &coeff_mask) in coeff_masks.iter().enumerate() {
                        let core_mask = values[start + idx];
                        masks.push(group_masks(&[coeff_mask, core_mask], true));
                    }
                    values.truncate(start);
                    let sum_mask = if masks.is_empty() {
                        1
                    } else {
                        group_masks(&masks, false)
                    };
                    values.push(sum_mask);
                }
                EvalStep::CombineCall(id, literal_degree, arg_count) => {
                    if values.len() < arg_count {
                        return Err(internal("missing call argument mask on assumption stack"));
                    }
                    let start = values.len() - arg_count;
                    let result_mask = match (id, values.get(start).copied()) {
                        (Some(function_id), Some(arg_mask)) => {
                            infer_call(function_id, arg_mask, literal_degree)
                        }
                        _ => ALL_CLASSES,
                    };
                    values.truncate(start);
                    values.push(result_mask);
                }
            }
        }
        if values.len() != 1 {
            return Err(internal(
                "assumption evaluation stack did not yield one mask",
            ));
        }
        Ok(values[0])
    }

    /// Dispatches one visited `Term` node onto the value or work stack.
    fn visit_node<'a>(
        &self,
        node: &'a Term,
        stack: &mut Vec<EvalStep<'a>>,
        values: &mut Vec<u8>,
    ) -> Result<()> {
        match node.kind() {
            TermKind::Number => {
                let Some(value) = node.as_number() else {
                    return Err(internal("number term without rational value"));
                };
                values.push(number_mask(value));
            }
            TermKind::Constant => {
                if let Some(name) = node.as_constant() {
                    values.push(constant_mask(name));
                } else if node.as_real_algebraic().is_some() {
                    // Every canonical real algebraic constant has degree >= 3,
                    // so it is a nonzero non-integer real number (positive or
                    // negative non-integer real).
                    values.push(8 | 16);
                } else if node.as_complex_algebraic().is_some() {
                    // Every canonical complex algebraic constant is strictly
                    // non-real (Im != 0), matching the non-real complex class.
                    values.push(32);
                } else {
                    return Err(internal(
                        "constant term without named or algebraic identity",
                    ));
                }
            }
            TermKind::Symbol => {
                let Some(name) = node.as_symbol() else {
                    return Err(internal("symbol term without name"));
                };
                values.push(self.mask(name));
            }
            TermKind::Power => {
                let Some((base, exponent)) = node.as_power() else {
                    return Err(internal("power term without base and exponent"));
                };
                stack.push(EvalStep::CombinePower(exponent));
                stack.push(EvalStep::Visit(base));
            }
            TermKind::Product => {
                let Some((coeff, factors)) = node.as_product() else {
                    return Err(internal("product term without coefficient and factors"));
                };
                stack.push(EvalStep::CombineProduct(number_mask(coeff), factors.len()));
                for factor in factors.iter().rev() {
                    stack.push(EvalStep::Visit(factor));
                }
            }
            TermKind::Sum => {
                let Some((constant, coeffs, cores)) = node.as_sum() else {
                    return Err(internal(
                        "sum term without constant, coefficients, and cores",
                    ));
                };
                if coeffs.len() != cores.len() {
                    return Err(internal("sum coefficients and cores differ in length"));
                }
                let constant_mask = if constant.is_zero() {
                    None
                } else {
                    Some(number_mask(constant))
                };
                let coeff_masks: Vec<u8> = coeffs.iter().map(number_mask).collect();
                stack.push(EvalStep::CombineSum(constant_mask, coeff_masks));
                for core in cores.iter().rev() {
                    stack.push(EvalStep::Visit(core));
                }
            }
            TermKind::Call => {
                if node.call_class() != Some(CallClass::Registered) {
                    values.push(ALL_CLASSES);
                    return Ok(());
                }
                let Some(head) = node.as_call() else {
                    return Err(internal("call term without head name"));
                };
                let args = node.children();
                let id = registry::lookup(head.as_bytes());
                if id.is_none() {
                    values.push(ALL_CLASSES);
                    return Ok(());
                }
                let literal_degree =
                    id.and_then(|function_id| call_literal_degree(function_id, args));
                stack.push(EvalStep::CombineCall(id, literal_degree, args.len()));
                for arg in args.iter().rev() {
                    stack.push(EvalStep::Visit(arg));
                }
            }
            TermKind::Condition => {
                return Err(Error::new(
                    FaultKind::Syntax,
                    None,
                    "a condition has no value property",
                ));
            }
        }
        Ok(())
    }
}

impl StorageCost for Assumptions {
    /// One node plus one node per constrained symbol, and 8 base bytes plus
    /// `name.len() + 1` bytes per constrained symbol.
    fn storage(&self) -> Storage {
        let nodes = (self.masks.len() as u64).saturating_add(1);
        let bytes = self.masks.keys().fold(8_u64, |acc, name| {
            acc.saturating_add((name.len() as u64).saturating_add(1))
        });
        Storage::new(nodes, bytes)
    }
}

/// An explicit heap-stack step for iterative post-order mask evaluation.
enum EvalStep<'a> {
    Visit(&'a Term),
    CombinePower(i64),
    CombineProduct(u8, usize),
    CombineSum(Option<u8>, Vec<u8>),
    CombineCall(Option<FunctionId>, Option<i64>, usize),
}

/// Decides `(Truth, Evidence)` from a possibility mask and a target property mask.
pub(crate) const fn decide(mask: u8, target: u8) -> (Truth, Evidence) {
    if mask & target == 0 {
        (Truth::False, Evidence::Refuted)
    } else if mask & !target == 0 {
        (Truth::True, Evidence::Proved)
    } else {
        (Truth::Unknown, Evidence::Unknown)
    }
}

/// The six-class singleton mask of an exact rational number.
fn number_mask(value: &Rational) -> u8 {
    if value.is_zero() {
        1
    } else if value.is_positive() {
        if value.is_integer() { 2 } else { 8 }
    } else if value.is_integer() {
        4
    } else {
        16
    }
}

/// The six-class mask of a named constant (`pi` or `i`).
fn constant_mask(name: &str) -> u8 {
    match name {
        "pi" => 8,
        "i" => 32,
        _ => ALL_CLASSES,
    }
}

/// Extracts a positive integer literal degree from a root call's registry
/// metadata (`Degree` argument role, or implicit degree 2 when a `Root`
/// record has no `Degree` argument).
fn call_literal_degree(id: FunctionId, args: &[Term]) -> Option<i64> {
    if !matches!(registry::items(id).inference, FunctionInference::Root) {
        return None;
    }
    let record = registry::record(id);
    if let Some(position) = record
        .roles
        .iter()
        .take(record.arity)
        .position(|role| matches!(role, FunctionRole::Degree))
    {
        match args.get(position).and_then(Term::as_number) {
            Some(degree) if degree.is_integer() && degree.is_positive() => degree
                .numerator()
                .magnitude_u64()
                .and_then(|value| i64::try_from(value).ok()),
            _ => None,
        }
    } else {
        Some(2)
    }
}

/// Builds an `Internal` error with a fixed static diagnostic message.
fn internal(message: &'static str) -> Error {
    Error::new(FaultKind::Internal, None, message)
}
