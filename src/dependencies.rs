//! Static lexical-scope dependency extraction over compiled units.
//!
//! This module extracts the direct names that a span-free compiled unit reads
//! from outside itself:
//!
//! - [`free_read_names`] computes the complete set of free read names
//!   (symbols and direct user function calls) of a [`CompiledUnit`].
//! - [`extract_dependencies`] projects that set onto a read-only set of bound
//!   session names (`bound_names`), reading names only and never inspecting
//!   session values.
//! - [`DependencySet`] holds the resulting names in strictly ascending UTF-8
//!   byte order (`String::cmp`) and encodes canonically as a `list` (`0x45`) of
//!   `text` (`0x44`) values through [`DependencySet::encode`].
//!
//! Extraction is strictly direct: calling a user function `f` records `"f"`
//! together with the free read names of its arguments without expanding `f`'s
//! body, matching capture-by-freeze closure semantics.
//!
//! ```
//! use std::collections::BTreeSet;
//!
//! use kalyx::context::CancelFlag;
//! use kalyx::dependencies::{CompiledUnit, extract_dependencies, free_read_names};
//! use kalyx::syntax::{UserCallTable, parse_with_calls};
//! use kalyx::{Context, Limits};
//!
//! let mut context = Context::new(Limits::new(), CancelFlag::new());
//! let expr = parse_with_calls("a*x + b", &UserCallTable::new(), &mut context)?;
//!
//! let free = free_read_names(CompiledUnit::Expr(&expr), &mut context)?;
//! assert_eq!(free.len(), 3);
//!
//! let bound: BTreeSet<String> = ["a", "b", "c"].into_iter().map(String::from).collect();
//! let deps = extract_dependencies(CompiledUnit::Expr(&expr), &bound, &mut context)?;
//! assert_eq!(deps.names().iter().map(String::as_str).collect::<Vec<_>>(), vec!["a", "b"]);
//!
//! let wire = deps.encode(&mut context)?;
//! assert_eq!(wire, [0x01, 0x45, 0x02, 0xFF, 0x44, 0x01, 0xFF, b'a', 0x44, 0x01, 0xFF, b'b']);
//! # Ok::<(), kalyx::Error>(())
//! ```

use std::collections::BTreeSet;

use crate::context::{Storage, StorageCost};
use crate::encoding::encode_value;
use crate::program::{CompiledCall, CompiledExpr, CompiledFunction, CompiledProgram};
use crate::term::Term;
use crate::value::{List, Text, Value};
use crate::{Context, LimitScope, Result};

/// A span-free compiled unit from which direct lexical dependencies can be
/// extracted.
///
/// The enum is marked `#[non_exhaustive]` because later releases may add new
/// compiled unit kinds.
///
/// ```compile_fail,E0004
/// use kalyx::dependencies::CompiledUnit;
///
/// fn tag(unit: CompiledUnit<'_>) -> u8 {
///     match unit {
///         CompiledUnit::Term(_) => 0,
///         CompiledUnit::Expr(_) => 1,
///         CompiledUnit::Function(_) => 2,
///         CompiledUnit::Program(_) => 3,
///         CompiledUnit::Call(_) => 4,
///     }
/// }
/// ```
#[non_exhaustive]
#[derive(Clone, Copy, Debug)]
pub enum CompiledUnit<'a> {
    /// A canonical symbolic term.
    Term(&'a Term),
    /// A compiled expression that may contain user function calls.
    Expr(&'a CompiledExpr),
    /// A compiled user function definition.
    Function(&'a CompiledFunction),
    /// A compiled program block.
    Program(&'a CompiledProgram),
    /// A compiled top-level user function call form.
    Call(&'a CompiledCall),
}

/// A finite set of direct session binding names or free read names in strictly
/// ascending UTF-8 byte order (`String::cmp`).
///
/// A `DependencySet` holds names only, never session values. Its storage cost
/// is one node and the UTF-8 byte length for each name in the set.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct DependencySet {
    names: BTreeSet<String>,
}

impl DependencySet {
    /// Returns the names in strictly ascending UTF-8 byte order.
    #[must_use]
    pub fn names(&self) -> &BTreeSet<String> {
        &self.names
    }

    /// Returns `true` when the set contains no names.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.names.is_empty()
    }

    /// Returns the number of names in the set.
    #[must_use]
    pub fn len(&self) -> usize {
        self.names.len()
    }

    /// Encodes this dependency set in the canonical binary wire format as a
    /// `list` (`0x45`) of `text` (`0x44`) values in strictly ascending UTF-8
    /// byte order.
    ///
    /// An empty set encodes as `[0x01, 0x45, 0xFF]`. Encoding delegates to
    /// [`crate::encoding::encode_value`], checking work, depth, value storage,
    /// and `max_output_bytes` before charging output; any failure or
    /// cancellation leaves `context.output_used()` and `context.retained()`
    /// unchanged and produces no partial output.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit`, `Cancelled`, or `DeadlineExceeded` if building
    /// the canonical list value or encoding it exceeds the request context
    /// limits, is cancelled, or passes the deadline.
    pub fn encode(&self, context: &mut Context) -> Result<Vec<u8>> {
        let value = self.to_list_value(context)?;
        encode_value(&value, context)
    }

    /// Builds the canonical `Value` representation (`list` of `text` in UTF-8
    /// byte order) under the request context's work and storage limits.
    pub(crate) fn to_list_value(&self, context: &mut Context) -> Result<Value> {
        let count = self.names.len();
        // `usize` is 64 bits wide on every target of the library.
        context.charge(count as u64)?;
        // A list costs one node and eight bytes, and so does each text, with
        // its UTF-8 bytes.
        let mut storage = Storage::new(1, 8);
        for name in &self.names {
            let text = Storage::new(1, (name.len() as u64).saturating_add(8));
            storage = storage.saturating_add(text);
        }
        context.check_storage(storage, LimitScope::Value)?;
        let mut items = Vec::with_capacity(count);
        for name in &self.names {
            let text = Text::new(name, context)?;
            items.push(Value::from_text(text, context)?);
        }
        let list = List::from_values(&items, context)?;
        Value::from_list(list, context)
    }
}

impl StorageCost for DependencySet {
    /// One node and the UTF-8 byte length for each name in the set.
    fn storage(&self) -> Storage {
        self.names.iter().fold(Storage::ZERO, |cost, name| {
            cost.saturating_add(Storage::new(1, name.len() as u64))
        })
    }
}

/// Computes the complete set of direct free read names (symbols and user
/// function call targets) of `unit` under lexical scope rules.
///
/// For [`CompiledUnit::Term`], this delegates to [`Term::free_symbols`] and
/// checks the resulting [`DependencySet`] storage cost against `max_nodes` and
/// `max_storage_bytes` (`LimitScope::Value`). For the four compiled program
/// units, traversal uses an explicit heap stack, charges one work unit per
/// visited node, parameter, and top-level function or call form, and checks
/// storage before copying any name.
///
/// # Errors
///
/// Returns `ResourceLimit`, `Cancelled`, or `DeadlineExceeded` when traversal
/// or storage admission fails, or `Fault(Internal)` for a malformed compiled
/// unit.
pub fn free_read_names(unit: CompiledUnit<'_>, context: &mut Context) -> Result<DependencySet> {
    let names = match unit {
        CompiledUnit::Term(term) => {
            let symbols = term.free_symbols(context)?;
            let cost = symbols.iter().fold(Storage::ZERO, |acc, name| {
                acc.saturating_add(Storage::new(1, name.len() as u64))
            });
            context.check_storage(cost, LimitScope::Value)?;
            symbols
        }
        CompiledUnit::Expr(expr) => expr.free_names(context)?,
        CompiledUnit::Function(function) => function.free_names(context)?,
        CompiledUnit::Program(program) => program.free_names(context)?,
        CompiledUnit::Call(call) => call.free_names(context)?,
    };
    Ok(DependencySet {
        names: names.into_iter().collect(),
    })
}

/// Extracts the direct session binding names read by `unit`, projected onto
/// `bound_names`.
///
/// This computes `FreeReads(unit, empty, empty) intersect bound_names` without
/// inspecting any session values. Each candidate free read name is charged one
/// work unit while checking membership in `bound_names` (polling cancellation
/// and deadline), and only the retained names are checked against `max_nodes`
/// and `max_storage_bytes` (`LimitScope::Value`) and copied into the returned
/// [`DependencySet`].
///
/// # Errors
///
/// Returns `ResourceLimit`, `Cancelled`, or `DeadlineExceeded` when traversal,
/// membership filtering, or storage admission fails, or `Fault(Internal)` for
/// a malformed compiled unit.
pub fn extract_dependencies(
    unit: CompiledUnit<'_>,
    bound_names: &BTreeSet<String>,
    context: &mut Context,
) -> Result<DependencySet> {
    extract_with(unit, |name| bound_names.contains(name), context)
}

/// Shared crate-internal projection over an arbitrary name-membership
/// predicate (such as a session binding table's key set) so callers never need
/// to clone unused binding names.
pub(crate) fn extract_with(
    unit: CompiledUnit<'_>,
    mut include: impl FnMut(&str) -> bool,
    context: &mut Context,
) -> Result<DependencySet> {
    let names = match unit {
        CompiledUnit::Term(term) => {
            let candidates = term.free_symbols(context)?;
            let mut kept = Vec::new();
            let mut cost = Storage::ZERO;
            for name in candidates {
                context.charge(1)?;
                if include(&name) {
                    cost = cost.saturating_add(Storage::new(1, name.len() as u64));
                    kept.push(name);
                }
            }
            context.check_storage(cost, LimitScope::Value)?;
            kept
        }
        CompiledUnit::Expr(expr) => expr.free_names_filtered(include, context)?,
        CompiledUnit::Function(function) => function.free_names_filtered(include, context)?,
        CompiledUnit::Program(program) => program.free_names_filtered(include, context)?,
        CompiledUnit::Call(call) => call.free_names_filtered(include, context)?,
    };
    Ok(DependencySet {
        names: names.into_iter().collect(),
    })
}
