//! The named values and the assumptions of a session with their storage.

use std::collections::{BTreeMap, BTreeSet};

use crate::assumptions::Assumptions;
use crate::context::{Storage, StorageCost};
use crate::value::Value;

/// The bindings and the assumptions of a session: its values by name, in the
/// byte order of the names, what its requests assume of the symbols, and the
/// storage of all of them.
///
/// The total is kept beside the values and changed with them, as is the number of
/// the user functions among them, so reading either visits no binding.
#[derive(Debug, Default)]
pub(crate) struct Bindings {
    values: BTreeMap<String, Value>,
    assumptions: Assumptions,
    // Invariant: the sum of `binding_storage` over `values` and of
    // `scope_storage` of `assumptions`.
    total: Storage,
    // Invariant: the number of user functions among `values`.
    functions: usize,
}

/// The values that the operands of a request can name, and what the request
/// assumes of the symbols: those of a session.
#[derive(Clone, Copy, Debug)]
pub(crate) struct NamedValues<'a> {
    values: &'a BTreeMap<String, Value>,
    assumptions: &'a Assumptions,
    has_functions: bool,
    open: Option<&'a BTreeSet<String>>,
}

impl<'a> NamedValues<'a> {
    /// The names of `values`, under `assumptions`, for texts that call no user
    /// function.
    pub(crate) const fn new(
        values: &'a BTreeMap<String, Value>,
        assumptions: &'a Assumptions,
    ) -> Self {
        Self {
            values,
            assumptions,
            has_functions: false,
            open: None,
        }
    }

    /// These names, of which those of `open` stand for a value as if it were written
    /// there: a `derivative` or a `substitute` around such a name binds its variable in the
    /// value as well.
    pub(crate) const fn with_open(mut self, open: &'a BTreeSet<String>) -> Self {
        self.open = Some(open);
        self
    }

    /// These names under `assumptions` instead.
    pub(crate) const fn under(mut self, assumptions: &'a Assumptions) -> Self {
        self.assumptions = assumptions;
        self
    }

    /// Whether `name` stands for its value as if this were written there.
    pub(crate) fn is_open(self, name: &str) -> bool {
        self.open.is_some_and(|open| open.contains(name))
    }

    /// Whether an operand of the session can call one of the values, a user function.
    pub(crate) const fn has_functions(self) -> bool {
        self.has_functions
    }

    /// Whether no value has a name.
    pub(crate) fn is_empty(self) -> bool {
        self.values.is_empty()
    }

    /// The number of names.
    pub(crate) fn len(self) -> usize {
        self.values.len()
    }

    /// The names with their values, in the order of the bytes of the names.
    pub(crate) fn iter(self) -> impl Iterator<Item = (&'a String, &'a Value)> {
        self.values.iter().inspect(|_| {
            #[cfg(test)]
            visits::record();
        })
    }

    /// The assumptions about the symbols.
    pub(crate) const fn assumptions(self) -> &'a Assumptions {
        self.assumptions
    }

    /// The value of `name`, found with a number of comparisons that is
    /// logarithmic in the number of names; no other value is looked at.
    pub(crate) fn get(self, name: &str) -> Option<&'a Value> {
        #[cfg(test)]
        visits::record();
        self.values.get(name)
    }

    /// Whether `name` is bound, found by key lookup without reading any value.
    pub(crate) fn contains_name(self, name: &str) -> bool {
        #[cfg(test)]
        visits::record();
        self.values.contains_key(name)
    }
}

/// A change of the bindings or of the assumptions that a request computed and
/// that step 9 of its order commits.
#[derive(Debug)]
pub(crate) enum Change {
    /// Binds the name to the value, in place of a value that it had.
    Bind(String, Value),
    /// Removes the binding of the name, if there is one.
    Remove(String),
    /// Removes every binding; the assumptions stay.
    Clear,
    /// Puts these assumptions in place of those of the session.
    Assume(Assumptions),
}

/// What the binding of `name` to `value` retains: the storage of the value,
/// which has at least one node, and the bytes of the name.
fn binding_storage(name: &str, value: &Value) -> Storage {
    // `usize` is 64 bits wide on every target of the library.
    value
        .storage()
        .saturating_add(Storage::new(0, name.len() as u64))
}

/// 1 for a user function and 0 for every other value.
fn count_function(value: &Value) -> usize {
    usize::from(value.as_user_function().is_some())
}

/// What the assumptions `scope` of a session retain: nothing without a fact, so
/// a session that assumes nothing counts its bindings alone.
fn scope_storage(scope: &Assumptions) -> Storage {
    if scope.is_empty() {
        Storage::ZERO
    } else {
        scope.storage()
    }
}

impl Bindings {
    /// The number of bindings.
    pub(crate) fn len(&self) -> usize {
        self.values.len()
    }

    /// Whether there is no binding.
    pub(crate) fn is_empty(&self) -> bool {
        self.values.is_empty()
    }

    /// The storage of all bindings and of the assumptions.
    pub(crate) const fn total(&self) -> Storage {
        self.total
    }

    /// What the requests of the session assume.
    pub(crate) const fn assumptions(&self) -> &Assumptions {
        &self.assumptions
    }

    /// What the operands of the requests can name, and the assumptions.
    pub(crate) const fn named(&self) -> NamedValues<'_> {
        NamedValues {
            values: &self.values,
            assumptions: &self.assumptions,
            has_functions: self.functions > 0,
            open: None,
        }
    }

    /// The value bound to `name`, as [`NamedValues::get`] finds it.
    pub(crate) fn get(&self, name: &str) -> Option<&Value> {
        self.named().get(name)
    }

    /// The bound names, in their byte order.
    pub(crate) fn names(&self) -> impl Iterator<Item = &str> {
        self.values.keys().map(|name| {
            #[cfg(test)]
            visits::record();
            name.as_str()
        })
    }

    /// The storage of all bindings and of the assumptions once `change` is
    /// applied, where a binding that is replaced or removed no longer counts, nor
    /// do assumptions that are replaced.
    pub(crate) fn total_after(&self, change: &Change) -> Storage {
        match change {
            Change::Bind(name, value) => self
                .total_without(name)
                .saturating_add(binding_storage(name, value)),
            Change::Remove(name) => self.total_without(name),
            Change::Clear => scope_storage(&self.assumptions),
            Change::Assume(scope) => self
                .total
                .saturating_sub(scope_storage(&self.assumptions))
                .saturating_add(scope_storage(scope)),
        }
    }

    /// The storage of all but the binding of `name`.
    fn total_without(&self, name: &str) -> Storage {
        match self.get(name) {
            Some(value) => self.total.saturating_sub(binding_storage(name, value)),
            None => self.total,
        }
    }

    /// Applies `change`, and returns the number of bindings that it removed.
    pub(super) fn apply(&mut self, change: Change) -> usize {
        self.total = self.total_after(&change);
        match change {
            Change::Bind(name, value) => {
                self.functions += count_function(&value);
                if let Some(before) = self.values.insert(name, value) {
                    self.functions -= count_function(&before);
                }
                0
            }
            Change::Remove(name) => match self.values.remove(&name) {
                Some(before) => {
                    self.functions -= count_function(&before);
                    1
                }
                None => 0,
            },
            Change::Clear => {
                let removed = self.values.len();
                self.values.clear();
                self.functions = 0;
                removed
            }
            Change::Assume(scope) => {
                self.assumptions = scope;
                0
            }
        }
    }
}

/// The count of the bindings that a computation looked at, for the test of
/// what a read costs.
#[cfg(test)]
pub(super) mod visits {
    use std::cell::Cell;

    thread_local! {
        static COUNT: Cell<u64> = const { Cell::new(0) };
    }

    pub(super) fn record() {
        COUNT.with(|count| count.set(count.get().saturating_add(1)));
    }

    /// The bindings looked at since the last call.
    pub(in crate::session) fn take() -> u64 {
        COUNT.with(|count| count.replace(0))
    }
}
