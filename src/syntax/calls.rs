//! The user functions that an input may call: the table of their names and
//! arities, which the caller of a reader gives, and the names that hide them
//! at the place where the parser reads.
//!
//! The table holds no function, only what the grammar needs: whether `f(...)`
//! is a call of a user function and how many arguments it takes. It is no part
//! of the function registry, which stays static.

use std::collections::{BTreeMap, BTreeSet};

/// The names and the arities of the user functions that an input may call.
///
/// A program, a user function or an expression that is read with a table may
/// call a function of the table as `f(a, b)`, with as many arguments as the
/// table says. The form `call f(a, b)` is checked against the same arity, but
/// it may also name a function that the table does not hold. A local name of a
/// program or a function, such as that of a `let` or a parameter, hides the
/// function of the same name up to the end of its scope.
///
/// A name of the built-in functions, special forms, algebraic numbers,
/// collections or conditions, a truth value, or a reserved name such as `pi`
/// keeps its meaning whatever the table holds, so an entry with such a name
/// changes nothing. Neither does an entry whose name is no identifier, which no
/// input can call. The table holds and counts such entries like any other.
///
/// No public function reads an input with a table yet.
///
/// ```
/// use kalyx::syntax::UserCallTable;
///
/// let mut calls = UserCallTable::new();
/// calls.insert("area", 2);
/// assert_eq!(calls.arity("area"), Some(2));
/// assert_eq!(calls.arity("volume"), None);
/// assert_eq!(calls.len(), 1);
/// ```
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct UserCallTable {
    arities: BTreeMap<String, usize>,
}

impl UserCallTable {
    /// The table without functions.
    pub const fn new() -> Self {
        Self {
            arities: BTreeMap::new(),
        }
    }

    /// Adds the function `name` with `arity` parameters, in place of an
    /// earlier function of that name.
    pub fn insert(&mut self, name: &str, arity: usize) {
        self.arities.insert(String::from(name), arity);
    }

    /// The number of parameters of the function `name`, or `None` when the
    /// table does not hold it.
    pub fn arity(&self, name: &str) -> Option<usize> {
        self.arities.get(name).copied()
    }

    /// The number of functions in the table.
    pub fn len(&self) -> usize {
        self.arities.len()
    }

    /// Whether the table holds no function.
    pub fn is_empty(&self) -> bool {
        self.arities.is_empty()
    }
}

/// The table of an input and the local names that hide its functions where
/// the parser reads. A lookup charges nothing: the bytes of the name are
/// charged with its token.
pub(super) struct SyntaxCalls<'t> {
    /// The table, or `None` for a start symbol that reads no user function.
    table: Option<&'t UserCallTable>,
    /// The functions of the table that a local name hides.
    hidden: BTreeSet<&'t str>,
    /// The names of `hidden` in the order in which they were declared.
    order: Vec<&'t str>,
}

impl<'t> SyntaxCalls<'t> {
    /// The functions of `table`, none of them hidden.
    pub(super) const fn new(table: Option<&'t UserCallTable>) -> Self {
        Self {
            table,
            hidden: BTreeSet::new(),
            order: Vec::new(),
        }
    }

    /// The arity of the function `name` of the table, or `None` when the table
    /// does not hold it or a local name hides it.
    pub(super) fn arity(&self, name: &str) -> Option<usize> {
        match self.table {
            Some(table) if !self.hidden.contains(name) => table.arity(name),
            _ => None,
        }
    }

    /// The mark of the names declared so far, for [`SyntaxCalls::restore`].
    pub(super) const fn mark(&self) -> usize {
        self.order.len()
    }

    /// Declares the local name `name`, which hides the function of that name
    /// up to the end of its scope.
    pub(super) fn declare(&mut self, name: &str) {
        let function = match self.table {
            Some(table) => table.arities.get_key_value(name),
            None => None,
        };
        // A name that is hidden already stays so: the scope that hid it ends
        // no earlier than this one.
        if let Some((name, _)) = function
            && self.hidden.insert(name)
        {
            self.order.push(name);
        }
    }

    /// Ends the scopes that began at `mark`: takes back the names declared
    /// since.
    pub(super) fn restore(&mut self, mark: usize) {
        while self.order.len() > mark {
            if let Some(name) = self.order.pop() {
                self.hidden.remove(name);
            }
        }
    }
}
