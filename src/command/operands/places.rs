//! Where the names of an expression are written, and another text of the expression
//! for the values that a `derivative` or a `substitute` in it would change.
//!
//! A value stands in the syntax tree in the place of its name, also in the first
//! operand of a `derivative` or a `substitute`. When such a call binds a symbol that
//! the value has, [`Names::read`] writes the expression again with another symbol for
//! it and reads this text. The variable of a `derivative` is also a symbol outside the
//! call, so in the new text a `substitute` around the call gives the other symbol the
//! value of the first one. A variable that is itself the name of a value gets one too.
//!
//! The value of a call of a user function is open there: it was found with the bound
//! symbols as its arguments, so they are bound in it too. Such a symbol gets no other name,
//! and where it needs one, the operand has no value.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

use crate::functions::{Within, build_part};
use crate::number::Rational;
use crate::program::CAPTURED;
use crate::session::NamedValues;
use crate::syntax::SyntaxTree;
use crate::syntax::tree::{SyntaxNode, SyntaxRange, SyntaxShape, text_at};
use crate::term::Term;
use crate::{Context, Error, ErrorKind, FaultKind, LimitField, LimitId, Result};

use super::terms::{Takes, named_value};
use super::{Names, fault_apart, fresh_symbol, words};

/// The symbols of an expression, from the left to the right, and the calls that have
/// some of them in their first operand.
pub(super) struct Places<'t> {
    text: &'t str,
    range: SyntaxRange,
    symbols: Vec<Symbol<'t>>,
    /// By the end of the first operand, the last one first. So the calls in the order of a
    /// `derivative` come before it, and those in its first operand after it.
    calls: Vec<Call<'t>>,
    /// Where the orders start that have the value 0, the last one first.
    zeros: Vec<usize>,
}

/// A symbol that is written in an expression.
#[derive(Clone)]
struct Symbol<'t> {
    node: usize,
    range: SyntaxRange,
    name: &'t str,
    /// The innermost call with the symbol in its first operand, by its position in
    /// [`Places::calls`].
    call: Option<usize>,
    role: Role,
    /// Whether this is a symbol of the value of the open name that is written there, which
    /// some call in the expression binds. It matters only where a call around it does.
    is_inner: bool,
}

/// What a symbol is.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Role {
    /// A symbol of the polynomial of a root, or in a part of an expression one that a call
    /// around the part binds.
    Plain,
    /// A symbol that a `substitute` around it binds.
    Bound,
    /// The variable of a `derivative` around it, the outermost one, by its position in
    /// [`Places::calls`]. When it is the name of a value, this stands beside the call.
    Variable(usize),
    /// Any other symbol. When it is the name of a value, this stands in its place.
    Free,
}

/// A `derivative`, a `substitute` or a root, which has a first operand. A root takes no
/// names there: its polynomial has only its own variable.
#[derive(Clone)]
struct Call<'t> {
    /// The innermost call with this one in its first operand.
    outer: Option<usize>,
    range: SyntaxRange,
    /// The end of the first operand.
    end: usize,
    /// The symbols that the call binds, with where they stand in it.
    binds: Vec<(&'t str, SyntaxRange)>,
    kind: CallKind,
    /// What is around the call in the whole expression.
    within: Within,
}

/// The kind of a [`Call`].
#[derive(Clone, Copy)]
enum CallKind {
    /// A root, or a call in the polynomial of one.
    Polynomial,
    Substitute,
    /// With its order while this can be 0: it is no numeral, and its value is not known.
    Derivative(Option<SyntaxRange>),
}

/// The calls around a symbol that bind one name.
#[derive(Default)]
struct Binders {
    substitutes: usize,
    /// The `derivative`s, the outermost first.
    derivatives: Vec<usize>,
}

/// The distinct names that are looked up, each with the position of its value.
type Known<'t> = BTreeMap<&'t str, Option<usize>>;

/// The symbols that the calls bind under another name, with this name.
type Captured<'t> = BTreeMap<&'t str, String>;

/// Reads a text into its syntax tree.
pub(super) type Read = fn(&str, &mut Context) -> Result<SyntaxTree>;

/// The values of the names of an expression.
struct Values<'n, 'a, 't> {
    names: &'n mut Names<'a>,
    takes: Takes<'n>,
    /// Reads an expression in the grammar of the operand.
    read: Read,
    known: Known<'t>,
    /// The expression.
    text: &'t str,
    /// The words of the expression and the symbols of all values, once a symbol needs
    /// another name.
    used: Option<BTreeSet<String>>,
    /// The free symbols of the values that were asked for them.
    free: BTreeMap<usize, BTreeSet<String>>,
    /// The positions of the values of open names.
    open: BTreeSet<usize>,
}

impl Values<'_, '_, '_> {
    /// The position of the value of `symbol`, if it is the name of one.
    fn of(&self, symbol: &Symbol<'_>) -> Option<usize> {
        match symbol.role {
            Role::Free if symbol.is_inner => None,
            Role::Free | Role::Variable(_) => self.known.get(symbol.name).copied().flatten(),
            Role::Bound | Role::Plain => None,
        }
    }
}

/// A text that is read instead of an expression.
struct Rewritten {
    text: String,
    /// Where the names of values start in it, each with the position of its value.
    names: BTreeMap<usize, usize>,
    /// Where the orders start in it that have the value 0.
    zeros: BTreeSet<usize>,
}

impl<'t> Places<'t> {
    /// The places in the expression with the `nodes` of the tree of `text`, which are in
    /// postorder, the first of them the node `first` of the tree. Charges nothing.
    pub(super) fn find(text: &'t str, nodes: &[SyntaxNode], first: usize) -> Result<Self> {
        let range = nodes
            .last()
            .map_or(SyntaxRange::new(0, 0), |root| root.range);
        let (mut symbols, mut calls) = (Vec::new(), Vec::<Call<'t>>::new());
        // The calls with a first operand that comes next, each with the last node of it.
        // A node comes after those below it, so backwards a call comes first.
        let mut ahead: Vec<(usize, Call<'t>)> = Vec::new();
        let mut around: Option<usize> = None;
        // Where the last outermost `defined` starts.
        let mut defined = usize::MAX;
        for (index, SyntaxNode { shape, range }) in nodes.iter().enumerate().rev() {
            let node = first + index;
            let in_defined = defined < range.start;
            while let Some(call) = around.map(|around| &calls[around])
                && range.start < call.range.start
            {
                around = call.outer;
            }
            if let Some((_, call)) = ahead.pop_if(|(operand, _)| *operand == node) {
                let outer = around;
                let in_polynomial = outer.is_some_and(|outer| calls[outer].is_polynomial());
                let kind = if in_polynomial {
                    CallKind::Polynomial
                } else {
                    call.kind
                };
                calls.push(Call {
                    outer,
                    kind,
                    end: range.end,
                    ..call
                });
                around = Some(calls.len() - 1);
            }
            let named = |range: SyntaxRange| Ok((text_at(text, range)?, range));
            let (operand, binds, kind) = match shape {
                SyntaxShape::Symbol => {
                    let name = text_at(text, *range)?;
                    let role = Role::Free;
                    symbols.push(Symbol {
                        node,
                        range: *range,
                        name,
                        call: around,
                        role,
                        is_inner: false,
                    });
                    continue;
                }
                SyntaxShape::Derivative {
                    expr,
                    variable,
                    order,
                } => {
                    let mut binds = vec![named(*variable)?];
                    let order = nodes.get(*order - first);
                    let order = match order.map(|order| (&order.shape, order.range)) {
                        Some((SyntaxShape::Number(order), _)) => {
                            if order.is_zero() {
                                binds.clear();
                            }
                            None
                        }
                        order => order.map(|(_, range)| range),
                    };
                    (*expr, binds, CallKind::Derivative(order))
                }
                SyntaxShape::Substitute { target, bindings } => {
                    let binds = bindings.iter().map(|left| named(left.name));
                    (*target, binds.collect::<Result<_>>()?, CallKind::Substitute)
                }
                SyntaxShape::RealRoot { polynomial, .. }
                | SyntaxShape::ComplexRoot { polynomial, .. } => {
                    (*polynomial, Vec::new(), CallKind::Polynomial)
                }
                SyntaxShape::Defined(_) if !in_defined => {
                    defined = range.start;
                    continue;
                }
                _ => continue,
            };
            let call = Call {
                outer: None,
                range: *range,
                end: range.end,
                binds,
                kind,
                within: Within {
                    opaque: in_defined || around.is_some(),
                    defined: in_defined,
                    in_term: false,
                },
            };
            ahead.push((operand, call));
        }
        symbols.reverse();
        let mut places = Self {
            text,
            range,
            symbols,
            calls,
            zeros: Vec::new(),
        };
        places.find_roles(|_, _, _| Ok(false))?;
        Ok(places)
    }

    /// Finds the role of every symbol. `is_zero` tells whether the order of a `derivative`,
    /// at its range and with what is around it, is 0: the call is then its first operand and
    /// binds nothing. When it is asked, the roles in the order and those of the calls before
    /// this one are found.
    fn find_roles(
        &mut self,
        mut is_zero: impl FnMut(&Self, SyntaxRange, Within) -> Result<bool>,
    ) -> Result<()> {
        let mut binders: BTreeMap<&str, Binders> = BTreeMap::new();
        // The calls around a symbol, the innermost last. From the right to the left each
        // of them comes and goes once.
        let mut around: Vec<usize> = Vec::new();
        for index in (0..self.symbols.len()).rev() {
            let mut inner = Vec::new();
            let mut next = self.symbols[index].call;
            while let Some(call) = next.filter(|call| around.last().is_none_or(|last| last < call))
            {
                inner.push(call);
                next = self.calls[call].outer;
            }
            while let Some(call) = around.pop_if(|call| next.is_none_or(|next| next < *call)) {
                for (name, _) in &self.calls[call].binds {
                    let binders = binders.entry(name).or_default();
                    match self.calls[call].kind {
                        CallKind::Derivative(_) => _ = binders.derivatives.pop(),
                        _ => binders.substitutes -= 1,
                    }
                }
            }
            for call in inner.into_iter().rev() {
                if let CallKind::Derivative(Some(order)) = self.calls[call].kind
                    && is_zero(self, order, self.calls[call].within)?
                {
                    self.calls[call].kind = CallKind::Derivative(None);
                    self.calls[call].binds.clear();
                    self.zeros.push(order.start);
                }
                for (name, _) in &self.calls[call].binds {
                    let binders = binders.entry(name).or_default();
                    match self.calls[call].kind {
                        CallKind::Derivative(_) => binders.derivatives.push(call),
                        _ => binders.substitutes += 1,
                    }
                }
                around.push(call);
            }
            let symbol = &mut self.symbols[index];
            let in_polynomial = symbol
                .call
                .is_some_and(|call| self.calls[call].is_polynomial());
            symbol.role = match binders.get(symbol.name) {
                _ if in_polynomial => Role::Plain,
                Some(binders) if binders.substitutes > 0 => Role::Bound,
                Some(binders) => {
                    let outermost = binders.derivatives.first();
                    outermost.map_or(Role::Free, |call| Role::Variable(*call))
                }
                None => Role::Free,
            };
        }
        Ok(())
    }

    /// The symbols that can be names of values, from the left to the right.
    fn names(&self) -> impl Iterator<Item = &Symbol<'t>> {
        let symbols = self.symbols.iter();
        symbols.filter(|symbol| matches!(symbol.role, Role::Free | Role::Variable(_)))
    }

    /// Where the names that `bindings` binds are written.
    pub(super) fn bound_ranges(
        &self,
        bindings: NamedValues<'_>,
    ) -> impl Iterator<Item = SyntaxRange> {
        let bound = self
            .names()
            .filter(move |symbol| bindings.get(symbol.name).is_some());
        bound.map(|symbol| symbol.range)
    }

    /// The range of the expression.
    pub(super) fn range(&self) -> SyntaxRange {
        self.range
    }

    /// Adds the symbols of the values of the open names in the first operand of a call, as
    /// far as some call binds them, with the values of these symbols outside it. Gives the
    /// positions of the values of these open names among `names`.
    ///
    /// It reads the terms of the values and not the conditions of function values. None gets
    /// here: a call under a bound variable refuses a function value that it is given or has
    /// captured, and no command that a program can run makes one. Once a function value can
    /// get here, the symbols of its condition count as well.
    fn add_inner<'a>(
        &mut self,
        names: &mut Names<'a>,
        bindings: NamedValues<'a>,
        known: &mut Known<'t>,
        takes: Takes<'_>,
        context: &mut Context,
    ) -> Result<BTreeSet<usize>> {
        let mut open = BTreeSet::new();
        let is_open = |symbol: &Symbol<'_>| symbol.call.is_some() && bindings.is_open(symbol.name);
        if !self.symbols.iter().any(is_open) {
            return Ok(open);
        }
        let binds = self.calls.iter().flat_map(|call| &call.binds);
        let binds: BTreeSet<&'t str> = binds.map(|(name, _)| *name).collect();
        let mut symbols = Vec::with_capacity(self.symbols.len());
        for symbol in std::mem::take(&mut self.symbols) {
            let position = known.get(symbol.name).copied().flatten();
            symbols.push(symbol.clone());
            let Some(position) = position.filter(|_| is_open(&symbol)) else {
                continue;
            };
            open.insert(position);
            let Ok(value) = &names.values[position].1 else {
                continue;
            };
            let free = value.term.free_symbols(context)?;
            let range = SyntaxRange::new(symbol.range.start, symbol.range.start);
            for name in free {
                let Some(&name) = binds.get(name.as_str()) else {
                    continue;
                };
                names.look_up(name, bindings, known, takes, context)?;
                symbols.push(Symbol {
                    name,
                    range,
                    is_inner: true,
                    ..symbol.clone()
                });
            }
        }
        self.symbols = symbols;
        Ok(open)
    }

    /// Whether no symbol of the expression can be the name of a value.
    pub(super) fn is_empty(&self) -> bool {
        self.names().next().is_none()
    }

    /// The part of the expression at `range`, with the calls in it, as an expression.
    fn part(&self, range: SyntaxRange) -> Result<Self> {
        let symbol = |place| self.symbols.partition_point(|at| at.range.start < place);
        let call = |place| self.calls.partition_point(|call| call.end > place);
        let calls = call(range.end)..call(range.start);
        let zero = |place| self.zeros.partition_point(|zero| *zero >= place);
        let inner = |call: usize| calls.contains(&call).then(|| call - calls.start);
        let mut part = Self {
            text: self.text,
            range,
            symbols: self.symbols[symbol(range.start)..symbol(range.end)].to_vec(),
            calls: self.calls[calls.clone()].to_vec(),
            zeros: self.zeros[zero(range.end)..zero(range.start)].to_vec(),
        };
        for call in &mut part.calls {
            call.outer = call.outer.and_then(inner);
        }
        for symbol in &mut part.symbols {
            symbol.call = symbol.call.and_then(inner);
        }
        let whole: Vec<Role> = part.symbols.iter().map(|symbol| symbol.role).collect();
        part.find_roles(|_, _, _| Ok(false))?;
        for (symbol, whole) in part.symbols.iter_mut().zip(whole) {
            if symbol.role == Role::Free && whole != Role::Free {
                symbol.role = Role::Plain;
            }
        }
        Ok(part)
    }

    /// Whether the expression, which is the order of a `derivative` that is `within` the
    /// operand, is 0 with the values of its names. It is read and built as the operand is.
    /// An error of it is none here, since the operand can do without this order: it is one
    /// where the building of the operand comes to it. Only when the work is used up, or the
    /// request is stopped, this is an error at once.
    fn is_zero(
        &self,
        within: Within,
        values: &mut Values<'_, '_, 't>,
        context: &mut Context,
    ) -> Result<bool> {
        if let [symbol] = self.symbols.as_slice()
            && symbol.range == self.range
        {
            let value = values.of(symbol);
            let value = value.and_then(|value| values.names.values[value].1.as_ref().ok());
            let number = value.map(|value| value.term.as_number());
            if let None | Some(Some(_)) = number {
                return Ok(number.flatten().is_some_and(Rational::is_zero));
            }
        }
        let mark = context.mark();
        let order = self.built(within, values, context);
        context.restore(mark);
        match order {
            Ok(order) => Ok(order.as_number().is_some_and(Rational::is_zero)),
            Err(error) if ends_request(&error) => Err(error.without_span()),
            Err(_) => Ok(false),
        }
    }

    /// The term of the expression, which is `within` the operand, with the values of its names.
    fn built(
        &self,
        within: Within,
        values: &mut Values<'_, '_, 't>,
        context: &mut Context,
    ) -> Result<Term> {
        let new = match self.rewritten(values, context)? {
            Some(new) => new,
            None => {
                let start = self.range.start;
                let named = self.symbols.iter();
                let named = named.filter_map(|symbol| Some((symbol, values.of(symbol)?)));
                let named = named.map(|(symbol, value)| (symbol.range.start - start, value));
                Rewritten {
                    text: String::from(text_at(self.text, self.range)?),
                    names: named.collect(),
                    zeros: self.zeros.iter().map(|zero| zero - start).collect(),
                }
            }
        };
        let tree = (values.read)(&new.text, context)?;
        values.names.nodes = named_nodes(&tree, &new.names);
        values.names.zeros = new.zeros;
        match values.takes {
            Takes::Function | Takes::Numeric => {
                build_part(&new.text, tree, values.names, within, context)
            }
            Takes::Term | Takes::Ring(_) => values.names.build(&new.text, tree, context),
        }
    }

    /// The symbols that a call binds around a value which has them, each with another name.
    /// Finding the free symbols of a value charges one walk of it.
    fn captured(
        &self,
        values: &mut Values<'_, '_, 't>,
        context: &mut Context,
    ) -> Result<Captured<'t>> {
        // The parts of the text in which a name is bound, and where the values stand.
        let mut parts: BTreeMap<&'t str, Vec<(usize, usize)>> = BTreeMap::new();
        for call in &self.calls {
            for (name, _) in &call.binds {
                let part = (call.range.start, call.end);
                parts.entry(name).or_default().push(part);
            }
        }
        let mut places: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        for symbol in &self.symbols {
            let Some(position) = values.of(symbol) else {
                continue;
            };
            let mut place = symbol.range.start;
            if let Role::Variable(call) = symbol.role {
                // The value stands in the `substitute` around this call, which also has
                // its order.
                let SyntaxRange { start, end } = self.calls[call].range;
                parts.entry(symbol.name).or_default().push((start, end));
                place = start;
            }
            places.entry(position).or_default().push(place);
        }
        let any = outermost(parts.values().flatten().copied().collect());
        let parts: Vec<_> = parts
            .into_iter()
            .map(|(name, parts)| (name, outermost(parts)))
            .collect();
        let stored = &values.names.values;
        let mut captured = BTreeMap::new();
        for (position, mut places) in places {
            places.sort_unstable();
            let Ok(value) = &stored[position].1 else {
                continue;
            };
            if values.open.contains(&position) || !meet(&places, &any) {
                continue;
            }
            let free = match values.free.get(&position) {
                Some(free) => free,
                None => {
                    let mut symbols = value.term.free_symbols(context)?;
                    if let Some((condition, _)) = &value.stored {
                        symbols.extend(condition.free_symbols(context)?);
                    }
                    let symbols = symbols.into_iter().collect();
                    &*values.free.entry(position).or_insert(symbols)
                }
            };
            let mut take = |(name, parts): &(&'t str, Vec<(usize, usize)>)| {
                if meet(&places, parts) {
                    captured.insert(*name, String::new());
                }
            };
            // A value can have many symbols and stand in many orders, each with few names.
            if free.len() < parts.len() {
                for symbol in free {
                    let part = parts.binary_search_by_key(&symbol.as_str(), |(name, _)| name);
                    if let Ok(part) = part {
                        take(&parts[part]);
                    }
                }
            } else {
                for part in parts.iter().filter(|(name, _)| free.contains(*name)) {
                    take(part);
                }
            }
        }
        if !captured.is_empty() {
            if values.used.is_none() {
                let mut used = words(values.text);
                used.extend(values.names.symbols(context)?);
                values.used = Some(used);
            }
            let used = values.used.get_or_insert_default();
            for (name, other) in &mut captured {
                *other = fresh_symbol(name, used);
            }
            // An order can take the same names as the expression with it.
            for other in captured.values() {
                used.remove(other);
            }
        }
        Ok(captured)
    }

    /// The expression with another name for every symbol that a call would take from a value,
    /// and with a `substitute` around each outermost `derivative` in whose first operand its
    /// variable is free, if that has another name or is the name of a value; `None` when this
    /// is the text itself. Charges one unit for each byte that is new.
    ///
    /// # Errors
    ///
    /// `Fault(Unsupported)`, when a symbol needs another name that is bound in an open value
    /// too, and the request failures.
    fn rewritten(
        &self,
        values: &mut Values<'_, '_, 't>,
        context: &mut Context,
    ) -> Result<Option<Rewritten>> {
        let captured = self.captured(values, context)?;
        // An open value has its symbols under their own names.
        let mut inner = self.symbols.iter().filter(|symbol| symbol.is_inner);
        let is_captured = |symbol: &Symbol<'_>| {
            matches!(symbol.role, Role::Bound | Role::Variable(_))
                && captured.contains_key(symbol.name)
        };
        if inner.any(is_captured) {
            return Err(Error::new(FaultKind::Unsupported, None, CAPTURED));
        }
        // What stands in the place of each range, and the value of the name in it.
        let mut edits: BTreeMap<(usize, usize), (Cow<'_, str>, Option<usize>)> = BTreeMap::new();
        let calls = self.calls.iter().filter(|call| !call.is_polynomial());
        let binds = calls.flat_map(|call| &call.binds).copied();
        let bound = self
            .symbols
            .iter()
            .filter(|symbol| matches!(symbol.role, Role::Bound | Role::Variable(_)));
        for (name, range) in binds.chain(bound.map(|symbol| (symbol.name, symbol.range))) {
            if let Some(other) = captured.get(name) {
                edits.insert((range.start, range.end), (Cow::Borrowed(other), None));
            }
        }
        for symbol in &self.symbols {
            let Role::Variable(call) = symbol.role else {
                continue;
            };
            let position = values.of(symbol);
            let other = captured.get(symbol.name);
            let SyntaxRange { start, end } = self.calls[call].range;
            if (other.is_none() && position.is_none()) || edits.contains_key(&(end, end)) {
                continue;
            }
            let variable = other.map_or(symbol.name, String::as_str);
            let value = format!(", {variable} = {})", symbol.name);
            edits.insert((start, start), (Cow::Borrowed("substitute("), None));
            edits.insert((end, end), (Cow::Owned(value), position));
        }
        if edits.is_empty() {
            return Ok(None);
        }
        edits.entry((self.range.end, self.range.end)).or_default();
        let mut new = Rewritten {
            text: String::new(),
            names: BTreeMap::new(),
            zeros: BTreeSet::new(),
        };
        let free = self.symbols.iter();
        let mut free = free
            .filter(|symbol| symbol.role == Role::Free)
            .filter_map(|symbol| Some((symbol.range.start, values.of(symbol)?)))
            .peekable();
        let zeros: BTreeSet<usize> = self.zeros.iter().copied().collect();
        let mut zeros = zeros.into_iter().peekable();
        let mut from = self.range.start;
        for ((start, stop), (edit, value)) in edits {
            let place = |old: usize| new.text.len() + (old - from);
            // An order can start with what is new, and a name of a value is none of it.
            while let Some(order) = zeros.next_if(|order| *order <= start) {
                new.zeros.insert(place(order));
            }
            while let Some((name, position)) = free.next_if(|(name, _)| *name < start) {
                new.names.insert(place(name), position);
            }
            // `usize` is 64 bits wide on every target of the library.
            context.charge(edit.len() as u64)?;
            let kept = SyntaxRange::new(from, start);
            new.text.push_str(text_at(self.text, kept)?);
            new.text.push_str(&edit);
            if let (Some(position), Some((_, name))) = (value, edit.rsplit_once(' ')) {
                new.names.insert(new.text.len() - name.len(), position);
            }
            from = stop;
        }
        Ok(Some(new))
    }
}

impl Call<'_> {
    /// Whether this is a root or in the polynomial of one.
    fn is_polynomial(&self) -> bool {
        matches!(self.kind, CallKind::Polynomial)
    }
}

/// The parts of `parts` that are in no other one, from the left to the right. Two parts
/// are apart, or one is in the other.
fn outermost(mut parts: Vec<(usize, usize)>) -> Vec<(usize, usize)> {
    parts.sort_unstable_by_key(|(start, end)| (*start, std::cmp::Reverse(*end)));
    let mut last = 0;
    parts.retain(|(_, end)| {
        let is_outermost = *end > last;
        last = last.max(*end);
        is_outermost
    });
    parts
}

/// Whether one of `places` is in one of `parts`, after its start. Both come from the
/// left to the right, and the parts are apart.
fn meet(places: &[usize], parts: &[(usize, usize)]) -> bool {
    if places.len() < parts.len() {
        places.iter().any(|place| {
            let after = parts.partition_point(|(start, _)| start < place);
            after
                .checked_sub(1)
                .is_some_and(|part| *place < parts[part].1)
        })
    } else {
        parts.iter().any(|(start, end)| {
            let first = places.partition_point(|place| place <= start);
            places.get(first).is_some_and(|place| place < end)
        })
    }
}

/// Whether `error` ends a request wherever it comes up: the work is used up, or the
/// request is stopped. Any other limit is one of the value that is built.
fn ends_request(error: &Error) -> bool {
    match error.kind() {
        ErrorKind::ResourceLimit => {
            let exceeded = error.exceeded();
            exceeded.is_some_and(|exceeded| *exceeded.id() == LimitId::Field(LimitField::Work))
        }
        ErrorKind::Cancelled | ErrorKind::DeadlineExceeded => true,
        ErrorKind::Fault(_) => false,
    }
}

/// A text that is read instead of an expression, and its tree.
type ReadInstead = (Cow<'static, str>, SyntaxTree);

/// The nodes of `tree` at which one of `names` starts, each with its value.
fn named_nodes(tree: &SyntaxTree, names: &BTreeMap<usize, usize>) -> BTreeMap<usize, usize> {
    let symbols = tree.nodes.iter().enumerate();
    let symbols = symbols.filter(|(_, node)| matches!(node.shape, SyntaxShape::Symbol));
    symbols
        .filter_map(|(index, node)| Some((index, *names.get(&node.range.start)?)))
        .collect()
}

impl<'a> Names<'a> {
    /// Adds the value of `name`, if `bindings` bind it and it is none of `known`, which then
    /// has it.
    fn look_up<'t>(
        &mut self,
        name: &'t str,
        bindings: NamedValues<'a>,
        known: &mut Known<'t>,
        takes: Takes<'_>,
        context: &mut Context,
    ) -> Result<()> {
        if known.contains_key(name) {
            return Ok(());
        }
        // `usize` is 64 bits wide on every target of the library.
        context.charge((name.len() as u64).saturating_add(1))?;
        let value = bindings.get(name);
        known.insert(name, value.map(|_| self.values.len()));
        if let Some(value) = value {
            let value = fault_apart(named_value(name, value, takes, context))?;
            self.values.push((String::from(name), value));
        }
        Ok(())
    }

    /// The names of the expression with `places` that `bindings` binds, in the places of
    /// its tree, or in those of the text and the tree that are read instead, by `read`.
    /// `read_part` reads a part of it that is an expression. No error has a span in that text.
    ///
    /// Charges for each distinct name, from the left to the right, its bytes and one
    /// unit, bound or not, and what the term of its value costs. When the first operand of
    /// some call has a name with a value, these are joined by a walk of each value for its
    /// symbols, where a call binds a symbol around it, and by the reading and building of
    /// each order that is neither a numeral nor a single symbol, or is the name of a value
    /// that can stand there and is no number, to see whether it is 0, if a symbol is in the
    /// first operand of its `derivative`. Another text is charged as every text is, and for
    /// each byte that is new. An open name in the first operand of a call costs a walk of its
    /// value more, and what a name costs for each symbol in it that a call binds.
    ///
    /// # Errors
    ///
    /// The request failures, and `Fault(Unsupported)` for a symbol that a call binds in an
    /// open value and that is also one of another value there.
    pub(super) fn read(
        bindings: NamedValues<'a>,
        mut places: Places<'_>,
        (read, read_part): (Read, Read),
        takes: Takes<'_>,
        context: &mut Context,
    ) -> Result<(Self, Option<ReadInstead>)> {
        let mut names = Self::default();
        let mut known = BTreeMap::new();
        for symbol in places.names() {
            names.look_up(symbol.name, bindings, &mut known, takes, context)?;
        }
        let open = places.add_inner(&mut names, bindings, &mut known, takes, context)?;
        let mut values = Values {
            names: &mut names,
            takes,
            read: read_part,
            known,
            text: text_at(places.text, places.range)?,
            used: None,
            free: BTreeMap::new(),
            open,
        };
        let mut symbols = places.symbols.iter();
        let is_in_operand =
            |symbol: &Symbol<'_>| symbol.call.is_some() && values.of(symbol).is_some();
        let rewritten = if symbols.any(is_in_operand) {
            places.find_roles(|places, order, within| {
                places.part(order)?.is_zero(within, &mut values, context)
            })?;
            places.rewritten(&mut values, context)?
        } else {
            None
        };
        if let Some(new) = rewritten {
            let tree = read(&new.text, context).map_err(Error::without_span)?;
            names.nodes = named_nodes(&tree, &new.names);
            names.zeros = new.zeros;
            names.is_rewritten = true;
            return Ok((names, Some((Cow::Owned(new.text), tree))));
        }
        let mut nodes = BTreeMap::new();
        let mut ranges = Vec::new();
        for symbol in &places.symbols {
            if let Some(position) = values.of(symbol) {
                ranges.push(symbol.range);
                nodes.insert(symbol.node, position);
            }
        }
        (names.nodes, names.ranges) = (nodes, ranges);
        names.zeros = places.zeros.into_iter().collect();
        Ok((names, None))
    }
}
