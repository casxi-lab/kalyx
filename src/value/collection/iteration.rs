//! Controlled iteration: lazy sequences of integers, list elements, positional
//! choices and the results of user functions.
//!
//! An [`IteratorValue`] is an immutable tree of nodes that are shared by
//! reference counting. A node pairs a [`Stage`], which says what is yielded
//! next, with the forecast of the elements that remain and the storage cost of
//! its subtree, so that neither is computed again from the values that the
//! stage retains. The stages `map` and `filter` hold a user function as a value.
//!
//! Every constructor computes the cost of its result first, checks it against
//! the limits of the context, charges it, and only then allocates the result.
//! It computes no element and calls no function. The elements come from the steps
//! in `driver`, which stop where a function has to be called, and the positions of
//! an enumeration from `enumeration`.
//!
//! An iterator can hold iterators, in its stages and in the values that these
//! retain, so its equality and its release walk what it holds with one explicit
//! worklist each, in `graph`. Its display writes the root stage only.
//!
//! The rules of this module are stated in the component contract,
//! `docs/components/value/contract.md`.

mod driver;
mod enumeration;
mod graph;
#[cfg(test)]
mod tests;

use std::cmp::Ordering;
use std::fmt;
use std::rc::Rc;

use crate::context::{Storage, StorageCost};
use crate::number::Integer;
use crate::{Context, Error, FaultKind, LimitField, LimitScope, Result, Settled, command};

use super::display::write_integer;
use super::tree::container;
use super::{List, Value, charge_copy, grow};
use crate::value::polynomial::push_charged;
use enumeration::{count_bytes, position_bytes};

pub(crate) use driver::{Call, Iterated, Iteration, Progress, own_cost};
pub(crate) use enumeration::EnumerationKind;
pub(crate) use graph::{check_depth, release_captures, same_closures};

pub use driver::{IteratorAdvance, IteratorStep};

/// The cost of an iterator beside its stages, one node and eight bytes.
const ITERATOR: Storage = Storage::new(1, 8);

/// The cost of a stage beside its forecast and what it holds, one node and 16
/// bytes.
const STAGE: Storage = Storage::new(1, 16);

/// How many elements an iterator has left.
#[derive(Clone, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum IteratorForecast {
    /// Every run that ends without an error yields exactly this many.
    Exact(Integer),
    /// The number is not known, and there may be none.
    Unknown,
    /// No run ends, though a step may fail.
    Never,
}

/// A lazy sequence of values: a state from which the next element follows.
///
/// An iterator is immutable. It is made by one of its checked constructors and
/// becomes a value by [`Value::from_iterator`]. Its storage cost counts
/// everything that it retains, such as the whole list that it goes through and the
/// functions that it applies, and a copy takes constant time and shares it.
/// [`step`](Self::step) yields one element after another, and
/// [`materialize`](Self::materialize) all of them.
///
/// ```
/// use kalyx::context::CancelFlag;
/// use kalyx::number::Integer;
/// use kalyx::value::{IteratorForecast, IteratorValue, Value};
/// use kalyx::{Context, Limits, Settled};
///
/// let mut context = Context::new(Limits::new(), CancelFlag::new());
/// let integer = |n: i64| Integer::from(n);
/// let range = IteratorValue::range(integer(0), integer(5), integer(2), &mut context)?;
/// assert_eq!(range.forecast(), &IteratorForecast::Exact(integer(3)));
/// let Settled::Value(list) = range.materialize(&mut context)? else {
///     return Ok(());
/// };
/// assert_eq!(list.display(&mut context)?, "list(0, 2, 4)");
/// let value = Value::from_iterator(range, &mut context)?;
/// assert_eq!(
///     value.display(&mut context)?,
///     "iterator(range, next=0, end=5, step=2)"
/// );
/// # Ok::<(), kalyx::Error>(())
/// ```
#[derive(Clone)]
pub struct IteratorValue {
    pub(crate) root: Rc<Node>,
}

/// One stage with what follows from it.
pub(crate) struct Node {
    pub(crate) stage: Stage,
    /// The cost of the stage and of the stages and values below it.
    pub(crate) cost: Storage,
    pub(crate) forecast: IteratorForecast,
}

impl Node {
    /// Moves the stage out of a node that is being dropped or that a step has
    /// opened, and leaves one that holds nothing.
    fn take_stage(&mut self) -> Stage {
        let nothing = Stage::Count {
            next: Integer::from(0_u64),
            step: Integer::from(0_u64),
        };
        std::mem::replace(&mut self.stage, nothing)
    }
}

impl Drop for Node {
    /// Releases what the node holds without native recursion.
    fn drop(&mut self) {
        graph::release(self.take_stage());
    }
}

/// What an iterator goes through, and the state that it has reached.
///
/// A finished iterator keeps its stage: whether it has finished follows from
/// the state, and there is no stage for it. A copy shares the nodes and the
/// values in it.
#[derive(Clone)]
pub(crate) enum Stage {
    /// The integers from `next` in steps of `step`, which is not zero, up to
    /// but excluding `end`.
    Range {
        next: Integer,
        end: Integer,
        step: Integer,
    },
    /// The integers from `next` in steps of `step`, which is not zero, without
    /// end.
    Count { next: Integer, step: Integer },
    /// One value, again and again.
    Repeat(Value),
    /// The elements of the list `source` from `position` on.
    List { source: Value, position: usize },
    /// Pairs of the elements of two iterators, up to the end of the first one
    /// that ends. A step asks one side only, so `pending` keeps an element of
    /// the left side until the right side has answered.
    Zip {
        left: Rc<Node>,
        right: Rc<Node>,
        pending: Option<Value>,
    },
    /// The results of `function`, a user function, for the elements of `source`.
    Map { source: Rc<Node>, function: Value },
    /// The elements of `source` for which `function`, a user function, gives true.
    Filter { source: Rc<Node>, function: Value },
    /// Tuples of the elements at chosen positions of the lists `sources`,
    /// whose lengths are `lengths`. The next choice is `positions`; once
    /// `done`, they are those of the last one. `k` is zero for a product, and
    /// otherwise the number of positions, which is at least one and at most
    /// the length of the source.
    Enumeration {
        kind: EnumerationKind,
        sources: Vec<Value>,
        lengths: Vec<usize>,
        k: usize,
        positions: Vec<usize>,
        done: bool,
    },
}

impl Stage {
    /// The `filter`, or else the `map`, of `source` by `function`.
    pub(crate) const fn applied(source: Rc<Node>, function: Value, is_filter: bool) -> Self {
        if is_filter {
            Self::Filter { source, function }
        } else {
            Self::Map { source, function }
        }
    }
}

impl IteratorValue {
    /// The integers from `start` in steps of `step`, up to but excluding
    /// `end`: upwards for a positive step and downwards for a negative one.
    ///
    /// # Errors
    ///
    /// `ResourceLimit` naming `max_integer_bits` when an argument has more
    /// bits, and after that `Fault(InvalidInterval)` when `step` is zero;
    /// otherwise as [`Text::new`](super::Text::new).
    pub fn range(
        start: Integer,
        end: Integer,
        step: Integer,
        context: &mut Context,
    ) -> Result<Self> {
        context.charge(1)?;
        context.check(LimitField::IntegerBits, start.bits())?;
        context.check(LimitField::IntegerBits, end.bits())?;
        check_step(&step, context)?;
        let held = grow(start.storage(), end.storage(), context)?;
        let held = grow(held, step.storage(), context)?;
        // The count takes arithmetic on numbers as large as the arguments, so
        // the arguments are checked first.
        grow(grow(ITERATOR, STAGE, context)?, held, context)?;
        let forecast = IteratorForecast::Exact(range_count(&start, &end, &step, context)?);
        let cost = admit_stage(&forecast, held, context)?;
        let stage = Stage::Range {
            next: start,
            end,
            step,
        };
        Ok(Self::new(stage, cost, forecast))
    }

    /// The integers from `start` in steps of `step`, without end. A step fails
    /// when the integer that it yields has more than `max_integer_bits` bits.
    ///
    /// # Errors
    ///
    /// As [`range`](Self::range).
    pub fn counter(start: Integer, step: Integer, context: &mut Context) -> Result<Self> {
        context.charge(1)?;
        context.check(LimitField::IntegerBits, start.bits())?;
        check_step(&step, context)?;
        let held = grow(start.storage(), step.storage(), context)?;
        let forecast = IteratorForecast::Never;
        let cost = admit_stage(&forecast, held, context)?;
        let stage = Stage::Count { next: start, step };
        Ok(Self::new(stage, cost, forecast))
    }

    /// The value `value`, again and again without end.
    ///
    /// # Errors
    ///
    /// As [`Text::new`](super::Text::new).
    pub fn repeat(value: &Value, context: &mut Context) -> Result<Self> {
        context.charge(1)?;
        let forecast = IteratorForecast::Never;
        let cost = admit_stage(&forecast, value.storage(), context)?;
        Ok(Self::new(Stage::Repeat(value.clone()), cost, forecast))
    }

    /// The elements of the list `value`, in their order.
    ///
    /// # Errors
    ///
    /// `Fault(Unsupported)` when `value` is no list; otherwise as
    /// [`Text::new`](super::Text::new).
    pub fn list(value: &Value, context: &mut Context) -> Result<Self> {
        context.charge(1)?;
        let length = list_length(value)?;
        let forecast = IteratorForecast::Exact(Integer::from(length as u64));
        let cost = admit_stage(&forecast, value.storage(), context)?;
        let stage = Stage::List {
            source: value.clone(),
            position: 0,
        };
        Ok(Self::new(stage, cost, forecast))
    }

    /// Pairs, as tuples, of the elements of `self` and of `other`, up to the end
    /// of the first of the two that ends. The two are shared and not copied.
    ///
    /// # Errors
    ///
    /// As [`Text::new`](super::Text::new).
    pub fn zip(&self, other: &Self, context: &mut Context) -> Result<Self> {
        context.charge(1)?;
        let held = grow(self.root.cost, other.root.cost, context)?;
        let forecast = zip_forecast(self.forecast(), other.forecast(), false, context)?;
        let cost = admit_stage(&forecast, held, context)?;
        let stage = Stage::Zip {
            left: Rc::clone(&self.root),
            right: Rc::clone(&other.root),
            pending: None,
        };
        Ok(Self::new(stage, cost, forecast))
    }

    /// The results of the user function `function` for the elements of `self`, which
    /// is shared and not copied. Nothing is called before a step needs the result, and
    /// then with the element as the only argument.
    ///
    /// # Errors
    ///
    /// `Fault(Unsupported)` when `function` is no user function; otherwise as
    /// [`Text::new`](super::Text::new).
    pub fn map(&self, function: &Value, context: &mut Context) -> Result<Self> {
        self.apply(function, false, context)
    }

    /// The elements of `self` for which the user function `function` gives
    /// [`Truth::True`](crate::Truth::True). Otherwise as [`map`](Self::map).
    ///
    /// # Errors
    ///
    /// As [`map`](Self::map).
    pub fn filter(&self, function: &Value, context: &mut Context) -> Result<Self> {
        self.apply(function, true, context)
    }

    fn apply(&self, function: &Value, is_filter: bool, context: &mut Context) -> Result<Self> {
        context.charge(1)?;
        if function.as_user_function().is_none() {
            return Err(Error::new(
                FaultKind::Unsupported,
                None,
                "an iteration applies user functions only",
            ));
        }
        let held = grow(self.root.cost, function.storage(), context)?;
        let forecast = applied_forecast(self.forecast(), is_filter, context)?;
        let cost = admit_stage(&forecast, held, context)?;
        let (source, function) = (Rc::clone(&self.root), function.clone());
        let stage = Stage::applied(source, function, is_filter);
        Ok(Self::new(stage, cost, forecast))
    }

    /// The tuples of one element of each list of `sources`, in the
    /// lexicographic order of their positions: the last position moves first.
    /// Without lists there is one tuple, the empty one.
    ///
    /// # Errors
    ///
    /// `Fault(Unsupported)` when a source is no list; otherwise as
    /// [`Text::new`](super::Text::new).
    pub fn product(sources: &[Value], context: &mut Context) -> Result<Self> {
        Self::enumerate(EnumerationKind::Product, sources, 0, context)
    }

    /// The tuples of `k` elements of the list `source` at distinct positions,
    /// in the lexicographic order of the positions. There is one tuple, the
    /// empty one, when `k` is zero, and none when `k` exceeds the length.
    ///
    /// # Errors
    ///
    /// `Fault(Unsupported)` when `source` is no list; otherwise as
    /// [`Text::new`](super::Text::new).
    pub fn permutations(source: &Value, k: usize, context: &mut Context) -> Result<Self> {
        let sources = std::slice::from_ref(source);
        Self::enumerate(EnumerationKind::Permutation, sources, k, context)
    }

    /// The tuples of `k` elements of the list `source` at increasing
    /// positions, in the lexicographic order of the positions; as
    /// [`permutations`](Self::permutations) for a `k` of zero or beyond the
    /// length.
    ///
    /// # Errors
    ///
    /// As [`permutations`](Self::permutations).
    pub fn combinations(source: &Value, k: usize, context: &mut Context) -> Result<Self> {
        let sources = std::slice::from_ref(source);
        Self::enumerate(EnumerationKind::Combination, sources, k, context)
    }

    fn enumerate(
        kind: EnumerationKind,
        sources: &[Value],
        k: usize,
        context: &mut Context,
    ) -> Result<Self> {
        context.charge(1)?;
        if kind == EnumerationKind::Product && any_empty_source(sources, context)? {
            return Self::empty(context);
        }
        let lengths = list_lengths(sources, context)?;
        let count = enumeration::count(kind, &lengths, k, context)?;
        if count.is_zero() {
            return Self::empty(context);
        }
        // The one choice of no positions is stored in one form, the product
        // without factors, which retains no source.
        let (kind, sources, lengths) = if k == 0 && kind != EnumerationKind::Product {
            (EnumerationKind::Product, &sources[..0], Vec::new())
        } else {
            (kind, sources, lengths)
        };
        let width = if kind == EnumerationKind::Product {
            sources.len()
        } else {
            k
        };
        let forecast = IteratorForecast::Exact(count);
        let held = enumeration_cost(width, sources, context)?;
        let cost = admit_stage(&forecast, held, context)?;
        let Some(positions) = enumeration::first(kind, &lengths, k, context)? else {
            return Self::empty(context);
        };
        let stage = Stage::Enumeration {
            kind,
            sources: copy_sources(sources, context)?,
            lengths,
            k,
            positions,
            done: false,
        };
        Ok(Self::new(stage, cost, forecast))
    }

    /// The iterator without elements, over the empty list. An enumeration
    /// without a choice is stored in this form, since it has no positions.
    fn empty(context: &mut Context) -> Result<Self> {
        let list = Value::from_list(List(Vec::new()), context)?;
        Self::list(&list, context)
    }

    /// The iterator with the root `stage`; the caller has checked and charged
    /// `cost` by [`admit_stage`].
    pub(crate) fn new(stage: Stage, cost: Storage, forecast: IteratorForecast) -> Self {
        Self {
            root: Rc::new(Node {
                stage,
                cost,
                forecast,
            }),
        }
    }

    /// How many elements the iterator has left. Reading it charges nothing.
    #[must_use]
    pub fn forecast(&self) -> &IteratorForecast {
        &self.root.forecast
    }

    /// Makes one step: what it gives, and the iterator after it. `self` stays as
    /// it is.
    ///
    /// A `zip` asks one of its sides in each step, first the left one and then
    /// the right one, so a step that gets an element from the left side only
    /// answers [`IteratorStep::Skip`], and so does a step in which the function of a
    /// `filter` gives false. The bits of an integer are checked against
    /// `max_integer_bits` by the step that yields it.
    ///
    /// The functions of a `map` and a `filter` run as in a program outside a session.
    /// The step ends in a state when a function does, and with
    /// [`MathState::Undecided`](crate::MathState::Undecided) when that of a `filter`
    /// gives [`Truth::Unknown`](crate::Truth::Unknown).
    ///
    /// ```
    /// use kalyx::context::CancelFlag;
    /// use kalyx::number::Integer;
    /// use kalyx::value::{IteratorStep, IteratorValue};
    /// use kalyx::{Context, Limits, Settled};
    ///
    /// let mut context = Context::new(Limits::new(), CancelFlag::new());
    /// let (start, step) = (Integer::from(4_u64), Integer::from(1_u64));
    /// let count = IteratorValue::counter(start, step, &mut context)?;
    /// let Settled::Value(advance) = count.step(&mut context)? else {
    ///     return Ok(());
    /// };
    /// let IteratorStep::Yield(four) = &advance.outcome else {
    ///     panic!("a count never ends");
    /// };
    /// assert_eq!(four.display(&mut context)?, "4");
    /// let Settled::Value(advance) = advance.next.step(&mut context)? else {
    ///     return Ok(());
    /// };
    /// assert!(matches!(&advance.outcome, IteratorStep::Yield(_)));
    /// # Ok::<(), kalyx::Error>(())
    /// ```
    ///
    /// # Errors
    ///
    /// `ResourceLimit` when the iterator and what the step makes do not fit
    /// beside what the context retains, naming `max_nodes` or
    /// `max_storage_bytes`, or naming `max_integer_bits`, `max_depth` or
    /// `max_work`; `Cancelled` or `DeadlineExceeded` on interruption. With a function,
    /// also the errors of its call, `Fault(InvalidBinding)` when it has not one
    /// parameter, and `Fault(Unsupported)` when that of a `filter` gives no truth value.
    pub fn step(&self, context: &mut Context) -> Result<Settled<IteratorAdvance>> {
        match command::iterate_alone(Iteration::step(self, context)?, context)? {
            Settled::Value(Iterated::Step(advance)) => Ok(Settled::Value(advance)),
            Settled::Value(Iterated::List(_)) => Err(driver::unasked()),
            Settled::State(state) => Ok(Settled::State(state)),
        }
    }

    /// The list of all elements, in their order.
    ///
    /// The forecast is checked before the first step and without a charge, so an
    /// iterator that never ends is refused at once. Every element is then
    /// admitted beside the iterator and the elements before it. A state ends the
    /// list as it does a [`step`](Self::step), and no part of the list is given.
    ///
    /// # Errors
    ///
    /// As [`step`](Self::step), and `ResourceLimit` naming `max_nodes` for an
    /// iterator that never ends.
    pub fn materialize(&self, context: &mut Context) -> Result<Settled<Value>> {
        match command::iterate_alone(Iteration::list(self, context)?, context)? {
            Settled::Value(Iterated::List(list)) => Ok(Settled::Value(list)),
            Settled::Value(Iterated::Step(_)) => Err(driver::unasked()),
            Settled::State(state) => Ok(Settled::State(state)),
        }
    }

    /// Refuses to materialize an iterator whose list of elements cannot fit
    /// under the limits, before any element is computed; charges and changes
    /// nothing. The list costs at least its own node and bytes and one node for
    /// every element that is certain to come, beside what the context retains.
    ///
    /// # Errors
    ///
    /// `ResourceLimit` naming `max_nodes`, also for an iterator that never
    /// ends, or else `max_storage_bytes`.
    fn preflight(&self, context: &Context) -> Result<()> {
        let elements = match self.forecast() {
            IteratorForecast::Exact(count) => count.magnitude_u64(),
            IteratorForecast::Unknown => Some(0),
            IteratorForecast::Never => None,
        };
        // A number beyond u64::MAX exceeds every limit.
        let nodes = elements.and_then(|count| count.checked_add(container().nodes));
        context.check_bound_at(LimitField::Nodes, nodes, None)?;
        context.check(LimitField::StorageBytes, container().bytes)
    }

    /// Whether two iterators have equal stored forms: the same stages in the
    /// same states over values of equal stored forms.
    pub(in crate::value) fn equals(&self, other: &Self, context: &mut Context) -> Result<bool> {
        graph::stored_equal(&self.root, &other.root, context)
    }

    /// The display text, which names the root stage and its state. A value that
    /// the stage holds is written as the name of its kind, a function as its own name,
    /// and the stages below are left out, so the text neither walks nor shows what is
    /// nested.
    pub(in crate::value) fn format_display(&self, context: &mut Context) -> Result<String> {
        let mut out = String::new();
        write_stage(&self.root.stage, &mut out, context)?;
        Ok(out)
    }
}

impl StorageCost for IteratorValue {
    /// The cost of the iterator with all that it retains, in constant time.
    fn storage(&self) -> Storage {
        // Exact: the sum was checked when the iterator was made.
        self.root.cost.saturating_add(ITERATOR)
    }
}

impl fmt::Debug for IteratorValue {
    /// The forecast. The form is shallow: a debug form of the stages would
    /// have to walk their nesting.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("IteratorValue")
            .field("forecast", &self.root.forecast)
            .finish_non_exhaustive()
    }
}

/// Checks the bits of the step of a range or a count, and that it is not zero.
fn check_step(step: &Integer, context: &Context) -> Result<()> {
    context.check(LimitField::IntegerBits, step.bits())?;
    if step.is_zero() {
        return Err(Error::new(
            FaultKind::InvalidInterval,
            None,
            "the step of an iteration is zero",
        ));
    }
    Ok(())
}

/// The number of integers from `start` in steps of `step`, which is not zero,
/// before `end`: $\lceil \lvert e - s \rvert / \lvert d \rvert \rceil$ when
/// the step leads towards the end, and zero otherwise.
pub(crate) fn range_count(
    start: &Integer,
    end: &Integer,
    step: &Integer,
    context: &mut Context,
) -> Result<Integer> {
    let ahead = match start.cmp_scratch(end, context)? {
        Ordering::Less => step.is_positive(),
        Ordering::Equal => false,
        Ordering::Greater => step.is_negative(),
    };
    if !ahead {
        return Ok(Integer::from(0_u64));
    }
    // The distance is metadata and no element: its one more bit is allowed
    // when the bounds already have as many bits as an integer may have.
    let distance = end.sub_scratch(start, context)?.abs_scratch(context)?;
    let last = distance.sub_scratch(&Integer::from(1_u64), context)?;
    let (steps, _) = last.div_rem_scratch(&step.abs_scratch(context)?, context)?;
    Ok(steps.increment())
}

/// The forecast of the pairs of two sides: the smaller of `left` and `right`,
/// since the pairs end with the side that ends first. An element of the left
/// side that is `pending` is no longer in `left` but still has a pair to come,
/// so it counts there.
pub(crate) fn zip_forecast(
    left: &IteratorForecast,
    right: &IteratorForecast,
    pending: bool,
    context: &mut Context,
) -> Result<IteratorForecast> {
    let waiting;
    let left = match left {
        IteratorForecast::Exact(count) if pending => {
            let one = Integer::from(1_u64);
            waiting = IteratorForecast::Exact(count.add_scratch(&one, context)?);
            &waiting
        }
        _ => left,
    };
    let smaller = match (left, right) {
        (IteratorForecast::Exact(a), IteratorForecast::Exact(b)) => {
            if a.cmp_scratch(b, context)? == Ordering::Greater {
                right
            } else {
                left
            }
        }
        (IteratorForecast::Exact(_) | IteratorForecast::Never, IteratorForecast::Never) => left,
        (IteratorForecast::Never, IteratorForecast::Exact(_)) => right,
        (IteratorForecast::Exact(count), IteratorForecast::Unknown) if count.is_zero() => left,
        (IteratorForecast::Unknown, IteratorForecast::Exact(count)) if count.is_zero() => right,
        _ => &IteratorForecast::Unknown,
    };
    context.charge(forecast_bytes(smaller))?;
    Ok(smaller.clone())
}

/// The forecast of a `map` over a source with the forecast `source`, which is the
/// same, or of a `filter`, which can leave out any element.
pub(crate) fn applied_forecast(
    source: &IteratorForecast,
    is_filter: bool,
    context: &mut Context,
) -> Result<IteratorForecast> {
    let forecast = match source {
        IteratorForecast::Exact(count) if is_filter && !count.is_zero() => {
            &IteratorForecast::Unknown
        }
        _ => source,
    };
    context.charge(forecast_bytes(forecast))?;
    Ok(forecast.clone())
}

/// The bytes of a forecast in the cost of its stage: those of the number of
/// elements, and none when there is no such number.
fn forecast_bytes(forecast: &IteratorForecast) -> u64 {
    match forecast {
        IteratorForecast::Exact(count) => count_bytes(count),
        IteratorForecast::Unknown | IteratorForecast::Never => 0,
    }
}

/// The cost of a root stage with `forecast` that holds parts of the cost
/// `held`, after the cost of the whole iterator is checked and charged.
fn admit_stage(
    forecast: &IteratorForecast,
    held: Storage,
    context: &mut Context,
) -> Result<Storage> {
    let own = grow(STAGE, Storage::new(0, forecast_bytes(forecast)), context)?;
    let cost = grow(own, held, context)?;
    charge_copy(grow(ITERATOR, cost, context)?, context)?;
    Ok(cost)
}

/// What an enumeration of `width` positions holds: eight bytes for every
/// position and for the length of every source, and the sources.
fn enumeration_cost(width: usize, sources: &[Value], context: &mut Context) -> Result<Storage> {
    let positions = Storage::new(0, position_bytes(width, context)?);
    let lengths = Storage::new(0, position_bytes(sources.len(), context)?);
    let mut total = grow(positions, lengths, context)?;
    let mut index = 0;
    while index < sources.len() {
        context.charge(1)?;
        total = grow(total, sources[index].storage(), context)?;
        index += 1;
    }
    Ok(total)
}

/// The number of elements of the list `value`.
fn list_length(value: &Value) -> Result<usize> {
    Ok(list_of(value)?.len())
}

/// The list that `value` is.
fn list_of(value: &Value) -> Result<&List> {
    match value.as_list() {
        Some(list) => Ok(list),
        None => Err(Error::new(
            FaultKind::Unsupported,
            None,
            "an iteration goes through lists only",
        )),
    }
}

/// Whether one of `sources` is an empty list, after all are known to be lists.
fn any_empty_source(sources: &[Value], context: &mut Context) -> Result<bool> {
    let mut empty = false;
    let mut index = 0;
    while index < sources.len() {
        context.charge(1)?;
        if list_length(&sources[index])? == 0 {
            empty = true;
        }
        index += 1;
    }
    Ok(empty)
}

/// The lengths of the lists `sources`, whose bytes are checked before each is
/// stored.
fn list_lengths(sources: &[Value], context: &mut Context) -> Result<Vec<usize>> {
    let mut lengths = Vec::new();
    let mut index = 0;
    while index < sources.len() {
        context.charge(1)?;
        let length = list_length(&sources[index])?;
        let cost = Storage::new(1, position_bytes(index + 1, context)?);
        context.check_storage(cost, LimitScope::Value)?;
        lengths.push(length);
        index += 1;
    }
    Ok(lengths)
}

/// The sources of an enumeration, which share the payloads of `sources`; the
/// caller has checked and charged their cost.
fn copy_sources(sources: &[Value], context: &mut Context) -> Result<Vec<Value>> {
    let mut copies = Vec::with_capacity(sources.len());
    let mut index = 0;
    while index < sources.len() {
        context.charge(1)?;
        copies.push(sources[index].clone());
        index += 1;
    }
    Ok(copies)
}

/// Appends the display of `stage` to `out`: its name, and its state by the
/// names of its fields.
fn write_stage(stage: &Stage, out: &mut String, context: &mut Context) -> Result<()> {
    match stage {
        Stage::Range { next, end, step } => {
            push_charged(out, "iterator(range, next=", context)?;
            write_integer(next, out, context)?;
            push_charged(out, ", end=", context)?;
            write_integer(end, out, context)?;
            push_charged(out, ", step=", context)?;
            write_integer(step, out, context)?;
        }
        Stage::Count { next, step } => {
            push_charged(out, "iterator(count, next=", context)?;
            write_integer(next, out, context)?;
            push_charged(out, ", step=", context)?;
            write_integer(step, out, context)?;
        }
        Stage::Repeat(value) => {
            push_charged(out, "iterator(repeat, value=", context)?;
            push_charged(out, value.kind_name(), context)?;
        }
        Stage::List { source, position } => {
            push_charged(out, "iterator(list, position=", context)?;
            push_charged(out, &position.to_string(), context)?;
            push_charged(out, ", length=", context)?;
            push_charged(out, &list_length(source)?.to_string(), context)?;
        }
        Stage::Zip { pending, .. } => {
            let pending = match pending {
                Some(value) => value.kind_name(),
                None => "none",
            };
            push_charged(out, "iterator(zip, pending=", context)?;
            push_charged(out, pending, context)?;
        }
        Stage::Map { function, .. } => {
            push_charged(out, "iterator(map, function=", context)?;
            push_charged(out, function_name(function)?, context)?;
        }
        Stage::Filter { function, .. } => {
            push_charged(out, "iterator(filter, function=", context)?;
            push_charged(out, function_name(function)?, context)?;
        }
        Stage::Enumeration {
            kind,
            lengths,
            positions,
            done,
            ..
        } => {
            push_charged(out, "iterator(enumeration, kind=", context)?;
            push_charged(out, kind.name(), context)?;
            push_charged(out, ", lengths=", context)?;
            write_indices(lengths, out, context)?;
            push_charged(out, ", positions=", context)?;
            write_indices(positions, out, context)?;
            push_charged(out, ", done=", context)?;
            push_charged(out, if *done { "true" } else { "false" }, context)?;
        }
    }
    push_charged(out, ")", context)
}

/// The name of the user function `value`.
fn function_name(value: &Value) -> Result<&str> {
    match value.as_user_function() {
        Some(function) => Ok(function.definition().name()),
        None => Err(Error::new(
            FaultKind::Internal,
            None,
            "a stage applies a value that is no function",
        )),
    }
}

/// Appends lengths or positions as `[2, 3]`, charging one unit for each beside
/// its output.
fn write_indices(indices: &[usize], out: &mut String, context: &mut Context) -> Result<()> {
    push_charged(out, "[", context)?;
    let mut index = 0;
    while index < indices.len() {
        context.charge(1)?;
        if index > 0 {
            push_charged(out, ", ", context)?;
        }
        push_charged(out, &indices[index].to_string(), context)?;
        index += 1;
    }
    push_charged(out, "]", context)
}
