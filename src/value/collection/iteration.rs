//! Controlled iteration: lazy sequences of integers, list elements and
//! positional choices.
//!
//! An [`IteratorValue`] is an immutable tree of nodes that are shared by
//! reference counting. A node pairs a [`Stage`], which says what is yielded
//! next, with the forecast of the elements that remain and the storage cost of
//! its subtree, so that neither is computed again from the values that the
//! stage retains. No stage holds a function.
//!
//! Every constructor computes the cost of its result first, checks it against
//! the limits of the context, charges it, and only then allocates the result.
//! It computes no element.
//!
//! The rules of this module are stated in the component contract,
//! `docs/components/value/contract.md`.

mod enumeration;
#[cfg(test)]
mod tests;

use std::cmp::Ordering;
use std::fmt;
use std::rc::Rc;

use crate::context::{Storage, StorageCost};
use crate::number::Integer;
use crate::{Context, Error, FaultKind, LimitField, LimitScope, Result};

use super::{List, Value, charge_copy, grow};
use enumeration::{EnumerationKind, count_bytes, position_bytes};

/// The cost of an iterator beside its stages, one node and eight bytes.
const ITERATOR: Storage = Storage::new(1, 8);

/// The cost of a stage beside its forecast and what it holds, one node and 16
/// bytes.
const STAGE: Storage = Storage::new(1, 16);

/// How many elements an iterator has left.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum IteratorForecast {
    /// Every run that ends without an error yields exactly this many.
    Exact(Integer),
    /// The number is not known, and there may be none.
    #[expect(
        dead_code,
        reason = "the first iterators of an unknown length select elements by a function"
    )]
    Unknown,
    /// No run ends, though a step may fail.
    Never,
}

/// A lazy sequence of values: a state from which the next element follows.
///
/// The value is immutable, and stepping it gives a new iterator. Its storage
/// cost counts everything that it retains, such as the whole list that it
/// goes through.
pub(super) struct IteratorValue {
    root: Rc<Node>,
}

/// One stage with what follows from it.
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "the driver of iterators reads the nodes")
)]
struct Node {
    stage: Stage,
    /// The cost of the stage and of the stages and values below it.
    cost: Storage,
    forecast: IteratorForecast,
}

/// What an iterator goes through, and the state that it has reached.
///
/// A finished iterator keeps its stage: whether it has finished follows from
/// the state, and there is no stage for it.
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "the driver of iterators reads the stages")
)]
enum Stage {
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
    #[cfg_attr(
        test,
        expect(dead_code, reason = "the constructor of pairs makes this stage")
    )]
    Zip {
        left: Rc<Node>,
        right: Rc<Node>,
        pending: Option<Value>,
    },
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

impl IteratorValue {
    /// The integers from `start` in steps of `step`, up to but excluding
    /// `end`: upwards for a positive step and downwards for a negative one.
    ///
    /// # Errors
    ///
    /// `ResourceLimit` naming `max_integer_bits` when an argument has more
    /// bits, and after that `Fault(InvalidInterval)` when `step` is zero;
    /// otherwise as [`Text::new`](super::Text::new).
    #[cfg_attr(
        not(test),
        expect(dead_code, reason = "the value of an iterator is made of it")
    )]
    pub(super) fn range(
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
    #[cfg_attr(
        not(test),
        expect(dead_code, reason = "the value of an iterator is made of it")
    )]
    pub(super) fn counter(start: Integer, step: Integer, context: &mut Context) -> Result<Self> {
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
    #[cfg_attr(
        not(test),
        expect(dead_code, reason = "the value of an iterator is made of it")
    )]
    pub(super) fn repeat(value: &Value, context: &mut Context) -> Result<Self> {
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
    pub(super) fn list(value: &Value, context: &mut Context) -> Result<Self> {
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

    /// The tuples of one element of each list of `sources`, in the
    /// lexicographic order of their positions: the last position moves first.
    /// Without lists there is one tuple, the empty one.
    ///
    /// # Errors
    ///
    /// `Fault(Unsupported)` when a source is no list; otherwise as
    /// [`Text::new`](super::Text::new).
    #[cfg_attr(
        not(test),
        expect(dead_code, reason = "the value of an iterator is made of it")
    )]
    pub(super) fn product(sources: &[Value], context: &mut Context) -> Result<Self> {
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
    #[cfg_attr(
        not(test),
        expect(dead_code, reason = "the value of an iterator is made of it")
    )]
    pub(super) fn permutations(source: &Value, k: usize, context: &mut Context) -> Result<Self> {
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
    #[cfg_attr(
        not(test),
        expect(dead_code, reason = "the value of an iterator is made of it")
    )]
    pub(super) fn combinations(source: &Value, k: usize, context: &mut Context) -> Result<Self> {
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
    fn new(stage: Stage, cost: Storage, forecast: IteratorForecast) -> Self {
        Self {
            root: Rc::new(Node {
                stage,
                cost,
                forecast,
            }),
        }
    }

    /// How many elements the iterator has left.
    #[cfg_attr(
        not(test),
        expect(dead_code, reason = "the driver of iterators asks for it before a run")
    )]
    pub(super) fn forecast(&self) -> &IteratorForecast {
        &self.root.forecast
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
fn range_count(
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
    match value.as_list() {
        Some(list) => Ok(list.len()),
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
