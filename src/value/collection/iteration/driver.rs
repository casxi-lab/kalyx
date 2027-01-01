//! The steps of an iterator, and the list of all its elements.
//!
//! A step opens one path of stages, from the root through the side that every
//! `zip` asks and the source of every `map` and `filter` to the stage that yields,
//! and on the way back each opened node gets the state after the step. The path is
//! a list in the [`Cursor`] and not the native stack, so nesting costs memory only.
//! What the path does not open is shared and not read, whatever it holds.
//!
//! On the way back a step stops at every `map` and `filter` that gets an element,
//! since it calls no function itself. [`Iteration`] is a step, or the list of all
//! elements, that can stop there and go on with the result of the call. It reserves
//! nothing while it waits, and its caller keeps [`Iteration::retained`] reserved
//! instead. So a function that goes through an iterator of its own takes no native
//! recursion either.
//!
//! A node that nothing else holds is opened in place, and any other one stays as
//! it is and gets a changed copy that shares its parts. The work does not depend
//! on which of the two happens.
//!
//! # Work
//!
//! A step charges one unit for each opened node on the way down and one on the
//! way up. Unless it ends the iterator, it also charges for each opened node its
//! own nodes and bytes, which are its state and forecast without the stages and
//! values below it, and the arithmetic of its new forecast, and it charges the
//! value that the leaf yields and the pair of each `zip` that completes one. A
//! result of a function takes one unit more, and the copy of the element with which
//! a `filter` calls its function another one.
//!
//! # Storage
//!
//! A step keeps the whole cost of the iterator reserved, and beside it that of
//! the value on its way up. Each part is counted once at any time: before a
//! changed node or a new value is checked, the reservation of what it replaces
//! is given up, and a new value is reserved only after it is made, since its
//! constructor checks the value beside everything that is reserved.

use std::cmp::Ordering;
use std::rc::Rc;

use super::super::tree::{self, Tree, container};
use super::super::{List, Tuple, admitted, charge_copy, element, grow, to_tree};
use super::enumeration::{self, EnumerationKind};
use super::{
    IteratorForecast, IteratorValue, Node, STAGE, Stage, applied_forecast, forecast_bytes, list_of,
    zip_forecast,
};
use crate::context::{Mark, Storage, StorageCost};
use crate::number::{Integer, Rational};
use crate::term::Term;
use crate::value::Value;
use crate::{Context, Error, FaultKind, LimitField, LimitScope, MathState, Result, Settled, Truth};

/// What one step of an iterator gives.
#[derive(Clone, Debug)]
#[non_exhaustive]
pub enum IteratorStep {
    /// The iterator has ended, and every further step answers the same.
    Done,
    /// The step gives no element, and a later one may: a `zip` asks one of its
    /// sides in each step, and the element of the left side waits for the right
    /// one; and a `filter` leaves out an element.
    Skip,
    /// The next element.
    Yield(Value),
}

/// A step of an iterator: what it gives, and the iterator after it.
#[derive(Clone, Debug)]
#[non_exhaustive]
pub struct IteratorAdvance {
    /// The iterator in the state after the step. After [`IteratorStep::Done`] it
    /// is the iterator that was asked.
    pub next: IteratorValue,
    /// What the step gives.
    pub outcome: IteratorStep,
}

/// How far [`Cursor::poll`] has come.
pub(super) enum Poll {
    /// The step is complete, and the next poll makes the next step.
    Complete(Cursor, IteratorStep),
    /// The step goes on once [`Cursor::answer`] has got the result of this call.
    Call(Cursor, Call),
    /// The step ends in this state.
    State(MathState),
}

/// A user function and the one argument with which a step calls it.
pub(crate) struct Call {
    pub(crate) function: Value,
    pub(crate) argument: Value,
}

/// An iterator that is being stepped.
pub(super) struct Cursor {
    flow: Flow,
    /// The opened nodes above the one of `flow`, the root first.
    path: Vec<Open>,
    /// The cost of the whole iterator in the state that it has reached.
    total: Storage,
}

/// Where a step stands.
enum Flow {
    /// It asks this node for the next element.
    Down(Rc<Node>),
    /// This node, in the state after the step, has given the outcome.
    Up(Rc<Node>, IteratorStep),
    /// A `map` or a `filter` waits for the result of its function.
    Waiting(Waiting),
    /// It has got this result.
    Answered(Waiting, Value),
}

/// An opened `map` or `filter` whose source has given an element.
struct Waiting {
    opened: Opened,
    /// The source in the state after the step.
    source: Rc<Node>,
    function: Value,
    /// The element, which a `filter` keeps and a `map` has given to its function.
    kept: Option<Value>,
}

/// An opened stage without the one below it that the step asks.
struct Open {
    opened: Opened,
    side: Side,
}

/// What the step asks below an opened stage, by what the stage keeps meanwhile.
enum Side {
    /// The left side of a `zip`.
    Left { right: Rc<Node> },
    /// The right side of a `zip`, for the partner of `pending`.
    Right { left: Rc<Node>, pending: Value },
    /// The source of a `map` or a `filter` with this function.
    Source { function: Value, is_filter: bool },
}

/// A node whose stage is taken out for the step.
struct Opened {
    holder: Holder,
    /// The cost of the node before the step, without the parts below it.
    own: Storage,
}

enum Holder {
    /// Nothing else holds the node, so its stage was moved out.
    Sole(Node),
    /// The node has another holder and stays as it is; its stage was copied.
    Shared(Rc<Node>),
}

impl Opened {
    /// Opens `node`. A copy of its stage shares every node and value in it.
    fn new(node: Rc<Node>) -> (Self, Stage) {
        let own = own_cost(&node.stage, &node.forecast);
        let (holder, stage) = match Rc::try_unwrap(node) {
            Ok(mut node) => {
                let stage = node.take_stage();
                (Holder::Sole(node), stage)
            }
            Err(node) => {
                let stage = node.stage.clone();
                (Holder::Shared(node), stage)
            }
        };
        (Self { holder, own }, stage)
    }

    fn node(&self) -> &Node {
        match &self.holder {
            Holder::Sole(node) => node,
            Holder::Shared(node) => node,
        }
    }

    /// The node as it was, given its `stage` back.
    fn unchanged(self, stage: Stage) -> Rc<Node> {
        match self.holder {
            Holder::Sole(mut node) => {
                node.stage = stage;
                Rc::new(node)
            }
            Holder::Shared(node) => node,
        }
    }

    /// The node with the state after the step; one with another holder is
    /// replaced and not changed.
    fn changed(self, stage: Stage, cost: Storage, forecast: IteratorForecast) -> Rc<Node> {
        match self.holder {
            Holder::Sole(mut node) => {
                node.stage = stage;
                node.cost = cost;
                node.forecast = forecast;
                Rc::new(node)
            }
            Holder::Shared(_) => Rc::new(Node {
                stage,
                cost,
                forecast,
            }),
        }
    }
}

/// What a step has reserved since `mark`: the cost of the iterator, and that of
/// the value on its way up, which is zero without one.
struct Hold {
    mark: Mark,
    iterator: Storage,
    value: Storage,
}

impl Hold {
    fn new(iterator: Storage, context: &mut Context) -> Result<Self> {
        let mark = context.mark();
        let _ = context.reserve(iterator)?;
        Ok(Self {
            mark,
            iterator,
            value: Storage::ZERO,
        })
    }

    /// Reserves `iterator` and `value` in the place of what was reserved.
    fn set(&mut self, iterator: Storage, value: Storage, context: &mut Context) -> Result<()> {
        context.restore(self.mark);
        let _ = context.reserve(iterator)?;
        let _ = context.reserve(value)?;
        self.iterator = iterator;
        self.value = value;
        Ok(())
    }

    /// Counts `new` in the place of `old` in the cost of the iterator.
    fn exchange(&mut self, old: Storage, new: Storage, context: &mut Context) -> Result<()> {
        context.restore(self.mark);
        // Exact: the old cost is a part of the sum.
        let iterator = grow(self.iterator.saturating_sub(old), new, context)?;
        self.set(iterator, self.value, context)
    }
}

impl Cursor {
    /// The cursor at the root of `iterator`, which it shares.
    pub(super) fn new(iterator: &IteratorValue) -> Self {
        Self {
            flow: Flow::Down(Rc::clone(&iterator.root)),
            path: Vec::new(),
            total: iterator.storage(),
        }
    }

    /// The cost of the iterator with the element that a `filter` keeps, which the
    /// caller keeps reserved between two polls while it reserves anything else, and
    /// gives up during a poll.
    fn retained(&self) -> Storage {
        match &self.flow {
            Flow::Waiting(Waiting {
                kept: Some(kept), ..
            }) => self.total.saturating_add(kept.storage()),
            _ => self.total,
        }
    }

    /// The iterator after the last complete step.
    pub(super) fn finish(self) -> Result<IteratorValue> {
        match self.flow {
            Flow::Down(root) => Ok(IteratorValue { root }),
            _ => Err(unasked()),
        }
    }

    /// Goes on with the step that has stopped at a call, whose result is `value`.
    fn answer(mut self, value: Value) -> Result<Self> {
        self.flow = match self.flow {
            Flow::Waiting(waiting) => Flow::Answered(waiting, value),
            _ => return Err(unasked()),
        };
        Ok(self)
    }

    /// Makes the next step, or goes on with the one that has stopped at a call. It
    /// reserves the iterator itself and gives that up before it returns; after an
    /// error the caller returns to its own mark.
    pub(super) fn poll(mut self, context: &mut Context) -> Result<Poll> {
        let mut hold = Hold::new(self.total, context)?;
        loop {
            context.charge(1)?;
            self.flow = match self.flow {
                Flow::Down(node) => descend(node, &mut self.path, &mut hold, context)?,
                Flow::Up(node, outcome) => match (self.path.pop(), outcome) {
                    (None, outcome) => {
                        context.restore(hold.mark);
                        self.flow = Flow::Down(node);
                        self.total = hold.iterator;
                        return Ok(Poll::Complete(self, outcome));
                    }
                    (
                        Some(Open {
                            opened,
                            side:
                                Side::Source {
                                    function,
                                    is_filter,
                                },
                        }),
                        IteratorStep::Yield(element),
                    ) => {
                        let call = Call {
                            function: function.clone(),
                            argument: if is_filter {
                                element.clone_checked(context)?
                            } else {
                                element.clone()
                            },
                        };
                        context.restore(hold.mark);
                        self.flow = Flow::Waiting(Waiting {
                            opened,
                            source: node,
                            function,
                            kept: is_filter.then_some(element),
                        });
                        self.total = hold.iterator;
                        return Ok(Poll::Call(self, call));
                    }
                    (Some(open), outcome) => ascend(open, node, outcome, &mut hold, context)?,
                },
                Flow::Waiting(_) => return Err(unasked()),
                Flow::Answered(waiting, value) => {
                    match conclude(waiting, value, &mut hold, context)? {
                        Settled::Value(flow) => flow,
                        Settled::State(state) => {
                            context.restore(hold.mark);
                            return Ok(Poll::State(state));
                        }
                    }
                }
            };
        }
    }
}

/// Asks `node`: a `zip`, a `map` or a `filter` goes on the path and passes the
/// question to one of its sides or to its source, and any other stage answers.
fn descend(
    node: Rc<Node>,
    path: &mut Vec<Open>,
    hold: &mut Hold,
    context: &mut Context,
) -> Result<Flow> {
    if has_ended(&node.stage, context)? {
        return Ok(Flow::Up(node, IteratorStep::Done));
    }
    if let Stage::Enumeration {
        sources, positions, ..
    } = &node.stage
    {
        // For the sources with their lengths and the positions, which a shared node
        // copies. Exact: both are in memory.
        context.charge((sources.len() as u64).saturating_add(positions.len() as u64))?;
    }
    let (opened, stage) = Opened::new(node);
    let (value, stage) = match stage {
        Stage::Map { source, function } => {
            let is_filter = false;
            let side = Side::Source {
                function,
                is_filter,
            };
            return Ok(ask(source, Open { opened, side }, path));
        }
        Stage::Filter { source, function } => {
            let is_filter = true;
            let side = Side::Source {
                function,
                is_filter,
            };
            return Ok(ask(source, Open { opened, side }, path));
        }
        Stage::Zip {
            left,
            right,
            pending,
        } => {
            let (asked, side) = match pending {
                None => (left, Side::Left { right }),
                Some(pending) => (right, Side::Right { left, pending }),
            };
            return Ok(ask(asked, Open { opened, side }, path));
        }
        Stage::Range { next, end, step } => {
            let value = integer_value(&next, hold, context)?;
            let next = next.add_scratch(&step, context)?;
            // The end itself is stored for every integer at or past it, so the
            // state never has more bits than its integers.
            let next = if has_passed(&next, &end, &step, context)? {
                end.clone()
            } else {
                next
            };
            (value, Stage::Range { next, end, step })
        }
        Stage::Count { next, step } => {
            let value = integer_value(&next, hold, context)?;
            // The bits of the next integer are checked by the step that yields
            // it.
            let next = next.add_scratch(&step, context)?;
            (value, Stage::Count { next, step })
        }
        Stage::Repeat(value) => {
            let cost = value.storage();
            context.check_storage(cost, LimitScope::Value)?;
            charge_copy(cost, context)?;
            hold.set(hold.iterator, cost, context)?;
            (value.clone(), Stage::Repeat(value))
        }
        Stage::List { source, position } => {
            #[cfg(test)]
            count(|calls| calls.elements += 1);
            let value = element(&list_of(&source)?.0, position, context)?;
            hold.set(hold.iterator, value.storage(), context)?;
            let position = position + 1;
            (value, Stage::List { source, position })
        }
        Stage::Enumeration {
            kind,
            sources,
            lengths,
            k,
            mut positions,
            ..
        } => {
            let value = chosen(kind, &sources, &positions, context)?;
            hold.set(hold.iterator, value.storage(), context)?;
            let done = !enumeration::advance(kind, &lengths, k, &mut positions, context)?;
            let stage = Stage::Enumeration {
                kind,
                sources,
                lengths,
                k,
                positions,
                done,
            };
            (value, stage)
        }
    };
    let forecast = one_less(&opened.node().forecast, context)?;
    // Exact: the own cost is a part of the cost.
    let below = opened.node().cost.saturating_sub(opened.own);
    let node = settle(opened, stage, below, forecast, hold, context)?;
    Ok(Flow::Up(node, IteratorStep::Yield(value)))
}

/// Puts `open` on the path and asks the node `asked` below it.
fn ask(asked: Rc<Node>, open: Open, path: &mut Vec<Open>) -> Flow {
    path.push(open);
    #[cfg(test)]
    super::graph::record_work_peak(path.len());
    Flow::Down(asked)
}

/// Closes the stage of `open`, for which the node `asked` has given `outcome`, unless
/// a function has to be called for it.
fn ascend(
    open: Open,
    asked: Rc<Node>,
    outcome: IteratorStep,
    hold: &mut Hold,
    context: &mut Context,
) -> Result<Flow> {
    let (left, right, pending, outcome) = match (open.side, outcome) {
        (
            Side::Source {
                function,
                is_filter,
            },
            outcome,
        ) => {
            let node = if matches!(outcome, IteratorStep::Done) {
                open.opened
                    .unchanged(Stage::applied(asked, function, is_filter))
            } else {
                apply(open.opened, asked, function, is_filter, hold, context)?
            };
            return Ok(Flow::Up(node, outcome));
        }
        (Side::Left { right }, IteratorStep::Yield(value)) => {
            // The value goes over to the iterator, and the sum stays the same.
            let iterator = hold.iterator.saturating_add(value.storage());
            hold.set(iterator, Storage::ZERO, context)?;
            (asked, right, Some(value), IteratorStep::Skip)
        }
        (Side::Right { left, pending }, IteratorStep::Yield(value)) => {
            let pair = paired(pending, value, hold, context)?;
            (left, asked, None, IteratorStep::Yield(pair))
        }
        (Side::Left { right }, outcome) => (asked, right, None, outcome),
        (Side::Right { left, pending }, outcome) => (left, asked, Some(pending), outcome),
    };
    if matches!(outcome, IteratorStep::Done) {
        let stage = Stage::Zip {
            left,
            right,
            pending,
        };
        return Ok(Flow::Up(open.opened.unchanged(stage), outcome));
    }
    let waits = pending.is_some();
    let forecast = zip_forecast(&left.forecast, &right.forecast, waits, context)?;
    let below = left.cost.saturating_add(right.cost);
    let below = match &pending {
        Some(value) => below.saturating_add(value.storage()),
        None => below,
    };
    let stage = Stage::Zip {
        left,
        right,
        pending,
    };
    let node = settle(open.opened, stage, below, forecast, hold, context)?;
    Ok(Flow::Up(node, outcome))
}

/// Closes the stage that waits, whose function has given `value`. The state is that of
/// a `filter` whose function does not decide.
fn conclude(
    waiting: Waiting,
    value: Value,
    hold: &mut Hold,
    context: &mut Context,
) -> Result<Settled<Flow>> {
    let is_filter = waiting.kept.is_some();
    let outcome = match waiting.kept {
        None => IteratorStep::Yield(value),
        Some(element) => match value.as_truth() {
            Some(Truth::True) => IteratorStep::Yield(element),
            Some(Truth::False) => IteratorStep::Skip,
            Some(Truth::Unknown) => return Ok(Settled::State(MathState::Undecided)),
            None => {
                return Err(Error::new(
                    FaultKind::Unsupported,
                    None,
                    "a `filter` decides by a truth value",
                ));
            }
        },
    };
    if let IteratorStep::Yield(value) = &outcome {
        hold.set(hold.iterator, value.storage(), context)?;
    }
    let Waiting {
        opened,
        source,
        function,
        ..
    } = waiting;
    let node = apply(opened, source, function, is_filter, hold, context)?;
    Ok(Settled::Value(Flow::Up(node, outcome)))
}

/// The opened `map` or `filter` over `source` in its new state.
fn apply(
    opened: Opened,
    source: Rc<Node>,
    function: Value,
    is_filter: bool,
    hold: &mut Hold,
    context: &mut Context,
) -> Result<Rc<Node>> {
    let forecast = applied_forecast(&source.forecast, is_filter, context)?;
    // Exact: both are parts of the cost that was checked.
    let below = source.cost.saturating_add(function.storage());
    let stage = Stage::applied(source, function, is_filter);
    settle(opened, stage, below, forecast, hold, context)
}

/// The opened node with its new `stage` and `forecast`, over parts of the cost
/// `below`, after its own cost is checked in the place of the old one and
/// charged. The parts below are neither read nor charged.
fn settle(
    opened: Opened,
    stage: Stage,
    below: Storage,
    forecast: IteratorForecast,
    hold: &mut Hold,
    context: &mut Context,
) -> Result<Rc<Node>> {
    #[cfg(test)]
    count(|calls| calls.nodes += 1);
    let own = own_cost(&stage, &forecast);
    hold.exchange(opened.own, own, context)?;
    charge_copy(own, context)?;
    // Exact: the cost is a part of the sum that was checked.
    Ok(opened.changed(stage, own.saturating_add(below), forecast))
}

/// The cost of a stage without the nodes and the values that it holds, in
/// constant time.
pub(crate) fn own_cost(stage: &Stage, forecast: &IteratorForecast) -> Storage {
    let own = STAGE.saturating_add(Storage::new(0, forecast_bytes(forecast)));
    match stage {
        Stage::Range { next, end, step } => own
            .saturating_add(next.storage())
            .saturating_add(end.storage())
            .saturating_add(step.storage()),
        Stage::Count { next, step } => own
            .saturating_add(next.storage())
            .saturating_add(step.storage()),
        Stage::Repeat(_)
        | Stage::List { .. }
        | Stage::Zip { .. }
        | Stage::Map { .. }
        | Stage::Filter { .. } => own,
        Stage::Enumeration {
            sources, positions, ..
        } => {
            // Exact: both vectors are in memory with at least these bytes.
            let words = (positions.len() as u64).saturating_add(sources.len() as u64);
            own.saturating_add(Storage::new(0, words.saturating_mul(8)))
        }
    }
}

/// Whether `stage` has no further element of its own. A `zip` ends with the side
/// that it asks, and a `map` or a `filter` with its source.
fn has_ended(stage: &Stage, context: &mut Context) -> Result<bool> {
    match stage {
        Stage::Range { next, end, step } => has_passed(next, end, step, context),
        Stage::Count { .. }
        | Stage::Repeat(_)
        | Stage::Zip { .. }
        | Stage::Map { .. }
        | Stage::Filter { .. } => Ok(false),
        Stage::List { source, position } => Ok(*position >= list_of(source)?.len()),
        Stage::Enumeration { done, .. } => Ok(*done),
    }
}

/// Whether `next` is at `end` or past it in the direction of `step`.
fn has_passed(
    next: &Integer,
    end: &Integer,
    step: &Integer,
    context: &mut Context,
) -> Result<bool> {
    Ok(match next.cmp_scratch(end, context)? {
        Ordering::Less => step.is_negative(),
        Ordering::Equal => true,
        Ordering::Greater => step.is_positive(),
    })
}

/// The forecast after one element.
fn one_less(forecast: &IteratorForecast, context: &mut Context) -> Result<IteratorForecast> {
    match forecast {
        IteratorForecast::Exact(count) => {
            let one = Integer::from(1_u64);
            Ok(IteratorForecast::Exact(count.sub_scratch(&one, context)?))
        }
        IteratorForecast::Unknown | IteratorForecast::Never => Ok(forecast.clone()),
    }
}

/// The integer `next` as a value, which is left reserved.
fn integer_value(next: &Integer, hold: &mut Hold, context: &mut Context) -> Result<Value> {
    context.check(LimitField::IntegerBits, next.bits())?;
    let cost = next.storage();
    context.check_storage(cost, LimitScope::Value)?;
    charge_copy(cost, context)?;
    let term = Term::number(Rational::from(next.clone()), context)?;
    let value = Value::from_term(term, context)?;
    hold.set(hold.iterator, cost, context)?;
    Ok(value)
}

/// The tuple of an element of the left side and one of the right side, which is
/// left reserved in the place of the two.
fn paired(pending: Value, value: Value, hold: &mut Hold, context: &mut Context) -> Result<Value> {
    // Exact: the waiting element is a part of the iterator.
    let iterator = hold.iterator.saturating_sub(pending.storage());
    hold.set(iterator, Storage::ZERO, context)?;
    let pair = Tuple::from_values(&[pending, value], context)?;
    let pair = Value::from_tuple(pair, context)?;
    hold.set(iterator, pair.storage(), context)?;
    Ok(pair)
}

/// The tuple of the elements of `sources` at `positions`, one of each source for
/// a product and all of the only one otherwise.
fn chosen(
    kind: EnumerationKind,
    sources: &[Value],
    positions: &[usize],
    context: &mut Context,
) -> Result<Value> {
    let mut total = admitted(Ok(container()), context)?;
    charge_copy(total, context)?;
    let mut items = Vec::new();
    let mut index = 0;
    while index < positions.len() {
        let source = match kind {
            EnumerationKind::Product => &sources[index],
            EnumerationKind::Permutation | EnumerationKind::Combination => &sources[0],
        };
        let list = &list_of(source)?.0;
        let position = positions[index];
        let cost = tree::cost_range(list, position, position + 1, context)?;
        let cost = admitted(cost, context)?;
        total = grow(total, cost, context)?;
        charge_copy(cost, context)?;
        let mut copy = tree::copy_range(list, position, position + 1, context)?;
        items.append(&mut copy);
        index += 1;
    }
    Value::from_tuple(Tuple(items), context)
}

/// One step of an iterator, or the list of all its elements, as far as it has come.
/// Between two calls of [`go_on`](Self::go_on) it reserves nothing.
pub(crate) struct Iteration {
    cursor: Cursor,
    /// The elements so far, of a list.
    list: Option<Elements>,
}

/// The elements of a list that is being made, and the cost of this list.
struct Elements {
    items: Vec<Tree<Value>>,
    total: Storage,
}

/// What an [`Iteration`] has made.
pub(crate) enum Iterated {
    Step(IteratorAdvance),
    List(Value),
}

/// How far [`Iteration::go_on`] has come.
pub(crate) enum Progress {
    Done(Iterated),
    /// It goes on once [`Iteration::answer`] has got the result of this call.
    Call(Box<Iteration>, Call),
    /// It ends in this state.
    State(MathState),
}

impl Iteration {
    /// The start of one step of `iterator`, which keeps its state.
    pub(crate) fn step(iterator: &IteratorValue, context: &mut Context) -> Result<Self> {
        context.charge(1)?;
        Ok(Self {
            cursor: Cursor::new(iterator),
            list: None,
        })
    }

    /// The start of the list of all elements of `iterator`, after the check of its
    /// forecast.
    ///
    /// # Errors
    ///
    /// `ResourceLimit` for an iterator whose list cannot fit under the limits.
    pub(crate) fn list(iterator: &IteratorValue, context: &mut Context) -> Result<Self> {
        iterator.preflight(context)?;
        context.charge(1)?;
        // The empty list fits: the check of the forecast counts it.
        let total = container();
        charge_copy(total, context)?;
        Ok(Self {
            cursor: Cursor::new(iterator),
            list: Some(Elements {
                items: Vec::new(),
                total,
            }),
        })
    }

    /// What the caller keeps reserved while a function runs: the iterator, the element
    /// that a `filter` keeps and the list so far.
    pub(crate) fn retained(&self) -> Storage {
        let list = self.list.as_ref().map_or(Storage::ZERO, |list| list.total);
        // Beyond a `u64` it exceeds every limit that the caller can have.
        self.cursor.retained().saturating_add(list)
    }

    /// This with `value` as the result of the call at which it has stopped.
    pub(crate) fn answer(self, value: Value) -> Result<Self> {
        let cursor = self.cursor.answer(value)?;
        Ok(Self { cursor, ..self })
    }

    /// Goes on up to the next call of a function or to the end. It gives back what it
    /// has reserved; after an error the caller returns to its own mark.
    pub(crate) fn go_on(mut self, context: &mut Context) -> Result<Progress> {
        let mark = context.mark();
        if let Some(list) = &self.list {
            let _ = context.reserve(list.total)?;
        }
        loop {
            let outcome = match self.cursor.poll(context)? {
                Poll::Complete(cursor, outcome) => {
                    self.cursor = cursor;
                    outcome
                }
                Poll::Call(cursor, call) => {
                    context.restore(mark);
                    self.cursor = cursor;
                    return Ok(Progress::Call(Box::new(self), call));
                }
                Poll::State(state) => {
                    context.restore(mark);
                    return Ok(Progress::State(state));
                }
            };
            let Some(list) = &mut self.list else {
                let next = self.cursor.finish()?;
                let advance = IteratorAdvance { next, outcome };
                return Ok(Progress::Done(Iterated::Step(advance)));
            };
            match outcome {
                IteratorStep::Done => break,
                IteratorStep::Skip => {}
                IteratorStep::Yield(value) => {
                    context.restore(mark);
                    let live = context.reserve(self.cursor.retained())?;
                    list.total = grow(list.total, value.storage(), context)?;
                    charge_copy(value.storage(), context)?;
                    list.items.push(to_tree(&value, context)?);
                    context.release(live);
                    let _ = context.reserve(list.total)?;
                }
            }
        }
        // The constructor of the list counts it once more beside what is reserved.
        drop(self.cursor);
        context.restore(mark);
        let items = self.list.map_or_else(Vec::new, |list| list.items);
        let list = Value::from_list(List(items), context)?;
        Ok(Progress::Done(Iterated::List(list)))
    }
}

/// The fault of an iteration that goes on in another way than it has stopped, which
/// its callers do not do.
pub(super) fn unasked() -> Error {
    Error::new(
        FaultKind::Internal,
        None,
        "an iteration goes on in another way than it has stopped",
    )
}

/// How often the steps have computed the cost of a node and read an element of
/// a list, for the tests of their growth.
#[cfg(test)]
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(super) struct Calls {
    pub(super) nodes: u64,
    pub(super) elements: u64,
}

#[cfg(test)]
thread_local! {
    static CALLS: std::cell::Cell<Calls> = const {
        std::cell::Cell::new(Calls { nodes: 0, elements: 0 })
    };
}

#[cfg(test)]
fn count(change: impl FnOnce(&mut Calls)) {
    let mut calls = CALLS.get();
    change(&mut calls);
    CALLS.set(calls);
}

/// The result of `run` and the calls that it made.
#[cfg(test)]
pub(super) fn with_calls<T>(run: impl FnOnce() -> T) -> (T, Calls) {
    let before = CALLS.replace(Calls::default());
    let value = run();
    (value, CALLS.replace(before))
}
