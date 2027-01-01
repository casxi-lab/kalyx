//! The stage table of an iterator: its rows are the stages in post-order, each
//! after the stages below it, with the root last.
//!
//! A row is read up to its next value, which the caller reads and gives back,
//! until the row is complete. Then the stages that it names have to be the latest
//! trees, two for a `Zip` and one for a `Map` or a `Filter`, its state has to exist,
//! and the depth of the tree that it completes and its own cost are compared with
//! the limits, in this order. The number of elements that are left is not on the
//! wire. It is computed last, once everything else of the cost has passed, since the
//! input can be short and the number large.

use super::codes::{
    COUNT_STAGE, CURSOR_STAGE, ENUMERATION_STAGE, FILTER_STAGE, MAP_STAGE, RANGE_STAGE,
    REPEAT_STAGE, ZIP_STAGE, enumeration_from_code, flag_from_code,
};
use super::containers::{Input, Part, Wanted};
use super::fields::{check_beside, larger};
use super::payload::broken;
use super::positions::{is_choice, is_last_choice, read_positions, remaining_choices};
use super::{invalid, reader::Reader};
use crate::context::{Storage, StorageCost};
use crate::number::Integer;
use crate::value::{
    EnumerationKind, IteratorForecast, IteratorValue, Stage, Tree, Value, applied_forecast,
    finished, own_cost, range_count, zip_forecast,
};
use crate::{Context, LimitField, Result};

/// The work of a row besides that of its values and of its forecast.
const ROW_CHARGE: u64 = 1;

/// The rows that were read, as the trees of stages that they make.
pub(super) struct StageTable {
    /// The trees that no later row has named yet, the latest last.
    trees: Vec<StageTree>,
    /// The number of rows that are complete.
    rows: u64,
    /// The row that waits for a value.
    row: Option<OpenRow>,
}

/// A stage with those below it.
struct StageTree {
    stages: IteratorValue,
    /// The levels of the stages and of the values in them.
    depth: u64,
    /// The number of its rows.
    rows: u64,
}

/// What was read of a row that waits for a value.
enum OpenRow {
    Cursor,
    Repeat,
    /// The rows that the pairs name.
    Zip(u64, u64),
    /// A `Map` or a `Filter` with the row that it names.
    Applied {
        source: u64,
        is_filter: bool,
    },
    Enumeration(Sources),
}

/// The lists that an enumeration goes through, as far as they were read.
struct Sources {
    kind: EnumerationKind,
    /// How many there are.
    count: usize,
    values: Vec<Value>,
    lengths: Vec<usize>,
    inside: Inside,
}

/// The cost and the largest depth of what stands below a stage.
#[derive(Clone, Copy)]
struct Inside {
    cost: Storage,
    depth: u64,
}

impl Inside {
    const NOTHING: Self = Self {
        cost: Storage::ZERO,
        depth: 0,
    };

    /// This with `cost` and `depth` beside it.
    fn with(self, cost: Storage, depth: u64) -> Self {
        Self {
            // Exact: the cost of what was read has been compared with a limit.
            cost: self.cost.saturating_add(cost),
            depth: larger(self.depth, depth),
        }
    }
}

impl StageTable {
    /// The table without rows.
    pub(super) const fn new() -> Self {
        Self {
            trees: Vec::new(),
            rows: 0,
            row: None,
        }
    }

    /// Reads the next row of an iterator with `around` levels around it, up to
    /// its first value, or the whole row when it holds none.
    ///
    /// # Errors
    ///
    /// `Fault(InvalidEncoding)` for a row that no iterator has whatever the
    /// limits are; `ResourceLimit` for an integer, a count, the depth or the
    /// cost; and the request failures of the charges.
    pub(super) fn begin_row(
        &mut self,
        around: u64,
        input: &mut Input<'_>,
        context: &mut Context,
    ) -> Result<Option<Wanted>> {
        context.charge(ROW_CHARGE)?;
        match input.reader.byte()? {
            CURSOR_STAGE => Ok(self.wait(OpenRow::Cursor, Wanted::Source)),
            RANGE_STAGE => {
                let next = input.reader.integer(context)?;
                let end = input.reader.integer(context)?;
                let step = input.reader.integer(context)?;
                check_step(&step)?;
                let stage = Stage::Range { next, end, step };
                self.complete(stage, Inside::NOTHING, 1, around, input, context)
            }
            COUNT_STAGE => {
                let next = input.reader.integer(context)?;
                let step = input.reader.integer(context)?;
                check_step(&step)?;
                let stage = Stage::Count { next, step };
                self.complete(stage, Inside::NOTHING, 1, around, input, context)
            }
            ZIP_STAGE => {
                let left = input.reader.index(self.rows)?;
                let right = input.reader.index(self.rows)?;
                if flag_from_code(input.reader.byte()?)? {
                    Ok(self.wait(OpenRow::Zip(left, right), Wanted::Any))
                } else {
                    self.join(left, right, None, around, input, context)
                }
            }
            tag @ (MAP_STAGE | FILTER_STAGE) => {
                let source = input.reader.index(self.rows)?;
                let is_filter = tag == FILTER_STAGE;
                let row = OpenRow::Applied { source, is_filter };
                Ok(self.wait(row, Wanted::Function))
            }
            ENUMERATION_STAGE => {
                let kind = enumeration_from_code(input.reader.byte()?)?;
                let sources = Sources {
                    kind,
                    count: input.reader.count(input.cost.nodes, context)?,
                    values: Vec::new(),
                    lengths: Vec::new(),
                    inside: Inside::NOTHING,
                };
                self.go_on_with(sources, around, input, context)
            }
            REPEAT_STAGE => Ok(self.wait(OpenRow::Repeat, Wanted::Any)),
            _ => Err(invalid("unassigned tag of a stage")),
        }
    }

    /// Gives `part` to the row that waits for it, and reads on up to the next
    /// value of the row or to its end.
    ///
    /// # Errors
    ///
    /// As [`begin_row`](Self::begin_row), and those of making the value.
    pub(super) fn place(
        &mut self,
        part: Part,
        around: u64,
        input: &mut Input<'_>,
        context: &mut Context,
    ) -> Result<Option<Wanted>> {
        let Some(row) = self.row.take() else {
            return Err(broken("a value without its stage"));
        };
        let value = finished(part.tree, context)?;
        let inside = Inside::NOTHING.with(value.storage(), part.depth);
        match row {
            OpenRow::Cursor => {
                let length = list_length(&value)?;
                let position = input.reader.index(length as u64)? as usize;
                let stage = Stage::List {
                    source: value,
                    position,
                };
                self.complete(stage, inside, 1, around, input, context)
            }
            OpenRow::Repeat => {
                self.complete(Stage::Repeat(value), inside, 1, around, input, context)
            }
            OpenRow::Zip(left, right) => {
                let pending = Some((value, inside));
                self.join(left, right, pending, around, input, context)
            }
            OpenRow::Applied { source, is_filter } => {
                let Some(tree) = self.trees.pop() else {
                    return Err(foreign_row());
                };
                // Exact: the number of rows is counted in memory.
                if source + 1 != self.rows {
                    return Err(foreign_row());
                }
                let inside = inside.with(tree.stages.root.cost, tree.depth);
                let stage = Stage::applied(tree.stages.root, value, is_filter);
                self.complete(stage, inside, tree.rows + 1, around, input, context)
            }
            OpenRow::Enumeration(mut sources) => {
                sources.inside = sources.inside.with(inside.cost, inside.depth);
                sources.lengths.push(list_length(&value)?);
                sources.values.push(value);
                self.go_on_with(sources, around, input, context)
            }
        }
    }

    /// The iterator of the table, whose rows were all read.
    ///
    /// # Errors
    ///
    /// `Fault(InvalidEncoding)` for a table without rows and for one with a row
    /// that the last one does not reach; otherwise as [`Value::from_iterator`].
    pub(super) fn close(mut self, context: &mut Context) -> Result<Part> {
        match (self.trees.pop(), self.trees.is_empty()) {
            (Some(tree), true) => Ok(Part {
                tree: Tree::Atom(Value::from_iterator(tree.stages, context)?),
                depth: tree.depth,
            }),
            _ => Err(invalid("the rows of an iterator are not one tree")),
        }
    }

    /// Keeps `row` until its next value was read.
    fn wait(&mut self, row: OpenRow, wanted: Wanted) -> Option<Wanted> {
        self.row = Some(row);
        Some(wanted)
    }

    /// Waits for the next one of `sources`, or reads the state after the last
    /// one.
    fn go_on_with(
        &mut self,
        sources: Sources,
        around: u64,
        input: &mut Input<'_>,
        context: &mut Context,
    ) -> Result<Option<Wanted>> {
        if sources.values.len() < sources.count {
            return Ok(self.wait(OpenRow::Enumeration(sources), Wanted::Source));
        }
        let inside = sources.inside;
        let stage = read_choice(sources, &mut input.reader, context)?;
        self.complete(stage, inside, 1, around, input, context)
    }

    /// Completes the row of the pairs of the trees that end in the rows `left`
    /// and `right`, which have to be the two latest ones.
    fn join(
        &mut self,
        left: u64,
        right: u64,
        pending: Option<(Value, Inside)>,
        around: u64,
        input: &mut Input<'_>,
        context: &mut Context,
    ) -> Result<Option<Wanted>> {
        let (Some(second), Some(first)) = (self.trees.pop(), self.trees.pop()) else {
            return Err(foreign_row());
        };
        // Exact: the rows of the trees are among those that were read.
        if left + 1 != self.rows - second.rows || right + 1 != self.rows {
            return Err(foreign_row());
        }
        let rows = first.rows + second.rows + 1;
        let (pending, inside) = match pending {
            Some((value, inside)) => (Some(value), inside),
            None => (None, Inside::NOTHING),
        };
        let inside = inside
            .with(first.stages.root.cost, first.depth)
            .with(second.stages.root.cost, second.depth);
        let stage = Stage::Zip {
            left: first.stages.root,
            right: second.stages.root,
            pending,
        };
        self.complete(stage, inside, rows, around, input, context)
    }

    /// Makes the tree with the root `stage`, whose state exists, after the
    /// checks of its depth and its cost. It has `rows` rows, and `inside` stands
    /// for the stages and the values below the root, which `input` has counted.
    fn complete(
        &mut self,
        stage: Stage,
        inside: Inside,
        rows: u64,
        around: u64,
        input: &mut Input<'_>,
        context: &mut Context,
    ) -> Result<Option<Wanted>> {
        let depth = inside.depth.saturating_add(1);
        context.check(LimitField::Depth, around.saturating_add(depth))?;
        let least = own_cost(&stage, &IteratorForecast::Never);
        check_beside(input.cost, least, context)?;
        let forecast = forecast_of(&stage, context)?;
        let own = own_cost(&stage, &forecast);
        input.take(own, context)?;
        self.trees.push(StageTree {
            stages: IteratorValue::new(stage, inside.cost.saturating_add(own), forecast),
            depth,
            rows,
        });
        self.rows += 1;
        Ok(None)
    }
}

/// Reads the state of an enumeration after its sources: `k`, the positions and
/// whether it is done. The state has to be one that the enumeration reaches, and
/// a done one is the last.
fn read_choice(sources: Sources, reader: &mut Reader<'_>, context: &mut Context) -> Result<Stage> {
    let Sources {
        kind,
        values,
        lengths,
        ..
    } = sources;
    let most = match (kind, lengths.first()) {
        (EnumerationKind::Product, _) | (_, None) => 0,
        (EnumerationKind::Permutation | EnumerationKind::Combination, Some(length)) => *length,
    };
    let k = reader.index(most as u64)? as usize;
    let positions = read_positions(kind, &lengths, k, reader, context)?;
    let done = flag_from_code(reader.byte()?)?;
    let is_state = match kind {
        EnumerationKind::Product => true,
        EnumerationKind::Permutation | EnumerationKind::Combination => lengths.len() == 1 && k > 0,
    };
    if !is_state
        || !is_choice(kind, &lengths, &positions, context)?
        || (done && !is_last_choice(kind, &lengths, &positions, context)?)
    {
        return Err(invalid("an enumeration does not reach this state"));
    }
    Ok(Stage::Enumeration {
        kind,
        sources: values,
        lengths,
        k,
        positions,
        done,
    })
}

/// How many elements `stage` still gives.
fn forecast_of(stage: &Stage, context: &mut Context) -> Result<IteratorForecast> {
    let count = match stage {
        Stage::Count { .. } | Stage::Repeat(_) => return Ok(IteratorForecast::Never),
        Stage::Zip {
            left,
            right,
            pending,
        } => {
            let waits = pending.is_some();
            return zip_forecast(&left.forecast, &right.forecast, waits, context);
        }
        Stage::Map { source, .. } => return applied_forecast(&source.forecast, false, context),
        Stage::Filter { source, .. } => return applied_forecast(&source.forecast, true, context),
        Stage::Range { next, end, step } => range_count(next, end, step, context)?,
        Stage::List { source, position } => {
            let left = list_length(source)?.saturating_sub(*position);
            Integer::from(left as u64)
        }
        Stage::Enumeration { done: true, .. } => Integer::from(0_u64),
        Stage::Enumeration {
            kind,
            lengths,
            positions,
            ..
        } => remaining_choices(*kind, lengths, positions, context)?,
    };
    Ok(IteratorForecast::Exact(count))
}

/// The number of elements of the source `value`.
fn list_length(value: &Value) -> Result<usize> {
    match value.as_list() {
        Some(list) => Ok(list.len()),
        None => Err(broken("a source that is not a list")),
    }
}

/// Rejects the step 0 of a range or a count.
fn check_step(step: &Integer) -> Result<()> {
    if step.is_zero() {
        Err(invalid("the step of an iteration is zero"))
    } else {
        Ok(())
    }
}

/// The fault of a row that names other rows than the trees before it.
fn foreign_row() -> crate::Error {
    invalid("a stage does not stand on the stages before it")
}
