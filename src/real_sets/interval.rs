//! Canonical real intervals ([`RealInterval`]) and canonical finite unions of
//! real intervals ([`RealSet`]).

use std::cmp::Ordering;
use std::marker::PhantomData;
use std::rc::Rc;

use crate::context::{Storage, StorageCost};
use crate::real_roots::RealAlgebraic;
use crate::{Context, LimitScope, Result};

use super::{Endpoint, check_finite_endpoint, check_storage_parts, internal, invalid_interval};

/// A nonempty real interval with exact [`Endpoint`] bounds.
///
/// Every `RealInterval` satisfies:
///
/// - `lower` is never `PositiveInfinity` and `upper` is never `NegativeInfinity`;
/// - infinite endpoints are always open (`!lower_closed` for $-\infty$,
///   `!upper_closed` for $+\infty$);
/// - finite endpoints satisfy either `lower < upper` or
///   `lower == upper && lower_closed && upper_closed` (a singleton point `[a, a]`).
///
/// `RealInterval` keeps all fields private, omits `PartialEq`, `Eq`, `Ord`,
/// and `Hash`, and is not `Send`:
///
/// ```compile_fail,E0369
/// use kalyx::context::CancelFlag;
/// use kalyx::real_sets::RealSet;
/// use kalyx::{Context, Limits};
///
/// let mut context = Context::new(Limits::new(), CancelFlag::new());
/// let reals = RealSet::reals(&mut context).unwrap();
/// let interval = reals.intervals()[0].clone();
/// let _same = interval == interval.clone();
/// ```
///
/// ```compile_fail,E0277
/// use kalyx::context::CancelFlag;
/// use kalyx::real_sets::RealSet;
/// use kalyx::{Context, Limits};
///
/// let mut context = Context::new(Limits::new(), CancelFlag::new());
/// let reals = RealSet::reals(&mut context).unwrap();
/// let interval = reals.intervals()[0].clone();
/// std::thread::spawn(move || drop(interval));
/// ```
#[derive(Clone, Debug)]
pub struct RealInterval {
    lower: Endpoint,
    lower_closed: bool,
    upper: Endpoint,
    upper_closed: bool,
    _not_send: PhantomData<Rc<()>>,
}

impl RealInterval {
    pub(crate) const fn from_validated(
        lower: Endpoint,
        lower_closed: bool,
        upper: Endpoint,
        upper_closed: bool,
    ) -> Self {
        Self {
            lower,
            lower_closed,
            upper,
            upper_closed,
            _not_send: PhantomData,
        }
    }

    /// Lower endpoint of the interval.
    #[must_use]
    pub const fn lower(&self) -> &Endpoint {
        &self.lower
    }

    /// Upper endpoint of the interval.
    #[must_use]
    pub const fn upper(&self) -> &Endpoint {
        &self.upper
    }

    /// Whether the lower endpoint is included (`[` vs `(`).
    #[must_use]
    pub const fn lower_closed(&self) -> bool {
        self.lower_closed
    }

    /// Whether the upper endpoint is included (`]` vs `)`).
    #[must_use]
    pub const fn upper_closed(&self) -> bool {
        self.upper_closed
    }

    /// Returns `true` when this interval is the entire real line $(-\infty, +\infty)$.
    #[must_use]
    pub const fn is_reals(&self) -> bool {
        matches!(
            (&self.lower, &self.upper),
            (Endpoint::NegativeInfinity, Endpoint::PositiveInfinity)
        )
    }

    /// Logical storage cost of this interval.
    #[must_use]
    pub fn storage(&self) -> Storage {
        <Self as StorageCost>::storage(self)
    }

    /// Returns `true` when this interval is a degenerate singleton point `[a, a]`.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit`, `Cancelled`, `DeadlineExceeded`, or
    /// `Fault(Internal)` on a broken internal invariant.
    pub fn is_point(&self, context: &mut Context) -> Result<bool> {
        let mark = context.mark();
        let result = self.is_point_inner(context);
        context.restore(mark);
        result
    }

    fn is_point_inner(&self, context: &mut Context) -> Result<bool> {
        self.check(context)?;
        if !self.lower_closed || !self.upper_closed {
            context.charge(1)?;
            return Ok(false);
        }
        match (&self.lower, &self.upper) {
            (Endpoint::Finite(a), Endpoint::Finite(b)) => a.equals(b, context),
            _ => {
                context.charge(1)?;
                Ok(false)
            }
        }
    }

    /// Returns `true` when `point` lies in this interval.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit`, `Cancelled`, `DeadlineExceeded`, or
    /// `Fault(Internal)` on a broken internal invariant.
    pub fn contains(&self, point: &RealAlgebraic, context: &mut Context) -> Result<bool> {
        let mark = context.mark();
        let result = self.contains_inner(point, context);
        context.restore(mark);
        result
    }

    pub(crate) fn contains_inner(
        &self,
        point: &RealAlgebraic,
        context: &mut Context,
    ) -> Result<bool> {
        self.check(context)?;
        check_finite_endpoint(point, context)?;
        self.contains_unchecked(point, context)
    }

    pub(crate) fn contains_unchecked(
        &self,
        point: &RealAlgebraic,
        context: &mut Context,
    ) -> Result<bool> {
        let above_lower = match &self.lower {
            Endpoint::NegativeInfinity => {
                context.charge(1)?;
                true
            }
            Endpoint::Finite(a) => match point.compare(a, context)? {
                Ordering::Greater => true,
                Ordering::Equal => self.lower_closed,
                Ordering::Less => false,
            },
            Endpoint::PositiveInfinity => {
                return Err(internal("interval lower endpoint cannot be +inf"));
            }
        };
        if !above_lower {
            return Ok(false);
        }
        match &self.upper {
            Endpoint::PositiveInfinity => {
                context.charge(1)?;
                Ok(true)
            }
            Endpoint::Finite(b) => match point.compare(b, context)? {
                Ordering::Less => Ok(true),
                Ordering::Equal => Ok(self.upper_closed),
                Ordering::Greater => Ok(false),
            },
            Endpoint::NegativeInfinity => Err(internal("interval upper endpoint cannot be -inf")),
        }
    }

    /// Charged canonical equality of two intervals.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit`, `Cancelled`, `DeadlineExceeded`, or
    /// `Fault(Internal)` on a broken internal invariant.
    pub fn equals(&self, other: &Self, context: &mut Context) -> Result<bool> {
        let mark = context.mark();
        let result = self.equals_inner(other, context);
        context.restore(mark);
        result
    }

    pub(crate) fn equals_inner(&self, other: &Self, context: &mut Context) -> Result<bool> {
        self.check(context)?;
        other.check(context)?;
        if self.lower_closed != other.lower_closed || self.upper_closed != other.upper_closed {
            context.charge(1)?;
            return Ok(false);
        }
        if !self.lower.equals_inner(&other.lower, context)? {
            return Ok(false);
        }
        self.upper.equals_inner(&other.upper, context)
    }

    pub(crate) fn storage_checked(&self) -> (Option<u64>, Option<u64>) {
        let (ln, lb) = self.lower.storage_checked();
        let (un, ub) = self.upper.storage_checked();
        let exact_n = ln
            .and_then(|x| 1_u64.checked_add(x))
            .and_then(|acc| un.and_then(|y| acc.checked_add(y)));
        let exact_b = lb
            .and_then(|x| 4_u64.checked_add(x))
            .and_then(|acc| ub.and_then(|y| acc.checked_add(y)));
        (exact_n, exact_b)
    }

    pub(crate) fn check(&self, context: &mut Context) -> Result<()> {
        if matches!(self.lower, Endpoint::PositiveInfinity)
            || matches!(self.upper, Endpoint::NegativeInfinity)
        {
            return Err(internal("interval has invalid infinite endpoint direction"));
        }
        if (matches!(self.lower, Endpoint::NegativeInfinity) && self.lower_closed)
            || (matches!(self.upper, Endpoint::PositiveInfinity) && self.upper_closed)
        {
            return Err(internal("interval has closed infinite endpoint"));
        }
        self.lower.check(context)?;
        self.upper.check(context)?;
        if let (Endpoint::Finite(a), Endpoint::Finite(b)) = (&self.lower, &self.upper) {
            match a.compare(b, context)? {
                Ordering::Less => {}
                Ordering::Equal if self.lower_closed && self.upper_closed => {}
                Ordering::Equal | Ordering::Greater => {
                    return Err(internal("interval violates nonempty ordering invariant"));
                }
            }
        }
        check_storage_parts(&[self.storage_checked()], context, LimitScope::Value)
    }
}

impl StorageCost for RealInterval {
    /// Logical storage cost: `(1, 4) + lower.storage() + upper.storage()`,
    /// saturating at `u64::MAX`.
    fn storage(&self) -> Storage {
        Storage::new(1, 4)
            .saturating_add(self.lower.storage())
            .saturating_add(self.upper.storage())
    }
}

/// A canonical finite union of real intervals over $\mathbb{R}$.
///
/// The intervals stored in a `RealSet` are guaranteed to be nonempty, strictly
/// sorted by ascending lower endpoint, pairwise disjoint, and maximally merged
/// (adjacent intervals sharing a finite endpoint remain separate only when both
/// sides are open).
///
/// `RealSet` keeps all fields private, omits `PartialEq`, `Eq`, `Ord`, and
/// `Hash`, and is not `Send`:
///
/// ```compile_fail,E0369
/// use kalyx::context::CancelFlag;
/// use kalyx::real_sets::RealSet;
/// use kalyx::{Context, Limits};
///
/// let mut context = Context::new(Limits::new(), CancelFlag::new());
/// let empty = RealSet::empty(&mut context).unwrap();
/// let _same = empty == empty.clone();
/// ```
///
/// ```compile_fail,E0277
/// use kalyx::context::CancelFlag;
/// use kalyx::real_sets::RealSet;
/// use kalyx::{Context, Limits};
///
/// let mut context = Context::new(Limits::new(), CancelFlag::new());
/// let empty = RealSet::empty(&mut context).unwrap();
/// std::thread::spawn(move || drop(empty));
/// ```
#[derive(Clone, Debug)]
pub struct RealSet {
    intervals: Vec<RealInterval>,
    _not_send: PhantomData<Rc<()>>,
}

impl RealSet {
    pub(crate) const fn from_canonical(intervals: Vec<RealInterval>) -> Self {
        Self {
            intervals,
            _not_send: PhantomData,
        }
    }

    /// Constructs the empty set (`union()`).
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit`, `Cancelled`, or `DeadlineExceeded`.
    pub fn empty(context: &mut Context) -> Result<Self> {
        let mark = context.mark();
        let result = Self::empty_inner(context);
        context.restore(mark);
        result
    }

    pub(crate) fn empty_inner(context: &mut Context) -> Result<Self> {
        context.charge(1)?;
        let set = Self::from_canonical(Vec::new());
        set.check_storage_exact(context)?;
        Ok(set)
    }

    /// Constructs the entire real line $(-\infty, +\infty)$ (`reals()`).
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit`, `Cancelled`, or `DeadlineExceeded`.
    pub fn reals(context: &mut Context) -> Result<Self> {
        let mark = context.mark();
        let result = Self::reals_inner(context);
        context.restore(mark);
        result
    }

    pub(crate) fn reals_inner(context: &mut Context) -> Result<Self> {
        context.charge(1)?;
        let interval = RealInterval::from_validated(
            Endpoint::NegativeInfinity,
            false,
            Endpoint::PositiveInfinity,
            false,
        );
        let set = Self::from_canonical(vec![interval]);
        set.check_storage_exact(context)?;
        Ok(set)
    }

    /// Constructs a singleton point set `[value, value]`.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit`, `Cancelled`, `DeadlineExceeded`, or
    /// `Fault(Internal)`.
    pub fn point(value: RealAlgebraic, context: &mut Context) -> Result<Self> {
        let mark = context.mark();
        let result = Self::interval_inner(
            Endpoint::Finite(value.clone()),
            Endpoint::Finite(value),
            true,
            true,
            context,
        );
        context.restore(mark);
        result
    }

    /// Constructs a [`RealSet`] from a single interval specification.
    ///
    /// - Closed infinite endpoints, `lower == PositiveInfinity`,
    ///   `upper == NegativeInfinity`, and reversed finite endpoints
    ///   (`lower > upper`) fail with `FaultKind::InvalidInterval`.
    /// - Degenerate equal-endpoint intervals with both sides closed produce
    ///   the singleton `[a, a]`; the other three (`[a, a)`, `(a, a]`, `(a, a)`)
    ///   normalize to the empty set `union()`.
    ///
    /// # Errors
    ///
    /// Returns `Fault(InvalidInterval)`, `ResourceLimit`, `Cancelled`,
    /// `DeadlineExceeded`, or `Fault(Internal)`.
    pub fn interval(
        lower: Endpoint,
        upper: Endpoint,
        lower_closed: bool,
        upper_closed: bool,
        context: &mut Context,
    ) -> Result<Self> {
        let mark = context.mark();
        let result = Self::interval_inner(lower, upper, lower_closed, upper_closed, context);
        context.restore(mark);
        result
    }

    fn interval_inner(
        lower: Endpoint,
        upper: Endpoint,
        lower_closed: bool,
        upper_closed: bool,
        context: &mut Context,
    ) -> Result<Self> {
        if matches!(lower, Endpoint::PositiveInfinity)
            || matches!(upper, Endpoint::NegativeInfinity)
        {
            return Err(invalid_interval(
                "interval lower bound cannot be +inf and upper bound cannot be -inf",
            ));
        }
        if (matches!(lower, Endpoint::NegativeInfinity) && lower_closed)
            || (matches!(upper, Endpoint::PositiveInfinity) && upper_closed)
        {
            return Err(invalid_interval("infinite interval endpoints must be open"));
        }
        lower.check(context)?;
        upper.check(context)?;
        context.charge(1)?;

        if let (Endpoint::Finite(a), Endpoint::Finite(b)) = (&lower, &upper) {
            match a.compare(b, context)? {
                Ordering::Greater => {
                    return Err(invalid_interval(
                        "interval lower endpoint exceeds upper endpoint",
                    ));
                }
                Ordering::Equal if !(lower_closed && upper_closed) => {
                    return Self::empty_inner(context);
                }
                Ordering::Less | Ordering::Equal => {}
            }
        }

        let interval = RealInterval::from_validated(lower, lower_closed, upper, upper_closed);
        let set = Self::from_canonical(vec![interval]);
        set.check_storage_exact(context)?;
        Ok(set)
    }

    /// Canonical slice of disjoint, ascending, maximally merged intervals.
    #[must_use]
    pub fn intervals(&self) -> &[RealInterval] {
        &self.intervals
    }

    /// Returns `true` when this set is empty (`union()`).
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.intervals.is_empty()
    }

    /// Returns `true` when this set is the entire real line (`reals()`).
    #[must_use]
    pub fn is_reals(&self) -> bool {
        self.intervals.len() == 1 && self.intervals[0].is_reals()
    }

    /// Logical storage cost of this set.
    #[must_use]
    pub fn storage(&self) -> Storage {
        <Self as StorageCost>::storage(self)
    }

    /// Returns the canonical union `self ∪ other`.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit`, `Cancelled`, `DeadlineExceeded`, or
    /// `Fault(Internal)`.
    pub fn union(&self, other: &Self, context: &mut Context) -> Result<Self> {
        let mark = context.mark();
        let result = self.union_inner(other, context);
        context.restore(mark);
        result
    }

    pub(crate) fn union_inner(&self, other: &Self, context: &mut Context) -> Result<Self> {
        self.check(context)?;
        other.check(context)?;
        context.charge(1)?;

        let mut merged: Vec<RealInterval> = Vec::new();
        let mut temp_storage = Storage::new(1, 4);
        let mut i = 0_usize;
        let mut j = 0_usize;

        while i < self.intervals.len() || j < other.intervals.len() {
            context.charge(1)?;
            let next = match (self.intervals.get(i), other.intervals.get(j)) {
                (Some(a), Some(b)) => {
                    if compare_lower_start(a, b, context)? != Ordering::Greater {
                        i += 1;
                        a.clone()
                    } else {
                        j += 1;
                        b.clone()
                    }
                }
                (Some(a), None) => {
                    i += 1;
                    a.clone()
                }
                (None, Some(b)) => {
                    j += 1;
                    b.clone()
                }
                (None, None) => break,
            };
            push_merged_interval(&mut merged, &mut temp_storage, next, context)?;
        }

        let set = Self::from_canonical(merged);
        set.check_storage_exact(context)?;
        Ok(set)
    }

    /// Returns the canonical intersection `self ∩ other`.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit`, `Cancelled`, `DeadlineExceeded`, or
    /// `Fault(Internal)`.
    pub fn intersection(&self, other: &Self, context: &mut Context) -> Result<Self> {
        let mark = context.mark();
        let result = self.intersection_inner(other, context);
        context.restore(mark);
        result
    }

    pub(crate) fn intersection_inner(&self, other: &Self, context: &mut Context) -> Result<Self> {
        self.check(context)?;
        other.check(context)?;
        context.charge(1)?;

        let mut out: Vec<RealInterval> = Vec::new();
        let mut temp_storage = Storage::new(1, 4);
        let mut i = 0_usize;
        let mut j = 0_usize;

        while i < self.intervals.len() && j < other.intervals.len() {
            context.charge(1)?;
            let a = &self.intervals[i];
            let b = &other.intervals[j];

            // Most restrictive lower bound: larger endpoint, or open over closed when equal.
            let (lo, lo_closed) = match a.lower.compare_inner(&b.lower, context)? {
                Ordering::Greater => (a.lower.clone(), a.lower_closed),
                Ordering::Less => (b.lower.clone(), b.lower_closed),
                Ordering::Equal => (a.lower.clone(), a.lower_closed && b.lower_closed),
            };

            // Most restrictive upper bound: smaller endpoint, or open over closed when equal.
            let upper_ord = a.upper.compare_inner(&b.upper, context)?;
            let (hi, hi_closed, advance_a, advance_b) = match upper_ord {
                Ordering::Less => (a.upper.clone(), a.upper_closed, true, false),
                Ordering::Greater => (b.upper.clone(), b.upper_closed, false, true),
                Ordering::Equal => {
                    let closed = a.upper_closed && b.upper_closed;
                    let adv_a = !a.upper_closed || b.upper_closed;
                    let adv_b = !b.upper_closed || a.upper_closed;
                    (a.upper.clone(), closed, adv_a, adv_b)
                }
            };

            let nonempty = match lo.compare_inner(&hi, context)? {
                Ordering::Less => true,
                Ordering::Equal => lo_closed && hi_closed && lo.is_finite(),
                Ordering::Greater => false,
            };

            if nonempty {
                let piece = RealInterval::from_validated(lo, lo_closed, hi, hi_closed);
                temp_storage = temp_storage.saturating_add(piece.storage());
                context.check_storage(temp_storage, LimitScope::Temporary)?;
                out.push(piece);
            }

            if advance_a {
                i += 1;
            }
            if advance_b {
                j += 1;
            }
        }

        let set = Self::from_canonical(out);
        set.check_storage_exact(context)?;
        Ok(set)
    }

    /// Returns the canonical set difference `self \ other`.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit`, `Cancelled`, `DeadlineExceeded`, or
    /// `Fault(Internal)`.
    pub fn difference(&self, other: &Self, context: &mut Context) -> Result<Self> {
        let mark = context.mark();
        let result = self.difference_inner(other, context);
        context.restore(mark);
        result
    }

    pub(crate) fn difference_inner(&self, other: &Self, context: &mut Context) -> Result<Self> {
        self.check(context)?;
        other.check(context)?;
        context.charge(1)?;

        let mut out: Vec<RealInterval> = Vec::new();
        let mut temp_storage = Storage::new(1, 4);
        let mut j = 0_usize;

        for a in &self.intervals {
            context.charge(1)?;
            let mut cur_lower = a.lower.clone();
            let mut cur_lower_closed = a.lower_closed;
            let cur_upper = &a.upper;
            let cur_upper_closed = a.upper_closed;
            let mut consumed = false;

            while j < other.intervals.len() {
                context.charge(1)?;
                let b = &other.intervals[j];

                // Skip intervals of `other` that end strictly before `cur_lower`
                // (or meet at `cur_lower` without removing `cur_lower`).
                let end_vs_start = b.upper.compare_inner(&cur_lower, context)?;
                if end_vs_start == Ordering::Less
                    || (end_vs_start == Ordering::Equal && !(b.upper_closed && cur_lower_closed))
                {
                    j += 1;
                    continue;
                }

                // If `b` starts strictly after `cur_upper` (or meets without overlapping),
                // no further interval of `other` can intersect `a`.
                let start_vs_end = b.lower.compare_inner(cur_upper, context)?;
                if start_vs_end == Ordering::Greater
                    || (start_vs_end == Ordering::Equal && !(b.lower_closed && cur_upper_closed))
                {
                    break;
                }

                // Emit any left piece of `cur` strictly before `b.lower`.
                let left_ord = cur_lower.compare_inner(&b.lower, context)?;
                let has_left = match left_ord {
                    Ordering::Less => true,
                    Ordering::Equal => cur_lower_closed && !b.lower_closed,
                    Ordering::Greater => false,
                };
                if has_left {
                    let left_upper = b.lower.clone();
                    let left_upper_closed = !b.lower_closed;
                    let piece = RealInterval::from_validated(
                        cur_lower.clone(),
                        cur_lower_closed,
                        left_upper,
                        left_upper_closed,
                    );
                    temp_storage = temp_storage.saturating_add(piece.storage());
                    context.check_storage(temp_storage, LimitScope::Temporary)?;
                    out.push(piece);
                }

                // Check whether `b` covers the rest of `cur`.
                let right_ord = b.upper.compare_inner(cur_upper, context)?;
                let covers_right = match right_ord {
                    Ordering::Greater => true,
                    Ordering::Equal => b.upper_closed || !cur_upper_closed,
                    Ordering::Less => false,
                };
                if covers_right {
                    consumed = true;
                    break;
                }

                // Otherwise `b` ends inside `cur`; continue with the right remainder.
                cur_lower = b.upper.clone();
                cur_lower_closed = !b.upper_closed;
                j += 1;
            }

            if !consumed {
                let piece = RealInterval::from_validated(
                    cur_lower,
                    cur_lower_closed,
                    cur_upper.clone(),
                    cur_upper_closed,
                );
                temp_storage = temp_storage.saturating_add(piece.storage());
                context.check_storage(temp_storage, LimitScope::Temporary)?;
                out.push(piece);
            }
        }

        let set = Self::from_canonical(out);
        set.check_storage_exact(context)?;
        Ok(set)
    }

    /// Returns the canonical complement $\mathbb{R} \setminus \mathrm{self}$.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit`, `Cancelled`, `DeadlineExceeded`, or
    /// `Fault(Internal)`.
    pub fn complement(&self, context: &mut Context) -> Result<Self> {
        let mark = context.mark();
        let result = self.complement_inner(context);
        context.restore(mark);
        result
    }

    pub(crate) fn complement_inner(&self, context: &mut Context) -> Result<Self> {
        self.check(context)?;
        if self.intervals.is_empty() {
            return Self::reals_inner(context);
        }
        context.charge(1)?;

        let mut out: Vec<RealInterval> = Vec::new();
        let mut temp_storage = Storage::new(1, 4);
        let mut cursor_lower = Endpoint::NegativeInfinity;
        let mut cursor_lower_closed = false;

        for interval in &self.intervals {
            context.charge(1)?;
            match &interval.lower {
                Endpoint::NegativeInfinity => {}
                Endpoint::Finite(a) => {
                    let piece = RealInterval::from_validated(
                        cursor_lower,
                        cursor_lower_closed,
                        Endpoint::Finite(a.clone()),
                        !interval.lower_closed,
                    );
                    temp_storage = temp_storage.saturating_add(piece.storage());
                    context.check_storage(temp_storage, LimitScope::Temporary)?;
                    out.push(piece);
                }
                Endpoint::PositiveInfinity => {
                    return Err(internal("interval lower endpoint cannot be +inf"));
                }
            }

            match &interval.upper {
                Endpoint::PositiveInfinity => {
                    cursor_lower = Endpoint::PositiveInfinity;
                    cursor_lower_closed = false;
                }
                Endpoint::Finite(b) => {
                    cursor_lower = Endpoint::Finite(b.clone());
                    cursor_lower_closed = !interval.upper_closed;
                }
                Endpoint::NegativeInfinity => {
                    return Err(internal("interval upper endpoint cannot be -inf"));
                }
            }
        }

        if !matches!(cursor_lower, Endpoint::PositiveInfinity) {
            let piece = RealInterval::from_validated(
                cursor_lower,
                cursor_lower_closed,
                Endpoint::PositiveInfinity,
                false,
            );
            temp_storage = temp_storage.saturating_add(piece.storage());
            context.check_storage(temp_storage, LimitScope::Temporary)?;
            out.push(piece);
        }

        let set = Self::from_canonical(out);
        set.check_storage_exact(context)?;
        Ok(set)
    }

    /// Returns `true` when `point` belongs to this set.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit`, `Cancelled`, `DeadlineExceeded`, or
    /// `Fault(Internal)`.
    pub fn contains(&self, point: &RealAlgebraic, context: &mut Context) -> Result<bool> {
        let mark = context.mark();
        let result = self.contains_inner(point, context);
        context.restore(mark);
        result
    }

    pub(crate) fn contains_inner(
        &self,
        point: &RealAlgebraic,
        context: &mut Context,
    ) -> Result<bool> {
        self.check(context)?;
        check_finite_endpoint(point, context)?;
        context.charge(1)?;

        let mut lo = 0_usize;
        let mut hi = self.intervals.len();
        while lo < hi {
            context.charge(1)?;
            let mid = lo + (hi - lo) / 2;
            let interval = &self.intervals[mid];
            let below_lower = match &interval.lower {
                Endpoint::NegativeInfinity => false,
                Endpoint::Finite(a) => match point.compare(a, context)? {
                    Ordering::Less => true,
                    Ordering::Equal => !interval.lower_closed,
                    Ordering::Greater => false,
                },
                Endpoint::PositiveInfinity => {
                    return Err(internal("interval lower endpoint cannot be +inf"));
                }
            };
            if below_lower {
                hi = mid;
                continue;
            }
            let above_upper = match &interval.upper {
                Endpoint::PositiveInfinity => false,
                Endpoint::Finite(b) => match point.compare(b, context)? {
                    Ordering::Greater => true,
                    Ordering::Equal => !interval.upper_closed,
                    Ordering::Less => false,
                },
                Endpoint::NegativeInfinity => {
                    return Err(internal("interval upper endpoint cannot be -inf"));
                }
            };
            if above_upper {
                lo = mid + 1;
            } else {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Charged canonical equality of two real sets.
    ///
    /// Because the interval list is canonical, structural equality of the
    /// intervals is exact mathematical equality of real sets.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit`, `Cancelled`, `DeadlineExceeded`, or
    /// `Fault(Internal)`.
    pub fn equals(&self, other: &Self, context: &mut Context) -> Result<bool> {
        let mark = context.mark();
        let result = self.equals_inner(other, context);
        context.restore(mark);
        result
    }

    pub(crate) fn equals_inner(&self, other: &Self, context: &mut Context) -> Result<bool> {
        self.check(context)?;
        other.check(context)?;
        context.charge(1)?;
        if self.intervals.len() != other.intervals.len() {
            return Ok(false);
        }
        for (a, b) in self.intervals.iter().zip(&other.intervals) {
            if !a.equals_inner(b, context)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub(crate) fn storage_checked(&self) -> (Option<u64>, Option<u64>) {
        let mut nodes = Some(1_u64);
        let mut bytes = Some(4_u64);
        for interval in &self.intervals {
            let (inodes, ibytes) = interval.storage_checked();
            nodes = match (nodes, inodes) {
                (Some(a), Some(b)) => a.checked_add(b),
                _ => None,
            };
            bytes = match (bytes, ibytes) {
                (Some(a), Some(b)) => a.checked_add(b),
                _ => None,
            };
        }
        (nodes, bytes)
    }

    pub(crate) fn check_storage_exact(&self, context: &Context) -> Result<()> {
        check_storage_parts(&[self.storage_checked()], context, LimitScope::Value)
    }

    /// Re-validates canonical invariants and resource limits against `context`.
    pub(crate) fn check(&self, context: &mut Context) -> Result<()> {
        for interval in &self.intervals {
            interval.check(context)?;
        }
        let mut idx = 1_usize;
        while idx < self.intervals.len() {
            let prev = &self.intervals[idx - 1];
            let curr = &self.intervals[idx];
            match (&prev.upper, &curr.lower) {
                (Endpoint::Finite(u), Endpoint::Finite(l)) => match u.compare(l, context)? {
                    Ordering::Less => {}
                    Ordering::Equal if !prev.upper_closed && !curr.lower_closed => {}
                    Ordering::Equal | Ordering::Greater => {
                        return Err(internal("real set intervals are not canonically separated"));
                    }
                },
                _ => {
                    return Err(internal(
                        "real set adjacent intervals have infinite interior endpoint",
                    ));
                }
            }
            idx += 1;
        }
        self.check_storage_exact(context)
    }
}

impl StorageCost for RealSet {
    /// Logical storage cost: `(1, 4)` plus the sum of `interval.storage()`
    /// across all stored intervals, saturating at `u64::MAX`.
    fn storage(&self) -> Storage {
        let mut total = Storage::new(1, 4);
        for interval in &self.intervals {
            total = total.saturating_add(interval.storage());
        }
        total
    }
}

/// Orders intervals by ascending lower bound, placing closed before open when
/// lower endpoints are equal (`[a, ...` before `(a, ...`).
fn compare_lower_start(
    a: &RealInterval,
    b: &RealInterval,
    context: &mut Context,
) -> Result<Ordering> {
    match a.lower.compare_inner(&b.lower, context)? {
        Ordering::Equal => Ok(b.lower_closed.cmp(&a.lower_closed)),
        ord => Ok(ord),
    }
}

/// Pushes an interval whose lower start is at or after the last pushed interval
/// in `merged`, coalescing overlapping or touch-mergeable intervals in place.
pub(crate) fn push_merged_interval(
    merged: &mut Vec<RealInterval>,
    temp_storage: &mut Storage,
    next: RealInterval,
    context: &mut Context,
) -> Result<()> {
    if let Some(last) = merged.last_mut() {
        let ord = last.upper.compare_inner(&next.lower, context)?;
        let should_merge = match ord {
            Ordering::Greater => true,
            Ordering::Equal => last.upper_closed || next.lower_closed,
            Ordering::Less => false,
        };
        if should_merge {
            // Merge lower closedness in case lower endpoints are equal.
            if last.lower.compare_inner(&next.lower, context)? == Ordering::Equal {
                last.lower_closed = last.lower_closed || next.lower_closed;
            }
            // Extend upper endpoint to the larger (closed > open on tie).
            let prev_storage = last.storage();
            match next.upper.compare_inner(&last.upper, context)? {
                Ordering::Greater => {
                    last.upper = next.upper;
                    last.upper_closed = next.upper_closed;
                }
                Ordering::Equal => {
                    last.upper_closed = last.upper_closed || next.upper_closed;
                }
                Ordering::Less => {}
            }
            let new_storage = last.storage();
            let adjusted = Storage::new(
                temp_storage
                    .nodes
                    .saturating_sub(prev_storage.nodes)
                    .saturating_add(new_storage.nodes),
                temp_storage
                    .bytes
                    .saturating_sub(prev_storage.bytes)
                    .saturating_add(new_storage.bytes),
            );
            *temp_storage = adjusted;
            context.check_storage(*temp_storage, LimitScope::Temporary)?;
            return Ok(());
        }
    }
    *temp_storage = temp_storage.saturating_add(next.storage());
    context.check_storage(*temp_storage, LimitScope::Temporary)?;
    merged.push(next);
    Ok(())
}
