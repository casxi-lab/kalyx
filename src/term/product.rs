//! Canonical products.
//!
//! A product is collected from a work stack of operands: nested products are
//! flattened, numbers and the coefficients of nested products are multiplied
//! exactly into one coefficient, ones $(b^{-1})^0$ are set aside as witnesses,
//! and every other operand becomes a factor item: a base and its exponent, 1
//! for an operand that is not a power. A sum $s$ is taken as $s = c \cdot p$,
//! its content $c$ and its primitive part $p$: $c$ multiplies into the
//! coefficient and $p$ is the item, so $(2x + 2y) z = 2 (x + y) z$. The items
//! are sorted by their key, the base and the sign of the exponent, and items
//! with equal keys merge by adding their exponents, so
//! $(2x + 2y)(x + y) = 2 (x + y)^2$; items of one base with exponents of
//! opposite sign have different keys and never merge, so the product keeps
//! every base of $N$. A named constant, an exact number other than 0, is the
//! exception: its key has no sign, so its exponents of both signs add and only
//! their total is checked, a total 0 drops it, and a power of $i$ reduces
//! modulo 4. A zero coefficient keeps the witness $0 \cdot \prod b^{-1}$ of the
//! bases it would drop, and a one $(b^{-1})^0$ stays only where the other
//! factors do not cover its base. A coefficient other than 0 and 1 times a
//! single factor that is a sum is that sum scaled by the coefficient, so no
//! product has a sum as its only factor.
//!
//! Operands that are numbers and one sum $s$ are not collected: the product
//! $a$ of the numbers scales $s$ directly, which gives the term that the
//! collection gives, without the content and the primitive part of $s$, so
//! $-s$, $c s$ and $s / c$ need no room for the primitive part of $s$. The
//! numbers multiply into $a$ in the order of the operands, each product
//! checked with the bound of `Rational::multiply`.
//!
//! The merging runs in rounds. A merged item whose base is a root of a
//! literal degree $n$, `sqrt(u)` or `rootn(u, n)`, and whose exponent is
//! $k \ge n$ keeps the exponent $k \bmod n$, and the parts of
//! $u^{\lfloor k/n \rfloor}$ return to the merging: its coefficient and its
//! ones settle, and its items and constants start the next round together
//! with the merged ones, so $\sqrt{x} \sqrt{x} y = x y$ and
//! $\sqrt{x}^3 = x \sqrt{x}$. A negative exponent leaves a root as it is.
//! Each round sorts and merges again and is charged as the first; the items
//! of a round lie inside the radicands of the roots that returned them, so
//! one round more than the largest depth of the bases ends the rounds, and
//! running out of rounds is a `Fault(Internal)`.

use std::cmp::Ordering;

use crate::number::Rational;
use crate::{Context, Result};

use super::Term;
use super::exponent;
use super::node::{
    self, TermShape, constant_of, first_child, internal, is_constant, is_imaginary_unit, is_one,
    is_sum, multiply_rationals,
};
use super::order;
use super::root;
use super::sort::{self, SortItem, compare_items, item_at};
use super::sum;
use super::witness;

/// A collected factor: `base` raised to `exponent`, which is not 0.
struct FactorItem {
    base: Term,
    exponent: i64,
}

impl SortItem for FactorItem {
    fn sort_term(&self) -> &Term {
        &self.base
    }

    fn sort_negative(&self) -> bool {
        self.exponent < 0
    }
}

/// A finished factor with its key: the base and the sign of its exponent,
/// the factor itself for a factor that is not a power.
struct FactorSlot {
    key: Term,
    negative: bool,
    factor: Term,
}

impl SortItem for FactorSlot {
    fn sort_term(&self) -> &Term {
        &self.key
    }

    fn sort_negative(&self) -> bool {
        self.negative
    }
}

/// A collected factor whose base is a rank-1 constant: its node and the
/// exponent, which is not 0.
struct ConstantItem {
    base: Term,
    exponent: i64,
}

/// The merged power of a rank-1 constant: its node and the sum of the
/// exponents of its factors, which may have both signs.
struct ConstantTotal {
    base: Term,
    total: i128,
}

impl SortItem for ConstantItem {
    fn sort_term(&self) -> &Term {
        &self.base
    }

    /// The key of a constant has no sign: its exponents of both signs merge.
    fn sort_negative(&self) -> bool {
        false
    }
}

/// The state of a product being collected. The factors whose base is a
/// named constant are kept apart from the other items: their exponents add
/// whatever their signs, and a constant, of rank 1, comes before every
/// other base in the order of the keys.
struct ProductState {
    coefficient: Rational,
    constants: Vec<ConstantItem>,
    items: Vec<FactorItem>,
    witnesses: Vec<Term>,
}

/// A product whose rounds have ended: its coefficient, the reduced powers
/// of its constants, its merged entries and its ones.
struct SettledProduct {
    coefficient: Rational,
    powers: Vec<ConstantItem>,
    entries: Vec<FactorItem>,
    witnesses: Vec<Term>,
}

/// The outcome of one round of merging: the settled product, or the state
/// of the next round, to which items returned.
enum ProductRound {
    Settled(SettledProduct),
    Again(ProductState),
}

/// The canonical product of `coefficient` and `operands`: the scaling of
/// [`lone_sum_product`] when the operands are numbers and one sum, and
/// otherwise their [`collection`].
pub(super) fn product(
    coefficient: Rational,
    operands: &[Term],
    context: &mut Context,
) -> Result<Term> {
    if let Some(sum) = lone_sum(operands) {
        return lone_sum_product(coefficient, operands, &sum, context);
    }
    collection(coefficient, operands, context)
}

/// The canonical product of `coefficient` and `operands` collected from the
/// work list: the flattening, the rounds of merging and the assembly.
fn collection(coefficient: Rational, operands: &[Term], context: &mut Context) -> Result<Term> {
    let mut state = ProductState {
        coefficient,
        constants: Vec::new(),
        items: Vec::new(),
        witnesses: Vec::new(),
    };
    let mut pending = Vec::with_capacity(operands.len());
    push_reversed(&mut pending, operands);
    drain(&mut state, pending, context)?;
    settle_and_finish(state, context)
}

/// The only sum among `operands` when every other operand is a number, and
/// `None` when an operand is neither, or when there is no sum or more than
/// one. Reads the shape of each operand up to the first that rules the case
/// out, as `push_reversed` reads them; both product paths then charge each
/// operand one unit.
fn lone_sum(operands: &[Term]) -> Option<Term> {
    let mut found = None;
    let mut fits = true;
    let mut index = 0;
    while fits && index < operands.len() {
        let operand = &operands[index];
        match &operand.0.shape {
            TermShape::Number(_) => {}
            TermShape::Sum(_, _) => match found {
                Some(_) => fits = false,
                None => found = Some(operand.clone()),
            },
            TermShape::Constant(_)
            | TermShape::Symbol(_)
            | TermShape::Call(_)
            | TermShape::Power(_)
            | TermShape::Product(_)
            | TermShape::Condition(_) => fits = false,
        }
        index += 1;
    }
    if fits { found } else { None }
}

/// The product of `coefficient`, the numbers among `operands` and their only
/// sum `sum` $= s$: the coefficient $a$ of the numbers, the exponent 1 of
/// the item of the sum checked as an exponent, and then the zero witness of
/// $\max N(s)$ for $a = 0$, $s$ itself for $a = 1$, and otherwise $s$ scaled
/// by $a$. [`collection`] gives the same term: it takes $s = c \cdot p$
/// with its content $c$ and its primitive part $p = s/c$, checks the item
/// $(p, 1)$, and assembles the coefficient $a c$ with the single factor $p$;
/// $p$ has the cores of $s$, so $\max N(p) = \max N(s)$, and $p$ scaled by
/// $a c$ is $s$ scaled by $a$, coefficient by coefficient. The primitive
/// part, whose numbers and bytes can exceed those of the result, is never
/// built or checked, while the products of the numbers are checked: under a
/// `max_integer_bits` of 64, $-(2^{63} y + z) = -2^{63} y - z$, while the
/// primitive part $y + 2^{-63} z$ of the sum, which the collection computes
/// first, needs the product $2^{-63} \cdot 2^{63}$, whose bound is 65 bits.
fn lone_sum_product(
    coefficient: Rational,
    operands: &[Term],
    sum: &Term,
    context: &mut Context,
) -> Result<Term> {
    let scale = numbers_into(coefficient, operands, context)?;
    exponent::check(1, context)?;
    if scale.is_zero() {
        return zero_product(vec![sum.clone()], &[], context);
    }
    if is_one(&scale) {
        return Ok(sum.clone());
    }
    sum::scaled(&scale, sum, context)
}

/// `coefficient` times the numbers among `operands`, in their order: one
/// unit per operand, as the work list of a product takes it, and each number
/// multiplied into the coefficient as a product of two coefficients.
fn numbers_into(
    coefficient: Rational,
    operands: &[Term],
    context: &mut Context,
) -> Result<Rational> {
    let mut scale = coefficient;
    let mut index = 0;
    while index < operands.len() {
        context.charge(1)?;
        if let TermShape::Number(value) = &operands[index].0.shape {
            scale = multiply_rationals(&scale, value, context)?;
        }
        index += 1;
    }
    Ok(scale)
}

/// The canonical power $b^k$ of a root `base` $= b$ of a literal degree
/// $n \le k$, `exponent` $= k$, which a power reduces as a product of the
/// one item $(b, k)$; the exponent was checked.
pub(super) fn power_of_root(base: Term, exponent: i64, context: &mut Context) -> Result<Term> {
    let state = ProductState {
        coefficient: Rational::from(1),
        constants: Vec::new(),
        items: vec![FactorItem { base, exponent }],
        witnesses: Vec::new(),
    };
    settle_and_finish(state, context)
}

/// The rounds of merging, then the factors of the constants and the
/// product of the settled parts.
fn settle_and_finish(state: ProductState, context: &mut Context) -> Result<Term> {
    let rounds = largest_depth(&state.items).saturating_add(1);
    let settled = settle(state, rounds, context)?;
    let constants = constant_factors(&settled.powers, context)?;
    finish(
        settled.coefficient,
        constants,
        &settled.entries,
        &settled.witnesses,
        context,
    )
}

/// The largest depth of the bases of `items`, 0 for none. Its loop runs
/// once for each item, which the work list has charged.
fn largest_depth(items: &[FactorItem]) -> u64 {
    let mut largest = 0;
    let mut index = 0;
    while index < items.len() {
        let depth = items[index].base.depth();
        if depth > largest {
            largest = depth;
        }
        index += 1;
    }
    largest
}

/// The rounds of merging of `state`, at most `rounds` of them; running out
/// of rounds is a broken invariant.
fn settle(state: ProductState, rounds: u64, context: &mut Context) -> Result<SettledProduct> {
    let mut pending = state;
    let mut left = rounds;
    while left > 0 {
        left -= 1;
        match round(pending, context)? {
            ProductRound::Settled(settled) => return Ok(settled),
            ProductRound::Again(next) => pending = next,
        }
    }
    Err(internal("the rounds of a product did not settle"))
}

/// One round: the constants merge and reduce, the other items merge by key
/// and their exponents are checked, and the merged roots reduce. The round
/// settles when no item and no constant returns.
fn round(state: ProductState, context: &mut Context) -> Result<ProductRound> {
    let (negative, powers) = merge_constants(&state.constants, context)?;
    let coefficient = if negative {
        state.coefficient.negate(context)?
    } else {
        state.coefficient
    };
    let entries = collect(&state.items, context)?;
    let mut back = ProductState {
        coefficient: Rational::from(1),
        constants: Vec::new(),
        items: Vec::new(),
        witnesses: Vec::new(),
    };
    let kept = reduce_roots(entries, &mut back, context)?;
    let coefficient = if is_one(&back.coefficient) {
        coefficient
    } else {
        multiply_rationals(&coefficient, &back.coefficient, context)?
    };
    let mut witnesses = state.witnesses;
    witnesses.append(&mut back.witnesses);
    if back.items.is_empty() && back.constants.is_empty() {
        return Ok(ProductRound::Settled(SettledProduct {
            coefficient,
            powers,
            entries: kept,
            witnesses,
        }));
    }
    let mut constants = powers;
    constants.append(&mut back.constants);
    let mut items = kept;
    items.append(&mut back.items);
    Ok(ProductRound::Again(ProductState {
        coefficient,
        constants,
        items,
        witnesses,
    }))
}

/// The merged entries with their roots reduced: an entry whose base is a
/// root of a literal degree $n$ and whose exponent is $k \ge n$ keeps
/// $k \bmod n$, dropped when it is 0, and gives the parts of
/// $u^{\lfloor k/n \rfloor}$ to `back`, one unit for each. The loop runs
/// once for each entry, which the merge has charged.
fn reduce_roots(
    entries: Vec<FactorItem>,
    back: &mut ProductState,
    context: &mut Context,
) -> Result<Vec<FactorItem>> {
    let mut kept = Vec::with_capacity(entries.len());
    let mut index = 0;
    while index < entries.len() {
        if let Some(item) = reduce_entry(&entries[index], back, context)? {
            kept.push(item);
        }
        index += 1;
    }
    Ok(kept)
}

/// One merged entry with its root reduced: the entry itself unless its
/// base is a root of a literal degree $n$ and its exponent is $k \ge n$;
/// otherwise one unit, the parts of $u^{\lfloor k/n \rfloor}$ into `back`,
/// and the entry with the exponent $k \bmod n$, or none when that is 0.
fn reduce_entry(
    entry: &FactorItem,
    back: &mut ProductState,
    context: &mut Context,
) -> Result<Option<FactorItem>> {
    let same = FactorItem {
        base: entry.base.clone(),
        exponent: entry.exponent,
    };
    let degree = match root::root_degree(&entry.base) {
        Some(degree) => degree,
        None => return Ok(Some(same)),
    };
    if entry.exponent < degree {
        return Ok(Some(same));
    }
    context.charge(1)?;
    let radicand = first_child(&entry.base)?;
    power_parts(back, &radicand, entry.exponent / degree, context)?;
    let rest = entry.exponent % degree;
    if rest == 0 {
        return Ok(None);
    }
    Ok(Some(FactorItem {
        base: same.base,
        exponent: rest,
    }))
}

/// The parts of the power `term`$^q$, $q \ge 1$, into `state`: of a number,
/// its power into the coefficient; of a product, the power of its
/// coefficient and the parts of each factor; of any other term, the parts
/// of [`atom_power_parts`].
fn power_parts(state: &mut ProductState, term: &Term, q: i64, context: &mut Context) -> Result<()> {
    match &term.0.shape {
        TermShape::Number(value) => {
            let power = value.power(q, context)?;
            state.coefficient = multiply_rationals(&state.coefficient, &power, context)?;
            Ok(())
        }
        TermShape::Product(coefficient) => {
            let power = coefficient.power(q, context)?;
            state.coefficient = multiply_rationals(&state.coefficient, &power, context)?;
            factor_power_parts(state, &term.0.children, q, context)
        }
        TermShape::Constant(_)
        | TermShape::Symbol(_)
        | TermShape::Call(_)
        | TermShape::Power(_)
        | TermShape::Sum(_, _) => atom_power_parts(state, term, q, context),
        TermShape::Condition(_) => Err(internal("a condition as a factor of a radicand")),
    }
}

/// The parts of the powers $f^q$ of the factors $f$ of a product. The loop
/// is in a helper of its own, which leaves through no `?` before it.
fn factor_power_parts(
    state: &mut ProductState,
    factors: &[Term],
    q: i64,
    context: &mut Context,
) -> Result<()> {
    let mut index = 0;
    while index < factors.len() {
        atom_power_parts(state, &factors[index], q, context)?;
        index += 1;
    }
    Ok(())
}

/// The parts of the power `term`$^q$, $q \ge 1$, of a term that is neither
/// a number nor a product: a one $(b^{-1})^0$ is set aside, since every
/// power of a one is the one itself; a power $b^j$ gives the item
/// $(b, jq)$, whose exponent is checked; a sum $c \cdot p$ gives $c^q$ and
/// the item $(p, q)$; and any other term $t$ the item $(t, q)$.
fn atom_power_parts(
    state: &mut ProductState,
    term: &Term,
    q: i64,
    context: &mut Context,
) -> Result<()> {
    match &term.0.shape {
        TermShape::Power(inner) => {
            if *inner == 0 {
                state.witnesses.push(term.clone());
                return Ok(());
            }
            let merged = exponent::product(*inner, q, context)?;
            let base = first_child(term)?;
            push_item(state, base, merged);
            Ok(())
        }
        TermShape::Sum(_, _) => {
            let (content, part) = sum::primitive(term, context)?;
            if !is_one(&content) {
                let power = content.power(q, context)?;
                state.coefficient = multiply_rationals(&state.coefficient, &power, context)?;
            }
            push_item(state, part, q);
            Ok(())
        }
        TermShape::Constant(_) | TermShape::Symbol(_) | TermShape::Call(_) => {
            push_item(state, term.clone(), q);
            Ok(())
        }
        TermShape::Number(_) | TermShape::Product(_) | TermShape::Condition(_) => Err(internal(
            "a number, a product, or a condition as a factor of a radicand",
        )),
    }
}

/// The item `base^exponent` among the constants when `base` is a rank-1
/// constant, and among the other items otherwise.
fn push_item(state: &mut ProductState, base: Term, exponent: i64) {
    if is_constant(&base) {
        state.constants.push(ConstantItem { base, exponent });
    } else {
        state.items.push(FactorItem { base, exponent });
    }
}

/// Pushes clones of `terms` in reverse, so that the first is taken first.
fn push_reversed(stack: &mut Vec<Term>, terms: &[Term]) {
    let mut index = terms.len();
    while index > 0 {
        index -= 1;
        stack.push(terms[index].clone());
    }
}

/// Takes the operands from the work stack, one unit each.
fn drain(state: &mut ProductState, mut pending: Vec<Term>, context: &mut Context) -> Result<()> {
    while let Some(term) = pending.pop() {
        context.charge(1)?;
        take(state, &mut pending, &term, context)?;
    }
    Ok(())
}

/// Collects one operand.
fn take(
    state: &mut ProductState,
    pending: &mut Vec<Term>,
    term: &Term,
    context: &mut Context,
) -> Result<()> {
    match &term.0.shape {
        TermShape::Number(value) => {
            state.coefficient = multiply_rationals(&state.coefficient, value, context)?;
            Ok(())
        }
        TermShape::Product(coefficient) => {
            state.coefficient = multiply_rationals(&state.coefficient, coefficient, context)?;
            push_reversed(pending, &term.0.children);
            Ok(())
        }
        TermShape::Power(exponent) => {
            if *exponent == 0 {
                state.witnesses.push(term.clone());
                return Ok(());
            }
            exponent::check(*exponent, context)?;
            let base = first_child(term)?;
            if is_constant(&base) {
                state.constants.push(ConstantItem {
                    base,
                    exponent: *exponent,
                });
            } else {
                state.items.push(FactorItem {
                    base,
                    exponent: *exponent,
                });
            }
            Ok(())
        }
        TermShape::Constant(_) => {
            state.constants.push(ConstantItem {
                base: term.clone(),
                exponent: 1,
            });
            Ok(())
        }
        TermShape::Sum(_, _) => {
            let (content, part) = sum::primitive(term, context)?;
            state.coefficient = multiply_rationals(&state.coefficient, &content, context)?;
            state.items.push(FactorItem {
                base: part,
                exponent: 1,
            });
            Ok(())
        }
        TermShape::Symbol(_) | TermShape::Call(_) => {
            state.items.push(FactorItem {
                base: term.clone(),
                exponent: 1,
            });
            Ok(())
        }
        TermShape::Condition(_) => Err(node::syntax_class_error(
            "a condition cannot be a factor of a product",
        )),
    }
}

/// The factor items sorted by key, with the items of equal keys merged:
/// their exponents, of one sign, add.
fn collect(items: &[FactorItem], context: &mut Context) -> Result<Vec<FactorItem>> {
    let positions = sort::sorted_order(items, context)?;
    let entries = merge_in_order(items, &positions, context)?;
    check_exponents(&entries, context)?;
    Ok(entries)
}

/// Checks the exponent of every merged entry against `max_exponent` and the
/// width of `i64`, an entry of one item and the implicit exponent 1 of a
/// factor that is not a power included; charges nothing. Its loop runs once
/// for each entry, which the merge has charged.
fn check_exponents(entries: &[FactorItem], context: &Context) -> Result<()> {
    let mut index = 0;
    while index < entries.len() {
        exponent::check(entries[index].exponent, context)?;
        index += 1;
    }
    Ok(())
}

/// The factor items of `items` in the sorted order `positions`, one unit
/// each, with the items of equal keys merged. The loop is in a helper of
/// its own, which leaves through no `?` before it.
fn merge_in_order(
    items: &[FactorItem],
    positions: &[usize],
    context: &mut Context,
) -> Result<Vec<FactorItem>> {
    let mut entries: Vec<FactorItem> = Vec::with_capacity(items.len());
    let mut index = 0;
    while index < positions.len() {
        context.charge(1)?;
        let item = item_at(items, positions, index)?;
        absorb(&mut entries, item, context)?;
        index += 1;
    }
    Ok(entries)
}

/// Adds `item` to the sorted entries: merged into the last entry when their
/// keys are equal, appended otherwise.
fn absorb(entries: &mut Vec<FactorItem>, item: &FactorItem, context: &mut Context) -> Result<()> {
    let same = match entries.last() {
        Some(last) => compare_items(last, item, context)? == Ordering::Equal,
        None => false,
    };
    if !same {
        entries.push(FactorItem {
            base: item.base.clone(),
            exponent: item.exponent,
        });
        return Ok(());
    }
    let last_exponent = match entries.last() {
        Some(last) => last.exponent,
        None => return Err(internal("a merged factor disappeared")),
    };
    let merged = exponent::sum(last_exponent, item.exponent, context)?;
    match entries.last_mut() {
        Some(last) => {
            last.exponent = merged;
            Ok(())
        }
        None => Err(internal("a merged factor disappeared")),
    }
}

/// The merged powers of the named constants among the factors, in the
/// order of their names, and whether their reduction gives the sign $-1$:
/// the items of the constants are sorted and merged as other items are,
/// except that the key of a constant has no sign, so its exponents add
/// whatever their signs, and only each total is checked as an exponent. A
/// total 0 drops the constant, since $c^0 = 1$ for a constant $c$, and a
/// power of $i$ reduces by its exponent modulo 4 to 1, $i$, $-1$ or $-i$,
/// the sign going into the coefficient.
fn merge_constants(
    items: &[ConstantItem],
    context: &mut Context,
) -> Result<(bool, Vec<ConstantItem>)> {
    let positions = sort::sorted_order(items, context)?;
    let totals = constant_totals(items, &positions, context)?;
    reduce_constants(&totals, context)
}

/// The sums of the exponents of the items of each named constant, in the
/// sorted order `positions`, one unit for each item. The loop is in a
/// helper of its own, which leaves through no `?` before it.
fn constant_totals(
    items: &[ConstantItem],
    positions: &[usize],
    context: &mut Context,
) -> Result<Vec<ConstantTotal>> {
    let mut totals: Vec<ConstantTotal> = Vec::with_capacity(items.len());
    let mut index = 0;
    while index < positions.len() {
        context.charge(1)?;
        add_constant(&mut totals, item_at(items, positions, index)?, context)?;
        index += 1;
    }
    Ok(totals)
}

/// Whether two rank-1 constant nodes represent the same constant. Named
/// constants compare by discriminant without charging; real algebraic
/// constants compare structurally via [`order::compare`].
fn same_constant(left: &Term, right: &Term, context: &mut Context) -> Result<bool> {
    match (constant_of(left), constant_of(right)) {
        (Some(a), Some(b)) => Ok(a == b),
        (Some(_), None) | (None, Some(_)) => Ok(false),
        (None, None) => Ok(order::compare(left, right, context)? == Ordering::Equal),
    }
}

/// Adds the exponent of `item` to the last total when it is that of the
/// same constant, exactly in `i128`, and appends a new total otherwise.
fn add_constant(
    totals: &mut Vec<ConstantTotal>,
    item: &ConstantItem,
    context: &mut Context,
) -> Result<()> {
    let same = match totals.last() {
        Some(last) => same_constant(&last.base, &item.base, context)?,
        None => false,
    };
    if !same {
        totals.push(ConstantTotal {
            base: item.base.clone(),
            total: item.exponent as i128,
        });
        return Ok(());
    }
    match totals.last_mut() {
        Some(last) => match last.total.checked_add(item.exponent as i128) {
            Some(total) => {
                last.total = total;
                Ok(())
            }
            None => Err(internal("the exponents of a constant beyond i128")),
        },
        None => Err(internal("a merged constant disappeared")),
    }
}

/// Checks each total as an exponent and reduces it as [`reduced`] states;
/// charges nothing.
fn reduce_constants(
    totals: &[ConstantTotal],
    context: &Context,
) -> Result<(bool, Vec<ConstantItem>)> {
    let mut negative = false;
    let mut powers = Vec::with_capacity(totals.len());
    let mut index = 0;
    while index < totals.len() {
        let entry = &totals[index];
        let (sign, exponent) = reduced(&entry.base, exponent::total(entry.total, context)?);
        if sign {
            negative = !negative;
        }
        if exponent != 0 {
            powers.push(ConstantItem {
                base: entry.base.clone(),
                exponent,
            });
        }
        index += 1;
    }
    Ok((negative, powers))
}

/// The reduced power of `base` with the checked total `exponent`: the
/// sign $-1$ and the exponent that remains, 0 when the constant drops. A
/// power $i^k$ gives the sign for $k \bmod 4 \in \{2, 3\}$ and the exponent 1
/// for an odd $k$, otherwise 0; any other constant ($\pi$ or a real algebraic
/// constant) keeps its exponent.
fn reduced(base: &Term, exponent: i64) -> (bool, i64) {
    if !is_imaginary_unit(base) {
        return (false, exponent);
    }
    let rest = exponent::residue_modulo_four(exponent);
    (rest >= 2, rest % 2)
}

/// The factors of the merged powers of the constants, in order: the
/// constant for the exponent 1 and otherwise its power, one unit each.
fn constant_factors(powers: &[ConstantItem], context: &mut Context) -> Result<Vec<Term>> {
    let mut factors = Vec::with_capacity(powers.len());
    let mut index = 0;
    while index < powers.len() {
        context.charge(1)?;
        let power = &powers[index];
        if power.exponent == 1 {
            factors.push(power.base.clone());
        } else {
            factors.push(node::make(
                TermShape::Power(power.exponent),
                vec![power.base.clone()],
                context,
            )?);
        }
        index += 1;
    }
    Ok(factors)
}

/// The product of `coefficient`, the factors of the constants, the sorted
/// entries and the witnesses.
fn finish(
    coefficient: Rational,
    mut factors: Vec<Term>,
    entries: &[FactorItem],
    witnesses: &[Term],
    context: &mut Context,
) -> Result<Term> {
    let mut rest = entry_factors(entries, context)?;
    factors.append(&mut rest);
    if coefficient.is_zero() {
        return zero_product(factors, witnesses, context);
    }
    if witnesses.is_empty() {
        return assemble(coefficient, factors, context);
    }
    let factors = with_witnesses(factors, witnesses, context)?;
    assemble(coefficient, factors, context)
}

/// The factors of the entries, in order: the base for the exponent 1, and
/// otherwise its power, one unit each. The base of an entry is never a
/// number or a product, a base that is a sum is primitive, its exponent
/// never merges with it, and after the rounds the exponent of a root is
/// below its degree, so each power is canonical as it is built.
fn entry_factors(entries: &[FactorItem], context: &mut Context) -> Result<Vec<Term>> {
    let mut factors = Vec::with_capacity(entries.len());
    let mut index = 0;
    while index < entries.len() {
        context.charge(1)?;
        let entry = &entries[index];
        if entry.exponent == 1 {
            factors.push(entry.base.clone());
        } else {
            factors.push(node::make(
                TermShape::Power(entry.exponent),
                vec![entry.base.clone()],
                context,
            )?);
        }
        index += 1;
    }
    Ok(factors)
}

/// A product whose coefficient is 0: $0 \cdot \prod b^{-1}$ over the maximal
/// bases that occur with a negative exponent in its factors and witnesses,
/// or the number 0 when there are none.
fn zero_product(mut factors: Vec<Term>, witnesses: &[Term], context: &mut Context) -> Result<Term> {
    factors.extend_from_slice(witnesses);
    let top = witness::maximal_bases(&factors, context)?;
    witness::zero_with(&top, context)
}

/// The factors with the ones $(b^{-1})^0$ that the witnesses need: the
/// maximal bases of the witnesses that the factors do not cover, in the
/// order of the factor keys. A base of the witnesses that the factors do not
/// cover is maximal exactly when it is not an inner base of the witnesses:
/// $N$ of the factors holds every base inside each of its elements.
fn with_witnesses(
    factors: Vec<Term>,
    witnesses: &[Term],
    context: &mut Context,
) -> Result<Vec<Term>> {
    let (needed, inner) = witness::negative_bases_with_inner(witnesses, context)?;
    let covered = witness::negative_bases(&factors, context)?;
    let rest = witness::difference(&needed, &covered, context)?;
    let top = witness::difference(&rest, &inner, context)?;
    if top.is_empty() {
        return Ok(factors);
    }
    let mut extra = witness::ones(&top, context)?;
    let mut all = factors;
    all.append(&mut extra);
    sort_factors(&all, context)
}

/// `factors` in the order of their keys, each charged when the key is
/// formed.
fn sort_factors(factors: &[Term], context: &mut Context) -> Result<Vec<Term>> {
    let slots = factor_slots(factors, context)?;
    let positions = sort::sorted_order(&slots, context)?;
    ordered_factors(&slots, &positions)
}

/// The factors of `slots` in the sorted order `positions`, the order of
/// their keys. The loop is in a helper of its own, which leaves through no
/// `?` before it.
fn ordered_factors(slots: &[FactorSlot], positions: &[usize]) -> Result<Vec<Term>> {
    let mut sorted = Vec::with_capacity(slots.len());
    let mut index = 0;
    while index < positions.len() {
        sorted.push(item_at(slots, positions, index)?.factor.clone());
        index += 1;
    }
    Ok(sorted)
}

/// The key of each factor: the base and the sign of its exponent for a
/// power, the base alone for a power of a constant, the factor itself
/// otherwise.
fn factor_slots(factors: &[Term], context: &mut Context) -> Result<Vec<FactorSlot>> {
    let mut slots = Vec::with_capacity(factors.len());
    let mut index = 0;
    while index < factors.len() {
        context.charge(1)?;
        slots.push(factor_slot(&factors[index])?);
        index += 1;
    }
    Ok(slots)
}

/// The key of one factor.
fn factor_slot(factor: &Term) -> Result<FactorSlot> {
    match &factor.0.shape {
        TermShape::Power(exponent) => {
            let key = first_child(factor)?;
            let negative = *exponent < 0 && !node::is_constant(&key);
            Ok(FactorSlot {
                key,
                negative,
                factor: factor.clone(),
            })
        }
        TermShape::Number(_)
        | TermShape::Constant(_)
        | TermShape::Symbol(_)
        | TermShape::Call(_)
        | TermShape::Product(_)
        | TermShape::Sum(_, _)
        | TermShape::Condition(_) => Ok(FactorSlot {
            key: factor.clone(),
            negative: false,
            factor: factor.clone(),
        }),
    }
}

/// The product of a coefficient that is not 0 and sorted factors: the number
/// alone without factors, [`assemble_one`] for one factor, and otherwise a
/// product node.
pub(super) fn assemble(
    coefficient: Rational,
    mut factors: Vec<Term>,
    context: &mut Context,
) -> Result<Term> {
    if factors.is_empty() {
        return node::number(coefficient, context);
    }
    if factors.len() == 1 {
        return match factors.pop() {
            Some(factor) => assemble_one(coefficient, factor, context),
            None => Err(internal("a factor disappeared")),
        };
    }
    node::make(TermShape::Product(coefficient), factors, context)
}

/// The product of a coefficient that is not 0 and one factor: the factor
/// alone for the coefficient 1; for another coefficient, the factor scaled
/// by it when the factor is a sum, and otherwise a product node.
fn assemble_one(coefficient: Rational, factor: Term, context: &mut Context) -> Result<Term> {
    if is_one(&coefficient) {
        return Ok(factor);
    }
    if is_sum(&factor) {
        return sum::scaled(&coefficient, &factor, context);
    }
    node::make(TermShape::Product(coefficient), vec![factor], context)
}

/// The bodies of `collect` and `ordered_factors` from before their loops
/// moved into `merge_in_order` and the new `ordered_factors`, copied
/// verbatim with only their names changed, and the differential tests of
/// the rewrites.
#[cfg(test)]
mod rewrite_copies {
    use super::*;
    use crate::term::tests::{agree_under_every_budget, sample_terms, text, texts};

    fn collect_before(items: &[FactorItem], context: &mut Context) -> Result<Vec<FactorItem>> {
        let positions = sort::sorted_order(items, context)?;
        let mut entries: Vec<FactorItem> = Vec::with_capacity(items.len());
        let mut index = 0;
        while index < positions.len() {
            context.charge(1)?;
            absorb(&mut entries, item_at(items, &positions, index)?, context)?;
            index += 1;
        }
        Ok(entries)
    }

    fn ordered_factors_before(slots: &[FactorSlot], context: &mut Context) -> Result<Vec<Term>> {
        let positions = sort::sorted_order(slots, context)?;
        let mut sorted = Vec::with_capacity(slots.len());
        let mut index = 0;
        while index < positions.len() {
            sorted.push(item_at(slots, &positions, index)?.factor.clone());
            index += 1;
        }
        Ok(sorted)
    }

    /// The items as text: each base with its exponent.
    fn items_text(items: &[FactorItem]) -> String {
        let mut parts = Vec::new();
        for item in items {
            parts.push(format!("{}^{}", text(&item.base), item.exponent));
        }
        parts.join("; ")
    }

    /// The factor items of the bases of `sample_terms` that are no powers,
    /// with the exponents `exponents` in turn.
    fn items(count: usize, exponents: &[i64]) -> Vec<FactorItem> {
        let bases: Vec<Term> = sample_terms()
            .into_iter()
            .filter(|t| !matches!(t.0.shape, TermShape::Power(_)))
            .collect();
        let mut items = Vec::new();
        for index in 0..count {
            items.push(FactorItem {
                base: bases[(index * 3) % bases.len()].clone(),
                exponent: exponents[index % exponents.len()],
            });
        }
        items
    }

    // The rewritten `collect` and its copy agree on no item, one, four items
    // of four bases, six items in which two pairs of one key merge, and
    // twenty items, in which bases also occur with exponents of both signs,
    // which do not merge, under every work budget. The copy is the `collect`
    // from before the exponent of every merged item was checked; the two
    // agree here because every exponent of the lists is within the default
    // limits.
    #[test]
    fn collect_agrees_with_its_copy() {
        let lists = [
            items(0, &[1]),
            items(1, &[2]),
            items(4, &[1, 2]),
            items(6, &[1, -1, 2, -3]),
            items(20, &[1, -2, 3]),
        ];
        for list in &lists {
            agree_under_every_budget(
                &format!("{} items", list.len()),
                &|c| collect_before(list, c),
                &|c| collect(list, c),
                &|e| items_text(e),
            );
        }
    }

    // The rewritten sort of the finished factors and the copy of the earlier
    // `ordered_factors` after the same slots agree on no factor, one and
    // all the sample terms, repeated, under every work budget.
    #[test]
    fn ordered_factors_agrees_with_its_copy() {
        let terms = sample_terms();
        let mut many = terms.clone();
        many.extend(terms.iter().rev().cloned());
        let lists: [&[Term]; 3] = [&[], &terms[..1], &many];
        for factors in lists {
            agree_under_every_budget(
                &format!("{} factors", factors.len()),
                &|c| {
                    let slots = factor_slots(factors, c)?;
                    ordered_factors_before(&slots, c)
                },
                &|c| sort_factors(factors, c),
                &|t| texts(t),
            );
        }
    }
}

/// The products of numbers and a single sum, scaled directly, against the
/// collection of the same operands, which built them before.
#[cfg(test)]
mod lone_sums {
    use super::*;
    use crate::context::{CancelFlag, StorageCost};
    use crate::term::tests::text;
    use crate::{Limits, number::Integer};

    fn context(limits: Limits) -> Context {
        Context::new(limits, CancelFlag::new())
    }

    fn number(numerator: i64, denominator: i64, c: &mut Context) -> Term {
        let value = Rational::new(Integer::from(numerator), Integer::from(denominator), c).unwrap();
        Term::number(value, c).unwrap()
    }

    /// The outcome as a text: the display of a term, or the kind of the
    /// error with the limit that it names.
    fn outcome(result: &Result<Term>) -> String {
        match result {
            Ok(term) => text(term),
            Err(error) => format!(
                "{:?} {:?}",
                error.kind(),
                error.exceeded().map(|limit| limit.id().clone())
            ),
        }
    }

    /// Sums of every shape that a single sum among numbers can take: the
    /// content 1 and 2, a witness monomial, a witness as the only monomial,
    /// whose content is the constant, constants, calls, negative powers,
    /// large coefficients and coefficients whose primitive part has larger
    /// numbers than the sum.
    fn sums(c: &mut Context) -> Vec<Term> {
        let x = Term::symbol("x", c).unwrap();
        let y = Term::symbol("y", c).unwrap();
        let z = Term::symbol("z", c).unwrap();
        let pi = Term::constant("pi", c).unwrap();
        let i = Term::constant("i", c).unwrap();
        let inverse = x.power(-1, c).unwrap();
        let minus_inverse = inverse.negate(c).unwrap();
        let sine = Term::call("sin", std::slice::from_ref(&x), c).unwrap();
        let large = Term::number(Rational::from(2_i64).power(40, c).unwrap(), c).unwrap();
        let small = large.power(-1, c).unwrap();
        let parts: [Vec<Term>; 9] = [
            vec![x.clone(), y.clone()],
            vec![
                Term::product(&[number(2, 1, c), x.clone()], c).unwrap(),
                Term::product(&[number(2, 1, c), y.clone()], c).unwrap(),
            ],
            vec![
                number(3, 1, c),
                Term::product(&[number(2, 1, c), y.clone()], c).unwrap(),
                inverse.clone(),
                minus_inverse.clone(),
            ],
            vec![number(-4, 1, c), inverse.clone(), minus_inverse],
            vec![
                Term::product(&[number(2, 1, c), pi], c).unwrap(),
                Term::product(&[number(-3, 1, c), i, x.clone()], c).unwrap(),
            ],
            vec![
                sine,
                Term::product(&[number(-4095, 1, c), y.clone()], c).unwrap(),
            ],
            vec![
                Term::product(&[number(4095, 1, c), x.clone()], c).unwrap(),
                y.clone(),
                z,
            ],
            vec![inverse, number(-1, 3, c), y.clone()],
            vec![
                Term::product(&[large, x], c).unwrap(),
                Term::product(&[small, y], c).unwrap(),
            ],
        ];
        let mut sums = Vec::new();
        for operands in &parts {
            sums.push(Term::sum(operands, c).unwrap());
        }
        sums
    }

    // Under the default limits and under a `max_exponent` of 0, the scaling
    // of a single sum by numbers and the collection of the same operands
    // give the same outcome: the same term, by structure, display and
    // storage, or an error naming the same limit. The coefficients are 1
    // and the -1 of a negation, the numbers 0, 1, -1, 2, -1/3, 2^40 and
    // several in a row, and the sum stands first, among and after them.
    #[test]
    fn the_scaling_of_a_lone_sum_is_the_product_that_the_collection_gives() {
        let c = &mut context(Limits::new());
        let sums = sums(c);
        let numbers: [Vec<Term>; 9] = [
            vec![],
            vec![number(0, 1, c)],
            vec![number(1, 1, c)],
            vec![number(-1, 1, c)],
            vec![number(2, 1, c)],
            vec![number(-1, 3, c)],
            vec![number(2, 1, c), number(-1, 2, c)],
            vec![number(3, 1, c), number(0, 1, c), number(5, 1, c)],
            vec![Term::number(Rational::from(2_i64).power(40, c).unwrap(), c).unwrap()],
        ];
        let mut cases = 0;
        for sum in &sums {
            for list in &numbers {
                for position in 0..=list.len() {
                    let mut operands = list.clone();
                    operands.insert(position, sum.clone());
                    assert!(lone_sum(&operands).is_some());
                    for start in [1_i64, -1] {
                        for limits in [Limits::new(), Limits::new().with_max_exponent(0)] {
                            let first = &mut context(limits);
                            let direct =
                                lone_sum_product(Rational::from(start), &operands, sum, first);
                            let second = &mut context(limits);
                            let collected = collection(Rational::from(start), &operands, second);
                            let what = format!("{start} {}", texts_of(&operands));
                            assert_eq!(outcome(&direct), outcome(&collected), "{what}");
                            if let (Ok(direct), Ok(collected)) = (&direct, &collected) {
                                assert!(direct.equals(collected, c).unwrap(), "{what}");
                                assert_eq!(direct.storage(), collected.storage(), "{what}");
                            }
                            cases += 1;
                        }
                    }
                }
            }
        }
        assert_eq!(cases, 9 * 20 * 4);
    }

    // Only numbers and exactly one sum take the direct scaling.
    #[test]
    fn only_numbers_and_one_sum_are_a_lone_sum() {
        let c = &mut context(Limits::new());
        let sums = sums(c);
        let x = Term::symbol("x", c).unwrap();
        let y = Term::symbol("y", c).unwrap();
        let two = number(2, 1, c);
        let x_y = Term::product(&[x.clone(), y], c).unwrap();
        let square = x.power(2, c).unwrap();
        let pi = Term::constant("pi", c).unwrap();
        let sine = Term::call("sin", std::slice::from_ref(&x), c).unwrap();
        let one = x.power(-1, c).unwrap().power(0, c).unwrap();
        let lists: [Vec<Term>; 10] = [
            vec![],
            vec![two.clone()],
            vec![sums[0].clone(), x],
            vec![sums[0].clone(), two.clone(), sums[1].clone()],
            vec![sums[0].clone(), sums[0].clone()],
            vec![two, sums[0].clone(), x_y],
            vec![sums[0].clone(), square],
            vec![sums[0].clone(), pi],
            vec![sums[0].clone(), sine],
            vec![sums[0].clone(), one],
        ];
        for operands in &lists {
            assert!(lone_sum(operands).is_none(), "{}", texts_of(operands));
        }
    }

    fn texts_of(terms: &[Term]) -> String {
        let mut parts = Vec::new();
        for term in terms {
            parts.push(text(term));
        }
        parts.join(", ")
    }
}
