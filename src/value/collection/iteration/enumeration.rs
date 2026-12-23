//! Exact counts and lexicographic positions of products, permutations and
//! combinations.
//!
//! An enumeration chooses positions of its sources and never looks at their
//! values, so equal values at different positions are different choices. The
//! owning iterator holds the sources and accounts for the count and the
//! positions in its cost.
//!
//! A count is metadata of an iterator and not a value: its bytes are bounded
//! by `max_storage_bytes`, and `max_integer_bits` does not apply to it. Every
//! step charges its work before it is made: one unit, or for the arithmetic of
//! a count the amount of the scratch operations of [`Integer`]. Every loop
//! runs over an index, so no function recurses.

use crate::context::Storage;
use crate::number::Integer;
use crate::{Context, Error, FaultKind, LimitField, LimitScope, Result};

/// What an enumeration chooses.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum EnumerationKind {
    /// One position of every source.
    Product,
    /// `k` distinct positions of one source, in any order.
    Permutation,
    /// `k` distinct positions of one source, in increasing order.
    Combination,
}

impl EnumerationKind {
    /// The name in the display of an iterator.
    pub(super) const fn name(self) -> &'static str {
        match self {
            Self::Product => "product",
            Self::Permutation => "permutation",
            Self::Combination => "combination",
        }
    }
}

/// The exact number of choices, without making any. `k` does not apply to a
/// product; the other kinds take the length of exactly one source.
pub(super) fn count(
    kind: EnumerationKind,
    lengths: &[usize],
    k: usize,
    context: &mut Context,
) -> Result<Integer> {
    context.charge(1)?;
    match kind {
        EnumerationKind::Product => product_count(lengths, context),
        EnumerationKind::Permutation => {
            let n = source_length(lengths)?;
            if k > n {
                return Ok(Integer::from(0_u64));
            }
            arrangement_count(n, k, context)
        }
        EnumerationKind::Combination => {
            let n = source_length(lengths)?;
            if k > n {
                return Ok(Integer::from(0_u64));
            }
            combination_count(n, k, context)
        }
    }
}

/// The first positions, which are none at all when nothing is chosen; `None`
/// when there is no choice, before the `k` positions are allocated.
pub(super) fn first(
    kind: EnumerationKind,
    lengths: &[usize],
    k: usize,
    context: &mut Context,
) -> Result<Option<Vec<usize>>> {
    context.charge(1)?;
    let width = match kind {
        EnumerationKind::Product => {
            if has_empty_factor(lengths, context)? {
                return Ok(None);
            }
            lengths.len()
        }
        EnumerationKind::Permutation | EnumerationKind::Combination => {
            if k > source_length(lengths)? {
                return Ok(None);
            }
            k
        }
    };
    let mut positions = reserved_positions(width, context)?;
    let mut index = 0;
    loop {
        context.charge(1)?;
        if index == width {
            return Ok(Some(positions));
        }
        positions.push(match kind {
            EnumerationKind::Product => 0,
            EnumerationKind::Permutation | EnumerationKind::Combination => index,
        });
        index += 1;
    }
}

/// Moves `positions` to the lexicographically next ones, and answers whether
/// there are any; otherwise, and on every error, `positions` stays as it is.
/// No positions have no successor. An enumeration without a choice, by a `k`
/// beyond the length of its source or by an empty factor of a product, has no
/// next positions either, whatever `positions` holds.
///
/// # Errors
///
/// `Fault(DimensionMismatch)` when a permutation or a combination has not
/// exactly one length, and, for an enumeration that has a choice, when
/// `positions` is no state of it: the wrong number of positions, a position
/// that is not below the length of its source, a permutation that repeats a
/// position, or a combination whose positions do not increase.
#[cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "the driver of iterators steps an enumeration with it"
    )
)]
pub(super) fn advance(
    kind: EnumerationKind,
    lengths: &[usize],
    k: usize,
    positions: &mut [usize],
    context: &mut Context,
) -> Result<bool> {
    context.charge(1)?;
    let width = match kind {
        EnumerationKind::Product => {
            if has_empty_factor(lengths, context)? {
                return Ok(false);
            }
            lengths.len()
        }
        EnumerationKind::Permutation | EnumerationKind::Combination => {
            if k > source_length(lengths)? {
                return Ok(false);
            }
            k
        }
    };
    if positions.len() != width {
        return Err(invalid_positions());
    }
    validate_positions(kind, lengths, positions, context)?;
    if positions.is_empty() {
        return Ok(false);
    }
    // Every scan and every change that can fail works on this copy, and the
    // copy back is charged before it is made.
    let mut next = copied_positions(positions, context)?;
    let exists = match kind {
        EnumerationKind::Product => next_product(lengths, &mut next, context)?,
        EnumerationKind::Permutation => next_arrangement(lengths[0], &mut next, context)?,
        EnumerationKind::Combination => next_combination(lengths[0], &mut next, context)?,
    };
    if exists {
        charge_position_copy(positions.len(), context)?;
        positions.copy_from_slice(&next);
    }
    Ok(exists)
}

fn source_length(lengths: &[usize]) -> Result<usize> {
    match lengths {
        [n] => Ok(*n),
        _ => Err(invalid_positions()),
    }
}

fn invalid_positions() -> Error {
    Error::new(
        FaultKind::DimensionMismatch,
        None,
        "the lengths and the positions of an enumeration do not match",
    )
}

fn has_empty_factor(lengths: &[usize], context: &mut Context) -> Result<bool> {
    let mut index = 0;
    loop {
        context.charge(1)?;
        if index == lengths.len() {
            return Ok(false);
        }
        if lengths[index] == 0 {
            return Ok(true);
        }
        index += 1;
    }
}

/// The whole bytes of a natural number.
pub(super) fn count_bytes(count: &Integer) -> u64 {
    count.bits().div_ceil(8)
}

fn admit_count(count: &Integer, context: &Context) -> Result<()> {
    context.check(LimitField::StorageBytes, count_bytes(count))
}

fn multiply_count(count: &Integer, factor: usize, context: &mut Context) -> Result<Integer> {
    let product = count.mul_scratch(&Integer::from(factor as u64), context)?;
    admit_count(&product, context)?;
    Ok(product)
}

fn divide_count(count: &Integer, divisor: usize, context: &mut Context) -> Result<Integer> {
    let (quotient, _) = count.div_rem_scratch(&Integer::from(divisor as u64), context)?;
    Ok(quotient)
}

fn product_count(lengths: &[usize], context: &mut Context) -> Result<Integer> {
    // All factors are read before the count grows: a zero after many large
    // factors still makes the count zero.
    if has_empty_factor(lengths, context)? {
        return Ok(Integer::from(0_u64));
    }
    let mut result = Integer::from(1_u64);
    admit_count(&result, context)?;
    let mut index = 0;
    loop {
        context.charge(1)?;
        if index == lengths.len() {
            return Ok(result);
        }
        result = multiply_count(&result, lengths[index], context)?;
        index += 1;
    }
}

fn arrangement_count(n: usize, k: usize, context: &mut Context) -> Result<Integer> {
    let mut result = Integer::from(1_u64);
    admit_count(&result, context)?;
    let mut index = 0;
    loop {
        context.charge(1)?;
        if index == k {
            return Ok(result);
        }
        result = multiply_count(&result, n - index, context)?;
        index += 1;
    }
}

fn gcd(mut a: usize, mut b: usize, context: &mut Context) -> Result<usize> {
    loop {
        context.charge(1)?;
        if b == 0 {
            return Ok(a);
        }
        let remainder = a % b;
        a = b;
        b = remainder;
    }
}

fn combination_count(n: usize, k: usize, context: &mut Context) -> Result<Integer> {
    let k = if k > n - k { n - k } else { k };
    let mut result = Integer::from(1_u64);
    admit_count(&result, context)?;
    let mut index = 0;
    loop {
        context.charge(1)?;
        if index == k {
            return Ok(result);
        }
        let numerator = n - index;
        let denominator = index + 1;
        let common = gcd(numerator, denominator, context)?;
        // Without the common factors, the denominator divides the binomial
        // before it. Dividing first, the product is the next binomial and no
        // number larger than that is ever formed.
        result = divide_count(&result, denominator / common, context)?;
        result = multiply_count(&result, numerator / common, context)?;
        index += 1;
    }
}

/// The logical bytes of `width` positions or lengths, eight for each.
pub(super) fn position_bytes(width: usize, context: &Context) -> Result<u64> {
    match (width as u64).checked_mul(8) {
        Some(bytes) => Ok(bytes),
        None => {
            // The check of an amount beyond u64::MAX fails under every limit.
            context.check_bound_at(LimitField::StorageBytes, None, None)?;
            Ok(u64::MAX)
        }
    }
}

fn charge_position_copy(width: usize, context: &mut Context) -> Result<()> {
    let bytes = position_bytes(width, context)?;
    context.charge((width as u64).saturating_add(bytes))
}

/// An empty vector with room for `width` positions, whose copy is charged and
/// whose bytes are checked before it is allocated.
fn reserved_positions(width: usize, context: &mut Context) -> Result<Vec<usize>> {
    charge_position_copy(width, context)?;
    let cost = Storage::new(1, position_bytes(width, context)?);
    context.check_storage(cost, LimitScope::Temporary)?;
    let mut positions = Vec::new();
    if positions.try_reserve_exact(width).is_err() {
        // More than the machine can hold fails under every limit.
        context.check_bound_at(LimitField::StorageBytes, None, None)?;
    }
    Ok(positions)
}

fn copied_positions(positions: &[usize], context: &mut Context) -> Result<Vec<usize>> {
    let mut copy = reserved_positions(positions.len(), context)?;
    copy.extend_from_slice(positions);
    Ok(copy)
}

fn prefix_contains(prefix: &[usize], position: usize, context: &mut Context) -> Result<bool> {
    let mut index = 0;
    loop {
        context.charge(1)?;
        if index == prefix.len() {
            return Ok(false);
        }
        if prefix[index] == position {
            return Ok(true);
        }
        index += 1;
    }
}

fn validate_positions(
    kind: EnumerationKind,
    lengths: &[usize],
    positions: &[usize],
    context: &mut Context,
) -> Result<()> {
    let mut index = 0;
    loop {
        context.charge(1)?;
        if index == positions.len() {
            return Ok(());
        }
        let n = match kind {
            EnumerationKind::Product => lengths[index],
            EnumerationKind::Permutation | EnumerationKind::Combination => lengths[0],
        };
        if positions[index] >= n {
            return Err(invalid_positions());
        }
        match kind {
            EnumerationKind::Permutation => {
                if prefix_contains(&positions[..index], positions[index], context)? {
                    return Err(invalid_positions());
                }
            }
            EnumerationKind::Combination => {
                if index != 0 && positions[index - 1] >= positions[index] {
                    return Err(invalid_positions());
                }
            }
            EnumerationKind::Product => {}
        }
        index += 1;
    }
}

fn next_product(lengths: &[usize], positions: &mut [usize], context: &mut Context) -> Result<bool> {
    let mut index = positions.len();
    loop {
        context.charge(1)?;
        if index == 0 {
            return Ok(false);
        }
        index -= 1;
        // A position is below its length, so the sum never overflows.
        let next = positions[index] + 1;
        if next < lengths[index] {
            positions[index] = next;
            return Ok(true);
        }
        positions[index] = 0;
    }
}

fn next_unused(
    mut candidate: usize,
    n: usize,
    prefix: &[usize],
    context: &mut Context,
) -> Result<Option<usize>> {
    loop {
        context.charge(1)?;
        if candidate == n {
            return Ok(None);
        }
        if !prefix_contains(prefix, candidate, context)? {
            return Ok(Some(candidate));
        }
        candidate += 1;
    }
}

fn fill_arrangement(
    n: usize,
    mut index: usize,
    positions: &mut [usize],
    context: &mut Context,
) -> Result<()> {
    loop {
        context.charge(1)?;
        if index == positions.len() {
            return Ok(());
        }
        positions[index] = match next_unused(0, n, &positions[..index], context)? {
            Some(position) => position,
            None => return Err(invalid_positions()),
        };
        index += 1;
    }
}

fn next_arrangement(n: usize, positions: &mut [usize], context: &mut Context) -> Result<bool> {
    let mut index = positions.len();
    loop {
        context.charge(1)?;
        if index == 0 {
            return Ok(false);
        }
        index -= 1;
        let candidate = positions[index] + 1;
        if let Some(next) = next_unused(candidate, n, &positions[..index], context)? {
            positions[index] = next;
            fill_arrangement(n, index + 1, positions, context)?;
            return Ok(true);
        }
    }
}

fn fill_combination(
    mut index: usize,
    positions: &mut [usize],
    context: &mut Context,
) -> Result<()> {
    loop {
        context.charge(1)?;
        if index == positions.len() {
            return Ok(());
        }
        positions[index] = positions[index - 1] + 1;
        index += 1;
    }
}

fn next_combination(n: usize, positions: &mut [usize], context: &mut Context) -> Result<bool> {
    let mut index = positions.len();
    loop {
        context.charge(1)?;
        if index == 0 {
            return Ok(false);
        }
        index -= 1;
        if positions[index] < n - positions.len() + index {
            positions[index] += 1;
            fill_combination(index + 1, positions, context)?;
            return Ok(true);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{EnumerationKind, advance, count, first};
    use crate::context::CancelFlag;
    use crate::number::Integer;
    use crate::{
        Context, Error, ErrorKind, FaultKind, LimitField, LimitId, LimitScope, Limits, Result,
    };

    fn context() -> Context {
        Context::new(Limits::new(), CancelFlag::new())
    }

    fn natural(n: u64) -> Integer {
        Integer::from(n)
    }

    /// The field of `Limits` that `error` names.
    fn limit_of(error: &Error) -> LimitField {
        match error.exceeded().expect("a limit error").id() {
            LimitId::Field(field) => *field,
            other => panic!("{other:?}"),
        }
    }

    fn tuples(kind: EnumerationKind, lengths: &[usize], k: usize) -> Vec<Vec<usize>> {
        let mut context = context();
        let Some(mut positions) = first(kind, lengths, k, &mut context).unwrap() else {
            return Vec::new();
        };
        let mut result = Vec::new();
        loop {
            result.push(positions.clone());
            if !advance(kind, lengths, k, &mut positions, &mut context).unwrap() {
                return result;
            }
        }
    }

    #[test]
    fn fixed_cartesian_and_three_position_oracles() {
        use EnumerationKind::{Combination, Permutation, Product};
        assert_eq!(
            tuples(Product, &[2, 2], 0),
            vec![vec![0, 0], vec![0, 1], vec![1, 0], vec![1, 1]]
        );
        assert_eq!(
            tuples(Combination, &[3], 2),
            vec![vec![0, 1], vec![0, 2], vec![1, 2]]
        );
        assert_eq!(
            tuples(Permutation, &[3], 2),
            vec![
                vec![0, 1],
                vec![0, 2],
                vec![1, 0],
                vec![1, 2],
                vec![2, 0],
                vec![2, 1]
            ]
        );
        assert_eq!(
            tuples(Permutation, &[3], 3),
            vec![
                vec![0, 1, 2],
                vec![0, 2, 1],
                vec![1, 0, 2],
                vec![1, 2, 0],
                vec![2, 0, 1],
                vec![2, 1, 0],
            ]
        );
        assert_eq!(
            count(Product, &[2, 2], 0, &mut context()).unwrap(),
            natural(4)
        );
        assert_eq!(
            count(Combination, &[3], 2, &mut context()).unwrap(),
            natural(3)
        );
        assert_eq!(
            count(Permutation, &[3], 2, &mut context()).unwrap(),
            natural(6)
        );
    }

    #[test]
    fn counts_are_the_numbers_of_the_enumerated_positions() {
        use EnumerationKind::{Combination, Permutation, Product};
        for n in 0..=5 {
            for k in 0..=n + 1 {
                for (kind, lengths) in [
                    (Permutation, vec![n]),
                    (Combination, vec![n]),
                    (Product, vec![n; k.min(3)]),
                ] {
                    let listed = tuples(kind, &lengths, k);
                    assert!(listed.is_sorted_by(|a, b| a < b), "{kind:?}, {n}, {k}");
                    let count = count(kind, &lengths, k, &mut context()).unwrap();
                    assert_eq!(count, natural(listed.len() as u64), "{kind:?}, {n}, {k}");
                }
            }
        }
    }

    #[test]
    fn equal_values_at_different_positions_are_distinct_choices() {
        let values = [7, 7, 9];
        let positions = tuples(EnumerationKind::Permutation, &[3], 2);
        let mut actual = Vec::new();
        for tuple in positions {
            actual.push([values[tuple[0]], values[tuple[1]]]);
        }
        assert_eq!(actual, vec![[7, 7], [7, 9], [7, 7], [7, 9], [9, 7], [9, 7]]);
        let positions = tuples(EnumerationKind::Combination, &[3], 2);
        let mut actual = Vec::new();
        for tuple in positions {
            actual.push([values[tuple[0]], values[tuple[1]]]);
        }
        assert_eq!(actual, vec![[7, 7], [7, 9], [7, 9]]);
    }

    #[test]
    fn zero_empty_and_impossible_choices_do_not_allocate_k() {
        use EnumerationKind::{Combination, Permutation, Product};
        assert_eq!(tuples(Product, &[], usize::MAX), vec![Vec::<usize>::new()]);
        assert!(tuples(Product, &[3, 0, 4], 2).is_empty());
        for kind in [Permutation, Combination] {
            assert_eq!(tuples(kind, &[0], 0), vec![Vec::<usize>::new()]);
            assert!(
                first(kind, &[0], usize::MAX, &mut context())
                    .unwrap()
                    .is_none()
            );
            assert_eq!(
                count(kind, &[0], usize::MAX, &mut context()).unwrap(),
                natural(0)
            );
            assert!(!advance(kind, &[0], usize::MAX, &mut [], &mut context()).unwrap());
        }
        assert_eq!(count(Product, &[], 0, &mut context()).unwrap(), natural(1));
        let mut context = Context::new(Limits::new().with_max_storage_bytes(0), CancelFlag::new());
        assert_eq!(
            count(Product, &[usize::MAX, usize::MAX, 0], 0, &mut context).unwrap(),
            natural(0)
        );
    }

    #[test]
    fn cardinality_is_exact_metadata_beyond_usize_and_number_bits() {
        let limits = Limits::new().with_max_integer_bits(1);
        let mut context = Context::new(limits, CancelFlag::new());
        // 112186277816662845432 is 6 * 2^64 + 1505813374405535736.
        let expected = natural(6).shl_bits(64);
        let expected = expected
            .add_scratch(&natural(1_505_813_374_405_535_736), &mut context)
            .unwrap();
        assert_eq!(expected.to_string(), "112186277816662845432");
        assert_eq!(
            count(EnumerationKind::Combination, &[70], 35, &mut context).unwrap(),
            expected
        );
        assert_eq!(
            count(EnumerationKind::Product, &[2; 128], 0, &mut context).unwrap(),
            natural(1).shl_bits(128)
        );
        let limits = Limits::new()
            .with_max_storage_bytes(9)
            .with_max_integer_bits(0);
        let mut context = Context::new(limits, CancelFlag::new());
        assert_eq!(
            count(EnumerationKind::Combination, &[70], 35, &mut context).unwrap(),
            expected
        );
        let mut context = Context::new(limits.with_max_storage_bytes(8), CancelFlag::new());
        let error = count(EnumerationKind::Combination, &[70], 35, &mut context).unwrap_err();
        assert_eq!(limit_of(&error), LimitField::StorageBytes);
    }

    #[test]
    fn word_boundaries_have_no_wrapping_counter_or_sentinel() {
        use EnumerationKind::{Combination, Permutation, Product};
        let n = usize::MAX;
        let mut context = context();
        let mut product = [n - 2];
        assert!(advance(Product, &[n], 0, &mut product, &mut context).unwrap());
        assert_eq!(product, [n - 1]);
        assert!(!advance(Product, &[n], 0, &mut product, &mut context).unwrap());
        assert_eq!(product, [n - 1]);
        let mut permutation = [n - 2, n - 1];
        assert!(advance(Permutation, &[n], 2, &mut permutation, &mut context).unwrap());
        assert_eq!(permutation, [n - 1, 0]);
        let mut combination = [n - 3, n - 1];
        assert!(advance(Combination, &[n], 2, &mut combination, &mut context).unwrap());
        assert_eq!(combination, [n - 2, n - 1]);
        assert!(!advance(Combination, &[n], 2, &mut combination, &mut context).unwrap());
        for kind in [Permutation, Combination] {
            assert_eq!(
                count(kind, &[n], 1, &mut context).unwrap(),
                natural(n as u64)
            );
        }
    }

    #[test]
    fn positions_beyond_the_machine_exceed_every_storage_limit() {
        let limits = Limits::new()
            .with_max_work(u64::MAX)
            .with_max_nodes(u64::MAX)
            .with_max_storage_bytes(u64::MAX);
        // The bytes of the first width overflow a word, and those of the
        // second fit in a word but in no allocation.
        for width in [usize::MAX, usize::MAX / 9] {
            let mut context = Context::new(limits, CancelFlag::new());
            let error = first(
                EnumerationKind::Combination,
                &[usize::MAX],
                width,
                &mut context,
            )
            .unwrap_err();
            assert_eq!(limit_of(&error), LimitField::StorageBytes, "{width}");
        }
    }

    /// The copies of three positions take 24 bytes, and with one byte less
    /// neither function makes one.
    #[test]
    fn copies_of_positions_are_checked_against_the_storage_limit() {
        use EnumerationKind::{Combination, Permutation, Product};
        let limited = |bytes| {
            let limits = Limits::new().with_max_storage_bytes(bytes);
            Context::new(limits, CancelFlag::new())
        };
        let refused = |error: Error| {
            assert_eq!(limit_of(&error), LimitField::StorageBytes);
            let exceeded = error.exceeded().expect("a limit error");
            assert_eq!(exceeded.scope(), Some(LimitScope::Temporary));
        };
        for (kind, lengths, start, next) in [
            (Product, &[2, 2, 2][..], [0, 0, 0], [0, 0, 1]),
            (Permutation, &[4], [0, 1, 2], [0, 1, 3]),
            (Combination, &[4], [0, 1, 2], [0, 1, 3]),
        ] {
            let mut positions = first(kind, lengths, 3, &mut limited(24)).unwrap().unwrap();
            assert_eq!(positions, start);
            refused(first(kind, lengths, 3, &mut limited(23)).unwrap_err());
            refused(advance(kind, lengths, 3, &mut positions, &mut limited(23)).unwrap_err());
            assert_eq!(positions, start);
            assert!(advance(kind, lengths, 3, &mut positions, &mut limited(24)).unwrap());
            assert_eq!(positions, next);
        }
    }

    /// Runs `run` with every amount of work up to `work`, which is the one
    /// that it needs, after 17 units of earlier work. `run` gives what it
    /// computed and the positions as it leaves them, which a failure must
    /// leave at `initial`.
    fn budget_prefixes<T: std::fmt::Debug + PartialEq>(
        initial: &[usize],
        work: u64,
        run: impl Fn(&mut [usize], &mut Context) -> Result<T>,
    ) {
        let mut baseline = context();
        let mut positions = initial.to_vec();
        let expected = run(&mut positions, &mut baseline).unwrap();
        assert_eq!(baseline.work_used(), work);
        for budget in 0..=work {
            let limits = Limits::new().with_max_work(17 + budget);
            let mut context = Context::new(limits, CancelFlag::new());
            context.charge(17).unwrap();
            let mut state = initial.to_vec();
            let result = run(&mut state, &mut context);
            if budget == work {
                assert_eq!(result.unwrap(), expected);
                assert_eq!(state, positions);
                assert_eq!(context.work_used(), 17 + work);
            } else {
                assert_eq!(limit_of(&result.unwrap_err()), LimitField::Work);
                assert_eq!(state, initial);
                assert!((17..=17 + budget).contains(&context.work_used()));
            }
        }
    }

    /// The amounts of work are worked out by hand: one unit for the call, one
    /// for every step of a loop and one for its end, one for a product or a
    /// quotient of a count of one word, and nine for every position of a copy.
    #[test]
    fn every_budget_prefix_preserves_errors_work_and_borrowed_positions() {
        use EnumerationKind::{Combination, Permutation, Product};
        let counted = |kind, lengths: &[usize], k, work| {
            budget_prefixes(&[], work, |_, context| count(kind, lengths, k, context));
        };
        // The call, the search for an empty factor, the loop, the products.
        counted(Product, &[2, 3, 2], 0, 1 + 4 + 4 + 3);
        counted(Product, &[], 0, 1 + 1 + 1);
        // The call, the loop and the products.
        counted(Permutation, &[5], 3, 1 + 4 + 3);
        // The call, the loop, and twice the two steps of the greatest common
        // divisor, a quotient and a product.
        counted(Combination, &[5], 2, 1 + 3 + 2 * (2 + 1 + 1));
        let started = |kind, lengths: &[usize], k, work| {
            budget_prefixes(&[], work, |_, context| first(kind, lengths, k, context));
        };
        // The call, the search for an empty factor, the copy and the loop.
        started(Product, &[2, 3], 0, 1 + 3 + 18 + 3);
        started(Product, &[], 0, 1 + 1 + 1);
        started(Permutation, &[4], 3, 1 + 27 + 4);
        started(Combination, &[4], 3, 1 + 27 + 4);
        let advanced = |kind, lengths: &[usize], initial: &[usize], work| {
            budget_prefixes(initial, work, |positions, context| {
                advance(kind, lengths, initial.len(), positions, context)
            });
        };
        // The call, the search for an empty factor, the check of the
        // positions, their copy, the successor and the copy back, which an
        // enumeration at its end does not make.
        advanced(Product, &[2, 3], &[0, 2], 1 + 3 + 3 + 18 + 2 + 18);
        advanced(Product, &[2, 3], &[1, 2], 1 + 3 + 3 + 18 + 3);
        // The check compares each position with those before it. For the last
        // position the successor tries 3 and the end, for the middle one the
        // end and for the first one 1; it fills the others, the middle one at
        // the candidate 0 and the last one after 0 and 1 at 2, and ends.
        let check = 4 + (1 + 2 + 3);
        let search = (1 + 3 + 1) + (1 + 1) + (1 + 2);
        let fill = (1 + 3) + (1 + 3 + 2 + 4) + 1;
        let work = 1 + check + 27 + (search + fill) + 27;
        advanced(Permutation, &[4], &[0, 3, 2], work);
        let search = (1 + 2 + 1) + (1 + 1) + 1;
        advanced(Permutation, &[3], &[2, 1], 1 + (3 + 1 + 2) + 18 + search);
        // The successor moves the first position and fills the others.
        advanced(Combination, &[5], &[0, 3, 4], 1 + 4 + 27 + (3 + 3) + 27);
        advanced(Combination, &[4], &[2, 3], 1 + 3 + 18 + 3);
    }

    #[test]
    fn malformed_enumeration_states_are_refused() {
        use EnumerationKind::{Combination, Permutation, Product};
        // Each state breaks one rule: the number of positions, the number of
        // sources, the bound of a position, that positions are distinct, and
        // that they increase.
        for (kind, lengths, k, positions) in [
            (Product, &[2, 2][..], 0, &[0][..]),
            (Permutation, &[3], 2, &[0, 1, 2]),
            (Permutation, &[3, 3], 2, &[0, 1]),
            (Combination, &[], 0, &[]),
            (Product, &[2, 3], 0, &[0, 3]),
            (Combination, &[3], 2, &[1, 3]),
            (Permutation, &[3], 2, &[1, 1]),
            (Combination, &[3], 2, &[1, 1]),
            (Combination, &[3], 2, &[2, 1]),
        ] {
            let mut state = positions.to_vec();
            let error = advance(kind, lengths, k, &mut state, &mut context()).unwrap_err();
            assert_eq!(
                error.kind(),
                ErrorKind::Fault(FaultKind::DimensionMismatch),
                "{kind:?} of {lengths:?} at {positions:?}"
            );
            assert_eq!(state, positions);
        }
    }

    #[test]
    fn malformed_positions_and_cancelled_requests_do_not_mutate_state() {
        let mut positions = [0, 0];
        assert_eq!(
            advance(
                EnumerationKind::Permutation,
                &[3],
                2,
                &mut positions,
                &mut context()
            )
            .unwrap_err()
            .kind(),
            ErrorKind::Fault(FaultKind::DimensionMismatch),
        );
        assert_eq!(positions, [0, 0]);
        let cancel = CancelFlag::new();
        cancel.cancel();
        let mut context = Context::new(Limits::new(), cancel);
        assert_eq!(
            count(EnumerationKind::Product, &[2, 2], 0, &mut context)
                .unwrap_err()
                .kind(),
            ErrorKind::Cancelled
        );
        assert_eq!(
            first(EnumerationKind::Combination, &[3], 2, &mut context)
                .unwrap_err()
                .kind(),
            ErrorKind::Cancelled
        );
        let mut positions = [0, 1];
        assert_eq!(
            advance(
                EnumerationKind::Permutation,
                &[3],
                2,
                &mut positions,
                &mut context
            )
            .unwrap_err()
            .kind(),
            ErrorKind::Cancelled
        );
        assert_eq!(positions, [0, 1]);
        assert_eq!(context.work_used(), 0);
    }
}
