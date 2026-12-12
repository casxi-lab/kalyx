//! Roots: the principal roots of rationals, which the call constructor
//! normalizes, and the roots of a literal degree, whose powers the products
//! and the powers of the term core reduce.
//!
//! The principal root $q^{1/n}$ of a rational $q$ of the degree $n$ has the
//! call `sqrt(q)` or `rootn(q, n)` as its canonical form, normalized without
//! arithmetic on algebraic numbers:
//!
//! 1. $n = 1$ gives $q$;
//! 2. $q = 0$ gives 0;
//! 3. for $q \gt 0$, the distinct prime factors $p$ of $n$ are found in
//!    ascending order by trial division, and each $p$ below the bit length of
//!    $q$ is taken as long as $q$ is the $p$-th power of a rational, replacing
//!    $q$ and $n$ by $q^{1/p}$ and $n / p$; composite divisors are never
//!    tested;
//! 4. for $q \lt 0$ and $n = 2$, $\sqrt{q} = i \sqrt{-q}$, with $\sqrt{-q}$
//!    normalized by step 3, so $\sqrt{-4} = 2i$;
//! 5. for $q = -4t^4$ with a rational $t \gt 0$ and $n = 4$, the root is
//!    $t + t i$;
//! 6. any other root stays a call, written `sqrt(q)` for the degree 2.
//!
//! The values $c i$ and $i \sqrt{-q}$ of step 4 and $t i$ of step 5 are
//! built by the product constructor, and $t + t i$ by the sum constructor,
//! so they are checked and charged as those constructors check and charge
//! the same terms; $i$ alone is the constant.
//!
//! A rational is a $d$-th power when its numerator and its denominator are:
//! the integer $d$-th root is the largest $r$ with $r^d \le a$. Of its
//! $m + 1$ bits, the highest is set and the next
//! $\min(\lceil \log_2 d \rceil, m)$ are chosen from the highest down; from
//! the largest number with those bits, which exceeds $r$ by less than
//! $r / d$, Newton's method descends to $r$. Both compare $x^d$ with $a$
//! through $\lfloor a / x^{d-1} \rfloor$, computed by $d - 1$ divisions
//! rounded down, so no number larger than $a$ is formed. A $d$-th power
//! other than 1 has at least $d + 1$ bits, so trial division stops once no
//! unfactored part of $n$ remains or the trial divisor reaches the bit length
//! of $q$, whichever comes first. Each trial step charges one unit, each
//! division that strips a prime factor from the unfactored degree charges one
//! unit, and each prime-power test charges one unit, besides the operations of
//! the exact numbers.
//!
//! A root of a literal degree $n$ is `sqrt(u)`, of the degree 2, or
//! `rootn(u, n)` whose degree is an integer $n \ge 2$, a registered call;
//! for $k \ge n$ its power reduces,
//! $(\sqrt[n]{u})^k = u^{\lfloor k/n \rfloor} (\sqrt[n]{u})^{k \bmod n}$, by
//! the identity `root_pow` of the registry, as the products state.

use crate::number::{ExactQuotient, Integer, Rational};
use crate::registry::{self, FunctionId, FunctionIdentityId};
use crate::{Context, Result};

use super::call;
use super::exponent;
use super::node::{self, NamedConstant, TermShape, is_one, rational_bits};
use super::product;
use super::sum;
use super::{CallClass, Term};

/// The principal root of the rational `value`, the number `operand`, of
/// the literal degree `degree`, normalized by the steps of the module; `None`
/// when the root stays the call of the operand as it is. The call
/// constructor applies $\mathrm{rootn}(u, 1) = u$ and the point values at 0
/// before this step, so its first two steps are not reached from there;
/// they keep the steps whole.
pub(super) fn principal_root(
    value: &Rational,
    operand: &Term,
    degree: i64,
    context: &mut Context,
) -> Result<Option<Term>> {
    if degree == 1 || value.is_zero() {
        return Ok(Some(operand.clone()));
    }
    if value.is_positive() {
        let (root, reduced) = positive_root(value, degree, context)?;
        if reduced == degree {
            return Ok(None);
        }
        return Ok(Some(root_term(root, reduced, context)?));
    }
    if degree == 2 {
        let magnitude = value.negate(context)?;
        let (root, reduced) = positive_root(&magnitude, 2, context)?;
        return Ok(Some(imaginary_root(root, reduced, context)?));
    }
    if degree == 4 {
        return quartic_root(value, context);
    }
    Ok(None)
}

/// $i \sqrt{-q}$ from the normalized $\sqrt{-q}$, `root` of the degree
/// `reduced`: the constant $i$ for the number 1, and otherwise the product
/// $c i$ for a number $c$, or of $i$ and the call, built by the product
/// constructor, which checks the exponent 1 of $i$ against `max_exponent`
/// as it does for every product.
fn imaginary_root(root: Rational, reduced: i64, context: &mut Context) -> Result<Term> {
    let i = node::make_constant(NamedConstant::ImaginaryUnit, context)?;
    if reduced == 1 {
        if is_one(&root) {
            return Ok(i);
        }
        return product::product(root, &[i], context);
    }
    let call = root_call(root, reduced, context)?;
    product::product(Rational::from(1), &[i, call], context)
}

/// Step 5: $t + t i$ when $q = -4 t^4$ for a rational $t \gt 0$, and `None`
/// otherwise; $t i$ is built by the product constructor and the sum by the
/// sum constructor.
fn quartic_root(value: &Rational, context: &mut Context) -> Result<Option<Term>> {
    let quarter = value.divide(&Rational::from(-4), context)?;
    match rational_root(&quarter, 4, context)? {
        Some(t) => {
            let i = node::make_constant(NamedConstant::ImaginaryUnit, context)?;
            let imaginary = product::product(t.clone(), &[i], context)?;
            let real = node::number(t, context)?;
            Ok(Some(sum::sum(&[real, imaginary], context)?))
        }
        None => Ok(None),
    }
}

/// The term of the positive root `root` of the degree `degree` after step
/// 3: the number for the degree 1, and the call otherwise.
fn root_term(root: Rational, degree: i64, context: &mut Context) -> Result<Term> {
    if degree == 1 {
        return node::number(root, context);
    }
    root_call(root, degree, context)
}

/// The call of the principal root of the rational `value` of the degree
/// `degree`: `sqrt(value)` for the degree 2, and `rootn(value, degree)`
/// otherwise.
fn root_call(value: Rational, degree: i64, context: &mut Context) -> Result<Term> {
    let operand = node::number(value, context)?;
    if degree == 2 {
        return call::call_node(FunctionId::Sqrt, &[operand], context);
    }
    let order = node::number(Rational::from(degree), context)?;
    call::call_node(FunctionId::Rootn, &[operand, order], context)
}

/// Step 3 for a positive rational `value` of the degree `degree`: the
/// rational and the degree at its end. The degree is 1 when the root is
/// rational; 1 is the $d$-th power of itself for every $d$.
fn positive_root(value: &Rational, degree: i64, context: &mut Context) -> Result<(Rational, i64)> {
    if is_one(value) {
        return Ok((value.clone(), 1));
    }
    reduce_root(value.clone(), degree, context)
}

/// Factors `degree` into distinct primes by trial division and reduces
/// `(value, degree)` by each prime factor `p` below the bit length of `value`
/// as long as `value` is a `p`-th power. Composite divisors are never tested
/// with `rational_root`.
fn reduce_root(value: Rational, degree: i64, context: &mut Context) -> Result<(Rational, i64)> {
    let mut value = value;
    let mut degree = degree;
    let mut remaining = degree;
    let mut divisor: i64 = 2;
    while remaining > 1 && exponent::magnitude(divisor) < rational_bits(&value) {
        context.charge(1)?;
        if divisor > remaining / divisor {
            let prime = remaining;
            remaining = 1;
            let (next_value, next_degree) = reduce_by_prime(value, degree, prime, context)?;
            value = next_value;
            degree = next_degree;
        } else if remaining % divisor == 0 {
            remaining = strip_factor(remaining, divisor, context)?;
            let (next_value, next_degree) = reduce_by_prime(value, degree, divisor, context)?;
            value = next_value;
            degree = next_degree;
            divisor += 1;
        } else {
            divisor += 1;
        }
    }
    Ok((value, degree))
}

/// Divides every factor of `divisor` out of `remaining`, charging one unit per
/// division.
fn strip_factor(mut remaining: i64, divisor: i64, context: &mut Context) -> Result<i64> {
    while remaining % divisor == 0 {
        context.charge(1)?;
        remaining /= divisor;
    }
    Ok(remaining)
}

/// Repeatedly replaces `(value, degree)` by `(value^(1/prime), degree / prime)`
/// while `prime` divides `degree`, `prime` is below the bit length of `value`,
/// and `value` is an exact `prime`-th power of a rational.
fn reduce_by_prime(
    mut value: Rational,
    mut degree: i64,
    prime: i64,
    context: &mut Context,
) -> Result<(Rational, i64)> {
    let mut more = true;
    while more && degree % prime == 0 && exponent::magnitude(prime) < rational_bits(&value) {
        context.charge(1)?;
        match rational_root(&value, prime, context)? {
            Some(root) => {
                value = root;
                degree /= prime;
            }
            None => more = false,
        }
    }
    Ok((value, degree))
}

/// The $d$-th root of the positive rational `value` when its numerator and
/// its denominator are $d$-th powers, for `degree` $= d \ge 2$.
fn rational_root(value: &Rational, degree: i64, context: &mut Context) -> Result<Option<Rational>> {
    let numerator = match exact_root(value.numerator(), degree, context)? {
        Some(root) => root,
        None => return Ok(None),
    };
    let denominator = match exact_root(value.denominator(), degree, context)? {
        Some(root) => root,
        None => return Ok(None),
    };
    Ok(Some(Rational::new(numerator, denominator, context)?))
}

/// The integer $r$ with $r^d = a$ for the positive integer `value` $= a$
/// and `degree` $= d \ge 2$, when there is one: 1 for $a = 1$; none when
/// $a$ has at most $d$ bits, since $2^d \le r^d$ for $r \ge 2$; and
/// otherwise the integer root, when its power is $a$.
fn exact_root(value: &Integer, degree: i64, context: &mut Context) -> Result<Option<Integer>> {
    if value.bits() == 1 && value.is_positive() {
        return Ok(Some(value.clone()));
    }
    if exponent::magnitude(degree) >= value.bits() {
        return Ok(None);
    }
    let root = integer_root(value, degree, context)?;
    if divides_into_one(value, &root, degree, context)? {
        Ok(Some(root))
    } else {
        Ok(None)
    }
}

/// The largest $r$ with $r^d \le a$ for `value` $= a$ and `degree`
/// $= d \ge 2$, with $a$ of $\lvert a \rvert \gt d$ bits. The root has
/// exactly $m + 1$ bits, $m = \lfloor (\lvert a \rvert - 1) / d \rfloor \ge 1$,
/// since $2^{m d} \le 2^{\lvert a \rvert - 1} \le a \lt 2^{(m + 1) d}$. Its
/// highest bit is set, and the next $s = \min(\lceil \log_2 d \rceil, m)$
/// bits are chosen from the highest down, which leaves $r$ in
/// $[p, p + 2^{m - s} - 1]$ for the prefix $p$ they give. With no bit left,
/// $r = p$; otherwise Newton's method descends from the upper end, which
/// exceeds $r$ by less than $2^{m - s} \le r / d$, past the slow first steps
/// that it takes from far above when $d$ is large.
fn integer_root(value: &Integer, degree: i64, context: &mut Context) -> Result<Integer> {
    let top = value.bits().saturating_sub(1) / exponent::magnitude(degree);
    let wanted = Integer::from(degree - 1).bits();
    let searched = if wanted < top { wanted } else { top };
    let highest = power_of_two(top, context)?;
    let (prefix, unit) = high_bits(value, degree, highest, searched, context)?;
    if searched == top {
        return Ok(prefix);
    }
    let below = unit.subtract(&Integer::from(1_i64), context)?;
    let start = prefix.add(&below, context)?;
    descend(value, degree, start, context)
}

/// The prefix of the integer root of `value` $= a$ of the degree `degree`
/// $= d$ from its highest bit, `highest` $= 2^m$, and the next `searched`
/// $= s$ bits, chosen from the highest down, with the unit $2^{m - s}$ of the
/// last: a bit is kept when the prefix $x$ with it has $x^d \le a$, that is,
/// $\lfloor a / x^{d-1} \rfloor \ge x$. One unit for each bit; the sums and
/// the halvings are bounded by $m + 2$ bits, at most the bits of $a$.
fn high_bits(
    value: &Integer,
    degree: i64,
    highest: Integer,
    searched: u64,
    context: &mut Context,
) -> Result<(Integer, Integer)> {
    let two = Integer::from(2_i64);
    let mut prefix = highest.clone();
    let mut unit = highest;
    let mut left = searched;
    while left > 0 {
        context.charge(1)?;
        unit = unit
            .divide_with_remainder(&two, context)?
            .quotient()
            .clone();
        let candidate = prefix.add(&unit, context)?;
        if power_quotient(value, &candidate, degree - 1, context)? >= candidate {
            prefix = candidate;
        }
        left -= 1;
    }
    Ok((prefix, unit))
}

/// $2^k$ for `exponent` $= k$, by $k$ doublings, each charged as
/// `Integer::add`.
fn power_of_two(exponent: u64, context: &mut Context) -> Result<Integer> {
    let mut value = Integer::from(1_i64);
    let mut count = 0;
    while count < exponent {
        value = value.add(&value, context)?;
        count += 1;
    }
    Ok(value)
}

/// Newton's method for the integer root of `value` $= a$ of the degree
/// `degree` $= d$ from `start` $= x_0$, at least the root $r$: with
/// $t = \lfloor a / x^{d-1} \rfloor$, the step is
/// $x' = \lfloor ((d - 1) x + t) / d \rfloor$, which is at least $r$ and,
/// for $x \gt r$, below $x$, so $x$ decreases to $r$, the first $x$ with
/// $t \ge x$. One unit for each step.
fn descend(value: &Integer, degree: i64, start: Integer, context: &mut Context) -> Result<Integer> {
    let divisor = Integer::from(degree);
    let mut root = start;
    let mut settled = false;
    while !settled {
        context.charge(1)?;
        let quotient = power_quotient(value, &root, degree - 1, context)?;
        if quotient >= root {
            settled = true;
        } else {
            root = newton_step(&root, &quotient, &divisor, context)?;
        }
    }
    Ok(root)
}

/// The step $x' = x + \lfloor (t - x) / d \rfloor$ from `root` $= x$,
/// `quotient` $= t \lt x$ and `divisor` $= d$, which is
/// $\lfloor ((d - 1) x + t) / d \rfloor$: a difference, a division
/// rounded down and a sum, none of them beyond the bits of $x$ and $d$ and
/// one more.
fn newton_step(
    root: &Integer,
    quotient: &Integer,
    divisor: &Integer,
    context: &mut Context,
) -> Result<Integer> {
    let gap = quotient.subtract(root, context)?;
    let step = gap.divide_with_remainder(divisor, context)?;
    root.add(step.quotient(), context)
}

/// $\lfloor a / b^k \rfloor$ for `bound` $= a \ge 0$, `base` $= b \ge 2$
/// and `count` $= k$: $k$ divisions rounded down, which stop at the
/// quotient 0, so no number beyond $a$ is formed. Each division is charged
/// as `Integer::divide_with_remainder`.
fn power_quotient(
    bound: &Integer,
    base: &Integer,
    count: i64,
    context: &mut Context,
) -> Result<Integer> {
    let mut rest = bound.clone();
    let mut done: i64 = 0;
    while done < count && !rest.is_zero() {
        rest = rest
            .divide_with_remainder(base, context)?
            .quotient()
            .clone();
        done += 1;
    }
    Ok(rest)
}

/// Whether `value` $= r^d$ for `root` $= r \ge 2$ and `degree` $= d$: $d$
/// exact divisions by $r$ leave 1. Each division is charged as
/// `Integer::exact_quotient`, and the first that is not exact ends them.
fn divides_into_one(
    value: &Integer,
    root: &Integer,
    degree: i64,
    context: &mut Context,
) -> Result<bool> {
    let mut rest = value.clone();
    let mut count: i64 = 0;
    let mut exact = true;
    while exact && count < degree {
        match rest.exact_quotient(root, context)? {
            ExactQuotient::Quotient(quotient) => rest = quotient,
            ExactQuotient::NotDivisible => exact = false,
        }
        count += 1;
    }
    Ok(exact && rest.bits() == 1 && rest.is_positive())
}

/// The literal degree $n$ of `base` when it is a root whose powers reduce:
/// a registered call of `sqrt`, of the degree 2, or of `rootn` whose degree
/// is a number that is an integer $n \ge 2$, when the entry `root_pow` of
/// the identity list applies to it. `None` for any other term; a degree
/// beyond the width of `i64` exceeds every exponent, so its powers never
/// reduce.
pub(super) fn root_degree(base: &Term) -> Option<i64> {
    let head = match &base.0.shape {
        TermShape::Call(head) => head,
        TermShape::Number(_)
        | TermShape::Constant(_)
        | TermShape::Symbol(_)
        | TermShape::Power(_)
        | TermShape::Product(_)
        | TermShape::Sum(_, _)
        | TermShape::Condition(_) => return None,
    };
    if !matches!(head.class, CallClass::Registered) {
        return None;
    }
    let id = registry::lookup(head.name.as_bytes())?;
    if !call::applies(FunctionIdentityId::RootPow, id) {
        return None;
    }
    let record = registry::record(id);
    if base.0.children.len() != record.arity {
        return None;
    }
    match call::degree_position(&record) {
        Some(position) => literal_root_degree(base.0.children.get(position)?),
        None => call::implicit_degree(id),
    }
}

/// The degree $n \ge 2$ that the number `degree` holds, when it is an
/// integer within the width of `i64`.
fn literal_root_degree(degree: &Term) -> Option<i64> {
    let value = match &degree.0.shape {
        TermShape::Number(value) => value,
        TermShape::Constant(_)
        | TermShape::Symbol(_)
        | TermShape::Call(_)
        | TermShape::Power(_)
        | TermShape::Product(_)
        | TermShape::Sum(_, _)
        | TermShape::Condition(_) => return None,
    };
    if !value.is_integer() || !value.is_positive() {
        return None;
    }
    let magnitude = value.numerator().magnitude_u64()?;
    if magnitude < 2 {
        return None;
    }
    if magnitude > exponent::EXPONENT_WIDTH {
        return None;
    }
    // At most i64::MAX, so the cast is exact.
    Some(magnitude as i64)
}

/// Whether the power `base^exponent` of a root reduces: `base` is a root of
/// a literal degree $n$ and $k \ge n$.
pub(super) fn reduces(base: &Term, exponent: i64) -> bool {
    match root_degree(base) {
        Some(degree) => exponent >= degree,
        None => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::context::CancelFlag;
    use crate::{ErrorKind, Limits};

    fn wide() -> Context {
        Context::new(Limits::new().with_max_work(u64::MAX), CancelFlag::new())
    }

    // The bits and Newton's method give the largest r with r^d <= a, checked
    // against the powers of every r on all radicands of more than d bits
    // below 2^14, and on the neighbours of large d-th powers, also of degrees
    // whose roots have fewer bits than the search chooses.
    #[test]
    fn integer_roots_are_the_largest_whose_power_fits() {
        let c = &mut wide();
        for degree in 2..=7_i64 {
            let mut root: u128 = 1;
            let mut a: u128 = 1 << degree;
            while a < 1 << 14 {
                while (root + 1).pow(degree as u32) <= a {
                    root += 1;
                }
                let value = Integer::from(a as i64);
                let found = integer_root(&value, degree, c).unwrap();
                assert_eq!(found, Integer::from(root as i64), "{a} of degree {degree}");
                a += 1;
            }
        }
        for degree in [2_i64, 3, 4, 5, 6, 7, 8, 9, 12, 16, 31, 61] {
            let exponents: &[i64] = if degree <= 9 {
                &[5, 40, 90]
            } else {
                &[2, 5, 40]
            };
            for &k in exponents {
                let three = Rational::from(3);
                let r = three.power(k, c).unwrap().numerator().clone();
                let power = Rational::from(r.clone()).power(degree, c).unwrap();
                let exact = power.numerator().clone();
                let one = Integer::from(1_i64);
                let below = exact.subtract(&one, c).unwrap();
                let above = exact.add(&one, c).unwrap();
                let smaller = r.subtract(&one, c).unwrap();
                assert_eq!(integer_root(&below, degree, c).unwrap(), smaller);
                assert_eq!(integer_root(&exact, degree, c).unwrap(), r);
                assert_eq!(integer_root(&above, degree, c).unwrap(), r);
            }
        }
    }

    // No operation of the root is bounded by more bits than the radicand has,
    // so the root of a radicand that `max_integer_bits` admits never fails on
    // that limit.
    #[test]
    fn integer_roots_stay_within_the_bits_of_the_radicand() {
        for degree in 2..=6_i64 {
            let mut a: i64 = 1 << degree;
            while a < 1 << 12 {
                let value = Integer::from(a);
                let limits = Limits::new().with_max_integer_bits(value.bits());
                let c = &mut Context::new(limits, CancelFlag::new());
                let result = integer_root(&value, degree, c);
                assert!(result.is_ok(), "{a} of degree {degree}");
                a += 1;
            }
        }
        let c = &mut Context::new(Limits::new().with_max_integer_bits(2), CancelFlag::new());
        let error = integer_root(&Integer::from(7_i64), 2, c).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::ResourceLimit);
    }

    // Prime-factor `reduce_root` agrees with the naive every-divisor search
    // across a dense grid of positive rationals and degrees (including
    // composite degrees and mixed perfect-power numerators/denominators).
    #[test]
    fn reduce_root_matches_divisor_search_on_small_grid() {
        let divisor_search =
            |mut value: Rational, mut degree: i64, c: &mut Context| -> (Rational, i64) {
                let mut d: i64 = 2;
                while d <= degree && exponent::magnitude(d) < rational_bits(&value) {
                    if degree % d == 0
                        && let Some(root) = rational_root(&value, d, c).unwrap()
                    {
                        value = root;
                        degree /= d;
                        continue;
                    }
                    d += 1;
                }
                (value, degree)
            };

        let c = &mut wide();
        for num in 1..=64_i64 {
            for den in 1..=16_i64 {
                if num == den {
                    continue;
                }
                let q = Rational::new(Integer::from(num), Integer::from(den), c).unwrap();
                for n in 2..=12_i64 {
                    let prime_res = reduce_root(q.clone(), n, c).unwrap();
                    let ref_res = divisor_search(q.clone(), n, c);
                    assert_eq!(prime_res, ref_res, "mismatch for q = {num}/{den}, n = {n}");
                }
            }
        }
    }
}
