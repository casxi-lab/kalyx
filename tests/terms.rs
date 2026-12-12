//! The term core: strict numeric evaluation, the canonical-form invariants
//! with one negative example each, sums scaled by numbers and taken by their
//! primitive parts, the witnesses of negative exponents, charging and the
//! limits of construction, deep terms on a small stack, byte-stable display,
//! the named constants $\pi$ and $i$, the calls of the registered functions
//! and the rules of the call constructor, two defects of the earlier
//! implementation that the term core does not have, and the resource
//! bounds, cancellation and rollback of the calls and the constants. The
//! rules are those of `docs/components/terms/contract.md`.

#![allow(
    clippy::expect_used,
    clippy::unwrap_used,
    reason = "the helpers of the tests unwrap their results, as the tests do"
)]

use std::cmp::Ordering;
use std::panic::catch_unwind;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering as AtomicOrdering};

use kalyx::context::{CancelFlag, CancelProbe, Clock, Storage, StorageCost};
use kalyx::number::{Integer, Rational};
use kalyx::syntax::parse;
use kalyx::term::{CallClass, CondShape, Relation, Term, TermKind};
use kalyx::{
    Context, Error, ErrorKind, FaultKind, LimitAmount, LimitField, LimitId, LimitScope, Limits,
    Span,
};

// ---------------------------------------------------------------------------
// Helpers

fn context(limits: Limits) -> Context {
    Context::new(limits, CancelFlag::new())
}

fn default_context() -> Context {
    context(Limits::new())
}

/// Limits raised far beyond every term of these tests, for the deep terms
/// and the long texts.
fn wide() -> Limits {
    Limits::new()
        .with_max_work(u64::MAX)
        .with_max_depth(1 << 20)
        .with_max_nodes(1 << 40)
        .with_max_storage_bytes(1 << 40)
        .with_max_output_bytes(u64::MAX)
}

fn symbol(name: &str, c: &mut Context) -> Term {
    Term::symbol(name, c).unwrap()
}

fn integer(value: i64, c: &mut Context) -> Term {
    Term::number(Rational::from(value), c).unwrap()
}

fn rational(numerator: i64, denominator: i64, c: &mut Context) -> Term {
    let value = Rational::new(Integer::from(numerator), Integer::from(denominator), c).unwrap();
    Term::number(value, c).unwrap()
}

fn sum(terms: &[Term], c: &mut Context) -> Term {
    Term::sum(terms, c).unwrap()
}

fn product(terms: &[Term], c: &mut Context) -> Term {
    Term::product(terms, c).unwrap()
}

fn power(base: &Term, exponent: i64, c: &mut Context) -> Term {
    base.power(exponent, c).unwrap()
}

/// The constant `name`.
fn constant(name: &str, c: &mut Context) -> Term {
    Term::constant(name, c).unwrap()
}

/// The call of the registered function `name` with `arguments`.
fn call(name: &str, arguments: &[Term], c: &mut Context) -> Term {
    Term::call(name, arguments, c).unwrap()
}

/// The error of the call of `name` with `arguments`, which fails, and the
/// work that the attempt charged.
fn call_error(name: &str, arguments: &[Term], c: &mut Context) -> (Error, u64) {
    let before = c.work_used();
    let error = Term::call(name, arguments, c).unwrap_err();
    (error, c.work_used() - before)
}

/// The product of the rational `numerator / denominator` and `term`.
fn times(numerator: i64, denominator: i64, term: &Term, c: &mut Context) -> Term {
    let scale = rational(numerator, denominator, c);
    product(&[scale, term.clone()], c)
}

fn show(term: &Term, c: &mut Context) -> String {
    term.display(c).unwrap()
}

/// Asserts that `term` is the call node `name(arguments)`, with its
/// arguments in their given order.
fn assert_call(term: &Term, name: &str, arguments: &[Term], c: &mut Context) {
    let text = show(term, c);
    assert_eq!(term.kind(), TermKind::Call, "{text}");
    assert_eq!(term.as_call(), Some(name), "{text}");
    assert_eq!(term.children().len(), arguments.len(), "{text}");
    for (child, argument) in term.children().iter().zip(arguments) {
        assert!(equal(child, argument, c), "{text}");
    }
}

fn equal(left: &Term, right: &Term, c: &mut Context) -> bool {
    left.equals(right, c).unwrap()
}

fn assert_limit(error: &Error, field: LimitField) {
    assert_eq!(error.kind(), ErrorKind::ResourceLimit, "{error}");
    assert_eq!(
        error.exceeded().unwrap().id(),
        &LimitId::Field(field),
        "{error}"
    );
}

fn assert_fault(error: &Error, fault: FaultKind) {
    assert_eq!(error.kind(), ErrorKind::Fault(fault), "{error}");
}

/// Rebuilds `term` bottom-up through the public constructors, from what its
/// accessors expose.
fn rebuild(term: &Term, c: &mut Context) -> Term {
    if let Some(value) = term.as_number() {
        return Term::number(value.clone(), c).unwrap();
    }
    if let Some(name) = term.as_symbol() {
        return symbol(name, c);
    }
    if let Some(name) = term.as_constant() {
        return constant(name, c);
    }
    if let Some(name) = term.as_call() {
        let arguments: Vec<Term> = term
            .children()
            .iter()
            .map(|argument| rebuild(argument, c))
            .collect();
        return call(name, &arguments, c);
    }
    if let Some((base, exponent)) = term.as_power() {
        let base = rebuild(base, c);
        return power(&base, exponent, c);
    }
    if let Some((coefficient, factors)) = term.as_product() {
        let mut operands = vec![Term::number(coefficient.clone(), c).unwrap()];
        for factor in factors {
            operands.push(rebuild(factor, c));
        }
        return product(&operands, c);
    }
    let (constant, coefficients, cores) = term.as_sum().unwrap();
    let mut operands = vec![Term::number(constant.clone(), c).unwrap()];
    for (coefficient, core) in coefficients.iter().zip(cores) {
        let coefficient = Term::number(coefficient.clone(), c).unwrap();
        let core = rebuild(core, c);
        operands.push(product(&[coefficient, core], c));
    }
    sum(&operands, c)
}

/// Whether every base of `inputs` that occurs with a negative exponent
/// occurs with one in `output`.
fn keeps_negative_bases(output: &Term, inputs: &[Term], c: &mut Context) -> bool {
    let after = output.negative_bases(c).unwrap();
    for input in inputs {
        for base in input.negative_bases(c).unwrap() {
            let mut found = false;
            for kept in &after {
                found |= equal(kept, &base, c);
            }
            if !found {
                return false;
            }
        }
    }
    true
}

/// The display texts of `terms`.
fn texts(terms: &[Term], c: &mut Context) -> Vec<String> {
    terms.iter().map(|term| show(term, c)).collect()
}

/// Runs `test` on a thread with a stack of 2 MiB.
fn on_small_stack(test: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(2 << 20)
        .spawn(test)
        .unwrap()
        .join()
        .unwrap();
}

// ---------------------------------------------------------------------------
// Strict numeric evaluation

// $1/0$ fails when it is built, so $0 \cdot (1/0)$ fails with it and the
// zero cannot absorb it.
#[test]
fn zero_times_one_over_zero_is_division_by_zero() {
    let c = &mut default_context();
    let zero = integer(0, c);
    let one = integer(1, c);
    let result = one
        .divide(&zero, c)
        .and_then(|quotient| Term::product(&[zero.clone(), quotient], c));
    assert_fault(&result.unwrap_err(), FaultKind::DivisionByZero);
    let literal = Rational::new(Integer::from(1_i64), Integer::from(0_i64), c);
    assert_fault(&literal.unwrap_err(), FaultKind::DivisionByZero);
}

// $(1/0)^0$ is not 1: the base fails before the exponent rule applies. A
// product with the coefficient 0 raised to a negative power fails as well.
#[test]
fn one_over_zero_to_the_zero_is_division_by_zero() {
    let c = &mut default_context();
    let zero = integer(0, c);
    let one = integer(1, c);
    let result = one
        .divide(&zero, c)
        .and_then(|quotient| quotient.power(0, c));
    assert_fault(&result.unwrap_err(), FaultKind::DivisionByZero);
    let x = symbol("x", c);
    let inverse = power(&x, -1, c);
    let zero_product = product(&[zero, inverse], c);
    assert_eq!(show(&zero_product, c), "0*x^(-1)");
    let error = zero_product.power(-1, c).unwrap_err();
    assert_fault(&error, FaultKind::DivisionByZero);
    let error = x.divide(&zero_product, c).unwrap_err();
    assert_fault(&error, FaultKind::DivisionByZero);
}

// Every negative power of zero fails.
#[test]
fn zero_to_the_minus_one_is_division_by_zero() {
    let c = &mut default_context();
    let zero = integer(0, c);
    for exponent in [-1, -2, -4096] {
        let error = zero.power(exponent, c).unwrap_err();
        assert_fault(&error, FaultKind::DivisionByZero);
    }
    let x = symbol("x", c);
    assert_fault(&x.divide(&zero, c).unwrap_err(), FaultKind::DivisionByZero);
}

// $0^0 = 1$.
#[test]
fn zero_to_the_zero_is_one() {
    let c = &mut default_context();
    let zero = integer(0, c);
    let one = power(&zero, 0, c);
    assert_eq!(one.as_number(), Some(&Rational::from(1_i64)));
    assert_eq!(show(&one, c), "1");
}

// $x / x^{2^{32}}$ fails with ResourceLimit on `max_exponent` under the
// default limits, before any charge and without a panic.
#[test]
fn x_over_x_to_the_two_to_the_32_exceeds_max_exponent() {
    let c = &mut default_context();
    let x = symbol("x", c);
    let before = c.work_used();
    let result = x.power(1 << 32, c).and_then(|large| x.divide(&large, c));
    let error = result.unwrap_err();
    assert_limit(&error, LimitField::Exponent);
    let exceeded = error.exceeded().unwrap();
    assert_eq!(exceeded.allowed(), 4096);
    assert_eq!(exceeded.amount(), LimitAmount::Required(1 << 32));
    assert_eq!(exceeded.scope(), None);
    assert_eq!(c.work_used(), before);
    let error = x.power(-(1 << 32), c).unwrap_err();
    assert_limit(&error, LimitField::Exponent);
    // A merged exponent is checked as well: $x^{4096} x$ needs 4097.
    let largest = power(&x, 4096, c);
    let error = Term::product(&[largest, x.clone()], c).unwrap_err();
    assert_limit(&error, LimitField::Exponent);
    assert_eq!(
        error.exceeded().unwrap().amount(),
        LimitAmount::Required(4097)
    );
}

// ---------------------------------------------------------------------------
// The canonical-form invariants, one negative example each

// Uniqueness: one canonical form for every grouping of scaled copies of one
// sum. With $s = x + y$, $a = 2s$ and $b = -s$, the sums $a + b + b$ and
// $(a + b) + b$ are both 0, and $(a + b) + (a + b)$ and $a + b + a + b$ are
// both $2x + 2y$. An implementation that kept $2s$ as one monomial with the
// core $s$, and flattened a sum core whose coefficient became 1, would give
// $x + y - (x + y)$ for $(a + b) + b$ and $2(x + y)$ for $a + b + a + b$.
#[test]
fn uniqueness_scaled_copies_of_one_sum_give_one_form_in_every_grouping() {
    let c = &mut default_context();
    let x = symbol("x", c);
    let y = symbol("y", c);
    let s = sum(&[x.clone(), y.clone()], c);
    let a = product(&[integer(2, c), s.clone()], c);
    let b = s.negate(c).unwrap();
    assert_eq!(texts(&[a.clone(), b.clone()], c), ["2*x + 2*y", "-x - y"]);
    let zero = Rational::from(0_i64);
    let flat = sum(&[a.clone(), b.clone(), b.clone()], c);
    let left = sum(&[sum(&[a.clone(), b.clone()], c), b.clone()], c);
    let right = sum(&[a.clone(), sum(&[b.clone(), b.clone()], c)], c);
    for term in [&flat, &left, &right] {
        assert_eq!(term.as_number(), Some(&zero), "{}", show(term, c));
    }
    let pair = sum(&[a.clone(), b.clone()], c);
    assert_eq!(show(&pair, c), "x + y");
    assert!(equal(&pair, &s, c));
    let flat = sum(&[a.clone(), b.clone(), a.clone(), b.clone()], c);
    let pairs = sum(&[pair.clone(), pair], c);
    let likes = sum(
        &[sum(&[a.clone(), a.clone()], c), sum(&[b.clone(), b], c)],
        c,
    );
    assert_eq!(show(&flat, c), "2*x + 2*y");
    for term in [&pairs, &likes] {
        assert_eq!(show(term, c).as_bytes(), show(&flat, c).as_bytes());
        assert!(equal(term, &flat, c));
    }
    assert!(equal(&flat, &a, c));
}

// $s - s$ is 0 for a sum $s$, however it was scaled and grouped, and its
// power $-1$ fails with DivisionByZero, as does a quotient by it. An
// implementation that kept a scaled sum as one monomial would give
// $x + y - (x + y)$ for $(2s - s) - s$, which is not 0 and has a reciprocal.
#[test]
fn a_sum_minus_itself_is_zero_and_has_no_reciprocal() {
    let c = &mut default_context();
    let x = symbol("x", c);
    let y = symbol("y", c);
    let s = sum(&[x.clone(), y], c);
    let a = product(&[integer(2, c), s.clone()], c);
    let b = s.negate(c).unwrap();
    let pair = sum(&[a.clone(), b.clone()], c);
    let again = product(&[s.clone(), integer(2, c)], c);
    let differences = [
        s.subtract(&s, c).unwrap(),
        a.subtract(&again, c).unwrap(),
        b.subtract(&b, c).unwrap(),
        pair.subtract(&s, c).unwrap(),
        sum(&[a, b.clone(), b], c),
    ];
    let zero = Rational::from(0_i64);
    for difference in &differences {
        assert_eq!(
            difference.as_number(),
            Some(&zero),
            "{}",
            show(difference, c)
        );
        let error = difference.power(-1, c).unwrap_err();
        assert_fault(&error, FaultKind::DivisionByZero);
        let error = x.divide(difference, c).unwrap_err();
        assert_fault(&error, FaultKind::DivisionByZero);
    }
}

// Uniqueness with factors of opposite sign, which never merge: an
// implementation that merged them while the exponent stays negative would
// give $x^2 x^{-1}$ on the left and $x^3 x^{-2}$ on the right.
#[test]
fn uniqueness_every_grouping_of_opposite_signs_gives_one_form() {
    let c = &mut default_context();
    let x = symbol("x", c);
    let square = power(&x, 2, c);
    let inverse_square = power(&x, -2, c);
    let inner_left = product(&[x.clone(), inverse_square.clone()], c);
    let left = product(&[inner_left, square.clone()], c);
    let inner_right = product(&[inverse_square, square], c);
    let right = product(&[x, inner_right], c);
    assert_eq!(show(&left, c), "x^3*x^(-2)");
    assert_eq!(show(&right, c), "x^3*x^(-2)");
    assert!(equal(&left, &right, c));
}

// Idempotence: rebuilding a canonical term from its parts gives the same
// term. Scaled copies of nested sums distribute into one flat sum,
// $2 S_1 - S_1 - S_2 = a + b + c$ with $S_1 = a + 2 S_2$ and $S_2 = b + c$.
// Where the content of a sum that is a factor or a base cancels against the
// coefficient, the result is the sum or the power alone:
// $\frac{1}{2}(2b + 2c) = b + c$ and $(1 - a)^2 = (-1 + a)^2$, whose content
// $-1$ gives $(-1)^2 = 1$. An implementation that kept such a coefficient 1 as
// a product node would give terms that rebuilding changes; the product
// $1 \cdot (-1 + a)^2$ would even display the same text as the power.
#[test]
fn idempotence_a_content_that_cancels_leaves_no_product() {
    let ctx = &mut default_context();
    let (a, b, c) = (symbol("a", ctx), symbol("b", ctx), symbol("c", ctx));
    let two = integer(2, ctx);
    let inner = sum(&[b.clone(), c.clone()], ctx);
    let doubled = product(&[two.clone(), inner.clone()], ctx);
    let outer = sum(&[a.clone(), doubled.clone()], ctx);
    assert_eq!(show(&outer, ctx), "a + 2*b + 2*c");
    let twice = product(&[two, outer.clone()], ctx);
    let less_outer = outer.negate(ctx).unwrap();
    let less_inner = inner.negate(ctx).unwrap();
    let flat = sum(&[twice, less_outer, less_inner], ctx);
    assert_eq!(show(&flat, ctx), "a + b + c");
    assert!(equal(&flat, &sum(&[c, b, a.clone()], ctx), ctx));
    let halved = product(&[rational(1, 2, ctx), doubled], ctx);
    assert_eq!(halved.kind(), TermKind::Sum);
    assert!(equal(&halved, &inner, ctx));
    let difference = sum(&[integer(1, ctx), a.negate(ctx).unwrap()], ctx);
    let square = power(&difference, 2, ctx);
    assert_eq!(square.kind(), TermKind::Power);
    assert_eq!(show(&square, ctx), "(-1 + a)^2");
    let cube = power(&difference, 3, ctx);
    assert_eq!(show(&cube, ctx), "-(-1 + a)^3");
    for term in [&outer, &flat, &halved, &square, &cube] {
        let again = rebuild(term, ctx);
        assert!(equal(term, &again, ctx), "{}", show(term, ctx));
        assert_eq!(show(&again, ctx), show(term, ctx));
        assert_eq!(again.kind(), term.kind());
    }
}

// The order of terms in sums and products: monomials and factors are sorted
// in the total order, whatever the order of the operands; numbers before
// symbols, symbols before powers, powers before products and products before
// sums. An implementation that kept the order of the operands would write
// `y + x`.
#[test]
fn order_sums_and_products_sort_their_terms() {
    let c = &mut default_context();
    let x = symbol("x", c);
    let y = symbol("y", c);
    assert_eq!(show(&sum(&[y.clone(), x.clone()], c), c), "x + y");
    assert_eq!(show(&product(&[y.clone(), x.clone()], c), c), "x*y");
    let base = sum(&[x.clone(), y.clone()], c);
    let operands = [
        power(&base, 2, c),
        product(&[x.clone(), y.clone()], c),
        power(&x, 2, c),
        y.clone(),
        x.clone(),
        integer(3, c),
    ];
    assert_eq!(
        show(&sum(&operands, c), c),
        "3 + x + y + x^2 + (x + y)^2 + x*y"
    );
    let factors = [base.clone(), power(&y, 2, c), x.clone(), power(&x, -1, c)];
    assert_eq!(show(&product(&factors, c), c), "x*x^(-1)*y^2*(x + y)");
    assert_eq!(x.compare(&y, c).unwrap(), Ordering::Less);
    let third = rational(1, 3, c);
    let half = rational(1, 2, c);
    assert_eq!(third.compare(&half, c).unwrap(), Ordering::Less);
    assert_eq!(half.compare(&x, c).unwrap(), Ordering::Less);
    assert_eq!(base.compare(&x, c).unwrap(), Ordering::Greater);
    // Symbols order by the bytes of their names, a proper prefix first.
    let names = ["b", "x_1", "ab", "x", "a", "X"].map(|name| symbol(name, c));
    assert_eq!(show(&sum(&names, c), c), "X + a + ab + b + x + x_1");
}

// Merging of like terms and coefficients: equal cores add their
// coefficients and equal bases with one sign of exponent add their
// exponents, however and wherever the operands were built. An implementation
// that compared cores by identity, or kept the order of the summands of a
// sum inside a core, would leave $2 z (x + y) + 3 z (y + x)$ as two
// monomials, and one that compared the factors of a product before taking
// the primitive parts of its sums would leave $(2x + 2y)(y + x)$ as two
// factors.
#[test]
fn merging_like_terms_and_coefficients() {
    let c = &mut default_context();
    let x = symbol("x", c);
    let y = symbol("y", c);
    let z = symbol("z", c);
    let forward = sum(&[x.clone(), y.clone()], c);
    let backward = sum(&[y.clone(), x.clone()], c);
    let two = integer(2, c);
    let three = integer(3, c);
    let left = product(&[two.clone(), z.clone(), forward.clone()], c);
    let right = product(&[backward.clone(), three.clone(), z], c);
    assert_eq!(show(&sum(&[left, right], c), c), "5*z*(x + y)");
    let doubled = product(&[two.clone(), forward], c);
    let tripled = product(&[three.clone(), backward.clone()], c);
    assert_eq!(show(&sum(&[doubled.clone(), tripled], c), c), "5*x + 5*y");
    let square = product(&[doubled, backward], c);
    assert_eq!(show(&square, c), "2*(x + y)^2");
    let other_x = symbol("x", c);
    assert_eq!(show(&sum(&[x.clone(), other_x.clone()], c), c), "2*x");
    assert_eq!(show(&product(&[x.clone(), other_x], c), c), "x^2");
    let six_x = product(&[two.clone(), product(&[three.clone(), x.clone()], c)], c);
    assert_eq!(show(&six_x, c), "6*x");
    let fifth = product(&[power(&x, 2, c), power(&x, 3, c)], c);
    assert_eq!(show(&fifth, c), "x^5");
    let fractions = sum(&[rational(1, 2, c), rational(1, 3, c)], c);
    assert_eq!(show(&fractions, c), "5/6");
    let spread = product(&[two, x.clone(), three, y], c);
    assert_eq!(show(&spread, c), "6*x*y");
}

// The elimination of 0 and 1: a zero summand, a factor 1, the exponent 1 and
// a sum or product left with one part disappear, and so do $0 \cdot x$ and
// $x - x$ without negative powers. An implementation that kept them would
// not write `y`.
#[test]
fn elimination_of_zero_and_one() {
    let c = &mut default_context();
    let x = symbol("x", c);
    let y = symbol("y", c);
    let zero = integer(0, c);
    let one = integer(1, c);
    let operands = [
        product(&[zero.clone(), x.clone()], c),
        product(&[one.clone(), y.clone(), one.clone()], c),
        power(&x, 0, c),
        integer(-1, c),
    ];
    let result = sum(&operands, c);
    assert_eq!(show(&result, c), "y");
    assert!(equal(&result, &y, c));
    assert!(equal(&power(&x, 1, c), &x, c));
    assert!(equal(&product(&[one, x.clone()], c), &x, c));
    assert!(equal(&sum(&[x.clone(), zero], c), &x, c));
    assert_eq!(show(&x.subtract(&x, c).unwrap(), c), "0");
    assert_eq!(show(&sum(&[], c), c), "0");
    assert_eq!(show(&product(&[], c), c), "1");
}

// Integer powers and the negative-exponent invariant: a base that occurs
// with a negative exponent is never lost. An implementation that cancelled
// would write `x`, `1`, `x`, `0` and `1` for the first five.
#[test]
fn integer_powers_keep_every_negative_base() {
    let c = &mut default_context();
    let x = symbol("x", c);
    let y = symbol("y", c);
    let zero = integer(0, c);
    let inverse = power(&x, -1, c);
    let square = power(&x, 2, c);
    let cases = [
        (product(&[square.clone(), inverse.clone()], c), "x^2*x^(-1)"),
        (product(&[x.clone(), inverse.clone()], c), "x*x^(-1)"),
        (power(&inverse, -1, c), "(x^(-1))^(-1)"),
        (product(&[zero.clone(), inverse.clone()], c), "0*x^(-1)"),
        (power(&inverse, 0, c), "(x^(-1))^0"),
        (product(&[inverse.clone(), power(&x, -2, c)], c), "x^(-3)"),
        (power(&power(&inverse, 0, c), -1, c), "(x^(-1))^0"),
        (power(&power(&inverse, 0, c), 5, c), "(x^(-1))^0"),
        (power(&inverse, 2, c), "x^(-2)"),
        (power(&square, -1, c), "x^(-2)"),
        (inverse.subtract(&inverse, c).unwrap(), "0*x^(-1)"),
    ];
    for (term, text) in &cases {
        assert_eq!(show(term, c), *text);
        assert!(term.has_negative_power(), "{text}");
        assert!(
            keeps_negative_bases(term, std::slice::from_ref(&inverse), c),
            "{text}"
        );
    }
    // Powers of one sign merge, and powers distribute over products.
    assert_eq!(show(&power(&square, 3, c), c), "x^6");
    let two_x_y = product(&[integer(2, c), x.clone(), y.clone()], c);
    assert_eq!(show(&power(&two_x_y, -1, c), c), "1/2*x^(-1)*y^(-1)");
    let five = integer(5, c);
    let negated = inverse.negate(c).unwrap();
    let kept = sum(&[inverse.clone(), five, negated], c);
    assert_eq!(show(&kept, c), "5 + 0*x^(-1)");
    // A witness that the other factors cover disappears.
    let one = power(&inverse, 0, c);
    assert_eq!(
        show(&product(&[one.clone(), inverse.clone()], c), c),
        "x^(-1)"
    );
    assert_eq!(show(&product(&[one, y], c), c), "y*(x^(-1))^0");
}

// ---------------------------------------------------------------------------
// Witnesses of negative exponents

// A witness keeps only the maximal bases: a base that occurs with a negative
// exponent inside another base is kept through it. In
// $0 \cdot (y + x^{-1})^{-1} x^{-1}$ the base $x$ occurs inside
// $y + x^{-1}$, so the zero product needs only the factor of the larger
// base, and both bases are still there.
#[test]
fn witnesses_keep_only_the_maximal_bases() {
    let c = &mut default_context();
    let x = symbol("x", c);
    let y = symbol("y", c);
    let zero = integer(0, c);
    let inverse = power(&x, -1, c);
    let shifted = sum(&[inverse.clone(), y.clone()], c);
    let outer = power(&shifted, -1, c);
    let operands = [zero, outer.clone(), inverse.clone()];
    let zero_product = product(&operands, c);
    let one = power(&outer, 0, c);
    let cancelled = outer.subtract(&outer, c).unwrap();
    let kept = sum(&[cancelled.clone(), x.clone()], c);
    assert_eq!(
        texts(&[zero_product.clone(), one.clone(), cancelled.clone()], c),
        [
            "0*(y + x^(-1))^(-1)",
            "((y + x^(-1))^(-1))^0",
            "0*(y + x^(-1))^(-1)"
        ]
    );
    assert_eq!(show(&kept, c), "x + 0*(y + x^(-1))^(-1)");
    for term in [&zero_product, &one, &cancelled, &kept] {
        let bases = term.negative_bases(c).unwrap();
        assert_eq!(texts(&bases, c), ["x", "y + x^(-1)"]);
        assert!(keeps_negative_bases(term, &operands, c));
    }
    // A witness factor that another factor covers is dropped, and one that
    // no factor covers is kept with its base.
    let covered = product(&[one.clone(), outer.clone()], c);
    assert_eq!(show(&covered, c), "(y + x^(-1))^(-1)");
    let uncovered = product(&[one, inverse], c);
    assert_eq!(show(&uncovered, c), "x^(-1)*((y + x^(-1))^(-1))^0");
}

// A witness keeps a base that is a sum by its primitive part:
// $(2x + 2y)^{-1} = \frac{1}{2} (x + y)^{-1}$, so
// $0 \cdot (2x + 2y)^{-1} = 0 \cdot (x + y)^{-1}$, and
// $(2x + 2y)^{-1} (x + y)$ keeps both factors of the base $x + y$. The sum
// and its primitive part are 0 at the same points, so $N$ of each result is
// $\{x + y\}$.
#[test]
fn witnesses_keep_a_sum_base_by_its_primitive_part() {
    let c = &mut default_context();
    let x = symbol("x", c);
    let y = symbol("y", c);
    let pair = sum(&[x.clone(), y.clone()], c);
    let doubled = product(&[integer(2, c), pair.clone()], c);
    let inverse = power(&doubled, -1, c);
    assert_eq!(show(&inverse, c), "1/2*(x + y)^(-1)");
    let cancelled = inverse.subtract(&inverse, c).unwrap();
    let cases = [
        (
            product(&[integer(0, c), inverse.clone()], c),
            "0*(x + y)^(-1)",
        ),
        (
            product(&[inverse.clone(), pair.clone()], c),
            "1/2*(x + y)*(x + y)^(-1)",
        ),
        (cancelled.clone(), "0*(x + y)^(-1)"),
        (power(&inverse, 0, c), "((x + y)^(-1))^0"),
        (sum(&[cancelled, integer(5, c)], c), "5 + 0*(x + y)^(-1)"),
        (x.divide(&doubled, c).unwrap(), "1/2*x*(x + y)^(-1)"),
    ];
    for (term, text) in &cases {
        assert_eq!(show(term, c), *text);
        assert_eq!(texts(&term.negative_bases(c).unwrap(), c), ["x + y"]);
        assert!(keeps_negative_bases(
            term,
            std::slice::from_ref(&inverse),
            c
        ));
    }
    let zero_product = &cases[0].0;
    let (coefficient, factors) = zero_product.as_product().unwrap();
    assert!(coefficient.is_zero());
    let (base, exponent) = factors[0].as_power().unwrap();
    assert!(equal(base, &pair, c));
    assert_eq!(exponent, -1);
}

// A sum that is a factor or a base is primitive: its content, the
// coefficient of its first monomial whose coefficient is not 0, joins the
// coefficient of the product, or comes out of the power as $c^k$:
// $(2x + 2y) z = 2 (x + y) z$, $(2x + 2y)^2 = 4 (x + y)^2$,
// $(1 - x)^{-1} = -(x - 1)^{-1}$ and $(3x + 2y) z = 3 (x + \frac{2}{3} y) z$.
// A sum whose only monomial is a witness has its constant as its content.
#[test]
fn sums_as_factors_and_bases_are_primitive() {
    let c = &mut default_context();
    let x = symbol("x", c);
    let y = symbol("y", c);
    let z = symbol("z", c);
    let pair = sum(&[x.clone(), y.clone()], c);
    let two_x = product(&[integer(2, c), x.clone()], c);
    let two_y = product(&[integer(2, c), y.clone()], c);
    let doubled = sum(&[two_x, two_y.clone()], c);
    assert_eq!(show(&doubled, c), "2*x + 2*y");
    let one_minus_x = sum(&[integer(1, c), x.negate(c).unwrap()], c);
    let three_x = product(&[integer(3, c), x.clone()], c);
    let unbalanced = sum(&[two_y, three_x], c);
    let factor = product(&[doubled.clone(), z.clone()], c);
    let square = power(&doubled, 2, c);
    let reciprocal = power(&one_minus_x, -1, c);
    let fraction = product(&[unbalanced, z.clone()], c);
    assert_eq!(
        texts(
            &[factor.clone(), square.clone(), reciprocal.clone(), fraction],
            c
        ),
        [
            "2*z*(x + y)",
            "4*(x + y)^2",
            "-(-1 + x)^(-1)",
            "3*z*(x + 2/3*y)"
        ]
    );
    let expected = product(&[integer(2, c), z.clone(), pair.clone()], c);
    assert!(equal(&factor, &expected, c));
    let expected = product(&[integer(4, c), power(&pair, 2, c)], c);
    assert!(equal(&square, &expected, c));
    let (coefficient, factors) = reciprocal.as_product().unwrap();
    assert_eq!(coefficient, &Rational::from(-1_i64));
    let (base, exponent) = factors[0].as_power().unwrap();
    assert_eq!((show(base, c), exponent), (String::from("-1 + x"), -1));
    // A coefficient that meets a lone sum distributes over it again.
    assert!(equal(
        &product(&[rational(1, 2, c), doubled.clone()], c),
        &pair,
        c
    ));
    assert!(equal(
        &product(std::slice::from_ref(&doubled), c),
        &doubled,
        c
    ));
    assert!(equal(&power(&doubled, 1, c), &doubled, c));
    // $5 + 0 \cdot x^{-1}$ has the content 5.
    let inverse = power(&x, -1, c);
    let cancelled = inverse.subtract(&inverse, c).unwrap();
    let constant = sum(&[integer(5, c), cancelled], c);
    assert_eq!(show(&constant, c), "5 + 0*x^(-1)");
    assert_eq!(
        texts(
            &[product(&[constant.clone(), z], c), power(&constant, -1, c),],
            c
        ),
        ["5*z*(1 + 0*x^(-1))", "1/5*(1 + 0*x^(-1))^(-1)"]
    );
}

// ---------------------------------------------------------------------------
// Charging and the limits of construction

// Every construction charges the context, and an exhausted work budget ends
// the construction with ResourceLimit naming `max_work`.
#[test]
fn an_exhausted_work_budget_is_a_resource_limit() {
    let c = &mut context(Limits::new().with_max_work(60));
    let x = symbol("x", c);
    let mut term = x.clone();
    let mut last = c.work_used();
    let error = loop {
        let one = match Term::number(Rational::from(1_i64), c) {
            Ok(one) => one,
            Err(error) => break error,
        };
        assert!(c.work_used() > last);
        last = c.work_used();
        match Term::sum(&[term.clone(), one], c) {
            Ok(next) => term = next,
            Err(error) => break error,
        }
        assert!(c.work_used() > last);
        last = c.work_used();
    };
    assert_limit(&error, LimitField::Work);
    assert_eq!(error.exceeded().unwrap().allowed(), 60);
    assert!(c.work_used() <= 60);
}

/// $t_{i+1} = x t_i + 1$, two levels per step from $t_0 = x + 1$.
fn chain(steps: usize, c: &mut Context) -> Term {
    let x = symbol("x", c);
    let one = integer(1, c);
    let mut term = sum(&[x.clone(), one.clone()], c);
    for _ in 0..steps {
        let scaled = product(&[x.clone(), term], c);
        term = sum(&[scaled, one.clone()], c);
    }
    term
}

/// $x^{-1}$ raised to $-1$ again and again: one level per step.
fn nested_inverses(steps: usize, c: &mut Context) -> Term {
    let mut term = symbol("x", c);
    for _ in 0..steps {
        term = power(&term, -1, c);
    }
    term
}

// Terms of depth 100,000 are built, compared, displayed and dropped on a
// thread with a stack of 2 MiB: every traversal runs over a stack on the
// heap, and `Debug` shows one node. As convention 15 asks, `max_depth` is set
// above the tested depth.
#[test]
fn depth_100000_terms_build_compare_display_and_drop_on_a_2_mib_stack() {
    on_small_stack(|| {
        let c = &mut context(wide());
        let first = chain(50_000, c);
        let second = chain(50_000, c);
        assert_eq!(first.depth(), 100_002);
        assert_eq!(first.compare(&second, c).unwrap(), Ordering::Equal);
        let shorter = chain(49_999, c);
        assert_eq!(shorter.compare(&first, c).unwrap(), Ordering::Less);
        let text = show(&first, c);
        assert!(text.starts_with("1 + x*(1 + x*(1 + x*("), "{}", &text[..40]);
        assert_eq!(text.len(), 5 + 8 * 50_000);
        let shallow = format!("{first:?}");
        assert_eq!(
            shallow,
            "Term { kind: Sum, children: 1, size: 150002, depth: 100002, .. }"
        );
        drop(first);
        drop(second);
        drop(shorter);

        let deep = nested_inverses(100_000, c);
        let other = nested_inverses(100_000, c);
        assert_eq!(deep.depth(), 100_001);
        assert!(deep.has_negative_power());
        assert_eq!(deep.compare(&other, c).unwrap(), Ordering::Equal);
        let text = show(&deep, c);
        assert!(text.ends_with(")^(-1))^(-1)"));
        assert_eq!(text.len(), 6 + 7 * 99_999);
        drop(deep);
        drop(other);
    });
}

// The limits of construction: the tree size and the logical bytes of every
// new node are checked with `check_storage` at scope `Value`, together with
// the open frames and the reserved temporaries, and its depth against
// `max_depth`; a node that a check rejects charges nothing.
#[test]
fn nodes_storage_bytes_and_depth_are_checked_before_a_node_is_built() {
    let wide_open = &mut default_context();
    let names = ["x", "y", "z", "w"].map(|name| symbol(name, wide_open));

    let c = &mut context(Limits::new().with_max_nodes(4));
    let error = Term::sum(&names, c).unwrap_err();
    assert_limit(&error, LimitField::Nodes);
    let exceeded = error.exceeded().unwrap();
    assert_eq!(exceeded.scope(), Some(LimitScope::Value));
    assert_eq!(exceeded.allowed(), 4);
    assert_eq!(exceeded.amount(), LimitAmount::Required(5));
    let c = &mut context(Limits::new().with_max_nodes(5));
    assert_eq!(Term::sum(&names, c).unwrap().size(), 5);

    let c = &mut context(Limits::new().with_max_storage_bytes(3));
    let before = c.work_used();
    let error = Term::symbol("abcd", c).unwrap_err();
    assert_limit(&error, LimitField::StorageBytes);
    let exceeded = error.exceeded().unwrap();
    assert_eq!(exceeded.scope(), Some(LimitScope::Value));
    assert_eq!(exceeded.amount(), LimitAmount::Required(4));
    assert_eq!(c.work_used(), before);
    assert!(Term::symbol("abc", c).is_ok());

    // Both exceeded: the nodes are reported.
    let c = &mut context(Limits::new().with_max_nodes(1).with_max_storage_bytes(1));
    let error = Term::sum(&names, c).unwrap_err();
    assert_limit(&error, LimitField::Nodes);

    // The open frames and the reserved temporaries count: three nodes of a
    // frame and a sum of three nodes exceed five, until the frame is left.
    let c = &mut context(Limits::new().with_max_nodes(5));
    let frame = c.enter_frame().unwrap();
    c.set_frame_cost(&frame, Storage::new(3, 0)).unwrap();
    let pair = [names[0].clone(), names[1].clone()];
    let error = Term::sum(&pair, c).unwrap_err();
    assert_limit(&error, LimitField::Nodes);
    assert_eq!(error.exceeded().unwrap().scope(), Some(LimitScope::Value));
    c.leave_frame(frame);
    assert!(Term::sum(&pair, c).is_ok());
    // The sum $x + y$ is 6 bytes: with 5 reserved, it does not fit in 10.
    let c = &mut context(Limits::new().with_max_storage_bytes(10));
    let reserved = c.reserve(Storage::new(0, 5)).unwrap();
    let error = Term::sum(&pair, c).unwrap_err();
    assert_limit(&error, LimitField::StorageBytes);
    let exceeded = error.exceeded().unwrap();
    assert_eq!(exceeded.scope(), Some(LimitScope::Value));
    assert_eq!(exceeded.amount(), LimitAmount::Required(11));
    c.release(reserved);
    assert_eq!(Term::sum(&pair, c).unwrap().storage(), Storage::new(3, 6));

    let c = &mut context(Limits::new().with_max_depth(3));
    let x = symbol("x", c);
    let twice = power(&power(&x, -1, c), -1, c);
    assert_eq!(twice.depth(), 3);
    let before = c.work_used();
    let error = twice.power(-1, c).unwrap_err();
    assert_limit(&error, LimitField::Depth);
    let exceeded = error.exceeded().unwrap();
    assert_eq!(exceeded.scope(), None);
    assert_eq!(exceeded.allowed(), 3);
    assert_eq!(exceeded.amount(), LimitAmount::Required(4));
    // The exponent check and the step of the power are charged, the
    // rejected node is not.
    assert_eq!(c.work_used() - before, 1);
    // The depth is checked before the storage: with both exceeded, the
    // depth is reported.
    let c = &mut context(Limits::new().with_max_depth(1).with_max_nodes(1));
    let error = Term::sum(&pair, c).unwrap_err();
    assert_limit(&error, LimitField::Depth);
}

/// The work that `step` charges to `c`.
fn work(c: &mut Context, step: impl FnOnce(&mut Context)) -> u64 {
    let before = c.work_used();
    step(c);
    c.work_used() - before
}

// The rows of the charge table on small constructions, worked out from the
// table: the operands of the work lists, the sort and the merge, the removal
// of zero monomials, the collection of the remaining cores and the split of
// a sum, the factors of a product and their keys when ones join them, a node
// and its children, the merges of a power of a power, the factors of a power
// of a product, the exponent 1, and the collection of negative bases with
// its inner bases and the set differences.
#[test]
fn construction_steps_charge_the_amounts_of_the_charge_table() {
    let c = &mut default_context();
    let x = symbol("x", c);
    let y = symbol("y", c);
    let inverse = power(&x, -1, c);
    let one = power(&inverse, 0, c);
    let minus_x = x.negate(c).unwrap();
    let minus_inverse = inverse.negate(c).unwrap();
    let pair = [x.clone(), y.clone()];
    let xy = product(&pair, c);
    // 2 operands, a sort of 2 items (2 placed and 1 comparison of 2 units),
    // a merge (2 items and 1 comparison), the removal of zero monomials 2,
    // the split 2, and a node with 2 children 3.
    assert_eq!(work(c, |c| drop(sum(&pair, c))), 17);
    // 2 operands, the sort 4, the merge 4, the factors of the merged items
    // 2, and a node with 2 children 3.
    assert_eq!(work(c, |c| drop(product(&pair, c))), 15);
    // 1, one merge of a power of a power, and a node with 1 child 2.
    assert_eq!(work(c, |c| drop(power(&inverse, 2, c))), 4);
    // The exponent 1 gives the base: 1.
    assert_eq!(work(c, |c| drop(power(&xy, 1, c))), 1);
    // 1, the power $1^2$ of the coefficient 4, 1 and a node with 1 child per
    // factor 6, and the product of the two powers 19.
    assert_eq!(work(c, |c| drop(power(&xy, 2, c))), 30);
    // 2 nodes visited and 1 base merged.
    assert_eq!(work(c, |c| drop(inverse.negative_bases(c).unwrap())), 3);
    // 1; $N$ with its inner bases 3 (2 nodes visited, 1 base merged and no
    // inner base); $\max N$, the set difference of 1 element, 1; the
    // reciprocal 2 and the one 2.
    assert_eq!(work(c, |c| drop(power(&inverse, 0, c))), 9);
    // $((x^{-1})^{-1})^0$: 1; $N$ with its inner bases 10 (3 nodes visited,
    // the sort and merge of the 2 bases 6 and of the 1 inner base 1);
    // $\max N$, the set difference of 2 elements with comparisons of 2 units
    // and 1 unit, 5; the reciprocal 2 and the one 2.
    let nested = power(&inverse, -1, c);
    assert_eq!(work(c, |c| drop(power(&nested, 0, c))), 20);
    // $x + y - x$: 3 operands; a sort of 3 items 12 (6 placed and 3
    // comparisons of 2 units); the merge 8 (3 items, 2 comparisons of 2 units
    // and the sum of two coefficients); the removal of zero monomials 2; and
    // $N$ of the cancelled core, 1 node visited. It has no negative base, so
    // the remaining cores are not collected, and $y$ alone is the sum.
    let operands = [x.clone(), y.clone(), minus_x];
    assert_eq!(work(c, |c| drop(sum(&operands, c))), 26);
    // $x^{-1} + y - x^{-1}$: 3 operands; the sort 14 (6 placed and
    // comparisons of 1, 1 and 6 units, the last of two equal powers: the
    // powers 1, the cursor of their bases 1, the bases 2, the cursor past
    // them 1 and the exponents 1); the merge 11 (3 items, comparisons of 1
    // and 6 units and the sum of two coefficients); the removal of zero
    // monomials 2; $N$ of the cancelled core with its inner bases 3, the
    // collection of the remaining core 1, its $N$ 1 and two set differences
    // of 1 element 2; the witness core, a reciprocal, 2 and its place, found
    // by 1 comparison of 1 step; the split 2 and a node with 2 children 3.
    let operands = [inverse.clone(), y.clone(), minus_inverse];
    assert_eq!(work(c, |c| drop(sum(&operands, c))), 45);
    // $(x^{-1})^0 y$: 2 operands; the merge of 1 item 1; the factors of the
    // merged items 1; $N$ of the one with its inner bases 4 (3 nodes visited
    // and 1 base merged); $N$ of the factors 1; two set differences of 1
    // element 2; the one, a reciprocal and its power, 4; the keys of the 2
    // factors 2 and their sort 3 (2 placed and 1 comparison of 1 step); and a
    // node with 2 children 3.
    assert_eq!(work(c, |c| drop(product(&[one.clone(), y.clone()], c))), 23);
}

// The rows of the charge table for the named constants: a constant node,
// the items of the constants of a product sorted and merged as other items
// are, the sign of the powers of $i$, and the factors of the constants that
// remain.
#[test]
fn constants_charge_the_amounts_of_the_charge_table() {
    let c = &mut default_context();
    let x = symbol("x", c);
    let i = constant("i", c);
    let pi = constant("pi", c);
    let inverse = power(&pi, -1, c);
    let probe = |c: &mut Context, terms: &[Term]| work(c, |c| drop(product(terms, c)));
    // $i \cdot i$: 2 operands; a sort of 2 items 4 (2 placed and 1
    // comparison of 2 units, 1 step and 1 byte of the names); the merge of 2
    // items 2; the sign $-1$ as the negation of the coefficient 1; and the
    // number node 1.
    assert_eq!(probe(c, &[i.clone(), i.clone()]), 10);
    // $\pi \cdot \pi^{-1}$: 2 operands; a sort of 2 items 5 (2 placed and 1
    // comparison of 3 units, 1 step and 2 bytes); the merge 2; and the
    // number node 1; the total 0 leaves no factor.
    assert_eq!(probe(c, &[pi.clone(), inverse]), 10);
    // $i x$: 2 operands; the merge of the 1 constant item 1 and of the 1
    // other item 1 (a sort of 1 item places none); the factors of the merged
    // items 1 and of the constants 1; and a node with 2 children 3.
    assert_eq!(probe(c, &[i.clone(), x]), 9);
    // $i^3$: 1 after the exponent check, and the product $(-1) \cdot i$, a
    // node with 1 child, 2.
    assert_eq!(work(c, |c| drop(power(&i, 3, c))), 3);
    // $\pi^2$: 1 and a node with 1 child 2.
    assert_eq!(work(c, |c| drop(power(&pi, 2, c))), 3);
    // A constant node: 1.
    assert_eq!(work(c, |c| drop(constant("pi", c))), 1);
}

// The rows of the charge table for sums as factors and bases, worked out
// from the table: the content of a sum, the inverse of a content other than
// 1, the scaling of a sum by a number, the product of a content and a
// coefficient, also the coefficient 0, the power of a content, the power of
// a product with a sum among its factors, and a product of numbers and a
// single sum, which scales the sum by a coefficient other than 0 and 1,
// gives the sum itself for the coefficient 1 and the zero witness of the
// sum for the coefficient 0, without the content and the primitive part of
// the sum.
#[test]
fn scaling_and_primitive_parts_charge_the_amounts_of_the_charge_table() {
    let c = &mut default_context();
    let x = symbol("x", c);
    let y = symbol("y", c);
    let z = symbol("z", c);
    let two = integer(2, c);
    let pair = sum(&[x.clone(), y.clone()], c);
    let doubled = product(&[two.clone(), pair.clone()], c);
    // $2 (x + y)$: 2 operands; the coefficient 2, as a product with 1, 1;
    // the scaling of the sum by 2: the constant 1, and 1 and the product 1
    // for each of its 2 monomials 4; and a node with 2 children 3.
    assert_eq!(
        work(c, |c| drop(product(&[two.clone(), pair.clone()], c))),
        11
    );
    // $-(x + y)$: 1 operand; the scaling by $-1$: the constant 1 and 2 for
    // each of 2 monomials 4; and a node 3.
    assert_eq!(work(c, |c| drop(pair.negate(c).unwrap())), 9);
    // $(2x + 2y) z$: 2 operands; the content 2 of the sum 1, its inverse 1,
    // the scaling of the sum by $1/2$ 8 (the constant 1, 2 for each of 2
    // monomials, and a node with 2 children 3), and the product of the
    // content and the coefficient 1; a sort of 2 items 3 (2 placed and 1
    // comparison of 1 step) and their merge 3 (2 items and 1 comparison); the
    // factors 2; and a node with 2 children 3.
    let operands = [doubled.clone(), z.clone()];
    assert_eq!(work(c, |c| drop(product(&operands, c))), 24);
    // $(2x + 2y)^2$: 1; the content 2, its inverse and the scaling by $1/2$
    // 10; $2^2$ as `Rational::power` 4; the power node 2; and the product
    // node 2.
    assert_eq!(work(c, |c| drop(power(&doubled, 2, c))), 19);
    // $(x + y)^2$: 1; the content 1 of the sum 1; and the power node 2.
    assert_eq!(work(c, |c| drop(power(&pair, 2, c))), 4);
    // $(x + y) / 2$: the power $2^{-1}$ 5 (1, `Rational::power` 3 and the
    // number node 1); 2 operands; the product of the coefficient and $1/2$
    // 1; the scaling of the sum by $1/2$: the constant 1 and 2 for each of 2
    // monomials 4; and a node with 2 children 3.
    assert_eq!(work(c, |c| drop(pair.divide(&two, c).unwrap())), 16);
    // $\frac{1}{2} (2x + 2y)$: 2 operands; the coefficient $1/2$, as a
    // product with 1, 1; and the scaling of the sum by $1/2$ 8 (the constant
    // 1, 2 for each of 2 monomials and a node with 2 children 3), which
    // gives $x + y$ without the content and the primitive part of
    // $2x + 2y$.
    let half = rational(1, 2, c);
    let operands = [half, doubled.clone()];
    assert_eq!(work(c, |c| drop(product(&operands, c))), 11);
    // $x + y$ alone: 1 operand, and the sum itself.
    assert_eq!(
        work(c, |c| drop(product(std::slice::from_ref(&pair), c))),
        1
    );
    // $(z (x + y))^2$: 1; the power $1^2$ of the coefficient 4; 1 and a node
    // with 1 child per factor 6, with no content for the factor $x + y$,
    // which is primitive; and the product of the two powers 17 (2 operands,
    // a sort of 2 items 3 and their merge 3, each with 1 comparison of 1
    // step, the factors 6 and a node with 2 children 3).
    let z_pair = product(&[z.clone(), pair.clone()], c);
    assert_eq!(work(c, |c| drop(power(&z_pair, 2, c))), 28);
    // $0 (2x + 2y)$: 2 operands; the coefficient 0, as a product with 1, 1;
    // $N$ of the sum, 1 node visited; and the number 0 1.
    let zero = integer(0, c);
    let operands = [zero.clone(), doubled.clone()];
    assert_eq!(work(c, |c| drop(product(&operands, c))), 5);
    // $0 (2x + 2y) z$: 3 operands; the coefficient 0, as a product with 1,
    // 1; the content 2 of the sum 1, its inverse 1, the scaling of the sum
    // by $1/2$ 8 and the product of the content and 0 1, as for any other
    // coefficient; a sort of 2 items 3 and their merge 3; the factors 2; $N$
    // of the factors, 2 nodes visited; and the number 0 1.
    let operands = [zero, doubled.clone(), z.clone()];
    assert_eq!(work(c, |c| drop(product(&operands, c))), 26);
}

// Sharing does not bypass `max_nodes`: a term whose tree doubles at every
// step while its nodes are shared is checked by its tree size, and is
// rejected once that exceeds the limit.
#[test]
fn shared_subterms_count_once_per_occurrence_against_max_nodes() {
    let c = &mut default_context();
    let x = symbol("x", c);
    let y = symbol("y", c);
    let mut term = product(&[x.clone(), y.clone()], c);
    let mut steps = 0;
    let error = loop {
        let left = sum(&[term.clone(), x.clone()], c);
        let right = sum(&[term.clone(), y.clone()], c);
        match Term::product(&[left, right], c) {
            Ok(next) => term = next,
            Err(error) => break error,
        }
        steps += 1;
    };
    assert_eq!(steps, 10);
    assert_eq!(term.size(), 8187);
    assert_limit(&error, LimitField::Nodes);
    let exceeded = error.exceeded().unwrap();
    assert_eq!(exceeded.scope(), Some(LimitScope::Value));
    assert_eq!(exceeded.amount(), LimitAmount::Required(2 * 8187 + 5));
}

// The term formula: the tree size in nodes, and the bytes of the canonical
// binary rendering, where a number counts as a rational, a symbol its bytes
// and each binary sum, product or power 4.
#[test]
fn the_storage_formula_of_terms() {
    let c = &mut default_context();
    let x = symbol("x", c);
    let y = symbol("y", c);
    assert_eq!(rational(3, 4, c).storage(), Storage::new(1, 2 + 3 + 3));
    assert_eq!(integer(0, c).storage(), Storage::new(1, 4));
    assert_eq!(symbol("xy", c).storage(), Storage::new(1, 2));
    let square = power(&x, 2, c);
    assert_eq!(square.storage(), Storage::new(2, 1 + 6 + 4));
    // c x^k with c != 1 and k >= 2 costs rb(c) + l + |k| + 12.
    let three = integer(3, c);
    let scaled = product(&[three.clone(), square], c);
    assert_eq!(scaled.storage(), Storage::new(3, 6 + 1 + 2 + 12));
    // xy costs l_x + l_y + 4.
    assert_eq!(
        product(&[x.clone(), y.clone()], c).storage(),
        Storage::new(3, 6)
    );
    let one = integer(1, c);
    assert_eq!(
        sum(&[one, x.clone()], c).storage(),
        Storage::new(2, 5 + 1 + 4)
    );
    let two = integer(2, c);
    let left = product(&[two, x.clone()], c);
    let right = product(&[three, y], c);
    let linear = sum(&[left, right], c);
    assert_eq!(linear.storage(), Storage::new(3, (1 + 6 + 4) * 2 + 4));
    let inverse = power(&x, -1, c);
    assert_eq!(inverse.storage(), Storage::new(2, 1 + 5 + 4));
    assert_eq!(power(&inverse, 0, c).storage(), Storage::new(3, 10 + 4 + 4));
    let zero = integer(0, c);
    let zero_product = product(&[zero, inverse], c);
    assert_eq!(zero_product.storage(), Storage::new(3, 4 + 10 + 4));
    // A shared subterm counts once per occurrence.
    let base = sum(&[x.clone(), symbol("y", c)], c);
    let shared = product(&[power(&base, 2, c), power(&base, -1, c)], c);
    assert_eq!(shared.size(), 1 + 4 + 4);
}

// An exponent is an `i64`: under a `max_exponent` beyond its width, an
// exponent whose magnitude exceeds $2^{63} - 1$ names `max_exponent` with
// the effective value $2^{63} - 1$.
#[test]
fn exponents_beyond_the_width_of_i64_are_resource_limits() {
    let c = &mut context(Limits::new().with_max_exponent(u64::MAX));
    let width = i64::MAX as u64;
    let x = symbol("x", c);
    assert!(x.power(i64::MAX, c).is_ok());
    assert!(x.power(-i64::MAX, c).is_ok());
    let half = power(&x, 1 << 62, c);
    let error = Term::product(&[half.clone(), half], c).unwrap_err();
    assert_limit(&error, LimitField::Exponent);
    let exceeded = error.exceeded().unwrap();
    assert_eq!(exceeded.allowed(), width);
    assert_eq!(exceeded.amount(), LimitAmount::Required(1 << 63));
    let error = x.power(i64::MIN, c).unwrap_err();
    assert_eq!(error.exceeded().unwrap().allowed(), width);
    let large = power(&x, 1 << 32, c);
    let error = large.power(1 << 31, c).unwrap_err();
    assert_eq!(
        error.exceeded().unwrap().amount(),
        LimitAmount::Required(1 << 63)
    );
}

// A term built under one context is checked against the limits of the
// context that receives it: its numbers against `max_integer_bits`, and its
// tree size and depth as a part of every node built on it.
#[test]
fn terms_are_checked_against_the_receiving_limits() {
    let c = &mut default_context();
    let large = Rational::from(2_i64).power(99, c).unwrap();
    let term = Term::number(large.clone(), c).unwrap();
    let narrow = &mut context(Limits::new().with_max_integer_bits(64));
    assert_limit(
        &Term::number(large, narrow).unwrap_err(),
        LimitField::IntegerBits,
    );
    assert_limit(&term.display(narrow).unwrap_err(), LimitField::IntegerBits);
    let x = symbol("x", c);
    // A number taken over unchanged, as $1 \cdot c$ or $0 + c$, is checked
    // as well.
    assert_limit(
        &Term::product(&[term.clone(), x.clone()], narrow).unwrap_err(),
        LimitField::IntegerBits,
    );
    assert_limit(
        &Term::sum(&[term.clone(), x.clone()], narrow).unwrap_err(),
        LimitField::IntegerBits,
    );
    let scaled = product(&[term, x.clone()], c);
    assert_limit(
        &Term::sum(&[scaled, x.clone()], narrow).unwrap_err(),
        LimitField::IntegerBits,
    );

    let pair = sum(&[x.clone(), symbol("y", c)], c);
    let z = symbol("z", c);
    let small = &mut context(Limits::new().with_max_nodes(4));
    let error = Term::product(&[pair.clone(), z], small).unwrap_err();
    assert_limit(&error, LimitField::Nodes);
    assert_eq!(error.exceeded().unwrap().amount(), LimitAmount::Required(5));
    let shallow = &mut context(Limits::new().with_max_depth(2));
    let error = pair.power(2, shallow).unwrap_err();
    assert_limit(&error, LimitField::Depth);
}

// Equal numbers never make the order of terms exceed `max_integer_bits`:
// $E = (N + 1)/(N - 1)$ with $N = 2^{2048}$, whose difference with itself
// needs 4098 bits, and $E x$, each read twice from their text under the
// default limits, are equal and compare `Equal`.
#[test]
fn terms_with_equal_numbers_beyond_half_the_bit_limit_are_equal() {
    let c = &mut default_context();
    let n = Rational::from(2_i64).power(2048, c).unwrap();
    let above = n.add(&Rational::from(1_i64), c).unwrap();
    let below = n.subtract(&Rational::from(1_i64), c).unwrap();
    let e = format!("{above}/{below}");
    for source in [e.clone(), format!("{e}*x")] {
        let first = parse(&source, c).unwrap();
        let second = parse(&source, c).unwrap();
        assert!(first.equals(&second, c).unwrap(), "{source}");
        assert_eq!(first.compare(&second, c).unwrap(), Ordering::Equal);
    }
}

// A scaled sum and the primitive part of a sum are checked as every term is:
// each scaled coefficient and the inverse of a content against
// `max_integer_bits` when it is computed, and the new sum node against
// `max_nodes` at scope `Value` and against `max_depth` before it is
// allocated.
#[test]
fn scaled_sums_and_primitive_parts_are_checked_before_they_are_built() {
    let c = &mut default_context();
    let x = symbol("x", c);
    let y = symbol("y", c);
    let z = symbol("z", c);
    let pair = sum(&[x.clone(), y.clone()], c);
    let doubled = product(&[integer(2, c), pair.clone()], c);
    let two = integer(2, c);
    let large = Term::number(Rational::from(2_i64).power(40, c).unwrap(), c).unwrap();
    let scaled_y = product(&[large.clone(), y.clone()], c);
    let mixed = sum(&[x.clone(), scaled_y], c);
    let huge = Term::number(Rational::from(2_i64).power(99, c).unwrap(), c).unwrap();
    let steep = sum(&[product(&[huge, x.clone()], c), y.clone()], c);

    // $2^{40} (x + 2^{40} y)$ needs a coefficient of 81 bits.
    let narrow = &mut context(Limits::new().with_max_integer_bits(64));
    let error = Term::product(&[large, mixed], narrow).unwrap_err();
    assert_limit(&error, LimitField::IntegerBits);
    // The content $2^{99}$ of $2^{99} x + y$ is inverted under the receiving
    // limit.
    let error = Term::product(&[steep, z.clone()], narrow).unwrap_err();
    assert_limit(&error, LimitField::IntegerBits);

    // The scaled sum $2x + 2y$ and the primitive part $x + y$ of $2x + 2y$
    // are nodes of 3, beyond `max_nodes` 2.
    let small = &mut context(Limits::new().with_max_nodes(2));
    for result in [
        Term::product(&[two.clone(), pair.clone()], small),
        Term::product(&[doubled.clone(), z.clone()], small),
        doubled.power(2, small),
    ] {
        let error = result.unwrap_err();
        assert_limit(&error, LimitField::Nodes);
        let exceeded = error.exceeded().unwrap();
        assert_eq!(exceeded.scope(), Some(LimitScope::Value));
        assert_eq!(exceeded.amount(), LimitAmount::Required(3));
    }
    // Their depth 2 is beyond `max_depth` 1.
    let shallow = &mut context(Limits::new().with_max_depth(1));
    let error = Term::product(&[two, pair], shallow).unwrap_err();
    assert_limit(&error, LimitField::Depth);
    let error = doubled.negate(shallow).unwrap_err();
    assert_limit(&error, LimitField::Depth);
}

// The start 1 of a product and 0 of a sum, and the -1 of a negation, add no
// bits: a number of exactly `max_integer_bits` bits passes through them.
#[test]
fn numbers_of_max_integer_bits_pass_through_sums_and_products() {
    let c = &mut context(Limits::new().with_max_integer_bits(64));
    let largest = Rational::from(2_i64).power(63, c).unwrap();
    let big = Term::number(largest, c).unwrap();
    let x = symbol("x", c);
    assert_eq!(
        show(&sum(std::slice::from_ref(&big), c), c),
        "9223372036854775808"
    );
    assert_eq!(
        show(&product(&[big.clone(), x.clone()], c), c),
        "9223372036854775808*x"
    );
    assert_eq!(show(&big.negate(c).unwrap(), c), "-9223372036854775808");
    let difference = x.subtract(&big, c).unwrap();
    assert_eq!(show(&difference, c), "-9223372036854775808 + x");
    // A sum that needs more bits than the limit fails with the bound of the
    // addition of rationals.
    let one = integer(1, c);
    let error = Term::sum(&[big, one], c).unwrap_err();
    assert_limit(&error, LimitField::IntegerBits);
}

// A number times a single sum scales the sum directly, so only the scaled
// sum is checked against `max_integer_bits`: one example on each side of the
// limit, close to it. Under a limit of 64, $-(2^{63} y + z)$ is
// $-2^{63} y - z$, whose numbers have at most 64 bits; the primitive part
// $y + 2^{-63} z$ of the sum is not built, whose scaling of the coefficient
// $2^{63}$ by $2^{-63}$ has a bound of 65 bits. A number times a sum cannot
// need more bits than the limit through a negation, which keeps the bits of
// its operand, so the other side is $3 ((2^{63} - 1) y + z)$, whose operands
// fit the limit and whose coefficient $3 (2^{63} - 1)$ needs 65 bits: it
// fails with `IntegerBits` and the amount 65, the bits of that coefficient.
#[test]
fn scaling_a_sum_near_the_integer_bit_limit() {
    let c = &mut context(Limits::new().with_max_integer_bits(64));
    let y = symbol("y", c);
    let z = symbol("z", c);
    let top = Rational::from(2_i64).power(63, c).unwrap();
    let large = Term::number(top.clone(), c).unwrap();
    let operand = sum(&[product(&[large, y.clone()], c), z.clone()], c);
    let negated = operand.negate(c).unwrap();
    assert_eq!(show(&negated, c), "-9223372036854775808*y - z");
    let minus_top = Term::number(top.negate(c).unwrap(), c).unwrap();
    let expected = sum(
        &[product(&[minus_top, y.clone()], c), z.negate(c).unwrap()],
        c,
    );
    assert!(equal(&negated, &expected, c));

    let below = integer(i64::MAX, c);
    let operand = sum(&[product(&[below, y.clone()], c), z.clone()], c);
    let three = integer(3, c);
    let error = Term::product(&[three.clone(), operand.clone()], c).unwrap_err();
    assert_limit(&error, LimitField::IntegerBits);
    let exceeded = error.exceeded().unwrap();
    assert_eq!(exceeded.allowed(), 64);
    // The scaled sum, built under the default limits, needs 65 bits.
    let roomy = &mut default_context();
    let scaled = product(&[three, operand], roomy);
    let (_, coefficients, _) = scaled.as_sum().unwrap();
    let needed = coefficients[0].numerator().bits();
    assert_eq!(needed, 65);
    assert_eq!(exceeded.amount(), LimitAmount::Required(needed));
}

// A number times a single sum builds no primitive part of the sum, whose
// bytes can exceed those of the result. The negation of $4095 x + y + z$ is
// $-4095 x - y - z$, 49 bytes, while its primitive part
// $x + \frac{1}{4095} y + \frac{1}{4095} z$ has 51: the negation passes
// under a `max_storage_bytes` of 49 and fails under 48 with the amount 49.
// The constant 0 of a sum scaled by a number checks the bits of the number,
// not the bound of a product: $(y + z) / 2^{63}$, whose constant
// $0 \cdot 2^{-63}$ has the bound 65, passes under a `max_integer_bits` of 64,
// while $0 \cdot 2^{70} \cdot (x + y)$ fails on the 71 bits of $2^{70}$. The
// coefficient is multiplied by the numbers in the order of the operands, and
// then by each part of the sum, each product with the bound of
// `Rational::multiply`, which ignores cancellation:
// $16769025 \cdot (2^{40} + \frac{1}{4095} z)$, whose result needs 64 bits,
// fails under a limit of 64 with the bound 65 of $16769025 \cdot 2^{40}$.
// Release 0.1 multiplied 16769025 by the content $\frac{1}{4095}$ first, to
// 4095, and scaled the primitive part by it, with the bound 64; the contract
// states this change of behaviour near the limits. The order of the numbers
// decides whether a partial product exceeds the limit:
// $2^{63} \cdot 2 \cdot \frac{1}{2} \cdot (y + z)$ fails on $2^{64}$, while
// $\frac{1}{2} \cdot 2 \cdot 2^{63} \cdot (y + z)$ passes.
#[test]
fn scaling_a_sum_builds_no_primitive_part() {
    let built = &mut default_context();
    let x = symbol("x", built);
    let y = symbol("y", built);
    let z = symbol("z", built);
    let steep = product(&[integer(4095, built), x.clone()], built);
    let operand = sum(&[steep, y.clone(), z.clone()], built);
    let result = operand.negate(built).unwrap();
    assert_eq!(show(&result, built), "-4095*x - y - z");
    let bytes = result.storage().bytes;
    assert_eq!(bytes, 49);
    let tight = &mut context(Limits::new().with_max_storage_bytes(bytes));
    let negated = operand.negate(tight).unwrap();
    assert!(equal(&negated, &result, built));
    let short = &mut context(Limits::new().with_max_storage_bytes(bytes - 1));
    let error = operand.negate(short).unwrap_err();
    assert_limit(&error, LimitField::StorageBytes);
    let exceeded = error.exceeded().unwrap();
    assert_eq!(exceeded.scope(), Some(LimitScope::Value));
    assert_eq!(exceeded.amount(), LimitAmount::Required(bytes));

    let narrow = &mut context(Limits::new().with_max_integer_bits(64));
    let pair = sum(&[y, z], narrow);
    let divisor = Term::number(Rational::from(2_i64).power(63, narrow).unwrap(), narrow).unwrap();
    let quotient = pair.divide(&divisor, narrow).unwrap();
    assert_eq!(
        show(&quotient, narrow),
        "1/9223372036854775808*y + 1/9223372036854775808*z"
    );

    let x = symbol("x", narrow);
    let y = symbol("y", narrow);
    let sum_x_y = sum(&[x, y], narrow);
    let large = Term::number(Rational::from(2_i64).power(70, built).unwrap(), built).unwrap();
    let error = Term::product(&[integer(0, narrow), large, sum_x_y], narrow).unwrap_err();
    assert_limit(&error, LimitField::IntegerBits);
    assert_eq!(
        error.exceeded().unwrap().amount(),
        LimitAmount::Required(71)
    );

    let z = symbol("z", built);
    let constant = Term::number(Rational::from(2_i64).power(40, built).unwrap(), built).unwrap();
    let operand = sum(&[constant, times(1, 4095, &z, built)], built);
    let factor = integer(16_769_025, built);
    let operands = [factor, operand];
    let result = product(&operands, &mut context(wide()));
    assert_eq!(show(&result, built), "18437737973966438400 + 4095*z");
    let error = Term::product(&operands, narrow).unwrap_err();
    assert_limit(&error, LimitField::IntegerBits);
    assert_eq!(
        error.exceeded().unwrap().amount(),
        LimitAmount::Required(65)
    );

    let y = symbol("y", built);
    let pair = sum(&[y, z], built);
    let large = Term::number(Rational::from(2_i64).power(63, built).unwrap(), built).unwrap();
    let two = integer(2, built);
    let half = rational(1, 2, built);
    let forward = [large.clone(), two.clone(), half.clone(), pair.clone()];
    let error = Term::product(&forward, narrow).unwrap_err();
    assert_limit(&error, LimitField::IntegerBits);
    assert_eq!(
        error.exceeded().unwrap().amount(),
        LimitAmount::Required(66)
    );
    let backward = [half, two, large, pair];
    let result = Term::product(&backward, narrow).unwrap();
    assert_eq!(
        show(&result, built),
        "9223372036854775808*y + 9223372036854775808*z"
    );
}

// A call node is checked as every node when it is built: under limits one
// below its own count, $\sin x$ fails with `Nodes` or `StorageBytes`, scope
// `Value`, and the amount of the call node, also where no later node would
// check it again.
#[test]
fn a_call_node_is_checked_as_a_result() {
    let built = &mut default_context();
    let x = symbol("x", built);
    let full = call("sin", std::slice::from_ref(&x), built).storage();
    let few = &mut context(Limits::new().with_max_nodes(full.nodes - 1));
    let error = Term::call("sin", std::slice::from_ref(&x), few).unwrap_err();
    assert_limit(&error, LimitField::Nodes);
    let exceeded = error.exceeded().unwrap();
    assert_eq!(exceeded.scope(), Some(LimitScope::Value));
    assert_eq!(exceeded.amount(), LimitAmount::Required(full.nodes));
    let small = &mut context(Limits::new().with_max_storage_bytes(full.bytes - 1));
    let error = Term::call("sin", std::slice::from_ref(&x), small).unwrap_err();
    assert_limit(&error, LimitField::StorageBytes);
    let exceeded = error.exceeded().unwrap();
    assert_eq!(exceeded.scope(), Some(LimitScope::Value));
    assert_eq!(exceeded.amount(), LimitAmount::Required(full.bytes));
}

// The fixed charges: a number one unit, a symbol one unit and one per byte
// of its name; a comparison one unit per step, one per byte of the shorter of
// two names and one per comparison of two numbers, where the cursor over the
// children or the monomials of two nodes takes one step per position and
// one past the last; a display one unit per step and one per byte of output.
#[test]
fn constructions_comparisons_and_displays_charge_fixed_amounts() {
    let c = &mut default_context();
    let before = c.work_used();
    let x = symbol("abc", c);
    assert_eq!(c.work_used() - before, 4);
    let before = c.work_used();
    let one = integer(1, c);
    assert_eq!(c.work_used() - before, 1);
    let y = symbol("abd", c);
    let before = c.work_used();
    assert_eq!(x.compare(&y, c).unwrap(), Ordering::Less);
    assert_eq!(c.work_used() - before, 1 + 3);
    let two = integer(2, c);
    let before = c.work_used();
    assert_eq!(one.compare(&two, c).unwrap(), Ordering::Less);
    assert_eq!(c.work_used() - before, 1 + 1);
    // Two equal products $pq$: the products 1; the cursor of their factors
    // 3, at the 2 positions and past them; the 2 pairs of symbols 2 each; the
    // numbers of factors 1; and the coefficients 1 and the comparison of
    // two numbers 1.
    let (p, q) = (symbol("p", c), symbol("q", c));
    let left = product(&[p.clone(), q.clone()], c);
    let right = product(&[q.clone(), p.clone()], c);
    assert_eq!(work(c, |c| assert!(left.equals(&right, c).unwrap())), 11);
    // Two equal sums $p + q$: the sums 1; the cursor of their monomials 3;
    // the 2 pairs of cores 2 each and of coefficients 2 each; the numbers of
    // monomials 1; and the constants 2.
    let left = sum(&[p.clone(), q.clone()], c);
    let right = sum(&[q.clone(), p.clone()], c);
    assert_eq!(work(c, |c| assert!(left.equals(&right, c).unwrap())), 15);
    // A comparison that the first pair of factors decides charges the same
    // whatever the number of factors: the products 1, the cursor at the
    // first position 1 and the pair of symbols 2.
    let mut lefts = vec![symbol("a", c)];
    let mut rights = vec![symbol("b", c)];
    for index in 0..64 {
        let factor = symbol(&format!("y{index}"), c);
        lefts.push(factor.clone());
        rights.push(factor);
    }
    let left = product(&lefts, c);
    let right = product(&rights, c);
    assert_eq!(left.children().len(), 65);
    assert_eq!(
        work(c, |c| assert!(left.compare(&right, c).unwrap().is_lt())),
        4
    );
    let before = (c.work_used(), c.output_used());
    assert_eq!(show(&x, c), "abc");
    assert_eq!(
        (c.work_used() - before.0, c.output_used() - before.1),
        (1 + 3, 3)
    );
    // The same construction charges the same work, whatever the limits.
    let mut charges = Vec::new();
    for limits in [Limits::new(), wide()] {
        let c = &mut context(limits);
        let x = symbol("x", c);
        let y = symbol("y", c);
        let pair = sum(&[y, x.clone()], c);
        let before = c.work_used();
        let squared = power(&pair, 2, c);
        let scaled = product(&[squared, x], c);
        charges.push(c.work_used() - before);
        drop(scaled);
    }
    assert_eq!(charges[0], charges[1]);
}

// A display charges its output before it writes it, and a display that fails
// returns no text. For a term of each shape, a number, a symbol, a power, a
// product and a sum, the display passes when `max_output_bytes` is exactly
// its bytes and charges that output, and one byte less fails with
// `ResourceLimit` naming `max_output_bytes` and returns no text.
#[test]
fn a_display_beyond_max_output_bytes_returns_no_text() {
    let c = &mut context(Limits::new().with_max_output_bytes(4));
    let x = symbol("x", c);
    let y = symbol("y", c);
    let pair = sum(&[x, y], c);
    let error = pair.display(c).unwrap_err();
    assert_limit(&error, LimitField::OutputBytes);
    assert!(c.output_used() <= 4);

    let c = &mut context(Limits::new());
    let x = symbol("x", c);
    let y = symbol("y", c);
    let shapes = [
        (TermKind::Number, rational(-3, 4, c), "-3/4"),
        (TermKind::Symbol, symbol("abc", c), "abc"),
        (TermKind::Power, power(&x, -2, c), "x^(-2)"),
        (
            TermKind::Product,
            product(&[integer(2, c), x.clone(), y.clone()], c),
            "2*x*y",
        ),
        (TermKind::Sum, sum(&[integer(1, c), x, y], c), "1 + x + y"),
    ];
    for (kind, term, text) in shapes {
        assert_eq!(term.kind(), kind, "{text}");
        let bytes = text.len() as u64;
        let exact = &mut context(Limits::new().with_max_output_bytes(bytes));
        assert_eq!(show(&term, exact), text);
        assert_eq!(exact.output_used(), bytes, "{text}");
        let short = &mut context(Limits::new().with_max_output_bytes(bytes - 1));
        let error = term.display(short).unwrap_err();
        assert_limit(&error, LimitField::OutputBytes);
        assert!(short.output_used() < bytes, "{text}");
    }
}

// ---------------------------------------------------------------------------
// Symbols and reserved names

// `pi` and `i` name constants and `undefined` is not a term, so none of the
// three is a symbol; names that only resemble them are.
#[test]
fn reserved_names_are_unsupported() {
    let c = &mut default_context();
    for name in ["pi", "i", "undefined"] {
        let before = c.work_used();
        let error = Term::symbol(name, c).unwrap_err();
        assert_fault(&error, FaultKind::Unsupported);
        assert_eq!(error.span(), Span::new(0, name.len()));
        assert_eq!(c.work_used(), before);
    }
    for name in ["p", "ii", "pi2", "_i", "undefined_", "Pi", "I"] {
        assert_eq!(Term::symbol(name, c).unwrap().as_symbol(), Some(name));
    }
}

// A symbol name is an ASCII letter or `_` followed by ASCII letters, digits
// and `_`; another name fails with Syntax and the span of its first
// character that the form does not allow.
#[test]
fn symbol_names_are_identifiers() {
    let c = &mut default_context();
    let cases = [
        ("", (0, 0)),
        ("1x", (0, 1)),
        ("x-y", (1, 2)),
        ("x y", (1, 2)),
        ("\u{e9}", (0, 2)),
        ("x\u{3b8}", (1, 3)),
        ("x\u{1d465}", (1, 5)),
    ];
    for (name, (start, end)) in cases {
        let error = Term::symbol(name, c).unwrap_err();
        assert_fault(&error, FaultKind::Syntax);
        assert_eq!(error.span(), Span::new(start, end), "{name}");
    }
    for name in ["x", "_", "X1_y", "x_1", "Zz9"] {
        assert!(Term::symbol(name, c).is_ok(), "{name}");
    }
}

// ---------------------------------------------------------------------------
// The named constants

// `pi` and `i` are constants of rank 1, between the numbers and the symbols,
// ordered by the bytes of their names, so `i` comes before `pi`; each is a
// leaf that displays as its name.
#[test]
fn pi_and_i_are_constants_of_rank_one() {
    let c = &mut default_context();
    let pi = constant("pi", c);
    let i = constant("i", c);
    for (term, name) in [(&pi, "pi"), (&i, "i")] {
        assert_eq!(term.kind(), TermKind::Constant);
        assert_eq!(term.kind().rank(), 1);
        assert_eq!(term.as_constant(), Some(name));
        assert_eq!(term.as_symbol(), None);
        assert!(term.children().is_empty());
        assert_eq!(show(term, c), name);
    }
    let two = integer(2, c);
    let a = symbol("a", c);
    let x = symbol("x", c);
    let ordered = [two, i.clone(), pi.clone(), a, power(&x, 2, c)];
    for (index, left) in ordered.iter().enumerate() {
        for (other, right) in ordered.iter().enumerate() {
            let order = left.compare(right, c).unwrap();
            assert_eq!(order, index.cmp(&other), "{index} and {other}");
        }
    }
    let factors = product(&[x.clone(), pi.clone(), i.clone()], c);
    assert_eq!(show(&factors, c), "i*pi*x");
    let monomials = sum(&[x, pi, i], c);
    assert_eq!(show(&monomials, c), "i + pi + x");
}

// A constant is a leaf of one node and the bytes of its name: its node is
// checked as every node is, then one unit is charged, and a node that does
// not fit charges nothing.
#[test]
fn a_constant_is_a_leaf_of_the_bytes_of_its_name() {
    for (name, bytes) in [("pi", 2), ("i", 1)] {
        let c = &mut default_context();
        let term = constant(name, c);
        assert_eq!((term.size(), term.depth()), (1, 1));
        assert_eq!(term.storage(), Storage::new(1, bytes));
        assert_eq!(c.work_used(), 1);
        let full = &mut context(Limits::new().with_max_nodes(0));
        let error = Term::constant(name, full).unwrap_err();
        assert_limit(&error, LimitField::Nodes);
        assert_eq!(full.work_used(), 0);
        let short = &mut context(Limits::new().with_max_storage_bytes(bytes - 1));
        let error = Term::constant(name, short).unwrap_err();
        assert_limit(&error, LimitField::StorageBytes);
        assert_eq!(short.work_used(), 0);
    }
}

// `undefined` is not a term: neither a symbol nor a constant. `pi` and `i`
// are still no symbols, only constants, and no other name is a constant;
// a name not of the form of a symbol name fails with Syntax. No failure
// charges.
#[test]
fn the_reserved_name_undefined_is_not_a_term() {
    let c = &mut default_context();
    for name in ["undefined", "e", "Pi", "I", "ii", "pi2"] {
        let error = Term::constant(name, c).unwrap_err();
        assert_fault(&error, FaultKind::Unsupported);
        assert_eq!(error.span(), Span::new(0, name.len()), "{name}");
    }
    for name in ["undefined", "pi", "i"] {
        let error = Term::symbol(name, c).unwrap_err();
        assert_fault(&error, FaultKind::Unsupported);
    }
    for (name, (start, end)) in [("", (0, 0)), ("1i", (0, 1)), ("p i", (1, 2))] {
        let error = Term::constant(name, c).unwrap_err();
        assert_fault(&error, FaultKind::Syntax);
        assert_eq!(error.span(), Span::new(start, end), "{name:?}");
    }
    assert_eq!(c.work_used(), 0);
}

// $i \cdot i = -1$, and $i^n$ reduces by $n \bmod 4$: each of the four
// classes, with positive and negative exponents, $i^{-3} = i$ among them,
// as a power and as a product. $-i$ is only ever the product $(-1) \cdot i$.
#[test]
fn powers_of_i_reduce_modulo_four() {
    let c = &mut default_context();
    let i = constant("i", c);
    assert_eq!(show(&product(&[i.clone(), i.clone()], c), c), "-1");
    for (exponent, expected) in [
        (4, "1"),
        (-4, "1"),
        (8, "1"),
        (5, "i"),
        (-3, "i"),
        (1, "i"),
        (6, "-1"),
        (-2, "-1"),
        (2, "-1"),
        (7, "-i"),
        (-1, "-i"),
        (3, "-i"),
    ] {
        let raised = power(&i, exponent, c);
        assert_eq!(show(&raised, c), expected, "i^{exponent}");
        let factors: Vec<Term> = (0..exponent.unsigned_abs())
            .map(|_| {
                if exponent < 0 {
                    power(&i, -1, c)
                } else {
                    i.clone()
                }
            })
            .collect();
        let multiplied = product(&factors, c);
        assert!(equal(&multiplied, &raised, c), "i^{exponent} as a product");
    }
    for minus_i in [
        power(&i, 3, c),
        i.negate(c).unwrap(),
        product(&[integer(-1, c), i.clone()], c),
    ] {
        let (coefficient, factors) = minus_i.as_product().unwrap();
        assert_eq!(coefficient, &Rational::from(-1_i64));
        assert_eq!(factors.len(), 1);
        assert!(equal(&factors[0], &i, c));
    }
    let x = symbol("x", c);
    let two_i_x = product(&[integer(2, c), i.clone(), x.clone(), i.clone()], c);
    assert_eq!(show(&two_i_x, c), "-2*x");
    let squared = power(&product(&[integer(2, c), i.clone()], c), 2, c);
    assert_eq!(show(&squared, c), "-4");
    // The total of the exponents of i is checked before it is reduced: $i i$
    // under a `max_exponent` of 1 and $i i i i$ under 3 fail.
    let one = &mut context(Limits::new().with_max_exponent(1));
    let error = Term::product(&[i.clone(), i.clone()], one).unwrap_err();
    assert_limit(&error, LimitField::Exponent);
    let three = &mut context(Limits::new().with_max_exponent(3));
    let fourth = [i.clone(), i.clone(), i.clone(), i];
    let error = Term::product(&fourth, three).unwrap_err();
    assert_limit(&error, LimitField::Exponent);
}

// The exponents of the factors of one constant add whatever their signs:
// $\pi \cdot \pi^{-1} = 1$ and $\pi^2 \pi^{-3} = \pi^{-1}$, while
// $x x^{-1}$ keeps both factors. Only the total is checked against
// `max_exponent`, so $\pi^{4000} \pi^{4000} \pi^{-4000} = \pi^{4000}$ under the
// default limit 4096, while $\pi^{4000} \pi^{4000}$ fails.
#[test]
fn exponents_of_a_constant_merge_whatever_their_signs() {
    let c = &mut default_context();
    let pi = constant("pi", c);
    let x = symbol("x", c);
    let inverse = power(&pi, -1, c);
    assert_eq!(show(&product(&[pi.clone(), inverse.clone()], c), c), "1");
    let squared = power(&pi, 2, c);
    let cube = power(&pi, -3, c);
    assert_eq!(show(&product(&[squared, cube], c), c), "pi^(-1)");
    let x_inverse = power(&x, -1, c);
    assert_eq!(show(&product(&[x, x_inverse], c), c), "x*x^(-1)");
    let up = power(&pi, 4000, c);
    let down = power(&pi, -4000, c);
    let merged = product(&[up.clone(), up.clone(), down], c);
    assert_eq!(show(&merged, c), "pi^4000");
    let error = Term::product(&[up.clone(), up], c).unwrap_err();
    assert_limit(&error, LimitField::Exponent);
    // A power operand is checked as it is taken, a constant base included:
    // $\pi^{5000}$, built under a larger limit, fails under the default one
    // although its total with $\pi^{-4000}$ is within it.
    let wide = &mut context(Limits::new().with_max_exponent(1 << 20));
    let large = power(&pi, 5000, wide);
    let back = power(&pi, -4000, c);
    let error = Term::product(&[large, back], c).unwrap_err();
    assert_limit(&error, LimitField::Exponent);
    let amount = error.exceeded().map(|limit| limit.amount());
    assert_eq!(amount, Some(LimitAmount::Required(5000)));
}

// The rule of a power of a power holds for constants as for any base:
// $1/(1/\pi)$ is $(\pi^{-1})^{-1}$, not $\pi$, and keeps the base $\pi^{-1}$
// in $N$, though never $\pi$ itself.
#[test]
fn powers_of_constant_powers_follow_the_power_rule() {
    let c = &mut default_context();
    let pi = constant("pi", c);
    let one = integer(1, c);
    let inverse = one.divide(&pi, c).unwrap();
    let again = one.divide(&inverse, c).unwrap();
    assert_eq!(show(&again, c), "(pi^(-1))^(-1)");
    assert!(!equal(&again, &pi, c));
    assert!(again.has_negative_power());
    let bases = again.negative_bases(c).unwrap();
    assert_eq!(bases.len(), 1);
    assert!(equal(&bases[0], &inverse, c));
}

// `has_negative_power` reads N: a negative power of a constant, an exact
// number other than 0, holds no base, so `pi^(-1)` has none while `x^(-1)`
// has one. So a constant leaves no witness: $\pi^0 = 1$,
// $(\pi^{-1})^0 = 1$ and $0 \cdot \pi^{-1} = 0$.
#[test]
fn a_negative_power_of_a_nonzero_constant_is_not_a_negative_power() {
    let c = &mut default_context();
    let pi = constant("pi", c);
    let x = symbol("x", c);
    let inverse = power(&pi, -1, c);
    assert!(!inverse.has_negative_power());
    assert!(inverse.negative_bases(c).unwrap().is_empty());
    assert!(power(&x, -1, c).has_negative_power());
    let pi_x = product(&[inverse.clone(), x.clone()], c);
    assert!(!pi_x.has_negative_power());
    for (term, expected) in [
        (power(&pi, 0, c), "1"),
        (power(&inverse, 0, c), "1"),
        (product(&[integer(0, c), inverse.clone()], c), "0"),
        (product(&[integer(0, c), inverse, x], c), "0"),
    ] {
        assert_eq!(show(&term, c), expected);
    }
}

// Built with the term constructors alone, a canonical form can hide a point
// where a call of its input is undefined: a call is an atom whose domain adds
// no base to N, so $0 \cdot \log x$ and $\log x - \log x$ are 0 and
// $(\log x)^0$ is 1, each defined at $x = 0$, and `has_negative_power` is
// false for $\log x$. A base inside the arguments of a call is in N as every
// base: $0 \cdot \sin(x^{-1})$ keeps the witness $0 \cdot x^{-1}$.
#[test]
fn a_canonical_form_can_hide_a_point_where_a_call_is_undefined() {
    let c = &mut default_context();
    let x = symbol("x", c);
    let log = call("log", std::slice::from_ref(&x), c);
    assert!(!log.has_negative_power());
    let negated = product(&[integer(-1, c), log.clone()], c);
    for (term, expected) in [
        (product(&[integer(0, c), log.clone()], c), "0"),
        (sum(&[log.clone(), negated], c), "0"),
        (power(&log, 0, c), "1"),
    ] {
        assert_eq!(show(&term, c), expected);
    }
    let inverse = power(&x, -1, c);
    let sine = call("sin", &[inverse], c);
    let hidden = product(&[integer(0, c), sine], c);
    assert_eq!(show(&hidden, c), "0*x^(-1)");
    assert!(hidden.has_negative_power());
}

// ---------------------------------------------------------------------------
// Calls and the rules of the call constructor

// A call is an atom of sums, products and powers: a core of a sum and a base
// of a power, merged as one with every equal call, and never entered,
// distributed over or expanded. With $f = \sin(x + y)$: $f + 2f = 3f$,
// $f - f = 0$, $f f^2 = f^3$, $(2f)^2 = 4f^2$, $x f$ keeps the argument
// $x + y$ as it is, and $f / f$ keeps both factors, as $x / x$ does, with $f$
// in $N$. Calls built from equal canonical arguments are one call, the
// arguments keep their given order, and a call comes after the constants and
// the symbols and before the powers, by its head name and then its
// arguments. An implementation that compared calls by their head names alone
// would give $2 \sin x$ for $\sin x + \sin y$, and one that entered a call
// would merge the argument $x + y$ of $f$ with the monomials $x$ and $y$
// beside it.
#[test]
fn a_call_is_an_atom_of_sums_products_and_powers() {
    let c = &mut default_context();
    let x = symbol("x", c);
    let y = symbol("y", c);
    let pair = sum(&[x.clone(), y.clone()], c);
    let f = call("sin", std::slice::from_ref(&pair), c);
    assert_call(&f, "sin", std::slice::from_ref(&pair), c);
    assert_eq!(f.kind().rank(), 3);
    assert_eq!(show(&f, c), "sin(x + y)");
    let root = call("rootn", &[y.clone(), x.clone()], c);
    assert_call(&root, "rootn", &[y.clone(), x.clone()], c);
    assert_eq!(show(&root, c), "rootn(y, x)");

    let two_f = product(&[integer(2, c), f.clone()], c);
    assert_eq!(show(&two_f, c), "2*sin(x + y)");
    let total = sum(&[f.clone(), two_f.clone()], c);
    assert_eq!(show(&total, c), "3*sin(x + y)");
    let (coefficient, factors) = total.as_product().unwrap();
    assert_eq!(coefficient, &Rational::from(3_i64));
    assert_eq!(factors.len(), 1);
    assert!(equal(&factors[0], &f, c));
    let zero = f.subtract(&f, c).unwrap();
    assert_eq!(zero.as_number(), Some(&Rational::from(0_i64)));
    let monomials = sum(&[f.clone(), y.clone(), x.clone()], c);
    assert_eq!(show(&monomials, c), "x + y + sin(x + y)");
    let (_, coefficients, cores) = monomials.as_sum().unwrap();
    assert_eq!(coefficients.len(), 3);
    assert!(equal(&cores[2], &f, c));

    let cube = product(&[f.clone(), power(&f, 2, c)], c);
    assert_eq!(show(&cube, c), "sin(x + y)^3");
    let (base, exponent) = cube.as_power().unwrap();
    assert!(equal(base, &f, c));
    assert_eq!(exponent, 3);
    assert!(equal(&cube, &power(&f, 3, c), c));
    assert_eq!(show(&power(&two_f, 2, c), c), "4*sin(x + y)^2");
    let scaled = product(&[f.clone(), x.clone()], c);
    assert_eq!(show(&scaled, c), "x*sin(x + y)");
    let (_, factors) = scaled.as_product().unwrap();
    assert_call(&factors[1], "sin", std::slice::from_ref(&pair), c);
    let ratio = f.divide(&f, c).unwrap();
    assert_eq!(show(&ratio, c), "sin(x + y)*sin(x + y)^(-1)");
    let bases = ratio.negative_bases(c).unwrap();
    assert_eq!(bases.len(), 1);
    assert!(equal(&bases[0], &f, c));
    let shifted = sum(&[integer(1, c), f.clone()], c);
    let square = power(&shifted, 2, c);
    assert_eq!(square.kind(), TermKind::Power);
    assert_eq!(show(&square, c), "(1 + sin(x + y))^2");

    let doubled = sum(&[x.clone(), x.clone()], c);
    let two_x = product(&[integer(2, c), x.clone()], c);
    let first = call("cos", &[doubled], c);
    let second = call("cos", &[two_x], c);
    assert!(equal(&first, &second, c));
    assert_eq!(show(&product(&[first, second], c), c), "cos(2*x)^2");
    let sines = sum(
        &[
            call("sin", std::slice::from_ref(&x), c),
            call("sin", std::slice::from_ref(&y), c),
        ],
        c,
    );
    assert_eq!(show(&sines, c), "sin(x) + sin(y)");

    let ordered = [
        constant("pi", c),
        x.clone(),
        call("cos", std::slice::from_ref(&x), c),
        call("sin", std::slice::from_ref(&x), c),
        call("sin", std::slice::from_ref(&y), c),
        power(&x, 2, c),
    ];
    for (index, left) in ordered.iter().enumerate() {
        for (other, right) in ordered.iter().enumerate() {
            let order = left.compare(right, c).unwrap();
            assert_eq!(order, index.cmp(&other), "{index} and {other}");
        }
    }
}

// The factors and the monomials that a rule gives return to the merging work
// list of the product or the sum that holds them. In a product, the powers of
// roots and of $i$: with $s = \sqrt{x}$, $s s y = x y$, $s s x^2 = x^3$ and
// $s s x^{-1} = x x^{-1}$, the returned $x$ merging by its key;
// $\sqrt{x + y} \cdot 3 \cdot \sqrt{x + y} = 3x + 3y$;
// $i \sqrt{-1} = i i = -1$ and $\sqrt{2i} \sqrt{2i} i = 2 i i = -2$; and a
// returned root starts another round, so $\sqrt{\sqrt{x}}^4 = x$ as a
// product of four factors. The results of the call constructor are operands
// as any other: $2 \sin(-x) = -2 \sin x$, $\sin(x - y) + \sin(y - x) = 0$,
// $\arccos(-x) + \arccos x = \pi$, $\mathrm{rootn}(-4, 4) - 1 = i$ and
// $\sqrt{-12} \sqrt{12} = 12 i$. An implementation that put the factors of a
// rule beside the merged ones, without merging them again, would give the two
// factors $x$ and $x^2$ for $s s x^2$.
#[test]
fn rule_results_return_to_the_merging_worklist() {
    let c = &mut default_context();
    let x = symbol("x", c);
    let y = symbol("y", c);
    let i = constant("i", c);
    let s = call("sqrt", std::slice::from_ref(&x), c);
    let pair = sum(&[x.clone(), y.clone()], c);
    let r = call("sqrt", &[pair], c);
    let minus_one = integer(-1, c);
    let t = call("sqrt", &[product(&[integer(2, c), i.clone()], c)], c);
    let u = call("sqrt", std::slice::from_ref(&s), c);
    let cases = [
        (product(&[s.clone(), s.clone(), y.clone()], c), "x*y"),
        (product(&[power(&x, 2, c), s.clone(), s.clone()], c), "x^3"),
        (
            product(&[s.clone(), power(&x, -1, c), s.clone()], c),
            "x*x^(-1)",
        ),
        (product(&[r.clone(), integer(3, c), r], c), "3*x + 3*y"),
        (
            product(
                &[i.clone(), call("sqrt", std::slice::from_ref(&minus_one), c)],
                c,
            ),
            "-1",
        ),
        (product(&[t.clone(), t, i.clone()], c), "-2"),
        (product(&[u.clone(), u.clone(), u.clone(), u], c), "x"),
        (
            product(&[integer(2, c), call("sin", &[x.negate(c).unwrap()], c)], c),
            "-2*sin(x)",
        ),
        (
            sum(
                &[
                    call("sin", &[x.subtract(&y, c).unwrap()], c),
                    call("sin", &[y.subtract(&x, c).unwrap()], c),
                ],
                c,
            ),
            "0",
        ),
        (
            sum(
                &[
                    call("acos", &[x.negate(c).unwrap()], c),
                    call("acos", std::slice::from_ref(&x), c),
                ],
                c,
            ),
            "pi",
        ),
        (
            sum(
                &[
                    call("rootn", &[integer(-4, c), integer(4, c)], c),
                    minus_one,
                ],
                c,
            ),
            "i",
        ),
        (
            product(
                &[
                    call("sqrt", &[integer(-12, c)], c),
                    call("sqrt", &[integer(12, c)], c),
                ],
                c,
            ),
            "12*i",
        ),
    ];
    for (term, text) in &cases {
        assert_eq!(show(term, c), *text);
    }
    let kept = product(&[x.clone(), power(&x, -1, c)], c);
    assert!(equal(&cases[2].0, &kept, c));
    let (coefficient, factors) = cases[0].0.as_product().unwrap();
    assert_eq!(coefficient, &Rational::from(1_i64));
    assert_eq!(factors.len(), 2);
    assert!(equal(&factors[0], &x, c));
    assert!(equal(&factors[1], &y, c));
}

// For a literal degree $n$ and $k \ge n$, a power of a root reduces by the
// degree,
// $(\sqrt[n]{u})^k = u^{\lfloor k/n \rfloor} (\sqrt[n]{u})^{k \bmod n}$,
// the same as a power and as a product of $k$ factors: with $s = \sqrt{x}$
// and $r = \mathrm{rootn}(x, 3)$, $s^2 = x$, $s^5 = x^2 s$, $r^6 = x^2$,
// $r^7 = x^2 r$ and $(r^2)^2 = x r$, while $r^2$ stays;
// $\sqrt{2}^2 = 2$, $\sqrt{2}^3 = 2 \sqrt{2}$ and
// $\mathrm{rootn}(-8, 3)^3 = -8$. The degree is read from the canonical
// argument, so $\mathrm{rootn}(x, 1 + 2)^3 = x$, and a root whose degree is a
// symbol is not reduced. The radicand returns with the bases it holds:
// $\sqrt{x^{-1}}^2 = x^{-1}$ and $\sqrt{0 \cdot x^{-1}}^2 = 0 \cdot x^{-1}$;
// and with its content and its ones: $\sqrt{2x + 2y}^2 = 2x + 2y$,
// $\sqrt{2x + 2y}^4 = 4 (x + y)^2$, $\sqrt{-x - y}^2 = -x - y$ and
// $\sqrt{y (x^{-1})^0}^4 = y^2 (x^{-1})^0$. An implementation that dropped
// the content would give $x + y$ for the first and the third, one that did
// not raise it $2 (x + y)^2$ for the second, and one that kept the one as an
// item its square.
#[test]
fn powers_of_roots_reduce_by_the_degree() {
    let c = &mut default_context();
    let x = symbol("x", c);
    let n = symbol("n", c);
    let s = call("sqrt", std::slice::from_ref(&x), c);
    let r = call("rootn", &[x.clone(), integer(3, c)], c);
    let two = call("sqrt", &[integer(2, c)], c);
    let minus_eight = call("rootn", &[integer(-8, c), integer(3, c)], c);
    let cases = [
        (&s, 1, "sqrt(x)"),
        (&s, 2, "x"),
        (&s, 3, "x*sqrt(x)"),
        (&s, 5, "x^2*sqrt(x)"),
        (&r, 2, "rootn(x, 3)^2"),
        (&r, 3, "x"),
        (&r, 5, "x*rootn(x, 3)^2"),
        (&r, 6, "x^2"),
        (&r, 7, "x^2*rootn(x, 3)"),
        (&two, 2, "2"),
        (&two, 3, "2*sqrt(2)"),
        (&minus_eight, 3, "-8"),
    ];
    for (root, exponent, text) in cases {
        let raised = power(root, exponent, c);
        assert_eq!(show(&raised, c), text, "{} to {exponent}", show(root, c));
        let factors = vec![root.clone(); usize::try_from(exponent).unwrap()];
        let multiplied = product(&factors, c);
        assert!(equal(&multiplied, &raised, c), "{text} as a product");
    }
    let squared = power(&r, 2, c);
    assert_eq!(show(&power(&squared, 2, c), c), "x*rootn(x, 3)");
    let sum_degree = sum(&[integer(1, c), integer(2, c)], c);
    let same = call("rootn", &[x.clone(), sum_degree], c);
    assert!(equal(&same, &r, c));
    assert!(equal(&power(&same, 3, c), &x, c));
    let symbolic = call("rootn", &[x.clone(), n], c);
    let kept = power(&symbolic, 5, c);
    assert_eq!(kept.kind(), TermKind::Power);
    assert_eq!(show(&kept, c), "rootn(x, n)^5");
    let inverse = power(&x, -1, c);
    let reciprocal = call("sqrt", std::slice::from_ref(&inverse), c);
    let back = power(&reciprocal, 2, c);
    assert!(equal(&back, &inverse, c));
    assert!(back.has_negative_power());
    let witness = inverse.subtract(&inverse, c).unwrap();
    let root = call("sqrt", std::slice::from_ref(&witness), c);
    assert_eq!(show(&root, c), "sqrt(0*x^(-1))");
    assert!(equal(&power(&root, 2, c), &witness, c));
    // A sum returns with its content raised to the power, and a one among
    // the factors of a product returns as the one:
    // $\sqrt{u}^{2j} = u^j$ for $u = 2x + 2y$, whose content is 2, for
    // $u = -x - y$, whose content is $-1$, and for $u = y (x^{-1})^0$.
    let y = symbol("y", c);
    let scaled = sum(&[times(2, 1, &x, c), times(2, 1, &y, c)], c);
    let negated = sum(&[x.negate(c).unwrap(), y.negate(c).unwrap()], c);
    let one = power(&inverse, 0, c);
    let held = product(&[y.clone(), one], c);
    let cases = [
        (&scaled, 2, "2*x + 2*y"),
        (&scaled, 4, "4*(x + y)^2"),
        (&negated, 2, "-x - y"),
        (&held, 4, "y^2*(x^(-1))^0"),
    ];
    for (radicand, exponent, text) in cases {
        let root = call("sqrt", std::slice::from_ref(radicand), c);
        let expected = power(radicand, exponent / 2, c);
        let raised = power(&root, exponent, c);
        assert!(equal(&raised, &expected, c), "{text} as a power");
        assert_eq!(show(&raised, c), text);
        let factors = vec![root.clone(); usize::try_from(exponent).unwrap()];
        let multiplied = product(&factors, c);
        assert!(equal(&multiplied, &expected, c), "{text} as a product");
    }
}

// A negative power of a root is not reduced, so the root stays in $N$: with
// $s = \sqrt{x}$, $s^{-2}$ stays a power of $s$, $s^{-1} s^{-1} = s^{-2}$,
// $s s^{-1}$ keeps both factors, $s^2 s^{-2} = x s^{-2}$, and
// $\sqrt{2}^{-2}$ and $\mathrm{rootn}(x, 3)^{-6}$ stay as they are. An
// implementation that reduced the negative powers as well would give
// $x^{-1}$ for $s^{-2}$ and $1/2$ for $\sqrt{2}^{-2}$, which lose the root
// from $N$.
#[test]
fn powers_of_roots_apply_only_to_positive_exponents() {
    let c = &mut default_context();
    let x = symbol("x", c);
    let s = call("sqrt", std::slice::from_ref(&x), c);
    let two = call("sqrt", &[integer(2, c)], c);
    let r = call("rootn", &[x.clone(), integer(3, c)], c);
    let inverse = power(&s, -1, c);
    let cases = [
        (power(&s, -2, c), "sqrt(x)^(-2)"),
        (
            product(&[inverse.clone(), inverse.clone()], c),
            "sqrt(x)^(-2)",
        ),
        (
            product(&[s.clone(), inverse.clone()], c),
            "sqrt(x)*sqrt(x)^(-1)",
        ),
        (
            product(&[power(&s, 2, c), power(&s, -2, c)], c),
            "x*sqrt(x)^(-2)",
        ),
        (s.divide(&s, c).unwrap(), "sqrt(x)*sqrt(x)^(-1)"),
        (power(&two, -2, c), "sqrt(2)^(-2)"),
        (power(&r, -6, c), "rootn(x, 3)^(-6)"),
    ];
    for (term, text) in &cases {
        assert_eq!(show(term, c), *text);
        assert!(term.has_negative_power(), "{text}");
    }
    for (term, root) in [(&cases[0].0, &s), (&cases[5].0, &two), (&cases[6].0, &r)] {
        let (base, exponent) = term.as_power().unwrap();
        assert!(equal(base, root, c));
        assert!(exponent < 0);
        let bases = term.negative_bases(c).unwrap();
        assert_eq!(bases.len(), 1);
        assert!(equal(&bases[0], root, c));
    }
    assert!(!equal(&cases[0].0, &power(&x, -1, c), c));
    assert_eq!(cases[5].0.as_number(), None);
}

// The seven examples at the boundaries of the rules. With $s = \sqrt{x}$,
// $s s s s$ and $(s s)(s s)$ are both $x^2$; $\mathrm{rootn}(0, n)$ stays for
// a symbol $n$, since the fixed points of a root need a literal degree;
// $\cos(x^{-1} - x^{-1})$ stays $\cos(0 \cdot x^{-1})$, since a zero witness
// matches no value table, and keeps $x$ in $N$; $\pi \pi^{-1} = 1$;
// $\sin(x - y) + \sin(y - x) = 0$ by parity; $\arcsin \pi$ is a call; and
// $\lvert -\lvert x \rvert \rvert = \lvert x \rvert$. An implementation that
// reduced only the exponent equal to the degree, $s^2 = x$, would give $s^4$
// for $s s s s$ and $x^2$ for $(s s)(s s)$; one that read the fixed points for
// every degree would give 0 for $\mathrm{rootn}(0, n)$; one that took the
// witness for 0 would give 1 for the cosine and lose $x$; and one without
// parity would keep $\sin(x - y) + \sin(-x + y)$.
#[test]
fn rule_boundary_examples_hold() {
    let c = &mut default_context();
    let x = symbol("x", c);
    let y = symbol("y", c);
    let n = symbol("n", c);
    let pi = constant("pi", c);
    let s = call("sqrt", std::slice::from_ref(&x), c);
    let flat = product(&[s.clone(), s.clone(), s.clone(), s.clone()], c);
    let pair = product(&[s.clone(), s.clone()], c);
    let grouped = product(&[pair.clone(), pair], c);
    let square = power(&x, 2, c);
    for term in [&flat, &grouped] {
        assert_eq!(show(term, c), "x^2");
        assert!(equal(term, &square, c));
    }

    let zero = integer(0, c);
    let root = call("rootn", &[zero.clone(), n.clone()], c);
    assert_call(&root, "rootn", &[zero, n], c);
    assert_eq!(show(&root, c), "rootn(0, n)");

    let inverse = power(&x, -1, c);
    let witness = inverse.subtract(&inverse, c).unwrap();
    assert_eq!(show(&witness, c), "0*x^(-1)");
    let cosine = call("cos", std::slice::from_ref(&witness), c);
    assert_call(&cosine, "cos", &[witness], c);
    assert_eq!(show(&cosine, c), "cos(0*x^(-1))");
    let bases = cosine.negative_bases(c).unwrap();
    assert_eq!(bases.len(), 1);
    assert!(equal(&bases[0], &x, c));

    let one = product(&[pi.clone(), power(&pi, -1, c)], c);
    assert_eq!(one.as_number(), Some(&Rational::from(1_i64)));

    let left = call("sin", &[x.subtract(&y, c).unwrap()], c);
    let right = call("sin", &[y.subtract(&x, c).unwrap()], c);
    assert_eq!(
        texts(&[left.clone(), right.clone()], c),
        ["sin(x - y)", "-sin(x - y)"]
    );
    let total = sum(&[left, right], c);
    assert_eq!(total.as_number(), Some(&Rational::from(0_i64)));

    let arcsine = call("asin", std::slice::from_ref(&pi), c);
    assert_call(&arcsine, "asin", &[pi], c);
    assert_eq!(show(&arcsine, c), "asin(pi)");

    let modulus = call("abs", std::slice::from_ref(&x), c);
    let outer = call("abs", &[modulus.negate(c).unwrap()], c);
    assert!(equal(&outer, &modulus, c));
    assert_eq!(show(&outer, c), "abs(x)");
}

// The name is checked first and the number of arguments next, before any
// argument: a name that the registry does not hold, the names `pi`, `i` and
// `undefined` included, fails with Syntax and the span of the whole name, a
// name not of the form of a symbol name with the span of its first character
// that the form does not allow, and a number of arguments other than the
// arity fails with Syntax without a span, also when an argument is outside
// the domain, as in $\log(0, 1)$. The names are looked up by their bytes, so
// `Sin`, `sqrt_` and `exp_` are no functions, and no check charges. An
// implementation that checked the domain before the number of arguments
// would give OutsideDomain for $\log(0, 1)$ and $\mathrm{rootn}(x, 0, 1)$.
#[test]
fn unknown_names_and_wrong_arities_fail_with_syntax_before_the_domain() {
    let c = &mut default_context();
    let x = symbol("x", c);
    let zero = integer(0, c);
    let one = integer(1, c);
    let two = integer(2, c);
    let three = integer(3, c);
    for name in [
        "f",
        "foo",
        "sinh",
        "Sin",
        "SQRT",
        "sqrt_",
        "ln",
        "root",
        "pi",
        "i",
        "undefined",
        "e",
        "exp_",
    ] {
        for arguments in [vec![x.clone()], vec![zero.clone()], vec![]] {
            let (error, work) = call_error(name, &arguments, c);
            assert_fault(&error, FaultKind::Syntax);
            assert_eq!(error.span(), Span::new(0, name.len()), "{name}");
            assert_eq!(work, 0, "{name}");
        }
    }
    for (name, (start, end)) in [
        ("", (0, 0)),
        ("1sin", (0, 1)),
        ("s-in", (1, 2)),
        ("sin ", (3, 4)),
        ("s\u{e9}n", (1, 3)),
    ] {
        let (error, work) = call_error(name, std::slice::from_ref(&x), c);
        assert_fault(&error, FaultKind::Syntax);
        assert_eq!(error.span(), Span::new(start, end), "{name:?}");
        assert_eq!(work, 0, "{name:?}");
    }
    for (name, arguments) in [
        ("sin", vec![]),
        ("sin", vec![x.clone(), x.clone()]),
        ("log", vec![zero.clone(), one.clone()]),
        ("asin", vec![two.clone(), two.clone()]),
        ("abs", vec![]),
        ("rootn", vec![x.clone()]),
        ("rootn", vec![zero.clone()]),
        ("rootn", vec![x.clone(), zero.clone(), one.clone()]),
        ("sqrt", vec![x.clone(), two.clone()]),
    ] {
        let (error, work) = call_error(name, &arguments, c);
        assert_fault(&error, FaultKind::Syntax);
        assert_eq!(error.span(), None, "{name}");
        assert_eq!(work, 0, "{name}");
    }
    let (error, _) = call_error("log", std::slice::from_ref(&zero), c);
    assert_fault(&error, FaultKind::OutsideDomain);
    let (error, _) = call_error("rootn", &[x.clone(), zero], c);
    assert_fault(&error, FaultKind::OutsideDomain);
    for name in [
        "sin", "cos", "tan", "asin", "acos", "atan", "exp", "log", "sqrt", "abs",
    ] {
        let term = call(name, std::slice::from_ref(&x), c);
        assert_call(&term, name, std::slice::from_ref(&x), c);
    }
    let root = call("rootn", &[x.clone(), three.clone()], c);
    assert_call(&root, "rootn", &[x, three], c);
}

// The degree of `rootn` is read by its canonical form and checked by the
// class of its value: 0, a negative integer, a rational that is not an
// integer, $\pi$ and $i$ fail with OutsideDomain without a span, before the
// size of the degree and before any rule on the operand, so
// $\mathrm{rootn}(0, 0)$ and $\mathrm{rootn}(1, -1)$ fail although 0 and 1 are
// fixed points of every root, and $\mathrm{rootn}(x, -5000)$ fails with
// OutsideDomain under the default `max_exponent`. Any other degree that is
// not a number builds the call: a symbol, a sum, $-i$, $2 \pi$, a power and a
// zero witness. No check charges. An implementation that checked the size
// before the class would give ResourceLimit for $\mathrm{rootn}(x, -5000)$,
// and one that read the degree as an exponent would reject the symbol $n$.
#[test]
fn rootn_degrees_outside_the_positive_integers_fail() {
    let c = &mut default_context();
    let x = symbol("x", c);
    let y = symbol("y", c);
    let n = symbol("n", c);
    let pi = constant("pi", c);
    let i = constant("i", c);
    let degrees = [
        integer(0, c),
        integer(-1, c),
        integer(-2, c),
        rational(1, 2, c),
        rational(-7, 3, c),
        pi.clone(),
        i.clone(),
        integer(-5000, c),
        sum(&[integer(1, c), integer(-1, c)], c),
    ];
    let operands = [x.clone(), integer(0, c), integer(1, c), integer(-4, c)];
    for degree in &degrees {
        for operand in &operands {
            let (error, work) = call_error("rootn", &[operand.clone(), degree.clone()], c);
            let text = show(degree, c);
            assert_fault(&error, FaultKind::OutsideDomain);
            assert_eq!(error.span(), None, "{text}");
            assert_eq!(work, 0, "{text}");
        }
    }
    let inverse = power(&y, -1, c);
    let others = [
        n.clone(),
        sum(&[n.clone(), integer(1, c)], c),
        i.negate(c).unwrap(),
        times(2, 1, &pi, c),
        power(&n, 2, c),
        call("abs", &[n], c),
        inverse.subtract(&inverse, c).unwrap(),
    ];
    let texts = [
        "rootn(x, n)",
        "rootn(x, 1 + n)",
        "rootn(x, -i)",
        "rootn(x, 2*pi)",
        "rootn(x, n^2)",
        "rootn(x, abs(n))",
        "rootn(x, 0*y^(-1))",
    ];
    for (degree, text) in others.iter().zip(texts) {
        let root = call("rootn", &[x.clone(), degree.clone()], c);
        assert_call(&root, "rootn", &[x.clone(), degree.clone()], c);
        assert_eq!(show(&root, c), text);
    }
}

// A literal degree is checked as an exponent: beyond the effective bound, the
// smaller of `max_exponent` and $2^{63} - 1$, it fails with ResourceLimit
// naming `max_exponent`, with that bound as `allowed`, the degree as the
// amount, or `Bound(u64::MAX)` for a degree beyond the width of `u64`, no
// scope, and no charge. So under the default limit 4096,
// $\mathrm{rootn}(x, 4096)$ is built and $\mathrm{rootn}(x, 4097)$ fails, as
// does $\mathrm{rootn}(0, 4097)$ before its fixed point is read. `sqrt` has
// no degree argument: under a limit of 1, $\mathrm{rootn}(x, 2)$ fails while
// $\sqrt{x}$ is built; under a limit of 0, $\mathrm{rootn}(x, 1)$ fails while
// $\mathrm{rootn}(x, n)$ is built, whose degree is no number. An
// implementation that kept a bound of its own for the degree would build
// $\mathrm{rootn}(x, 4097)$ or reject $\mathrm{rootn}(x, 4096)$.
#[test]
fn rootn_degree_beyond_max_exponent_is_a_resource_limit() {
    let built = &mut context(wide().with_max_exponent(u64::MAX));
    let x = symbol("x", built);
    let n = symbol("n", built);
    let zero = integer(0, built);
    let natural = |value: u64, c: &mut Context| {
        Term::number(Rational::from(Integer::from(value)), c).unwrap()
    };
    let beyond = Term::number(
        Rational::parse_decimal("1180591620717411303424", built).unwrap(),
        built,
    )
    .unwrap();
    let largest = (1_u64 << 63) - 1;
    let failures = [
        (
            Limits::new(),
            x.clone(),
            natural(4097, built),
            4096,
            LimitAmount::Required(4097),
        ),
        (
            Limits::new(),
            zero.clone(),
            natural(4097, built),
            4096,
            LimitAmount::Required(4097),
        ),
        (
            Limits::new().with_max_exponent(2),
            x.clone(),
            natural(3, built),
            2,
            LimitAmount::Required(3),
        ),
        (
            Limits::new().with_max_exponent(1),
            x.clone(),
            natural(2, built),
            1,
            LimitAmount::Required(2),
        ),
        (
            Limits::new().with_max_exponent(0),
            x.clone(),
            natural(1, built),
            0,
            LimitAmount::Required(1),
        ),
        (
            wide().with_max_exponent(u64::MAX),
            x.clone(),
            natural(1 << 63, built),
            largest,
            LimitAmount::Required(1 << 63),
        ),
        (
            wide().with_max_exponent(u64::MAX),
            x.clone(),
            beyond,
            largest,
            LimitAmount::Bound(u64::MAX),
        ),
    ];
    for (limits, operand, degree, allowed, amount) in failures {
        let c = &mut context(limits);
        let (error, work) = call_error("rootn", &[operand, degree], c);
        assert_limit(&error, LimitField::Exponent);
        let exceeded = error.exceeded().unwrap();
        assert_eq!(exceeded.allowed(), allowed);
        assert_eq!(exceeded.amount(), amount);
        assert_eq!(exceeded.scope(), None);
        assert_eq!(error.span(), None);
        assert_eq!(work, 0);
    }
    let c = &mut default_context();
    let root = call("rootn", &[x.clone(), natural(4096, c)], c);
    assert_eq!(show(&root, c), "rootn(x, 4096)");
    let two = &mut context(Limits::new().with_max_exponent(2));
    let square = call("rootn", &[x.clone(), natural(2, two)], two);
    assert_call(&square, "sqrt", std::slice::from_ref(&x), two);
    let one = &mut context(Limits::new().with_max_exponent(1));
    assert_call(
        &call("sqrt", std::slice::from_ref(&x), one),
        "sqrt",
        std::slice::from_ref(&x),
        one,
    );
    let same = call("rootn", &[x.clone(), natural(1, one)], one);
    assert!(equal(&same, &x, one));
    let none = &mut context(Limits::new().with_max_exponent(0));
    let symbolic = call("rootn", &[x.clone(), n.clone()], none);
    assert_call(&symbolic, "rootn", &[x.clone(), n], none);
    let widest = &mut context(wide().with_max_exponent(u64::MAX));
    let root = call("rootn", &[x.clone(), natural(largest, widest)], widest);
    assert_eq!(show(&root, widest), "rootn(x, 9223372036854775807)");
}

// A literal degree 1 gives the operand, $\mathrm{rootn}(u, 1) = u$, and a
// literal degree 2 continues as the square root,
// $\mathrm{rootn}(u, 2) = \sqrt{u}$, on every operand, also when the degree is
// a sum whose canonical form is the number, as $1 + 1$; the square root then
// follows the rules of `sqrt`, so $\mathrm{rootn}(-4, 2) = 2i$ and
// $\mathrm{rootn}(9/4, 2) = 3/2$. Neither rule applies to another degree:
// $\mathrm{rootn}(x, 3)$ and $\mathrm{rootn}(x, n)$ stay calls of `rootn`.
// An implementation that kept $\mathrm{rootn}(x, 2)$ as a call of `rootn`
// would give two calls for one value, which would not merge with
// $\sqrt{x}$.
#[test]
fn rootn_of_degree_one_or_two() {
    let c = &mut default_context();
    let x = symbol("x", c);
    let y = symbol("y", c);
    let n = symbol("n", c);
    let one = integer(1, c);
    let two = integer(2, c);
    let three = integer(3, c);
    let operands = [
        x.clone(),
        sum(&[x.clone(), y.clone()], c),
        x.negate(c).unwrap(),
        power(&x, -1, c),
        integer(0, c),
        integer(-3, c),
        rational(2, 5, c),
        constant("pi", c),
        call("sin", std::slice::from_ref(&x), c),
    ];
    for operand in &operands {
        let text = show(operand, c);
        let same = call("rootn", &[operand.clone(), one.clone()], c);
        assert!(equal(&same, operand, c), "{text}");
        assert_eq!(show(&same, c), text);
        let root = call("rootn", &[operand.clone(), two.clone()], c);
        let square = call("sqrt", std::slice::from_ref(operand), c);
        assert!(equal(&root, &square, c), "{text}");
        assert_eq!(show(&root, c), show(&square, c));
    }
    let root = call("rootn", &[x.clone(), two.clone()], c);
    assert_call(&root, "sqrt", std::slice::from_ref(&x), c);
    assert_eq!(show(&root, c), "sqrt(x)");
    let pair = sum(&[one.clone(), one.clone()], c);
    let summed = call("rootn", &[x.clone(), pair], c);
    assert_call(&summed, "sqrt", std::slice::from_ref(&x), c);
    let cases = [
        (call("rootn", &[integer(-4, c), two.clone()], c), "2*i"),
        (call("rootn", &[rational(9, 4, c), two.clone()], c), "3/2"),
        (call("rootn", &[integer(5, c), one], c), "5"),
    ];
    for (term, text) in &cases {
        assert_eq!(show(term, c), *text);
    }
    let cube = call("rootn", &[x.clone(), three.clone()], c);
    assert_call(&cube, "rootn", &[x.clone(), three], c);
    let symbolic = call("rootn", &[x.clone(), n.clone()], c);
    assert_call(&symbolic, "rootn", &[x, n], c);
}

// The domain fails with OutsideDomain without a span only on the listed
// exact arguments, one of each class: $\log 0$; $\log(0 \cdot x^{-1})$, where
// a zero witness counts as 0, as it does for division; $\tan(-\pi/2)$;
// `asin` at 2 and `acos` at $-3/2$; `asin` at $2i$ and `acos` at $-i$; and
// `atan` at $i$. The domain is checked before parity, so the negative
// arguments fail as the positive ones would. No check charges, but `acos` at
// a negative number, which takes the magnitude of its numerator as
// `Integer::absolute` does. On any other argument the call is built, such as
// `asin` at $2 \pi$, whose domain is left to the function value. An
// implementation that read only the number 0 as 0 would build
// $\log(0 \cdot x^{-1})$, a call that is undefined wherever its argument is
// defined.
#[test]
fn calls_outside_their_domain_on_exact_arguments_fail() {
    let c = &mut default_context();
    let x = symbol("x", c);
    let pi = constant("pi", c);
    let i = constant("i", c);
    let inverse = power(&x, -1, c);
    let witness = inverse.subtract(&inverse, c).unwrap();
    let cases = [
        ("log", integer(0, c), false),
        ("log", witness, false),
        ("tan", times(-1, 2, &pi, c), false),
        ("asin", integer(2, c), false),
        ("acos", rational(-3, 2, c), true),
        ("asin", times(2, 1, &i, c), false),
        ("acos", i.negate(c).unwrap(), false),
        ("atan", i.clone(), false),
    ];
    let magnitude = {
        let probe = &mut default_context();
        Integer::from(-3_i64).absolute(probe).unwrap();
        probe.work_used()
    };
    for (name, argument, charged) in &cases {
        let text = show(argument, c);
        let (error, work) = call_error(name, std::slice::from_ref(argument), c);
        assert_fault(&error, FaultKind::OutsideDomain);
        assert_eq!(error.span(), None, "{name}({text})");
        let expected = if *charged { magnitude } else { 0 };
        assert_eq!(work, expected, "{name}({text})");
    }
    let multiple = times(2, 1, &pi, c);
    let arcsine = call("asin", std::slice::from_ref(&multiple), c);
    assert_call(&arcsine, "asin", &[multiple], c);
    assert_eq!(show(&arcsine, c), "asin(2*pi)");
}

// Parity: when the argument $u$ is a negative number, a product with a
// negative coefficient or a sum whose content is negative, $f(u)$ becomes
// $-f(-u)$ for the odd `sin`, `tan`, `asin` and `atan`, $f(-u)$ for the even
// `cos` and `abs`, and $\arccos u$ becomes $\pi - \arccos(-u)$. The call
// $f(-u)$ then goes through the value tables, so $\sin(-\pi) = 0$,
// $\cos(-\pi) = -1$, $\arcsin(-1) = -\pi/2$ and $\arccos(-1) = \pi$. No other
// argument triggers it: a sum whose content is positive, a zero witness and
// the functions without parity, `exp`, `log`, `sqrt` and `rootn`, keep the
// argument as it is. So $\sin(-x) + \sin x = 0$ and
// $\sin(1 - x) + \sin(x - 1) = 0$. An implementation that negated only
// products, as the earlier one did for `sin`, `cos` and `tan`, would keep
// $\sin(1 - x)$ and give a sum of two calls for the last.
#[test]
fn parity_and_the_reflection_of_acos() {
    let c = &mut default_context();
    let x = symbol("x", c);
    let y = symbol("y", c);
    let pi = constant("pi", c);
    let minus_x = x.negate(c).unwrap();
    let minus_two_x = times(-2, 1, &x, c);
    let one_minus_x = sum(&[integer(1, c), minus_x.clone()], c);
    let x_minus_one = sum(&[x.clone(), integer(-1, c)], c);
    let minus_pair = sum(&[minus_x.clone(), y.negate(c).unwrap()], c);
    let inverse = power(&x, -1, c);
    let witness = inverse.subtract(&inverse, c).unwrap();
    let shifted = sum(&[integer(-3, c), witness.clone()], c);
    assert_eq!(show(&shifted, c), "-3 + 0*x^(-1)");
    let cases = [
        ("sin", minus_x.clone(), "-sin(x)"),
        ("tan", minus_two_x.clone(), "-tan(2*x)"),
        ("asin", rational(-1, 2, c), "-asin(1/2)"),
        ("atan", minus_x.clone(), "-atan(x)"),
        ("cos", minus_x.clone(), "cos(x)"),
        ("abs", minus_two_x, "abs(2*x)"),
        ("acos", minus_x.clone(), "pi - acos(x)"),
        ("acos", rational(-1, 2, c), "pi - acos(1/2)"),
        ("sin", one_minus_x.clone(), "-sin(-1 + x)"),
        ("cos", minus_pair, "cos(x + y)"),
        ("tan", shifted, "-tan(3 + 0*x^(-1))"),
        ("sin", pi.negate(c).unwrap(), "0"),
        ("cos", pi.negate(c).unwrap(), "-1"),
        ("cos", times(-1, 2, &pi, c), "0"),
        ("asin", integer(-1, c), "-1/2*pi"),
        ("acos", integer(-1, c), "pi"),
        ("abs", integer(-3, c), "3"),
        ("exp", minus_x.clone(), "exp(-x)"),
        ("log", integer(-2, c), "log(-2)"),
        ("sqrt", minus_x.clone(), "sqrt(-x)"),
        ("sin", x_minus_one.clone(), "sin(-1 + x)"),
        ("sin", witness, "sin(0*x^(-1))"),
    ];
    for (name, argument, text) in &cases {
        let result = call(name, std::slice::from_ref(argument), c);
        assert_eq!(show(&result, c), *text, "{name}");
    }
    let root = call("rootn", &[minus_x.clone(), integer(3, c)], c);
    assert_eq!(show(&root, c), "rootn(-x, 3)");

    let sine = call("sin", std::slice::from_ref(&x), c);
    let odd = call("sin", std::slice::from_ref(&minus_x), c);
    let (coefficient, factors) = odd.as_product().unwrap();
    assert_eq!(coefficient, &Rational::from(-1_i64));
    assert_eq!(factors.len(), 1);
    assert!(equal(&factors[0], &sine, c));
    let reflected = call("acos", std::slice::from_ref(&minus_x), c);
    let (offset, coefficients, cores) = reflected.as_sum().unwrap();
    assert_eq!(offset, &Rational::from(0_i64));
    assert_eq!(
        coefficients,
        [Rational::from(1_i64), Rational::from(-1_i64)]
    );
    assert!(equal(&cores[0], &pi, c));
    assert_call(&cores[1], "acos", std::slice::from_ref(&x), c);
    let cancelled = sum(&[odd, sine], c);
    assert_eq!(cancelled.as_number(), Some(&Rational::from(0_i64)));
    let even = call("cos", std::slice::from_ref(&minus_x), c);
    let cosine = call("cos", &[x], c);
    assert!(equal(&even, &cosine, c));
    let both = sum(
        &[
            call("sin", &[one_minus_x], c),
            call("sin", &[x_minus_one], c),
        ],
        c,
    );
    assert_eq!(both.as_number(), Some(&Rational::from(0_i64)));
}

// $-i$ has one form in the library, the product $(-1) \cdot i$, whether it
// is built as that product, as the negation of $i$ or as the power $i^3$ or
// $i^{-1}$, and parity reads the negative coefficient of that product: the
// sine of each is $-\sin i$, written `-sin(i)`, the same canonical term as
// $(-1) \cdot \sin i$. An implementation that kept $-i$ as a node of its own,
// or that applied parity only to negative numbers, would build the call
// $\sin(-i)$, a second form of the same value.
#[test]
fn minus_i_built_in_the_library_gives_one_sine() {
    let c = &mut default_context();
    let i = constant("i", c);
    let minus_one = integer(-1, c);
    let built = product(&[minus_one.clone(), i.clone()], c);
    let (coefficient, factors) = built.as_product().unwrap();
    assert_eq!(coefficient, &Rational::from(-1_i64));
    assert_eq!(factors.len(), 1);
    assert!(equal(&factors[0], &i, c));
    let sine = call("sin", std::slice::from_ref(&i), c);
    assert_call(&sine, "sin", std::slice::from_ref(&i), c);
    let expected = product(&[minus_one, sine.clone()], c);
    assert!(equal(&expected, &sine.negate(c).unwrap(), c));
    let forms = [
        built,
        i.negate(c).unwrap(),
        power(&i, 3, c),
        power(&i, -1, c),
    ];
    for minus_i in forms {
        assert_eq!(show(&minus_i, c), "-i");
        let result = call("sin", &[minus_i], c);
        assert!(equal(&result, &expected, c));
        assert_eq!(show(&result, c), "-sin(i)");
        let (coefficient, factors) = result.as_product().unwrap();
        assert_eq!(coefficient, &Rational::from(-1_i64));
        assert_eq!(factors.len(), 1);
        assert_call(&factors[0], "sin", std::slice::from_ref(&i), c);
    }
}

// The value tables. The point values at 0, 1, $-1$ and $i$:
// $\sin 0 = \tan 0 = 0$, $\cos 0 = \exp 0 = 1$, $\log 1 = 0$, the roots at 0
// and 1 for a literal degree, `asin`, `acos` and `atan` at $-1$, 0 and 1, and
// $\lvert i \rvert = 1$. The quarter turns of `sin`, `cos` and `tan` at
// $q \pi$ with $2q$ an integer of any size. The absolute values of a
// rational, of $c \pi$ and of $c i$, and
// $\lvert \lvert u \rvert \rvert = \lvert u \rvert$. A value $q \pi$ is the
// product of $q$ and the single factor $\pi$, $1 \pi$ is $\pi$ and $0 \pi$ is
// the number 0. The tables match only these shapes: a product
// with another factor, such as $\pi x$, $\pi \cdot (x^{-1})^0$ or $2 i \pi$,
// matches none, and $\sin(\pi/3)$, $\lvert 2x \rvert$ and
// $\lvert \sqrt{2} \rvert$ stay calls. An implementation that matched
// $\pi \cdot (x^{-1})^0$ as $\pi$ would give $-1$ for its cosine and lose $x$
// from $N$.
#[test]
fn point_values_quarter_turns_and_absolute_values() {
    let c = &mut default_context();
    let x = symbol("x", c);
    let pi = constant("pi", c);
    let i = constant("i", c);
    let zero = integer(0, c);
    let one = integer(1, c);
    let minus_one = integer(-1, c);
    let points = [
        ("sin", vec![zero.clone()], "0"),
        ("tan", vec![zero.clone()], "0"),
        ("cos", vec![zero.clone()], "1"),
        ("exp", vec![zero.clone()], "1"),
        ("log", vec![one.clone()], "0"),
        ("sqrt", vec![zero.clone()], "0"),
        ("sqrt", vec![one.clone()], "1"),
        ("rootn", vec![zero.clone(), integer(5, c)], "0"),
        ("rootn", vec![one.clone(), integer(7, c)], "1"),
        ("asin", vec![zero.clone()], "0"),
        ("asin", vec![one.clone()], "1/2*pi"),
        ("asin", vec![minus_one.clone()], "-1/2*pi"),
        ("acos", vec![zero.clone()], "1/2*pi"),
        ("acos", vec![one.clone()], "0"),
        ("acos", vec![minus_one.clone()], "pi"),
        ("atan", vec![zero.clone()], "0"),
        ("atan", vec![one.clone()], "1/4*pi"),
        ("atan", vec![minus_one.clone()], "-1/4*pi"),
        ("abs", vec![i.clone()], "1"),
    ];
    let large = Rational::parse_decimal("40000000000000000000001.5", c).unwrap();
    let large = Term::number(large, c).unwrap();
    let large = product(&[large, pi.clone()], c);
    let turns = [
        ("sin", pi.clone(), "0"),
        ("cos", pi.clone(), "-1"),
        ("tan", pi.clone(), "0"),
        ("sin", times(1, 2, &pi, c), "1"),
        ("cos", times(1, 2, &pi, c), "0"),
        ("sin", times(3, 2, &pi, c), "-1"),
        ("cos", times(3, 2, &pi, c), "0"),
        ("sin", times(5, 2, &pi, c), "1"),
        ("cos", times(2, 1, &pi, c), "1"),
        ("tan", times(2, 1, &pi, c), "0"),
        ("sin", times(-1, 2, &pi, c), "-1"),
        ("cos", times(-3, 1, &pi, c), "-1"),
        ("tan", times(-7, 1, &pi, c), "0"),
        ("sin", large.clone(), "-1"),
        ("cos", large, "0"),
    ];
    let moduli = [
        ("abs", integer(3, c), "3"),
        ("abs", rational(-3, 4, c), "3/4"),
        ("abs", zero.clone(), "0"),
        ("abs", pi.clone(), "pi"),
        ("abs", times(2, 1, &pi, c), "2*pi"),
        ("abs", times(-2, 1, &pi, c), "2*pi"),
        ("abs", times(1, 2, &i, c), "1/2"),
        ("abs", times(-2, 1, &i, c), "2"),
        ("abs", call("abs", std::slice::from_ref(&x), c), "abs(x)"),
        ("abs", call("abs", &[x.negate(c).unwrap()], c), "abs(x)"),
    ];
    for (name, arguments, text) in points {
        let value = call(name, &arguments, c);
        assert_eq!(
            show(&value, c),
            text,
            "{name} at {}",
            show(&arguments[0], c)
        );
    }
    for (name, argument, text) in turns.into_iter().chain(moduli) {
        let value = call(name, std::slice::from_ref(&argument), c);
        assert_eq!(show(&value, c), text, "{name} at {}", show(&argument, c));
    }
    let half = call("asin", std::slice::from_ref(&one), c);
    let (coefficient, factors) = half.as_product().unwrap();
    let half_value = Rational::new(Integer::from(1_i64), Integer::from(2_i64), c).unwrap();
    assert_eq!(coefficient, &half_value);
    assert_eq!(factors.len(), 1);
    assert_eq!(factors[0].as_constant(), Some("pi"));
    let whole = call("acos", std::slice::from_ref(&minus_one), c);
    assert_eq!(whole.as_constant(), Some("pi"));
    let none = call("asin", std::slice::from_ref(&zero), c);
    assert_eq!(none.as_number(), Some(&Rational::from(0_i64)));

    let one_of_x = power(&power(&x, -1, c), 0, c);
    let held = product(&[pi.clone(), one_of_x], c);
    assert_eq!(show(&held, c), "pi*(x^(-1))^0");
    let two_i_pi = product(&[integer(2, c), i, pi.clone()], c);
    let two = call("sqrt", &[integer(2, c)], c);
    let kept = [
        ("cos", held, "cos(pi*(x^(-1))^0)"),
        ("cos", product(&[pi.clone(), x.clone()], c), "cos(pi*x)"),
        ("sin", times(1, 3, &pi, c), "sin(1/3*pi)"),
        ("abs", two_i_pi, "abs(2*i*pi)"),
        ("abs", times(2, 1, &x, c), "abs(2*x)"),
        ("abs", two, "abs(sqrt(2))"),
    ];
    for (name, argument, text) in &kept {
        let value = call(name, std::slice::from_ref(argument), c);
        assert_call(&value, name, std::slice::from_ref(argument), c);
        assert_eq!(show(&value, c), *text);
    }
    let cosine = call("cos", std::slice::from_ref(&kept[0].1), c);
    let bases = cosine.negative_bases(c).unwrap();
    assert_eq!(bases.len(), 1);
    assert!(equal(&bases[0], &x, c));
}

// The principal root of a rational has the call `sqrt(q)` or `rootn(q, n)` as
// its canonical form, normalized by the steps of the architecture, each
// shown here: a degree that becomes 1 gives the rational,
// $\mathrm{rootn}(64, 6) = 2$ after two divisors of the degree; $q = 0$
// gives 0; for $q \gt 0$, a $d$-th power for a divisor $d$ of the degree
// gives its root and the degree $n/d$,
// $\mathrm{rootn}(4, 6) = \mathrm{rootn}(2, 3)$,
// $\mathrm{rootn}(4, 4) = \sqrt{2}$ and $\sqrt{4/9} = 2/3$; for $q \lt 0$ and
// the degree 2, $\sqrt{q} = i \sqrt{-q}$ with $\sqrt{-q}$ normalized,
// $\sqrt{-12} = i \sqrt{12}$ and $\sqrt{-4} = 2i$; for $q = -4t^4$ and the
// degree 4 the root is $t + ti$, $\mathrm{rootn}(-4, 4) = 1 + i$; and any
// other root stays a call, such as $\sqrt{12}$, $\sqrt{8}$ and
// $\mathrm{rootn}(-8, 3)$. Every result is its own canonical form: rebuilt
// from its parts, it is the same term. An implementation that extracted
// factors would give $2 \sqrt{2}$ for $\sqrt{8}$, and one that took the real
// root of a negative rational would give $-2$ for $\mathrm{rootn}(-8, 3)$,
// which is not its principal value.
#[test]
fn principal_roots_of_rationals_are_calls() {
    let c = &mut default_context();
    let roots = [
        ("rootn", (64, 1), 6, "2"),
        ("rootn", (8, 27), 3, "2/3"),
        ("rootn", (0, 1), 5, "0"),
        ("sqrt", (0, 1), 2, "0"),
        ("rootn", (4, 1), 6, "rootn(2, 3)"),
        ("rootn", (4, 1), 4, "sqrt(2)"),
        ("rootn", (8, 27), 6, "sqrt(2/3)"),
        ("sqrt", (4, 9), 2, "2/3"),
        ("sqrt", (-12, 1), 2, "i*sqrt(12)"),
        ("sqrt", (-4, 1), 2, "2*i"),
        ("sqrt", (-1, 1), 2, "i"),
        ("sqrt", (-1, 4), 2, "1/2*i"),
        ("rootn", (-4, 1), 4, "1 + i"),
        ("rootn", (-64, 1), 4, "2 + 2*i"),
        ("rootn", (-4, 81), 4, "1/3 + 1/3*i"),
        ("sqrt", (12, 1), 2, "sqrt(12)"),
        ("sqrt", (8, 1), 2, "sqrt(8)"),
        ("sqrt", (2, 1), 2, "sqrt(2)"),
        ("rootn", (2, 1), 3, "rootn(2, 3)"),
        ("rootn", (12, 1), 4, "rootn(12, 4)"),
        ("rootn", (-8, 1), 3, "rootn(-8, 3)"),
        ("rootn", (-32, 1), 5, "rootn(-32, 5)"),
        ("rootn", (-16, 1), 4, "rootn(-16, 4)"),
        ("rootn", (-1, 1), 4, "rootn(-1, 4)"),
    ];
    for (name, (numerator, denominator), degree, text) in roots {
        let mut arguments = vec![rational(numerator, denominator, c)];
        if name == "rootn" {
            arguments.push(integer(degree, c));
        }
        let root = call(name, &arguments, c);
        assert_eq!(show(&root, c), text, "{name} of {numerator}/{denominator}");
        let again = rebuild(&root, c);
        assert!(equal(&again, &root, c), "{text}");
        assert_eq!(show(&again, c), text);
    }
    let twelve = integer(12, c);
    let root = call("sqrt", std::slice::from_ref(&twelve), c);
    assert_call(&root, "sqrt", &[twelve], c);
    let three = integer(3, c);
    let reduced = call("rootn", &[integer(4, c), integer(6, c)], c);
    assert_call(&reduced, "rootn", &[integer(2, c), three.clone()], c);
    let imaginary = call("sqrt", &[integer(-12, c)], c);
    let (coefficient, factors) = imaginary.as_product().unwrap();
    assert_eq!(coefficient, &Rational::from(1_i64));
    assert_eq!(factors.len(), 2);
    assert_eq!(factors[0].as_constant(), Some("i"));
    assert!(equal(&factors[1], &root, c));
    let gaussian = call("rootn", &[integer(-4, c), integer(4, c)], c);
    let (offset, coefficients, cores) = gaussian.as_sum().unwrap();
    assert_eq!(offset, &Rational::from(1_i64));
    assert_eq!(coefficients, [Rational::from(1_i64)]);
    assert_eq!(cores[0].as_constant(), Some("i"));
    let eight = call("sqrt", &[integer(8, c)], c);
    let extracted = product(&[integer(2, c), call("sqrt", &[integer(2, c)], c)], c);
    assert!(!equal(&eight, &extracted, c));
    let real = call("rootn", &[integer(-8, c), three], c);
    assert_eq!(real.kind(), TermKind::Call);
    assert!(!equal(&real, &integer(-2, c), c));
}

// The rules that remove a period, need an assumption or have a left side
// with a smaller domain are not applied by the constructor, also on exact
// constants: $\sin(x + 2 \pi)$, $\sqrt{x^2}$, $\exp(\log x)$ and
// $\exp(\log 2)$ stay calls of their arguments, while the power of a root
// reduces, $\sqrt{x}^2 = x$. An implementation that applied them would give
// $\sin x$, $x$ or $\lvert x \rvert$, $x$ and 2.
#[test]
fn rules_outside_the_constructor_are_not_applied() {
    let c = &mut default_context();
    let x = symbol("x", c);
    let pi = constant("pi", c);
    let two = integer(2, c);
    let shifted = sum(&[x.clone(), times(2, 1, &pi, c)], c);
    let periodic = call("sin", std::slice::from_ref(&shifted), c);
    assert_call(&periodic, "sin", &[shifted], c);
    assert_eq!(show(&periodic, c), "sin(2*pi + x)");
    assert!(!equal(
        &periodic,
        &call("sin", std::slice::from_ref(&x), c),
        c
    ));

    let square = power(&x, 2, c);
    let root = call("sqrt", std::slice::from_ref(&square), c);
    assert_call(&root, "sqrt", &[square], c);
    assert_eq!(show(&root, c), "sqrt(x^2)");
    assert!(!equal(&root, &x, c));
    assert!(!equal(&root, &call("abs", std::slice::from_ref(&x), c), c));
    let reduced = power(&call("sqrt", std::slice::from_ref(&x), c), 2, c);
    assert!(equal(&reduced, &x, c));

    let logarithm = call("log", std::slice::from_ref(&x), c);
    let back = call("exp", std::slice::from_ref(&logarithm), c);
    assert_call(&back, "exp", &[logarithm], c);
    assert_eq!(show(&back, c), "exp(log(x))");
    assert!(!equal(&back, &x, c));

    let exact = call("log", std::slice::from_ref(&two), c);
    let value = call("exp", std::slice::from_ref(&exact), c);
    assert_call(&value, "exp", &[exact], c);
    assert_eq!(show(&value, c), "exp(log(2))");
    assert_eq!(value.as_number(), None);
    assert!(!equal(&value, &two, c));
}

// ---------------------------------------------------------------------------
// Display and its stability

// The display grammar: minimal parentheses, a constant first, a negative
// coefficient as a minus, negative exponents in parentheses, and a sum among
// the factors of a product or as the base of a power in parentheses.
#[test]
fn the_display_follows_its_grammar() {
    let c = &mut default_context();
    let x = symbol("x", c);
    let y = symbol("y", c);
    let z = symbol("z", c);
    let minus_one = integer(-1, c);
    let minus_two = integer(-2, c);
    let half = rational(1, 2, c);
    let pair = sum(&[x.clone(), y.clone()], c);
    let neg_x = product(&[minus_one.clone(), x.clone()], c);
    let z_pair = product(&[z.clone(), pair.clone()], c);
    let cases = [
        (rational(-3, 4, c), "-3/4"),
        (power(&x, -2, c), "x^(-2)"),
        (neg_x.clone(), "-x"),
        (product(&[minus_two.clone(), x.clone()], c), "-2*x"),
        (product(&[half.clone(), x.clone()], c), "1/2*x"),
        (
            product(&[minus_one.clone(), x.clone(), y.clone()], c),
            "-x*y",
        ),
        (product(&[integer(2, c), pair.clone()], c), "2*x + 2*y"),
        (pair.negate(c).unwrap(), "-x - y"),
        (product(&[integer(2, c), z_pair.clone()], c), "2*z*(x + y)"),
        (z_pair.negate(c).unwrap(), "-z*(x + y)"),
        (sum(&[integer(1, c), neg_x.clone()], c), "1 - x"),
        (sum(&[minus_one.clone(), x.clone()], c), "-1 + x"),
        (sum(&[neg_x.clone(), y.clone()], c), "-x + y"),
        (
            sum(
                &[product(&[minus_two, x.clone()], c), y.negate(c).unwrap()],
                c,
            ),
            "-2*x - y",
        ),
        (product(&[x.clone(), pair.clone()], c), "x*(x + y)"),
        (power(&pair, -2, c), "(x + y)^(-2)"),
        (power(&power(&pair, -2, c), -1, c), "((x + y)^(-2))^(-1)"),
        (sum(&[half.clone(), x.clone()], c), "1/2 + x"),
        (
            x.subtract(&product(&[half, y.clone()], c), c).unwrap(),
            "x - 1/2*y",
        ),
        (x.subtract(&pair, c).unwrap(), "-y"),
        (x.subtract(&z_pair, c).unwrap(), "x - z*(x + y)"),
        (power(&neg_x, 3, c), "-x^3"),
        (
            power(&sum(&[integer(1, c), neg_x.clone()], c), -1, c),
            "-(-1 + x)^(-1)",
        ),
    ];
    for (term, text) in &cases {
        assert_eq!(show(term, c), *text);
    }
}

/// A term with numbers, fractions, powers, a scaled sum, a sum as a factor
/// and as a base, a cancelled monomial and a witness, built in a fixed
/// order.
fn composite(c: &mut Context) -> Term {
    let x = symbol("x", c);
    let y = symbol("y", c);
    let z = symbol("z", c);
    let half = rational(1, 2, c);
    let shifted = sum(&[x.clone(), half], c);
    let inverse_y = power(&y, -1, c);
    let first = product(
        &[integer(3, c), power(&shifted, 2, c), inverse_y.clone()],
        c,
    );
    let second = product(&[rational(-2, 3, c), sum(&[y.clone(), x.clone()], c)], c);
    let two_y = product(&[integer(2, c), y.clone()], c);
    let three_x = product(&[integer(3, c), x.clone()], c);
    let third = product(&[z.clone(), sum(&[two_y, three_x], c)], c);
    let inverse_z = power(&z, -1, c);
    let cancelled = inverse_z.subtract(&inverse_z, c).unwrap();
    let one = power(&power(&x, -1, c), 0, c);
    sum(&[first, second, third, cancelled, one, integer(7, c)], c)
}

// The same term, built in two runs with fresh contexts, has the same display
// bytes, which are pinned here, and charges the same work.
#[test]
fn display_bytes_are_the_same_in_two_runs() {
    let first = &mut default_context();
    let one = composite(first);
    let one_text = show(&one, first);
    let second = &mut default_context();
    let two = composite(second);
    let two_text = show(&two, second);
    assert_eq!(one_text.as_bytes(), two_text.as_bytes());
    assert_eq!(first.work_used(), second.work_used());
    assert_eq!(first.output_used(), second.output_used());
    assert_eq!(
        one_text,
        "7 - 2/3*x - 2/3*y + 0*z^(-1) + (x^(-1))^0 + 3*z*(x + 2/3*y) + 3*y^(-1)*(1/2 + x)^2"
    );
}

// Under associativity and commutativity, every order and grouping of the
// operands gives the same display bytes.
#[test]
fn construction_order_does_not_change_the_display_bytes() {
    let c = &mut default_context();
    let x = symbol("x", c);
    let y = symbol("y", c);
    let inverse = power(&x, -1, c);
    let pair = sum(&[y.clone(), x.clone()], c);
    let operands = [
        product(&[integer(2, c), inverse.clone()], c),
        power(&pair, 2, c),
        rational(5, 7, c),
        product(&[y.clone(), x.clone()], c),
        inverse.negate(c).unwrap(),
    ];
    let [a, b, d, e, f] = operands.clone();
    for combine in [Term::sum, Term::product] {
        let flat = combine(&operands, c).unwrap();
        let text = show(&flat, c);
        let reversed = [f.clone(), e.clone(), d.clone(), b.clone(), a.clone()];
        let left = combine(
            &[combine(&[a.clone(), b.clone()], c).unwrap(), d.clone()],
            c,
        )
        .unwrap();
        let left = combine(&[left, combine(&[e.clone(), f.clone()], c).unwrap()], c).unwrap();
        let right = combine(
            &[
                f.clone(),
                combine(&[d.clone(), b.clone(), e.clone()], c).unwrap(),
            ],
            c,
        )
        .unwrap();
        let right = combine(&[a.clone(), right], c).unwrap();
        for other in [combine(&reversed, c).unwrap(), left, right] {
            assert_eq!(show(&other, c).as_bytes(), text.as_bytes());
            assert!(equal(&other, &flat, c));
        }
    }
    let total = Term::sum(&operands, c).unwrap();
    assert_eq!(show(&total, c), "5/7 + x^(-1) + (x + y)^2 + x*y");
    let all = Term::product(&operands, c).unwrap();
    assert_eq!(show(&all, c), "-10/7*x*x^(-2)*y*(x + y)^2");
}

// ---------------------------------------------------------------------------
// Defects of the earlier implementation

// The products of the earlier implementation raised a collected base to its
// exponent and kept the power that this gave, so a product could hold a
// nested product or two factors with the same base
// (cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:docs/domains/cross-cutting/rewriting/contract.md:958).
// Here $x (xy)^2$ is $x^3 y^2$: no nested product and no two factors with
// the same key.
#[test]
fn a_power_of_a_product_leaves_no_nested_product_and_no_repeated_key() {
    let c = &mut default_context();
    let x = symbol("x", c);
    let y = symbol("y", c);
    let xy = product(&[x.clone(), y.clone()], c);
    let squared = power(&xy, 2, c);
    for result in [
        product(&[x.clone(), squared.clone()], c),
        product(&[squared, x.clone()], c),
    ] {
        assert_eq!(show(&result, c), "x^3*y^2");
        let (coefficient, factors) = result.as_product().unwrap();
        assert_eq!(coefficient, &Rational::from(1_i64));
        assert_eq!(factors.len(), 2);
        for factor in factors {
            assert_eq!(factor.kind(), TermKind::Power);
        }
        let (first, _) = factors[0].as_power().unwrap();
        let (second, _) = factors[1].as_power().unwrap();
        assert!(equal(first, &x, c));
        assert!(equal(second, &y, c));
    }
}

// The expansion of the earlier implementation did not order the operands of
// a sum used as a base or a core, so equal products did not cancel
// (cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:src/symbolic/functions/expansion.rs:199).
// Here sums built in different orders compare equal and merge as bases and
// as cores: $(x + y)^2 (y + x)^3 = (x + y)^5$ and $(x + y) z - z (y + x) = 0$.
#[test]
fn sums_built_in_different_orders_merge_as_bases_and_cores() {
    let c = &mut default_context();
    let x = symbol("x", c);
    let y = symbol("y", c);
    let z = symbol("z", c);
    let forward = sum(&[x.clone(), y.clone()], c);
    let backward = sum(&[y, x], c);
    let merged = product(&[power(&forward, 2, c), power(&backward, 3, c)], c);
    assert_eq!(show(&merged, c), "(x + y)^5");
    assert!(equal(&merged, &power(&forward, 5, c), c));
    let left = product(&[forward, z.clone()], c);
    let right = product(&[z, backward], c);
    let difference = left.subtract(&right, c).unwrap();
    assert_eq!(difference.as_number(), Some(&Rational::from(0_i64)));
}

// The recorded examples of the first defect are roots: the earlier products
// kept $\sqrt{ab} \cdot \sqrt{ab} \cdot c$ as the nested product
// $(ab) \cdot c$ and $\sqrt{x} \cdot \sqrt{x} \cdot x$ as the two equal
// operands $x \cdot x$
// (cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:docs/domains/cross-cutting/rewriting/contract.md:958).
// Here the factors that a power of a root returns merge again with the
// others, so in every order and grouping the first is the flat product
// $a b c$, three distinct factors none of which is a product, and the second
// is the single power $x^2$. An implementation that put the returned product
// $ab$ beside the merged factors would keep $(ab) \cdot c$, and one that did
// not merge the returned $x$ with the factor $x$ would keep $x \cdot x$.
#[test]
fn products_stay_flat_with_distinct_operands() {
    let c = &mut default_context();
    let a = symbol("a", c);
    let b = symbol("b", c);
    let third = symbol("c", c);
    let x = symbol("x", c);
    let ab = product(&[a.clone(), b.clone()], c);
    let r = call("sqrt", &[ab], c);
    let rr = product(&[r.clone(), r.clone()], c);
    let r_third = product(&[r.clone(), third.clone()], c);
    let flat = [
        product(&[r.clone(), r.clone(), third.clone()], c),
        product(&[third.clone(), r.clone(), r.clone()], c),
        product(&[rr, third.clone()], c),
        product(&[r, r_third], c),
    ];
    for result in &flat {
        assert_eq!(show(result, c), "a*b*c");
        let (coefficient, factors) = result.as_product().unwrap();
        assert_eq!(coefficient, &Rational::from(1_i64));
        assert_eq!(factors.len(), 3);
        for (factor, operand) in factors.iter().zip([&a, &b, &third]) {
            assert_eq!(factor.kind(), TermKind::Symbol);
            assert!(equal(factor, operand, c));
        }
    }

    let s = call("sqrt", std::slice::from_ref(&x), c);
    let ss = product(&[s.clone(), s.clone()], c);
    let s_x = product(&[s.clone(), x.clone()], c);
    let square = power(&x, 2, c);
    let single = [
        product(&[s.clone(), s.clone(), x.clone()], c),
        product(&[x.clone(), s.clone(), s.clone()], c),
        product(&[ss, x.clone()], c),
        product(&[s, s_x], c),
    ];
    for result in &single {
        assert_eq!(show(result, c), "x^2");
        assert_eq!(result.kind(), TermKind::Power);
        assert!(equal(result, &square, c));
    }
}

// The recorded examples of the second defect are calls whose argument is a
// sum: $\sin(x + y) \cdot \sin(y + x)$ and $\exp(x + y) - \exp(y + x)$
// (cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:src/symbolic/functions/expansion.rs:199).
// Here the argument of a call is a canonical sum, so the calls of sums built
// in different orders are one call, which merges as one base and as one
// core: $\sin(x + y) \cdot \sin(y + x) = \sin(x + y)^2$ and
// $\exp(x + y) - \exp(y + x) = 0$. An implementation that kept the operands
// of an argument in their given order would keep two calls in each.
#[test]
fn frozen_tree_defects_do_not_recur() {
    let c = &mut default_context();
    let x = symbol("x", c);
    let y = symbol("y", c);
    let forward = sum(&[x.clone(), y.clone()], c);
    let backward = sum(&[y, x], c);
    let sine = call("sin", std::slice::from_ref(&forward), c);
    let swapped = call("sin", std::slice::from_ref(&backward), c);
    assert!(equal(&sine, &swapped, c));
    let square = product(&[sine.clone(), swapped], c);
    assert_eq!(show(&square, c), "sin(x + y)^2");
    let (base, exponent) = square.as_power().unwrap();
    assert_call(base, "sin", std::slice::from_ref(&forward), c);
    assert_eq!(exponent, 2);
    assert!(equal(&square, &power(&sine, 2, c), c));

    let first = call("exp", std::slice::from_ref(&forward), c);
    let second = call("exp", std::slice::from_ref(&backward), c);
    let difference = first.subtract(&second, c).unwrap();
    assert_eq!(difference.as_number(), Some(&Rational::from(0_i64)));
}

// ---------------------------------------------------------------------------
// The interface

// The accessors expose the canonical structure that the parser, the
// polynomials and the command entry read.
#[test]
fn the_accessors_expose_the_canonical_structure() {
    let c = &mut default_context();
    let x = symbol("x", c);
    let y = symbol("y", c);
    let half = rational(1, 2, c);
    let three = integer(3, c);
    let scaled = product(&[three, x.clone(), power(&y, -2, c)], c);
    let total = sum(&[half, scaled.clone(), y.clone()], c);

    let (constant, coefficients, cores) = total.as_sum().unwrap();
    assert_eq!(constant.to_string(), "1/2");
    assert_eq!(coefficients.len(), 2);
    assert_eq!(coefficients[0], Rational::from(1_i64));
    assert_eq!(coefficients[1], Rational::from(3_i64));
    assert!(equal(&cores[0], &y, c));
    assert_eq!(cores[1].kind(), TermKind::Product);
    assert_eq!(cores[1].as_product().unwrap().0, &Rational::from(1_i64));
    assert_eq!(total.children().len(), 2);
    assert_eq!(total.kind(), TermKind::Sum);

    let (coefficient, factors) = scaled.as_product().unwrap();
    assert_eq!(coefficient, &Rational::from(3_i64));
    assert_eq!(factors.len(), 2);
    let (base, exponent) = factors[1].as_power().unwrap();
    assert_eq!((base.as_symbol(), exponent), (Some("y"), -2));
    assert!(scaled.has_negative_power());
    assert!(!x.has_negative_power());
    assert_eq!(x.as_number(), None);
    assert!(x.as_power().is_none());
    assert!(x.as_product().is_none());
    assert!(x.as_sum().is_none());
    assert!(x.children().is_empty());
    assert_eq!((x.size(), x.depth()), (1, 1));
    assert_eq!((total.size(), total.depth()), (6, 4));

    let ranks = [
        TermKind::Number,
        TermKind::Constant,
        TermKind::Symbol,
        TermKind::Call,
        TermKind::Power,
        TermKind::Product,
        TermKind::Sum,
        TermKind::Condition,
    ]
    .map(TermKind::rank);
    assert_eq!(ranks, [0, 1, 2, 3, 4, 5, 6, 7]);
    assert_eq!(
        format!("{:?}", Term::constant("pi", c).unwrap()),
        "Term { kind: Constant, name: \"pi\", children: 0, size: 1, depth: 1, .. }"
    );
    assert_eq!(
        format!("{total:?}"),
        "Term { kind: Sum, children: 2, size: 6, depth: 4, .. }"
    );
    assert_eq!(
        format!("{:?}", power(&y, -2, c)),
        "Term { kind: Power, exponent: -2, children: 1, size: 2, depth: 2, .. }"
    );
    assert_eq!(
        format!("{x:?}"),
        "Term { kind: Symbol, name: \"x\", children: 0, size: 1, depth: 1, .. }"
    );
    assert_eq!(
        format!("{:?}", rational(-1, 2, c)),
        "Term { kind: Number, value: -1/2, children: 0, size: 1, depth: 1, .. }"
    );
}

// Negation, difference and quotient are the canonical sums and products
// they stand for; a number distributes over a sum.
#[test]
fn negation_difference_and_quotient_are_canonical() {
    let c = &mut default_context();
    let x = symbol("x", c);
    let y = symbol("y", c);
    let six = integer(6, c);
    let two_x = product(&[integer(2, c), x.clone()], c);
    assert_eq!(show(&six.divide(&two_x, c).unwrap(), c), "3*x^(-1)");
    assert_eq!(show(&x.divide(&x, c).unwrap(), c), "x*x^(-1)");
    let ratio = x.divide(&y, c).unwrap();
    assert_eq!(show(&product(&[ratio, y.clone()], c), c), "x*y*y^(-1)");
    let pair = sum(&[x.clone(), y.clone()], c);
    let doubled = product(&[integer(2, c), pair.clone()], c);
    assert_eq!(show(&doubled.negate(c).unwrap(), c), "-2*x - 2*y");
    let back = doubled.negate(c).unwrap().negate(c).unwrap();
    assert!(equal(&back, &doubled, c));
    assert_eq!(show(&doubled.subtract(&pair, c).unwrap(), c), "x + y");
    let halves = pair.divide(&integer(2, c), c).unwrap();
    assert_eq!(show(&halves, c), "1/2*x + 1/2*y");
    assert!(equal(&doubled.divide(&integer(2, c), c).unwrap(), &pair, c));
    let third = rational(1, 3, c);
    assert_eq!(show(&third.divide(&six, c).unwrap(), c), "1/18");
    assert_eq!(show(&x.subtract(&third, c).unwrap(), c), "-1/3 + x");
}

// The exponent of every item of a product after merging is checked against
// `max_exponent`, as the specification of the term core states: the
// exponent of an item of one key, the implicit exponent 1 of a factor that
// is not a power and the exponent of a power operand, whatever its sign.
// Under a limit of 0, `x y`, `-x`, `8 x`, `0 x`, `x - y` and `-(x + y)` fail
// with `ResourceLimit` naming `max_exponent`, which release 0.1 built; under
// a limit of 3, so do `x^5 y` and `x^-5 y`, whose operand carries an exponent
// beyond the limit, and `x^5 x` fails at its operand, with the amount 5. A
// product within the limit is unchanged.
#[test]
fn exponent_limits_check_every_merged_item() {
    let built = &mut default_context();
    let x = symbol("x", built);
    let y = symbol("y", built);
    let eight = integer(8, built);
    let zero = integer(0, built);
    let sum = sum(&[x.clone(), y.clone()], built);
    let x5 = power(&x, 5, built);
    let x_5 = power(&x, -5, built);
    let none = &mut context(Limits::new().with_max_exponent(0));
    for (what, result) in [
        ("x y", Term::product(&[x.clone(), y.clone()], none)),
        ("-x", x.negate(none)),
        ("8 x", Term::product(&[eight.clone(), x.clone()], none)),
        ("0 x", Term::product(&[zero.clone(), x.clone()], none)),
        ("x - y", x.subtract(&y, none)),
        ("-(x + y)", sum.negate(none)),
    ] {
        let error = result.expect_err(what);
        assert_limit(&error, LimitField::Exponent);
    }
    let three = &mut context(Limits::new().with_max_exponent(3));
    for (what, operands) in [
        ("x^5 y", [x5.clone(), y.clone()]),
        ("x^-5 y", [x_5.clone(), y.clone()]),
    ] {
        let error = Term::product(&operands, three).expect_err(what);
        assert_limit(&error, LimitField::Exponent);
    }
    let error = Term::product(&[x5, x.clone()], three).unwrap_err();
    assert_limit(&error, LimitField::Exponent);
    let amount = error.exceeded().map(|limit| limit.amount());
    assert_eq!(amount, Some(LimitAmount::Required(5)));
    let roomy = &mut default_context();
    let xy = product(&[x, y], roomy);
    assert_eq!(show(&xy, roomy), "x*y");
}

// ---------------------------------------------------------------------------
// Resource bounds, cancellation and rollback of calls and constants

/// A clock whose reading never changes, so that no run depends on the time.
struct FixedClock(u64);

impl Clock for FixedClock {
    fn now(&mut self) -> u64 {
        self.0
    }

    fn fork(&self) -> Box<dyn Clock> {
        Box::new(FixedClock(self.0))
    }
}

/// A probe that counts its polls and reports cancellation from the poll
/// after the first `cancel_after` polls on, as in `tests/integers.rs`. Each
/// charge polls it once.
#[derive(Clone)]
struct CountingProbe {
    polls: Arc<AtomicU64>,
    cancel_after: u64,
}

impl CountingProbe {
    fn after(cancel_after: u64) -> Self {
        Self {
            polls: Arc::new(AtomicU64::new(0)),
            cancel_after,
        }
    }

    fn never() -> Self {
        Self::after(u64::MAX)
    }

    fn polls(&self) -> u64 {
        self.polls.load(AtomicOrdering::SeqCst)
    }
}

impl CancelProbe for CountingProbe {
    fn is_cancelled(&mut self) -> bool {
        let poll = self.polls.fetch_add(1, AtomicOrdering::SeqCst) + 1;
        poll > self.cancel_after
    }

    fn fork(&self) -> Box<dyn CancelProbe> {
        Box::new(self.clone())
    }
}

/// A context under `limits` whose cancellation is read from `probe`.
fn observed(limits: Limits, probe: &CountingProbe) -> Context {
    Context::with_observers(limits, Box::new(FixedClock(0)), Box::new(probe.clone()))
}

/// The temporary that each run of a representative holds while it runs, so
/// that every node that the run builds is checked together with it and the
/// run must leave `Context::retained()` as it found it.
const HELD: Storage = Storage::new(1, 8);

/// A representative operation of the calls and the constants: its name, its
/// inputs, built beforehand, the operation on them and the display of its
/// result.
struct Representative {
    name: &'static str,
    inputs: Vec<Term>,
    run: fn(&[Term], &mut Context) -> kalyx::Result<Term>,
    result: &'static str,
}

/// The seven representative inputs: the call constructor by parity,
/// $\sin(-2x) = -\sin(2x)$, and by the principal roots of rationals,
/// $\mathrm{rootn}(64, 6) = 2$, $\sqrt{-12} = i \sqrt{12}$ and
/// $\mathrm{rootn}(-4, 4) = 1 + i$; the product $i \cdot i \cdot x = -x$,
/// whose powers of $i$ return to the merging; the power
/// $(\pi x)^3 = \pi^3 x^3$ of a product with a constant; and the power
/// $\sqrt{x}^5 = x^2 \sqrt{x}$ of a root.
fn representatives() -> Vec<Representative> {
    let c = &mut default_context();
    let x = symbol("x", c);
    let i = constant("i", c);
    let pi = constant("pi", c);
    let root = call("sqrt", std::slice::from_ref(&x), c);
    vec![
        Representative {
            name: "sin(-2 x)",
            inputs: vec![times(-2, 1, &x, c)],
            run: |inputs, c| Term::call("sin", inputs, c),
            result: "-sin(2*x)",
        },
        Representative {
            name: "rootn(64, 6)",
            inputs: vec![integer(64, c), integer(6, c)],
            run: |inputs, c| Term::call("rootn", inputs, c),
            result: "2",
        },
        Representative {
            name: "sqrt(-12)",
            inputs: vec![integer(-12, c)],
            run: |inputs, c| Term::call("sqrt", inputs, c),
            result: "i*sqrt(12)",
        },
        Representative {
            name: "rootn(-4, 4)",
            inputs: vec![integer(-4, c), integer(4, c)],
            run: |inputs, c| Term::call("rootn", inputs, c),
            result: "1 + i",
        },
        Representative {
            name: "i i x",
            inputs: vec![i.clone(), i, x.clone()],
            run: |inputs, c| Term::product(inputs, c),
            result: "-x",
        },
        Representative {
            name: "(pi x)^3",
            inputs: vec![product(&[pi, x], c)],
            run: |inputs, c| inputs[0].power(3, c),
            result: "pi^3*x^3",
        },
        Representative {
            name: "sqrt(x)^5",
            inputs: vec![root],
            run: |inputs, c| inputs[0].power(5, c),
            result: "x^2*sqrt(x)",
        },
    ]
}

/// What the checks read of `terms`: the display of each, under limits of
/// its own, and its storage.
fn snapshot(terms: &[Term]) -> Vec<(String, Storage)> {
    let c = &mut context(wide());
    terms
        .iter()
        .map(|term| (show(term, c), term.storage()))
        .collect()
}

/// Runs `representative` on `context` while the context holds the
/// temporary `HELD`, checks that the run, failed or not, leaves its inputs
/// and `Context::retained()` as it found them, and returns its outcome and
/// the work that it charged.
fn held_run(representative: &Representative, mut context: Context) -> (kalyx::Result<Term>, u64) {
    let name = representative.name;
    let inputs = snapshot(&representative.inputs);
    let token = context.reserve(HELD).unwrap();
    let retained = context.retained();
    let outcome = (representative.run)(&representative.inputs, &mut context);
    assert_eq!(context.retained(), retained, "{name}: the retained storage");
    context.release(token);
    assert_eq!(
        snapshot(&representative.inputs),
        inputs,
        "{name}: the inputs"
    );
    (outcome, context.work_used())
}

/// Asserts that `outcome` is the result of `representative`.
fn assert_result(representative: &Representative, outcome: kalyx::Result<Term>) -> Term {
    let term = outcome.unwrap();
    let text = show(&term, &mut context(wide()));
    assert_eq!(text, representative.result, "{}", representative.name);
    term
}

/// The least `max_nodes`, or `max_storage_bytes`, as `field` names, under
/// which `representative` passes with the other limits at their defaults.
/// From the held temporary on, a run that fails names `field` at the scope
/// `Value` with the amount that its check needed, beyond the limit, and that
/// amount is the next limit, so the limit rises to the largest total that a
/// node of the run needs.
fn least_storage(representative: &Representative, field: LimitField) -> u64 {
    let name = representative.name;
    let nodes = field == LimitField::Nodes;
    let mut limit = if nodes { HELD.nodes } else { HELD.bytes };
    loop {
        let limits = if nodes {
            Limits::new().with_max_nodes(limit)
        } else {
            Limits::new().with_max_storage_bytes(limit)
        };
        let (outcome, _) = held_run(representative, context(limits));
        let Err(error) = outcome else {
            return limit;
        };
        assert_limit(&error, field);
        let exceeded = error.exceeded().unwrap();
        assert_eq!(exceeded.scope(), Some(LimitScope::Value), "{name}");
        let needed = exceeded.amount().value();
        assert_eq!(exceeded.amount(), LimitAmount::Required(needed), "{name}");
        assert!(needed > limit, "{name}: {needed} within {limit}");
        limit = needed;
    }
}

// Each representative input of the calls and the constants passes with
// exactly the work, the nodes and the bytes that it needs and fails with one
// unit, one node or one byte less, with `ResourceLimit` naming `max_work`,
// `max_nodes` or `max_storage_bytes`, the allowed value and the amount that
// it needed, the storage fields at the scope `Value`. The amounts are
// measured in the run, not written here: the work of a run that no limit
// stops, and the least node and byte limits under which every node of the
// run, its result among them, fits beside the temporary that the run holds.
// After every run, failed or not, the inputs and `Context::retained()` are
// unchanged.
#[test]
fn representative_calls_and_constants_succeed_at_exact_limits_and_fail_one_below() {
    for representative in &representatives() {
        let name = representative.name;
        let (outcome, work) = held_run(representative, default_context());
        let result = assert_result(representative, outcome).storage();
        let nodes = least_storage(representative, LimitField::Nodes);
        let bytes = least_storage(representative, LimitField::StorageBytes);
        println!(
            "{name}: work {work}, nodes {nodes} and bytes {bytes} with the held {HELD:?}, \
             a result of {result:?}"
        );
        assert!(nodes >= result.nodes + HELD.nodes, "{name}");
        assert!(bytes >= result.bytes + HELD.bytes, "{name}");
        let exact = Limits::new()
            .with_max_work(work)
            .with_max_nodes(nodes)
            .with_max_storage_bytes(bytes);
        let (outcome, used) = held_run(representative, context(exact));
        assert_result(representative, outcome);
        assert_eq!(used, work, "{name}");
        for (below, field, allowed) in [
            (exact.with_max_work(work - 1), LimitField::Work, work - 1),
            (
                exact.with_max_nodes(nodes - 1),
                LimitField::Nodes,
                nodes - 1,
            ),
            (
                exact.with_max_storage_bytes(bytes - 1),
                LimitField::StorageBytes,
                bytes - 1,
            ),
        ] {
            let (outcome, used) = held_run(representative, context(below));
            let error = outcome.unwrap_err();
            assert_limit(&error, field);
            let exceeded = error.exceeded().unwrap();
            assert_eq!(exceeded.allowed(), allowed, "{name}");
            let amount = LimitAmount::Required(allowed + 1);
            assert_eq!(exceeded.amount(), amount, "{name}: {field:?}");
            let scope = (field != LimitField::Work).then_some(LimitScope::Value);
            assert_eq!(exceeded.scope(), scope, "{name}: {field:?}");
            assert!(used < work, "{name}: {field:?}");
        }
    }
}

// Each representative input is run once with a probe that never cancels,
// which counts its charge points $K$, one poll per charge, and then once for
// each $k$ from 1 to $K$ with a probe that cancels at the $k$-th charge
// point: the run fails with `Cancelled` there, having polled $k$ times and
// charged less than the whole run, and leaves its inputs and
// `Context::retained()` unchanged. The term core opens no frame that a
// cancellation would have to close.
#[test]
fn cancellation_at_every_charge_point_of_calls_and_constants() {
    for representative in &representatives() {
        let name = representative.name;
        let probe = CountingProbe::never();
        let (outcome, work) = held_run(representative, observed(Limits::new(), &probe));
        assert_result(representative, outcome);
        let points = probe.polls();
        println!("{name}: {points} charge points, work {work}");
        assert!(points > 0, "{name}");
        for k in 1..=points {
            let probe = CountingProbe::after(k - 1);
            let (outcome, used) = held_run(representative, observed(Limits::new(), &probe));
            let error = outcome.unwrap_err();
            assert_eq!(error.kind(), ErrorKind::Cancelled, "{name}: point {k}");
            assert_eq!(probe.polls(), k, "{name}: point {k}");
            assert!(used < work, "{name}: point {k}");
        }
    }
}

/// $\sin$ applied `levels` times to $\pi x$, built bottom-up through
/// `Term::call`.
fn nested_sines(levels: usize, c: &mut Context) -> kalyx::Result<Term> {
    let pi = Term::constant("pi", c)?;
    let x = Term::symbol("x", c)?;
    let mut term = Term::product(&[pi, x], c)?;
    for _ in 0..levels {
        term = Term::call("sin", std::slice::from_ref(&term), c)?;
    }
    Ok(term)
}

// 100,000 nested calls of $\sin$ around $\pi x$ are built, compared,
// displayed and dropped on a thread with a stack of 2 MiB, with `max_depth`
// raised above their depth, as convention 15 asks: no rule of the call
// constructor applies to them, and every traversal runs over a stack on the
// heap. The term has the depth 100,002, one node per call besides the three
// of $\pi x$, and the bytes of the formula: 7 for $\pi x$ and 7 for each
// call, 3 for its head name and 4 for its argument. A shorter nest comes
// after it, since $\pi x$, a product, comes after a call. Under a
// `max_depth` of 100,001 the last call fails with the depth it needs.
#[test]
fn deeply_nested_calls_build_on_a_two_mebibyte_stack() {
    on_small_stack(|| {
        let levels: u64 = 100_000;
        let c = &mut context(wide());
        let first = nested_sines(100_000, c).unwrap();
        let work = c.work_used();
        let second = nested_sines(100_000, c).unwrap();
        println!("100,000 nested calls: work {work}");
        assert_eq!(first.depth(), levels + 2);
        assert_eq!(first.storage(), Storage::new(levels + 3, 7 * levels + 7));
        assert_eq!(first.compare(&second, c).unwrap(), Ordering::Equal);
        assert!(equal(&first, &second, c));
        let shorter = nested_sines(99_999, c).unwrap();
        assert_eq!(shorter.compare(&first, c).unwrap(), Ordering::Greater);
        assert_eq!(first.compare(&shorter, c).unwrap(), Ordering::Less);
        let text = show(&first, c);
        assert_eq!(text.len() as u64, 5 * levels + 4);
        let expected = ["sin(".repeat(100_000), ")".repeat(100_000)].join("pi*x");
        assert!(text == expected, "{}", &text[text.len() - 40..]);
        assert_eq!(
            format!("{first:?}"),
            "Term { kind: Call, children: 1, size: 100003, depth: 100002, .. }"
        );
        drop(first);
        drop(second);
        drop(shorter);

        let c = &mut context(wide().with_max_depth(levels + 1));
        let error = nested_sines(100_000, c).unwrap_err();
        assert_limit(&error, LimitField::Depth);
        let exceeded = error.exceeded().unwrap();
        assert_eq!(exceeded.scope(), None);
        assert_eq!(exceeded.allowed(), levels + 1);
        assert_eq!(exceeded.amount(), LimitAmount::Required(levels + 2));
    });
}

/// The seed of the random terms: case `index` is drawn from the seed
/// `RANDOM_TERM_SEED + index` alone.
const RANDOM_TERM_SEED: u64 = 0x5EED_0000_0000_0018;

/// The number of random cases.
const RANDOM_TERMS: u64 = 1_000;

/// The levels of operations of a random term.
const RANDOM_DEPTH: u32 = 4;

/// The names of the random calls and their arities: the eleven functions of
/// the function registry.
const RANDOM_CALLS: [(&str, usize); 11] = [
    ("sin", 1),
    ("cos", 1),
    ("tan", 1),
    ("asin", 1),
    ("acos", 1),
    ("atan", 1),
    ("exp", 1),
    ("log", 1),
    ("sqrt", 1),
    ("rootn", 2),
    ("abs", 1),
];

/// Names that the registry does not hold, a reserved name among them, which
/// fail with `Fault(Syntax)`.
const UNREGISTERED_CALLS: [&str; 2] = ["sinh", "pi"];

/// The numbers of the random leaves, as numerator and denominator: 0, 1 and
/// $-1$, at which the point values and the domains of calls act; negative
/// numbers, on which parity and the principal roots act; perfect powers;
/// and fractions.
const RANDOM_NUMBERS: [(i64, i64); 14] = [
    (0, 1),
    (1, 1),
    (-1, 1),
    (2, 1),
    (-2, 1),
    (3, 1),
    (4, 1),
    (6, 1),
    (-4, 1),
    (-12, 1),
    (64, 1),
    (1, 2),
    (-1, 2),
    (-3, 4),
];

/// The exponents of the random powers: small ones of either sign, which
/// reduce the powers of $i$ and of roots and fail on 0, and two beyond the
/// default `max_exponent`, one of them beyond the width of an `i64` too.
const RANDOM_EXPONENTS: [i64; 14] = [-3, -2, -1, -1, 0, 1, 2, 2, 3, 4, 5, 6, 5000, i64::MIN];

/// SplitMix64, a fixed-seed generator written here, as in the other tests;
/// the tests use no external generator.
struct SplitMix64(u64);

impl SplitMix64 {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn below(&mut self, bound: u64) -> u64 {
        self.next() % bound
    }

    fn pick<T: Copy>(&mut self, items: &[T]) -> T {
        items[self.below(items.len() as u64) as usize]
    }
}

/// The draws of one random case, and the faults that they admit.
struct Draw {
    random: SplitMix64,
    /// A call with a name that the registry does not hold or with a wrong
    /// number of arguments was drawn: `Fault(Syntax)`.
    syntax: bool,
    /// A call was drawn: `Fault(OutsideDomain)`.
    domain: bool,
    /// A negative power or a quotient was drawn: `Fault(DivisionByZero)`.
    division: bool,
}

/// The outcome of a random case: the displays of its two terms with their
/// order both ways, or the kind of its error and the exceeded limit.
type RandomOutcome =
    std::result::Result<(String, String, Ordering, Ordering), (ErrorKind, Option<LimitId>)>;

impl Draw {
    /// A random term of at most `depth` levels, built through the public
    /// constructors under `c`: numbers, symbols, the constants, calls,
    /// sums, products, powers, negations, differences and quotients.
    fn term(&mut self, depth: u32, c: &mut Context) -> kalyx::Result<Term> {
        let choice = if depth == 0 {
            self.random.below(3)
        } else {
            self.random.below(10)
        };
        match choice {
            0 => {
                let (numerator, denominator) = self.random.pick(&RANDOM_NUMBERS);
                let value = Rational::new(Integer::from(numerator), Integer::from(denominator), c)?;
                Term::number(value, c)
            }
            1 => Term::symbol(self.random.pick(&["x", "y", "z"]), c),
            2 => Term::constant(self.random.pick(&["pi", "i"]), c),
            3 | 4 => {
                let (mut name, arity) = self.random.pick(&RANDOM_CALLS);
                // One call in 32 has a name that the registry does not hold,
                // and one in 16 one argument too many or too few.
                if self.random.below(32) == 0 {
                    name = self.random.pick(&UNREGISTERED_CALLS);
                    self.syntax = true;
                }
                let count = match self.random.below(32) {
                    0 => arity + 1,
                    1 => arity - 1,
                    _ => arity,
                };
                self.syntax |= count != arity;
                self.domain = true;
                let mut arguments = Vec::new();
                for _ in 0..count {
                    arguments.push(self.term(depth - 1, c)?);
                }
                Term::call(name, &arguments, c)
            }
            5 | 6 => {
                let mut operands = Vec::new();
                for _ in 0..=self.random.below(3) {
                    operands.push(self.term(depth - 1, c)?);
                }
                if choice == 5 {
                    Term::sum(&operands, c)
                } else {
                    Term::product(&operands, c)
                }
            }
            7 => {
                let base = self.term(depth - 1, c)?;
                let exponent = self.random.pick(&RANDOM_EXPONENTS);
                self.division |= exponent < 0;
                base.power(exponent, c)
            }
            8 => {
                let left = self.term(depth - 1, c)?;
                if self.random.below(2) == 0 {
                    left.negate(c)
                } else {
                    let right = self.term(depth - 1, c)?;
                    left.subtract(&right, c)
                }
            }
            _ => {
                let left = self.term(depth - 1, c)?;
                let right = self.term(depth - 1, c)?;
                self.division = true;
                left.divide(&right, c)
            }
        }
    }

    /// Two random terms, compared both ways and displayed.
    fn terms(&mut self, c: &mut Context) -> kalyx::Result<(String, String, Ordering, Ordering)> {
        let first = self.term(RANDOM_DEPTH, c)?;
        let second = self.term(RANDOM_DEPTH, c)?;
        let order = first.compare(&second, c)?;
        let reverse = second.compare(&first, c)?;
        Ok((first.display(c)?, second.display(c)?, order, reverse))
    }
}

/// The default limits, or with one of `max_work`, `max_nodes`,
/// `max_storage_bytes`, `max_depth`, `max_integer_bits`, `max_exponent` and
/// `max_output_bytes` lowered to a random value, small enough that the
/// random terms reach it.
fn random_limits(random: &mut SplitMix64) -> Limits {
    let limits = Limits::new();
    match random.below(10) {
        0 => limits.with_max_work(random.below(2_000)),
        1 => limits.with_max_nodes(random.below(32)),
        2 => limits.with_max_storage_bytes(random.below(256)),
        3 => limits.with_max_depth(random.below(8)),
        4 => limits.with_max_integer_bits(random.below(16)),
        5 => limits.with_max_exponent(random.below(4)),
        6 => limits.with_max_output_bytes(random.below(64)),
        _ => limits,
    }
}

/// Random case `index`: its limits, the outcome of its two terms built under
/// them in a context that holds the temporary `HELD` where the limits admit
/// one, its draws, and whether `Context::retained()` was left unchanged.
fn random_case(index: u64) -> (RandomOutcome, Draw, bool) {
    let mut draw = Draw {
        random: SplitMix64(RANDOM_TERM_SEED + index),
        syntax: false,
        domain: false,
        division: false,
    };
    let mut c = context(random_limits(&mut draw.random));
    let held = c.reserve(HELD);
    let retained = c.retained();
    let outcome = draw.terms(&mut c);
    let unchanged = c.retained() == retained;
    if let Ok(token) = held {
        c.release(token);
    }
    let outcome = outcome.map_err(|error| (error.kind(), error.exceeded().map(|e| e.id().clone())));
    (outcome, draw, unchanged)
}

// 1,000 cases from fixed seeds, each two random terms built through the
// public constructors, the call constructor and the constants among them,
// then compared both ways and displayed, under the default limits or with
// one limit lowered: none panics, and each gives the same outcome when it is
// run again. Each returns its terms, whose orders both ways are opposite, or
// fails with `ResourceLimit` naming a limit, with `Syntax` only where a call
// had a name that the registry does not hold or a wrong number of
// arguments, with `OutsideDomain` only where a call was drawn and with
// `DivisionByZero` only where a negative power or a quotient was drawn; and
// each leaves `Context::retained()` unchanged. Every outcome occurs, and
// some of the terms returned hold calls, $\pi$ and $i$. The seed is
// `0x5EED_0000_0000_0018`, which no other test uses.
#[test]
fn seeded_random_calls_and_constants_do_not_panic() {
    let mut counts = [0_u64; 5];
    let mut holding = [0_u64; 3];
    for index in 0..RANDOM_TERMS {
        let run = catch_unwind(|| random_case(index));
        assert!(
            run.is_ok(),
            "case {index} of the seed {RANDOM_TERM_SEED:#x} panicked"
        );
        let (outcome, draw, unchanged) = run.unwrap();
        assert!(unchanged, "case {index}: the retained storage changed");
        assert_eq!(random_case(index).0, outcome, "case {index}: a second run");
        let slot = match &outcome {
            Ok((first, second, order, reverse)) => {
                assert_eq!(*reverse, order.reverse(), "case {index}");
                // The symbols are `x`, `y` and `z`, so the name of a
                // function in a display is the head of a call.
                let text = [first.as_str(), second.as_str()].join(" ");
                let tokens: Vec<&str> = text.split(|c: char| !c.is_ascii_alphanumeric()).collect();
                let calls = RANDOM_CALLS.iter().any(|(name, _)| tokens.contains(name));
                let found = [calls, tokens.contains(&"pi"), tokens.contains(&"i")];
                for (count, found) in holding.iter_mut().zip(found) {
                    *count += u64::from(found);
                }
                0
            }
            Err((kind, limit)) => {
                let (slot, admitted) = match kind {
                    ErrorKind::ResourceLimit => (1, limit.is_some()),
                    ErrorKind::Fault(FaultKind::Syntax) => (2, draw.syntax),
                    ErrorKind::Fault(FaultKind::OutsideDomain) => (3, draw.domain),
                    ErrorKind::Fault(FaultKind::DivisionByZero) => (4, draw.division),
                    _ => (5, false),
                };
                assert!(admitted, "case {index}: {kind:?} {limit:?}");
                slot
            }
        };
        counts[slot] += 1;
    }
    println!(
        "values, resource limits, syntax, outside the domain, division by zero: {counts:?}; \
         values with calls, pi and i: {holding:?}"
    );
    assert!(counts.iter().all(|count| *count > 0), "{counts:?}");
    assert!(holding.iter().all(|count| *count > 0), "{holding:?}");
}

// ---------------------------------------------------------------------------
// Conditions, formal calls, and free-symbol scoping

#[test]
fn conditions_two_class_separation_rejects_mixed_operands() {
    let c = &mut default_context();
    let x = symbol("x", c);
    let cond = Term::comparison(Relation::Gt, &x, &integer(0, c), c).unwrap();
    let truth_false = Term::truth(false, c).unwrap();
    let truth_true = Term::truth(true, c).unwrap();

    // Value constructors reject conditions.
    assert_fault(
        &Term::sum(std::slice::from_ref(&cond), c).unwrap_err(),
        FaultKind::Syntax,
    );
    assert_fault(
        &Term::sum(&[x.clone(), cond.clone()], c).unwrap_err(),
        FaultKind::Syntax,
    );
    assert_fault(
        &Term::product(std::slice::from_ref(&cond), c).unwrap_err(),
        FaultKind::Syntax,
    );
    assert_fault(
        &Term::product(&[x.clone(), cond.clone()], c).unwrap_err(),
        FaultKind::Syntax,
    );
    for exp in [0_i64, 1, 2, -1] {
        assert_fault(&cond.power(exp, c).unwrap_err(), FaultKind::Syntax);
    }
    assert_fault(&cond.negate(c).unwrap_err(), FaultKind::Syntax);
    assert_fault(&x.subtract(&cond, c).unwrap_err(), FaultKind::Syntax);
    assert_fault(&cond.subtract(&x, c).unwrap_err(), FaultKind::Syntax);
    assert_fault(&x.divide(&cond, c).unwrap_err(), FaultKind::Syntax);
    assert_fault(&cond.divide(&x, c).unwrap_err(), FaultKind::Syntax);
    assert_fault(
        &Term::call("sin", std::slice::from_ref(&cond), c).unwrap_err(),
        FaultKind::Syntax,
    );
    assert_fault(
        &Term::call("rootn", &[x.clone(), cond.clone()], c).unwrap_err(),
        FaultKind::Syntax,
    );
    assert_fault(
        &Term::call("rootn", &[cond.clone(), integer(2, c)], c).unwrap_err(),
        FaultKind::Syntax,
    );

    // Comparison and predicates reject conditions.
    assert_fault(
        &Term::comparison(Relation::Eq, &cond, &x, c).unwrap_err(),
        FaultKind::Syntax,
    );
    assert_fault(
        &Term::comparison(Relation::Eq, &x, &cond, c).unwrap_err(),
        FaultKind::Syntax,
    );
    assert_fault(
        &Term::property("real", &cond, c).unwrap_err(),
        FaultKind::Syntax,
    );
    assert_fault(&Term::defined(&cond, c).unwrap_err(), FaultKind::Syntax);

    // Connectives reject values even in presence of an absorbing or identity truth value.
    assert_fault(&Term::not(&x, c).unwrap_err(), FaultKind::Syntax);
    assert_fault(
        &Term::and(&[truth_false.clone(), x.clone()], c).unwrap_err(),
        FaultKind::Syntax,
    );
    assert_fault(
        &Term::and(&[x.clone(), truth_false.clone()], c).unwrap_err(),
        FaultKind::Syntax,
    );
    assert_fault(
        &Term::and(&[truth_true.clone(), x.clone()], c).unwrap_err(),
        FaultKind::Syntax,
    );
    assert_fault(
        &Term::and(&[cond.clone(), x.clone()], c).unwrap_err(),
        FaultKind::Syntax,
    );
    assert_fault(
        &Term::or(&[truth_true.clone(), x.clone()], c).unwrap_err(),
        FaultKind::Syntax,
    );
    assert_fault(
        &Term::or(&[x.clone(), truth_true.clone()], c).unwrap_err(),
        FaultKind::Syntax,
    );
    assert_fault(
        &Term::or(&[truth_false, x.clone()], c).unwrap_err(),
        FaultKind::Syntax,
    );
    assert_fault(
        &Term::or(&[cond.clone(), x.clone()], c).unwrap_err(),
        FaultKind::Syntax,
    );

    // Formal special forms check classes of all arguments.
    assert_fault(
        &Term::piecewise(&x, &integer(1, c), &integer(2, c), c).unwrap_err(),
        FaultKind::Syntax,
    );
    assert_fault(
        &Term::piecewise(&truth_true, &cond, &integer(2, c), c).unwrap_err(),
        FaultKind::Syntax,
    );
    assert_fault(
        &Term::piecewise(&truth_true, &integer(1, c), &cond, c).unwrap_err(),
        FaultKind::Syntax,
    );
    assert_fault(
        &Term::derivative(&cond, "x", &integer(1, c), c).unwrap_err(),
        FaultKind::Syntax,
    );
    assert_fault(
        &Term::derivative(&x, "x", &cond, c).unwrap_err(),
        FaultKind::Syntax,
    );
    assert_fault(
        &Term::substitute(&cond, &[("x", integer(1, c))], c).unwrap_err(),
        FaultKind::Syntax,
    );
    assert_fault(
        &Term::substitute(&x, &[("x", cond.clone())], c).unwrap_err(),
        FaultKind::Syntax,
    );
    assert_fault(
        &Term::substitute(&x, &[("x", integer(1, c)), ("y", cond)], c).unwrap_err(),
        FaultKind::Syntax,
    );
}

#[test]
fn condition_property_validation_accepts_nine_names_and_rejects_others() {
    let c = &mut default_context();
    let x = symbol("x", c);
    let names = [
        "complex",
        "real",
        "integer",
        "positive",
        "negative",
        "nonnegative",
        "nonpositive",
        "zero",
        "nonzero",
    ];
    for name in names {
        let pred = Term::property(name, &x, c).unwrap();
        assert_eq!(show(&pred, c), format!("is_{name}(x)"));
        let (shape, children) = pred.as_condition().unwrap();
        assert_eq!(shape, &CondShape::Predicate(String::from(name)));
        assert_eq!(children.len(), 1);
    }

    let empty = Term::property("", &x, c).unwrap_err();
    assert_fault(&empty, FaultKind::Syntax);
    assert_eq!(empty.span(), Span::new(0, 0));

    let bad_char = Term::property("real-1", &x, c).unwrap_err();
    assert_fault(&bad_char, FaultKind::Syntax);
    assert_eq!(bad_char.span(), Span::new(4, 5));

    for unknown in ["Real", "even", "prime", "pi"] {
        let err = Term::property(unknown, &x, c).unwrap_err();
        assert_fault(&err, FaultKind::Syntax);
        assert_eq!(err.span(), Span::new(0, unknown.len()));
    }
}

#[test]
fn condition_strong_kleene_normalization_and_no_complement_cancellation() {
    let c = &mut default_context();
    let x = symbol("x", c);
    let y = symbol("y", c);
    let zero = integer(0, c);
    let t = Term::truth(true, c).unwrap();
    let f = Term::truth(false, c).unwrap();
    let cx = Term::comparison(Relation::Eq, &x, &zero, c).unwrap();
    let cy = Term::comparison(Relation::Gt, &y, &zero, c).unwrap();

    // Negation identities.
    assert!(equal(&Term::not(&t, c).unwrap(), &f, c));
    assert!(equal(&Term::not(&f, c).unwrap(), &t, c));
    let ncx = Term::not(&cx, c).unwrap();
    assert!(equal(&Term::not(&ncx, c).unwrap(), &cx, c));

    // Empty and singleton connectives.
    assert!(equal(&Term::and(&[], c).unwrap(), &t, c));
    assert!(equal(&Term::or(&[], c).unwrap(), &f, c));
    assert!(equal(
        &Term::and(std::slice::from_ref(&cx), c).unwrap(),
        &cx,
        c
    ));
    assert!(equal(
        &Term::or(std::slice::from_ref(&cx), c).unwrap(),
        &cx,
        c
    ));

    // Identity, absorption, flattening, sorting, and deduplication.
    let nested_and = Term::and(&[cy.clone(), cx.clone()], c).unwrap();
    let flat_and = Term::and(&[t.clone(), nested_and.clone(), cx.clone()], c).unwrap();
    assert!(equal(
        &flat_and,
        &Term::and(&[cx.clone(), cy.clone()], c).unwrap(),
        c
    ));
    assert_eq!(show(&flat_and, c), "and(x == 0, y > 0)");

    let absorbed_and = Term::and(
        &[cx.clone(), Term::and(&[f.clone(), cy.clone()], c).unwrap()],
        c,
    )
    .unwrap();
    assert!(equal(&absorbed_and, &f, c));

    let absorbed_or = Term::or(
        &[cx.clone(), Term::or(&[t.clone(), cy.clone()], c).unwrap()],
        c,
    )
    .unwrap();
    assert!(equal(&absorbed_or, &t, c));

    let flat_or = Term::or(&[f, cy, cx.clone(), cx.clone()], c).unwrap();
    assert_eq!(show(&flat_or, c), "or(x == 0, y > 0)");

    // Strong Kleene: c and not(c) never cancel (c could be undefined).
    let both_and = Term::and(&[cx.clone(), ncx.clone()], c).unwrap();
    assert_eq!(show(&both_and, c), "and(x == 0, not(x == 0))");
    let both_or = Term::or(&[cx, ncx], c).unwrap();
    assert_eq!(show(&both_or, c), "or(x == 0, not(x == 0))");
}

#[test]
fn condition_display_and_truth_keyword_parentheses() {
    let c = &mut default_context();
    let x = symbol("x", c);
    let y = symbol("y", c);
    let sym_true = symbol("true", c);
    let sym_false = symbol("false", c);

    assert_eq!(show(&Term::truth(true, c).unwrap(), c), "true");
    assert_eq!(show(&Term::truth(false, c).unwrap(), c), "false");
    assert_eq!(
        show(&Term::defined(&x.power(-1, c).unwrap(), c).unwrap(), c),
        "defined(x^(-1))"
    );

    for (rel, op) in [
        (Relation::Eq, "=="),
        (Relation::Ne, "!="),
        (Relation::Lt, "<"),
        (Relation::Le, "<="),
        (Relation::Gt, ">"),
        (Relation::Ge, ">="),
    ] {
        assert_eq!(rel.symbol(), op);
        let cmp = Term::comparison(rel, &x, &y, c).unwrap();
        assert_eq!(show(&cmp, c), format!("x {op} y"));
    }

    // Left side starting with symbol `true` or `false` is wrapped in parentheses.
    let c1 = Term::comparison(Relation::Eq, &sym_true, &x, c).unwrap();
    assert_eq!(show(&c1, c), "(true) == x");
    let c2 = Term::comparison(Relation::Lt, &sym_false, &y, c).unwrap();
    assert_eq!(show(&c2, c), "(false) < y");
    let sum_true = sum(&[sym_true.clone(), x.clone()], c);
    let c3 = Term::comparison(Relation::Eq, &sum_true, &y, c).unwrap();
    assert_eq!(show(&c3, c), "(true + x) == y");
    let prod_true = product(&[sym_true.clone(), x.clone()], c);
    let c4 = Term::comparison(Relation::Eq, &prod_true, &y, c).unwrap();
    assert_eq!(show(&c4, c), "(true*x) == y");
    let pow_true = power(&sym_true, 2, c);
    let c5 = Term::comparison(Relation::Eq, &pow_true, &y, c).unwrap();
    assert_eq!(show(&c5, c), "(true^2) == y");

    // Left side starting with a non-keyword token is not parenthesized.
    let two_plus_true = sum(&[integer(2, c), sym_true.clone()], c);
    assert_eq!(
        show(
            &Term::comparison(Relation::Eq, &two_plus_true, &y, c).unwrap(),
            c
        ),
        "2 + true == y"
    );
    let neg_true = sym_true.negate(c).unwrap();
    assert_eq!(
        show(
            &Term::comparison(Relation::Eq, &neg_true, &y, c).unwrap(),
            c
        ),
        "-true == y"
    );
    let factor_sum = product(&[sum_true.clone(), y.clone()], c);
    assert_eq!(
        show(
            &Term::comparison(Relation::Eq, &factor_sum, &x, c).unwrap(),
            c
        ),
        "y*(true + x) == x"
    );
    let pow_sum = power(&sum_true, 2, c);
    assert_eq!(
        show(&Term::comparison(Relation::Eq, &pow_sum, &y, c).unwrap(), c),
        "(true + x)^2 == y"
    );
    assert_eq!(
        show(
            &Term::comparison(Relation::Eq, &x, &sym_true, c).unwrap(),
            c
        ),
        "x == true"
    );
}

#[test]
fn formal_calls_piecewise_derivative_and_substitute() {
    let c = &mut default_context();
    let x = symbol("x", c);
    let y = symbol("y", c);
    let z = symbol("z", c);
    let zero = integer(0, c);
    let one = integer(1, c);
    let two = integer(2, c);
    let t = Term::truth(true, c).unwrap();
    let f = Term::truth(false, c).unwrap();

    // piecewise on truth drops unselected branch (including negative bases).
    let inv = x.power(-1, c).unwrap();
    let pw_t = Term::piecewise(&t, &one, &inv, c).unwrap();
    assert!(equal(&pw_t, &one, c));
    assert!(!pw_t.has_negative_power());
    let pw_f = Term::piecewise(&f, &inv, &two, c).unwrap();
    assert!(equal(&pw_f, &two, c));

    // piecewise on non-truth builds Formal call.
    let cond = Term::comparison(Relation::Gt, &x, &zero, c).unwrap();
    let pw = Term::piecewise(&cond, &one, &two, c).unwrap();
    assert_eq!(pw.kind(), TermKind::Call);
    assert_eq!(pw.as_call(), Some("piecewise"));
    assert_eq!(pw.call_class(), Some(CallClass::Formal));
    assert_eq!(show(&pw, c), "piecewise(x > 0, 1, 2)");

    // derivative: order 0 reduces; positive order stores [expr, sym(var), order].
    let d0 = Term::derivative(&x, "x", &zero, c).unwrap();
    assert!(equal(&d0, &x, c));
    let d0_neg = Term::derivative(&inv, "x", &zero, c).unwrap();
    assert!(equal(&d0_neg, &inv, c));
    assert!(d0_neg.has_negative_power());
    let x_sq = power(&x, 2, c);
    let d2 = Term::derivative(&x_sq, "x", &two, c).unwrap();
    assert_eq!(d2.call_class(), Some(CallClass::Formal));
    assert_eq!(d2.as_call(), Some("derivative"));
    assert_eq!(show(&d2, c), "derivative(x^2, x, 2)");
    let (expr, var, ord) = d2.as_derivative().unwrap();
    assert!(equal(expr, &x_sq, c));
    assert_eq!(var, "x");
    assert!(equal(ord, &two, c));
    assert!(pw.as_derivative().is_none());

    // derivative errors (including order = 0 checking variable validity).
    for reserved in ["pi", "i", "undefined"] {
        assert_fault(
            &Term::derivative(&x, reserved, &one, c).unwrap_err(),
            FaultKind::Unsupported,
        );
        assert_fault(
            &Term::derivative(&x, reserved, &zero, c).unwrap_err(),
            FaultKind::Unsupported,
        );
    }
    for invalid in ["1x", ""] {
        assert_fault(
            &Term::derivative(&x, invalid, &one, c).unwrap_err(),
            FaultKind::Syntax,
        );
        assert_fault(
            &Term::derivative(&x, invalid, &zero, c).unwrap_err(),
            FaultKind::Syntax,
        );
    }
    for bad_order in [
        integer(-1, c),
        rational(1, 2, c),
        y.clone(),
        constant("pi", c),
    ] {
        assert_fault(
            &Term::derivative(&x, "x", &bad_order, c).unwrap_err(),
            FaultKind::OutsideDomain,
        );
    }
    let max_ord = Term::derivative(&x, "x", &integer(4096, c), c).unwrap();
    assert_eq!(show(&max_ord, c), "derivative(x, x, 4096)");
    let over_ord = Term::derivative(&x, "x", &integer(4097, c), c).unwrap_err();
    assert_limit(&over_ord, LimitField::Exponent);
    let exceeded = over_ord.exceeded().unwrap();
    assert_eq!(exceeded.allowed(), 4096);
    assert_eq!(exceeded.amount(), LimitAmount::Required(4097));

    // substitute: sorts bindings, formats with `=`, exposes accessors.
    let target = sum(&[x.clone(), y.clone()], c);
    let sub = Term::substitute(&target, &[("y", two.clone()), ("x", one.clone())], c).unwrap();
    assert_eq!(sub.call_class(), Some(CallClass::Formal));
    assert_eq!(sub.as_call(), Some("substitute"));
    assert_eq!(show(&sub, c), "substitute(x + y, x = 1, y = 2)");
    assert!(equal(sub.as_substitute_target().unwrap(), &target, c));
    assert_eq!(sub.substitute_binding_count(), Some(2));
    let (n0, v0) = sub.substitute_binding(0).unwrap();
    let (n1, v1) = sub.substitute_binding(1).unwrap();
    assert_eq!(n0, "x");
    assert!(equal(v0, &one, c));
    assert_eq!(n1, "y");
    assert!(equal(v1, &two, c));
    assert!(sub.substitute_binding(2).is_none());

    // Order-independence of bindings across 3+ bindings.
    let sub2 = Term::substitute(&target, &[("x", one.clone()), ("y", two.clone())], c).unwrap();
    assert!(equal(&sub, &sub2, c));
    let sub3 = Term::substitute(
        &target,
        &[("z", integer(3, c)), ("a", one.clone()), ("m", two)],
        c,
    )
    .unwrap();
    assert_eq!(show(&sub3, c), "substitute(x + y, a = 1, m = 2, z = 3)");

    // substitute errors: empty, duplicate, reserved, malformed.
    assert_fault(
        &Term::substitute(&target, &[], c).unwrap_err(),
        FaultKind::Syntax,
    );
    assert_fault(
        &Term::substitute(&target, &[("x", one.clone()), ("x", z.clone())], c).unwrap_err(),
        FaultKind::Syntax,
    );
    assert_fault(
        &Term::substitute(
            &target,
            &[("x", one.clone()), ("y", one.clone()), ("x", z)],
            c,
        )
        .unwrap_err(),
        FaultKind::Syntax,
    );
    for reserved in ["pi", "i", "undefined"] {
        assert_fault(
            &Term::substitute(&target, &[(reserved, one.clone())], c).unwrap_err(),
            FaultKind::Unsupported,
        );
    }
    for bad in ["bad-name", ""] {
        assert_fault(
            &Term::substitute(&target, &[(bad, y.clone())], c).unwrap_err(),
            FaultKind::Syntax,
        );
    }
}

#[test]
fn free_symbols_and_has_free_symbol_scope_rules() {
    let c = &mut default_context();
    let x = symbol("x", c);
    let y = symbol("y", c);
    let z = symbol("z", c);
    let one = integer(1, c);
    let two = integer(2, c);
    let pi = constant("pi", c);

    assert!(!one.has_free_symbol(c).unwrap());
    assert!(one.free_symbols(c).unwrap().is_empty());
    assert!(!pi.has_free_symbol(c).unwrap());
    assert!(pi.free_symbols(c).unwrap().is_empty());

    // derivative skips only arg 1 (variable), leaving occurrences inside expr free.
    let deriv_closed = Term::derivative(&one, "x", &one, c).unwrap();
    assert!(!deriv_closed.has_free_symbol(c).unwrap());
    assert!(deriv_closed.free_symbols(c).unwrap().is_empty());

    let x_sq = power(&x, 2, c);
    let deriv_open = Term::derivative(&sum(&[x.clone(), y.clone()], c), "x", &one, c).unwrap();
    assert!(deriv_open.has_free_symbol(c).unwrap());
    assert_eq!(deriv_open.free_symbols(c).unwrap(), vec!["x", "y"]);

    let deriv_x2 = Term::derivative(&x_sq, "x", &one, c).unwrap();
    assert!(deriv_x2.has_free_symbol(c).unwrap());
    assert_eq!(deriv_x2.free_symbols(c).unwrap(), vec!["x"]);

    let deriv_pi = Term::derivative(&pi, "x", &one, c).unwrap();
    assert!(!deriv_pi.has_free_symbol(c).unwrap());
    assert!(deriv_pi.free_symbols(c).unwrap().is_empty());

    // substitute binds names inside u while keeping rhs values in outer scope.
    let sub_closed = Term::substitute(&x_sq, &[("x", two.clone())], c).unwrap();
    assert!(!sub_closed.has_free_symbol(c).unwrap());
    assert!(sub_closed.free_symbols(c).unwrap().is_empty());

    let sub_rhs = Term::substitute(&x_sq, &[("x", x.clone())], c).unwrap();
    assert!(sub_rhs.has_free_symbol(c).unwrap());
    assert_eq!(sub_rhs.free_symbols(c).unwrap(), vec!["x"]);

    let sub_y = Term::substitute(&x_sq, &[("x", y.clone())], c).unwrap();
    assert!(sub_y.has_free_symbol(c).unwrap());
    assert_eq!(sub_y.free_symbols(c).unwrap(), vec!["y"]);

    let sub_xy_closed =
        Term::substitute(&sum(&[x.clone(), y.clone()], c), &[("x", two.clone())], c).unwrap();
    assert!(sub_xy_closed.has_free_symbol(c).unwrap());
    assert_eq!(sub_xy_closed.free_symbols(c).unwrap(), vec!["y"]);

    let sub_mixed = Term::substitute(&sum(&[x.clone(), y.clone()], c), &[("x", z)], c).unwrap();
    assert!(sub_mixed.has_free_symbol(c).unwrap());
    assert_eq!(sub_mixed.free_symbols(c).unwrap(), vec!["y", "z"]);

    // Interaction between substitute and derivative.
    let sub_deriv_closed = Term::substitute(&deriv_x2, &[("x", two.clone())], c).unwrap();
    assert!(!sub_deriv_closed.has_free_symbol(c).unwrap());
    assert!(sub_deriv_closed.free_symbols(c).unwrap().is_empty());
    let deriv_sub_closed = Term::derivative(&sub_closed, "x", &one, c).unwrap();
    assert!(!deriv_sub_closed.has_free_symbol(c).unwrap());
    assert!(deriv_sub_closed.free_symbols(c).unwrap().is_empty());

    // Nested substitute: inner rhs sees outer binding; inner binding stays local.
    let inner = Term::substitute(&y, &[("y", x.clone())], c).unwrap();
    let outer_closed = Term::substitute(&inner, &[("x", two.clone())], c).unwrap();
    assert!(!outer_closed.has_free_symbol(c).unwrap());
    assert!(outer_closed.free_symbols(c).unwrap().is_empty());

    let outer_shadowed = Term::substitute(
        &sum(
            &[
                x.clone(),
                Term::substitute(&y, &[("y", y.clone())], c).unwrap(),
            ],
            c,
        ),
        &[("x", one.clone())],
        c,
    )
    .unwrap();
    assert!(outer_shadowed.has_free_symbol(c).unwrap());
    assert_eq!(outer_shadowed.free_symbols(c).unwrap(), vec!["y"]);

    // Conditions and piecewise expose free symbols.
    let cond = Term::and(
        &[
            Term::comparison(Relation::Eq, &x, &pi, c).unwrap(),
            Term::property("real", &y, c).unwrap(),
        ],
        c,
    )
    .unwrap();
    assert_eq!(cond.free_symbols(c).unwrap(), vec!["x", "y"]);

    let pw_open = Term::piecewise(
        &Term::comparison(Relation::Gt, &x, &integer(0, c), c).unwrap(),
        &y,
        &symbol("z", c),
        c,
    )
    .unwrap();
    assert_eq!(pw_open.free_symbols(c).unwrap(), vec!["x", "y", "z"]);
    let pw_bound = Term::substitute(
        &Term::piecewise(
            &Term::comparison(Relation::Gt, &x, &integer(0, c), c).unwrap(),
            &y,
            &one,
            c,
        )
        .unwrap(),
        &[("x", two), ("y", integer(3, c))],
        c,
    )
    .unwrap();
    assert!(!pw_bound.has_free_symbol(c).unwrap());
    assert!(pw_bound.free_symbols(c).unwrap().is_empty());
}

/// Representative traversal (returning a non-Term value) for bounds and cancellation checks.
struct TraversalRepresentative {
    name: &'static str,
    inputs: Vec<Term>,
    run: fn(&[Term], &mut Context) -> kalyx::Result<String>,
    expected: &'static str,
    checks_output: bool,
}

fn condition_formal_representatives() -> Vec<Representative> {
    let c = &mut default_context();
    let x = symbol("x", c);
    let y = symbol("y", c);
    let zero = integer(0, c);
    let one = integer(1, c);
    let two = integer(2, c);
    let x_inv = power(&x, -1, c);
    let c_not = Term::not(&Term::comparison(Relation::Eq, &x, &zero, c).unwrap(), c).unwrap();
    let c_and = Term::and(
        &[
            Term::property("real", &y, c).unwrap(),
            Term::defined(&x_inv, c).unwrap(),
        ],
        c,
    )
    .unwrap();
    let cond_gt = Term::comparison(Relation::Gt, &x, &zero, c).unwrap();
    let x_plus_one = sum(&[x.clone(), one.clone()], c);
    let x_sq_plus_y = sum(&[power(&x, 2, c), y.clone()], c);
    let x_plus_y = sum(&[x, y], c);
    vec![
        Representative {
            name: "and(not(x == 0), and(is_real(y), defined(x^(-1))))",
            inputs: vec![c_not, c_and],
            run: |inputs, c| Term::and(inputs, c),
            result: "and(is_real(y), defined(x^(-1)), not(x == 0))",
        },
        Representative {
            name: "piecewise(x > 0, x + 1, y)",
            inputs: vec![cond_gt, x_plus_one, symbol("y", c)],
            run: |inputs, c| Term::piecewise(&inputs[0], &inputs[1], &inputs[2], c),
            result: "piecewise(x > 0, 1 + x, y)",
        },
        Representative {
            name: "derivative(x^2 + y, x, 2)",
            inputs: vec![x_sq_plus_y, two.clone()],
            run: |inputs, c| Term::derivative(&inputs[0], "x", &inputs[1], c),
            result: "derivative(y + x^2, x, 2)",
        },
        Representative {
            name: "substitute(x + y, y = 2, x = 1)",
            inputs: vec![x_plus_y, two, one],
            run: |inputs, c| {
                Term::substitute(
                    &inputs[0],
                    &[("y", inputs[1].clone()), ("x", inputs[2].clone())],
                    c,
                )
            },
            result: "substitute(x + y, x = 1, y = 2)",
        },
    ]
}

fn traversal_representatives() -> Vec<TraversalRepresentative> {
    let c = &mut default_context();
    let x = symbol("x", c);
    let y = symbol("y", c);
    let z = symbol("z", c);
    let one = integer(1, c);
    let two = integer(2, c);
    let sub_closed =
        Term::substitute(&sum(&[x.clone(), y.clone()], c), &[("x", two.clone())], c).unwrap();
    let sub_three = Term::substitute(
        &sum(&[x.clone(), y.clone(), z], c),
        &[("x", two.clone())],
        c,
    )
    .unwrap();
    let cmp_left = Term::and(
        &[
            Term::comparison(Relation::Eq, &x, &integer(0, c), c).unwrap(),
            Term::property("real", &y, c).unwrap(),
        ],
        c,
    )
    .unwrap();
    let cmp_right = Term::and(
        &[
            Term::comparison(Relation::Eq, &x, &integer(0, c), c).unwrap(),
            Term::property("positive", &y, c).unwrap(),
        ],
        c,
    )
    .unwrap();
    let sym_true = symbol("true", c);
    let kw_cmp = Term::comparison(Relation::Eq, &sum(&[sym_true, x.clone()], c), &y, c).unwrap();
    let deriv = Term::derivative(&power(&x, 2, c), "x", &two, c).unwrap();
    let pw_disp = Term::piecewise(&kw_cmp, &one, &deriv, c).unwrap();
    vec![
        TraversalRepresentative {
            name: "has_free_symbol(substitute(x + y, x = 2))",
            inputs: vec![sub_closed],
            run: |inputs, c| Ok(inputs[0].has_free_symbol(c)?.to_string()),
            expected: "true",
            checks_output: false,
        },
        TraversalRepresentative {
            name: "free_symbols(substitute(x + y + z, x = 2))",
            inputs: vec![sub_three],
            run: |inputs, c| Ok(inputs[0].free_symbols(c)?.join(",")),
            expected: "y,z",
            checks_output: false,
        },
        TraversalRepresentative {
            name: "compare(and(x == 0, is_real(y)), and(x == 0, is_positive(y)))",
            inputs: vec![cmp_left, cmp_right],
            run: |inputs, c| Ok(format!("{:?}", inputs[0].compare(&inputs[1], c)?)),
            expected: "Greater",
            checks_output: false,
        },
        TraversalRepresentative {
            name: "display(piecewise((true + x) == y, 1, derivative(x^2, x, 2)))",
            inputs: vec![pw_disp],
            run: |inputs, c| inputs[0].display(c),
            expected: "piecewise((true + x) == y, 1, derivative(x^2, x, 2))",
            checks_output: true,
        },
    ]
}

fn held_traversal_run(
    rep: &TraversalRepresentative,
    mut context: Context,
) -> (kalyx::Result<String>, u64, u64) {
    let name = rep.name;
    let inputs = snapshot(&rep.inputs);
    let token = context.reserve(HELD).unwrap();
    let retained = context.retained();
    let outcome = (rep.run)(&rep.inputs, &mut context);
    assert_eq!(context.retained(), retained, "{name}: retained storage");
    context.release(token);
    assert_eq!(snapshot(&rep.inputs), inputs, "{name}: inputs");
    (outcome, context.work_used(), context.output_used())
}

#[test]
fn representative_conditions_and_formal_calls_succeed_at_exact_limits_and_fail_one_below() {
    for rep in &condition_formal_representatives() {
        let name = rep.name;
        let (outcome, work) = held_run(rep, default_context());
        let term = assert_result(rep, outcome);
        let depth = term.depth();
        let nodes = least_storage(rep, LimitField::Nodes);
        let bytes = least_storage(rep, LimitField::StorageBytes);
        let exact = Limits::new()
            .with_max_work(work)
            .with_max_nodes(nodes)
            .with_max_storage_bytes(bytes)
            .with_max_depth(depth);
        let (outcome, used) = held_run(rep, context(exact));
        assert_result(rep, outcome);
        assert_eq!(used, work, "{name}");

        for (below, field, allowed) in [
            (exact.with_max_work(work - 1), LimitField::Work, work - 1),
            (
                exact.with_max_nodes(nodes - 1),
                LimitField::Nodes,
                nodes - 1,
            ),
            (
                exact.with_max_storage_bytes(bytes - 1),
                LimitField::StorageBytes,
                bytes - 1,
            ),
            (
                exact.with_max_depth(depth - 1),
                LimitField::Depth,
                depth - 1,
            ),
        ] {
            let (outcome, used) = held_run(rep, context(below));
            let error = outcome.unwrap_err();
            assert_limit(&error, field);
            let exceeded = error.exceeded().unwrap();
            assert_eq!(exceeded.allowed(), allowed, "{name}: {field:?}");
            assert_eq!(
                exceeded.amount(),
                LimitAmount::Required(allowed + 1),
                "{name}: {field:?}"
            );
            let expected_scope = if matches!(field, LimitField::Nodes | LimitField::StorageBytes) {
                Some(LimitScope::Value)
            } else {
                None
            };
            assert_eq!(exceeded.scope(), expected_scope, "{name}: {field:?}");
            assert!(used < work, "{name}: {field:?}");
        }
    }

    for rep in &traversal_representatives() {
        let name = rep.name;
        let (outcome, work, out_bytes) = held_traversal_run(rep, default_context());
        assert_eq!(outcome.unwrap(), rep.expected, "{name}");
        let exact = Limits::new()
            .with_max_work(work)
            .with_max_output_bytes(out_bytes.max(1));
        let (outcome, used, _) = held_traversal_run(rep, context(exact));
        assert_eq!(outcome.unwrap(), rep.expected, "{name}");
        assert_eq!(used, work, "{name}");

        let (outcome, used, _) = held_traversal_run(rep, context(exact.with_max_work(work - 1)));
        let err = outcome.unwrap_err();
        assert_limit(&err, LimitField::Work);
        let exceeded = err.exceeded().unwrap();
        assert_eq!(exceeded.allowed(), work - 1, "{name}");
        assert_eq!(exceeded.amount(), LimitAmount::Required(work), "{name}");
        assert!(used < work, "{name}");

        if rep.checks_output {
            let (outcome, _, used_out) =
                held_traversal_run(rep, context(exact.with_max_output_bytes(out_bytes - 1)));
            let err = outcome.unwrap_err();
            assert_limit(&err, LimitField::OutputBytes);
            assert!(used_out < out_bytes, "{name}");
        }
    }
}

#[test]
fn cancellation_at_every_charge_point_of_conditions_formal_calls_and_free_symbols() {
    for rep in &condition_formal_representatives() {
        let name = rep.name;
        let probe = CountingProbe::never();
        let (outcome, work) = held_run(rep, observed(Limits::new(), &probe));
        assert_result(rep, outcome);
        let points = probe.polls();
        assert!(points > 0, "{name}");
        for k in 1..=points {
            let probe = CountingProbe::after(k - 1);
            let (outcome, used) = held_run(rep, observed(Limits::new(), &probe));
            let error = outcome.unwrap_err();
            assert_eq!(error.kind(), ErrorKind::Cancelled, "{name}: point {k}");
            assert_eq!(probe.polls(), k, "{name}: point {k}");
            assert!(used < work, "{name}: point {k}");
        }
    }

    for rep in &traversal_representatives() {
        let name = rep.name;
        let probe = CountingProbe::never();
        let (outcome, work, _) = held_traversal_run(rep, observed(Limits::new(), &probe));
        assert_eq!(outcome.unwrap(), rep.expected, "{name}");
        let points = probe.polls();
        assert!(points > 0, "{name}");
        for k in 1..=points {
            let probe = CountingProbe::after(k - 1);
            let (outcome, used, _) = held_traversal_run(rep, observed(Limits::new(), &probe));
            let error = outcome.unwrap_err();
            assert_eq!(error.kind(), ErrorKind::Cancelled, "{name}: point {k}");
            assert_eq!(probe.polls(), k, "{name}: point {k}");
            assert!(used < work, "{name}: point {k}");
        }
    }
}

#[test]
fn deep_conditions_and_formal_calls_run_on_two_mebibyte_stack() {
    use kalyx::assumptions::{Assumptions, Property};
    use kalyx::{Evidence, Truth};

    on_small_stack(|| {
        let limits = wide();
        let c = &mut context(limits);
        let x = symbol("x", c);
        let y = symbol("y", c);
        let one = integer(1, c);

        // Deep alternating `or` / `and` chain (25,000 levels).
        let mut cond = Term::comparison(Relation::Gt, &x, &integer(0, c), c).unwrap();
        let mut step = 0;
        while step < 25_000 {
            let branch = Term::comparison(Relation::Lt, &y, &integer(step + 1, c), c).unwrap();
            cond = if step % 2 == 0 {
                Term::or(&[cond, branch], c).unwrap()
            } else {
                Term::and(&[cond, branch], c).unwrap()
            };
            step += 1;
        }
        let pw = Term::piecewise(&cond, &x, &one, c).unwrap();
        assert!(pw.has_free_symbol(c).unwrap());
        assert_eq!(pw.free_symbols(c).unwrap(), vec!["x", "y"]);
        assert!(pw.equals(&pw, c).unwrap());
        assert!(pw.display(c).unwrap().starts_with("piecewise("));

        // Deep `not` chain via `not(and(c_i, prev))` so `not` never collapses.
        let mut deep_not = Term::comparison(Relation::Eq, &x, &one, c).unwrap();
        let mut step = 0;
        while step < 5_000 {
            let guard = Term::comparison(Relation::Lt, &y, &integer(step + 2, c), c).unwrap();
            let joined = Term::and(&[deep_not, guard], c).unwrap();
            deep_not = Term::not(&joined, c).unwrap();
            step += 1;
        }
        assert!(deep_not.has_free_symbol(c).unwrap());
        assert_eq!(deep_not.free_symbols(c).unwrap(), vec!["x", "y"]);
        assert!(deep_not.equals(&deep_not, c).unwrap());
        assert!(deep_not.display(c).unwrap().starts_with("not(and("));

        // Deep `piecewise` and `substitute` chains.
        let mut deep_pw = x.clone();
        let mut deep_sub = x.clone();
        let mut step = 0;
        while step < 10_000 {
            let guard = Term::comparison(Relation::Gt, &x, &integer(step, c), c).unwrap();
            deep_pw = Term::piecewise(&guard, &deep_pw, &one, c).unwrap();
            deep_sub = Term::substitute(&deep_sub, &[("x", one.clone())], c).unwrap();
            step += 1;
        }
        let deep_pw2 = {
            let mut copy = x.clone();
            let mut step = 0;
            while step < 10_000 {
                let guard = Term::comparison(Relation::Gt, &x, &integer(step, c), c).unwrap();
                copy = Term::piecewise(&guard, &copy, &one, c).unwrap();
                step += 1;
            }
            copy
        };
        assert_eq!(deep_pw.compare(&deep_pw2, c).unwrap(), Ordering::Equal);
        assert!(deep_pw.has_free_symbol(c).unwrap());
        assert_eq!(deep_pw.free_symbols(c).unwrap(), vec!["x"]);
        assert!(deep_pw.display(c).unwrap().starts_with("piecewise("));

        assert!(!deep_sub.has_free_symbol(c).unwrap());
        assert!(deep_sub.free_symbols(c).unwrap().is_empty());
        assert!(deep_sub.equals(&deep_sub, c).unwrap());
        assert!(deep_sub.display(c).unwrap().starts_with("substitute("));

        // Assumptions::query on deep condition (Syntax) and deep formal calls.
        let scope = Assumptions::new()
            .with("x", Property::Positive, true, c)
            .unwrap();
        for deep_cond in [&cond, &deep_not] {
            assert_fault(
                &scope.query(deep_cond, Property::Real, c).unwrap_err(),
                FaultKind::Syntax,
            );
        }
        for deep_formal in [&pw, &deep_pw, &deep_sub] {
            assert_eq!(
                scope.query(deep_formal, Property::Positive, c).unwrap(),
                (Truth::Unknown, Evidence::Unknown)
            );
            assert_eq!(
                scope.query(deep_formal, Property::Complex, c).unwrap(),
                (Truth::True, Evidence::Proved)
            );
        }

        // `max_depth` one below required depth fails cleanly with `LimitField::Depth`.
        let depth = deep_pw.depth();
        let tight = &mut context(wide().with_max_depth(depth - 1));
        let guard = Term::comparison(Relation::Gt, &x, &one, tight).unwrap();
        let err = Term::piecewise(&guard, &deep_pw, &one, tight).unwrap_err();
        assert_limit(&err, LimitField::Depth);
        let exceeded = err.exceeded().unwrap();
        assert_eq!(exceeded.scope(), None);
        assert_eq!(exceeded.allowed(), depth - 1);
        assert_eq!(exceeded.amount(), LimitAmount::Required(depth + 1));

        drop(deep_pw2);
        drop(deep_pw);
        drop(deep_sub);
        drop(deep_not);
        drop(pw);
        drop(cond);
    });
}

#[test]
fn assumptions_and_polynomial_expansions_handle_conditions_and_formal_calls() {
    use kalyx::assumptions::{Assumptions, Property};
    use kalyx::coefficient::Rationals;
    use kalyx::multivariate::{MonomialOrder, MultivariateRing};
    use kalyx::polynomial::PolynomialRing;
    use kalyx::{Evidence, Truth};

    let c = &mut default_context();
    let x = symbol("x", c);
    let one = integer(1, c);
    let cond = Term::comparison(Relation::Gt, &x, &one, c).unwrap();
    let pw = Term::piecewise(&cond, &one, &x, c).unwrap();

    let scope = Assumptions::new()
        .with("x", Property::Positive, true, c)
        .unwrap();
    assert_fault(
        &scope.query(&cond, Property::Real, c).unwrap_err(),
        FaultKind::Syntax,
    );
    assert_eq!(
        scope.query(&pw, Property::Positive, c).unwrap(),
        (Truth::Unknown, Evidence::Unknown)
    );
    assert_eq!(
        scope.query(&pw, Property::Complex, c).unwrap(),
        (Truth::True, Evidence::Proved)
    );

    let uni = PolynomialRing::new(Rationals, "x", c).unwrap();
    assert_fault(&uni.expand(&cond, c).unwrap_err(), FaultKind::NotPolynomial);
    let multi = MultivariateRing::new(Rationals, &["x"], MonomialOrder::Lex, c).unwrap();
    assert_fault(
        &multi.expand(&cond, c).unwrap_err(),
        FaultKind::NotPolynomial,
    );
}

#[test]
fn parsed_sin_minus_i_equals_constructed_sin_neg_one_times_i() {
    use kalyx::assumptions::Assumptions;
    use kalyx::command::Answer;
    use kalyx::functions::FunctionValue;
    use kalyx::{Request, Settled, execute};

    let c = &mut default_context();
    let parsed = parse("sin(-i)", c).unwrap();
    let fv = FunctionValue::parse("sin(-i)", Assumptions::new(), c).unwrap();
    assert_eq!(fv.condition().display(c).unwrap(), "true");

    let outcome = execute(&Request::new("fexpr", "", "sin(-i)"), c);
    let cmd_fv = match outcome.result().as_ref().unwrap() {
        Settled::Value(Answer::FunctionValue(fv)) => Some(fv),
        _ => None,
    }
    .unwrap();
    assert_eq!(cmd_fv.condition().display(c).unwrap(), "true");

    let neg_one = integer(-1, c);
    let imag = Term::constant("i", c).unwrap();
    let neg_i = Term::product(&[neg_one.clone(), imag.clone()], c).unwrap();
    let constructed = Term::call("sin", &[neg_i], c).unwrap();
    let expected = Term::product(&[neg_one, Term::call("sin", &[imag], c).unwrap()], c).unwrap();

    for candidate in [&parsed, fv.term(), cmd_fv.term(), &constructed] {
        assert!(candidate.equals(&expected, c).unwrap());
        assert_eq!(candidate.display(c).unwrap(), "-sin(i)");
    }
    assert!(parsed.equals(&constructed, c).unwrap());
    assert!(fv.term().equals(&constructed, c).unwrap());
    assert!(cmd_fv.term().equals(&constructed, c).unwrap());
}

#[test]
fn term_real_algebraic_embedding_follows_five_rules_and_rank_one() {
    use kalyx::assumptions::{Assumptions, Property};
    use kalyx::coefficient::Rationals;
    use kalyx::polynomial::PolynomialRing;
    use kalyx::real_roots::{RealAlgebraic, evaluate_algebraic_term};
    use kalyx::{Evidence, Truth};

    let c = &mut default_context();
    let ring = PolynomialRing::new(Rationals, "x", c).unwrap();
    let root_of = |poly_src: &str, idx: u64, c: &mut Context| -> RealAlgebraic {
        let t = parse(poly_src, c).unwrap();
        let p = ring.expand(&t, c).unwrap();
        RealAlgebraic::from_root(&p, idx, c).unwrap()
    };

    // Rule 1: degree 1 folds to TermKind::Number.
    let r_zero = RealAlgebraic::from_rational(&Rational::from(0_i64), c).unwrap();
    let t_zero = Term::from_real_algebraic(&r_zero, c).unwrap();
    assert_eq!(t_zero.kind(), TermKind::Number);
    assert_eq!(t_zero.as_number(), Some(&Rational::from(0_i64)));
    assert_eq!(t_zero.as_real_algebraic(), None);

    let r_frac = RealAlgebraic::from_rational(
        &Rational::new(Integer::from(-3_i64), Integer::from(5_i64), c).unwrap(),
        c,
    )
    .unwrap();
    let t_frac = Term::from_real_algebraic(&r_frac, c).unwrap();
    assert_eq!(t_frac.kind(), TermKind::Number);
    assert_eq!(t_frac.display(c).unwrap(), "-3/5");

    // Rule 2: degree 2 embeds as closed-form a +/- sqrt(Delta), never as Constant.
    let sqrt2_alg = root_of("x^2 - 2", 1, c);
    let sqrt2_term = Term::from_real_algebraic(&sqrt2_alg, c).unwrap();
    let direct_sqrt2 = Term::call("sqrt", &[integer(2, c)], c).unwrap();
    assert!(sqrt2_term.equals(&direct_sqrt2, c).unwrap());
    assert_eq!(sqrt2_term.kind(), TermKind::Call);
    assert_eq!(sqrt2_term.display(c).unwrap(), "sqrt(2)");

    let neg_sqrt2_term = Term::from_real_algebraic(&root_of("x^2 - 2", 0, c), c).unwrap();
    assert_eq!(neg_sqrt2_term.display(c).unwrap(), "-sqrt(2)");
    assert_ne!(neg_sqrt2_term.kind(), TermKind::Constant);

    let shift_pos = Term::from_real_algebraic(&root_of("x^2 - 2*x - 1", 1, c), c).unwrap();
    let shift_neg = Term::from_real_algebraic(&root_of("x^2 - 2*x - 1", 0, c), c).unwrap();
    assert_eq!(shift_pos.display(c).unwrap(), "1 + sqrt(2)");
    assert_eq!(shift_neg.display(c).unwrap(), "1 - sqrt(2)");

    let golden = Term::from_real_algebraic(&root_of("x^2 - x - 1", 1, c), c).unwrap();
    assert_eq!(golden.display(c).unwrap(), "1/2 + sqrt(5/4)");
    let sqrt12 = Term::from_real_algebraic(&root_of("x^2 - 12", 1, c), c).unwrap();
    assert_eq!(sqrt12.display(c).unwrap(), "sqrt(12)");

    // Rule 3: degree >= 3 irreducible binomial x^n - q embeds as +/- rootn(|q|, n).
    let cbrt2 = Term::from_real_algebraic(&root_of("x^3 - 2", 0, c), c).unwrap();
    assert_eq!(cbrt2.kind(), TermKind::Call);
    assert_eq!(cbrt2.display(c).unwrap(), "rootn(2, 3)");

    let neg_cbrt2 = Term::from_real_algebraic(&root_of("x^3 + 2", 0, c), c).unwrap();
    assert_eq!(neg_cbrt2.kind(), TermKind::Product);
    assert_eq!(neg_cbrt2.display(c).unwrap(), "-rootn(2, 3)");

    let fourth_neg = Term::from_real_algebraic(&root_of("x^4 - 2", 0, c), c).unwrap();
    let fourth_pos = Term::from_real_algebraic(&root_of("x^4 - 2", 1, c), c).unwrap();
    assert_eq!(fourth_neg.display(c).unwrap(), "-rootn(2, 4)");
    assert_eq!(fourth_pos.display(c).unwrap(), "rootn(2, 4)");

    let fifth_neg = Term::from_real_algebraic(&root_of("2*x^5 + 3", 0, c), c).unwrap();
    assert_eq!(fifth_neg.display(c).unwrap(), "-rootn(3/2, 5)");

    // Rule 4: non-binomial degree >= 3 embeds as rank-1 TermKind::Constant.
    let cubic0_alg = root_of("x^3 - 3*x + 1", 0, c);
    let cubic1_alg = root_of("x^3 - 3*x + 1", 1, c);
    let cubic2_alg = root_of("x^3 - 3*x + 1", 2, c);
    let c0 = Term::from_real_algebraic(&cubic0_alg, c).unwrap();
    let c1 = Term::from_real_algebraic(&cubic1_alg, c).unwrap();
    let c2 = Term::from_real_algebraic(&cubic2_alg, c).unwrap();

    for (term, alg, idx) in [
        (&c0, &cubic0_alg, 0_u64),
        (&c1, &cubic1_alg, 1_u64),
        (&c2, &cubic2_alg, 2_u64),
    ] {
        assert_eq!(term.kind(), TermKind::Constant);
        assert_eq!(term.as_constant(), None);
        assert_eq!(term.size(), 1);
        assert_eq!(term.depth(), 1);
        assert!(!term.has_negative_power());
        assert_eq!(term.as_real_algebraic().unwrap().1, idx);
        assert_eq!(term.display(c).unwrap(), alg.format_display(c).unwrap());
    }
    assert_eq!(c1.display(c).unwrap(), "root(1 - 3*x + x^3, 1)");

    let quartic_alg = root_of("x^4 - 10*x^2 + 1", 3, c);
    let quartic_term = Term::from_real_algebraic(&quartic_alg, c).unwrap();
    assert_eq!(quartic_term.kind(), TermKind::Constant);
    assert_eq!(
        quartic_term.display(c).unwrap(),
        quartic_alg.format_display(c).unwrap()
    );
    assert_eq!(
        quartic_term.display(c).unwrap(),
        "root(1 - 10*x^2 + x^4, 3)"
    );

    // Rank-1 ordering: Number < Named(i < pi) < RealAlgebraic(deg, coeffs, index) < Symbol.
    let one = integer(1, c);
    let imag = Term::constant("i", c).unwrap();
    let pi = Term::constant("pi", c).unwrap();
    let x = symbol("x", c);
    let ordered = [&one, &imag, &pi, &c0, &c1, &c2, &quartic_term, &x];
    for pair in ordered.windows(2) {
        assert_eq!(pair[0].compare(pair[1], c).unwrap(), Ordering::Less);
        assert_eq!(pair[1].compare(pair[0], c).unwrap(), Ordering::Greater);
    }

    // Constants never enter N(t), merge across exponent signs, and do not fold arithmetic/powers.
    let inv = c1.power(-1, c).unwrap();
    assert!(!inv.has_negative_power());
    assert!(inv.negative_bases(c).unwrap().is_empty());
    assert_eq!(inv.display(c).unwrap(), "root(1 - 3*x + x^3, 1)^(-1)");

    let prod_cancel = Term::product(&[c1.clone(), inv.clone()], c).unwrap();
    assert_eq!(prod_cancel.as_number(), Some(&Rational::from(1_i64)));
    let zero_times_inv = Term::product(&[integer(0, c), inv.clone()], c).unwrap();
    assert_eq!(zero_times_inv.as_number(), Some(&Rational::from(0_i64)));
    let pow_zero = inv.power(0, c).unwrap();
    assert_eq!(pow_zero.as_number(), Some(&Rational::from(1_i64)));

    // Power-of-power merge rule keeps (c^(-1))^(-1) unmerged, matching pi.
    let double_inv = inv.power(-1, c).unwrap();
    assert!(double_inv.has_negative_power());
    assert_eq!(
        double_inv.display(c).unwrap(),
        "(root(1 - 3*x + x^3, 1)^(-1))^(-1)"
    );

    // Powers and sums of algebraic constants stay unfolded.
    let cube = c1.power(3, c).unwrap();
    assert_eq!(cube.kind(), TermKind::Power);
    assert_eq!(cube.display(c).unwrap(), "root(1 - 3*x + x^3, 1)^3");
    let pair_sum = Term::sum(&[c0.clone(), c1.clone()], c).unwrap();
    assert_eq!(pair_sum.kind(), TermKind::Sum);
    assert_eq!(
        pair_sum.display(c).unwrap(),
        "root(1 - 3*x + x^3, 0) + root(1 - 3*x + x^3, 1)"
    );

    // Assumptions query treats real algebraic constants as nonzero non-integer reals.
    let empty_scope = Assumptions::new();
    assert_eq!(
        empty_scope.query(&c1, Property::Real, c).unwrap(),
        (Truth::True, Evidence::Proved)
    );
    assert_eq!(
        empty_scope.query(&c1, Property::Nonzero, c).unwrap(),
        (Truth::True, Evidence::Proved)
    );
    assert_eq!(
        empty_scope.query(&c1, Property::Zero, c).unwrap(),
        (Truth::False, Evidence::Refuted)
    );
    assert_eq!(
        empty_scope.query(&c1, Property::Integer, c).unwrap(),
        (Truth::False, Evidence::Refuted)
    );

    // Evaluating c1^3 - 3*c1 + 1 in the algebraic evaluator gives exact zero.
    let poly_at_c1 = Term::sum(
        &[
            cube,
            Term::product(&[integer(-3, c), c1.clone()], c).unwrap(),
            integer(1, c),
        ],
        c,
    )
    .unwrap();
    let mut eval_ctx = Context::new(Limits::new().with_max_work(10_000_000), CancelFlag::new());
    let eval_zero = evaluate_algebraic_term(&poly_at_c1, &mut eval_ctx).unwrap();
    assert_eq!(eval_zero.is_zero(), Evidence::Proved);

    // StorageCost and output-byte limits reject one byte below exact cost with no partial output.
    let cost = c1.storage();
    assert_eq!(cost.nodes, 1);
    let exact_text = c1.display(c).unwrap();
    let exact_bytes = exact_text.len() as u64;
    let mut exact_out = Context::new(
        Limits::new().with_max_output_bytes(exact_bytes),
        CancelFlag::new(),
    );
    assert_eq!(c1.display(&mut exact_out).unwrap(), exact_text);
    let mut short_out = Context::new(
        Limits::new().with_max_output_bytes(exact_bytes - 1),
        CancelFlag::new(),
    );
    let err = c1.display(&mut short_out).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        err.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::OutputBytes)
    );

    let mut tight_storage = Context::new(
        Limits::new().with_max_storage_bytes(cost.bytes - 1),
        CancelFlag::new(),
    );
    let err = Term::from_real_algebraic(&cubic1_alg, &mut tight_storage).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        err.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::StorageBytes)
    );
}

#[test]
fn term_complex_algebraic_embedding_follows_five_rules_and_rank_one() {
    use kalyx::assumptions::{Assumptions, Property};
    use kalyx::coefficient::Rationals;
    use kalyx::polynomial::PolynomialRing;
    use kalyx::real_roots::{ComplexAlgebraic, RealAlgebraic, evaluate_complex_term};
    use kalyx::syntax::parse;
    use kalyx::{Evidence, Truth};

    let c = &mut Context::new(Limits::new().with_max_work(10_000_000), CancelFlag::new());
    let ring = PolynomialRing::new(Rationals, "x", c).unwrap();
    let croot_of = |poly_src: &str, idx: u64, ctx: &mut Context| -> ComplexAlgebraic {
        let poly_term = parse(poly_src, ctx).unwrap();
        let poly = ring.expand(&poly_term, ctx).unwrap();
        ComplexAlgebraic::from_root(&poly, idx, ctx).unwrap()
    };

    // Rule 1: degree-1 rationals embed as Number terms.
    let r_rat = croot_of("5*x - 3", 0, c);
    let t_rat = Term::from_complex_algebraic(&r_rat, c).unwrap();
    assert_eq!(t_rat.kind(), TermKind::Number);
    assert_eq!(t_rat.display(c).unwrap(), "3/5");

    // Rule 2 (real quadratic): sqrt(2) produces the exact same canonical Term as parsed `sqrt(2)`.
    let r_sqrt2 = croot_of("x^2 - 2", 1, c);
    let t_sqrt2 = Term::from_complex_algebraic(&r_sqrt2, c).unwrap();
    let parsed_sqrt2 = parse("sqrt(2)", c).unwrap();
    assert!(t_sqrt2.equals(&parsed_sqrt2, c).unwrap());
    assert_eq!(t_sqrt2.display(c).unwrap(), "sqrt(2)");

    // Rule 2 (complex quadratic): `(x^2 + 1, 0)` embeds ONLY as `-i`, matching parsed `-i`
    // so `sin(-i)` produces the identical canonical Term (`-sin(i)`) as parsed `sin(-i)`.
    let r_neg_i = croot_of("x^2 + 1", 0, c);
    let t_neg_i = Term::from_complex_algebraic(&r_neg_i, c).unwrap();
    let parsed_neg_i = parse("-i", c).unwrap();
    assert!(t_neg_i.equals(&parsed_neg_i, c).unwrap());
    assert_eq!(t_neg_i.display(c).unwrap(), "-i");

    let sin_embedded = Term::call("sin", &[t_neg_i], c).unwrap();
    let sin_parsed = parse("sin(-i)", c).unwrap();
    assert!(sin_embedded.equals(&sin_parsed, c).unwrap());
    assert_eq!(sin_embedded.display(c).unwrap(), "-sin(i)");

    let r_pos_i = croot_of("x^2 + 1", 1, c);
    let t_pos_i = Term::from_complex_algebraic(&r_pos_i, c).unwrap();
    assert!(t_pos_i.equals(&Term::constant("i", c).unwrap(), c).unwrap());

    // Rule 2: `x^2 - 2*x + 4` (principal cube root of -8) embeds as `1 - i*sqrt(3)` / `1 + i*sqrt(3)`.
    let omega0 = Term::from_complex_algebraic(&croot_of("x^2 - 2*x + 4", 0, c), c).unwrap();
    let omega1 = Term::from_complex_algebraic(&croot_of("x^2 - 2*x + 4", 1, c), c).unwrap();
    assert_eq!(omega0.display(c).unwrap(), "1 - i*sqrt(3)");
    assert_eq!(omega1.display(c).unwrap(), "1 + i*sqrt(3)");
    assert!(
        omega1
            .equals(&parse("1 + i*sqrt(3)", c).unwrap(), c)
            .unwrap()
    );

    // Rule 2: `x^2 + 4` -> `-2*i`, `2*i`; `x^2 + 12` -> `-i*sqrt(12)`, `i*sqrt(12)`.
    assert_eq!(
        Term::from_complex_algebraic(&croot_of("x^2 + 4", 0, c), c)
            .unwrap()
            .display(c)
            .unwrap(),
        "-2*i"
    );
    assert_eq!(
        Term::from_complex_algebraic(&croot_of("x^2 + 12", 1, c), c)
            .unwrap()
            .display(c)
            .unwrap(),
        "i*sqrt(12)"
    );

    // Rule 3: degree >= 3 negative binomial `x^n - q` (`q < 0`) embeds principal root `n - 1`
    // as `rootn(q, n)` and non-principal non-real roots as complex algebraic constants.
    let q_p3 = Term::from_complex_algebraic(&croot_of("x^4 + 1", 3, c), c).unwrap();
    assert!(q_p3.equals(&parse("rootn(-1, 4)", c).unwrap(), c).unwrap());
    assert_eq!(q_p3.display(c).unwrap(), "rootn(-1, 4)");

    let q_c0 = Term::from_complex_algebraic(&croot_of("x^4 + 1", 0, c), c).unwrap();
    assert_eq!(q_c0.kind(), TermKind::Constant);
    assert_eq!(q_c0.display(c).unwrap(), "croot(1 + x^4, 0)");

    // `x^3 + 2`: index 0 real -> `-rootn(2, 3)`, index 1 non-real -> constant, index 2 -> `rootn(-2, 3)`.
    assert_eq!(
        Term::from_complex_algebraic(&croot_of("x^3 + 2", 0, c), c)
            .unwrap()
            .display(c)
            .unwrap(),
        "-rootn(2, 3)"
    );
    let neg_c1 = Term::from_complex_algebraic(&croot_of("x^3 + 2", 1, c), c).unwrap();
    assert_eq!(neg_c1.kind(), TermKind::Constant);
    assert_eq!(neg_c1.display(c).unwrap(), "croot(2 + x^3, 1)");
    let neg_c2 = Term::from_complex_algebraic(&croot_of("x^3 + 2", 2, c), c).unwrap();
    assert!(
        neg_c2
            .equals(&parse("rootn(-2, 3)", c).unwrap(), c)
            .unwrap()
    );

    // Reducible `x^4 + 4`: principal root `1 + i` matches `rootn(-4, 4)`.
    let q4_principal = Term::from_complex_algebraic(&croot_of("x^4 + 4", 3, c), c).unwrap();
    assert!(
        q4_principal
            .equals(&parse("rootn(-4, 4)", c).unwrap(), c)
            .unwrap()
    );
    assert_eq!(q4_principal.display(c).unwrap(), "1 + i");

    // Rule 5: non-real roots of `x^3 - 2` (`q > 0`) embed as complex algebraic constants.
    let alg_c0 = croot_of("x^3 - 2", 0, c);
    let alg_c1 = croot_of("x^3 - 2", 1, c);
    let c0 = Term::from_complex_algebraic(&alg_c0, c).unwrap();
    let c1 = Term::from_complex_algebraic(&alg_c1, c).unwrap();
    assert_eq!(c0.kind(), TermKind::Constant);
    assert_eq!(c0.as_constant(), None);
    assert_eq!(c0.as_real_algebraic(), None);
    assert_eq!(c0.display(c).unwrap(), "croot(-2 + x^3, 0)");
    assert_eq!(c1.display(c).unwrap(), "croot(-2 + x^3, 1)");
    assert_eq!(
        Term::from_complex_algebraic(&croot_of("x^3 - 2", 2, c), c)
            .unwrap()
            .display(c)
            .unwrap(),
        "rootn(2, 3)"
    );

    // Rank-1 ordering: Number < Named(i < pi) < RealAlgebraic < ComplexAlgebraic(deg, coeffs, idx) < Symbol.
    let real_poly_term = parse("x^3 - 3*x + 1", c).unwrap();
    let real_poly = ring.expand(&real_poly_term, c).unwrap();
    let real_const =
        Term::from_real_algebraic(&RealAlgebraic::from_root(&real_poly, 0, c).unwrap(), c).unwrap();
    let one = integer(1, c);
    let imag = Term::constant("i", c).unwrap();
    let pi = Term::constant("pi", c).unwrap();
    let x = symbol("x", c);
    let ordered = [&one, &imag, &pi, &real_const, &c0, &c1, &neg_c1, &q_c0, &x];
    for pair in ordered.windows(2) {
        assert_eq!(pair[0].compare(pair[1], c).unwrap(), Ordering::Less);
        assert_eq!(pair[1].compare(pair[0], c).unwrap(), Ordering::Greater);
    }

    // Complex algebraic constants never enter N(t) and merge across exponent signs.
    let inv = c1.power(-1, c).unwrap();
    assert!(!inv.has_negative_power());
    assert!(inv.negative_bases(c).unwrap().is_empty());
    let cancel = Term::product(&[c1.clone(), inv.clone()], c).unwrap();
    assert_eq!(cancel.as_number(), Some(&Rational::from(1_i64)));

    // Assumptions query treats complex algebraic constants as strictly non-real complex.
    let empty_scope = Assumptions::new();
    assert_eq!(
        empty_scope.query(&c1, Property::Complex, c).unwrap(),
        (Truth::True, Evidence::Proved)
    );
    assert_eq!(
        empty_scope.query(&c1, Property::Nonzero, c).unwrap(),
        (Truth::True, Evidence::Proved)
    );
    assert_eq!(
        empty_scope.query(&c1, Property::Real, c).unwrap(),
        (Truth::False, Evidence::Refuted)
    );
    assert_eq!(
        empty_scope.query(&c1, Property::Integer, c).unwrap(),
        (Truth::False, Evidence::Refuted)
    );
    assert_eq!(
        empty_scope.query(&c1, Property::Zero, c).unwrap(),
        (Truth::False, Evidence::Refuted)
    );

    // Evaluating c1^3 - 2 via `evaluate_complex_term` yields exact zero (`Evidence::Proved`).
    let cube = c1.power(3, c).unwrap();
    let poly_at_c1 = Term::sum(&[cube, integer(-2, c)], c).unwrap();
    let eval_zero = evaluate_complex_term(&poly_at_c1, c).unwrap();
    assert_eq!(eval_zero.is_zero(), Evidence::Proved);

    // Exact/-1 StorageBytes and OutputBytes bounds on complex algebraic constants.
    let cost = c1.storage();
    assert_eq!(cost.nodes, 1);
    let exact_text = c1.display(c).unwrap();
    let exact_bytes = exact_text.len() as u64;
    let mut exact_out = Context::new(
        Limits::new().with_max_output_bytes(exact_bytes),
        CancelFlag::new(),
    );
    assert_eq!(c1.display(&mut exact_out).unwrap(), exact_text);
    let mut short_out = Context::new(
        Limits::new().with_max_output_bytes(exact_bytes - 1),
        CancelFlag::new(),
    );
    let err = c1.display(&mut short_out).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        err.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::OutputBytes)
    );

    let mut exact_storage = Context::new(
        Limits::new().with_max_storage_bytes(cost.bytes),
        CancelFlag::new(),
    );
    let rebuilt_exact = Term::from_complex_algebraic(&alg_c1, &mut exact_storage).unwrap();
    assert_eq!(rebuilt_exact.storage(), cost);

    let mut tight_storage = Context::new(
        Limits::new().with_max_storage_bytes(cost.bytes - 1),
        CancelFlag::new(),
    );
    let err = Term::from_complex_algebraic(&alg_c1, &mut tight_storage).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        err.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::StorageBytes)
    );
}

#[test]
fn rootn_prime_factor_reduction_completes_for_2_pow_4094_plus_1_deg_4096_under_default_limits() {
    let mut setup = Context::new(
        Limits::new()
            .with_max_work(10_000_000)
            .with_max_integer_bits(8192),
        CancelFlag::new(),
    );
    let two = Rational::from(2_i64);
    let two_pow_4094 = two.power(4094, &mut setup).unwrap();
    let radicand_val = two_pow_4094
        .add(&Rational::from(1_i64), &mut setup)
        .unwrap();
    assert_eq!(radicand_val.numerator().bits(), 4095);
    let radicand = Term::number(radicand_val, &mut setup).unwrap();
    let degree = Term::number(Rational::from(4096_i64), &mut setup).unwrap();

    // Prime-factor `reduce_root` tests only prime 2 (never composite 4..2048),
    // completing comfortably under default `Limits::new()`.
    let mut default_ctx = Context::new(Limits::new(), CancelFlag::new());
    let reduced = Term::call("rootn", &[radicand.clone(), degree], &mut default_ctx).unwrap();
    assert_eq!(reduced.as_call(), Some("rootn"));
    assert_eq!(reduced.children().len(), 2);
    assert!(
        reduced.children()[0]
            .equals(&radicand, &mut default_ctx)
            .unwrap()
    );
    assert_eq!(
        reduced.children()[1].as_number(),
        Some(&Rational::from(4096_i64))
    );

    // Composite-degree exact reductions continue to simplify completely.
    let cases: &[(i64, i64, &str)] = &[
        (64, 6, "2"),
        (4, 6, "rootn(2, 3)"),
        (4096, 12, "2"),
        (64, 12, "sqrt(2)"),
        (81, 12, "rootn(3, 3)"),
        (16, 4096, "rootn(2, 1024)"),
    ];
    for &(q, n, expected) in cases {
        let mut ctx = Context::new(Limits::new(), CancelFlag::new());
        let q_term = Term::number(Rational::from(q), &mut ctx).unwrap();
        let n_term = Term::number(Rational::from(n), &mut ctx).unwrap();
        let res = Term::call("rootn", &[q_term, n_term], &mut ctx).unwrap();
        assert_eq!(res.display(&mut ctx).unwrap(), expected, "rootn({q}, {n})");
    }
}
