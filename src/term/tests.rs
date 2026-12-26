//! Unit tests of the term core that need its private parts: the call node
//! and the records that the call constructor reads, the measures cached in
//! the nodes against a count written here, the structural invariants of
//! canonical forms on fixed terms, sharing without an intern table, drop
//! with shared subterms, the scaling and the primitive parts of sums, and the
//! scoped calls with the witnesses that keep them as a whole.

use std::cmp::Ordering;
use std::rc::Rc;

use super::exponent::mergeable;
use super::node::{ConstantShape, TermShape, is_one};
use super::*;
use crate::context::CancelFlag;
use crate::registry::{
    self, FunctionFamily, FunctionId, FunctionIdentityClass, FunctionIdentityCondition,
    FunctionIdentityId, FunctionParity, FunctionQuarterValue, FunctionUndefinedPoints,
};
use crate::{ErrorKind, FaultKind, Limits};

fn context() -> Context {
    Context::new(Limits::new(), CancelFlag::new())
}

fn symbol(name: &str, c: &mut Context) -> Term {
    Term::symbol(name, c).unwrap()
}

fn integer(value: i64, c: &mut Context) -> Term {
    Term::number(Rational::from(value), c).unwrap()
}

fn show(term: &Term, c: &mut Context) -> String {
    term.display(c).unwrap()
}

/// A test-only constructor of a call node of any name and class, which
/// applies no rule: no constructor builds a formal call, so the tests pin its
/// place in the order and in the rules of sums, products and powers through
/// it.
fn reserved_call(
    name: &str,
    class: CallClass,
    arguments: &[Term],
    context: &mut Context,
) -> Result<Term> {
    let head = node::CallHead {
        name: Box::from(name),
        class,
    };
    node::make(TermShape::Call(head), arguments.to_vec(), context)
}

fn call(name: &str, class: CallClass, arguments: &[Term], c: &mut Context) -> Term {
    reserved_call(name, class, arguments, c).unwrap()
}

fn order(left: &Term, right: &Term, c: &mut Context) -> Ordering {
    left.compare(right, c).unwrap()
}

/// The call of the registered function `name`, built by the call
/// constructor.
fn registered(name: &str, arguments: &[Term], c: &mut Context) -> Term {
    Term::call(name, arguments, c).unwrap()
}

// ---------------------------------------------------------------------------
// The call node

// A call has rank 3: after numbers and symbols, before powers, products and
// sums.
#[test]
fn calls_sort_after_symbols_and_before_powers() {
    let c = &mut context();
    let x = symbol("x", c);
    let y = symbol("y", c);
    let seven = integer(7, c);
    let f = registered("sin", std::slice::from_ref(&x), c);
    let square = x.power(2, c).unwrap();
    let product = Term::product(&[x.clone(), y.clone()], c).unwrap();
    let sum = Term::sum(&[x.clone(), y.clone()], c).unwrap();
    let chain = [seven, y, f.clone(), square, product, sum];
    let mut index = 0;
    while index + 1 < chain.len() {
        assert_eq!(order(&chain[index], &chain[index + 1], c), Ordering::Less);
        assert_eq!(
            order(&chain[index + 1], &chain[index], c),
            Ordering::Greater
        );
        index += 1;
    }
    assert_eq!(f.kind(), TermKind::Call);
    assert_eq!(f.kind().rank(), 3);
}

// Calls compare by the bytes of the head name, the head class, the arguments
// one by one and the number of arguments, in that order. The call
// constructor builds registered calls, whose head holds the name of the
// function in a string of its own length, and a call costs its head name,
// its arguments and 4 bytes per argument, and charges one unit and one per
// argument for its node; formal calls come from the test constructor.
#[test]
fn calls_order_by_head_name_class_and_arguments() {
    let c = &mut context();
    let x = symbol("x", c);
    let y = symbol("y", c);
    let sin_y = registered("sin", std::slice::from_ref(&y), c);
    let tan_x = registered("tan", std::slice::from_ref(&x), c);
    let sin_x = registered("sin", std::slice::from_ref(&x), c);
    let formal = call("sin", CallClass::Formal, std::slice::from_ref(&y), c);
    // The name decides before the arguments: sin(y) < tan(x), and
    // asin(x) < sin(x) by their first bytes.
    assert_eq!(order(&sin_y, &tan_x, c), Ordering::Less);
    let asin_x = registered("asin", std::slice::from_ref(&x), c);
    assert_eq!(order(&asin_x, &sin_x, c), Ordering::Less);
    // Then the class: Registered before Formal.
    assert!(
        matches!(&sin_y.0.shape, TermShape::Call(head) if matches!(head.class, CallClass::Registered))
    );
    assert_eq!(order(&sin_y, &formal, c), Ordering::Less);
    // Then the arguments one by one, then their number.
    assert_eq!(order(&sin_x, &sin_y, c), Ordering::Less);
    let f_x = call("f", CallClass::Formal, std::slice::from_ref(&x), c);
    let f_y = call("f", CallClass::Formal, std::slice::from_ref(&y), c);
    let f_x_y = call("f", CallClass::Formal, &[x.clone(), y.clone()], c);
    assert_eq!(order(&f_x, &f_x_y, c), Ordering::Less);
    assert_eq!(order(&f_x_y, &f_y, c), Ordering::Less);
    let again = registered("sin", std::slice::from_ref(&x), c);
    assert!(sin_x.equals(&again, c).unwrap());
    // The head name is stored at its own length.
    assert_eq!(sin_x.as_call(), Some("sin"));
    assert_eq!(asin_x.as_call(), Some("asin"));
    let three = integer(3, c);
    let root = registered("rootn", &[x.clone(), three.clone()], c);
    assert_eq!(root.as_call(), Some("rootn"));
    assert_eq!(root.children().len(), 2);
    // The cost: 3 + 4 + 1 bytes for sin(x), 4 + 4 + 1 for asin(x), and
    // 5 + 8 + 1 + 6 for rootn(x, 3), whose degree costs the bytes of the
    // rational 3/1.
    assert_eq!(sin_x.storage(), Storage::new(2, 8));
    assert_eq!(asin_x.storage(), Storage::new(2, 9));
    assert_eq!(root.storage(), Storage::new(3, 20));
    // The node charges one unit and one per argument.
    let before = c.work_used();
    registered("sin", std::slice::from_ref(&x), c);
    assert_eq!(c.work_used() - before, 2);
    let before = c.work_used();
    registered("rootn", &[x, three], c);
    assert_eq!(c.work_used() - before, 3);
}

// A call is an atom of sums, products and powers: equal calls merge as
// bases and as cores, and its arguments keep their given order.
#[test]
fn calls_are_atoms_of_sums_products_and_powers() {
    let c = &mut context();
    let x = symbol("x", c);
    let y = symbol("y", c);
    let f = call("f", CallClass::Formal, std::slice::from_ref(&x), c);
    let again = call("f", CallClass::Formal, std::slice::from_ref(&x), c);
    let square = Term::product(&[f.clone(), again.clone()], c).unwrap();
    assert_eq!(show(&square, c), "f(x)^2");
    let two = integer(2, c);
    let double = Term::product(&[two, f.clone()], c).unwrap();
    let triple = Term::sum(&[double, again], c).unwrap();
    assert_eq!(show(&triple, c), "3*f(x)");
    let inverse = f.power(-1, c).unwrap();
    assert_eq!(show(&inverse.power(-1, c).unwrap(), c), "(f(x)^(-1))^(-1)");
    let sum = Term::sum(&[y.clone(), x.clone()], c).unwrap();
    let swapped = call("g", CallClass::Formal, &[y.clone(), x.clone()], c);
    let nested = call("g", CallClass::Formal, &[sum, y], c);
    assert_eq!(show(&swapped, c), "g(y, x)");
    assert_eq!(show(&nested, c), "g(x + y, y)");
    // A negative power inside an argument is a negative base of the call.
    let hidden = call("h", CallClass::Formal, &[x.power(-1, c).unwrap()], c);
    assert!(hidden.has_negative_power());
    let bases = hidden.negative_bases(c).unwrap();
    assert_eq!(bases.len(), 1);
    assert!(bases[0].equals(&x, c).unwrap());
}

// The cost of a call: its head name, its arguments and 4 bytes per
// argument.
#[test]
fn the_cost_of_a_call_counts_its_name_and_arguments() {
    let c = &mut context();
    let x = symbol("x", c);
    let y = symbol("yy", c);
    let f = call("fn", CallClass::Formal, &[x, y], c);
    assert_eq!(f.storage(), Storage::new(3, 2 + 1 + 2 + 8));
}

// ---------------------------------------------------------------------------
// Sharing without an intern table

// Two equal terms built apart are two nodes: the constructors look nothing
// up, so equality is structural. A clone shares its node, and the
// comparison charges the same for a shared and a separate node.
#[test]
fn equal_terms_built_apart_are_separate_nodes() {
    let c = &mut context();
    let left = {
        let x = symbol("x", c);
        let y = symbol("y", c);
        Term::sum(&[x, y], c).unwrap()
    };
    let right = {
        let y = symbol("y", c);
        let x = symbol("x", c);
        Term::sum(&[y, x], c).unwrap()
    };
    assert!(left.equals(&right, c).unwrap());
    assert!(!Rc::ptr_eq(&left.0, &right.0));
    let copy = left.clone();
    assert!(Rc::ptr_eq(&left.0, &copy.0));
    let before = c.work_used();
    left.compare(&copy, c).unwrap();
    let shared = c.work_used() - before;
    let before = c.work_used();
    left.compare(&right, c).unwrap();
    assert_eq!(c.work_used() - before, shared);
}

// Dropping a term frees the nodes it owns alone and leaves shared subterms
// intact.
#[test]
fn dropping_a_term_keeps_its_shared_subterms() {
    let c = &mut context();
    let x = symbol("x", c);
    let y = symbol("y", c);
    let inner = Term::sum(&[x.clone(), y.clone()], c).unwrap();
    let mut outer = inner.clone();
    let mut step = 0;
    while step < 20 {
        outer = Term::product(&[x.clone(), outer], c).unwrap();
        outer = Term::sum(&[outer, y.clone()], c).unwrap();
        step += 1;
    }
    assert_eq!(Rc::strong_count(&inner.0), 2);
    drop(outer);
    assert_eq!(Rc::strong_count(&inner.0), 1);
    assert_eq!(show(&inner, c), "x + y");
    assert_eq!(Rc::strong_count(&x.0), 2);
}

// ---------------------------------------------------------------------------
// Cached measures

/// The bit length of a value.
fn bit_length(value: u64) -> u64 {
    u64::from(u64::BITS - value.leading_zeros())
}

/// The bytes of a rational $n/d$, $\lvert n \rvert + \lvert d \rvert + 3$.
fn rational_bytes(value: &Rational) -> u64 {
    value.numerator().bits() + value.denominator().bits() + 3
}

/// The size, depth, bytes and negative flag of a term, counted from its
/// children by the canonical binary rendering of the contract.
fn recount(term: &Term) -> (u64, u64, u64, bool) {
    let mut size = 1;
    let mut depth = 0;
    let mut bytes = 0;
    let mut negative = false;
    for child in term.children() {
        let (s, d, b, n) = recount(child);
        size += s;
        depth = depth.max(d);
        bytes += b;
        negative |= n;
    }
    let children = term.children().len() as u64;
    let own = match &term.0.shape {
        TermShape::Number(value) => rational_bytes(value),
        TermShape::Constant(constant) => match constant {
            ConstantShape::Named(named) => named.name().len() as u64,
            ConstantShape::RealAlgebraic(id) => {
                let mut total = 4 + bit_length(id.index) + 4;
                for coeff in &id.coefficients {
                    total += rational_bytes(coeff) + 4;
                }
                total
            }
            ConstantShape::ComplexAlgebraic(id) => {
                let mut total = 5 + bit_length(id.index) + 4;
                for coeff in &id.coefficients {
                    total += rational_bytes(coeff) + 4;
                }
                total
            }
        },
        TermShape::Symbol(name) => name.len() as u64,
        TermShape::Call(head) => head.name.len() as u64 + 4 * children,
        TermShape::Power(k) => {
            // A negative power of a constant adds no base to N.
            negative |= *k < 0 && term.children()[0].kind() != TermKind::Constant;
            // The exponent as the rational k/1, and one binary power.
            bit_length(k.unsigned_abs()) + 1 + 3 + 4
        }
        TermShape::Product(coefficient) => {
            let operands = children + u64::from(!is_one(coefficient));
            let written = if is_one(coefficient) {
                0
            } else {
                rational_bytes(coefficient)
            };
            written + 4 * (operands - 1)
        }
        TermShape::Sum(constant, coefficients) => {
            let operands = children + u64::from(!constant.is_zero());
            let mut written = if constant.is_zero() {
                0
            } else {
                rational_bytes(constant)
            };
            for coefficient in coefficients {
                if !is_one(coefficient) {
                    written += rational_bytes(coefficient) + 4;
                }
            }
            written + 4 * (operands - 1)
        }
        TermShape::Condition(condition) => match condition {
            CondShape::Truth(true) => 4,
            CondShape::Truth(false) => 5,
            CondShape::Comparison(relation) => relation.symbol().len() as u64 + 4,
            CondShape::Predicate(property) => property.len() as u64 + 7,
            CondShape::Defined => 11,
            CondShape::Not => 7,
            CondShape::And => 3 + 4 * children,
            CondShape::Or => 2 + 4 * children,
        },
    };
    (size, depth + 1, bytes + own, negative)
}

/// A set of canonical terms of every kind and witness shape.
fn samples(c: &mut Context) -> Vec<Term> {
    let x = symbol("x", c);
    let y = symbol("long_name", c);
    let half = Rational::from(1).divide(&Rational::from(2), c).unwrap();
    let half = Term::number(half, c).unwrap();
    let minus = integer(-3, c);
    let zero = integer(0, c);
    let inverse = x.power(-1, c).unwrap();
    let sum = Term::sum(&[x.clone(), y.clone(), half.clone()], c).unwrap();
    let scaled = Term::product(&[minus.clone(), sum.clone()], c).unwrap();
    let factor = Term::product(&[scaled.clone(), y.clone()], c).unwrap();
    let base = scaled.power(-3, c).unwrap();
    let witness = inverse.power(0, c).unwrap();
    let zero_product = Term::product(&[zero, inverse.clone()], c).unwrap();
    let negated = Term::product(&[minus.clone(), inverse.clone()], c).unwrap();
    let doubled = Term::product(&[integer(2, c), inverse.clone()], c).unwrap();
    let cancelled = Term::sum(&[inverse.clone(), negated, doubled, y.clone()], c).unwrap();
    let cube = x.power(3, c).unwrap();
    let mixed = Term::product(&[cube, inverse.clone(), y.clone()], c).unwrap();
    let nested = inverse.power(-2, c).unwrap();
    let witness_product = Term::product(&[witness.clone(), y.clone(), half.clone()], c).unwrap();
    let numerator = Rational::from(7).power(300, c).unwrap();
    let denominator = Rational::from(3).power(100, c).unwrap();
    let big = Term::number(numerator.divide(&denominator, c).unwrap(), c).unwrap();
    let parts = [
        scaled.clone(),
        mixed.clone(),
        witness_product.clone(),
        big.clone(),
    ];
    let deep = Term::sum(&parts, c).unwrap();
    let power_of_sum = sum.power(-7, c).unwrap();
    let f = call("f", CallClass::Formal, &[sum.clone(), inverse.clone()], c);
    let negated_inverse = inverse.negate(c).unwrap();
    let only_witness = Term::sum(&[inverse.clone(), negated_inverse, minus.clone()], c).unwrap();
    let witness_factor = Term::product(&[only_witness.clone(), x.clone()], c).unwrap();
    let pi = Term::constant("pi", c).unwrap();
    let i = Term::constant("i", c).unwrap();
    let pi_inverse = pi.power(-1, c).unwrap();
    let pi_inverse_x = Term::product(&[pi_inverse.clone(), x.clone()], c).unwrap();
    let pi_nested = pi_inverse.power(-1, c).unwrap();
    let minus_i = i.negate(c).unwrap();
    let i_x = Term::product(&[i.clone(), x.clone()], c).unwrap();
    let i_cubed = i.power(3, c).unwrap();
    let i_fifth = i.power(5, c).unwrap();
    let root_x = registered("sqrt", std::slice::from_ref(&x), c);
    let root_power = Term::product(
        &[x.clone(), root_x.clone(), root_x.clone(), root_x.clone()],
        c,
    )
    .unwrap();
    let minus_sine = registered("sin", &[inverse.negate(c).unwrap()], c);
    let imaginary_root = registered("sqrt", &[integer(-12, c)], c);
    let quartic_root = registered("rootn", &[integer(-4, c), integer(4, c)], c);
    let reflected = registered("acos", &[x.negate(c).unwrap()], c);
    let cube_root = registered("rootn", &[sum.clone(), integer(3, c)], c);
    let cube_root_square = cube_root.power(2, c).unwrap();
    let cube_root_inverse = cube_root.power(-4, c).unwrap();
    vec![
        root_x,
        root_power,
        minus_sine,
        imaginary_root,
        quartic_root,
        reflected,
        cube_root,
        cube_root_square,
        cube_root_inverse,
        pi,
        i,
        pi_inverse,
        pi_inverse_x,
        pi_nested,
        minus_i,
        i_x,
        i_cubed,
        i_fifth,
        x,
        y,
        half,
        minus,
        inverse,
        sum,
        scaled,
        witness,
        zero_product,
        cancelled,
        mixed,
        nested,
        witness_product,
        big,
        deep,
        power_of_sum,
        f,
        factor,
        base,
        only_witness,
        witness_factor,
    ]
}

// The tree size, the depth, the logical bytes and the negative flag that a
// node caches are those that a recursive count gives.
#[test]
fn cached_measures_match_a_recursive_count() {
    let c = &mut context();
    for term in samples(c) {
        let (size, depth, bytes, negative) = recount(&term);
        let text = show(&term, c);
        assert_eq!(term.size(), size, "{text}");
        assert_eq!(term.depth(), depth, "{text}");
        assert_eq!(term.storage(), Storage::new(size, bytes), "{text}");
        assert_eq!(term.has_negative_power(), negative, "{text}");
    }
}

// ---------------------------------------------------------------------------
// Structural invariants

/// The key of a factor: its base and the sign of its exponent for a power,
/// the base alone for a power of a constant, and the factor itself
/// otherwise.
fn factor_key(factor: &Term) -> (Term, bool) {
    match factor.as_power() {
        Some((base, k)) => (base.clone(), k < 0 && base.kind() != TermKind::Constant),
        None => (factor.clone(), false),
    }
}

/// Whether `term` is the reciprocal of a constant.
fn is_constant_reciprocal(term: &Term) -> bool {
    matches!(term.as_power(), Some((base, -1)) if base.kind() == TermKind::Constant)
}

fn is_reciprocal(term: &Term) -> bool {
    matches!(term.as_power(), Some((_, -1)))
}

/// Whether `term` is a scoped call: a `piecewise` that holds a negative power
/// of a base that is not a constant, a `substitute` whose target holds one, or
/// a `derivative` whose first operand holds a scoped call.
fn is_scoped(term: &Term) -> bool {
    let holds_negative = |term| recount(term).3;
    match (term.call_class(), term.as_call()) {
        (Some(CallClass::Formal), Some("piecewise")) => holds_negative(term),
        (Some(CallClass::Formal), Some("substitute")) => holds_negative(&term.children()[0]),
        (Some(CallClass::Formal), Some("derivative")) => holds_scoped(&term.children()[0]),
        _ => false,
    }
}

/// Whether `term` is a scoped call or holds one at any depth.
fn holds_scoped(term: &Term) -> bool {
    is_scoped(term) || term.children().iter().any(holds_scoped)
}

/// Whether `term` is a keeper: the reciprocal of a base that is not a constant,
/// or a scoped call.
fn is_keeper(term: &Term) -> bool {
    is_scoped(term) || (is_reciprocal(term) && !is_constant_reciprocal(term))
}

/// The open poles of `terms`, each written as its keeper, straight from the rule
/// of the contract.
fn open_poles(terms: &[Term], c: &mut Context) -> Vec<Term> {
    let mut found = Vec::new();
    for term in terms {
        if is_scoped(term) {
            found.push(term.clone());
            continue;
        }
        if let Some((base, k)) = term.as_power()
            && k < 0
            && base.kind() != TermKind::Constant
        {
            found.push(base.power(-1, c).unwrap());
        }
        found.extend(open_poles(term.children(), c));
    }
    found
}

fn is_one_of(term: &Term, terms: &[Term], c: &mut Context) -> bool {
    terms.iter().any(|other| other.equals(term, c).unwrap())
}

/// Checks the factors of a zero witness, the bases of the ones of a product or
/// the factors of the core of a witness monomial: each is a keeper that lies
/// inside no other one and is no open pole of `others`.
fn check_keepers(
    keepers: &[Term],
    others: &[Term],
    c: &mut Context,
) -> std::result::Result<(), String> {
    let covered = open_poles(others, c);
    for (index, keeper) in keepers.iter().enumerate() {
        if !is_keeper(keeper) {
            return Err("a witness of a term that is no keeper".into());
        }
        if is_one_of(keeper, &covered, c) {
            return Err("a witness of an open pole of another part".into());
        }
        for (_, other) in keepers.iter().enumerate().filter(|(i, _)| *i != index) {
            if let Some((base, _)) = other.as_power() {
                let inside = open_poles(std::slice::from_ref(base), c);
                if is_one_of(keeper, &inside, c) {
                    return Err("a witness inside another one".into());
                }
            }
        }
    }
    Ok(())
}

/// Whether the sum `term` is primitive: the coefficient of its first
/// monomial that is not 0, or its constant when there is none, is 1.
fn is_primitive(term: &Term) -> bool {
    let (constant, coefficients, _) = term.as_sum().unwrap();
    let content = coefficients
        .iter()
        .find(|coefficient| !coefficient.is_zero())
        .unwrap_or(constant);
    is_one(content)
}

/// Checks the local rules of the canonical form at every node of `term`.
fn check_invariants(term: &Term, c: &mut Context) -> std::result::Result<(), String> {
    let mut stack = vec![term.clone()];
    while let Some(node) = stack.pop() {
        check_node(&node, c)?;
        stack.extend(node.children().iter().cloned());
    }
    Ok(())
}

fn check_power(base: &Term, k: i64) -> std::result::Result<(), String> {
    if matches!(base.kind(), TermKind::Number | TermKind::Product) {
        return Err("a power of a number or a product".into());
    }
    if base.kind() == TermKind::Sum && !is_primitive(base) {
        return Err("a power of a sum that is not primitive".into());
    }
    if k == 1 {
        return Err("the exponent 1".into());
    }
    if k == 0 && !is_reciprocal(base) && !is_scoped(base) {
        return Err("the exponent 0 outside a witness".into());
    }
    if k == 0 && is_constant_reciprocal(base) {
        return Err("a one of a constant, which is no base of N".into());
    }
    if base.as_constant() == Some("i") {
        return Err("a power of i, which reduces".into());
    }
    if let Some(degree) = root::root_degree(base)
        && k >= degree
    {
        return Err("a power of a root whose exponent reaches its degree".into());
    }
    if let Some((_, j)) = base.as_power()
        && mergeable(j, k)
    {
        return Err("a power of a power that merges".into());
    }
    Ok(())
}

fn check_product(
    coefficient: &Rational,
    factors: &[Term],
    c: &mut Context,
) -> std::result::Result<(), String> {
    if factors.is_empty() || (is_one(coefficient) && factors.len() == 1) {
        return Err("a product without factors, or one factor and 1".into());
    }
    if factors.len() == 1 && factors[0].kind() == TermKind::Sum {
        return Err("a product whose only factor is a sum".into());
    }
    for (index, factor) in factors.iter().enumerate() {
        if matches!(factor.kind(), TermKind::Number | TermKind::Product) {
            return Err("a number or a product as a factor".into());
        }
        if factor.kind() == TermKind::Sum && !is_primitive(factor) {
            return Err("a sum factor that is not primitive".into());
        }
        if index > 0 {
            let (a, s) = factor_key(&factors[index - 1]);
            let (b, t) = factor_key(factor);
            let by_base = a.compare(&b, c).unwrap();
            if by_base == Ordering::Greater || (by_base == Ordering::Equal && (s || !t)) {
                return Err("factor keys not strictly increasing".into());
            }
        }
    }
    if coefficient.is_zero() {
        return check_keepers(factors, &[], c);
    }
    let (ones, others): (Vec<Term>, Vec<Term>) = factors
        .iter()
        .cloned()
        .partition(|factor| matches!(factor.as_power(), Some((_, 0))));
    let bases: Vec<Term> = ones
        .iter()
        .map(|one| one.as_power().unwrap().0.clone())
        .collect();
    check_keepers(&bases, &others, c)
}

fn check_sum(
    constant: &Rational,
    coefficients: &[Rational],
    cores: &[Term],
    c: &mut Context,
) -> std::result::Result<(), String> {
    let operands = cores.len() + usize::from(!constant.is_zero());
    if operands < 2 || coefficients.len() != cores.len() {
        return Err("a sum of fewer than two operands".into());
    }
    let mut zeros = 0;
    for (index, core) in cores.iter().enumerate() {
        if core.kind() == TermKind::Number {
            return Err("a number as a core".into());
        }
        if core.kind() == TermKind::Sum {
            return Err("a sum as a core".into());
        }
        if let Some((factor, _)) = core.as_product()
            && !is_one(factor)
        {
            return Err("a core with a coefficient".into());
        }
        if coefficients[index].is_zero() {
            zeros += 1;
            let keepers = match core.as_product() {
                Some((_, factors)) => factors.to_vec(),
                None => vec![core.clone()],
            };
            let mut others = cores.to_vec();
            others.remove(index);
            check_keepers(&keepers, &others, c)?;
        }
        if index > 0 && cores[index - 1].compare(core, c).unwrap() != Ordering::Less {
            return Err("cores not strictly increasing".into());
        }
    }
    if zeros > 1 {
        return Err("more than one witness monomial".into());
    }
    Ok(())
}

fn check_node(term: &Term, c: &mut Context) -> std::result::Result<(), String> {
    if let Some((base, k)) = term.as_power() {
        return check_power(base, k);
    }
    if let Some((coefficient, factors)) = term.as_product() {
        return check_product(coefficient, factors, c);
    }
    if let Some((constant, coefficients, cores)) = term.as_sum() {
        return check_sum(constant, coefficients, cores, c);
    }
    if matches!(term.kind(), TermKind::Number | TermKind::Symbol) && !term.children().is_empty() {
        return Err("a leaf with children".into());
    }
    Ok(())
}

// Every node of the sample terms keeps the local rules of the canonical
// form.
#[test]
fn sample_terms_keep_the_local_rules_of_the_canonical_form() {
    let c = &mut context();
    for term in samples(c) {
        let text = show(&term, c);
        check_invariants(&term, c).unwrap_or_else(|error| panic!("{error}: {text}"));
    }
}

// A broken internal invariant is an `Internal` fault, never a panic: a
// symbol has no base, so asking for one fails; a symbol has no parts of a
// sum, so it has no content; a sum has no content 0, neither when its first
// two coefficients are 0 nor when its only coefficient and its constant are,
// where the inverse of the content would otherwise fail with
// `DivisionByZero`, and it is never scaled by 0; and a product whose only
// factor is a sum is not canonical, so a sum that meets one reports it.
#[test]
fn a_broken_invariant_is_an_internal_fault() {
    let c = &mut context();
    let x = symbol("x", c);
    let y = symbol("y", c);
    let error = node::first_child(&x).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::Internal));
    let error = sum::primitive(&x, c).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::Internal));
    let zeros = vec![Rational::from(0), Rational::from(0)];
    let shape = TermShape::Sum(Rational::from(0), zeros);
    let broken = node::make(shape, vec![x.clone(), y.clone()], c).unwrap();
    let error = sum::primitive(&broken, c).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::Internal));
    let inverse = x.power(-1, c).unwrap();
    let shape = TermShape::Sum(Rational::from(0), vec![Rational::from(0)]);
    let broken = node::make(shape, vec![inverse], c).unwrap();
    let error = sum::primitive(&broken, c).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::Internal));
    let pair = Term::sum(&[x.clone(), y], c).unwrap();
    let error = sum::scaled(&Rational::from(0), &pair, c).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::Internal));
    let broken = node::make(TermShape::Product(Rational::from(2)), vec![pair], c).unwrap();
    let error = Term::sum(&[broken, x], c).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::Internal));
}

// ---------------------------------------------------------------------------
// Scaling and primitive parts of sums

// Scaling a sum multiplies its constant and its coefficients and keeps its
// cores, their order and its witness monomial; the primitive part divides
// by the content, the first coefficient that is not 0, and a primitive sum
// is its own primitive part.
#[test]
fn scaling_keeps_the_cores_and_the_primitive_part_has_the_content_1() {
    let c = &mut context();
    let x = symbol("x", c);
    let y = symbol("y", c);
    let inverse = x.power(-1, c).unwrap();
    let parts = [
        integer(3, c),
        Term::product(&[integer(2, c), y.clone()], c).unwrap(),
        inverse.clone(),
        inverse.negate(c).unwrap(),
    ];
    let total = Term::sum(&parts, c).unwrap();
    assert_eq!(show(&total, c), "3 + 2*y + 0*x^(-1)");
    let scaled = sum::scaled(&Rational::from(-2), &total, c).unwrap();
    assert_eq!(show(&scaled, c), "-6 - 4*y + 0*x^(-1)");
    check_invariants(&scaled, c).unwrap();
    let (content, part) = sum::primitive(&total, c).unwrap();
    assert_eq!(content, Rational::from(2));
    assert_eq!(show(&part, c), "3/2 + y + 0*x^(-1)");
    assert!(is_primitive(&part));
    let (content, same) = sum::primitive(&part, c).unwrap();
    assert!(is_one(&content));
    assert!(Rc::ptr_eq(&same.0, &part.0));
    let mut index = 0;
    while index < total.children().len() {
        let (core, scaled_core) = (&total.children()[index], &scaled.children()[index]);
        assert!(Rc::ptr_eq(&core.0, &scaled_core.0));
        index += 1;
    }
    // A sum whose only monomial is the witness has its constant as its
    // content.
    let only = Term::sum(
        &[inverse.clone(), inverse.negate(c).unwrap(), integer(-4, c)],
        c,
    )
    .unwrap();
    let (content, part) = sum::primitive(&only, c).unwrap();
    assert_eq!(content, Rational::from(-4));
    assert_eq!(show(&part, c), "1 + 0*x^(-1)");
}

// ---------------------------------------------------------------------------
// Calls and the polynomials

// The expansion into polynomials fails with `NotPolynomial` as soon as it
// enters a call, before its arguments, wherever the call stands.
#[test]
fn the_expansion_into_polynomials_rejects_a_call() {
    let c = &mut context();
    let ring =
        crate::polynomial::PolynomialRing::new(crate::coefficient::Rationals, "x", c).unwrap();
    let x = symbol("x", c);
    let f = registered("exp", std::slice::from_ref(&x), c);
    let not_polynomial = ErrorKind::Fault(FaultKind::NotPolynomial);
    assert_eq!(ring.expand(&f, c).unwrap_err().kind(), not_polynomial);
    let sum = Term::sum(&[x.clone(), f.clone()], c).unwrap();
    assert_eq!(ring.expand(&sum, c).unwrap_err().kind(), not_polynomial);
    let product = Term::product(&[x, f], c).unwrap();
    assert_eq!(ring.expand(&product, c).unwrap_err().kind(), not_polynomial);
    // An argument that is not the variable is never reached.
    let y = symbol("y", c);
    let g = call("g", CallClass::Formal, &[y], c);
    assert_eq!(ring.expand(&g, c).unwrap_err().kind(), not_polynomial);
}

/// The outcome of `result` as a text: the value as `show` gives it, or the
/// kind of the error with the limit that it names.
fn outcome_text<T>(result: Result<T>, show: &dyn Fn(&T) -> String) -> String {
    match result {
        Ok(value) => show(&value),
        Err(error) => format!(
            "{:?} {:?}",
            error.kind(),
            error.exceeded().map(|limit| limit.id().clone())
        ),
    }
}

/// The differential test of a rewrite of merged code: runs the rewritten
/// code `new` and the copy of the code from before the rewrite `old` under
/// the default limits and under every work budget up to the work that `old`
/// uses, so that each stops at each of its charge points, and asserts that
/// they agree: the same outcome, and the same work used.
pub(super) fn agree_under_every_budget<T>(
    what: &str,
    old: &dyn Fn(&mut Context) -> Result<T>,
    new: &dyn Fn(&mut Context) -> Result<T>,
    show: &dyn Fn(&T) -> String,
) {
    let first = &mut Context::new(Limits::new(), CancelFlag::new());
    let expected = outcome_text(old(first), show);
    let work = first.work_used();
    let second = &mut Context::new(Limits::new(), CancelFlag::new());
    assert_eq!(outcome_text(new(second), show), expected, "{what}");
    assert_eq!(second.work_used(), work, "{what}: work");
    for budget in 0..=work {
        let limits = Limits::new().with_max_work(budget);
        let before = &mut Context::new(limits, CancelFlag::new());
        let after = &mut Context::new(limits, CancelFlag::new());
        assert_eq!(
            outcome_text(old(before), show),
            outcome_text(new(after), show),
            "{what}: budget {budget}"
        );
        assert_eq!(
            before.work_used(),
            after.work_used(),
            "{what}: work under {budget}"
        );
    }
}

/// The display of `term`, under the default limits.
pub(super) fn text(term: &Term) -> String {
    term.display(&mut context()).unwrap()
}

/// The displays of `terms`, separated by semicolons.
pub(super) fn texts(terms: &[Term]) -> String {
    let mut parts = Vec::new();
    for term in terms {
        parts.push(text(term));
    }
    parts.join("; ")
}

/// Terms of the differential tests of the rewrites: symbols, a sum, powers
/// of both signs and a power of a sum, built under the default limits.
pub(super) fn sample_terms() -> Vec<Term> {
    let c = &mut context();
    let x = symbol("x", c);
    let y = symbol("y", c);
    let z = symbol("z", c);
    let sum = Term::sum(&[x.clone(), y.clone()], c).unwrap();
    vec![
        x.clone(),
        y.clone(),
        z.clone(),
        sum.clone(),
        x.power(2, c).unwrap(),
        x.power(-1, c).unwrap(),
        y.power(-2, c).unwrap(),
        sum.power(3, c).unwrap(),
    ]
}

// ---------------------------------------------------------------------------
// The records that the call constructor reads

/// The functions of the registry, in the order of the records.
const FUNCTIONS: [FunctionId; 11] = [
    FunctionId::Sin,
    FunctionId::Cos,
    FunctionId::Tan,
    FunctionId::Asin,
    FunctionId::Acos,
    FunctionId::Atan,
    FunctionId::Exp,
    FunctionId::Log,
    FunctionId::Sqrt,
    FunctionId::Rootn,
    FunctionId::Abs,
];

/// The name of the record of `id`.
fn function_name(id: FunctionId) -> String {
    let record = registry::record(id);
    String::from_utf8(record.name[..record.length].to_vec()).unwrap()
}

/// The arguments of a call of `id` at `operand`: the literal degree 3 follows
/// the operand of a function of two arguments, `rootn`.
fn arguments_at(id: FunctionId, operand: &Term, c: &mut Context) -> Vec<Term> {
    if registry::record(id).arity == 2 {
        vec![operand.clone(), integer(3, c)]
    } else {
        vec![operand.clone()]
    }
}

// A value $q \pi$ of a point-value slot is the product of $q$ and $\pi$ built by
// the product constructor, which checks the exponent 1 of $\pi$ against
// `max_exponent`: under a limit of 0, asin(1), acos(0) and atan(1) fail with
// `ResourceLimit` naming `max_exponent`, as the product of 1/2 and pi does,
// and under the default limits each is that product.
#[test]
fn values_q_pi_are_built_by_the_product_constructor() {
    use crate::number::Integer;
    use crate::{LimitField, LimitId};

    let exponent = LimitId::Field(LimitField::Exponent);
    let none = &mut Context::new(Limits::new().with_max_exponent(0), CancelFlag::new());
    let half = Rational::from(1).divide(&Rational::from(2), none).unwrap();
    let half = Term::number(half, none).unwrap();
    let pi = Term::constant("pi", none).unwrap();
    let error = Term::product(&[half, pi], none).unwrap_err();
    assert_eq!(error.exceeded().unwrap().id(), &exponent);
    let c = &mut context();
    for (name, operand, denominator) in [("asin", 1, 2_i64), ("acos", 0, 2), ("atan", 1, 4)] {
        let argument = integer(operand, none);
        let error = Term::call(name, &[argument], none).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::ResourceLimit, "{name}({operand})");
        assert_eq!(error.exceeded().unwrap().id(), &exponent);
        let argument = integer(operand, c);
        let value = Term::call(name, &[argument], c).unwrap();
        let q = Rational::new(Integer::from(1_i64), Integer::from(denominator), c).unwrap();
        let q = Term::number(q, c).unwrap();
        let pi = Term::constant("pi", c).unwrap();
        let expected = Term::product(&[q, pi], c).unwrap();
        assert!(value.equals(&expected, c).unwrap(), "{name}({operand})");
    }
}

// A value $c i$ or $i \sqrt{-q}$ of a principal square root is built by the
// product constructor, which checks the exponent 1 of $i$ against
// `max_exponent`: under a limit of 0, sqrt(-4) and sqrt(-12) fail with
// `ResourceLimit` naming `max_exponent`, as the product of 2 and i does,
// while sqrt(-1) is the constant i. Under the default limits each value is
// that product, and the quartic root $t + t i$ is that sum.
#[test]
fn values_c_i_are_built_by_the_product_constructor() {
    use crate::{LimitField, LimitId};

    let exponent = LimitId::Field(LimitField::Exponent);
    let none = &mut Context::new(Limits::new().with_max_exponent(0), CancelFlag::new());
    let two = integer(2, none);
    let i = Term::constant("i", none).unwrap();
    let error = Term::product(&[two, i.clone()], none).unwrap_err();
    assert_eq!(error.exceeded().unwrap().id(), &exponent);
    for operand in [-4, -12] {
        let argument = integer(operand, none);
        let error = Term::call("sqrt", &[argument], none).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::ResourceLimit, "sqrt({operand})");
        assert_eq!(error.exceeded().unwrap().id(), &exponent);
    }
    let argument = integer(-1, none);
    let value = Term::call("sqrt", &[argument], none).unwrap();
    assert!(value.equals(&i, none).unwrap());

    let c = &mut context();
    let i = Term::constant("i", c).unwrap();
    let value = Term::call("sqrt", &[integer(-4, c)], c).unwrap();
    let expected = Term::product(&[integer(2, c), i.clone()], c).unwrap();
    assert!(value.equals(&expected, c).unwrap());
    let value = Term::call("sqrt", &[integer(-12, c)], c).unwrap();
    let root = Term::call("sqrt", &[integer(12, c)], c).unwrap();
    let expected = Term::product(&[i.clone(), root], c).unwrap();
    assert!(value.equals(&expected, c).unwrap());
    assert_eq!(show(&value, c), "i*sqrt(12)");
    let value = Term::call("rootn", &[integer(-64, c), integer(4, c)], c).unwrap();
    let imaginary = Term::product(&[integer(2, c), i], c).unwrap();
    let expected = Term::sum(&[integer(2, c), imaginary], c).unwrap();
    assert!(value.equals(&expected, c).unwrap());
}

// The call constructor takes its rules from the records of the registry: at
// the argument of each point-value slot of each of the eleven functions, 0,
// 1, -1 or i, the call is the term that the template of the slot gives, the
// 19 registered values; at each quarter turn k pi / 2 of the records with
// the quarter-turn family, the call is the term of entry k, or fails with
// `OutsideDomain` where the entry is outside the domain; at $-x$, the call is
// the term of the parity of the record, $-f(x)$, $f(x)$, $\pi - f(x)$ or the
// call $f(-x)$; at a representative of each kind of undefined points, 0, a
// zero witness, $\pi/2$, $3/2$, $-3/2$ and $2i$, and at the degree 0, the
// call fails with `OutsideDomain` exactly where the record names that kind;
// and each of the four unconditional entries of the identity list that the
// constructor and the products apply is read as unconditional and gives its
// right side, the roots of the powers of roots being recognized through
// `root_pow` among the registered calls only.
#[test]
fn the_call_constructor_reads_its_rules_from_the_registry() {
    let c = &mut context();
    let x = symbol("x", c);
    let i = Term::constant("i", c).unwrap();
    let pi = Term::constant("pi", c).unwrap();
    let points = [integer(0, c), integer(1, c), integer(-1, c), i];
    let mut values = 0;
    let mut turns = 0;
    for id in FUNCTIONS {
        let name = function_name(id);
        let items = registry::items(id);
        let slots = [
            items.at_zero,
            items.at_one,
            items.at_minus_one,
            items.at_unit,
        ];
        for (slot, point) in slots.into_iter().zip(&points) {
            let Some(expected) = call::point_term(slot, point, Some(3), c).unwrap() else {
                continue;
            };
            let built = registered(&name, &arguments_at(id, point, c), c);
            let at = show(point, c);
            assert!(built.equals(&expected, c).unwrap(), "{name} at {at}");
            values += 1;
        }
        if items.family != FunctionFamily::QuarterTurns {
            for entry in items.quarter_turns {
                assert_eq!(entry, FunctionQuarterValue::NoQuarterTurns, "{name}");
            }
            continue;
        }
        for (k, entry) in items.quarter_turns.into_iter().enumerate() {
            let half = Rational::from(k as i64)
                .divide(&Rational::from(2), c)
                .unwrap();
            let turn = Term::number(half, c).unwrap();
            let argument = Term::product(&[turn, pi.clone()], c).unwrap();
            let result = Term::call(&name, &[argument], c);
            if entry == FunctionQuarterValue::Undefined {
                let error = result.unwrap_err();
                assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
            } else {
                let expected = call::quarter_term(entry, c).unwrap().unwrap();
                assert!(
                    result.unwrap().equals(&expected, c).unwrap(),
                    "{name} at {k}"
                );
            }
            turns += 1;
        }
    }
    assert_eq!(values, 19);
    assert_eq!(turns, 12);
    assert_eq!(parities_at_minus_x(&x, &pi, c), 7);
    assert_eq!(undefined_points_of_the_records(&x, &pi, c), 11);
    let entries = [
        FunctionIdentityId::SqrtEqRootn,
        FunctionIdentityId::RootnOne,
        FunctionIdentityId::AbsAbs,
        FunctionIdentityId::RootPow,
    ];
    for entry in entries {
        let identity = registry::identity(entry);
        assert_eq!(identity.class, FunctionIdentityClass::Unconditional);
        assert_eq!(identity.condition, FunctionIdentityCondition::NoCondition);
    }
    // rootn(x, 2) = sqrt(x) and rootn(x, 1) = x.
    let sqrt_x = registered("sqrt", std::slice::from_ref(&x), c);
    let two = integer(2, c);
    let square_root = registered("rootn", &[x.clone(), two], c);
    assert!(square_root.equals(&sqrt_x, c).unwrap());
    let one = integer(1, c);
    let first = registered("rootn", &[x.clone(), one], c);
    assert!(first.equals(&x, c).unwrap());
    // |abs(x)| = abs(x).
    let abs_x = registered("abs", std::slice::from_ref(&x), c);
    let nested = registered("abs", std::slice::from_ref(&abs_x), c);
    assert!(nested.equals(&abs_x, c).unwrap());
    // rootn(x, 3)^7 = x^2 rootn(x, 3), the roots recognized by root_pow.
    let three = integer(3, c);
    let cube_root = registered("rootn", &[x.clone(), three], c);
    assert_eq!(root::root_degree(&sqrt_x), Some(2));
    assert_eq!(root::root_degree(&cube_root), Some(3));
    assert_eq!(root::root_degree(&abs_x), None);
    let power = cube_root.power(7, c).unwrap();
    assert_eq!(show(&power, c), "x^2*rootn(x, 3)");
    let square = x.power(2, c).unwrap();
    let expected = Term::product(&[square, cube_root], c).unwrap();
    assert!(power.equals(&expected, c).unwrap());
    // A formal call named `sqrt` is no root: its square stays a power.
    let formal = call("sqrt", CallClass::Formal, std::slice::from_ref(&x), c);
    assert_eq!(root::root_degree(&formal), None);
    let kept = formal.power(2, c).unwrap();
    assert_eq!(kept.as_power().map(|(_, exponent)| exponent), Some(2));
}

/// Checks the call of each record at $-x$ against the parity of the record:
/// $-f(x)$ for `Odd`, $f(x)$ for `Even`, $\pi - f(x)$ for `Reflection` and
/// the call $f(-x)$ as it is for none; the number of records with a parity.
fn parities_at_minus_x(x: &Term, pi: &Term, c: &mut Context) -> usize {
    let minus_x = x.negate(c).unwrap();
    let mut parities = 0;
    for id in FUNCTIONS {
        let name = function_name(id);
        let at_x = registered(&name, &arguments_at(id, x, c), c);
        let reflected = arguments_at(id, &minus_x, c);
        let built = registered(&name, &reflected, c);
        let parity = registry::items(id).parity;
        let expected = match parity {
            FunctionParity::Odd => at_x.negate(c).unwrap(),
            FunctionParity::Even => at_x,
            FunctionParity::Reflection => {
                let negated = at_x.negate(c).unwrap();
                Term::sum(&[pi.clone(), negated], c).unwrap()
            }
            FunctionParity::NoParity | FunctionParity::Empty => {
                call::call_node(id, &reflected, c).unwrap()
            }
        };
        assert!(built.equals(&expected, c).unwrap(), "{name} at -x");
        if !matches!(parity, FunctionParity::NoParity | FunctionParity::Empty) {
            parities += 1;
        }
    }
    parities
}

/// Checks the call of each record at a representative of each kind of
/// undefined points, and of `rootn` at the degree 0, against the undefined
/// points of the record: `OutsideDomain` exactly where the record names
/// the kind of the argument; the number of calls rejected.
fn undefined_points_of_the_records(x: &Term, pi: &Term, c: &mut Context) -> usize {
    use FunctionUndefinedPoints::{BeyondOneOrImaginary, ImaginaryMultiples};
    use FunctionUndefinedPoints::{ExcludedDegrees, OddHalfPiMultiples, Zero};

    let inverse = x.power(-1, c).unwrap();
    let witness = inverse.subtract(&inverse, c).unwrap();
    let half = Rational::from(1).divide(&Rational::from(2), c).unwrap();
    let half = Term::number(half, c).unwrap();
    let half_pi = Term::product(&[half, pi.clone()], c).unwrap();
    let beyond = Rational::from(3).divide(&Rational::from(2), c).unwrap();
    let beyond = Term::number(beyond, c).unwrap();
    let below = beyond.negate(c).unwrap();
    let i = Term::constant("i", c).unwrap();
    let imaginary = Term::product(&[integer(2, c), i], c).unwrap();
    let representatives = [
        (integer(0, c), vec![Zero]),
        (witness, vec![Zero]),
        (half_pi, vec![OddHalfPiMultiples]),
        (beyond, vec![BeyondOneOrImaginary]),
        (below, vec![BeyondOneOrImaginary]),
        (imaginary, vec![BeyondOneOrImaginary, ImaginaryMultiples]),
    ];
    let outside = ErrorKind::Fault(FaultKind::OutsideDomain);
    let mut rejected = 0;
    for id in FUNCTIONS {
        let name = function_name(id);
        let points = registry::items(id).undefined_points;
        for (argument, kinds) in &representatives {
            let result = Term::call(&name, &arguments_at(id, argument, c), c);
            let failed = matches!(&result, Err(error) if error.kind() == outside);
            let at = show(argument, c);
            assert_eq!(failed, kinds.contains(&points), "{name} at {at}");
            assert!(failed || result.is_ok(), "{name} at {at}");
            rejected += usize::from(failed);
        }
        if let Some(position) = call::degree_position(&registry::record(id)) {
            let mut arguments = arguments_at(id, x, c);
            arguments[position] = integer(0, c);
            let result = Term::call(&name, &arguments, c);
            let failed = matches!(&result, Err(error) if error.kind() == outside);
            assert_eq!(failed, points == ExcludedDegrees, "{name} of degree 0");
            rejected += usize::from(failed);
        }
    }
    rejected
}

/// The work that `step` charges to `c`.
fn work(c: &mut Context, step: impl FnOnce(&mut Context)) -> u64 {
    let before = c.work_used();
    step(c);
    c.work_used() - before
}

// The rows of the charge table for calls, worked out from the table, with
// the charges of the constructors that a rule calls measured on their own:
// the checks charge nothing and a call node 1 and 1 per child; the parity of
// sin(-x) negates the operand and the value, and the reflection of acos(-x)
// adds the constant node of pi and the sum; a value q pi is `Rational::new`,
// the constant node and the product; a principal root charges 1 per step of
// its search of divisors, per bit chosen and per step of Newton's method,
// with the operations of the exact numbers, 1 each on these small numbers;
// and a root reduced in a round of a product 1, each round charged as the
// first. Each construction charges the same under the default limits and
// under a wide work budget.
#[test]
fn calls_charge_the_amounts_of_the_charge_table() {
    let mut charges = Vec::new();
    for limits in [Limits::new(), Limits::new().with_max_work(u64::MAX)] {
        let c = &mut Context::new(limits, CancelFlag::new());
        charges.push(call_charges(c));
    }
    assert_eq!(charges[0], charges[1]);
}

/// The charges of the calls of [`calls_charge_the_amounts_of_the_charge_table`],
/// each checked against the table.
fn call_charges(c: &mut Context) -> Vec<u64> {
    use crate::number::Integer;

    let x = symbol("x", c);
    let minus_x = x.negate(c).unwrap();
    let pi = Term::constant("pi", c).unwrap();
    let i = Term::constant("i", c).unwrap();
    let mut charges = Vec::new();
    // sin(x): the call node with 1 child.
    let sin_x = registered("sin", std::slice::from_ref(&x), c);
    let node = work(c, |c| drop(registered("sin", std::slice::from_ref(&x), c)));
    assert_eq!(node, 2);
    // sin(-x) = -sin(x): the negation of the operand, the node of sin(x) and
    // the negation of the value.
    let flip = work(c, |c| drop(minus_x.negate(c).unwrap()));
    let negation = work(c, |c| drop(sin_x.negate(c).unwrap()));
    let odd = work(c, |c| {
        drop(registered("sin", std::slice::from_ref(&minus_x), c))
    });
    assert_eq!(odd, flip + 2 + negation);
    charges.push(odd);
    // acos(-x) = pi - acos(x): the negation of the operand, the node of
    // acos(x), its negation, the constant node of pi and the sum.
    let acos_x = registered("acos", std::slice::from_ref(&x), c);
    let negated = acos_x.negate(c).unwrap();
    let negation = work(c, |c| drop(acos_x.negate(c).unwrap()));
    let sum = work(c, |c| drop(Term::sum(&[pi.clone(), negated], c).unwrap()));
    let reflection = work(c, |c| {
        drop(registered("acos", std::slice::from_ref(&minus_x), c))
    });
    assert_eq!(reflection, flip + 2 + negation + 1 + sum);
    charges.push(reflection);
    // asin(1) = 1/2 pi: `Rational::new` of 1/2, the constant node of pi and
    // the product of the two by the product constructor.
    let half = Rational::new(Integer::from(1_i64), Integer::from(2_i64), c).unwrap();
    let times = work(c, |c| {
        drop(product::product(half, std::slice::from_ref(&pi), c).unwrap());
    });
    let one = integer(1, c);
    let value = work(c, |c| drop(registered("asin", &[one], c)));
    assert_eq!(value, 1 + 1 + times);
    charges.push(value);
    // sqrt(2): 2 has 2 bits, so the search stops before d = 2, and the call
    // node with 1 child is all.
    let two = integer(2, c);
    let kept = work(c, |c| drop(registered("sqrt", &[two], c)));
    assert_eq!(kept, 2);
    charges.push(kept);
    // rootn(8, 3) = 2: trial division tests d = 2 > 3/2, identifies prime 3
    // (1 unit), tests prime 3 (1 unit); the integer cube root of 8 has m = 1
    // and s = 1: its highest bit 2 by 1 doubling, 1; 1 bit chosen, 1, with the
    // halving 1, the candidate 3, 1, and the divisions 8/3 and 2/3, 2; no bit
    // remains; the check 8/2, 4/2 and 2/2, 3; `Rational::new` of 2, 1; and the
    // number node, 1.
    let arguments = [integer(8, c), integer(3, c)];
    let cube = work(c, |c| drop(registered("rootn", &arguments, c)));
    assert_eq!(cube, 1 + 1 + 1 + (1 + 1 + 1 + 2) + 3 + 1 + 1);
    charges.push(cube);
    // rootn(64, 6) = 2: trial step d = 2 (1 unit), strip_factor divides 6 -> 3
    // (1 unit), reduce_by_prime tests prime 2 (1 unit) and takes the square
    // root of 64, with m = 3 and s = 1: its highest bit 8 by 3 doublings, 3;
    // 1 bit chosen, 1, with the halving 1, the candidate 12, 1, and 64/12, 1;
    // the start 11 of Newton's method, 4 - 1 and 8 + 3, 2; 2 steps, 2, with
    // 64/11 and 64/8, 2, and for the first the difference 5 - 11, its quotient
    // by 2 and the sum, 3; the check 64/8 and 8/8, 2; and `Rational::new` of
    // 8, 1. Then trial step d = 3 > 3/3 identifies prime 3 (1 unit),
    // reduce_by_prime tests prime 3 (1 unit) with the cube root of 8 as above
    // (10); and the number node, 1.
    let arguments = [integer(64, c), integer(6, c)];
    let sixth = work(c, |c| drop(registered("rootn", &arguments, c)));
    let square = 1 + 1 + 1 + 3 + (1 + 1 + 1 + 1) + 2 + (2 + 2 + 3) + 2 + 1;
    assert_eq!(sixth, square + 1 + 1 + 10 + 1);
    charges.push(sixth);
    // sqrt(-1) = i: `Rational::negate` and the constant node of i.
    let minus_one = integer(-1, c);
    let unit = work(c, |c| drop(registered("sqrt", &[minus_one], c)));
    assert_eq!(unit, 1 + 1);
    charges.push(unit);
    // sqrt(-4) = 2i: `Rational::negate`; trial step d = 2 > 2/2 identifies
    // prime 2 (1 unit), reduce_by_prime tests prime 2 (1 unit), and takes the
    // square root of 4, with m = 1 and s = 1: 1 doubling, 1 bit with the
    // halving, the candidate and 4/3, 4, and the check 4/2 and 2/2, 2;
    // `Rational::new` of 2, 1; the constant node of i; and the product of 2
    // and i by the product constructor.
    let product_two_i = work(c, |c| {
        drop(product::product(Rational::from(2), std::slice::from_ref(&i), c).unwrap());
    });
    let minus_four = integer(-4, c);
    let imaginary = work(c, |c| drop(registered("sqrt", &[minus_four], c)));
    assert_eq!(imaginary, 1 + 1 + 1 + 1 + 4 + 2 + 1 + 1 + product_two_i);
    charges.push(imaginary);
    // sqrt(x)^2 = x: the power, 1; the first round, with the merge of the one
    // item, 1, and the root reduced, 1; the second round, with the merge of
    // x, 1; and the factor of the entry, 1.
    let s = registered("sqrt", std::slice::from_ref(&x), c);
    let squared = work(c, |c| drop(s.power(2, c).unwrap()));
    assert_eq!(squared, 1 + (1 + 1) + 1 + 1);
    charges.push(squared);
    // sqrt(x) sqrt(x) = x: the 2 operands; the first round, with the sort of
    // 2 items, 2 placed and 1 comparison of s and s, the merge of 2 items
    // with 1 comparison, and the root reduced, 1; the second round, with the
    // merge of x, 1; and the factor of the entry, 1.
    let comparison = work(c, |c| assert!(s.compare(&s, c).unwrap().is_eq()));
    let twice = work(c, |c| {
        drop(Term::product(&[s.clone(), s.clone()], c).unwrap())
    });
    assert_eq!(twice, 2 + (2 + comparison) + (2 + comparison) + 1 + 1 + 1);
    charges.push(twice);
    charges
}

// ---------------------------------------------------------------------------
// Conditions and formal calls (unit tests)

#[test]
fn conditions_rank_seven_and_order_within_rank() {
    let c = &mut context();
    let x = symbol("x", c);
    let y = symbol("y", c);
    let sum = Term::sum(&[x.clone(), y.clone()], c).unwrap();

    let f_cond = Term::truth(false, c).unwrap();
    let t_cond = Term::truth(true, c).unwrap();
    let eq_cond = Term::comparison(Relation::Eq, &x, &y, c).unwrap();
    let ne_cond = Term::comparison(Relation::Ne, &x, &y, c).unwrap();
    let lt_cond = Term::comparison(Relation::Lt, &x, &y, c).unwrap();
    let le_cond = Term::comparison(Relation::Le, &x, &y, c).unwrap();
    let gt_cond = Term::comparison(Relation::Gt, &x, &y, c).unwrap();
    let ge_cond = Term::comparison(Relation::Ge, &x, &y, c).unwrap();
    let p_complex = Term::property("complex", &x, c).unwrap();
    let p_real = Term::property("real", &x, c).unwrap();
    let def_cond = Term::defined(&x, c).unwrap();
    let not_cond = Term::not(&eq_cond, c).unwrap();
    let and_cond = Term::and(&[eq_cond.clone(), def_cond.clone()], c).unwrap();
    let or_cond = Term::or(&[eq_cond.clone(), def_cond.clone()], c).unwrap();

    let chain = [
        sum,
        f_cond.clone(),
        t_cond.clone(),
        eq_cond.clone(),
        ne_cond.clone(),
        lt_cond.clone(),
        le_cond.clone(),
        gt_cond.clone(),
        ge_cond.clone(),
        p_complex.clone(),
        p_real.clone(),
        def_cond.clone(),
        not_cond.clone(),
        and_cond.clone(),
        or_cond.clone(),
    ];
    let mut index = 0;
    while index + 1 < chain.len() {
        assert_eq!(order(&chain[index], &chain[index + 1], c), Ordering::Less);
        assert_eq!(
            order(&chain[index + 1], &chain[index], c),
            Ordering::Greater
        );
        index += 1;
    }
    assert_eq!(f_cond.kind(), TermKind::Condition);
    assert_eq!(f_cond.kind().rank(), 7);
    assert!(f_cond.is_condition());
    assert!(!x.is_condition());
}

#[test]
fn conditions_and_formal_calls_match_recount_storage_and_debug() {
    let c = &mut context();
    let x = symbol("x", c);
    let y = symbol("y", c);
    let one = integer(1, c);

    let items = [
        Term::truth(true, c).unwrap(),
        Term::truth(false, c).unwrap(),
        Term::comparison(Relation::Eq, &x, &y, c).unwrap(),
        Term::comparison(Relation::Lt, &x, &y, c).unwrap(),
        Term::property("real", &x, c).unwrap(),
        Term::defined(&x, c).unwrap(),
        Term::not(&Term::comparison(Relation::Eq, &x, &y, c).unwrap(), c).unwrap(),
        Term::and(
            &[
                Term::comparison(Relation::Gt, &x, &one, c).unwrap(),
                Term::defined(&y, c).unwrap(),
            ],
            c,
        )
        .unwrap(),
        Term::or(
            &[
                Term::comparison(Relation::Gt, &x, &one, c).unwrap(),
                Term::defined(&y, c).unwrap(),
            ],
            c,
        )
        .unwrap(),
        Term::piecewise(
            &Term::comparison(Relation::Gt, &x, &one, c).unwrap(),
            &x,
            &y,
            c,
        )
        .unwrap(),
        Term::derivative(&x, "x", &one, c).unwrap(),
        Term::substitute(&x, &[("y", y.clone()), ("x", one.clone())], c).unwrap(),
    ];
    for item in &items {
        let (size, depth, bytes, negative) = recount(item);
        assert_eq!(item.storage(), Storage::new(size, bytes));
        assert_eq!(item.depth(), depth);
        assert_eq!(item.has_negative_power(), negative);
    }
    assert_eq!(
        items[0].storage(),
        Storage::new(1, 4),
        "true storage bytes = 4"
    );
    assert_eq!(
        items[1].storage(),
        Storage::new(1, 5),
        "false storage bytes = 5"
    );
    assert_eq!(
        items[2].storage(),
        Storage::new(3, 1 + 1 + 6),
        "x == y storage bytes"
    );
    assert_eq!(
        items[3].storage(),
        Storage::new(3, 1 + 1 + 5),
        "x < y storage bytes"
    );
    assert_eq!(
        items[4].storage(),
        Storage::new(2, 1 + 4 + 7),
        "is_real(x) storage bytes"
    );
    assert_eq!(
        items[5].storage(),
        Storage::new(2, 1 + 11),
        "defined(x) storage bytes"
    );
    assert!(format!("{:?}", items[0]).contains("Truth(true)"));
}

#[test]
fn formal_calls_order_after_registered_calls_of_same_name() {
    let c = &mut context();
    let x = symbol("x", c);
    let reg_sin = registered("sin", std::slice::from_ref(&x), c);
    let formal_sin = call("sin", CallClass::Formal, std::slice::from_ref(&x), c);
    assert_eq!(reg_sin.call_class(), Some(CallClass::Registered));
    assert_eq!(formal_sin.call_class(), Some(CallClass::Formal));
    assert_eq!(x.call_class(), None);
    assert_eq!(order(&reg_sin, &formal_sin, c), Ordering::Less);
}

#[test]
fn property_names_match_assumptions_property_all_one_to_one() {
    use crate::Span;
    use crate::assumptions::Property;

    let c = &mut context();
    let x = symbol("x", c);
    assert_eq!(Property::ALL.len(), 9);

    let mut seen = Vec::new();
    for prop in Property::ALL {
        let name = prop.to_string();
        assert!(!seen.contains(&name), "duplicate property name {name}");
        seen.push(name.clone());

        assert!(condition::check_property_name(&name).is_ok(), "{name}");
        assert_eq!(name.parse::<Property>().unwrap(), prop);
        let pred = Term::property(&name, &x, c).unwrap();
        assert_eq!(
            pred.as_condition().map(|(shape, _)| shape),
            Some(&CondShape::Predicate(name))
        );
    }

    let before = c.work_used();
    for (bad, expected_span) in [
        ("", Span::new(0, 0)),
        ("Real", Span::new(0, 4)),
        ("COMPLEX", Span::new(0, 7)),
        ("real-1", Span::new(4, 5)),
        ("1real", Span::new(0, 1)),
        ("even", Span::new(0, 4)),
        ("prime", Span::new(0, 5)),
        ("pi", Span::new(0, 2)),
        ("i", Span::new(0, 1)),
        ("undefined", Span::new(0, 9)),
        ("is_real", Span::new(0, 7)),
    ] {
        let err = condition::check_property_name(bad).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::Syntax), "{bad}");
        assert_eq!(err.span(), expected_span, "{bad}");
        let term_err = Term::property(bad, &x, c).unwrap_err();
        assert_eq!(
            term_err.kind(),
            ErrorKind::Fault(FaultKind::Syntax),
            "{bad}"
        );
        assert_eq!(term_err.span(), expected_span, "{bad}");
    }
    assert_eq!(c.work_used(), before);
}

#[test]
fn condition_and_formal_call_storage_formulas_and_negative_flags() {
    use crate::assumptions::Property;

    let c = &mut context();
    let x = symbol("x", c);
    let y = symbol("y", c);
    let z = symbol("z", c);
    let one = integer(1, c);
    let two = integer(2, c);
    let x_inv = x.power(-1, c).unwrap();
    let pi_inv = Term::constant("pi", c).unwrap().power(-1, c).unwrap();

    assert_eq!(Term::truth(true, c).unwrap().storage(), Storage::new(1, 4));
    assert_eq!(Term::truth(false, c).unwrap().storage(), Storage::new(1, 5));

    for (rel, own) in [
        (Relation::Eq, 6_u64),
        (Relation::Ne, 6),
        (Relation::Lt, 5),
        (Relation::Le, 6),
        (Relation::Gt, 5),
        (Relation::Ge, 6),
    ] {
        let cmp = Term::comparison(rel, &x, &y, c).unwrap();
        assert_eq!(cmp.storage(), Storage::new(3, 1 + 1 + own), "{rel:?}");
    }

    for prop in Property::ALL {
        let name = prop.to_string();
        let pred = Term::property(&name, &x, c).unwrap();
        let expected_own = ("is_".len() + name.len()) as u64 + 4;
        assert_eq!(expected_own, name.len() as u64 + 7);
        assert_eq!(pred.storage(), Storage::new(2, 1 + expected_own), "{name}");
    }

    assert_eq!(
        Term::defined(&x, c).unwrap().storage(),
        Storage::new(2, 1 + 11)
    );

    let eq = Term::comparison(Relation::Eq, &x, &y, c).unwrap();
    let lt = Term::comparison(Relation::Lt, &x, &z, c).unwrap();
    let def_y = Term::defined(&y, c).unwrap();
    assert_eq!(
        Term::not(&eq, c).unwrap().storage(),
        Storage::new(1 + eq.size(), eq.storage().bytes + 7)
    );

    let and2 = Term::and(&[eq.clone(), def_y.clone()], c).unwrap();
    assert_eq!(
        and2.storage(),
        Storage::new(
            1 + eq.size() + def_y.size(),
            eq.storage().bytes + def_y.storage().bytes + 3 + 4 * 2
        )
    );
    let and3 = Term::and(&[eq.clone(), lt.clone(), def_y.clone()], c).unwrap();
    assert_eq!(
        and3.storage(),
        Storage::new(
            1 + eq.size() + lt.size() + def_y.size(),
            eq.storage().bytes + lt.storage().bytes + def_y.storage().bytes + 3 + 4 * 3
        )
    );

    let or2 = Term::or(&[eq.clone(), def_y.clone()], c).unwrap();
    assert_eq!(
        or2.storage(),
        Storage::new(
            1 + eq.size() + def_y.size(),
            eq.storage().bytes + def_y.storage().bytes + 2 + 4 * 2
        )
    );
    let or3 = Term::or(&[eq.clone(), lt.clone(), def_y.clone()], c).unwrap();
    assert_eq!(
        or3.storage(),
        Storage::new(
            1 + eq.size() + lt.size() + def_y.size(),
            eq.storage().bytes + lt.storage().bytes + def_y.storage().bytes + 2 + 4 * 3
        )
    );

    let pw = Term::piecewise(&eq, &x, &y, c).unwrap();
    assert_eq!(
        pw.storage(),
        Storage::new(
            1 + eq.size() + 2,
            eq.storage().bytes + 2 + "piecewise".len() as u64 + 4 * 3
        )
    );

    let deriv = Term::derivative(&x, "x", &two, c).unwrap();
    assert_eq!(
        deriv.storage(),
        Storage::new(
            1 + 1 + 1 + 1,
            1 + 1 + two.storage().bytes + "derivative".len() as u64 + 4 * 3
        )
    );

    let sub1 = Term::substitute(&x, &[("x", one.clone())], c).unwrap();
    assert_eq!(
        sub1.storage(),
        Storage::new(
            1 + 1 + 1 + 1,
            1 + 1 + one.storage().bytes + "substitute".len() as u64 + 4 * 3
        )
    );
    let sub2 = Term::substitute(&x, &[("y", two.clone()), ("x", one.clone())], c).unwrap();
    assert_eq!(
        sub2.storage(),
        Storage::new(
            1 + 1 + 2 + 2,
            1 + 2 + one.storage().bytes + two.storage().bytes + "substitute".len() as u64 + 4 * 5
        )
    );

    // Check negative-power flags and recursive measure agreement across negative & non-negative samples.
    let neg_items = [
        Term::comparison(Relation::Gt, &x_inv, &integer(0, c), c).unwrap(),
        Term::comparison(Relation::Eq, &x, &pi_inv, c).unwrap(),
        Term::property("real", &x_inv, c).unwrap(),
        Term::defined(&x_inv, c).unwrap(),
        Term::not(&Term::comparison(Relation::Eq, &x_inv, &one, c).unwrap(), c).unwrap(),
        Term::and(&[eq.clone(), Term::defined(&x_inv, c).unwrap()], c).unwrap(),
        Term::or(&[eq.clone(), Term::defined(&x_inv, c).unwrap()], c).unwrap(),
        Term::piecewise(&eq, &x_inv, &one, c).unwrap(),
        Term::piecewise(&Term::defined(&x_inv, c).unwrap(), &one, &two, c).unwrap(),
        Term::piecewise(&Term::truth(true, c).unwrap(), &one, &x_inv, c).unwrap(),
        Term::derivative(&x_inv, "x", &one, c).unwrap(),
        Term::substitute(&x_inv, &[("y", x.clone())], c).unwrap(),
        Term::substitute(&x, &[("y", x_inv)], c).unwrap(),
    ];
    for item in &neg_items {
        let (size, depth, bytes, negative) = recount(item);
        let text = show(item, c);
        assert_eq!(item.size(), size, "{text}");
        assert_eq!(item.depth(), depth, "{text}");
        assert_eq!(item.storage(), Storage::new(size, bytes), "{text}");
        assert_eq!(item.has_negative_power(), negative, "{text}");
    }
    assert!(!neg_items[1].has_negative_power());
    assert!(!neg_items[9].has_negative_power());
    assert!(neg_items[0].has_negative_power());
    assert!(neg_items[10].has_negative_power());
}

#[test]
fn conditions_and_formal_calls_complete_rank_order() {
    use crate::assumptions::Property;

    let c = &mut context();
    let x = symbol("x", c);
    let y = symbol("y", c);
    let z = symbol("z", c);
    let one = integer(1, c);
    let sum_xy = Term::sum(&[x.clone(), y.clone()], c).unwrap();

    // All 8 CondShape variants and all 6 Comparison relations + 9 Predicate names in byte order.
    let mut chain = vec![
        sum_xy,
        Term::truth(false, c).unwrap(),
        Term::truth(true, c).unwrap(),
        Term::comparison(Relation::Eq, &x, &y, c).unwrap(),
        Term::comparison(Relation::Eq, &x, &z, c).unwrap(),
        Term::comparison(Relation::Eq, &y, &x, c).unwrap(),
        Term::comparison(Relation::Ne, &x, &y, c).unwrap(),
        Term::comparison(Relation::Lt, &x, &y, c).unwrap(),
        Term::comparison(Relation::Le, &x, &y, c).unwrap(),
        Term::comparison(Relation::Gt, &x, &y, c).unwrap(),
        Term::comparison(Relation::Ge, &x, &y, c).unwrap(),
    ];

    let mut prop_names: Vec<String> = Property::ALL.iter().map(ToString::to_string).collect();
    prop_names.sort();
    assert_eq!(
        prop_names,
        [
            "complex",
            "integer",
            "negative",
            "nonnegative",
            "nonpositive",
            "nonzero",
            "positive",
            "real",
            "zero",
        ]
    );
    for name in &prop_names {
        chain.push(Term::property(name, &x, c).unwrap());
    }
    chain.push(Term::property("zero", &y, c).unwrap());
    chain.push(Term::defined(&x, c).unwrap());
    chain.push(Term::defined(&y, c).unwrap());

    let c1 = Term::comparison(Relation::Eq, &x, &y, c).unwrap();
    let c2 = Term::comparison(Relation::Ne, &x, &y, c).unwrap();
    let c3 = Term::comparison(Relation::Lt, &x, &y, c).unwrap();
    chain.push(Term::not(&c1, c).unwrap());
    chain.push(Term::not(&c2, c).unwrap());

    // Lexicographic child order before length for And and Or.
    chain.push(Term::and(&[c1.clone(), c2.clone()], c).unwrap());
    chain.push(Term::and(&[c1.clone(), c2.clone(), c3.clone()], c).unwrap());
    chain.push(Term::and(&[c1.clone(), c3.clone()], c).unwrap());
    chain.push(Term::or(&[c1.clone(), c2.clone()], c).unwrap());
    chain.push(Term::or(&[c1.clone(), c2, c3.clone()], c).unwrap());
    chain.push(Term::or(&[c1.clone(), c3], c).unwrap());

    let mut index = 0;
    while index + 1 < chain.len() {
        assert_eq!(
            order(&chain[index], &chain[index + 1], c),
            Ordering::Less,
            "{} < {}",
            show(&chain[index], c),
            show(&chain[index + 1], c)
        );
        assert_eq!(
            order(&chain[index + 1], &chain[index], c),
            Ordering::Greater,
            "{} > {}",
            show(&chain[index + 1], c),
            show(&chain[index], c)
        );
        index += 1;
    }

    // CallClass::Registered < CallClass::Formal for piecewise, derivative, substitute.
    let formal_deriv = Term::derivative(&x, "x", &one, c).unwrap();
    let formal_pw = Term::piecewise(&c1, &x, &y, c).unwrap();
    let formal_sub = Term::substitute(&x, &[("x", one.clone())], c).unwrap();
    let reg_deriv = call(
        "derivative",
        CallClass::Registered,
        &[x.clone(), x.clone(), one.clone()],
        c,
    );
    let reg_pw = call("piecewise", CallClass::Registered, &[c1, x.clone(), y], c);
    let reg_sub = call("substitute", CallClass::Registered, &[x, one], c);

    let call_chain = [
        reg_deriv,
        formal_deriv,
        reg_pw,
        formal_pw,
        reg_sub,
        formal_sub,
    ];
    let mut i = 0;
    while i + 1 < call_chain.len() {
        assert_eq!(order(&call_chain[i], &call_chain[i + 1], c), Ordering::Less);
        assert_eq!(
            order(&call_chain[i + 1], &call_chain[i], c),
            Ordering::Greater
        );
        i += 1;
    }
}

#[test]
fn conditions_and_formal_calls_charge_table() {
    let mut outputs = Vec::new();
    for limits in [Limits::new(), Limits::new().with_max_work(u64::MAX)] {
        let c = &mut Context::new(limits, CancelFlag::new());
        outputs.push(condition_and_formal_charges(c));
    }
    assert_eq!(outputs[0], outputs[1]);
}

fn condition_and_formal_charges(c: &mut Context) -> Vec<u64> {
    let x = symbol("x", c);
    let y = symbol("y", c);
    let z = symbol("z", c);
    let zero = integer(0, c);
    let one = integer(1, c);
    let two = integer(2, c);
    let sum_xy = Term::sum(&[x.clone(), y.clone()], c).unwrap();
    let sym_true = symbol("true", c);
    let sum_true_x = Term::sum(&[sym_true, x.clone()], c).unwrap();

    let mut recorded = Vec::new();

    // truth, comparison, property, defined
    let w_true = work(c, |c| drop(Term::truth(true, c).unwrap()));
    assert_eq!(w_true, 1);
    recorded.push(w_true);
    let w_false = work(c, |c| drop(Term::truth(false, c).unwrap()));
    assert_eq!(w_false, 1);
    recorded.push(w_false);
    let w_cmp = work(c, |c| {
        drop(Term::comparison(Relation::Eq, &x, &y, c).unwrap())
    });
    assert_eq!(w_cmp, 3);
    recorded.push(w_cmp);
    let w_prop = work(c, |c| drop(Term::property("real", &x, c).unwrap()));
    assert_eq!(w_prop, 2);
    recorded.push(w_prop);
    let w_bad_prop = work(c, |c| assert!(Term::property("bogus", &x, c).is_err()));
    assert_eq!(w_bad_prop, 0);
    recorded.push(w_bad_prop);
    let w_def = work(c, |c| drop(Term::defined(&x, c).unwrap()));
    assert_eq!(w_def, 2);
    recorded.push(w_def);

    // not
    let t = Term::truth(true, c).unwrap();
    let f = Term::truth(false, c).unwrap();
    let cmp = Term::comparison(Relation::Eq, &x, &y, c).unwrap();
    let def_x = Term::defined(&x, c).unwrap();
    let w_not_truth = work(c, |c| drop(Term::not(&t, c).unwrap()));
    assert_eq!(w_not_truth, 2);
    recorded.push(w_not_truth);
    let not_cmp = Term::not(&cmp, c).unwrap();
    let w_not_new = work(c, |c| drop(Term::not(&cmp, c).unwrap()));
    assert_eq!(w_not_new, 3);
    recorded.push(w_not_new);
    let w_not_not = work(c, |c| drop(Term::not(&not_cmp, c).unwrap()));
    assert_eq!(w_not_not, 1);
    recorded.push(w_not_not);

    // and, or
    let w_and_empty = work(c, |c| drop(Term::and(&[], c).unwrap()));
    assert_eq!(w_and_empty, 1);
    recorded.push(w_and_empty);
    let w_or_empty = work(c, |c| drop(Term::or(&[], c).unwrap()));
    assert_eq!(w_or_empty, 1);
    recorded.push(w_or_empty);
    let w_and_single = work(c, |c| {
        drop(Term::and(std::slice::from_ref(&cmp), c).unwrap())
    });
    assert_eq!(w_and_single, 2);
    recorded.push(w_and_single);
    let w_and_absorb = work(c, |c| {
        drop(Term::and(&[f.clone(), cmp.clone()], c).unwrap())
    });
    assert_eq!(w_and_absorb, 3);
    recorded.push(w_and_absorb);
    let w_or_absorb = work(c, |c| drop(Term::or(&[t.clone(), cmp.clone()], c).unwrap()));
    assert_eq!(w_or_absorb, 3);
    recorded.push(w_or_absorb);

    let cmp_vs_def = work(c, |c| {
        assert_eq!(cmp.compare(&def_x, c).unwrap(), Ordering::Less)
    });
    let w_and_two = work(c, |c| {
        drop(Term::and(&[cmp.clone(), def_x.clone()], c).unwrap())
    });
    // 2 pops + sorted_order(2 merges + 1 cmp) + unique_in_order(2 + 1 cmp) + node_charge(2) = 2 + (2+cmp) + (2+cmp) + 3
    assert_eq!(w_and_two, 2 + (2 + cmp_vs_def) + (2 + cmp_vs_def) + 3);
    recorded.push(w_and_two);

    let and_two = Term::and(&[cmp.clone(), def_x.clone()], c).unwrap();
    let w_and_nested = work(c, |c| {
        drop(Term::and(&[and_two.clone(), not_cmp.clone()], c).unwrap())
    });
    let expected_unique = work(c, |c| {
        drop(sort::unique_sorted(&[cmp.clone(), def_x.clone(), not_cmp.clone()], c).unwrap())
    });
    assert_eq!(w_and_nested, 4 + expected_unique + 4);
    recorded.push(w_and_nested);

    // piecewise, derivative, substitute
    let w_pw_t = work(c, |c| drop(Term::piecewise(&t, &x, &y, c).unwrap()));
    assert_eq!(w_pw_t, 1);
    recorded.push(w_pw_t);
    let w_pw_f = work(c, |c| drop(Term::piecewise(&f, &x, &y, c).unwrap()));
    assert_eq!(w_pw_f, 1);
    recorded.push(w_pw_f);
    let w_pw = work(c, |c| drop(Term::piecewise(&cmp, &x, &y, c).unwrap()));
    assert_eq!(w_pw, 4);
    recorded.push(w_pw);

    let w_d0 = work(c, |c| drop(Term::derivative(&x, "x", &zero, c).unwrap()));
    assert_eq!(w_d0, 1);
    recorded.push(w_d0);
    let w_d2 = work(c, |c| drop(Term::derivative(&x, "x", &two, c).unwrap()));
    assert_eq!(w_d2, 2 + 4);
    recorded.push(w_d2);
    let neg_one = integer(-1, c);
    let w_d_bad = work(c, |c| {
        assert!(Term::derivative(&x, "1x", &one, c).is_err());
        assert!(Term::derivative(&x, "x", &neg_one, c).is_err());
    });
    assert_eq!(w_d_bad, 0);
    recorded.push(w_d_bad);

    let w_xy_cmp = work(c, |c| assert_eq!(x.compare(&y, c).unwrap(), Ordering::Less));
    let w_sub = work(c, |c| {
        drop(Term::substitute(&sum_xy, &[("y", two.clone()), ("x", one.clone())], c).unwrap())
    });
    // symbols "y"(2) + "x"(2) + sorted_order(2 + w_xy_cmp) + flatten(2 + w_xy_cmp) + node_charge(5)
    assert_eq!(w_sub, 4 + (2 + w_xy_cmp) + (2 + w_xy_cmp) + 6);
    recorded.push(w_sub);
    let w_sub_empty = work(c, |c| assert!(Term::substitute(&sum_xy, &[], c).is_err()));
    assert_eq!(w_sub_empty, 0);
    recorded.push(w_sub_empty);

    // compare on conditions
    let w_cmp_truth = work(c, |c| assert_eq!(f.compare(&t, c).unwrap(), Ordering::Less));
    assert_eq!(w_cmp_truth, 2);
    recorded.push(w_cmp_truth);
    let p_neg = Term::property("negative", &x, c).unwrap();
    let p_nonneg = Term::property("nonnegative", &x, c).unwrap();
    let w_cmp_pred = work(c, |c| {
        assert_eq!(p_neg.compare(&p_nonneg, c).unwrap(), Ordering::Less)
    });
    assert_eq!(w_cmp_pred, 2 + 8);
    recorded.push(w_cmp_pred);

    // display on conditions and formal calls (work = steps + output bytes)
    let out_before = c.output_used();
    let w_disp_truth = work(c, |c| assert_eq!(t.display(c).unwrap(), "true"));
    assert_eq!(c.output_used() - out_before, 4);
    assert_eq!(w_disp_truth, 1 + 4);
    recorded.push(w_disp_truth);

    let out_before = c.output_used();
    let w_disp_cmp = work(c, |c| assert_eq!(cmp.display(c).unwrap(), "x == y"));
    assert_eq!(c.output_used() - out_before, 6);
    // Term(cmp) + starts_with_truth_keyword(x) + Term(x) + Token(Eq) + Term(y) = 5 steps, + 6 output bytes
    assert_eq!(w_disp_cmp, 5 + 6);
    recorded.push(w_disp_cmp);

    let cmp_true_sum = Term::comparison(Relation::Eq, &sum_true_x, &y, c).unwrap();
    let out_before = c.output_used();
    let w_disp_kw = work(c, |c| {
        assert_eq!(cmp_true_sum.display(c).unwrap(), "(true + x) == y")
    });
    assert_eq!(c.output_used() - out_before, "(true + x) == y".len() as u64);
    // Sum adds 2 steps in starts_with_truth_keyword; Term(sum_true_x, true) + Token(Close) + Monomial(0) + Token(Close_not: Term(x))
    assert!(w_disp_kw > "(true + x) == y".len() as u64);
    recorded.push(w_disp_kw);

    // has_free_symbol and free_symbols
    let w_free_num = work(c, |c| assert!(!one.has_free_symbol(c).unwrap()));
    assert_eq!(w_free_num, 1);
    recorded.push(w_free_num);

    let w_free_sym = work(c, |c| assert!(x.has_free_symbol(c).unwrap()));
    assert_eq!(w_free_sym, 1);
    recorded.push(w_free_sym);

    let w_syms_sym = work(c, |c| assert_eq!(x.free_symbols(c).unwrap(), vec!["x"]));
    assert_eq!(w_syms_sym, 2);
    recorded.push(w_syms_sym);

    let deriv_closed = Term::derivative(&one, "x", &one, c).unwrap();
    let w_free_deriv = work(c, |c| assert!(!deriv_closed.has_free_symbol(c).unwrap()));
    assert_eq!(w_free_deriv, 3);
    recorded.push(w_free_deriv);

    let sub_closed = Term::substitute(&x, &[("x", two.clone())], c).unwrap();
    let w_free_sub = work(c, |c| assert!(!sub_closed.has_free_symbol(c).unwrap()));
    // Visit(sub) + Visit(x) + is_bound("x" vs "x": 1 + 1) + Unbind + Visit(two) = 6
    assert_eq!(w_free_sub, 6);
    recorded.push(w_free_sub);

    let sub_multi = Term::substitute(&z, &[("xx", one), ("yy", two)], c).unwrap();
    let w_free_sub_multi = work(c, |c| assert!(sub_multi.has_free_symbol(c).unwrap()));
    // Visit(sub) + Visit(z) + check "yy"(1 + 1) + check "xx"(1 + 1) = 6 (short-circuits before Unbind)
    assert_eq!(w_free_sub_multi, 6);
    recorded.push(w_free_sub_multi);

    recorded
}

#[test]
fn real_algebraic_constant_recount_invariants_and_debug() {
    use crate::coefficient::Rationals;
    use crate::polynomial::PolynomialRing;
    use crate::real_roots::RealAlgebraic;
    use crate::syntax::parse;

    let c = &mut context();
    let ring = PolynomialRing::new(Rationals, "x", c).unwrap();
    let cubic_term = parse("x^3 - 3*x + 1", c).unwrap();
    let cubic_poly = ring.expand(&cubic_term, c).unwrap();
    let alg0 = RealAlgebraic::from_root(&cubic_poly, 0, c).unwrap();
    let alg1 = RealAlgebraic::from_root(&cubic_poly, 1, c).unwrap();
    let alg2 = RealAlgebraic::from_root(&cubic_poly, 2, c).unwrap();

    let c0 = Term::from_real_algebraic(&alg0, c).unwrap();
    let c1 = Term::from_real_algebraic(&alg1, c).unwrap();
    let c2 = Term::from_real_algebraic(&alg2, c).unwrap();

    // Real algebraic constants inhabit TermKind::Constant with ConstantShape::RealAlgebraic.
    assert_eq!(c0.kind(), TermKind::Constant);
    assert_eq!(c0.as_constant(), None);
    let (coeffs, idx) = c0.as_real_algebraic().unwrap();
    assert_eq!(
        coeffs,
        &[
            Rational::from(1_i64),
            Rational::from(-3_i64),
            Rational::from(0_i64),
            Rational::from(1_i64),
        ]
    );
    assert_eq!(idx, 0);
    assert!(matches!(
        c0.0.shape,
        TermShape::Constant(ConstantShape::RealAlgebraic(_))
    ));

    // Shallow Debug output includes degree and index without recursing.
    let dbg = format!("{c1:?}");
    assert!(dbg.contains("Constant"));
    assert!(dbg.contains("degree: 3"));
    assert!(dbg.contains("index: 1"));

    // Cached measures match independent recount, and canonical invariants hold
    // across powers, reciprocals, products and sums.
    let x = symbol("x", c);
    let pi = Term::constant("pi", c).unwrap();
    let inv = c1.power(-1, c).unwrap();
    let inv_inv = inv.power(-1, c).unwrap();
    let cube = c1.power(3, c).unwrap();
    let prod = Term::product(&[c0.clone(), pi.clone(), x.clone(), c1.clone()], c).unwrap();
    let sum = Term::sum(&[c2.clone(), c0.clone(), pi, inv.clone()], c).unwrap();
    let cancel = Term::product(&[c1.clone(), inv.clone()], c).unwrap();
    assert_eq!(cancel.as_number(), Some(&Rational::from(1_i64)));

    for sample in [&c0, &c1, &c2, &inv, &inv_inv, &cube, &prod, &sum, &cancel] {
        let (size, depth, bytes, negative) = recount(sample);
        assert_eq!(sample.size(), size);
        assert_eq!(sample.depth(), depth);
        assert_eq!(sample.storage().bytes, bytes);
        assert_eq!(sample.has_negative_power(), negative);
        check_invariants(sample, c).unwrap();
    }
    assert!(!inv.has_negative_power());
    assert!(inv_inv.has_negative_power());
}

#[test]
fn complex_algebraic_constant_recount_invariants_and_debug() {
    use crate::coefficient::Rationals;
    use crate::polynomial::PolynomialRing;
    use crate::real_roots::ComplexAlgebraic;
    use crate::syntax::parse;

    let c = &mut context();
    let ring = PolynomialRing::new(Rationals, "x", c).unwrap();
    let cubic_term = parse("x^3 - 2", c).unwrap();
    let cubic_poly = ring.expand(&cubic_term, c).unwrap();
    let alg0 = ComplexAlgebraic::from_root(&cubic_poly, 0, c).unwrap();
    let alg1 = ComplexAlgebraic::from_root(&cubic_poly, 1, c).unwrap();

    let quartic_term = parse("x^4 + 1", c).unwrap();
    let quartic_poly = ring.expand(&quartic_term, c).unwrap();
    let q0 = ComplexAlgebraic::from_root(&quartic_poly, 0, c).unwrap();

    let c0 = Term::from_complex_algebraic(&alg0, c).unwrap();
    let c1 = Term::from_complex_algebraic(&alg1, c).unwrap();
    let cq0 = Term::from_complex_algebraic(&q0, c).unwrap();

    assert_eq!(c0.kind(), TermKind::Constant);
    assert_eq!(c0.as_constant(), None);
    assert_eq!(c0.as_real_algebraic(), None);
    let (coeffs, idx) = c0.as_complex_algebraic().unwrap();
    assert_eq!(
        coeffs,
        &[
            Rational::from(-2_i64),
            Rational::from(0_i64),
            Rational::from(0_i64),
            Rational::from(1_i64),
        ]
    );
    assert_eq!(idx, 0);
    assert!(matches!(
        c0.0.shape,
        TermShape::Constant(ConstantShape::ComplexAlgebraic(_))
    ));

    // Shallow Debug output includes complex flag, degree, and index.
    let dbg = format!("{c1:?}");
    assert!(dbg.contains("Constant"));
    assert!(dbg.contains("complex: true"));
    assert!(dbg.contains("degree: 3"));
    assert!(dbg.contains("index: 1"));

    // Cached measures match independent recount (5 head bytes for `croot`).
    let x = symbol("x", c);
    let pi = Term::constant("pi", c).unwrap();
    let inv = c1.power(-1, c).unwrap();
    let inv_inv = inv.power(-1, c).unwrap();
    let cube = c1.power(3, c).unwrap();
    let prod = Term::product(&[c0.clone(), pi.clone(), x, c1.clone()], c).unwrap();
    let sum = Term::sum(&[cq0.clone(), c0.clone(), pi, inv.clone()], c).unwrap();
    let cancel = Term::product(&[c1.clone(), inv.clone()], c).unwrap();
    assert_eq!(cancel.as_number(), Some(&Rational::from(1_i64)));

    for sample in [&c0, &c1, &cq0, &inv, &inv_inv, &cube, &prod, &sum, &cancel] {
        let (size, depth, bytes, negative) = recount(sample);
        assert_eq!(sample.size(), size);
        assert_eq!(sample.depth(), depth);
        assert_eq!(sample.storage().bytes, bytes);
        assert_eq!(sample.has_negative_power(), negative);
        check_invariants(sample, c).unwrap();
    }
    assert!(!inv.has_negative_power());
    assert!(inv_inv.has_negative_power());
}

// ---------------------------------------------------------------------------
// Scoped calls and their witnesses

/// `text` with the scoped calls `P`, `S` and `D` written out.
fn with_calls(text: &str) -> String {
    text.replace('D', "derivative(P, x, 1)")
        .replace('P', "piecewise(x > 0, 1, x^(-1))")
        .replace('S', "substitute(t^(-1), t = x)")
}

/// Checks that each expression has the canonical form written beside it, with
/// the calls of [`with_calls`] written out, that the form keeps the local
/// rules and that it is the same when it is read again.
fn check_forms(rows: &[(&str, &str)]) {
    use crate::syntax::parse;

    let c = &mut context();
    for (text, form) in rows {
        let term = parse(&with_calls(text), c).unwrap();
        assert_eq!(show(&term, c), with_calls(form), "{text}");
        check_invariants(&term, c).unwrap_or_else(|error| panic!("{error}: {text}"));
        let again = parse(&with_calls(form), c).unwrap();
        assert!(again.equals(&term, c).unwrap(), "{text}");
    }
}

// A witness holds a scoped call as a whole, with the name that a `substitute`
// binds inside it, and takes apart a `derivative` that is none.
#[test]
fn a_witness_keeps_a_scoped_call_and_takes_other_calls_apart() {
    check_forms(&[
        ("0*substitute(1/t, t = x)", "0*substitute(t^(-1), t = x)"),
        ("0*derivative(1/x, x, 1)", "0*x^(-1)"),
        (
            "0*derivative(piecewise(x == 0, 1, 1/x), x, 1)",
            "0*derivative(piecewise(x == 0, 1, x^(-1)), x, 1)",
        ),
    ]);
}

// Exactly three kinds of calls are scoped, and all three ways to cancel one
// leave the whole call. A negative power counts in the condition too, also
// inside a connective or a `defined`, and in a witness.
#[test]
fn the_three_kinds_of_scoped_calls_stay_whole() {
    for call in [
        "P",
        "piecewise(x^(-1) > 0, 1, 2)",
        "piecewise(is_real(x^(-1)), 1, 2)",
        "piecewise(defined(x^(-1)), 1, 2)",
        "piecewise(or(x > 0, not(x^(-1) > 1)), 1, 2)",
        "piecewise(x > 0, P, y^(-1))",
        "piecewise(x > 0, derivative(y^(-1), y, 1), 1)",
        "piecewise(x > 0, 1, 0*x^(-1))",
        "piecewise(x > 1, (pi^(-1))^(-1), x)",
        "S",
        "substitute(t^(-1), t = 2)",
        "substitute(t^(-1), t = x^(-1))",
        "substitute(P, y = 2)",
        "D",
        "derivative(D, x, 1)",
        "derivative((1 + P)^(-1), x, 1)",
        "derivative(0*P + x^2, x, 1)",
        "derivative(substitute(t, t = S), x, 1)",
    ] {
        check_forms(&[
            (&format!("0*{call}"), &format!("0*{call}")),
            (&format!("{call}^0"), &format!("{call}^0")),
            (&format!("{call} - {call}"), &format!("0*{call}")),
        ]);
    }
}

// The calls that are not scoped, and the open poles that a walk into them
// finds: a negative power of a constant is none, the bound values of a
// `substitute` are always evaluated, and a registered function, a `piecewise`
// without a negative power and a `derivative` without a scoped call leave
// nothing of their own domain.
#[test]
fn a_call_that_is_not_scoped_leaves_only_its_open_poles() {
    check_forms(&[
        ("0*piecewise(x > 0, 1, 2)", "0"),
        ("piecewise(x > 0, 1, 2)^0", "1"),
        ("0*piecewise(x > 0, 1, 1/pi)", "0"),
        ("0*substitute(t + 1/pi, t = x)", "0"),
        ("0*substitute(t, t = 1/x)", "0*x^(-1)"),
        ("0*substitute(t, t = P)", "0*P"),
        ("0*substitute(t, t = S)", "0*S"),
        (
            "0*substitute(derivative(piecewise(s > 0, 1, 2), s, 1), s = 1/x)",
            "0*x^(-1)",
        ),
        ("0*derivative(log(x), x, 1)", "0"),
        ("0*derivative(piecewise(x > 0, 1, 2), x, 1)", "0"),
        (
            "0*derivative(1/(1 + piecewise(x > 0, y, 1)), x, 1)",
            "0*(1 + piecewise(x > 0, y, 1))^(-1)",
        ),
        ("0*log(x)", "0"),
        ("log(x)^0", "1"),
        ("0*log(1/x)", "0*x^(-1)"),
        ("0*log(P)", "0*P"),
        ("0*sqrt(P)", "0*P"),
        ("sqrt(P)^0", "P^0"),
    ]);
}

// The factors of a zero product and of the core of a zero monomial stand in
// the order of their bases, so a reciprocal of a symbol comes before a call and
// that of a reciprocal after it. Ones stand in the order of what they are a
// power of, and a call comes before every reciprocal. Only maximal open poles
// have a factor: `P` lies inside `P^(-1)`.
#[test]
fn the_factors_of_a_witness_have_the_order_of_a_product() {
    check_forms(&[
        ("0*P/x", "0*x^(-1)*P"),
        ("0*S*D*P/x", "0*x^(-1)*D*P*S"),
        ("0*P*(1/x)^(-1)", "0*P*(x^(-1))^(-1)"),
        ("0*P/(2*x + 2)", "0*P*(1 + x)^(-1)"),
        ("P/x - P/x", "0*x^(-1)*P"),
        ("P + S + 1/x - P - S - 1/x", "0*x^(-1)*P*S"),
        ("1 + P/x - P/x", "1 + 0*x^(-1)*P"),
        ("P^0*(1/x)^0", "P^0*(x^(-1))^0"),
        ("(P/x)^0", "P^0*(x^(-1))^0"),
        ("(P*S/x)^0*x*y", "x*y*P^0*S^0*(x^(-1))^0"),
        ("0*P^(-1)", "0*P^(-1)"),
        ("0*P*P^(-1)", "0*P^(-1)"),
        ("(P*P^(-1))^0", "(P^(-1))^0"),
        ("0/(1 + P) + 0*P", "0*(1 + P)^(-1)"),
        ("0*sqrt(P)^(-1)", "0*sqrt(P)^(-1)"),
    ]);
}

// A one of a call goes beside any other factor that has the call as an open
// pole, whatever its exponent, and every power of a one is the one itself. The
// pole inside a scoped call is not open, so neither covers the other.
#[test]
fn a_one_stays_only_where_no_factor_has_its_pole() {
    check_forms(&[
        ("P*P^0", "P"),
        ("P^2*P^0", "P^2"),
        ("P^(-1)*P^0", "P^(-1)"),
        ("P^0*(1 + P)^(-1)", "(1 + P)^(-1)"),
        ("P^0*(1/(1 + P))^0", "((1 + P)^(-1))^0"),
        ("(P^2)^0", "P^0"),
        ("(P^(-1))^0", "(P^(-1))^0"),
        ("(P^0)^3", "P^0"),
        ("(P^0)^(-2)", "P^0"),
        ("sqrt(P^0)^2", "P^0"),
        ("(P - P)^0", "P^0"),
        ("0*P^0", "0*P"),
        ("(1/x)^0*P", "P*(x^(-1))^0"),
        ("P^0/x", "x^(-1)*P^0"),
        ("P^0*(1/x)^0/x", "x^(-1)*P^0"),
        ("(P*S/x)^0*S", "P^0*S*(x^(-1))^0"),
    ]);
}

// The zero monomial of a sum keeps the open poles of the cancelled monomials
// that no other monomial has, and a scoped call covers only itself, not the
// poles or the calls inside it. The same pole beside a cancelled `derivative`
// or `substitute` that binds its name stays as well.
#[test]
fn a_sum_keeps_the_poles_that_no_other_monomial_has() {
    check_forms(&[
        ("1 + P - P", "1 + 0*P"),
        ("1 + P - P + P", "1 + P"),
        ("1 + P - P - 1", "0*P"),
        ("P + 1/x - P", "0*P + x^(-1)"),
        ("P/x - P/x + 1/x", "0*P + x^(-1)"),
        ("P/x - P/x + 2*P", "2*P + 0*x^(-1)"),
        ("P*S - P*S + P + 1/x", "P + 0*S + x^(-1)"),
        ("P + S + 1/x - P - S", "x^(-1) + 0*P*S"),
        ("P^0 - P^0 + P", "P"),
        ("0*D + 1/D", "D^(-1)"),
        ("0*P + 1/(1 + P)", "(1 + P)^(-1)"),
        (
            "0*P + piecewise(x > 5, P, 3)",
            "0*P + piecewise(x > 5, P, 3)",
        ),
        (
            "0/x + piecewise(x > 5, 1/x, 3)",
            "piecewise(x > 5, x^(-1), 3) + 0*x^(-1)",
        ),
        ("0/x + S", "S + 0*x^(-1)"),
        ("0/x + derivative(1/x, x, 1)", "derivative(x^(-1), x, 1)"),
        (
            "0*derivative(substitute(1/x, x = y), y, 1) + 1/x",
            "0*derivative(substitute(x^(-1), x = y), y, 1) + x^(-1)",
        ),
    ]);
}

// Every node tells whether it holds a scoped `piecewise` or `substitute`,
// whatever stands above it: each parent is written around a scoped call, a
// call that is none, and a negative power, which makes some parents scoped
// themselves.
#[test]
fn every_parent_passes_on_that_it_holds_a_scoped_call() {
    use crate::syntax::{parse, parse_condition};

    /// The parents of `U`, and whether each is scoped around a negative power.
    const PARENTS: [(&str, bool); 21] = [
        ("U", false),
        ("U + y", false),
        ("2*U", false),
        ("U*y", false),
        ("U^2", false),
        ("U^(-1)", false),
        ("sin(U)", false),
        ("rootn(U, y)", false),
        ("piecewise(y > 0, 1, U)", true),
        ("piecewise(U > 0, 1, 2)", true),
        ("derivative(U, y, 1)", false),
        ("substitute(U, y = 2)", true),
        ("substitute(y, y = U)", false),
        ("U == 1", false),
        ("1 < U", false),
        ("is_real(U)", false),
        ("defined(U)", false),
        ("not(U > 0)", false),
        ("and(U > 0, y > 0)", false),
        ("or(y > 0, U > 0)", false),
        ("defined(piecewise(U > 0, 1, 2))", true),
    ];
    const CONDITIONS: usize = 13;
    let c = &mut context();
    for (index, (parent, around_negative)) in PARENTS.into_iter().enumerate() {
        for (inner, expected) in [
            ("P", true),
            ("S", true),
            ("D", true),
            ("substitute(t, t = P)", true),
            ("piecewise(x > 0, 1, 2)", false),
            ("piecewise(x > 0, 1, pi^(-1))", false),
            ("derivative(x^2, x, 1)", false),
            ("x^(-1)", around_negative),
            ("substitute(t, t = x^(-1))", around_negative),
        ] {
            let text = with_calls(&parent.replace('U', inner));
            let term = if index < CONDITIONS {
                parse(&text, c)
            } else {
                parse_condition(&text, c)
            };
            let term = term.unwrap();
            assert_eq!(term.0.scoped, expected, "{text}");
            let mut stack = vec![term];
            while let Some(node) = stack.pop() {
                assert_eq!(node.0.scoped, holds_scoped(&node), "{text}");
                assert_eq!(formal::is_scoped_call(&node), is_scoped(&node), "{text}");
                stack.extend(node.children().iter().cloned());
            }
        }
    }
}
