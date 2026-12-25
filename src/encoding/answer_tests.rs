//! Unit tests of the encodings of the results of the algebra, the lists of
//! roots, the real sets and the relations: the examples of the component
//! contract, the rejected inputs, and the values and the fields at the edge of
//! what each kind admits. The tests for each kind in
//! [`term_tests`](super::term_tests) and those of the limits in
//! [`term_boundary_tests`](super::term_boundary_tests) cover these kinds too.

use super::algebra::{FactorizationFields, FractionFields, QuotientFields, SquarefreeFields};
use super::answers::read_fields;
use super::multivariate::{DivisionFields, FlatFactorFields, FlatPolynomialFields, RingFields};
use super::payload::started;
use super::root_lists::{ComplexRootFields, CountFields, RealRootFields};
use super::sets::{SetFields, read_relation};
use super::term_tests::{check_round_trip, hex, ordered, real_root, value_of};
use super::tests::{
    assert_rejected, assert_same, context_with, decoded, default_context, encoded, exceeded_field,
    fault,
};
use super::*;
use crate::algebra::{
    FACTOR_MAX_PRIMES, Factorization, MultivariateDivision, MultivariateFactorization,
    PartialFractions, RationalFunction, factor_multivariate, factor_univariate,
    multivariate_divide, partial_fractions, yun_squarefree,
};
use crate::coefficient::Rationals;
use crate::command::MultivariatePolynomialAnswer;
use crate::context::Storage;
use crate::multivariate::{MonomialOrder, MultivariatePolynomial, MultivariateRing};
use crate::polynomial::{Polynomial, PolynomialRing};
use crate::real_roots::{
    RealAlgebraic, count_real_roots, isolate_complex_roots, isolate_real_roots,
};
use crate::real_sets::{Endpoint, RealSet, solve_condition};
use crate::term::Relation;
use crate::test_support::Sequence;
use crate::{Limits, Settled, parse};

// ---------------------------------------------------------------------------
// Values

fn line() -> PolynomialRing<Rationals> {
    PolynomialRing::new(Rationals, "x", &mut default_context()).unwrap()
}

/// The polynomial in `x` that `source` spells.
fn expand(source: &str) -> Polynomial<Rationals> {
    let context = &mut default_context();
    let term = parse(source, context).unwrap();
    line().expand(&term, context).unwrap()
}

/// The sum or the product of the polynomials that `sources` spell, the last one
/// first when `reversed` says so.
fn combined(sources: &[&str], as_product: bool, reversed: bool) -> Polynomial<Rationals> {
    let (ring, context) = (line(), &mut default_context());
    let mut parts: Vec<Polynomial<Rationals>> = sources.iter().map(|part| expand(part)).collect();
    if reversed {
        parts.reverse();
    }
    let mut result = parts.remove(0);
    for part in parts {
        result = match as_product {
            true => ring.multiply(&result, &part, context).unwrap(),
            false => ring.add(&result, &part, context).unwrap(),
        };
    }
    result
}

fn complex_roots_of(polynomial: &Polynomial<Rationals>) -> Value {
    let roots = isolate_complex_roots(&line(), polynomial, &mut default_context());
    value_of("complex-roots", roots.unwrap())
}

pub(super) fn complex_roots(source: &str) -> Value {
    complex_roots_of(&expand(source))
}

fn settled<T>(result: Result<Settled<T>>) -> T {
    let Settled::Value(value) = result.unwrap() else {
        panic!("the search gave up");
    };
    value
}

fn factorization_of(polynomial: &Polynomial<Rationals>) -> Value {
    let factors = factor_univariate(&line(), polynomial, &mut default_context());
    value_of("factorization", settled(factors))
}

fn factorization(source: &str) -> Value {
    factorization_of(&expand(source))
}

/// The ring $\mathbb{Q}[x, y]$ under `order`.
fn plane(order: MonomialOrder) -> MultivariateRing<Rationals> {
    let context = &mut default_context();
    MultivariateRing::new(Rationals, &["x", "y"], order, context).unwrap()
}

/// The polynomial in `x` and `y` under the lexicographic order that `source`
/// spells.
fn flat(source: &str) -> MultivariatePolynomial<Rationals> {
    let context = &mut default_context();
    let term = parse(source, context).unwrap();
    plane(MonomialOrder::Lex).expand(&term, context).unwrap()
}

fn flat_factorization_of(polynomial: &MultivariatePolynomial<Rationals>) -> Value {
    let ring = plane(MonomialOrder::Lex);
    let factors = factor_multivariate(&ring, polynomial, &mut default_context());
    value_of("multivariate-factorization", factors.unwrap())
}

pub(super) fn flat_factorization(source: &str) -> Value {
    flat_factorization_of(&flat(source))
}

fn squarefree_of(polynomial: &Polynomial<Rationals>) -> Value {
    let factors = yun_squarefree(&line(), polynomial, &mut default_context());
    value_of("squarefree", factors.unwrap())
}

/// The quotient of the polynomials that the first two sources spell, under the
/// conditions of the others.
fn quotient_of(
    numerator: &Polynomial<Rationals>,
    denominator: &Polynomial<Rationals>,
    conditions: &[&str],
) -> RationalFunction {
    let conditions: Vec<Polynomial<Rationals>> = conditions.iter().map(|c| expand(c)).collect();
    let context = &mut default_context();
    RationalFunction::from_polynomials(&line(), numerator, denominator, &conditions, context)
        .unwrap()
}

/// The derivative of the function that `source` spells.
fn derivative_of(source: &str) -> RationalFunction {
    let context = &mut default_context();
    let term = parse(source, context).unwrap();
    let function = RationalFunction::from_term(&line(), &term, context).unwrap();
    function.derivative(context).unwrap()
}

fn fractions_of(quotient: &RationalFunction) -> Value {
    let fractions: PartialFractions = settled(partial_fractions(quotient, &mut default_context()));
    value_of("partial-fractions", fractions)
}

/// The polynomial with these terms, given as exponents and coefficients, in the
/// ring of [`plane`], the last one first when `reversed` says so.
pub(super) fn flat_answer(
    order: MonomialOrder,
    terms: &[([u32; 2], i64)],
    reversed: bool,
) -> Value {
    let (ring, context) = (plane(order), &mut default_context());
    let mut terms: Vec<(&[u32], Rational)> = terms
        .iter()
        .map(|(powers, coefficient)| (&powers[..], Rational::from(*coefficient)))
        .collect();
    if reversed {
        terms.reverse();
    }
    let polynomial = ring.from_terms(&terms, context).unwrap();
    let answer = MultivariatePolynomialAnswer::new(ring, polynomial);
    value_of("multivariate-polynomial", answer)
}

fn division(dividend: &MultivariatePolynomial<Rationals>, divisors: &[&str]) -> Value {
    let divisors: Vec<_> = divisors.iter().map(|source| flat(source)).collect();
    let (ring, context) = (plane(MonomialOrder::Lex), &mut default_context());
    let division: MultivariateDivision =
        multivariate_divide(&ring, dividend, &divisors, context).unwrap();
    value_of("multivariate-division", division)
}

pub(super) fn real_roots(source: &str) -> Value {
    let roots = isolate_real_roots(&line(), &expand(source), &mut default_context());
    value_of("roots", roots.unwrap())
}

/// An endpoint at the rational that `source` spells and whether the interval
/// holds it.
fn at(source: &str, is_closed: bool) -> (Endpoint, bool) {
    let context = &mut default_context();
    let term = parse(source, context).unwrap();
    let number = RealAlgebraic::from_rational(term.as_number().unwrap(), context);
    (Endpoint::Finite(number.unwrap()), is_closed)
}

fn interval(lower: (Endpoint, bool), upper: (Endpoint, bool)) -> RealSet {
    let context = &mut default_context();
    RealSet::interval(lower.0, upper.0, lower.1, upper.1, context).unwrap()
}

fn union(first: &RealSet, second: &RealSet) -> RealSet {
    first.union(second, &mut default_context()).unwrap()
}

const ABOVE_ALL: (Endpoint, bool) = (Endpoint::PositiveInfinity, false);

/// The solution in `x` of the disjunction of these comparisons with 0.
pub(super) fn solved(comparisons: &[(&str, Relation)], reversed: bool) -> Value {
    let context = &mut default_context();
    let zero = parse("0", context).unwrap();
    let operands: Vec<Term> = comparisons
        .iter()
        .map(|(left, relation)| {
            let context = &mut default_context();
            let left = parse(left, context).unwrap();
            Term::comparison(*relation, &left, &zero, context).unwrap()
        })
        .collect();
    let condition = Term::or(&ordered(&operands, reversed), context).unwrap();
    value_of(
        "relation",
        solve_condition(&condition, "x", context).unwrap(),
    )
}

/// A value of the kind `name` that is built in one of two orders. The value is
/// the same for both.
pub(super) fn built(name: &str, reversed: bool) -> Value {
    match name {
        "complex-roots" => complex_roots_of(&combined(
            &["x^4", "-2*x^3", "2*x^2", "-2*x", "1"],
            false,
            reversed,
        )),
        "factorization" => {
            let factors = ["3", "x - 1", "x - 1", "x^2 + 1"];
            factorization_of(&combined(&factors, true, reversed))
        }
        "multivariate-factorization" => {
            let (ring, context) = (plane(MonomialOrder::Lex), &mut default_context());
            let (left, right) = (flat("2*x*(x + y)"), flat("x + y"));
            let product = match reversed {
                false => ring.multiply(&left, &right, context),
                true => ring.multiply(&right, &left, context),
            };
            flat_factorization_of(&product.unwrap())
        }
        "squarefree" => {
            let factors = ["3/2", "x^2 + x", "x - 1", "x - 1"];
            squarefree_of(&combined(&factors, true, reversed))
        }
        "partial-fractions" => {
            let denominator = combined(&["x - 1", "x - 1", "x^2 + 1"], true, reversed);
            fractions_of(&quotient_of(&expand("x^5 + 2"), &denominator, &[]))
        }
        "rational-function" => {
            // The second one has both parts multiplied by the constant 3.
            let (numerator, denominator) = match reversed {
                false => (expand("x^2 + 1"), expand("2*x^2 - 2")),
                true => (expand("3*x^2 + 3"), expand("6*x^2 - 6")),
            };
            value_of(name, quotient_of(&numerator, &denominator, &["x"]))
        }
        "multivariate-polynomial" => {
            let terms = [([1, 2], 1), ([0, 3], -4), ([2, 0], 5), ([0, 0], 2)];
            flat_answer(MonomialOrder::GradedLex, &terms, reversed)
        }
        "multivariate-division" => {
            let (ring, context) = (plane(MonomialOrder::Lex), &mut default_context());
            let (left, right) = (flat("x^2*y + x*y^2"), flat("y^2 + 1"));
            let dividend = match reversed {
                false => ring.add(&left, &right, context),
                true => ring.add(&right, &left, context),
            };
            division(&dividend.unwrap(), &["x*y - 1", "y^2 - 1"])
        }
        "roots" => {
            let polynomial = combined(&["x^4", "-2*x^3", "-x^2", "4*x", "-2"], false, reversed);
            let roots = isolate_real_roots(&line(), &polynomial, &mut default_context());
            value_of(name, roots.unwrap())
        }
        "real-set" => {
            let first = interval(at("0", true), at("1", false));
            let root = Endpoint::Finite(real_root(&[(3, 1), (0, -20)], 0));
            let second = interval((root, false), ABOVE_ALL);
            let set = match reversed {
                false => union(&first, &second),
                true => union(&second, &first),
            };
            value_of(name, set)
        }
        "relation" => {
            let comparisons = [("x - 1", Relation::Gt), ("sin(x)", Relation::Gt)];
            solved(&comparisons, reversed)
        }
        "root-count" => {
            let (polynomial, context) = (expand("(x - 1)^2*(x^2 - 2)"), &mut default_context());
            let count = match reversed {
                false => count_real_roots(&polynomial, None, None, context),
                true => isolate_real_roots(&line(), &polynomial, context).map(|r| r.count()),
            };
            value_of(name, count.unwrap())
        }
        "multivariate-ring" => value_of(name, plane(MonomialOrder::block(1))),
        _ => panic!("no value of the kind {name}"),
    }
}

/// Values without the parts that the values of [`built`] have: lists and sets
/// without an entry, and polynomials that are 0 or constant.
pub(super) fn edges() -> Vec<Value> {
    vec![
        complex_roots("3"),
        factorization("0"),
        factorization("3"),
        flat_factorization("0"),
        flat_factorization("3"),
        squarefree_of(&expand("0")),
        squarefree_of(&expand("3")),
        fractions_of(&quotient_of(&expand("0"), &expand("1"), &[])),
        fractions_of(&quotient_of(&expand("3"), &expand("1"), &[])),
        value_of(
            "rational-function",
            quotient_of(&expand("0"), &expand("1"), &[]),
        ),
        value_of(
            "rational-function",
            quotient_of(&expand("3"), &expand("1"), &["x"]),
        ),
        flat_answer(MonomialOrder::Lex, &[], false),
        flat_answer(MonomialOrder::Lex, &[([0, 0], 3)], false),
        division(&flat("0"), &[]),
        division(&flat("3"), &["x"]),
        real_roots("3"),
        value_of("real-set", RealSet::empty(&mut default_context()).unwrap()),
        solved(&[("x^2", Relation::Lt)], false),
    ]
}

/// A random value of the kind `name`.
pub(super) fn random_value(name: &str, random: &mut Sequence) -> Value {
    let [a, b, c] = std::array::from_fn(|_| random.next_in(-5, 5));
    let positive = b.abs() + 1;
    match name {
        "complex-roots" => complex_roots(&format!("(x - {positive})*(x^2 + ({a})*x + 15 + ({c}))")),
        "factorization" => factorization(&format!("{positive}*(x + ({a}))^2*(x^2 + ({c}))")),
        "multivariate-factorization" => {
            flat_factorization(&format!("({a})*x*(x + ({c})*y + {positive})"))
        }
        "squarefree" => squarefree_of(&expand(&format!("({c})*(x + ({a}))*(x^2 + {positive})^2"))),
        "partial-fractions" => {
            let numerator = expand(&format!("({c})*x^3 + ({a})"));
            let denominator = expand(&format!("(x - {positive})^2*(x^2 + 1)"));
            fractions_of(&quotient_of(&numerator, &denominator, &["x + 7"]))
        }
        "rational-function" => {
            let numerator = expand(&format!("({c})*x + ({a})"));
            let denominator = expand(&format!("x^2 - {positive}"));
            value_of(name, quotient_of(&numerator, &denominator, &["x + 7"]))
        }
        "multivariate-polynomial" => {
            let order = *random.pick(&[
                MonomialOrder::Lex,
                MonomialOrder::GradedLex,
                MonomialOrder::GradedReverseLex,
                MonomialOrder::block(1),
            ]);
            let terms = [([1, 2], a), ([0, 3], b), ([2, positive as u32], c)];
            flat_answer(order, &terms, false)
        }
        "multivariate-division" => {
            let dividend = flat(&format!("({a})*x^2*y + ({b})*x*y^2 + ({c})"));
            let divisor = format!("x*y - {positive}");
            division(&dividend, &[divisor.as_str(), "y^2 - 1"])
        }
        "roots" => real_roots(&format!("(x - ({a}))^2*(x^2 - {positive})")),
        "real-set" => {
            let first = interval(
                at(&format!("({a})/2"), b > 0),
                at(&format!("{a} + {positive} + 4"), c > 0),
            );
            let root = Endpoint::Finite(real_root(&[(3, 1), (1, 1), (0, c)], 0));
            value_of(name, union(&first, &interval((root, b > 0), ABOVE_ALL)))
        }
        "relation" => {
            let first = format!("(x - ({a}))*(x - {positive} - 5)");
            let second = format!("sin(x) + ({c})");
            solved(&[(&first, Relation::Lt), (&second, Relation::Gt)], false)
        }
        "root-count" => {
            let polynomial = expand(&format!("(x - ({a}))^{positive}*(x^2 + ({c}))"));
            let count = count_real_roots(&polynomial, None, None, &mut default_context());
            value_of(name, count.unwrap())
        }
        "multivariate-ring" => {
            let names = &["x", "y_1", "alpha", "b", "K9"][..positive as usize - 1];
            let order = match random.next_in(0, 1) {
                0 => MonomialOrder::GradedReverseLex,
                _ => MonomialOrder::block(random.index(names.len() + 1)),
            };
            let ring = MultivariateRing::new(Rationals, names, order, &mut default_context());
            value_of(name, ring.unwrap())
        }
        _ => panic!("no value of the kind {name}"),
    }
}

// ---------------------------------------------------------------------------
// Bytes

/// The digits of `value` to the base 255 from the lowest one, and the end byte.
fn uint(mut value: u64) -> Vec<u8> {
    let mut bytes = Vec::new();
    while value > 0 {
        bytes.push((value % 255) as u8);
        value /= 255;
    }
    bytes.push(0xFF);
    bytes
}

/// An integer as a fraction over 1.
fn whole(value: i64) -> Vec<u8> {
    let sign = u8::from(value < 0);
    [&[sign][..], &uint(value.unsigned_abs()), &uint(1)].concat()
}

fn name(text: &str) -> Vec<u8> {
    [&uint(text.len() as u64)[..], text.as_bytes()].concat()
}

/// The root `index` of the monic polynomial of the degree `degree` with these
/// lower terms.
fn number(degree: u64, lower: &[(u64, i64)], index: u64) -> Vec<u8> {
    let mut bytes = [uint(degree), uint(lower.len() as u64)].concat();
    for (degree, coefficient) in lower {
        bytes.extend(uint(*degree));
        bytes.extend(whole(*coefficient));
    }
    bytes.extend(uint(index));
    bytes
}

/// The version, `head`, and the length of `fields` and the fields.
fn message(head: &[u8], fields: &[Vec<u8>]) -> Vec<u8> {
    let payload = fields.concat();
    [&[0x01], head, &uint(payload.len() as u64), &payload].concat()
}

/// A list of complex roots in `x` of these multiplicities and numbers.
fn complex_list(entries: &[(u64, Vec<u8>)]) -> Vec<u8> {
    let mut fields = vec![name("x"), uint(entries.len() as u64)];
    for (multiplicity, number) in entries {
        fields.extend([uint(*multiplicity), number.clone()]);
    }
    message(&[0x12], &fields)
}

/// The degrees of the terms of a polynomial, each with its coefficient.
type Pairs<'a> = &'a [(u64, i64)];

/// A polynomial with these terms.
fn terms(pairs: Pairs<'_>) -> Vec<u8> {
    let mut bytes = uint(pairs.len() as u64);
    for (degree, coefficient) in pairs {
        bytes.extend(uint(*degree));
        bytes.extend(whole(*coefficient));
    }
    bytes
}

/// The factors with these multiplicities and pairs of a polynomial in `x`, in a
/// payload of the kind `tag`.
fn factor_list(tag: u8, leading: i64, factors: &[(u64, &[(u64, i64)])]) -> Vec<u8> {
    let mut fields = vec![name("x"), whole(leading), uint(factors.len() as u64)];
    for (multiplicity, pairs) in factors {
        fields.extend([uint(*multiplicity), terms(pairs)]);
    }
    message(&[tag], &fields)
}

/// The ring of these variables under the lexicographic order.
fn lex(names: &[&str]) -> Vec<u8> {
    let mut bytes = uint(names.len() as u64);
    for text in names {
        bytes.extend(name(text));
    }
    bytes.push(0x00);
    bytes
}

/// The pairs of the index of a variable and its exponent, and the coefficient of
/// a term.
type FlatTerm<'a> = (&'a [(u64, u64)], i64);

/// A polynomial in several variables with these terms.
fn flat_terms(terms: &[FlatTerm<'_>]) -> Vec<u8> {
    let mut bytes = uint(terms.len() as u64);
    for (pairs, coefficient) in terms {
        bytes.extend(uint(pairs.len() as u64));
        for (index, exponent) in *pairs {
            bytes.extend([uint(*index), uint(*exponent)].concat());
        }
        bytes.extend(whole(*coefficient));
    }
    bytes
}

/// The factors with these multiplicities and terms of a polynomial in `x` and
/// `y`.
fn flat_factor_list(leading: i64, factors: &[(u64, &[FlatTerm<'_>])]) -> Vec<u8> {
    let count = uint(factors.len() as u64);
    let mut fields = vec![lex(&["x", "y"]), whole(leading), count];
    for (multiplicity, terms) in factors {
        fields.extend([uint(*multiplicity), flat_terms(terms)]);
    }
    message(&[0x0E], &fields)
}

/// Reads the fields of `bytes`, the encoding of one of the kinds of this module,
/// and does not validate them again.
fn read_only(bytes: &[u8], context: &mut Context) -> Result<()> {
    let mut reader = Reader::new(&bytes[2..]);
    if bytes[1] == 0x14 {
        reader.byte()?;
    }
    let length = reader.size(LimitField::InputBytes, context)?;
    let payload = reader.take(length)?;
    match bytes[1] {
        0x03 => read_fields::<SquarefreeFields>(payload, context).map(drop),
        0x04 => read_fields::<RealRootFields>(payload, context).map(drop),
        0x05 => read_fields::<CountFields>(payload, context).map(drop),
        0x07 => read_fields::<FactorizationFields>(payload, context).map(drop),
        0x08 => read_fields::<FractionFields>(payload, context).map(drop),
        0x09 => read_fields::<QuotientFields>(payload, context).map(drop),
        0x0B => read_fields::<RingFields>(payload, context).map(drop),
        0x0C => read_fields::<FlatPolynomialFields>(payload, context).map(drop),
        0x0D => read_fields::<DivisionFields>(payload, context).map(drop),
        0x0E => read_fields::<FlatFactorFields>(payload, context).map(drop),
        0x12 => read_fields::<ComplexRootFields>(payload, context).map(drop),
        0x13 => read_fields::<SetFields>(payload, context).map(drop),
        0x14 => {
            let mut state = started(payload, Storage::ZERO, context)?;
            read_relation(&mut state, context).map(drop)
        }
        tag => panic!("the tag {tag:02X} is of another module"),
    }
}

/// Checks that no value has the fields of any input, although each can be read.
fn assert_rejected_last(inputs: &[(&str, Vec<u8>)]) {
    for (reason, bytes) in inputs {
        let read = read_only(bytes, &mut default_context());
        assert!(read.is_ok(), "{reason}: {read:?}");
        let result = decode_value(bytes, &mut default_context());
        assert_eq!(fault(result), FaultKind::InvalidEncoding, "{reason}");
    }
}

/// Checks that every input has a field that is rejected where it is read.
fn assert_rejected_while_reading(inputs: &[(&str, Vec<u8>)]) {
    for (reason, bytes) in inputs {
        let read = read_only(bytes, &mut default_context());
        assert_eq!(fault(read), FaultKind::InvalidEncoding, "{reason}");
        assert_rejected(bytes, FaultKind::InvalidEncoding);
    }
}

/// Checks that `bytes` encode a value and are its encoding.
fn assert_accepted(bytes: &[u8]) -> Value {
    let value = decoded(bytes);
    assert_eq!(encoded(&value), bytes);
    check_round_trip(&value);
    value
}

// ---------------------------------------------------------------------------
// The examples of the contract

/// A value, its encoding, and its cost in nodes and bytes where it does not
/// depend on isolating data.
type Example = (Value, &'static str, Option<(u64, u64)>);

fn examples() -> Vec<Example> {
    vec![
        (
            squarefree_of(&expand("2*(x + 1)*x^2")),
            "01 03 26 FF 01 FF 78 00 02 FF 01 FF 02 FF 01 FF 02 FF FF 00 01 FF 01 FF 01 FF 00 01 \
             FF 01 FF 02 FF 01 FF 01 FF 00 01 FF 01 FF",
            Some((11, 46)),
        ),
        (
            real_roots("x^2*(x^2 - 2)"),
            "01 04 45 FF 01 FF 78 03 FF 01 FF 01 02 FF 01 FF 01 01 FF 01 FF 02 FF FF 01 02 FF 01 \
             FF 02 FF 00 01 FF 01 FF 02 FF 00 FF 01 FF 00 FF 01 FF 01 FF 00 01 FF 01 FF 00 02 FF \
             01 FF 02 FF FF 01 02 FF 01 FF 02 FF 00 01 FF 01 FF",
            Some((24, 105)),
        ),
        (
            {
                let count =
                    count_real_roots(&expand("x^2*(x - 1)"), None, None, &mut default_context());
                value_of("root-count", count.unwrap())
            },
            "01 05 04 FF 02 FF 03 FF",
            Some((1, 12)),
        ),
        (
            factorization("3*(x - 1)^2*(x + 1)"),
            "01 07 2C FF 01 FF 78 00 03 FF 01 FF 02 FF 02 FF 02 FF FF 01 01 FF 01 FF 01 FF 00 01 \
             FF 01 FF 01 FF 02 FF FF 00 01 FF 01 FF 01 FF 00 01 FF 01 FF",
            Some((13, 55)),
        ),
        (
            fractions_of(&derivative_of("x^2/2 - 1/(x - 1)")),
            "01 08 38 FF 01 FF 78 01 FF 01 FF 00 01 FF 01 FF 01 FF 02 FF 01 FF FF 00 01 FF 01 FF \
             02 FF FF 01 01 FF 01 FF 01 FF 00 01 FF 01 FF 01 FF 02 FF FF 01 01 FF 01 FF 01 FF 00 \
             01 FF 01 FF",
            Some((15, 60)),
        ),
        (
            value_of(
                "rational-function",
                quotient_of(&expand("x^2 - 1"), &expand("x - 1"), &[]),
            ),
            "01 09 2B FF 01 FF 78 02 FF FF 00 01 FF 01 FF 01 FF 00 01 FF 01 FF 01 FF FF 00 01 FF \
             01 FF 01 FF 02 FF FF 01 01 FF 01 FF 01 FF 00 01 FF 01 FF",
            Some((11, 44)),
        ),
        (
            value_of(
                "rational-function",
                quotient_of(&expand("0"), &expand("1"), &[]),
            ),
            "01 09 0D FF 01 FF 78 FF 01 FF FF 00 01 FF 01 FF FF",
            Some((2, 10)),
        ),
        (
            value_of("multivariate-ring", plane(MonomialOrder::block(1))),
            "01 0B 0B FF 02 FF 01 FF 78 01 FF 79 03 01 FF",
            Some((3, 3)),
        ),
        (
            {
                let context = &mut default_context();
                let ring = MultivariateRing::new(Rationals, &[], MonomialOrder::Lex, context);
                value_of("multivariate-ring", ring.unwrap())
            },
            "01 0B 02 FF FF 00",
            Some((1, 1)),
        ),
        (
            {
                let terms = [([1, 2], 1), ([0, 0], 2)];
                flat_answer(MonomialOrder::GradedReverseLex, &terms, false)
            },
            "01 0C 1F FF 02 FF 01 FF 78 01 FF 79 02 02 FF FF 00 02 FF 01 FF 02 FF FF 01 FF 01 FF \
             02 FF 00 01 FF 01 FF",
            Some((11, 37)),
        ),
        (
            division(&flat("x*y + 1"), &["x"]),
            "01 0D 20 FF 02 FF 01 FF 78 01 FF 79 00 01 FF 01 FF 01 FF 01 FF 01 FF 00 01 FF 01 FF \
             01 FF FF 00 01 FF 01 FF",
            Some((6, 19)),
        ),
        (
            flat_factorization("2*x^2*(x + y)"),
            "01 0E 37 FF 02 FF 01 FF 78 01 FF 79 00 00 02 FF 01 FF 02 FF 02 FF 01 FF 01 FF FF 01 \
             FF 00 01 FF 01 FF 01 FF 02 FF 01 FF 01 FF 01 FF 00 01 FF 01 FF 01 FF FF 01 FF 00 01 \
             FF 01 FF",
            Some((15, 53)),
        ),
        (
            complex_roots("x^2*(x^2 + 1)"),
            "01 12 26 FF 01 FF 78 03 FF 01 FF 02 FF 01 FF FF 00 01 FF 01 FF FF 02 FF 01 FF FF FF \
             01 FF 02 FF 01 FF FF 00 01 FF 01 FF 01 FF",
            None,
        ),
        (
            {
                let first = interval(at("0", true), at("1", false));
                value_of(
                    "real-set",
                    union(&first, &interval(at("2", false), ABOVE_ALL)),
                )
            },
            "01 13 20 FF 02 FF 02 01 FF FF FF 01 01 FF 01 FF FF 01 01 FF 01 FF FF 01 01 FF 01 FF \
             FF 01 02 FF 01 FF FF 03",
            Some((13, 55)),
        ),
        (
            solved(&[("x", Relation::Gt), ("sin(x)", Relation::Gt)], false),
            "01 14 31 24 FF 01 FF 78 01 FF 01 01 FF FF FF 03 01 FF 00 03 01 22 02 04 1C 03 FF 73 \
             69 6E 01 FF 1B 01 FF 78 17 00 FF 01 FF",
            Some((15, 66)),
        ),
    ]
}

#[test]
fn the_examples_of_the_contract_have_their_bytes_and_costs() {
    for (value, bytes, cost) in examples() {
        let bytes = hex(bytes);
        assert_eq!(encoded(&value), bytes, "{value:?}");
        check_round_trip(&value);
        let Some((nodes, storage)) = cost else {
            continue;
        };
        assert_eq!(value.storage(), Storage::new(nodes, storage), "{value:?}");
        // The fields alone reach this cost.
        let exact = Limits::new()
            .with_max_nodes(nodes)
            .with_max_storage_bytes(storage);
        read_only(&bytes, &mut context_with(exact)).unwrap();
        for (limits, field) in [
            (exact.with_max_nodes(nodes - 1), LimitField::Nodes),
            (
                exact.with_max_storage_bytes(storage - 1),
                LimitField::StorageBytes,
            ),
        ] {
            let result = read_only(&bytes, &mut context_with(limits));
            assert_eq!(exceeded_field(result), field, "{value:?}");
        }
    }
}

/// Bytes, limits that are not the default ones, and the limit that is exceeded,
/// if it is not `InvalidEncoding`.
type RejectedExample = (&'static str, Limits, Option<LimitField>);

pub(super) fn rejected_examples() -> Vec<RejectedExample> {
    let defaults = Limits::new();
    let one_node = defaults.with_max_nodes(1);
    let two_bits = defaults.with_max_integer_bits(2);
    let no_frame = defaults.with_max_frames(0);
    vec![
        (
            "01 03 20 FF 01 FF 78 00 01 FF 01 FF 02 FF 01 FF 01 FF 01 FF 00 01 FF 01 FF 02 FF 01 \
             FF 01 FF 00 01 FF 01 FF",
            defaults,
            None,
        ),
        (
            "01 03 14 FF 01 FF 78 00 FF 01 FF 01 FF 01 FF 01 FF 01 FF 00 01 FF 01 FF",
            defaults,
            None,
        ),
        (
            "01 03 14 FF 01 FF 78 00 FF 01 FF 01 FF 01 FF 01 FF 01 FF 00 01 FF 01 FF",
            one_node,
            Some(LimitField::Nodes),
        ),
        (
            "01 07 1B FF 01 FF 78 00 01 FF 01 FF 01 FF 01 FF 02 FF FF 01 01 FF 01 FF 02 FF 00 01 \
             FF 01 FF",
            defaults,
            None,
        ),
        (
            "01 07 1B FF 01 FF 78 00 01 FF 01 FF 01 FF 01 FF 02 FF FF 01 01 FF 01 FF 02 FF 00 01 \
             FF 01 FF",
            no_frame,
            Some(LimitField::Frames),
        ),
        (
            "01 08 20 FF 01 FF 78 FF 01 FF 01 FF 01 FF FF 00 01 FF 01 FF 02 FF FF 01 01 FF 01 FF \
             01 FF 00 01 FF 01 FF FF",
            defaults,
            None,
        ),
        (
            "01 09 20 FF 01 FF 78 01 FF 01 FF 00 01 FF 01 FF 01 FF 01 FF 00 01 FF 01 FF 01 FF 01 \
             FF 01 FF 00 01 FF 01 FF",
            defaults,
            None,
        ),
        (
            "01 09 15 FF 01 FF 78 01 FF FF 00 01 FF 01 FF 01 FF 01 FF 00 01 FF 01 FF FF",
            defaults,
            None,
        ),
        ("01 09 06 FF 01 FF 78 FF FF FF", one_node, None),
        (
            "01 09 13 FF 01 FF 78 01 FF FF 00 FF 04 FF 01 FF FF 00 01 FF 01 FF FF",
            two_bits,
            None,
        ),
        (
            "01 0B 0B FF 02 FF 01 FF 78 01 FF 79 03 03 FF",
            defaults,
            None,
        ),
        ("01 0B 09 FF 02 FF 01 FF 78 01 FF 78 00", defaults, None),
        (
            "01 0C 1F FF 02 FF 01 FF 78 01 FF 79 02 02 FF 02 FF FF 01 FF 01 FF 02 FF 00 01 FF 01 \
             FF FF 00 02 FF 01 FF",
            defaults,
            None,
        ),
        (
            "01 0C 0D FF 01 FF 01 FF 78 00 01 FF FF 00 FF 04 FF",
            two_bits,
            None,
        ),
        (
            "01 0D 19 FF 02 FF 01 FF 78 01 FF 79 00 01 FF 01 FF 01 FF 02 FF 01 FF 00 01 FF 01 FF \
             FF",
            defaults,
            None,
        ),
        (
            "01 0E 1E FF 02 FF 01 FF 78 01 FF 79 00 00 01 FF 01 FF 01 FF 01 FF 01 FF 01 FF FF 02 \
             FF 00 01 FF 01 FF",
            defaults,
            None,
        ),
        (
            "01 04 20 FF 01 FF 78 01 FF 01 FF 00 01 FF 01 FF 00 02 FF 01 FF 02 FF FF 01 02 FF 01 \
             FF 02 FF 00 01 FF 01 FF",
            defaults,
            None,
        ),
        (
            "01 04 1E FF 01 FF 78 01 FF 01 FF 00 FF 01 FF 00 FF 01 FF 02 FF FF 01 02 FF 01 FF 02 \
             FF 00 01 FF 01 FF",
            defaults,
            None,
        ),
        ("01 05 04 FF 03 FF 02 FF", defaults, None),
        (
            "01 05 06 FF 9B 13 FF 9B 13 FF",
            defaults,
            Some(LimitField::Exponent),
        ),
        (
            "01 12 13 FF 01 FF 78 01 FF 01 FF 02 FF 01 FF FF 00 01 FF 01 FF 01 FF",
            defaults,
            None,
        ),
        (
            "01 12 13 FF 01 FF 78 01 FF 01 FF 02 FF 01 FF FF 00 01 FF 01 FF 01 FF",
            no_frame,
            None,
        ),
        (
            "01 13 2B FF 02 FF 02 01 FF FF FF 01 01 FF 01 FF FF 01 01 FF 01 FF FF 02 01 FF 01 FF \
             FF 01 01 FF 01 FF FF 02 01 FF 01 FF FF 01 02 FF 01 FF FF",
            defaults,
            None,
        ),
        ("01 13 04 FF 01 FF 03 03", defaults, None),
        (
            "01 13 06 FF 02 FF 00 03 00 03",
            defaults.with_max_nodes(3),
            None,
        ),
        (
            "01 14 30 24 FF 01 FF 78 01 FF 01 01 FF FF FF 03 01 FF 00 03 01 22 02 04 1C 03 FF 73 \
             69 6E 01 FF 1B 01 FF 78 17 00 FF 01 FF",
            defaults,
            None,
        ),
        ("01 14 30 09 FF 01 FF 78 01 FF 00 03 FF 00", defaults, None),
    ]
}

#[test]
fn the_rejected_examples_of_the_contract_are_rejected() {
    for (bytes, limits, exceeded) in rejected_examples() {
        let result = decode_value(&hex(bytes), &mut context_with(limits));
        match exceeded {
            Some(field) => assert_eq!(exceeded_field(result), field, "{bytes}"),
            None => assert_eq!(fault(result), FaultKind::InvalidEncoding, "{bytes}"),
        }
    }
}

#[test]
fn a_reserved_name_is_rejected_before_anything_is_factored() {
    let no_frame = Limits::new().with_max_frames(0);
    let square = number(2, &[(0, 1)], 0);
    let root = number(2, &[(0, 1)], 1);
    let inputs = |name: Vec<u8>| {
        vec![
            message(
                &[0x12],
                &[
                    name.clone(),
                    uint(2),
                    uint(1),
                    square.clone(),
                    uint(1),
                    root.clone(),
                ],
            ),
            message(
                &[0x07],
                &[
                    name.clone(),
                    whole(1),
                    uint(1),
                    uint(1),
                    terms(&[(0, 1), (2, 1)]),
                ],
            ),
            message(
                &[0x03],
                &[
                    name.clone(),
                    whole(1),
                    uint(1),
                    uint(1),
                    terms(&[(0, 1), (2, 1)]),
                ],
            ),
            message(
                &[0x0E],
                &[
                    [uint(1), name.clone(), vec![0x00]].concat(),
                    whole(1),
                    uint(1),
                    uint(1),
                    flat_terms(&[(&[], 1), (&[(0, 2)], 1)]),
                ],
            ),
            message(
                &[0x08],
                &[
                    name.clone(),
                    terms(&[]),
                    uint(1),
                    uint(1),
                    terms(&[(0, 1)]),
                    terms(&[(0, 1), (2, 1)]),
                    uint(1),
                    terms(&[(0, 1), (2, 1)]),
                ],
            ),
            message(
                &[0x09],
                &[
                    name.clone(),
                    terms(&[(1, 1)]),
                    terms(&[(0, 1), (2, 1)]),
                    uint(1),
                    terms(&[(0, 1), (2, 1)]),
                ],
            ),
            message(
                &[0x14, 0x30],
                &[
                    name.clone(),
                    uint(0),
                    uint(1),
                    vec![0x02],
                    number(2, &[(0, -2)], 0),
                    vec![0x03, 0x00],
                ],
            ),
        ]
    };
    for (bytes, reserved) in inputs(name("ab")).iter().zip(inputs(name("pi"))) {
        assert_accepted(bytes);
        let result = decode_value(bytes, &mut context_with(no_frame));
        assert_eq!(exceeded_field(result), LimitField::Frames, "{bytes:02X?}");
        for limits in [Limits::new(), no_frame] {
            read_only(&reserved, &mut context_with(limits)).unwrap();
            let result = decode_value(&reserved, &mut context_with(limits));
            assert_eq!(fault(result), FaultKind::InvalidEncoding, "{reserved:02X?}");
        }
    }
}

/// Each field breaks its condition and, with its cost, exceeds a limit. The
/// limit is the cost of the fields before it, or the little more that their
/// counts need. The second input of a row meets the condition, so it exceeds the
/// limit there.
#[test]
fn a_condition_is_checked_before_the_cost_of_its_field() {
    let nodes = |limit| (Limits::new().with_max_nodes(limit), LimitField::Nodes);
    let bytes = |limit| {
        let limits = Limits::new().with_max_storage_bytes(limit);
        (limits, LimitField::StorageBytes)
    };
    let squarefree = |power| factor_list(0x03, 1, &[(1, X), (power, X_PLUS_1)]);
    let factor = |pairs| factor_list(0x07, 1, &[(1, pairs)]);
    let fractions = |power| fraction_list(&[(1, ONE, X), (power, ONE, X)], &[]);
    let after_zero = |lower| real_list(&[(1, "0", "0", &[]), (1, lower, "2", X2_MINUS_2)]);
    let root = |upper, polynomial| real_list(&[(1, "1", upper, polynomial)]);
    let count = |distinct, total| message(&[0x05], &[uint(distinct), uint(total)]);
    let plane = |terms| flat_message(&["x", "y"], terms);
    let flat_factor = |terms| flat_factor_list(1, &[(1, terms)]);
    let inputs = [
        (
            "a multiplicity that does not ascend",
            nodes(5),
            squarefree(1),
            squarefree(2),
        ),
        ("the power 0", nodes(6), fractions(0), fractions(2)),
        (
            "a root that is not above the one before",
            nodes(5),
            after_zero("0"),
            after_zero("1"),
        ),
        (
            "an upper endpoint below the lower one",
            nodes(3),
            root("0", X2_MINUS_2),
            root("2", X2_MINUS_2),
        ),
        (
            "a defining polynomial of degree 1",
            nodes(6),
            root("2", &[(0, -2), (1, 1)]),
            root("2", X2_MINUS_2),
        ),
        (
            "a defining polynomial that is not monic",
            nodes(6),
            root("2", &[(0, -2), (2, 2)]),
            root("2", X2_MINUS_2),
        ),
        ("the factor 0", nodes(2), factor(&[]), factor(X)),
        (
            "more roots than multiplicities",
            bytes(8),
            count(2, 1),
            count(1, 1),
        ),
        (
            "monomials that do not ascend",
            nodes(6),
            plane(&[(&[(0, 1)], 1), (&[(1, 1)], 1)]),
            plane(&[(&[(1, 1)], 1), (&[(0, 1)], 1)]),
        ),
        (
            "a factor in several variables that is not monic",
            nodes(6),
            flat_factor(&[(&[(0, 1)], 2)]),
            flat_factor(FLAT_X),
        ),
        (
            "the factor 1 in several variables",
            bytes(12),
            flat_factor(&[(&[], 1)]),
            flat_factor(FLAT_X),
        ),
        (
            "the factor 0 in several variables",
            nodes(4),
            flat_factor(&[]),
            flat_factor(FLAT_X),
        ),
    ];
    for (reason, (limits, field), rejected, admitted) in inputs {
        let result = decode_value(&rejected, &mut context_with(limits));
        assert_eq!(fault(result), FaultKind::InvalidEncoding, "{reason}");
        let result = read_only(&admitted, &mut context_with(limits));
        assert_eq!(exceeded_field(result), field, "{reason}");
        assert!(
            read_only(&admitted, &mut default_context()).is_ok(),
            "{reason}"
        );
    }
}

// ---------------------------------------------------------------------------
// Lists of complex roots

/// The number `index` among the roots of $x^2 + 1$.
fn unit(index: u64) -> Vec<u8> {
    number(2, &[(0, 1)], index)
}

#[test]
fn a_list_of_complex_roots_that_isolation_does_not_give_is_rejected() {
    let zero = number(1, &[], 0);
    assert_accepted(&complex_list(&[
        (1, unit(0)),
        (2, zero.clone()),
        (1, unit(1)),
    ]));
    assert_accepted(&complex_list(&[]));
    let inputs = [
        (
            "one index twice",
            complex_list(&[(1, unit(0)), (1, unit(0))]),
        ),
        (
            "an index of no root",
            complex_list(&[(1, unit(0)), (1, unit(2))]),
        ),
        (
            "roots out of order",
            complex_list(&[(1, unit(1)), (1, unit(0))]),
        ),
        (
            "polynomials out of order",
            complex_list(&[(1, zero.clone()), (1, unit(0)), (1, unit(1))]),
        ),
        (
            "two multiplicities of one polynomial",
            complex_list(&[(1, unit(0)), (2, unit(1))]),
        ),
        (
            "a rational root twice",
            complex_list(&[(1, zero.clone()), (1, zero)]),
        ),
        (
            "the reducible polynomial x^2 - 1",
            complex_list(&[(1, number(2, &[(0, -1)], 0)), (1, number(2, &[(0, -1)], 1))]),
        ),
        (
            "a root more than the polynomial has",
            complex_list(&[(1, unit(0)), (1, unit(1)), (1, unit(1))]),
        ),
    ];
    assert_rejected_last(&inputs);
    let multiplicity = complex_list(&[(0, unit(0)), (1, unit(1))]);
    assert_rejected(&multiplicity, FaultKind::InvalidEncoding);
}

#[test]
fn degrees_whose_sum_has_no_64_bits_are_those_of_no_list() {
    let degree = i64::MAX as u64;
    let wide = |constant| (1, number(degree, &[(0, constant)], 0));
    let bytes = complex_list(&[wide(1), wide(2), wide(3)]);
    let limits = Limits::new().with_max_exponent(u64::MAX);
    let result = decode_value(&bytes, &mut context_with(limits));
    assert_eq!(fault(result), FaultKind::InvalidEncoding);
}

#[test]
fn a_list_with_real_and_other_roots_of_several_polynomials_round_trips() {
    // Two nonreal roots of $x^3 - 2$ stand before the real one, and the boxes of
    // the last three have to be separated from each other.
    for source in [
        "(x^3 - 2)*(x - 1)^3",
        "(x^3 - 2)*(x^2 - 2)",
        "(x^2 + 1)*(x^2 + 101/100)",
        "(x^2 + 1)*(x^2 + x + 1)*(x + 1/2)",
        "(x^2 - 2)*(100*x^2 - 199)",
    ] {
        let value = complex_roots(source);
        check_round_trip(&value);
    }
    assert_eq!(
        encoded(&complex_roots("x^3 - 2")),
        complex_list(&[0, 1, 2].map(|index| (1, number(3, &[(0, -2)], index)))),
    );
}

#[test]
fn comparing_real_parts_costs_the_same_on_both_sides_of_the_integer_limit() {
    let bytes = encoded(&complex_roots("(x^2 - 1000)*(x^2 + 1000)"));
    let outcomes = [95, 96, 4096].map(|bits| {
        let context = &mut context_with(Limits::new().with_max_integer_bits(bits));
        let value = decode_value(&bytes, context).unwrap();
        (value.storage(), context.work_used())
    });
    assert_eq!(outcomes, [outcomes[2]; 3]);
}

// ---------------------------------------------------------------------------
// Factorizations and square-free decompositions

const X: &[(u64, i64)] = &[(1, 1)];
const X_PLUS_1: &[(u64, i64)] = &[(0, 1), (1, 1)];

#[test]
fn a_factorization_without_a_factor_counts_the_name_of_its_variable() {
    for (source, leading) in [("0", 0), ("3", 3)] {
        for (tag, value) in [
            (0x07, factorization(source)),
            (0x03, squarefree_of(&expand(source))),
        ] {
            assert_eq!(encoded(&value), factor_list(tag, leading, &[]));
            let number = Rational::from(leading).storage();
            let cost = Storage::new(number.nodes, number.bytes + 1);
            assert_eq!(value.storage(), cost);
            check_round_trip(&value);
        }
    }
}

#[test]
fn factors_that_are_not_canonical_or_not_irreducible_are_rejected() {
    let list = |factors| factor_list(0x07, 1, factors);
    assert_accepted(&list(&[(2, X), (1, X_PLUS_1)]));
    let inputs = [
        ("factors out of order", list(&[(1, X_PLUS_1), (2, X)])),
        ("a factor twice", list(&[(1, X), (1, X)])),
        ("the square of a factor", list(&[(1, &[(2, 1)])])),
        (
            "the product of two quadratic factors",
            list(&[(1, &[(0, 4), (4, 1)])]),
        ),
    ];
    assert_rejected_last(&inputs);
}

#[test]
fn a_factor_that_is_not_monic_or_constant_is_rejected_where_it_is_read() {
    for tag in [0x07, 0x03] {
        let list = |factors| factor_list(tag, 1, factors);
        assert_rejected_while_reading(&[
            ("the multiplicity 0", list(&[(0, X)])),
            ("the leading coefficient 2", list(&[(1, &[(0, 1), (1, 2)])])),
            ("the factor 1", list(&[(1, &[(0, 1)])])),
            ("the factor 0", list(&[(1, &[])])),
            ("degrees out of order", list(&[(1, &[(1, 1), (0, 1)])])),
            ("a factor of 0", factor_list(tag, 0, &[(1, X)])),
        ]);
    }
}

#[test]
fn a_factor_whose_factorization_gives_up_is_not_known_to_be_irreducible() {
    // $x^5 - 2$ needs the fifth prime.
    let (ring, factor) = (line(), expand("x^5 - 2"));
    let built = |max_primes| {
        let (leading, context) = (Rational::from(1_i64), &mut default_context());
        let factors = std::slice::from_ref(&factor);
        Factorization::from_factors(&ring, leading, &[1], factors, max_primes, context).unwrap()
    };
    assert!(built(4).is_none());
    assert!(built(FACTOR_MAX_PRIMES).is_some());
    check_round_trip(&factorization("x^5 - 2"));
}

#[test]
fn factors_of_no_square_free_decomposition_are_rejected() {
    let list = |factors: &[(u64, &[(u64, i64)])]| factor_list(0x03, 1, factors);
    // The factors need not be irreducible.
    let two: &[(u64, i64)] = &[(1, 1), (2, 1)];
    assert_accepted(&list(&[(1, two), (3, &[(0, 1), (2, 1)])]));
    assert_rejected_last(&[
        ("a common factor", list(&[(1, two), (2, X_PLUS_1)])),
        ("a square", list(&[(1, &[(2, 1)])])),
    ]);
    assert_rejected_while_reading(&[
        ("descending multiplicities", list(&[(2, X), (1, X_PLUS_1)])),
        ("a multiplicity twice", list(&[(2, X), (2, X_PLUS_1)])),
    ]);
}

// ---------------------------------------------------------------------------
// Factorizations in several variables

/// $x^2 - y^2$ as terms in ascending order.
const DIFFERENCE_OF_SQUARES: &[FlatTerm<'_>] = &[(&[(1, 2)], -1), (&[(0, 2)], 1)];
const FLAT_X: &[FlatTerm<'_>] = &[(&[(0, 1)], 1)];
const FLAT_Y: &[FlatTerm<'_>] = &[(&[(1, 1)], 1)];

#[test]
fn factors_in_several_variables_that_are_not_canonical_or_not_irreducible_are_rejected() {
    let list = |factors| flat_factor_list(1, factors);
    assert_accepted(&list(&[(1, FLAT_Y), (2, FLAT_X)]));
    for constant in [0, 3] {
        let bytes = flat_factor_list(constant, &[]);
        let value = assert_accepted(&bytes);
        assert_eq!(encoded(&flat_factorization(&constant.to_string())), bytes);
        // The two names of the ring and the constant.
        let number = Rational::from(constant).storage();
        let cost = Storage::new(number.nodes + 2, number.bytes + 2);
        assert_eq!(value.storage(), cost);
    }
    assert_rejected_last(&[
        (
            "x^2 - y^2 as one factor",
            list(&[(1, DIFFERENCE_OF_SQUARES)]),
        ),
        ("factors out of order", list(&[(2, FLAT_X), (1, FLAT_Y)])),
        ("a factor twice", list(&[(1, FLAT_X), (1, FLAT_X)])),
    ]);
    assert_rejected_while_reading(&[
        ("the multiplicity 0", list(&[(0, FLAT_X)])),
        ("the leading coefficient 2", list(&[(1, &[(&[(0, 1)], 2)])])),
        ("the factor 1", list(&[(1, &[(&[], 1)])])),
        ("the factor 0", list(&[(1, &[])])),
        ("a factor of 0", flat_factor_list(0, &[(1, FLAT_X)])),
    ]);
}

#[test]
fn a_factor_in_several_variables_whose_factorization_gives_up_is_not_known_to_be_irreducible() {
    let factor = flat("x^5 - 2");
    let built = |max_primes| {
        let (ring, context) = (plane(MonomialOrder::Lex), &mut default_context());
        let (leading, factors) = (Rational::from(1_i64), vec![factor.clone()]);
        let built = MultivariateFactorization::from_factors(
            ring,
            leading,
            &[1],
            factors,
            max_primes,
            context,
        );
        built.unwrap()
    };
    assert!(built(4).is_none());
    assert!(built(FACTOR_MAX_PRIMES).is_some());
    check_round_trip(&flat_factorization("x^5 - 2"));
}

#[test]
fn common_factorizations_in_several_variables_are_decoded_under_the_default_limits() {
    for source in [
        "x^2 - y^2",
        "(x + y + 1)^2*(x - y)",
        "x^2 + y^2 + 1",
        "x*y*(x^2 - 2*y^2)",
        "x^3 + y^3",
        "(x^2 + x*y + 3)*(y^2 - 5)",
    ] {
        check_round_trip(&flat_factorization(source));
    }
}

/// The factorization whose only factor is $x_1^2 + x_1 (x_2 + \dots + x_n) + 1$
/// in the `variables` variables $x_1, \dots, x_n$.
fn one_factor_of_many_variables(variables: u64) -> Vec<u8> {
    let names: Vec<String> = (1..=variables).map(|index| format!("x{index}")).collect();
    let names: Vec<&str> = names.iter().map(String::as_str).collect();
    let mut polynomial = vec![uint(variables + 1), uint(0), whole(1)];
    for index in (1..variables).rev() {
        polynomial.extend([uint(2), uint(0), uint(1), uint(index), uint(1), whole(1)]);
    }
    polynomial.extend([uint(1), uint(0), uint(2), whole(1)]);
    let factor = polynomial.concat();
    message(&[0x0E], &[lex(&names), whole(1), uint(1), uint(1), factor])
}

#[test]
fn a_factorization_opens_all_frames_of_the_default_limits_on_a_two_mebibyte_stack() {
    // Finding that the factor has no repeated factor opens a frame for each
    // variable and two others. The Kronecker image that comes next has a degree
    // above `max_exponent`.
    let check = || {
        let ample = Limits::new().with_max_work(u64::MAX);
        assert_eq!(ample.max_frames, 32);
        for (variables, frames, exceeded) in [
            (30, 32, LimitField::Exponent),
            (30, 31, LimitField::Frames),
            (31, 32, LimitField::Frames),
            (31, 33, LimitField::Exponent),
        ] {
            let bytes = one_factor_of_many_variables(variables);
            let context = &mut context_with(ample.with_max_frames(frames));
            let result = decode_value(&bytes, context);
            assert_eq!(exceeded_field(result), exceeded, "{variables}, {frames}");
        }
    };
    let thread = std::thread::Builder::new().stack_size(2 * 1024 * 1024);
    thread.spawn(check).unwrap().join().unwrap();
}

// ---------------------------------------------------------------------------
// Fractions

/// Partial fractions in `x` with the polynomial part 0, these powers, numerators
/// and bases, and these conditions.
fn fraction_list(
    fractions: &[(u64, Pairs<'_>, Pairs<'_>)],
    conditions: &[&[(u64, i64)]],
) -> Vec<u8> {
    let mut fields = vec![name("x"), terms(&[]), uint(fractions.len() as u64)];
    for (power, numerator, base) in fractions {
        fields.extend([uint(*power), terms(numerator), terms(base)]);
    }
    fields.push(uint(conditions.len() as u64));
    fields.extend(conditions.iter().map(|condition| terms(condition)));
    message(&[0x08], &fields)
}

const ONE: &[(u64, i64)] = &[(0, 1)];

#[test]
fn partial_fractions_that_are_not_canonical_are_rejected() {
    let both: &[(u64, i64)] = &[(1, 1), (2, 1)];
    assert_accepted(&fraction_list(
        &[(1, ONE, X), (3, ONE, X), (1, ONE, X_PLUS_1)],
        &[both],
    ));
    // Without any part only the name is left, which the polynomial part 0 does
    // not count.
    let empty = assert_accepted(&fraction_list(&[], &[]));
    assert_eq!(empty.storage(), Storage::new(1, 5));
    assert_eq!(
        encoded(&fractions_of(&quotient_of(&expand("0"), &expand("1"), &[]))),
        encoded(&empty)
    );

    let square: &[(u64, i64)] = &[(0, -1), (2, 1)];
    assert_rejected_last(&[
        (
            "bases out of order",
            fraction_list(&[(1, ONE, X_PLUS_1), (1, ONE, X)], &[both]),
        ),
        (
            "a power twice",
            fraction_list(&[(2, ONE, X), (2, ONE, X)], &[X]),
        ),
        (
            "powers out of order",
            fraction_list(&[(2, ONE, X), (1, ONE, X)], &[X]),
        ),
        (
            "the reducible base x^2 - 1",
            fraction_list(&[(1, ONE, square)], &[square]),
        ),
        (
            "conditions out of order",
            fraction_list(&[(1, ONE, X)], &[X_PLUS_1, X]),
        ),
        ("a condition twice", fraction_list(&[(1, ONE, X)], &[X, X])),
        (
            "a base that divides no condition",
            fraction_list(&[(1, ONE, X)], &[X_PLUS_1]),
        ),
    ]);
    assert_rejected_while_reading(&[
        ("the power 0", fraction_list(&[(0, ONE, X)], &[X])),
        ("the numerator 0", fraction_list(&[(1, &[], X)], &[X])),
        (
            "a numerator of the degree of its base",
            fraction_list(&[(1, X_PLUS_1, X)], &[X]),
        ),
        ("a constant condition", fraction_list(&[], &[ONE])),
        (
            "a condition that is not monic",
            fraction_list(&[], &[&[(1, 2)]]),
        ),
    ]);
}

/// A rational function in `x` with these parts.
fn quotient(
    numerator: &[(u64, i64)],
    denominator: &[(u64, i64)],
    conditions: &[&[(u64, i64)]],
) -> Vec<u8> {
    let mut fields = vec![name("x"), terms(numerator), terms(denominator)];
    fields.push(uint(conditions.len() as u64));
    fields.extend(conditions.iter().map(|condition| terms(condition)));
    message(&[0x09], &fields)
}

#[test]
fn a_rational_function_that_is_not_canonical_is_rejected() {
    // The derivative of 1/(x - 1) has the denominator (x - 1)^2 and the
    // condition x - 1.
    let line: &[(u64, i64)] = &[(0, -1), (1, 1)];
    let square: &[(u64, i64)] = &[(0, 1), (1, -2), (2, 1)];
    let derivative = value_of("rational-function", derivative_of("1/(x - 1)"));
    let bytes = quotient(&[(0, -1)], square, &[line]);
    assert_eq!(encoded(&derivative), bytes);
    assert_accepted(&bytes);
    // Two conditions that only together have every root of the denominator, one
    // that it does not need, and none for a polynomial.
    let both: &[(u64, i64)] = &[(1, 1), (2, 1)];
    assert_accepted(&quotient(ONE, both, &[X, X_PLUS_1]));
    assert_accepted(&quotient(ONE, X, &[X, X_PLUS_1]));
    assert_accepted(&quotient(X, ONE, &[]));

    assert_rejected_last(&[
        ("a common factor", quotient(line, square, &[line])),
        (
            "a common factor of both parts",
            quotient(X, both, &[X, X_PLUS_1]),
        ),
        (
            "conditions out of order",
            quotient(ONE, both, &[X_PLUS_1, X]),
        ),
        ("a condition twice", quotient(ONE, X, &[X, X])),
        ("a pole without a condition", quotient(ONE, both, &[X])),
    ]);
    assert_rejected_while_reading(&[
        (
            "the leading coefficient 2 of a denominator",
            quotient(ONE, &[(0, 1), (1, 2)], &[X]),
        ),
        ("the constant denominator 2", quotient(ONE, &[(0, 2)], &[])),
        ("0 over x", quotient(&[], X, &[X])),
        ("a constant condition", quotient(ONE, ONE, &[ONE])),
    ]);
}

// ---------------------------------------------------------------------------
// Polynomials and divisions in several variables

/// A polynomial with these terms in the ring of these variables.
fn flat_message(names: &[&str], terms: &[FlatTerm<'_>]) -> Vec<u8> {
    message(&[0x0C], &[lex(names), flat_terms(terms)])
}

#[test]
fn constants_in_several_variables_count_every_name_unless_they_are_zero() {
    for (constant, names) in [(0, 0), (7, 2)] {
        let value = flat_answer(MonomialOrder::Lex, &[([0, 0], constant)], false);
        let terms: &[FlatTerm<'_>] = &[(&[], constant)];
        let bytes = flat_message(&["x", "y"], if constant == 0 { &[] } else { terms });
        assert_eq!(encoded(&value), bytes);
        let number = Rational::from(constant).storage();
        let cost = Storage::new(number.nodes + 2, number.bytes + 2 + names);
        assert_eq!(value.storage(), cost);
        check_round_trip(&value);
    }
    assert_accepted(&flat_message(&[], &[(&[], 3)]));
    assert_accepted(&flat_message(&[], &[]));
}

#[test]
fn terms_that_no_polynomial_in_several_variables_has_are_rejected() {
    let plane = |terms| flat_message(&["x", "y"], terms);
    assert_rejected_while_reading(&[
        ("the exponent 0", plane(&[(&[(0, 0)], 1)])),
        ("a variable twice", plane(&[(&[(0, 1), (0, 2)], 1)])),
        ("variables out of order", plane(&[(&[(1, 1), (0, 1)], 1)])),
        ("the third of two variables", plane(&[(&[(2, 1)], 1)])),
        (
            "more pairs than variables",
            plane(&[(&[(0, 1), (1, 1), (2, 1)], 1)]),
        ),
        ("a monomial twice", plane(&[(&[(0, 1)], 1), (&[(0, 1)], 2)])),
        (
            "a constant after a term",
            plane(&[(&[(0, 1)], 1), (&[], 2)]),
        ),
        ("the coefficient 0", plane(&[(&[(0, 1)], 0)])),
    ]);
}

#[test]
fn a_total_degree_meets_the_limit_of_exponents_and_the_width_of_the_library() {
    let bytes = |first, second| flat_message(&["x", "y"], &[(&[(0, first), (1, second)], 1)]);
    assert_accepted(&bytes(4000, 96));
    let result = decode_value(&bytes(4000, 97), &mut default_context());
    assert_eq!(exceeded_field(result), LimitField::Exponent);
    let ample = Limits::new().with_max_exponent(u64::MAX);
    let width = u64::from(u32::MAX);
    decode_value(&bytes(width - 1, 1), &mut context_with(ample)).unwrap();
    for bytes in [bytes(width, 1), bytes(1, width), bytes(width + 1, 1)] {
        let result = decode_value(&bytes, &mut context_with(ample));
        assert_eq!(exceeded_field(result), LimitField::Exponent);
    }
}

#[test]
fn a_term_is_charged_for_every_variable_of_its_ring() {
    let work = |variables: usize| {
        let names: Vec<String> = (0..variables).map(|index| format!("v{index:03}")).collect();
        let names: Vec<&str> = names.iter().map(String::as_str).collect();
        let bytes = flat_message(&names, &[(&[], 1), (&[(0, 1)], 1)]);
        let context = &mut default_context();
        read_only(&bytes, context).unwrap();
        context.work_used()
    };
    // Two terms.
    assert_eq!(work(200) - work(100), 200);
}

#[test]
fn a_division_without_divisors_or_with_a_quotient_of_zero_round_trips() {
    let bytes = |quotients: &[&[FlatTerm<'_>]], remainder| {
        let mut fields = vec![lex(&["x", "y"]), uint(quotients.len() as u64)];
        fields.extend(quotients.iter().map(|quotient| flat_terms(quotient)));
        fields.push(flat_terms(remainder));
        message(&[0x0D], &fields)
    };
    let value = division(&flat("y"), &[]);
    assert_eq!(encoded(&value), bytes(&[], FLAT_Y));
    check_round_trip(&value);
    let value = division(&flat("y"), &["x", "y"]);
    assert_eq!(encoded(&value), bytes(&[&[], &[(&[], 1)]], &[]));
    check_round_trip(&value);
    // The divisors are no fields, so a remainder that one of them would divide is
    // not rejected.
    assert_accepted(&bytes(&[&[]], FLAT_X));
}

#[test]
fn rings_with_different_orders_have_different_encodings() {
    let orders = [
        (MonomialOrder::Lex, "00"),
        (MonomialOrder::GradedLex, "01"),
        (MonomialOrder::GradedReverseLex, "02"),
        (MonomialOrder::block(0), "03 FF"),
        (MonomialOrder::block(2), "03 02 FF"),
    ];
    for (order, code) in orders {
        let value = value_of("multivariate-ring", plane(order));
        let fields = [uint(2), name("x"), name("y"), hex(code)];
        assert_eq!(encoded(&value), message(&[0x0B], &fields));
        check_round_trip(&value);
    }
    let ring = |names: &[&str], code: &str| {
        let mut fields = vec![uint(names.len() as u64)];
        fields.extend(names.iter().map(|text| name(text)));
        fields.push(hex(code));
        message(&[0x0B], &fields)
    };
    assert_rejected_last(&[
        ("a reserved name", ring(&["x", "pi"], "00")),
        ("a name twice", ring(&["x", "y", "x"], "03 01 FF")),
    ]);
    assert_rejected_while_reading(&[
        ("an unassigned order", ring(&["x"], "04")),
        (
            "a first block of one of no variables",
            ring(&[], "03 01 FF"),
        ),
        ("a name that starts with a digit", ring(&["1x"], "00")),
    ]);
}

// ---------------------------------------------------------------------------
// Lists and counts of real roots

/// A list of real roots in `x` with these multiplicities, endpoints and, unless
/// these are equal, polynomials.
fn real_list(entries: &[(u64, &str, &str, Pairs<'_>)]) -> Vec<u8> {
    let mut fields = vec![name("x"), uint(entries.len() as u64)];
    for (multiplicity, lower, upper, polynomial) in entries {
        fields.push(uint(*multiplicity));
        for endpoint in [lower, upper] {
            let value = expand(endpoint);
            let value = value.coefficients().first().cloned();
            let value = value.unwrap_or_else(|| Rational::from(0));
            let mut writer = Writer::payload();
            writer.rational(&value, &mut default_context()).unwrap();
            fields.push(writer.into_bytes());
        }
        if lower != upper {
            fields.push(terms(polynomial));
        }
    }
    message(&[0x04], &fields)
}

const X2_MINUS_1: &[(u64, i64)] = &[(0, -1), (2, 1)];
const X2_MINUS_2: &[(u64, i64)] = &[(0, -2), (2, 1)];
const X2_MINUS_3: &[(u64, i64)] = &[(0, -3), (2, 1)];

#[test]
fn intervals_that_are_not_those_of_a_complete_list_are_rejected() {
    let both =
        |lower, upper| real_list(&[(1, "-3", "-1", X2_MINUS_2), (1, lower, upper, X2_MINUS_2)]);
    assert_accepted(&both("1", "3"));
    let within = [(1, "-2", "-1/2", X2_MINUS_1), (1, "1/2", "2", X2_MINUS_1)];
    assert_accepted(&real_list(&within));
    assert_rejected_last(&[
        ("an interval without a root", both("2", "3")),
        (
            "an interval with two roots",
            real_list(&[(1, "-2", "2", X2_MINUS_2)]),
        ),
        (
            "an upper endpoint that is a root",
            real_list(&[(1, "-2", "-1/2", X2_MINUS_1), (1, "1/2", "1", X2_MINUS_1)]),
        ),
        (
            "a lower endpoint that is a root",
            real_list(&[(1, "-1", "0", X2_MINUS_1), (1, "1/2", "2", X2_MINUS_1)]),
        ),
        ("a repeated factor", real_list(&[(1, "-1", "1", &[(2, 1)])])),
        ("a root missing", real_list(&[(1, "-3", "-1", X2_MINUS_2)])),
        (
            "a root of the second polynomial missing",
            real_list(&[
                (1, "-3/2", "-1", X2_MINUS_2),
                (1, "1", "3/2", X2_MINUS_2),
                (1, "8/5", "2", X2_MINUS_3),
            ]),
        ),
    ]);
    assert_rejected_while_reading(&[
        ("an interval that ends before it begins", both("3", "1")),
        ("an interval that touches the one before", both("-1", "3")),
        ("an interval below the one before", both("-9", "-8")),
        (
            "a polynomial of degree 1",
            real_list(&[(1, "0", "2", &[(0, -1), (1, 1)])]),
        ),
        (
            "a polynomial that is not monic",
            real_list(&[(1, "0", "2", &[(0, -1), (2, 2)])]),
        ),
        ("the multiplicity 0", real_list(&[(0, "1", "1", &[])])),
    ]);
}

#[test]
fn the_roots_of_several_polynomials_may_alternate() {
    let bytes = real_list(&[
        (1, "-2", "-8/5", X2_MINUS_3),
        (2, "-3/2", "-1", X2_MINUS_2),
        (5, "0", "0", &[]),
        (2, "1", "3/2", X2_MINUS_2),
        (1, "8/5", "2", X2_MINUS_3),
    ]);
    assert_accepted(&bytes);
    // A polynomial may have a rational root, which another entry then lists.
    let cubic: &[(u64, i64)] = &[(1, -2), (3, 1)];
    let with_zero = [
        (1, "-2", "-1", cubic),
        (1, "0", "0", &[]),
        (1, "1", "2", cubic),
    ];
    assert_accepted(&real_list(&with_zero));
    assert_rejected_last(&[(
        "the rational root missing",
        real_list(&[with_zero[0], with_zero[2]]),
    )]);
    let none = real_roots("x^2 + 1");
    assert_eq!(encoded(&none), real_list(&[]));
    check_round_trip(&none);
}

#[test]
fn a_refined_list_of_real_roots_keeps_its_intervals() {
    let context = &mut default_context();
    let roots = isolate_real_roots(&line(), &expand("(x - 1)^2*(x^2 - 2)"), context).unwrap();
    let width = Rational::new(1_i64.into(), 1000_i64.into(), context).unwrap();
    let refined = value_of("roots", roots.refine(&width, context).unwrap());
    let roots = value_of("roots", roots);
    assert_ne!(encoded(&refined), encoded(&roots));
    assert_same(&decoded(&encoded(&refined)), &refined);
    check_round_trip(&refined);
}

#[test]
fn a_count_of_no_root_has_no_multiplicity() {
    let count = |distinct, total| message(&[0x05], &[uint(distinct), uint(total)]);
    assert_accepted(&count(0, 0));
    assert_accepted(&count(4096, 4096));
    assert_rejected_while_reading(&[
        ("a multiplicity without a root", count(0, 1)),
        ("a root without a multiplicity", count(1, 0)),
    ]);
}

// ---------------------------------------------------------------------------
// Sets and relations

/// A set of these endpoints: a code and, when it is finite, a number.
fn set_fields(endpoints: &[(u8, Vec<u8>)]) -> Vec<u8> {
    let mut bytes = uint(endpoints.len() as u64 / 2);
    for (code, number) in endpoints {
        bytes.push(*code);
        bytes.extend(number);
    }
    bytes
}

fn set(endpoints: &[(u8, Vec<u8>)]) -> Vec<u8> {
    message(&[0x13], &[set_fields(endpoints)])
}

/// The integer `value` as the number of an endpoint.
fn integer(value: i64) -> Vec<u8> {
    match value {
        0 => number(1, &[], 0),
        _ => number(1, &[(0, -value)], 0),
    }
}

const BELOW: u8 = 0x00;
const OPEN: u8 = 0x01;
const CLOSED: u8 = 0x02;
const ABOVE: u8 = 0x03;

#[test]
fn sets_at_the_edge_of_their_kind_round_trip() {
    let context = &mut default_context();
    let point = |source| interval(at(source, true), at(source, true));
    let root = real_root(&[(2, 1), (0, -2)], 1);
    let sets = [
        (RealSet::empty(context).unwrap(), set(&[])),
        (
            RealSet::reals(context).unwrap(),
            set(&[(BELOW, vec![]), (ABOVE, vec![])]),
        ),
        (
            point("3"),
            set(&[(CLOSED, integer(3)), (CLOSED, integer(3))]),
        ),
        (
            // Two intervals that leave out only the number 1.
            union(
                &interval(at("0", true), at("1", false)),
                &interval(at("1", false), at("2", true)),
            ),
            set(&[
                (CLOSED, integer(0)),
                (OPEN, integer(1)),
                (OPEN, integer(1)),
                (CLOSED, integer(2)),
            ]),
        ),
        (
            RealSet::point(root, context).unwrap(),
            set(&[
                (CLOSED, number(2, &[(0, -2)], 1)),
                (CLOSED, number(2, &[(0, -2)], 1)),
            ]),
        ),
    ];
    for (value, bytes) in sets {
        let value = value_of("real-set", value);
        assert_eq!(encoded(&value), bytes);
        check_round_trip(&value);
    }
}

#[test]
fn intervals_that_are_empty_or_not_separate_are_rejected() {
    let two = |second, third| set(&[(CLOSED, integer(0)), second, third, (CLOSED, integer(5))]);
    assert_rejected_last(&[
        (
            "an open point",
            set(&[(OPEN, integer(1)), (OPEN, integer(1))]),
        ),
        (
            "a point that is only the lower endpoint",
            set(&[(CLOSED, integer(1)), (OPEN, integer(1))]),
        ),
        (
            "a point that is only the upper endpoint",
            set(&[(OPEN, integer(1)), (CLOSED, integer(1))]),
        ),
        (
            "an interval that ends before it begins",
            set(&[(CLOSED, integer(2)), (CLOSED, integer(1))]),
        ),
        (
            "two intervals with a common endpoint",
            two((CLOSED, integer(1)), (CLOSED, integer(1))),
        ),
        (
            "an interval that touches a closed one from above",
            two((CLOSED, integer(1)), (OPEN, integer(1))),
        ),
        (
            "a closed interval that touches the one before",
            two((OPEN, integer(1)), (CLOSED, integer(1))),
        ),
        (
            "two intervals that overlap",
            two((OPEN, integer(3)), (OPEN, integer(2))),
        ),
        (
            "a root of the reducible polynomial x^2 - 1",
            set(&[(CLOSED, number(2, &[(0, -1)], 1)), (ABOVE, vec![])]),
        ),
        (
            "the third real root of x^2 - 2",
            set(&[(CLOSED, number(2, &[(0, -2)], 2)), (ABOVE, vec![])]),
        ),
    ]);
    assert_rejected_while_reading(&[
        (
            "an unassigned code",
            set(&[(0x04, vec![]), (ABOVE, vec![])]),
        ),
        (
            "minus infinity as an upper endpoint",
            set(&[(BELOW, vec![]), (BELOW, vec![])]),
        ),
        (
            "minus infinity in the second interval",
            two((OPEN, integer(1)), (BELOW, vec![])),
        ),
    ]);
}

/// The condition `sin(x) > 0` and one that its constructor would write as this.
const RESIDUAL: &str = "22 02 04 1C 03 FF 73 69 6E 01 FF 1B 01 FF 78 17 00 FF 01 FF";
const DOUBLE_NEGATION: &str =
    "22 05 22 05 22 02 04 1C 03 FF 73 69 6E 01 FF 1B 01 FF 78 17 00 FF 01 FF";
/// The condition `x + y > 0`, whose validation needs the exponent 1.
const LINEAR_RESIDUAL: &str = "22 02 04 21 00 FF 01 FF 02 FF 00 01 FF 01 FF 00 01 FF 01 FF \
     1B 01 FF 78 1B 01 FF 79 17 00 FF 01 FF";

/// A relation in `x` over all reals with this completeness, these solutions and
/// the nodes of this residual.
fn relation(completeness: u8, solutions: &[(u8, Vec<u8>)], residual: Option<&str>) -> Vec<u8> {
    let residual = match residual {
        Some(nodes) => [vec![0x01], hex(nodes)].concat(),
        None => vec![0x00],
    };
    let reals = set_fields(&[(BELOW, vec![]), (ABOVE, vec![])]);
    let fields = [name("x"), set_fields(solutions), reals, residual];
    message(&[0x14, completeness], &fields)
}

#[test]
fn the_completeness_of_a_relation_agrees_with_its_fields() {
    let [complete, partial, unsolved] = [0x30, 0x31, 0x32];
    let positive = [(OPEN, integer(0)), (ABOVE, vec![])];
    assert_accepted(&relation(complete, &positive, None));
    assert_accepted(&relation(complete, &[], None));
    assert_accepted(&relation(partial, &positive, Some(RESIDUAL)));
    assert_accepted(&relation(partial, &[], Some(RESIDUAL)));
    let value = solved(&[("sin(x)", Relation::Gt)], false);
    assert_eq!(encoded(&value), relation(unsolved, &[], Some(RESIDUAL)));
    check_round_trip(&value);
    assert_rejected_last(&[
        (
            "a partial solution without a residual",
            relation(partial, &positive, None),
        ),
        (
            "an unsolved condition with a solution",
            relation(unsolved, &positive, Some(RESIDUAL)),
        ),
        (
            "an unsolved condition without a residual",
            relation(unsolved, &[], None),
        ),
        (
            "a residual that is not canonical",
            relation(partial, &positive, Some(DOUBLE_NEGATION)),
        ),
    ]);
    assert_rejected_while_reading(&[
        (
            "a residual that is no condition",
            relation(partial, &positive, Some("1B 01 FF 78")),
        ),
        (
            "bytes after the residual",
            relation(partial, &positive, Some(&format!("{RESIDUAL} 00"))),
        ),
    ]);
    assert_rejected(&relation(0x33, &positive, None), FaultKind::InvalidEncoding);
    // The completeness is judged last, after every limit of validating the rest.
    assert_accepted(&relation(partial, &[], Some(LINEAR_RESIDUAL)));
    let solved = relation(complete, &[], Some(LINEAR_RESIDUAL));
    assert_rejected_last(&[("a complete solution with a residual", solved.clone())]);
    let no_exponent = Limits::new().with_max_exponent(0);
    let result = decode_value(&solved, &mut context_with(no_exponent));
    assert_eq!(exceeded_field(result), LimitField::Exponent);
}

#[test]
fn a_relation_is_as_deep_as_its_residual() {
    let value = solved(&[("sin(x)", Relation::Gt)], false);
    let bytes = encoded(&value);
    let limits = |depth| Limits::new().with_max_depth(depth);
    // A comparison, a call and a symbol.
    assert_eq!(
        encode_value(&value, &mut context_with(limits(3))).unwrap(),
        bytes
    );
    decode_value(&bytes, &mut context_with(limits(3))).unwrap();
    let result = encode_value(&value, &mut context_with(limits(2)));
    assert_eq!(exceeded_field(result), LimitField::Depth);
    let result = decode_value(&bytes, &mut context_with(limits(2)));
    assert_eq!(exceeded_field(result), LimitField::Depth);
    let without = relation(0x30, &[], None);
    decode_value(&without, &mut context_with(limits(0))).unwrap();
}
