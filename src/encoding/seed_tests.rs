//! Unit test of the seed table of the mutation tests,
//! `tests/support/encoding_seeds.tsv`: each valid seed is the encoding of a
//! value that is constructed here, and each malformed one fails with the error
//! that its row names. The columns of the table are described in
//! `tests/support/encoding_mutations.rs`, which reads the fields of the seeds.

use super::answer_tests::{complex_roots, flat_factorization};
use super::collection_tests::{
    after, choices, counter, elements, filtered, in_lists, int, ints, key, list, map, mapped,
    range, record, repeat, text, truth, tuple, valued, zip,
};
use super::polynomial_tests::field;
use super::term_tests::{hex, real_root, root, series_value, term, value_of};
use super::tests::{binary64, decoded, default_context, encoded, number, stream};
use super::*;
use crate::algebra::{
    RationalFunction, factor_univariate, multivariate_divide, partial_fractions, yun_squarefree,
};
use crate::assumptions::{Assumptions, Property};
use crate::coefficient::{
    CoefficientRing, Integers, NumberField, NumberFieldElement, PrimeField, Rationals, ResidueRing,
};
use crate::command::{
    ComplexBallAnswer, DivremAnswer, GcdexAnswer, MultivariatePolynomialAnswer, QueryAnswer,
    RealBallAnswer,
};
use crate::functions::FunctionValue;
use crate::multivariate::{MonomialOrder, MultivariatePolynomial, MultivariateRing};
use crate::number::Integer;
use crate::numerical::{ComplexBall, NumericMethod, Precision, RealBall, RoundedReal, Rounding};
use crate::polynomial::{Polynomial, PolynomialRing};
use crate::program::function_tests::{function, program_value};
use crate::real_roots::{FieldElement, RealAlgebraic, count_real_roots, isolate_real_roots};
use crate::real_sets::{Endpoint, RealSet, solve_condition};
use crate::term::Relation;
use crate::value::{EnumerationKind, MapKey};
use crate::{ErrorKind, Evidence, Guarantee, Settled, Truth};

use std::cmp::Ordering;
use std::convert::Infallible;

const SEEDS: &str = include_str!("../../tests/support/encoding_seeds.tsv");

/// $x^2 - 2$ and $x^3 - x - 1$ as `(degree, coefficient)` pairs.
const SQUARE: [(u64, i64); 2] = [(2, 1), (0, -2)];
const CUBIC: [(u64, i64); 3] = [(3, 1), (1, -1), (0, -1)];

// ---------------------------------------------------------------------------
// The seed values

fn settled<T>(result: Result<Settled<T>>) -> T {
    match result.unwrap() {
        Settled::Value(value) => value,
        _ => panic!("the search gave up"),
    }
}

fn compared(left: &str, relation: Relation, right: &str) -> Term {
    Term::comparison(relation, &term(left), &term(right), &mut default_context()).unwrap()
}

/// The scope in which these names are positive.
fn positive(names: &[&str]) -> Assumptions {
    names.iter().fold(Assumptions::new(), |scope, name| {
        let context = &mut default_context();
        scope.with(name, Property::Positive, true, context).unwrap()
    })
}

fn over<K: CoefficientRing>(ring: K, name: &str) -> PolynomialRing<K> {
    PolynomialRing::new(ring, name, &mut default_context()).unwrap()
}

/// The polynomial in `x` that `source` spells.
fn expand(source: &str) -> Polynomial<Rationals> {
    let ring = over(Rationals, "x");
    ring.expand(&term(source), &mut default_context()).unwrap()
}

/// $c_0 + c_k x^k$ over `ring`.
fn binomial<K>(
    ring: &PolynomialRing<K>,
    constant: &K::Element,
    leading: &K::Element,
    degree: u64,
) -> Polynomial<K>
where
    K: CoefficientRing<Undecided = Infallible>,
{
    let context = &mut default_context();
    let x = ring.generator(context).unwrap();
    let power = ring.power(&x, degree, context).unwrap();
    let leading = ring.constant(leading, context).unwrap();
    let monomial = ring.multiply(&leading, &power, context).unwrap();
    let constant = ring.constant(constant, context).unwrap();
    ring.add(&constant, &monomial, context).unwrap()
}

fn image<K: CoefficientRing>(ring: &K, value: i64) -> K::Element {
    let context = &mut default_context();
    ring.from_integer(&Integer::from(value), context).unwrap()
}

/// The element $c_0 + c_1 a$ of `field`.
fn element(field: &NumberField, constant: i64, linear: i64) -> NumberFieldElement {
    let [constant, linear] = [constant, linear].map(Rational::from);
    let remainder = binomial(&over(Rationals, "a"), &constant, &linear, 1);
    let context = &mut default_context();
    field.from_polynomial(&remainder, context).unwrap()
}

/// The polynomial $c_0 + c_k x^k$ over the ring that `name` names.
fn polynomial(name: &str) -> Value {
    let context = &mut default_context();
    let erased = match name {
        "polynomial" => {
            let ring = over(Rationals, "x");
            let sum = expand("x^2 - 3");
            ErasedPolynomial::from_rationals(ring, sum, context)
        }
        "polynomial-prime-field" => {
            let field = PrimeField::new(7, context).unwrap();
            let ring = over(field, "x");
            let sum = binomial(&ring, &image(&field, 3), &image(&field, 1), 1);
            ErasedPolynomial::from_prime_field(ring, sum, context)
        }
        "polynomial-number-field" => {
            let field = field("x", &SQUARE, Some(1));
            let ring = over(field.clone(), "x");
            let sum = binomial(&ring, &element(&field, 2, 0), &element(&field, 0, 1), 1);
            ErasedPolynomial::from_number_field(ring, sum, context)
        }
        "polynomial-integers" => {
            let ring = over(Integers, "x");
            let sum = binomial(&ring, &image(&Integers, -3), &image(&Integers, 1), 2);
            ErasedPolynomial::from_integers(ring, sum, context)
        }
        "polynomial-residue-ring" => {
            let residues = ResidueRing::new(&Integer::from(6_i64), context).unwrap();
            let ring = over(residues.clone(), "x");
            let sum = binomial(&ring, &image(&residues, 5), &image(&residues, 1), 1);
            ErasedPolynomial::from_residue_ring(ring, sum, context)
        }
        _ => panic!("no polynomial {name}"),
    };
    value_of("polynomial", erased.unwrap())
}

/// The quotient of the polynomials that the sources spell.
fn quotient(numerator: &str, denominator: &str) -> RationalFunction {
    let (numerator, denominator) = (expand(numerator), expand(denominator));
    let (ring, context) = (over(Rationals, "x"), &mut default_context());
    RationalFunction::from_polynomials(&ring, &numerator, &denominator, &[], context).unwrap()
}

/// The ring $\mathbb{Q}[x, y]$ under `order`.
fn plane(order: MonomialOrder) -> MultivariateRing<Rationals> {
    MultivariateRing::new(Rationals, &["x", "y"], order, &mut default_context()).unwrap()
}

fn flat(order: MonomialOrder, source: &str) -> MultivariatePolynomial<Rationals> {
    let context = &mut default_context();
    plane(order).expand(&term(source), context).unwrap()
}

/// An endpoint at an integer.
fn at(value: i64) -> Endpoint {
    let number = RealAlgebraic::from_rational(&Rational::from(value), &mut default_context());
    Endpoint::Finite(number.unwrap())
}

/// $[0, 1) \cup (2, +\infty)$.
fn real_set() -> RealSet {
    let context = &mut default_context();
    let first = RealSet::interval(at(0), at(1), true, false, context).unwrap();
    let second =
        RealSet::interval(at(2), Endpoint::PositiveInfinity, false, false, context).unwrap();
    first.union(&second, context).unwrap()
}

/// A value of the algebra, the roots, the sets or the number fields.
fn answer(name: &str) -> Value {
    let (line, context) = (over(Rationals, "x"), &mut default_context());
    match name {
        "squarefree" => {
            let factors = yun_squarefree(&line, &expand("2*(x + 1)*x^2"), context);
            value_of(name, factors.unwrap())
        }
        "roots" => {
            let roots = isolate_real_roots(&line, &expand("x^2 - 2"), context);
            value_of(name, roots.unwrap())
        }
        "root-count" => {
            let count = count_real_roots(&expand("x^2*(x - 1)"), None, None, context);
            value_of(name, count.unwrap())
        }
        "factorization" => {
            let factors = factor_univariate(&line, &expand("x^2 - 1"), context);
            value_of(name, settled(factors))
        }
        "partial-fractions" => {
            let fractions = partial_fractions(&quotient("1", "x - 1"), context);
            value_of(name, settled(fractions))
        }
        "rational-function" => value_of(name, quotient("1", "x")),
        "multivariate-ring" => value_of(name, plane(MonomialOrder::block(1))),
        "multivariate-polynomial" => {
            let order = MonomialOrder::GradedReverseLex;
            let polynomial = flat(order, "x*y^2 + 2");
            let answer = MultivariatePolynomialAnswer::new(plane(order), polynomial);
            value_of(name, answer)
        }
        "multivariate-division" => {
            let order = MonomialOrder::Lex;
            let (dividend, divisor) = (flat(order, "x*y + 1"), flat(order, "x"));
            let division = multivariate_divide(&plane(order), &dividend, &[divisor], context);
            value_of(name, division.unwrap())
        }
        "multivariate-factorization" => flat_factorization("2*x^2*(x + y)"),
        "real-algebraic" => value_of(name, real_root(&SQUARE, 1)),
        "complex-algebraic" => value_of(name, root(&[(2, 1), (0, 1)], 1)),
        "complex-roots" => complex_roots("x^2 + 1"),
        "real-set" => value_of(name, real_set()),
        "relation" => {
            let operands = ["x", "sin(x)"].map(|left| compared(left, Relation::Gt, "0"));
            let condition = Term::or(&operands, context).unwrap();
            value_of(name, solve_condition(&condition, "x", context).unwrap())
        }
        "number-field" => value_of(name, field("x", &SQUARE, Some(1))),
        "field-element" => {
            let field = field("x", &SQUARE, Some(1));
            let element = element(&field, 1, 1);
            let paired = FieldElement::new(field, element, context);
            value_of(name, paired.unwrap())
        }
        _ => panic!("no answer {name}"),
    }
}

/// A term, or a value made of terms.
fn structured(name: &str) -> Value {
    let context = &mut default_context();
    let x = term("x");
    let positive_x = compared("x", Relation::Gt, "0");
    let value = match name {
        "divrem" => {
            return value_of(name, DivremAnswer::from_parts(x, term("1")));
        }
        "gcdex" => {
            let answer = GcdexAnswer::from_parts(term("-1"), term("1"), term("1"));
            return value_of(name, answer);
        }
        "function-value" => {
            let nonzero = compared("x", Relation::Ne, "0");
            let function = FunctionValue::new(term("log(x)"), nonzero, positive(&["x"]), context);
            return value_of(name, function.unwrap());
        }
        "query" => {
            let nonzero = compared("x", Relation::Ne, "0");
            let scope = positive(&["y", "x"]);
            let answer = QueryAnswer::new(Truth::Unknown, Evidence::Unknown, Some(nonzero), scope);
            return value_of(name, answer.unwrap());
        }
        "series" => return series_value(&term("exp(x)"), Assumptions::new(), 2),
        "truth" => return truth(true),
        "evidence" => return value_of(name, Evidence::Proved),
        "term" | "symbol" => Ok(x),
        "constant" => Term::constant("pi", context),
        "algebraic-constant" => Term::from_real_algebraic(&real_root(&CUBIC, 0), context),
        "complex-algebraic-constant" => Term::from_complex_algebraic(&root(&CUBIC, 1), context),
        "call" => Ok(term("sin(x)")),
        "piecewise" => Term::piecewise(&positive_x, &x, &term("0"), context),
        "formal-call" => Term::derivative(&term("sin(x)"), "x", &term("2"), context),
        "power" => Ok(term("x^(-2)")),
        "product" => Ok(term("2*x*y")),
        "sum" => Ok(term("3 + x + 2*y")),
        "condition" => {
            let integer = Term::property("integer", &x, context).unwrap();
            Term::and(&[positive_x, integer], context)
        }
        _ => panic!("no term {name}"),
    };
    value_of(name, value.unwrap())
}

/// A numerical value.
fn numeric(name: &str) -> Value {
    let context = &mut default_context();
    let half = Rational::new(1_i64.into(), 2_i64.into(), context).unwrap();
    let mut ball = |lower: i64, upper: i64, bits| {
        let (lower, upper) = (Rational::from(lower), Rational::from(upper));
        RealBall::from_bounds(&lower, &upper, bits, context).unwrap()
    };
    let (unit, left) = (ball(0, 1, 64), ball(-2, 0, 60));
    let method = NumericMethod::Ball;
    match name {
        "precision" => {
            let settings = Precision::new(40, Rounding::NearestEven, context).unwrap();
            let settings = settings.with_tolerances(&Rational::from(0_i64), &half, context);
            let settings = settings.unwrap().with_guard_bits(8, 16, context).unwrap();
            value_of(name, settings.with_max_iterations(100, context).unwrap())
        }
        "real-ball" => {
            let answer = RealBallAnswer::new(unit, Guarantee::Certified, 53, 64, method);
            value_of(name, answer)
        }
        "complex-ball" => {
            let ball = ComplexBall::new(&unit, &left, context).unwrap();
            let answer = ComplexBallAnswer::new(ball, Guarantee::Estimated, 53, 64, method);
            value_of(name, answer)
        }
        "rounded-real" => {
            let rounding = Rounding::NearestEven;
            value_of(
                name,
                RoundedReal::from_fields(half, 53, rounding, Ordering::Less),
            )
        }
        _ => panic!("no numerical value {name}"),
    }
}

/// A string, a container or an iterator.
fn collection(name: &str) -> Value {
    let pair = [number(1, 2), truth(true)];
    let products = choices(EnumerationKind::Product, &[ints(&[1, 2]), ints(&[3])], 0);
    let three = [ints(&[1, 2, 3])];
    let one_seven = zip(&elements(&ints(&[1])), &elements(&ints(&[7])));
    let two_one = zip(&elements(&ints(&[1, 2])), &elements(&ints(&[7])));
    let counted = zip(&range(0, 3, 1), &counter(0, 1));
    match name {
        "text" => text("a\u{E9}"),
        "list" => list(&pair),
        "tuple" => tuple(&pair),
        "record" => record(&[("a", text("x")), ("B", int(1))]),
        "map" => map(&[
            (key("a"), truth(true)),
            (MapKey::Integer(1_i64.into()), int(2)),
            (MapKey::Bool(false), int(1)),
        ]),
        "iterator" => valued(after(1, &elements(&ints(&[1, 2])))),
        "iterator-range" => valued(range(0, 2, 1)),
        "iterator-counter" => valued(counter(0, 1)),
        "iterator-zip" => valued(counted),
        "iterator-product" => valued(products),
        "iterator-repeat" => valued(repeat(&text("a"))),
        "iterator-permutation" => valued(choices(EnumerationKind::Permutation, &three, 2)),
        "iterator-combination" => {
            valued(after(1, &choices(EnumerationKind::Combination, &three, 2)))
        }
        "iterator-product-finished" => valued(after(2, &products)),
        "iterator-product-without-sources" => valued(choices(EnumerationKind::Product, &[], 0)),
        "iterator-zip-waiting" => valued(after(1, &one_seven)),
        "iterator-zip-nested" => valued(zip(&counted, &repeat(&text("a")))),
        "iterator-zip-finished-waiting" => valued(after(4, &two_one)),
        "iterator-map" => valued(mapped(&range(0, 2, 1), &function("fn id(x) = x", &[]))),
        "iterator-filter" => {
            let accept = function("fn ok(x) := { k }", &[("k", &truth(true))]);
            valued(filtered(&counter(0, 1), &accept))
        }
        "user-function" => function("fn f(x) = a*x^2", &[("a", &number(1, 2))]),
        "program" => program_value("{ let s = 0; for k in [1, 2] do { let s = s + k }; s }"),
        "function-with-functions" => {
            let h = function("fn h(z) = z", &[]);
            let source = "fn f() := { fn g(y) = y*pi; return call h(call g(2)) }";
            function(source, &[("h", &h), ("l", &list(std::slice::from_ref(&h)))])
        }
        "program-with-commands" => program_value(
            "{ if run col-contains({\"a\": 1}, \"a\") then { run col-field(r, a) } else { \"b\" } }",
        ),
        "text-empty" => text(""),
        "list-empty" => list(&[]),
        "tuple-empty" => tuple(&[]),
        "record-empty" => record(&[]),
        "map-empty" => map(&[]),
        "list-of-map-of-record" => {
            let inner = record(&[("b", truth(true))]);
            list(&[map(&[(key("a"), inner)])])
        }
        "cursor-over-iterator" => valued(elements(&list(&[valued(counter(0, 1))]))),
        "map-of-polynomial" => map(&[(MapKey::Integer(1_i64.into()), polynomial("polynomial"))]),
        "lists-of-depth-128" => in_lists(128, text("")),
        "lists-and-repeats-of-depth-128" => {
            (0..64).fold(text(""), |value, _| list(&[valued(repeat(&value))]))
        }
        _ => panic!("no seed value {name}"),
    }
}

/// The value of the valid seed `name`.
fn seed_value(name: &str) -> Value {
    match name {
        "number" => number(-7, 2),
        "binary64" => binary64(0x3FF8_0000_0000_0000),
        "random-stream" => stream(300, &[0, 7]),
        "random-stream-of-greatest-numbers" => stream(u64::MAX, &[u64::MAX]),
        "precision" | "real-ball" | "complex-ball" | "rounded-real" => numeric(name),
        "assumption-scope" => value_of(name, positive(&["y", "x"])),
        "term"
        | "divrem"
        | "gcdex"
        | "function-value"
        | "query"
        | "series"
        | "constant"
        | "algebraic-constant"
        | "complex-algebraic-constant"
        | "symbol"
        | "call"
        | "piecewise"
        | "formal-call"
        | "power"
        | "product"
        | "sum"
        | "condition"
        | "truth"
        | "evidence" => structured(name),
        "squarefree"
        | "roots"
        | "root-count"
        | "factorization"
        | "partial-fractions"
        | "rational-function"
        | "multivariate-ring"
        | "multivariate-polynomial"
        | "multivariate-division"
        | "multivariate-factorization"
        | "real-algebraic"
        | "complex-algebraic"
        | "complex-roots"
        | "real-set"
        | "relation"
        | "number-field"
        | "field-element" => answer(name),
        "polynomial"
        | "polynomial-prime-field"
        | "polynomial-number-field"
        | "polynomial-integers"
        | "polynomial-residue-ring" => polynomial(name),
        _ => collection(name),
    }
}

// ---------------------------------------------------------------------------
// The table

/// The rows of the table: the name, the expected result, and the bytes, whose
/// fields are written with a letter in front and brackets between them.
fn rows() -> Vec<(&'static str, &'static str, Vec<u8>)> {
    let rows = SEEDS.lines().skip(1).map(|line| {
        let columns: Vec<&str> = line.split('\t').collect();
        let [name, _, _, expected, fields] = columns[..] else {
            panic!("a row without five columns: {line}");
        };
        let digits = fields
            .split_whitespace()
            .map(|word| word.trim_start_matches(['t', 'c', 'n', 'l']))
            .filter(|word| !matches!(*word, "-" | "[" | "]" | "|" | "(" | ")" | "{" | "}"))
            .collect::<String>();
        let pairs: Vec<&str> = (0..digits.len())
            .step_by(2)
            .map(|at| &digits[at..at + 2])
            .collect();
        (name, expected, hex(&pairs.join(" ")))
    });
    rows.collect()
}

fn spelled(bytes: &[u8]) -> String {
    let pairs: Vec<String> = bytes.iter().map(|byte| format!("{byte:02X}")).collect();
    pairs.join(" ")
}

#[test]
fn every_valid_seed_is_the_encoding_of_its_value() {
    let rows = rows();
    let valid: Vec<_> = rows.iter().filter(|row| row.1 == "ok").collect();
    assert_eq!(valid.len(), 84);
    let mut wrong = String::new();
    for (name, _, bytes) in valid {
        let value = seed_value(name);
        let expected = encoded(&value);
        if expected != *bytes {
            let (expected, found) = (spelled(&expected), spelled(bytes));
            wrong += &format!("{name}\n  encoder: {expected}\n  table:   {found}\n");
            continue;
        }
        let context = &mut default_context();
        assert!(decoded(bytes).stored_eq(&value, context).unwrap(), "{name}");
    }
    assert!(wrong.is_empty(), "seeds with other bytes:\n{wrong}");
}

#[test]
fn every_malformed_seed_fails_with_the_error_of_its_row() {
    let rows = rows();
    let malformed: Vec<_> = rows.iter().filter(|row| row.1 != "ok").collect();
    assert_eq!(malformed.len(), 66);
    let mut wrong = String::new();
    for (name, expected, bytes) in malformed {
        let found = match decode_value(bytes, &mut default_context()) {
            Ok(value) => format!("{value:?}"),
            Err(error) => match error.kind() {
                ErrorKind::Fault(kind) => format!("{kind:?}"),
                kind => format!("{kind:?}"),
            },
        };
        if found != *expected {
            wrong += &format!("{name}: {found} instead of {expected}\n");
        }
    }
    assert!(wrong.is_empty(), "seeds with other results:\n{wrong}");
}
