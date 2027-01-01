//! Unit tests of the payloads that the numerical values, the number fields, the
//! results of the algebra and root operations and the assumption scopes are: the
//! display text of each kind, its charge, the two equalities, and the storage
//! costs of the contracts of the results, summed by hand.

use super::tests::{atom_of, check_equality, make_context, term_of};
use super::{List, Value};
use crate::algebra::{
    Factorization, MultivariateDivision, MultivariateFactorization, PartialFractions,
    RationalFunction, SquarefreeDecomposition, factor_multivariate, factor_univariate,
    multivariate_divide, partial_fractions, yun_squarefree,
};
use crate::coefficient::{NumberField, Rationals};
use crate::command::{ComplexBallAnswer, MultivariatePolynomialAnswer, RealBallAnswer};
use crate::context::{Storage, StorageCost};
use crate::multivariate::{MonomialOrder, MultivariatePolynomial, MultivariateRing};
use crate::number::{Integer, Rational};
use crate::numerical::{ComplexBall, NumericMethod, Precision, RealBall, Rounding, round_rational};
use crate::polynomial::{Polynomial, PolynomialRing};
use crate::random::RandomStream;
use crate::real_roots::{
    ComplexRoots, FieldElement, RealRoots, isolate_complex_roots, isolate_real_roots,
};
use crate::real_sets::solve_condition;
use crate::syntax::parse_scope;
use crate::term::{Relation, Term};
use crate::{Context, ErrorKind, Guarantee, LimitField, LimitId, Limits, Settled, Truth};

fn default_context() -> Context {
    make_context(Limits::new())
}

fn fraction(numerator: i64, denominator: i64) -> Rational {
    let parts = (Integer::from(numerator), Integer::from(denominator));
    Rational::new(parts.0, parts.1, &mut default_context()).unwrap()
}

/// The ring $\mathbb{Q}[x]$ in the variable `name`.
fn ring(name: &str) -> PolynomialRing<Rationals> {
    PolynomialRing::new(Rationals, name, &mut default_context()).unwrap()
}

/// The polynomial of `ring` that `source` spells.
fn poly(ring: &PolynomialRing<Rationals>, source: &str) -> Polynomial<Rationals> {
    let term = term_of(source);
    ring.expand(&term, &mut default_context()).unwrap()
}

fn settled<T>(result: Settled<T>) -> T {
    match result {
        Settled::Value(value) => value,
        _ => panic!("the search gave up"),
    }
}

fn squarefree(name: &str, source: &str) -> SquarefreeDecomposition {
    let ring = ring(name);
    yun_squarefree(&ring, &poly(&ring, source), &mut default_context()).unwrap()
}

fn factorization(name: &str, source: &str) -> Factorization {
    let ring = ring(name);
    let factors = factor_univariate(&ring, &poly(&ring, source), &mut default_context());
    settled(factors.unwrap())
}

fn rational_function(name: &str, source: &str) -> RationalFunction {
    let term = term_of(source);
    RationalFunction::from_term(&ring(name), &term, &mut default_context()).unwrap()
}

fn fractions(name: &str, source: &str) -> PartialFractions {
    let function = rational_function(name, source);
    settled(partial_fractions(&function, &mut default_context()).unwrap())
}

fn real_roots(name: &str, source: &str) -> RealRoots {
    let ring = ring(name);
    isolate_real_roots(&ring, &poly(&ring, source), &mut default_context()).unwrap()
}

fn complex_roots(name: &str, source: &str) -> ComplexRoots {
    let ring = ring(name);
    isolate_complex_roots(&ring, &poly(&ring, source), &mut default_context()).unwrap()
}

/// The ring $\mathbb{Q}[x, yy]$ under the lexicographic order.
fn plane() -> MultivariateRing<Rationals> {
    let context = &mut default_context();
    MultivariateRing::new(Rationals, &["x", "yy"], MonomialOrder::Lex, context).unwrap()
}

/// The polynomial of [`plane`] that `source` spells.
fn flat(source: &str) -> MultivariatePolynomial<Rationals> {
    let term = term_of(source);
    plane().expand(&term, &mut default_context()).unwrap()
}

fn division(dividend: &str, divisors: &[&str]) -> MultivariateDivision {
    let divisors: Vec<_> = divisors.iter().map(|source| flat(source)).collect();
    let context = &mut default_context();
    multivariate_divide(&plane(), &flat(dividend), &divisors, context).unwrap()
}

fn factors(source: &str) -> MultivariateFactorization {
    factor_multivariate(&plane(), &flat(source), &mut default_context()).unwrap()
}

/// The polynomial that `source` spells as the answer of an operation.
fn flat_answer(source: &str) -> MultivariatePolynomialAnswer {
    MultivariatePolynomialAnswer::new(plane(), flat(source))
}

fn unit_ball(upper: i64) -> RealBall {
    let (lower, upper) = (fraction(0, 1), fraction(upper, 1));
    RealBall::from_bounds(&lower, &upper, 64, &mut default_context()).unwrap()
}

fn pick<T>(other: bool, first: T, second: T) -> T {
    if other { second } else { first }
}

/// The first or, when `other` says so, the second example of the kind `name`,
/// built anew by every call.
fn example(name: &str, other: bool) -> Value {
    let context = &mut default_context();
    let (guarantee, method) = (Guarantee::Certified, NumericMethod::Ball);
    // The solutions of `left` in the relation to `right`.
    let solve = |left: &str, relation, right: &str| {
        let context = &mut default_context();
        let (left, right) = (term_of(left), term_of(right));
        let condition = Term::comparison(relation, &left, &right, context).unwrap();
        solve_condition(&condition, "x", context).unwrap()
    };
    match name {
        "precision" => {
            let rounding = pick(other, Rounding::NearestEven, Rounding::Down);
            let precision = Precision::new(40, rounding, context).unwrap();
            let tolerances = (fraction(0, 1), fraction(1, 2));
            let precision = precision.with_tolerances(&tolerances.0, &tolerances.1, context);
            atom_of(name, precision.unwrap())
        }
        "real-ball" => {
            let ball = unit_ball(pick(other, 1, 2));
            atom_of(name, RealBallAnswer::new(ball, guarantee, 53, 64, method))
        }
        "complex-ball" => {
            let ball = ComplexBall::new(&unit_ball(1), &unit_ball(pick(other, 2, 3)), context);
            let ball = ball.unwrap();
            let answer = ComplexBallAnswer::new(ball, guarantee, 53, 64, method);
            atom_of(name, answer)
        }
        "rounded-real" => {
            let value = fraction(pick(other, 1, 2), 3);
            let rounded = round_rational(&value, 2, Rounding::NearestEven, context);
            atom_of(name, rounded.unwrap())
        }
        "number-field" | "field-element" => {
            let minimal = factorization("x", "x^2 - 2");
            let certificate = minimal.factors()[0].certificate();
            let field = match other {
                false => NumberField::with_embedding(certificate, 0, context),
                true => NumberField::new(certificate, context),
            };
            let field = field.unwrap();
            if name == "number-field" {
                return atom_of(name, field);
            }
            let element = field.generator(context).unwrap();
            atom_of(name, FieldElement::new(field, element, context).unwrap())
        }
        "squarefree" => atom_of(
            name,
            squarefree("x", pick(other, "2*x*(x + 1)^2", "2*x*(x + 1)")),
        ),
        "factorization" => {
            let source = pick(other, "3*(x - 1)^2*(x^2 + 1)", "3*(x - 1)*(x^2 + 1)");
            atom_of(name, factorization("x", source))
        }
        "partial-fractions" => {
            let source = pick(other, "x + 1/(x^2 - 1)", "x + 2/(x^2 - 1)");
            atom_of(name, fractions("x", source))
        }
        "rational-function" => {
            // The second one is the same quotient under one more condition.
            let source = pick(other, "x/(x + 1)", "x*(x - 2)/((x + 1)*(x - 2))");
            atom_of(name, rational_function("x", source))
        }
        "multivariate-ring" => {
            let order = pick(other, MonomialOrder::Lex, MonomialOrder::GradedLex);
            let ring = MultivariateRing::new(Rationals, &["x", "yy"], order, context);
            atom_of(name, ring.unwrap())
        }
        "multivariate-polynomial" => atom_of(
            name,
            flat_answer(pick(other, "x*yy - 2*yy^2", "x*yy - 3*yy^2")),
        ),
        "multivariate-division" => {
            let quotient = division("x^2*yy + yy", &[pick(other, "x", "yy"), "yy^2"]);
            atom_of(name, quotient)
        }
        "multivariate-factorization" => {
            atom_of(name, factors(pick(other, "2*(x + yy)^2*x", "2*(x + yy)*x")))
        }
        "roots" => {
            let roots = real_roots("x", "(x - 1)^2*(x^2 - 2)");
            // The same roots with other isolating intervals.
            let refined = roots.refine(&fraction(1, 1000), context).unwrap();
            atom_of(name, pick(other, roots, refined))
        }
        "root-count" => {
            let source = pick(other, "(x - 1)^2*(x^2 - 2)", "(x - 1)*(x^2 - 2)");
            atom_of(name, real_roots("x", source).count())
        }
        "complex-roots" => {
            let source = pick(other, "(x - 1)^2*(x^2 + 1)", "(x - 1)^2*(x^2 + 2)");
            atom_of(name, complex_roots("x", source))
        }
        "real-set" => {
            let relation = pick(other, Relation::Gt, Relation::Ge);
            let relation = solve("x^2", relation, "1");
            atom_of(name, relation.solutions().clone())
        }
        "relation" => {
            let left = pick(other, "sin(x)", "2*sin(x)");
            atom_of(name, solve(left, Relation::Gt, "0"))
        }
        "assumption-scope" => {
            let source = pick(
                other,
                "y: !real, x: positive & !integer",
                "y: !real, x: positive",
            );
            atom_of(name, parse_scope(source, context).unwrap())
        }
        "random-stream" => {
            let stream = RandomStream::from_key_bytes([0xA5; 32]);
            let stream = stream.fork(pick(other, 1, 2), context).unwrap();
            atom_of(name, stream.next_block(context).unwrap().stream)
        }
        _ => panic!("no example of the kind {name}"),
    }
}

/// Checks the display `text` of the first example of the kind `name`: written
/// within its exact length, refused with one byte less, and the same inside a
/// list; and the equality of a value built again and of the second example,
/// whose equality of values is `different`.
fn check_payload(name: &str, text: &str, different: Truth) {
    let value = example(name, false);
    let length = text.len() as u64;
    let mut exact = make_context(Limits::new().with_max_output_bytes(length));
    assert_eq!(value.display(&mut exact).unwrap(), text);
    assert_eq!(exact.output_used(), length);
    let mut tight = make_context(Limits::new().with_max_output_bytes(length - 1));
    let error = value.display(&mut tight).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::ResourceLimit);
    let field = LimitId::Field(LimitField::OutputBytes);
    assert_eq!(error.exceeded().unwrap().id(), &field);

    let context = &mut default_context();
    let list = List::from_values(&[value.clone(), value.clone()], context).unwrap();
    let list = Value::from_list(list, context).unwrap();
    let listed = list.display(context).unwrap();
    assert_eq!(listed, format!("list({text}, {text})"));

    let (copy, other) = (example(name, false), example(name, true));
    check_equality(&value, &copy, &other, different);
    assert_eq!(value.storage(), copy.storage());
}

macro_rules! payload_tests {
    ($($test:ident: $kind:literal, $text:expr, $different:expr;)*) => {
        $(
        #[test]
        fn $test() {
            check_payload($kind, $text, $different);
        }
        )*
    };
}

payload_tests! {
    a_precision_is_a_payload: "precision",
        "bits: 40; rounding: nearest; abs: 0; rel: 1/2; guards: 16..256; iterations: 4096", Truth::False;
    a_real_ball_is_a_payload: "real-ball",
        "[0, 1]; guarantee: certified; bits: 53; working_bits: 64; method: ball", Truth::Unknown;
    a_complex_ball_is_a_payload: "complex-ball",
        "([0, 1], [0, 2]); guarantee: certified; bits: 53; working_bits: 64; method: ball", Truth::Unknown;
    a_rounded_real_is_a_payload: "rounded-real",
        "3/8; bits: 2; rounding: nearest; relation: Greater", Truth::False;
    a_number_field_is_a_payload: "number-field",
        "field(-2 + x^2, 0)", Truth::False;
    a_field_element_is_a_payload: "field-element",
        "field_element(field(-2 + x^2, 0), a)", Truth::False;
    a_squarefree_decomposition_is_a_payload: "squarefree",
        "2*(x)*(1 + x)^2", Truth::False;
    a_factorization_is_a_payload: "factorization",
        "3*(-1 + x)^2*(1 + x^2)", Truth::False;
    partial_fractions_are_a_payload: "partial-fractions",
        "polynomial: x; terms: (1/2)/(-1 + x)^1, (-1/2)/(1 + x)^1", Truth::False;
    a_rational_function_is_a_payload: "rational-function",
        "(x)/(1 + x)", Truth::False;
    a_multivariate_ring_is_a_payload: "multivariate-ring",
        "Q[x,yy]; order: lex", Truth::False;
    a_multivariate_polynomial_is_a_payload: "multivariate-polynomial",
        "x*yy - 2*yy^2", Truth::False;
    a_multivariate_division_is_a_payload: "multivariate-division",
        "quotients: [x*yy; 0]; remainder: yy", Truth::False;
    a_multivariate_factorization_is_a_payload: "multivariate-factorization",
        "ring: Q[x,yy]; order: lex; coefficient: 2; factors: (x)^1, (x + yy)^2", Truth::False;
    a_list_of_real_roots_is_a_payload: "roots",
        "root(-2 + x^2, (-2, -1)); multiplicity: 1; 1; multiplicity: 2; root(-2 + x^2, (5/4, 3/2)); multiplicity: 1", Truth::Unknown;
    a_root_count_is_a_payload: "root-count",
        "distinct: 3; with multiplicity: 4", Truth::False;
    a_list_of_complex_roots_is_a_payload: "complex-roots",
        "croot(1 + x^2, 0); multiplicity: 1; croot(1 + x^2, 1); multiplicity: 1; 1; multiplicity: 2", Truth::False;
    a_real_set_is_a_payload: "real-set",
        "union(Iio(-1), Ioi(1))", Truth::False;
    a_relation_is_a_payload: "relation",
        "completeness=unsolved; solutions=union(); domain=reals(); residual=sin(x) > 0", Truth::Unknown;
    a_random_stream_is_a_payload: "random-stream",
        "random-stream(chacha20, key=0x6d45af738e0186eddce04cbd0e0cf176b14ddf59a8e56d8d58ea3b0aaa1816eb, counter=1, path=[1])", Truth::False;
    a_scope_is_a_payload: "assumption-scope",
        "x: positive, x: !integer, y: !real", Truth::False;
}

#[test]
fn a_number_field_without_an_embedding_has_a_text() {
    let context = &mut default_context();
    let field = example("number-field", true).display(context).unwrap();
    assert_eq!(field, "field(-2 + x^2)");
    let element = example("field-element", true).display(context).unwrap();
    assert_eq!(element, "field_element(field(-2 + x^2), a)");
}

#[test]
fn two_quotients_with_different_conditions_are_different_values_with_one_text() {
    let context = &mut default_context();
    let [first, second] = [false, true].map(|other| example("rational-function", other));
    let text = first.display(context).unwrap();
    assert_eq!(second.display(context).unwrap(), text);
    assert!(!first.stored_eq(&second, context).unwrap());
}

#[test]
fn a_comparison_reads_every_part_of_a_result() {
    let context = &mut default_context();
    let mut differ = |left: Value, right: Value| {
        assert!(!left.stored_eq(&right, context).unwrap(), "{left:?}");
        assert!(!right.stored_eq(&left, context).unwrap(), "{left:?}");
    };
    // The variable, the constant, the number of factors and a factor.
    let source = "2*x*(x + 1)^2";
    for (name, other) in [
        ("y", "2*y*(y + 1)^2"),
        ("x", "3*x*(x + 1)^2"),
        ("x", "2*(x + 1)^2"),
        ("x", "2*x*(x + 2)^2"),
    ] {
        let [left, right] = [("x", source), (name, other)];
        differ(
            atom_of("squarefree", squarefree(left.0, left.1)),
            atom_of("squarefree", squarefree(right.0, right.1)),
        );
        differ(
            atom_of("factorization", factorization(left.0, left.1)),
            atom_of("factorization", factorization(right.0, right.1)),
        );
    }
    // The polynomial part, a power, a base and a condition.
    let parts = |source| atom_of("partial-fractions", fractions("x", source));
    let source = "x + 1/(x - 1)^2";
    for other in [
        "x + 1 + 1/(x - 1)^2",
        "x + 1/(x - 1)",
        "x + 1/(x - 2)^2",
        "x + 1/(x - 1)^2 + x/x - 1",
    ] {
        differ(parts(source), parts(other));
    }
    // The ring, the divisors and the remainder.
    let quotient = |dividend, divisors| {
        let quotient = division(dividend, divisors);
        atom_of("multivariate-division", quotient)
    };
    differ(quotient("x", &["yy"]), quotient("x", &["yy", "yy^2"]));
    differ(quotient("x", &["yy"]), quotient("x + 1", &["yy"]));
    let factored = |source| atom_of("multivariate-factorization", factors(source));
    differ(factored("2*x*yy"), factored("3*x*yy"));
    differ(factored("2*x*yy"), factored("2*x*(yy + 1)"));
    // The variable, a rational root and an interval of real roots.
    let roots = |name, source| atom_of("roots", real_roots(name, source));
    differ(roots("x", "x^2 - 1"), roots("y", "y^2 - 1"));
    differ(roots("x", "x - 1"), roots("x", "x - 2"));
    differ(roots("x", "x^2 - 2"), roots("x", "x^2 - 3"));
    let complex = |name, source| atom_of("complex-roots", complex_roots(name, source));
    differ(complex("x", "x^2 + 1"), complex("y", "y^2 + 1"));
    differ(complex("x", "x - 1"), complex("x", "x^2 - 1"));
}

// ---------------------------------------------------------------------------
// The storage costs

fn sum(parts: &[Storage]) -> Storage {
    parts.iter().fold(Storage::ZERO, |sum, part| {
        Storage::new(sum.nodes + part.nodes, sum.bytes + part.bytes)
    })
}

/// The cost of the number `value`, a multiplicity or a power.
fn count(value: u64) -> Storage {
    let bits = (0..64).filter(|shift| value >> shift != 0).count() as u64;
    Storage::new(1, bits + 4)
}

/// A name of 5 bytes, which no other part of a cost has.
const NAME: &str = "alpha";

/// The cost of the polynomial in [`NAME`] that `source` spells.
fn cost_of(source: &str) -> Storage {
    ring(NAME).storage(&poly(&ring(NAME), source))
}

#[test]
fn squarefree_decompositions_and_factorizations_cost_their_constant_and_factors() {
    let parts = [
        fraction(3, 2).storage(),
        cost_of("alpha"),
        count(1),
        cost_of("alpha + 1"),
        count(5),
    ];
    let source = "3/2*alpha*(alpha + 1)^5";
    assert_eq!(squarefree(NAME, source).storage(), sum(&parts));
    assert_eq!(factorization(NAME, source).storage(), sum(&parts));
    // (1, 7) for 3/2, (3, 14) and (1, 5) for the first factor, and (5, 23) and
    // (1, 7) for the second one.
    assert_eq!(sum(&parts), Storage::new(11, 56));
    for (constant, cost) in [("0", (1, 4 + 5)), ("-7", (1, 7 + 5))] {
        let cost = Storage::new(cost.0, cost.1);
        assert_eq!(squarefree(NAME, constant).storage(), cost);
        assert_eq!(factorization(NAME, constant).storage(), cost);
    }
}

#[test]
fn rational_functions_cost_their_fraction_and_conditions() {
    let function = rational_function(NAME, "alpha*(alpha - 2)/((alpha + 1)*(alpha - 2))");
    let parts = [
        cost_of("alpha"),
        cost_of("alpha + 1"),
        cost_of("alpha - 2"),
        cost_of("alpha + 1"),
    ];
    assert_eq!(function.storage(), sum(&parts));
    let constant = rational_function(NAME, "0");
    assert_eq!(constant.storage(), sum(&[cost_of("0"), cost_of("1")]));
}

#[test]
fn partial_fractions_cost_their_parts() {
    let source = "alpha + 1/(alpha - 1)^3 + 2/(alpha + 1)";
    let decomposition = fractions(NAME, source);
    let conditions = decomposition.conditions().iter();
    let conditions: Vec<_> = conditions.map(|each| ring(NAME).storage(each)).collect();
    assert!(!conditions.is_empty());
    let parts = [
        cost_of("alpha"),
        cost_of("1"),
        cost_of("alpha - 1"),
        count(3),
        cost_of("2"),
        cost_of("alpha + 1"),
        count(1),
        sum(&conditions),
    ];
    assert_eq!(decomposition.storage(), sum(&parts));
    // Only the polynomial part, and nothing at all, which charges the name.
    let polynomial = fractions(NAME, "alpha^2");
    assert_eq!(polynomial.storage(), cost_of("alpha^2"));
    let empty = fractions(NAME, "0");
    assert_eq!(empty.storage(), Storage::new(1, 4 + 5));
    // A condition has the name.
    let removed = fractions(NAME, "alpha - alpha^2/alpha");
    assert_eq!(removed.storage(), sum(&[cost_of("0"), cost_of("alpha")]));
}

#[test]
fn multivariate_results_cost_their_variables_and_polynomials() {
    let cost = |source: &str| plane().storage(&flat(source));
    // The names `x` and `yy`.
    let names = Storage::new(2, 3);
    assert_eq!(
        StorageCost::storage(&plane()),
        sum(&[names, Storage::new(1, 1)])
    );
    let context = &mut default_context();
    let point = MultivariateRing::new(Rationals, &[], MonomialOrder::Lex, context).unwrap();
    assert_eq!(StorageCost::storage(&point), Storage::new(1, 1));

    for source in ["x*yy - 2*yy^2", "3", "0"] {
        let parts = [names, cost(source)];
        assert_eq!(flat_answer(source).storage(), sum(&parts), "{source}");
    }

    let quotient = division("x^2*yy + yy", &["x", "yy^2"]);
    let parts = [names, cost("x*yy"), cost("0"), cost("yy")];
    assert_eq!(quotient.storage(), sum(&parts));
    let undivided = division("x + 1", &[]);
    assert_eq!(undivided.storage(), sum(&[names, cost("x + 1")]));

    let factored = factors("2*(x + yy)^3*x");
    let parts = [
        names,
        fraction(2, 1).storage(),
        cost("x"),
        count(1),
        cost("x + yy"),
        count(3),
    ];
    assert_eq!(factored.storage(), sum(&parts));
    let constant = factors("5");
    assert_eq!(constant.storage(), sum(&[names, fraction(5, 1).storage()]));
}

#[test]
fn root_lists_and_counts_cost_what_their_methods_say() {
    let real = real_roots(NAME, "(alpha - 1)^2*(alpha^2 - 2)");
    assert_eq!(StorageCost::storage(&real), real.storage());
    let entries = real.roots().iter().map(|root| {
        let (lower, upper) = root.interval();
        let own = sum(&[count(root.multiplicity()), lower.storage(), upper.storage()]);
        match root.defining_polynomial() {
            // The name of the variable is charged once, by the list.
            Some(polynomial) => sum(&[own, polynomial.storage_in(0)]),
            None => own,
        }
    });
    let entries: Vec<_> = entries.collect();
    assert_eq!(entries.len(), 3);
    let cost = sum(&[Storage::new(1, 5), sum(&entries)]);
    assert_eq!(StorageCost::storage(&real), cost);

    let complex = complex_roots(NAME, "(alpha - 1)^2*(alpha^2 + 1)");
    let entries = complex.roots().iter();
    let entries = entries.map(|root| sum(&[count(root.multiplicity()), root.value().storage()]));
    let entries: Vec<_> = entries.collect();
    let cost = sum(&[Storage::new(1, 5), sum(&entries)]);
    assert_eq!(StorageCost::storage(&complex), cost);
    assert_eq!(StorageCost::storage(&complex), complex.storage());

    // Four roots with their multiplicities and three different ones.
    assert_eq!(real.count().storage(), Storage::new(1, 3 + 2 + 8));
    let none = real_roots(NAME, "alpha^2 + 1");
    assert_eq!(StorageCost::storage(&none), Storage::new(1, 5));
    assert_eq!(StorageCost::storage(&none.count()), Storage::new(1, 8));
}

#[test]
fn enclosures_of_answers_cost_one_node_and_one_byte_and_their_endpoints() {
    let own = Storage::new(1, 1);
    let ends = [fraction(0, 1).storage(), fraction(3, 1).storage()];
    let real = sum(&[own, ends[0], ends[1]]);
    let method = NumericMethod::Ball;
    let ball = unit_ball(3);
    let answer = RealBallAnswer::new(ball.clone(), Guarantee::Certified, 53, 64, method);
    assert_eq!(answer.storage(), sum(&[own, real]));
    let ball = ComplexBall::new(&ball, &ball, &mut default_context()).unwrap();
    let answer = ComplexBallAnswer::new(ball, Guarantee::Certified, 53, 64, method);
    assert_eq!(answer.storage(), sum(&[own, real, real]));
}
