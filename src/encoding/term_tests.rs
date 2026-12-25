//! Unit tests of the encodings of terms, algebraic numbers and term results:
//! for each kind, one encoding whatever the order of construction and a round
//! trip; the byte examples of the component contract; and the rejection of the
//! payloads that no value has. Assumption scopes are tested here too, as values
//! and in the results that carry one. The tests for each kind cover the numerical
//! values, the polynomials, the number fields, the results of the algebra, the
//! roots, the sets and the relations too, whose other tests are in
//! [`numeric_tests`](super::numeric_tests),
//! [`polynomial_tests`](super::polynomial_tests) and
//! [`answer_tests`](super::answer_tests). The limits are tested in
//! [`term_boundary_tests`](super::term_boundary_tests).

use super::fields::CostMeter;
use super::payload::{read_leaf, read_scope};
use super::terms::read_identity;
use super::tests::{
    assert_rejected, assert_same, context_with, decoded, default_context, encoded, exceeded_field,
    fault,
};
use super::*;
use super::{answer_tests, numeric_tests, polynomial_tests};
use crate::assumptions::{Assumptions, Property};
use crate::coefficient::Rationals;
use crate::command::{DivremAnswer, GcdexAnswer, QueryAnswer};
use crate::context::Storage;
use crate::functions::{FunctionValue, SeriesExpansion};
use crate::polynomial::{Polynomial, PolynomialRing};
use crate::real_roots::{ComplexAlgebraic, RealAlgebraic};
use crate::term::Relation;
use crate::value::{AtomPayload, find_kind, truth_from_bool};
use crate::{Evidence, Limits, Truth, parse};

/// The bytes written as pairs of hexadecimal digits.
pub(super) fn hex(text: &str) -> Vec<u8> {
    text.split_whitespace()
        .map(|byte| u8::from_str_radix(byte, 16).unwrap())
        .collect()
}

pub(super) fn term(source: &str) -> Term {
    parse(source, &mut default_context()).unwrap()
}

/// `payload` as a value of the kind `name`.
pub(super) fn value_of<T: AtomPayload>(name: &str, payload: T) -> Value {
    let kind = find_kind(name).unwrap();
    Value::from_atom(kind, payload, &mut default_context()).unwrap()
}

fn compared(left: &str, relation: Relation, right: &str) -> Term {
    Term::comparison(relation, &term(left), &term(right), &mut default_context()).unwrap()
}

fn holds(property: &str, operand: &str) -> Term {
    Term::property(property, &term(operand), &mut default_context()).unwrap()
}

fn truth_term(value: bool) -> Term {
    Term::truth(value, &mut default_context()).unwrap()
}

fn substitution(target: &str, bindings: &[(&str, &str)]) -> Term {
    let bindings: Vec<(&str, Term)> = bindings.iter().map(|(n, v)| (*n, term(v))).collect();
    Term::substitute(&term(target), &bindings, &mut default_context()).unwrap()
}

/// The polynomial with these `(degree, coefficient)` pairs, added in this
/// order.
pub(super) fn polynomial(pairs: &[(u64, i64)]) -> Polynomial<Rationals> {
    let context = &mut default_context();
    let ring = PolynomialRing::new(Rationals, "x", context).unwrap();
    let x = ring.generator(context).unwrap();
    let mut sum = ring.zero(context).unwrap();
    for (degree, coefficient) in pairs {
        let power = ring.power(&x, *degree, context).unwrap();
        let coefficient = ring
            .constant(&Rational::from(*coefficient), context)
            .unwrap();
        let monomial = ring.multiply(&coefficient, &power, context).unwrap();
        sum = ring.add(&sum, &monomial, context).unwrap();
    }
    sum
}

/// The real root `index` of the polynomial of `pairs`.
pub(super) fn real_root(pairs: &[(u64, i64)], index: u64) -> RealAlgebraic {
    RealAlgebraic::from_root(&polynomial(pairs), index, &mut default_context()).unwrap()
}

/// The root `index` of all roots of the polynomial of `pairs`.
pub(super) fn root(pairs: &[(u64, i64)], index: u64) -> ComplexAlgebraic {
    ComplexAlgebraic::from_root(&polynomial(pairs), index, &mut default_context()).unwrap()
}

fn real_constant(pairs: &[(u64, i64)], index: u64) -> Term {
    let number = real_root(pairs, index);
    Term::from_real_algebraic(&number, &mut default_context()).unwrap()
}

fn complex_constant(pairs: &[(u64, i64)], index: u64) -> Term {
    Term::from_complex_algebraic(&root(pairs, index), &mut default_context()).unwrap()
}

/// The scope with these properties, assumed in this order.
fn scope(properties: &[(&str, Property)]) -> Assumptions {
    let context = &mut default_context();
    let mut scope = Assumptions::new();
    for (name, property) in properties {
        scope = scope.with(name, *property, true, context).unwrap();
    }
    scope
}

fn function(source: &Term, scope: Assumptions) -> FunctionValue {
    FunctionValue::from_term(source, scope, &mut default_context()).unwrap()
}

/// The expansion of `source` in `x` at 0 to `order`.
pub(super) fn series_value(source: &Term, scope: Assumptions, order: u64) -> Value {
    let context = &mut default_context();
    let series = function(source, scope).series("x", &term("0"), order, context);
    value_of("series", series.unwrap())
}

fn query(truth: Truth, evidence: Evidence, condition: Option<Term>, scope: Assumptions) -> Value {
    value_of(
        "query",
        QueryAnswer::new(truth, evidence, condition, scope).unwrap(),
    )
}

// ---------------------------------------------------------------------------
// One encoding for each value

/// `items`, the last one first when `reversed` says so.
pub(super) fn ordered<T: Clone>(items: &[T], reversed: bool) -> Vec<T> {
    let mut items = items.to_vec();
    if reversed {
        items.reverse();
    }
    items
}

/// A value of the kind `name` whose parts are built in one of two orders. The
/// value is the same for both.
pub(super) fn built(name: &str, reversed: bool) -> Value {
    let context = &mut default_context();
    let sum = |summands: &[&str]| {
        let summands: Vec<Term> = summands.iter().map(|source| term(source)).collect();
        Term::sum(&ordered(&summands, reversed), &mut default_context()).unwrap()
    };
    let inner = sum(&["x", "2*y", "3", "sin(z)"]);
    let assumed = scope(&ordered(
        &[
            ("x", Property::Positive),
            ("n", Property::Integer),
            ("z", Property::Real),
        ],
        reversed,
    ));
    let cubic = ordered(&[(3, 1), (1, -1), (0, -1)], reversed);
    match name {
        "divrem" => {
            let quotient = sum(&["x^2", "-1*x", "1/2"]);
            let answer = DivremAnswer::from_parts(quotient, sum(&["2*x", "5"]));
            value_of(name, answer)
        }
        "gcdex" => {
            let (left, right) = (sum(&["3*x", "1"]), sum(&["x^2", "-3"]));
            let gcd = sum(&["x^2", "2*x", "-1/2"]);
            value_of(name, GcdexAnswer::from_parts(left, right, gcd))
        }
        "function-value" => value_of(name, function(&term("log(x) + y"), assumed)),
        "query" => {
            let condition = Some(compared("x", Relation::Ne, "0"));
            query(Truth::True, Evidence::Proved, condition, assumed)
        }
        "series" => series_value(&sum(&["exp(x)", "x^(-1)", "y"]), assumed, 3),
        "real-algebraic" => value_of(name, real_root(&cubic, 0)),
        "complex-algebraic" => value_of(name, root(&cubic, 1)),
        "constant" => value_of(name, Term::constant("pi", context).unwrap()),
        "algebraic-constant" => value_of(name, real_constant(&cubic, 0)),
        "complex-algebraic-constant" => value_of(name, complex_constant(&cubic, 0)),
        "symbol" => value_of(name, term("alpha_1")),
        "call" => value_of(name, Term::call("sin", &[inner], context).unwrap()),
        "piecewise" => {
            let condition = compared("x", Relation::Gt, "0");
            let term = Term::piecewise(&condition, &inner, &term("0"), context);
            value_of(name, term.unwrap())
        }
        "formal-call" => {
            let function = Term::call("sin", &[inner], context).unwrap();
            let derivative = Term::derivative(&function, "x", &term("2"), context);
            value_of(name, derivative.unwrap())
        }
        "power" => value_of(name, inner.power(-3, context).unwrap()),
        "product" => {
            let factors = ordered(&["x", "y^2", "2/3", "sin(x)"].map(term), reversed);
            value_of(name, Term::product(&factors, context).unwrap())
        }
        "condition" => {
            let operands = [
                compared("x", Relation::Gt, "0"),
                holds("integer", "x"),
                compared("y", Relation::Le, "x"),
            ];
            let term = Term::and(&ordered(&operands, reversed), context);
            value_of(name, term.unwrap())
        }
        "truth" if reversed => value_of(name, Truth::True),
        "truth" => Value::from_truth(truth_from_bool(true), context).unwrap(),
        "evidence" => value_of(name, Evidence::NumericEvidence),
        "term" | "sum" => value_of(name, inner),
        "assumption-scope" => value_of(name, assumed),
        "polynomial" | "number-field" | "field-element" => polynomial_tests::built(name, reversed),
        "complex-roots"
        | "factorization"
        | "multivariate-factorization"
        | "squarefree"
        | "partial-fractions"
        | "rational-function"
        | "multivariate-polynomial"
        | "multivariate-division"
        | "roots"
        | "real-set"
        | "relation"
        | "root-count"
        | "multivariate-ring" => answer_tests::built(name, reversed),
        _ => numeric_tests::built(name, reversed),
    }
}

/// Decodes the encoding of `value` and checks that the copy is the same value
/// with the same cost and the same encoding.
pub(super) fn check_round_trip(value: &Value) {
    let bytes = encoded(value);
    let copy = decoded(&bytes);
    assert_same(&copy, value);
    assert_eq!(copy.kind_id(), value.kind_id());
    assert_eq!(copy.storage(), value.storage());
    assert_eq!(encoded(&copy), bytes);
    // Every encoding is at most three times the cost, and its header.
    let cost = value.storage();
    assert!(bytes.len() as u64 <= 3 * (cost.nodes + cost.bytes) + 12);
}

macro_rules! kind_tests {
    ($($module:ident = $name:literal,)*) => {
        /// The kinds of this module.
        pub(super) const KINDS: [&str; 42] = [$($name),*];

        $(
        mod $module {
            use super::{assert_same, built, check_round_trip, encoded};

            #[test]
            fn two_orders_of_construction_have_one_encoding() {
                let (forward, reversed) = (built($name, false), built($name, true));
                assert_same(&forward, &reversed);
                assert_eq!(encoded(&forward), encoded(&reversed));
            }

            #[test]
            fn a_value_round_trips() {
                check_round_trip(&built($name, false));
            }
        }
        )*
    };
}

kind_tests! {
    term_kind = "term",
    divrem = "divrem",
    gcdex = "gcdex",
    function_value = "function-value",
    query_kind = "query",
    series = "series",
    real_algebraic = "real-algebraic",
    complex_algebraic = "complex-algebraic",
    constant = "constant",
    algebraic_constant = "algebraic-constant",
    complex_algebraic_constant = "complex-algebraic-constant",
    symbol = "symbol",
    call = "call",
    piecewise = "piecewise",
    formal_call = "formal-call",
    power = "power",
    product = "product",
    sum = "sum",
    condition = "condition",
    truth = "truth",
    evidence = "evidence",
    precision = "precision",
    real_ball = "real-ball",
    complex_ball = "complex-ball",
    rounded_real = "rounded-real",
    polynomial_kind = "polynomial",
    number_field = "number-field",
    field_element = "field-element",
    complex_roots = "complex-roots",
    factorization = "factorization",
    multivariate_factorization = "multivariate-factorization",
    squarefree = "squarefree",
    partial_fractions = "partial-fractions",
    rational_function = "rational-function",
    multivariate_polynomial = "multivariate-polynomial",
    multivariate_division = "multivariate-division",
    roots = "roots",
    real_set = "real-set",
    relation = "relation",
    root_count = "root-count",
    multivariate_ring = "multivariate-ring",
    assumption_scope = "assumption-scope",
}

/// A value, its encoding, and its cost in nodes and bytes where it does not
/// depend on isolating data.
type Example = (Value, &'static str, Option<(u64, u64)>);

/// The examples of the component contract.
fn examples() -> Vec<Example> {
    let context = &mut default_context();
    let positive = || scope(&[("x", Property::Positive)]);
    let nonzero = compared("x", Relation::Ne, "0");
    let cubic = [(3, 1), (1, -1), (0, -1)];
    let sine = Term::derivative(&term("sin(x)"), "x", &term("2"), context).unwrap();
    let branch = Term::piecewise(
        &compared("x", Relation::Gt, "0"),
        &term("x"),
        &term("0"),
        context,
    );
    let both = [compared("x", Relation::Gt, "0"), holds("integer", "x")];
    let logarithm = FunctionValue::new(term("log(x)"), nonzero.clone(), positive(), context);
    let gcdex = GcdexAnswer::from_parts(term("-1"), term("1"), term("1"));
    vec![
        (
            value_of("term", term("x")),
            "01 00 04 FF 1B 01 FF 78",
            Some((1, 1)),
        ),
        (
            value_of("divrem", DivremAnswer::from_parts(term("x"), term("1"))),
            "01 01 0A FF 1B 01 FF 78 17 00 01 FF 01 FF",
            Some((2, 6)),
        ),
        (
            value_of("gcdex", gcdex),
            "01 02 12 FF 17 01 01 FF 01 FF 17 00 01 FF 01 FF 17 00 01 FF 01 FF",
            Some((3, 15)),
        ),
        (
            value_of("function-value", logarithm.unwrap()),
            "01 06 1E FF 1C 03 FF 6C 6F 67 01 FF 1B 01 FF 78 22 02 01 1B 01 FF 78 17 00 FF 01 FF \
             01 FF 01 FF 78 0A",
            Some((7, 29)),
        ),
        (
            query(Truth::True, Evidence::Proved, None, positive()),
            "01 0A 11 20 07 FF 00 01 FF 01 FF 78 0A",
            Some((3, 11)),
        ),
        (
            query(
                Truth::Unknown,
                Evidence::Unknown,
                Some(nonzero),
                Assumptions::new(),
            ),
            "01 0A 12 23 0E FF 01 22 02 01 1B 01 FF 78 17 00 FF 01 FF FF",
            Some((5, 20)),
        ),
        (
            series_value(&term("exp(x)"), Assumptions::new(), 2),
            "01 0F 2F FF 01 FF 78 02 FF 1C 03 FF 65 78 70 01 FF 1B 01 FF 78 22 01 FF 17 00 FF 01 \
             FF 01 02 FF 00 FF 17 00 01 FF 01 FF 00 01 FF 17 00 01 FF 01 FF 22 01",
            Some((11, 79)),
        ),
        (
            value_of("real-algebraic", real_root(&[(2, 1), (0, -2)], 1)),
            "01 10 02 FF 01 FF FF 01 02 FF 01 FF 01 FF",
            None,
        ),
        (
            value_of("complex-algebraic", root(&[(3, 1), (0, -2)], 2)),
            "01 11 03 FF 01 FF FF 01 02 FF 01 FF 02 FF",
            None,
        ),
        (value_of("constant", term("pi")), "01 18 00", Some((1, 2))),
        (
            value_of("algebraic-constant", real_constant(&cubic, 0)),
            "01 19 03 FF 02 FF FF 01 01 FF 01 FF 01 FF 01 01 FF 01 FF FF",
            Some((1, 43)),
        ),
        (
            value_of("complex-algebraic-constant", complex_constant(&cubic, 1)),
            "01 1A 03 FF 02 FF FF 01 01 FF 01 FF 01 FF 01 01 FF 01 FF 01 FF",
            Some((1, 45)),
        ),
        (
            value_of("symbol", term("x")),
            "01 1B 01 FF 78",
            Some((1, 1)),
        ),
        (
            value_of("call", term("sin(x)")),
            "01 1C 0B FF 03 FF 73 69 6E 01 FF 1B 01 FF 78",
            Some((2, 8)),
        ),
        (
            value_of("piecewise", branch.unwrap()),
            "01 1D 15 FF 22 02 04 1B 01 FF 78 17 00 FF 01 FF 1B 01 FF 78 17 00 FF 01 FF",
            Some((6, 36)),
        ),
        (
            value_of("formal-call", sine),
            "01 1E 12 FF 00 01 FF 78 02 FF 1C 03 FF 73 69 6E 01 FF 1B 01 FF 78",
            Some((5, 37)),
        ),
        (
            value_of("formal-call", substitution("y", &[("x", "1")])),
            "01 1E 10 FF 01 01 FF 01 FF 78 1B 01 FF 79 17 00 01 FF 01 FF",
            Some((4, 29)),
        ),
        (
            value_of("power", term("x^(-2)")),
            "01 1F 07 FF 01 02 FF 1B 01 FF 78",
            Some((2, 11)),
        ),
        (
            value_of("product", term("2*x*y")),
            "01 20 0F FF 00 02 FF 01 FF 02 FF 1B 01 FF 78 1B 01 FF 79",
            Some((3, 16)),
        ),
        (
            value_of("sum", term("3 + x + 2*y")),
            "01 21 19 FF 00 03 FF 01 FF 02 FF 00 01 FF 01 FF 00 02 FF 01 FF 1B 01 FF 78 1B 01 FF \
             79",
            Some((3, 26)),
        ),
        (
            value_of("condition", Term::and(&both, context).unwrap()),
            "01 22 16 FF 06 02 FF 22 02 04 1B 01 FF 78 17 00 FF 01 FF 22 03 02 1B 01 FF 78",
            Some((6, 36)),
        ),
        (value_of("truth", Truth::Unknown), "01 23 12", Some((1, 1))),
        (
            value_of("evidence", Evidence::Proved),
            "01 24 20",
            Some((1, 1)),
        ),
    ]
}

#[test]
fn the_examples_of_the_contract_have_their_bytes_and_costs() {
    for (value, bytes, cost) in examples() {
        assert_eq!(encoded(&value), hex(bytes), "{value:?}");
        check_round_trip(&value);
        if let Some((nodes, bytes)) = cost {
            assert_eq!(value.storage(), Storage::new(nodes, bytes), "{value:?}");
        }
    }
}

#[test]
fn a_rational_is_the_root_of_a_linear_polynomial_in_both_algebraic_kinds() {
    let context = &mut default_context();
    for (source, payload) in [
        ("1/2", "01 FF 01 FF FF 01 01 FF 02 FF FF"),
        ("0", "01 FF FF FF"),
        ("-3", "01 FF 01 FF FF 00 03 FF 01 FF FF"),
    ] {
        let rational = term(source).as_number().unwrap().clone();
        let real = RealAlgebraic::from_rational(&rational, context).unwrap();
        let complex = ComplexAlgebraic::from_real(&real, context).unwrap();
        for (value, tag) in [
            (value_of("real-algebraic", real), "01 10 "),
            (value_of("complex-algebraic", complex), "01 11 "),
        ] {
            assert_eq!(encoded(&value), hex(&format!("{tag}{payload}")));
            check_round_trip(&value);
        }
    }
}

#[test]
fn every_root_of_a_polynomial_has_its_index_among_all_roots_on_the_wire() {
    // Two real and two other roots, in the order of their real parts.
    let quartic = [(4, 1), (1, -1), (0, -1)];
    for index in 0..4 {
        let value = value_of("complex-algebraic", root(&quartic, index));
        let bytes = encoded(&value);
        assert_eq!(bytes[bytes.len() - 2..] == [index as u8, 0xFF], index > 0);
        check_round_trip(&value);
        let term = complex_constant(&quartic, index);
        let real = term.as_real_algebraic().is_some();
        let kind = if real {
            "algebraic-constant"
        } else {
            "complex-algebraic-constant"
        };
        check_round_trip(&value_of(kind, term));
    }
}

#[test]
fn every_shape_and_every_code_round_trips() {
    let context = &mut default_context();
    let x = term("x");
    let positive = compared("x", Relation::Gt, "0");
    let mut terms = vec![
        truth_term(false),
        truth_term(true),
        Term::constant("i", context).unwrap(),
        Term::defined(&term("x^(-1)"), context).unwrap(),
        Term::not(&positive, context).unwrap(),
        Term::or(&[positive.clone(), holds("real", "y")], context).unwrap(),
        substitution("x*y", &[("y", "x + 1"), ("x", "2"), ("a", "y")]),
        // Coefficients 0 and 1 of a sum and a product, and a core that is a
        // product.
        term("0*x^(-1) + 1"),
        term("0*x^(-1)"),
        term("x*x^(-1)"),
        term("2*x*y + x*y^2 - 1/3"),
        term("rootn(x, 3)*sqrt(2)*(x + y)^(-2)"),
        term("abs(x) + atan(y)*log(x)"),
        term("-7/3"),
    ];
    for relation in [
        Relation::Eq,
        Relation::Ne,
        Relation::Lt,
        Relation::Le,
        Relation::Gt,
        Relation::Ge,
    ] {
        terms.push(Term::comparison(relation, &x, &term("y"), context).unwrap());
    }
    for property in Property::ALL {
        terms.push(holds(property.as_str(), "x"));
    }
    for term in terms {
        check_round_trip(&value_of("term", term));
    }
}

#[test]
fn a_scope_with_each_of_the_masks_round_trips() {
    let entries: Vec<(String, u8)> = (0..=u8::MAX)
        .filter(|mask| Assumptions::mask_basis(*mask).is_some())
        .map(|mask| (format!("s{mask:03}"), mask))
        .collect();
    assert_eq!(entries.len(), 26);
    let scope = Assumptions::from_entries(&entries, &mut default_context()).unwrap();
    check_round_trip(&value_of("assumption-scope", scope.clone()));
    check_round_trip(&query(Truth::False, Evidence::Refuted, None, scope));
}

#[test]
fn a_scope_is_its_count_and_its_entries_and_costs_a_node_for_each() {
    let abc = [(String::from("abc"), 1)];
    let abc = Assumptions::from_entries(&abc, &mut default_context()).unwrap();
    for (value, bytes, nodes, storage) in [
        (Assumptions::new(), "01 4F FF", 1, 8),
        (
            scope(&[("x", Property::Positive)]),
            "01 4F 01 FF 01 FF 78 0A",
            2,
            10,
        ),
        (abc, "01 4F 01 FF 03 FF 61 62 63 01", 2, 12),
        (
            scope(&[
                ("x", Property::Positive),
                ("z", Property::Real),
                ("n", Property::Integer),
            ]),
            "01 4F 03 FF 01 FF 6E 07 01 FF 78 0A 01 FF 7A 1F",
            4,
            14,
        ),
    ] {
        let value = value_of("assumption-scope", value);
        let bytes = hex(bytes);
        assert_eq!(encoded(&value), bytes, "{value:?}");
        assert_eq!(value.storage(), Storage::new(nodes, storage), "{value:?}");
        check_round_trip(&value);
        for length in 0..bytes.len() {
            assert_rejected(&bytes[..length], FaultKind::InvalidEncoding);
        }
        assert_rejected(&[&bytes[..], &[0x00]].concat(), FaultKind::InvalidEncoding);
    }
}

#[test]
fn an_unevaluated_series_and_one_without_coefficients_round_trip() {
    let unevaluated = series_value(&term("log(x)"), Assumptions::new(), 2);
    let zero = series_value(&term("0"), Assumptions::new(), 4);
    let evaluated = |value: &Value| {
        let series = value.downcast_atom::<SeriesExpansion>().unwrap();
        series.coefficients().map(<[_]>::len)
    };
    assert_eq!(evaluated(&unevaluated), None);
    assert_eq!(evaluated(&zero), Some(0));
    check_round_trip(&unevaluated);
    check_round_trip(&zero);
}

// ---------------------------------------------------------------------------
// Rejected payloads

/// `bytes` with the length of `payload` before it.
pub(super) fn sized(head: &str, payload: &str) -> Vec<u8> {
    let payload = hex(payload);
    let mut bytes = hex(head);
    bytes.extend([payload.len() as u8, 0xFF]);
    bytes.extend(payload);
    bytes
}

/// The kind and the payload of an encoding whose payload has a length.
pub(super) fn structured_payload(bytes: &[u8]) -> Option<(StructuredKind, &[u8])> {
    let context = &default_context();
    let mut reader = Reader::new(bytes);
    reader.byte().unwrap();
    let kind = covered_kind(resolve_constructible_tag(reader.byte().unwrap()).unwrap());
    let CoveredKind::Atom(AtomKind::Structured(kind)) = kind.unwrap() else {
        return None;
    };
    if let StructuredKind::Query = kind {
        reader.take(2).unwrap();
    }
    let length = reader.size(LimitField::InputBytes, context).unwrap();
    Some((kind, reader.take(length).unwrap()))
}

/// Checks that the fields of every input can be read and that it is still
/// `Fault(InvalidEncoding)`: no value has these fields.
fn assert_all_rejected(inputs: &[(&str, Vec<u8>)]) {
    for (reason, bytes) in inputs {
        let context = &mut default_context();
        let mut reader = Reader::new(&bytes[2..]);
        let read = match structured_payload(bytes) {
            Some((kind, payload)) => read_payload(kind, payload, Storage::ZERO, context)
                .and_then(|read| read.fields)
                .map(drop),
            None => match bytes[1] {
                0x10 | 0x11 => read_identity(Some(0), &mut reader, context).map(drop),
                0x4F => read_scope(&mut CostMeter::summing(0), &mut reader, context).map(drop),
                shape => read_leaf(shape, &mut reader, context).map(drop),
            },
        };
        assert!(read.is_ok(), "{reason}: {read:?}");
        let result = decode_value(bytes, context);
        assert_eq!(fault(result), FaultKind::InvalidEncoding, "{reason}");
    }
}

const X: &str = "1B 01 FF 78";
const Y: &str = "1B 01 FF 79";
const ONE: &str = "17 00 01 FF 01 FF";

#[test]
fn a_symbol_whose_name_is_no_identifier_is_rejected() {
    assert_rejected(&hex("01 1B 01 FF 31"), FaultKind::InvalidEncoding);
    assert_rejected(&hex("01 1B FF"), FaultKind::InvalidEncoding);
    assert_rejected(&hex("01 1B 02 FF 78 2D"), FaultKind::InvalidEncoding);
    assert_rejected(&hex("01 1B 02 FF C3 A9"), FaultKind::InvalidEncoding);
}

#[test]
fn a_sum_with_its_summands_out_of_order_is_rejected() {
    let bytes = |first: &str, second: &str| {
        sized(
            "01 21",
            &format!("00 FF 01 FF 02 FF 00 01 FF 01 FF 00 01 FF 01 FF {first} {second}"),
        )
    };
    assert_same(&decoded(&bytes(X, Y)), &value_of("sum", term("x + y")));
    assert_rejected(&bytes(Y, X), FaultKind::InvalidEncoding);
    assert_rejected(&bytes(X, X), FaultKind::InvalidEncoding);
}

#[test]
fn an_algebraic_number_with_a_reducible_polynomial_is_rejected() {
    for bytes in [
        // x^2 - 1, x^3 - 1, (x^2 - 2)^2 and x^2.
        "02 FF 01 FF FF 01 01 FF 01 FF FF",
        "03 FF 01 FF FF 01 01 FF 01 FF FF",
        "04 FF 02 FF FF 00 04 FF 01 FF 02 FF 01 04 FF 01 FF FF",
        "02 FF FF FF",
    ] {
        for tag in ["01 10 ", "01 11 ", "01 19 ", "01 1A "] {
            let bytes = hex(&format!("{tag}{bytes}"));
            assert_rejected(&bytes, FaultKind::InvalidEncoding);
        }
    }
}

#[test]
fn an_algebraic_number_with_an_index_beyond_its_roots_is_rejected() {
    let inputs = [
        // The third real root of x^2 - 2 and a real root of x^2 + 1.
        (
            "the index 2 of two real roots",
            "01 10 02 FF 01 FF FF 01 02 FF 01 FF 02 FF",
        ),
        (
            "a real root of x^2 + 1",
            "01 10 02 FF 01 FF FF 00 01 FF 01 FF FF",
        ),
        (
            "the index 3 of three roots",
            "01 11 03 FF 01 FF FF 01 02 FF 01 FF 03 FF",
        ),
        (
            "the index 1 of a rational",
            "01 10 01 FF 01 FF FF 01 01 FF 02 FF 01 FF",
        ),
        ("the index 1 of a complex rational", "01 11 01 FF FF 01 FF"),
        (
            "a constant with the index 1 of one",
            "01 19 03 FF 02 FF FF 01 01 FF 01 FF 01 FF 01 01 FF 01 FF 01 FF",
        ),
    ];
    assert_all_rejected(&inputs.map(|(reason, bytes)| (reason, hex(bytes))));
}

#[test]
fn a_reserved_name_is_rejected_wherever_a_name_stands() {
    assert_rejected(&hex("01 1B 02 FF 70 69"), FaultKind::InvalidEncoding);
    for name in ["70 69", "69", "75 6E 64 65 66 69 6E 65 64"] {
        let name = format!("{:02X} FF {name}", hex(name).len());
        let source = format!("{X} 22 01 FF");
        let inputs = [
            ("a symbol", hex(&format!("01 1B {name}"))),
            (
                "a variable of a derivative",
                sized("01 1E", &format!("00 {name} 01 FF {X}")),
            ),
            (
                "a bound name",
                sized("01 1E", &format!("01 01 FF {name} {X} {Y}")),
            ),
            (
                "a scope",
                sized("01 06", &format!("{X} 22 01 01 FF {name} 0A")),
            ),
            ("a scope of its own", hex(&format!("01 4F 01 FF {name} 0A"))),
            (
                "a scope of a query",
                sized("01 0A 11 20", &format!("00 01 FF {name} 0A")),
            ),
            (
                "the variable of a series",
                sized("01 0F", &format!("{name} 01 FF {source} {ONE} 00 22 01")),
            ),
        ];
        assert_all_rejected(&inputs);
    }
}

#[test]
fn a_term_that_its_constructor_does_not_return_is_rejected() {
    let sum = |rest: &str| sized("01 21", rest);
    let half = "00 01 FF 02 FF";
    let inputs = [
        (
            "one summand without a constant",
            sum(&format!("00 FF 01 FF 01 FF 00 01 FF 01 FF {X}")),
        ),
        (
            "a number as a core",
            sum(&format!("00 FF 01 FF 01 FF {half} {ONE}")),
        ),
        (
            "a sum in a sum",
            sum(&format!(
                "00 01 FF 01 FF 01 FF 00 01 FF 01 FF 21 00 01 FF 01 FF 01 FF 00 01 FF 01 FF {X}"
            )),
        ),
        (
            "a core with a coefficient",
            sum(&format!(
                "00 01 FF 01 FF 01 FF 00 01 FF 01 FF 20 00 02 FF 01 FF 01 FF {X}"
            )),
        ),
        (
            "a coefficient 0",
            sum(&format!("00 01 FF 01 FF 01 FF 00 FF 01 FF {X}")),
        ),
        (
            "a product of one factor",
            sized("01 20", &format!("00 01 FF 01 FF 01 FF {X}")),
        ),
        (
            "factors out of order",
            sized("01 20", &format!("00 01 FF 01 FF 02 FF {Y} {X}")),
        ),
        (
            "a product with the factor 1",
            sized("01 20", &format!("00 02 FF 01 FF 02 FF {X} {ONE}")),
        ),
        (
            "a scaled sum",
            sized(
                "01 20",
                &format!("00 02 FF 01 FF 01 FF 21 00 01 FF 01 FF 01 FF 00 01 FF 01 FF {X}"),
            ),
        ),
        ("the exponent 1", sized("01 1F", &format!("00 01 FF {X}"))),
        ("the exponent 0", sized("01 1F", &format!("00 FF {X}"))),
        (
            "a power of a number",
            sized("01 1F", &format!("00 02 FF {ONE}")),
        ),
        (
            "a division by zero",
            sized("01 1F", "01 01 FF 17 00 FF 01 FF"),
        ),
        (
            "a power of a power",
            sized("01 1F", &format!("00 02 FF 1F 00 02 FF {X}")),
        ),
        (
            "a double negation",
            sized("01 22", &format!("05 22 05 22 04 {X}")),
        ),
        ("the negation of true", sized("01 22", "05 22 01")),
        (
            "an operand twice",
            sized("01 22", &format!("06 02 FF 22 04 {X} 22 04 {X}")),
        ),
        (
            "an operand true",
            sized("01 22", &format!("06 02 FF 22 01 22 04 {X}")),
        ),
        (
            "a literal condition",
            sized("01 1D", &format!("22 01 {X} {Y}")),
        ),
        (
            "a function that does not exist",
            sized("01 1C", &format!("01 FF 66 01 FF {X}")),
        ),
        (
            "a wrong number of arguments",
            sized("01 1C", &format!("03 FF 73 69 6E 02 FF {X} {Y}")),
        ),
        (
            "sin(0)",
            sized("01 1C", "03 FF 73 69 6E 01 FF 17 00 FF 01 FF"),
        ),
        (
            "rootn(x, 0)",
            sized(
                "01 1C",
                &format!("05 FF 72 6F 6F 74 6E 02 FF {X} 17 00 FF 01 FF"),
            ),
        ),
        // x^2 - 2 and x^3 - 2, whose roots are sqrt(2) and rootn(2, 3).
        (
            "a constant of degree 2",
            hex("01 19 02 FF 01 FF FF 01 02 FF 01 FF 01 FF"),
        ),
        (
            "a constant that is a root of 2",
            hex("01 19 03 FF 01 FF FF 01 02 FF 01 FF FF"),
        ),
        (
            "a real root as a complex constant",
            hex("01 1A 03 FF 02 FF FF 01 01 FF 01 FF 01 FF 01 01 FF 01 FF 02 FF"),
        ),
    ];
    assert_all_rejected(&inputs);
}

#[test]
fn a_field_that_no_term_has_is_rejected_where_it_is_read() {
    // Under a depth of 0 every node that can be read exceeds the depth, so
    // these are rejected before their nodes are complete.
    let shallow = Limits::new().with_max_depth(0);
    let inputs = [
        ("an unassigned constant", hex("01 18 05")),
        ("a name with a digit first", hex("01 1B 01 FF 31")),
        ("a polynomial of degree 0", hex("01 19 FF FF FF")),
        (
            "a degree that is not below",
            hex("01 19 03 FF 01 FF 03 FF 00 01 FF 01 FF FF"),
        ),
        (
            "degrees out of order",
            hex("01 19 03 FF 02 FF 01 FF 00 01 FF 01 FF FF 00 01 FF 01 FF FF"),
        ),
        (
            "a coefficient 0 without its denominator",
            hex("01 19 03 FF 01 FF FF 00 FF"),
        ),
        (
            "a derivative of order 0",
            sized("01 1E", &format!("00 01 FF 78 FF {X}")),
        ),
        ("an unassigned head", sized("01 1E", "02")),
        (
            "a substitution for nothing",
            sized("01 1E", &format!("01 FF {X}")),
        ),
        (
            "bound names out of order",
            sized("01 1E", &format!("01 02 FF 01 FF 79 01 FF 78 {X} {X} {X}")),
        ),
        (
            "a negative zero as exponent",
            sized("01 1F", &format!("01 FF {X}")),
        ),
        (
            "an unassigned sign",
            sized("01 1F", &format!("02 01 FF {X}")),
        ),
        ("a product of nothing", sized("01 20", "00 01 FF 01 FF FF")),
        ("a sum of nothing", sized("01 21", "00 01 FF 01 FF FF")),
        ("a call of nothing", sized("01 1C", "03 FF 73 69 6E FF")),
        ("an unassigned form", sized("01 22", "08")),
        (
            "an unassigned relation",
            sized("01 22", &format!("02 06 {X} {Y}")),
        ),
        (
            "an unassigned property",
            sized("01 22", &format!("03 09 {X}")),
        ),
        (
            "a conjunction of one",
            sized("01 22", &format!("06 01 FF 22 04 {X}")),
        ),
        ("a byte that is no shape", sized("01 00", "16")),
        (
            "a condition as a quotient",
            sized("01 01", &format!("22 01 {X}")),
        ),
        ("an unassigned truth value", hex("01 23 20")),
        ("an unassigned evidence", hex("01 24 10")),
        ("a query without its codes", hex("01 0A")),
        ("an option that is neither", sized("01 0A 11 20", "02 FF")),
        (
            "a mask of no class",
            sized("01 0A 11 20", "00 01 FF 01 FF 78 00"),
        ),
        (
            "a mask of every class",
            sized("01 0A 11 20", "00 01 FF 01 FF 78 3F"),
        ),
        (
            "names of a scope out of order",
            sized("01 0A 11 20", "00 02 FF 01 FF 79 0A 01 FF 78 0A"),
        ),
        (
            "a name of a scope twice",
            sized("01 0A 11 20", "00 02 FF 01 FF 78 0A 01 FF 78 0A"),
        ),
        (
            "a scope with a mask of no class",
            hex("01 4F 01 FF 01 FF 78 00"),
        ),
        (
            "a scope with a mask of every class",
            hex("01 4F 01 FF 01 FF 78 3F"),
        ),
        (
            "a scope with a mask that no facts leave",
            hex("01 4F 01 FF 01 FF 78 09"),
        ),
        (
            "a scope with its names out of order",
            hex("01 4F 02 FF 01 FF 79 0A 01 FF 78 0A"),
        ),
        (
            "a scope with a name twice",
            hex("01 4F 02 FF 01 FF 78 0A 01 FF 78 0A"),
        ),
        (
            "a scope with a digit as a name",
            hex("01 4F 01 FF 01 FF 31 0A"),
        ),
        (
            "a scope with fewer entries than it counts",
            hex("01 4F 02 FF 01 FF 78 0A"),
        ),
        (
            "a payload longer than the input",
            hex("01 00 05 FF 1B 01 FF 78"),
        ),
    ];
    for (reason, bytes) in &inputs {
        for limits in [Limits::new(), shallow] {
            let result = decode_value(bytes, &mut context_with(limits));
            assert_eq!(fault(result), FaultKind::InvalidEncoding, "{reason}");
        }
    }
}

#[test]
fn a_series_with_wrong_exponents_or_parts_is_rejected() {
    let zero = "17 00 FF 01 FF";
    let series = |order: &str, center: &str, coefficients: &str, condition: &str| {
        let rest = format!("01 FF 78 {order} {X} 22 01 FF {center} {coefficients} {condition}");
        sized("01 0F", &rest)
    };
    let good = format!("01 02 FF 01 01 FF {ONE} 00 01 FF {Y}");
    decoded(&series("02 FF", zero, &good, "22 01"));
    for bytes in [
        // The exponent 1 with the order 1, the exponents 1 and 0, a value as
        // the condition, and a byte after the last field.
        series("01 FF", zero, &good, "22 01"),
        series(
            "03 FF",
            zero,
            &format!("01 02 FF 00 01 FF {Y} 00 FF {Y}"),
            "22 01",
        ),
        series("02 FF", zero, &good, X),
        series("02 FF", zero, "00", "22 01 00"),
    ] {
        assert_rejected(&bytes, FaultKind::InvalidEncoding);
    }
    let first = |coefficient: &str| format!("01 01 FF 00 FF {coefficient}");
    let witness = first(&format!("20 00 FF 01 FF 01 FF 1F 01 01 FF {Y}"));
    assert_all_rejected(&[
        ("a center with a symbol", series("02 FF", Y, &good, "22 01")),
        (
            "a coefficient 0",
            series("02 FF", zero, &first(zero), "22 01"),
        ),
        ("a zero witness", series("02 FF", zero, &witness, "22 01")),
        ("the condition false", series("02 FF", zero, &good, "22 00")),
    ]);
}

#[test]
fn a_division_or_a_gcd_without_the_form_of_its_type_is_rejected() {
    let square = "1F 00 02 FF";
    let sine = format!("1C 03 FF 73 69 6E 01 FF {X}");
    let inputs = [
        ("pi and sin(x)", sized("01 01", &format!("18 00 {sine}"))),
        ("two variables", sized("01 01", &format!("{X} {Y}"))),
        (
            "a power that is negative",
            sized("01 01", &format!("{ONE} 1F 01 01 FF {X}")),
        ),
        (
            "a power of a sum",
            sized(
                "01 01",
                &format!("{ONE} {square} 21 00 01 FF 01 FF 01 FF 00 01 FF 01 FF {X}"),
            ),
        ),
        (
            "a product of two powers",
            sized("01 01", &format!("{ONE} 20 00 01 FF 01 FF 02 FF {X} {Y}")),
        ),
        (
            "a sum in two variables",
            sized(
                "01 01",
                &format!("{ONE} 21 00 FF 01 FF 02 FF 00 01 FF 01 FF 00 01 FF 01 FF {X} {Y}"),
            ),
        ),
        (
            "the gcd 2 x",
            sized("01 02", &format!("{X} {X} 20 00 02 FF 01 FF 01 FF {X}")),
        ),
        (
            "the gcd 2",
            sized("01 02", &format!("{X} {X} 17 00 02 FF 01 FF")),
        ),
        (
            "the gcd 2 x^2 + x",
            sized(
                "01 02",
                &format!(
                    "{X} {X} 21 00 FF 01 FF 02 FF 00 01 FF 01 FF 00 02 FF 01 FF {X} {square} {X}"
                ),
            ),
        ),
        (
            "the condition false of a function",
            sized("01 06", &format!("{X} 22 00 FF")),
        ),
        (
            "the condition false of a query",
            sized("01 0A 12 23", "01 22 00 FF"),
        ),
        ("true without a proof", sized("01 0A 11 23", "00 FF")),
        ("unknown with a proof", sized("01 0A 12 20", "00 FF")),
    ];
    assert_all_rejected(&inputs);
    // The gcd 0, and monic ones of a higher degree.
    for gcd in ["0", "1", "x", "x^2", "x^2 + 2*x + 1/2"] {
        let answer = GcdexAnswer::from_parts(term("0"), term("-2*x"), term(gcd));
        check_round_trip(&value_of("gcdex", answer));
    }
}

#[test]
fn the_rejected_inputs_of_the_contract_fail_as_it_states() {
    let limits = Limits::new();
    let shallow = limits.with_max_depth(0);
    let invalid = [
        (
            "01 01 0E FF 18 00 1C 03 FF 73 69 6E 01 FF 1B 01 FF 78",
            limits,
        ),
        (
            "01 02 14 FF 1B 01 FF 78 1B 01 FF 78 20 00 02 FF 01 FF 01 FF 1B 01 FF 78",
            limits,
        ),
        ("01 0A 12 23 04 FF 01 22 00 FF", limits),
        ("01 06 0D FF 1B 01 FF 78 22 01 01 FF 02 FF 70 69 0A", limits),
        ("01 18 05", shallow),
        ("01 1B 01 FF 31", shallow),
    ];
    for (bytes, limits) in invalid {
        let result = decode_value(&hex(bytes), &mut context_with(limits));
        assert_eq!(fault(result), FaultKind::InvalidEncoding, "{bytes}");
    }
    let exceeded = [
        ("01 18 00", shallow, LimitField::Depth),
        (
            "01 10 02 FF 01 FF 9B 13 FF 01 02 FF 01 FF FF",
            limits,
            LimitField::Exponent,
        ),
        (
            "01 00 19 FF 21 00 FF 01 FF 02 FF 00 01 FF 01 FF 00 01 FF 01 FF 1B 01 FF 78 1B 01 FF 79",
            limits.with_max_nodes(2).with_max_exponent(0),
            LimitField::Nodes,
        ),
    ];
    for (bytes, limits, field) in exceeded {
        let result = decode_value(&hex(bytes), &mut context_with(limits));
        assert_eq!(exceeded_field(result), field, "{bytes}");
    }
}

#[test]
fn every_proper_prefix_and_every_longer_input_is_rejected() {
    for (value, _, _) in examples() {
        let bytes = encoded(&value);
        for length in 0..bytes.len() {
            assert_rejected(&bytes[..length], FaultKind::InvalidEncoding);
        }
        assert_rejected(&[&bytes[..], &[0x00]].concat(), FaultKind::InvalidEncoding);
    }
}

#[test]
fn a_payload_that_is_not_of_its_kind_is_not_encoded() {
    let reducible = GcdexAnswer::from_parts(term("1"), term("1"), term("2*x"));
    let transcendental = DivremAnswer::from_parts(term("pi"), term("sin(x)"));
    let values = [
        value_of("term", Truth::True),
        value_of("sum", term("x")),
        value_of("symbol", term("x + 1")),
        value_of("algebraic-constant", term("pi")),
        value_of("condition", term("x")),
        value_of("divrem", term("x")),
        value_of("gcdex", reducible),
        value_of("divrem", transcendental),
        value_of("function-value", term("x")),
        value_of("query", Truth::True),
        value_of("series", term("x")),
        value_of("real-algebraic", term("sqrt(2)")),
        value_of("complex-algebraic", real_root(&[(2, 1), (0, -2)], 0)),
        value_of("truth", Evidence::Proved),
        value_of("evidence", Truth::True),
        value_of("assumption-scope", Truth::True),
    ];
    for value in values {
        let context = &mut default_context();
        let result = encode_value(&value, context);
        assert_eq!(fault(result), FaultKind::InvalidEncoding, "{value:?}");
        assert_eq!(context.output_used(), 0);
    }
}
