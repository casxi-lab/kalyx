//! Random values of every kind, encoded and decoded: for each of the 53 kinds a
//! fixed seed and a fixed number of values. Each value and its copy have the same
//! structure, kind and cost, and the copy has the same encoding. The cost of the
//! kinds in [`ISOLATED`] can differ, by the bytes of intervals that no encoding
//! holds. Each irrational root of the copy lies where that of the value does. Each
//! value is displayed too, within exact limits.
//!
//! A draw that does not give a value of the kind is repeated, at most [`TRIES`]
//! times, and never replaced by a fixed value. Each kind states how many
//! different encodings its values have at least, and which variants occur among
//! them, so that a generator that repeats itself fails.
//!
//! One test goes through the table of value kinds of `docs/semantics.md`: every
//! kind of it is registered, encoded, read back and displayed.
//!
//! The last test changes bytes of one value of each kind and reads them through
//! the entries that report `VerificationFailure`: the one that expects a digest
//! and the one for stored values.

use std::cmp::Ordering;
use std::collections::BTreeSet;

use super::answer_tests::{self, flat_answer, real_roots, solved};
use super::boundary_tests::{random_integer, random_word};
use super::codes::StoredClass;
use super::collection_boundary_tests::random_nested;
use super::collection_tests::{
    after, choices, counter, elements, filtered, list, map, mapped, range, record, repeat, text,
    tuple, valued, zip,
};
use super::numeric_tests::{METHODS, ROUNDINGS};
use super::polynomial_tests::{self, element_value, field, field_value};
use super::term_boundary_tests::{random_scope, random_term, roomy};
use super::term_tests::{self, series_value, term, value_of};
use super::terms::shape_byte;
use super::tests::{
    Verdict, binary64, context_with, default_context, exceeded_field, number_value, rational,
};
use super::*;
use crate::algebra::{MultivariateFactorization, SquarefreeDecomposition};
use crate::assumptions::{Assumptions, Property};
use crate::coefficient::{NumberField, Rationals};
use crate::command::{ComplexBallAnswer, DivremAnswer, GcdexAnswer, QueryAnswer, RealBallAnswer};
use crate::functions::{FunctionValue, SeriesExpansion};
use crate::multivariate::{MonomialOrder, MultivariateRing};
use crate::numerical::{
    ComplexBall, NumericMethod, Precision, RealBall, RoundedReal, round_rational,
};
use crate::polynomial::PolynomialRing;
use crate::program::function_tests::{function, program_value, written_sources};
use crate::random::RandomAlgorithm;
use crate::real_roots::{ComplexAlgebraic, ComplexRoots, RealAlgebraic, RealRoots, RootCount};
use crate::real_sets::{Endpoint, RealRelation, RealSet};
use crate::term::{CondShape, Relation, TermPart, check_name};
use crate::test_support::{Sequence, case};
use crate::value::tests::semantics_value_kind_names;
use crate::value::{
    BaseScalarRing, EnumerationKind, IteratorValue, MapKey, Stage, VALUE_KINDS, find_kind,
    find_kind_by_tag, is_finite_bits,
};
use crate::{ErrorKind, Evidence, Guarantee, Truth};

/// The seed of the kind with the wire tag 0; that of any other kind is larger by
/// its tag.
const SEED: u64 = 0x4B41_4C59_5856_0000;

/// The kinds with a root from [`RealAlgebraic::from_root`], which isolates it in the
/// polynomial that it is given, here one that can be reducible. The interval counts
/// in the cost and is not written, and the copy has one that is isolated in the
/// minimal polynomial.
const ISOLATED: [&str; 2] = ["real-algebraic", "real-set"];

/// The most draws for one value, or for one part of it.
const TRIES: usize = 64;

/// A value, and the variants of its kind that it shows.
type Drawn = (Value, Vec<String>);

/// How the values of one kind are drawn, and what they show.
struct Plan {
    name: &'static str,
    tag: u8,
    /// How many values are drawn.
    count: usize,
    /// How many different encodings they have at least.
    distinct: usize,
    /// The variants that occur among them.
    variants: &'static [&'static str],
    /// The value with this index, or `None` when the draw gives none.
    draw: fn(&mut Sequence, usize) -> Option<Drawn>,
}

macro_rules! round_trips {
    ($($test:ident: $name:literal, $tag:literal, $count:literal, $distinct:literal,
        $variants:expr, $draw:expr;)*) => {
        const PLANS: [Plan; 53] = [$(Plan {
            name: $name,
            tag: $tag,
            count: $count,
            distinct: $distinct,
            variants: &$variants,
            draw: $draw,
        }),*];

        mod random_values_round_trip {
            $(
            #[test]
            fn $test() {
                super::check_kind($name);
            }
            )*
        }
    };
}

round_trips! {
    term: "term", 0x00, 64, 48,
        ["sum", "product", "power", "call", "piecewise", "formal-call", "symbol"], any_term;
    divrem: "divrem", 0x01, 64, 56, [], |random, _| {
        let name = any_name(random, 8);
        let [quotient, remainder] = [0; 2].map(|_| expanded(&name, &pairs(random, 9)));
        plain(value_of("divrem", DivremAnswer::from_parts(quotient, remainder)))
    };
    gcdex: "gcdex", 0x02, 64, 60, ["the gcd 0", "the gcd 1", "a gcd of degree 3"], any_gcdex;
    squarefree: "squarefree", 0x03, 32, 28, [], |random, _| {
        let value = answer_tests::random_value("squarefree", random);
        let is_zero = value.downcast_atom::<SquarefreeDecomposition>()?.factors().is_empty();
        if is_zero { None } else { plain(value) }
    };
    roots: "roots", 0x04, 32, 20, ["a rational root", "an irrational root"], any_real_roots;
    root_count: "root-count", 0x05, 32, 8, ["1 distinct", "2 distinct", "3 distinct"],
        |random, _| {
            let value = answer_tests::random_value("root-count", random);
            let distinct = value.downcast_atom::<RootCount>()?.distinct();
            Some((value, vec![format!("{distinct} distinct")]))
        };
    function_value: "function-value", 0x06, 64, 60, [], |random, _| {
        let (term, condition) = (part(random), any_condition(random, 1));
        let function = FunctionValue::new(term, condition, random_scope(random), &mut room());
        plain(value_of("function-value", function.unwrap()))
    };
    factorization: "factorization", 0x07, 32, 28, [], |random, _| {
        plain(answer_tests::random_value("factorization", random))
    };
    partial_fractions: "partial-fractions", 0x08, 32, 28, [], |random, _| {
        plain(answer_tests::random_value("partial-fractions", random))
    };
    rational_function: "rational-function", 0x09, 64, 48, [], |random, _| {
        plain(answer_tests::random_value("rational-function", random))
    };
    query: "query", 0x0A, 64, 60, [
        "Proved", "Refuted", "NumericEvidence", "Unknown", "a condition", "no condition",
    ], any_query;
    multivariate_ring: "multivariate-ring", 0x0B, 64, 48, ORDERS, any_flat_ring;
    multivariate_polynomial: "multivariate-polynomial", 0x0C, 64, 60, ORDERS, |random, _| {
        let order = any_order(random, 2);
        let terms: Vec<([u32; 2], i64)> = (0..random.next_in(1, 5))
            .map(|_| ([0; 2].map(|_| random.next_in(0, 7) as u32), random.next_in(-99, 99)))
            .collect();
        let value = flat_answer(order, &terms, false);
        Some((value, vec![order_name(order)]))
    };
    multivariate_division: "multivariate-division", 0x0D, 64, 48, [], |random, _| {
        plain(answer_tests::random_value("multivariate-division", random))
    };
    multivariate_factorization: "multivariate-factorization", 0x0E, 16, 14, [], |random, _| {
        let value = answer_tests::random_value("multivariate-factorization", random);
        let is_zero = value.downcast_atom::<MultivariateFactorization>()?.factors().is_empty();
        if is_zero { None } else { plain(value) }
    };
    series: "series", 0x0F, 32, 28, ["evaluated", "unevaluated"], any_series;
    real_algebraic: "real-algebraic", 0x10, 32, 28, ["root 0", "root 1", "root 2"],
        |random, _| {
            let (root, index) = any_real_root(random);
            Some((value_of("real-algebraic", root), vec![format!("root {index}")]))
        };
    complex_algebraic: "complex-algebraic", 0x11, 32, 28, ["real", "not real"], |random, _| {
        let root = any_complex_root(random);
        let variant = if root.as_real().is_some() { "real" } else { "not real" };
        Some((value_of("complex-algebraic", root), vec![String::from(variant)]))
    };
    complex_roots: "complex-roots", 0x12, 16, 14, [], |random, _| {
        plain(answer_tests::random_value("complex-roots", random))
    };
    real_set: "real-set", 0x13, 16, 14, [
        "1 intervals", "2 intervals", "an irrational endpoint",
    ], any_real_set;
    relation: "relation", 0x14, 16, 14, [
        "Complete", "PartialWithResidual", "Unsolved", "an irrational endpoint",
    ], any_relation;
    number_field: "number-field", 0x15, 32, 28, [
        "degree 2", "degree 3", "an embedding", "no embedding",
    ], |random, index| {
        let field = any_field(random, index);
        let embedding = field.embedding().map_or("no embedding", |_| "an embedding");
        let variants = vec![format!("degree {}", field.degree()), String::from(embedding)];
        Some((field_value(field), variants))
    };
    field_element: "field-element", 0x16, 32, 28, ["degree 2", "degree 3"], |random, index| {
        let field = any_field(random, index);
        let variants = vec![format!("degree {}", field.degree())];
        Some((element_value(&field, &pairs(random, 4)), variants))
    };
    number: "number", 0x17, 128, 120, ["negative", "positive", "beyond a word"], any_number;
    constant: "constant", 0x18, 8, 2, ["pi", "i"], |random, _| {
        let name = *random.pick(&["pi", "i"]);
        let constant = Term::constant(name, &mut room()).unwrap();
        Some((value_of("constant", constant), vec![String::from(name)]))
    };
    algebraic_constant: "algebraic-constant", 0x19, 32, 28, [], |random, _| {
        let (root, _) = any_real_root(random);
        let term = Term::from_real_algebraic(&root, &mut room()).unwrap();
        plain(shaped("algebraic-constant", term)?)
    };
    complex_algebraic_constant: "complex-algebraic-constant", 0x1A, 32, 28, [], |random, _| {
        let root = any_complex_root(random);
        let term = Term::from_complex_algebraic(&root, &mut room()).unwrap();
        plain(shaped("complex-algebraic-constant", term)?)
    };
    symbol: "symbol", 0x1B, 64, 60, [], |random, _| {
        let symbol = Term::symbol(&any_name(random, 24), &mut room()).unwrap();
        plain(value_of("symbol", symbol))
    };
    call: "call", 0x1C, 64, 48, FUNCTIONS, any_call;
    piecewise: "piecewise", 0x1D, 64, 60, [], |random, _| {
        let condition = any_condition(random, 1);
        let term = Term::piecewise(&condition, &part(random), &part(random), &mut room());
        plain(shaped("piecewise", term.unwrap())?)
    };
    formal_call: "formal-call", 0x1E, 64, 60, ["a derivative", "a substitution"], any_formal_call;
    power: "power", 0x1F, 64, 48, ["a negative exponent", "a positive exponent"], |random, _| {
        let exponent = *random.pick(&[-4, -3, -2, -1, 2, 3, 4]);
        let power = part(random).power(exponent, &mut room()).ok()?;
        let sign = if exponent < 0 { "a negative exponent" } else { "a positive exponent" };
        Some((shaped("power", power)?, vec![String::from(sign)]))
    };
    product: "product", 0x20, 64, 60, [], |random, _| {
        plain(shaped("product", Term::product(&parts(random), &mut room()).ok()?)?)
    };
    sum: "sum", 0x21, 64, 60, [], |random, _| {
        plain(shaped("sum", Term::sum(&parts(random), &mut room()).ok()?)?)
    };
    condition: "condition", 0x22, 64, 60, [
        "Comparison(Eq)", "Comparison(Ne)", "Comparison(Lt)", "Comparison(Le)", "Comparison(Gt)",
        "Comparison(Ge)", "Predicate", "Defined", "Not", "And", "Or",
    ], |random, _| {
        let condition = any_condition(random, 2);
        let variants = condition_shapes(&condition);
        Some((shaped("condition", condition)?, variants))
    };
    truth: "truth", 0x23, 12, 3, ["True", "False", "Unknown"], |random, _| {
        let truth = *random.pick(&[Truth::True, Truth::False, Truth::Unknown]);
        let value = Value::from_truth(truth, &mut room()).unwrap();
        Some((value, vec![format!("{truth:?}")]))
    };
    evidence: "evidence", 0x24, 16, 4, [
        "Proved", "Refuted", "NumericEvidence", "Unknown",
    ], |random, _| {
        let evidence = *random.pick(&EVIDENCE);
        Some((value_of("evidence", evidence), vec![format!("{evidence:?}")]))
    };
    precision: "precision", 0x40, 128, 120, [
        "NearestEven", "Up", "Down", "TowardZero", "AwayFromZero",
    ], any_precision;
    real_ball: "real-ball", 0x41, 128, 120, ENCLOSURES, |random, _| {
        let (guarantee, bits, working, method) = any_metadata(random);
        let answer = RealBallAnswer::new(any_ball(random), guarantee, bits, working, method);
        let variants = vec![format!("{guarantee:?}"), format!("{method:?}")];
        Some((value_of("real-ball", answer), variants))
    };
    complex_ball: "complex-ball", 0x42, 128, 120, ENCLOSURES, |random, _| {
        let (guarantee, bits, working, method) = any_metadata(random);
        let (real, imaginary) = (any_ball(random), any_ball(random));
        let ball = ComplexBall::new(&real, &imaginary, &mut room()).unwrap();
        let answer = ComplexBallAnswer::new(ball, guarantee, bits, working, method);
        let variants = vec![format!("{guarantee:?}"), format!("{method:?}")];
        Some((value_of("complex-ball", answer), variants))
    };
    rounded_real: "rounded-real", 0x43, 128, 120, [
        "NearestEven", "Up", "Down", "TowardZero", "AwayFromZero", "Less", "Equal", "Greater",
    ], |random, _| {
        let value = any_fraction(random, -300);
        let (bits, rounding) = (random.next_in(1, 64) as u32, *random.pick(&ROUNDINGS));
        let rounded: RoundedReal =
            round_rational(&value, bits, rounding, &mut room()).unwrap();
        let variants = vec![format!("{rounding:?}"), format!("{:?}", rounded.relation())];
        Some((value_of("rounded-real", rounded), variants))
    };
    text: "text", 0x44, 128, 110, [
        "no character", "a quotation mark", "a control character", "2 bytes", "3 bytes", "4 bytes",
    ], |random, _| {
        let content = any_text(random, 12);
        Some((text(&content), text_variants(&content)))
    };
    list: "list", 0x45, 64, 48, SEQUENCES, |random, _| {
        let items = any_items(random, 4);
        Some((list(&items), sequence_variants(&items)))
    };
    tuple: "tuple", 0x46, 64, 48, SEQUENCES, |random, _| {
        let items = any_items(random, 4);
        Some((tuple(&items), sequence_variants(&items)))
    };
    record: "record", 0x47, 64, 48, [
        "0 entries", "1 entries", "2 entries", "3 entries", "4 entries", "keys out of order",
    ], any_record;
    map: "map", 0x48, 64, 48, [
        "0 entries", "1 entries", "2 entries", "3 entries", "4 entries", "5 entries",
        "keys out of order", "a truth key", "a negative key", "a key beyond a word", "a text key",
    ], any_map;
    iterator: "iterator", 0x49, 256, 200, [
        "range", "count", "repeat", "list", "zip", "Product", "Permutation", "Combination",
        "map", "filter", "a moved cursor", "a waiting value", "a finished enumeration",
    ], any_iterator;
    user_function: "user-function", 0x4A, 128, 112, [
        "an immediate body", "a delayed body", "0 entries", "1 entries", "2 entries",
        "3 entries", "keys out of order",
    ], any_function;
    program: "program", 0x4B, 128, 112, [], |random, index| {
        let (source, _) = any_sources(random, index);
        plain(program_value(&source))
    };
    binary64: "binary64", 0x4C, 128, 120, [
        "a negative sign", "a positive sign", "an odd exponent", "an even exponent",
    ], any_binary64;
    random_stream: "random-stream", 0x4D, 128, 120, [
        "a root", "a fork", "an unused stream", "a used stream", "a used-up stream",
    ], any_stream;
    polynomial: "polynomial", 0x4E, 80, 64, [
        "Rationals", "PrimeField", "NumberField", "Integers", "ResidueRing",
    ], |random, index| {
        let ring = BaseScalarRing::ALL[index % 5];
        let name = any_name(random, 6);
        let value = polynomial_tests::polynomial(ring, &name, &pairs(random, 40));
        Some((value, vec![format!("{ring:?}")]))
    };
    assumption_scope: "assumption-scope", 0x4F, 64, 48, [
        "0 symbols", "1 symbols", "2 symbols", "3 symbols", "4 symbols",
    ], |random, _| {
        let scope = any_scope(random);
        let variants = vec![format!("{} symbols", scope.entries().count())];
        Some((value_of("assumption-scope", scope), variants))
    };
}

/// The variants of the two kinds of enclosures: every guarantee and every
/// method.
const ENCLOSURES: [&str; 23] = [
    "Exact",
    "Certified",
    "Estimated",
    "Heuristic",
    "Ball",
    "Interval",
    "Evaluation",
    "IntegerRoot",
    "MachinSeries",
    "ExpSeries",
    "LogSeries",
    "AtanSeries",
    "AsinAtan",
    "AcosAtan",
    "TrigSeries",
    "TanQuotient",
    "ComplexExp",
    "ComplexArg",
    "ComplexLog",
    "ComplexRoot",
    "ComplexTrig",
    "ComplexTan",
    "ComplexPower",
];

/// The variants of the lists and the tuples: every length, and every kind that
/// the elements have.
const SEQUENCES: [&str; 16] = [
    "0 elements",
    "1 elements",
    "2 elements",
    "3 elements",
    "4 elements",
    "number",
    "text",
    "truth",
    "term",
    "binary64",
    "symbol",
    "list",
    "tuple",
    "record",
    "map",
    "iterator",
];

/// The names of the monomial orders that [`order_name`] gives.
const ORDERS: [&str; 4] = ["lex", "grlex", "grevlex", "block"];

/// The registered functions.
const FUNCTIONS: [&str; 11] = [
    "sin", "cos", "tan", "asin", "acos", "atan", "exp", "log", "sqrt", "rootn", "abs",
];

const RELATIONS: [Relation; 6] = [
    Relation::Eq,
    Relation::Ne,
    Relation::Lt,
    Relation::Le,
    Relation::Gt,
    Relation::Ge,
];

const EVIDENCE: [Evidence; 4] = [
    Evidence::Proved,
    Evidence::Refuted,
    Evidence::NumericEvidence,
    Evidence::Unknown,
];

// ---------------------------------------------------------------------------
// Checks

/// Limits that no value of these tests reaches.
fn room() -> Context {
    context_with(roomy(128))
}

/// The first result of `draw`, which is called at most [`TRIES`] times.
fn drawn<T>(what: &str, draw: impl FnMut() -> Option<T>) -> T {
    let found = std::iter::repeat_with(draw).take(TRIES).flatten().next();
    found.unwrap_or_else(|| panic!("no {what} in {TRIES} draws"))
}

/// Draws the values of the kind `name` and checks them.
fn check_kind(name: &str) {
    let plan = PLANS.iter().find(|plan| plan.name == name).unwrap();
    let mut random = Sequence::new(SEED + u64::from(plan.tag));
    let (mut encodings, mut variants) = (BTreeSet::new(), BTreeSet::new());
    for index in 0..plan.count {
        let (value, shown) = drawn(name, || (plan.draw)(&mut random, index));
        assert_eq!(value.descriptor().name(), name);
        case(format!("{name} {index}: {value:?}"), || {
            encodings.insert(checked_encoding(&value));
            check_display(&value);
        });
        variants.extend(shown);
    }
    let distinct = encodings.len();
    assert!(distinct >= plan.distinct, "{distinct} encodings of {name}");
    for variant in plan.variants {
        assert!(variants.contains(*variant), "{name} without {variant}");
    }
}

/// The encoding of `value`, after the check that it decodes to the same value
/// with the same kind, cost and encoding.
fn checked_encoding(value: &Value) -> Vec<u8> {
    let bytes = encode_value(value, &mut room()).unwrap();
    let copy = decode_value(&bytes, &mut room()).unwrap();
    assert!(copy.stored_eq(value, &mut room()).unwrap());
    assert_eq!(copy.kind_id(), value.kind_id());
    if ISOLATED.contains(&value.descriptor().name()) {
        assert_eq!(copy.storage().nodes, value.storage().nodes);
    } else {
        assert_eq!(copy.storage(), value.storage());
    }
    check_roots(&copy, value);
    assert_eq!(encode_value(&copy, &mut room()).unwrap(), bytes);
    // Every encoding is at most three times the cost, and its header. An element
    // or a key alone can exceed that by up to 3 bytes; the node and the 8 bytes
    // of its collection cover it for the up to five that a collection has here.
    let cost = value.storage();
    assert!(bytes.len() as u64 <= 3 * (cost.nodes + cost.bytes) + 12);
    bytes
}

/// The algebraic numbers that `value` holds, apart from those in a term.
fn roots(value: &Value) -> Vec<ComplexAlgebraic> {
    let real = |number: &RealAlgebraic| ComplexAlgebraic::from_real(number, &mut room()).unwrap();
    let ends = |set: &RealSet| {
        let intervals = set.intervals().iter();
        let ends = intervals.flat_map(|interval| [interval.lower(), interval.upper()]);
        ends.filter_map(Endpoint::as_finite)
            .map(real)
            .collect::<Vec<_>>()
    };
    if let Some(number) = value.downcast_atom::<RealAlgebraic>() {
        vec![real(number)]
    } else if let Some(number) = value.downcast_atom::<ComplexAlgebraic>() {
        vec![number.clone()]
    } else if let Some(roots) = value.downcast_atom::<ComplexRoots>() {
        roots.roots().iter().map(|r| r.value().clone()).collect()
    } else if let Some(set) = value.downcast_atom::<RealSet>() {
        ends(set)
    } else if let Some(relation) = value.downcast_atom::<RealRelation>() {
        [ends(relation.domain()), ends(relation.solutions())].concat()
    } else {
        Vec::new()
    }
}

/// Checks the data around the roots of `copy`, which neither its encoding nor its
/// equality with `value` shows: a real root of the copy lies inside the interval of
/// that of the value, and any other root has the same rectangle.
fn check_roots(copy: &Value, value: &Value) {
    let (copies, roots) = (roots(copy), roots(value));
    assert_eq!(copies.len(), roots.len());
    for (copy, root) in copies.iter().zip(&roots) {
        let (Some(copied), Some(real)) = (copy.as_real(), root.as_real()) else {
            assert_eq!(copy.isolating_rectangle(), root.isolating_rectangle());
            continue;
        };
        if real.as_rational().is_some() {
            continue;
        }
        let (lower, upper) = real.isolating_interval();
        let [above, below] = [lower, upper].map(|end| {
            let end = RealAlgebraic::from_rational(end, &mut room()).unwrap();
            copied.compare(&end, &mut room()).unwrap()
        });
        assert_eq!((above, below), (Ordering::Greater, Ordering::Less));
    }
}

#[test]
fn the_plans_are_the_registered_kinds_and_draw_3508_values() {
    let plans: BTreeSet<_> = PLANS.iter().map(|plan| (plan.tag, plan.name)).collect();
    let kinds: BTreeSet<_> = VALUE_KINDS
        .iter()
        .map(|kind| (kind.tag(), kind.name()))
        .collect();
    assert_eq!(plans, kinds);
    assert_eq!(plans.len(), PLANS.len());
    assert_eq!(PLANS.iter().map(|plan| plan.count).sum::<usize>(), 3_508);
}

// The coverage of the table of value kinds: nothing is registered without an
// encoding, a value that is read back, and a display.
#[test]
fn every_kind_of_the_table_is_registered_encoded_read_back_and_displayed() {
    let names = semantics_value_kind_names();
    assert_eq!(names.len(), 53);
    let named: BTreeSet<&str> = names.iter().map(String::as_str).collect();
    let registered: BTreeSet<&str> = VALUE_KINDS.iter().map(|kind| kind.name()).collect();
    assert_eq!(named, registered);
    for name in &names {
        case(name.clone(), || {
            let kind = find_kind(name).expect("a registered kind");
            assert_eq!(find_kind_by_tag(kind.tag()), Some(kind));
            assert!(covered_kind(kind).is_ok());
            let plan = PLANS.iter().find(|plan| plan.name == name);
            let plan = plan.expect("values that are drawn");
            assert_eq!(plan.tag, kind.tag());
            let mut random = Sequence::new(SEED + 0x200 + u64::from(kind.tag()));
            let (value, _) = drawn(name, || (plan.draw)(&mut random, 0));
            assert_eq!(value.kind_name(), name);
            checked_encoding(&value);
            check_display(&value);
        });
    }
}

/// Checks that two displays of `value` are the same bytes, that a display charges
/// each of them, and that it fails under a limit of one byte less.
fn check_display(value: &Value) {
    let within = |limit: usize| {
        let mut context = context_with(roomy(128).with_max_output_bytes(limit as u64));
        let shown = value.display(&mut context);
        (shown, context.output_used())
    };
    let text = value.display(&mut room()).unwrap();
    assert!(!text.is_empty());
    let (shown, charged) = within(text.len());
    assert_eq!((shown.unwrap(), charged), (text.clone(), text.len() as u64));
    let (shown, charged) = within(text.len() - 1);
    assert!(charged < text.len() as u64);
    assert_eq!(exceeded_field(shown), LimitField::OutputBytes);
}

#[test]
fn changed_bytes_fail_with_the_expected_digest_and_as_stored_values() {
    const CHANGES: usize = 4;
    let mut random = Sequence::new(SEED + 0x100);
    let (mut accepted, mut rejected) = (0, 0);
    for plan in &PLANS {
        let (value, _) = drawn(plan.name, || (plan.draw)(&mut random, 0));
        let bytes = encode_value(&value, &mut room()).unwrap();
        let digest = value_digest(&value, &mut room()).unwrap();
        for _ in 0..CHANGES {
            let mut changed = bytes.clone();
            changed[random.index(bytes.len())] ^= random.next_in(1, 255) as u8;
            case(
                format!("{}: {bytes:02X?} to {changed:02X?}", plan.name),
                || {
                    if check_changed(&changed, &digest) {
                        accepted += 1;
                    } else {
                        rejected += 1;
                    }
                },
            );
        }
    }
    assert_eq!(accepted + rejected, PLANS.len() * CHANGES);
    assert!(accepted > 0 && rejected > 0, "{accepted}, {rejected}");
}

/// Reads `changed`, whose digest is not `digest`, through every entry, and
/// returns whether it is the encoding of a value. Only then do the entry with a
/// digest and a verifier that rejects the value fail, with
/// `VerificationFailure`; otherwise every entry fails as [`decode_value`] does.
/// The default limits bound the work that a changed degree or count can ask for.
fn check_changed(changed: &[u8], digest: &[u8; 32]) -> bool {
    let failure = ErrorKind::Fault(FaultKind::VerificationFailure);
    let kind = |result: Result<Value>| result.map_err(|error| error.kind());
    let load = |class: StoredClass, accepts: bool| {
        let stored = [&changed[..1], &[class.code()], &changed[1..]].concat();
        let read = decode_stored(&stored, &mut Verdict::new(accepts), &mut default_context());
        kind(read.map(|(found, value)| {
            assert_eq!(found, class);
            value
        }))
    };
    let plain = kind(decode_value(changed, &mut default_context()));
    let with_digest = kind(decode_value_with_digest(
        changed,
        digest,
        &mut default_context(),
    ));
    let unverified = [StoredClass::Data, StoredClass::ExpensiveResult].map(|c| load(c, false));
    let [refused, verified] = [false, true].map(|a| load(StoredClass::VerifiableResult, a));
    match plain {
        Ok(value) => {
            assert_eq!(encode_value(&value, &mut room()).unwrap(), changed);
            assert_eq!(with_digest.err(), Some(failure));
            assert_eq!(refused.err(), Some(failure));
            for copy in unverified.into_iter().chain([verified]) {
                assert!(copy.unwrap().stored_eq(&value, &mut room()).unwrap());
            }
            true
        }
        Err(error) => {
            assert_ne!(error, failure);
            let others = unverified
                .into_iter()
                .chain([with_digest, refused, verified]);
            for result in others {
                assert_eq!(result.err(), Some(error));
            }
            false
        }
    }
}

// ---------------------------------------------------------------------------
// Terms and their results

/// `value`, of a kind without variants.
fn plain(value: Value) -> Option<Drawn> {
    Some((value, Vec::new()))
}

/// A term of at most two levels.
fn part(random: &mut Sequence) -> Term {
    random_term(random, 2)
}

/// Two to four terms of at most two levels.
fn parts(random: &mut Sequence) -> Vec<Term> {
    (0..random.next_in(2, 4)).map(|_| part(random)).collect()
}

/// `term` as a value of the kind `name`, or `None` when it has another shape.
fn shaped(name: &str, term: Term) -> Option<Value> {
    let (own, _) = TermPart::split(&term).unwrap();
    (shape_byte(&own) == find_kind(name).unwrap().tag()).then(|| value_of(name, term))
}

/// The term of the polynomial in `name` with these terms.
fn expanded(name: &str, pairs: &[(u64, i64)]) -> Term {
    let context = &mut room();
    let ring = PolynomialRing::new(Rationals, name, context).unwrap();
    ring.to_term(&term_tests::polynomial(pairs), context)
        .unwrap()
}

/// Two cofactors and a gcd that is 0, 1 or a monic cubic polynomial, all in one
/// variable.
fn any_gcdex(random: &mut Sequence, _index: usize) -> Option<Drawn> {
    let name = any_name(random, 8);
    let [left, right] = [0; 2].map(|_| expanded(&name, &pairs(random, 9)));
    let (gcd, variant) = match random.next_in(0, 5) {
        0 => (expanded(&name, &[]), "the gcd 0"),
        1 => (expanded(&name, &[(0, 1)]), "the gcd 1"),
        _ => (expanded(&name, &cubic(random)), "a gcd of degree 3"),
    };
    let answer = GcdexAnswer::from_parts(left, right, gcd);
    Some((value_of("gcdex", answer), vec![String::from(variant)]))
}

/// A term of at most three levels; the variant is the kind of its shape.
fn any_term(random: &mut Sequence, _index: usize) -> Option<Drawn> {
    let term = random_term(random, 3);
    let (own, _) = TermPart::split(&term).unwrap();
    let shape = find_kind_by_tag(shape_byte(&own)).unwrap().name();
    Some((value_of("term", term), vec![String::from(shape)]))
}

/// An identifier of at most `most` bytes that is not reserved.
fn any_name(random: &mut Sequence, most: i64) -> String {
    const BYTES: &[u8; 63] = b"abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ_0123456789";
    drawn("name", || {
        let mut name = String::from(char::from(*random.pick(&BYTES[..53])));
        for _ in 1..random.next_in(1, most) {
            name.push(char::from(*random.pick(BYTES)));
        }
        check_name(&name).is_ok().then_some(name)
    })
}

/// A scope of at most four symbols, each with one or two properties that hold or
/// do not; a property that contradicts the first one is left out.
fn any_scope(random: &mut Sequence) -> Assumptions {
    let mut scope = Assumptions::new();
    for _ in 0..random.next_in(0, 4) {
        let name = any_name(random, 8);
        for _ in 0..random.next_in(1, 2) {
            let property = *random.pick(&Property::ALL);
            let holds = random.next_in(0, 1) == 0;
            if let Ok(narrower) = scope.with(&name, property, holds, &mut room()) {
                scope = narrower;
            }
        }
    }
    scope
}

/// A condition of at most `depth` levels of connectives.
fn any_condition(random: &mut Sequence, depth: u32) -> Term {
    let context = &mut room();
    if depth == 0 || random.next_in(0, 1) == 0 {
        let operand = random_term(random, 1);
        let condition = match random.next_in(0, 3) {
            0 => Term::defined(&operand, context),
            1 => {
                let property = *random.pick(&Property::ALL);
                Term::property(property.as_str(), &operand, context)
            }
            _ => {
                let relation = *random.pick(&RELATIONS);
                Term::comparison(relation, &operand, &random_term(random, 0), context)
            }
        };
        return condition.unwrap();
    }
    let operands = [0; 2].map(|_| any_condition(random, depth - 1));
    let condition = match random.next_in(0, 2) {
        0 => Term::and(&operands, context),
        1 => Term::or(&operands, context),
        _ => Term::not(&operands[0], context),
    };
    condition.unwrap()
}

/// The shapes of all conditions in `condition`.
fn condition_shapes(condition: &Term) -> Vec<String> {
    let (mut pending, mut shapes) = (vec![condition.clone()], Vec::new());
    while let Some(term) = pending.pop() {
        let (own, children) = TermPart::split(&term).unwrap();
        match own {
            TermPart::Condition(CondShape::Predicate(_), _) => {
                shapes.push(String::from("Predicate"));
            }
            TermPart::Condition(shape, _) => shapes.push(format!("{shape:?}")),
            _ => {}
        }
        pending.extend(children);
    }
    shapes
}

/// A query whose evidence is one of the four, which determines its truth value.
fn any_query(random: &mut Sequence, _index: usize) -> Option<Drawn> {
    let evidence = *random.pick(&EVIDENCE);
    let condition = (random.next_in(0, 1) == 0).then(|| any_condition(random, 2));
    let has_condition = condition.as_ref().map_or("no condition", |_| "a condition");
    let variants = vec![format!("{evidence:?}"), String::from(has_condition)];
    let answer = QueryAnswer::new(evidence.truth(), evidence, condition, random_scope(random));
    Some((value_of("query", answer.unwrap()), variants))
}

/// A call of one of the functions that the constructor keeps as a call of it.
fn any_call(random: &mut Sequence, _index: usize) -> Option<Drawn> {
    let name = *random.pick(&FUNCTIONS);
    let mut arguments = vec![part(random)];
    if name == "rootn" {
        let degree = Rational::from(random.next_in(3, 6));
        arguments.push(Term::number(degree, &mut room()).unwrap());
    }
    let call = Term::call(name, &arguments, &mut room()).ok()?;
    let (TermPart::Call(head, _), _) = TermPart::split(&call).unwrap() else {
        return None;
    };
    Some((shaped("call", call)?, vec![head]))
}

/// A formal derivative for an even index, and a formal substitution of one to
/// three names for an odd one.
fn any_formal_call(random: &mut Sequence, index: usize) -> Option<Drawn> {
    let (target, context) = (part(random), &mut room());
    let (term, variant) = if index.is_multiple_of(2) {
        let order = Rational::from(random.next_in(1, 300));
        let order = Term::number(order, context).unwrap();
        let term = Term::derivative(&target, &any_name(random, 8), &order, context);
        (term.unwrap(), "a derivative")
    } else {
        let bindings: Vec<(String, Term)> = (0..random.next_in(1, 3))
            .map(|_| (any_name(random, 8), part(random)))
            .collect();
        let bindings: Vec<_> = bindings.iter().map(|(n, t)| (&**n, t.clone())).collect();
        // Fails when two of the names are equal.
        let term = Term::substitute(&target, &bindings, context).ok()?;
        (term, "a substitution")
    };
    Some((shaped("formal-call", term)?, vec![String::from(variant)]))
}

/// The expansion at 0 of one of four functions with random coefficients. The
/// logarithm has none there, so that it stays unevaluated.
fn any_series(random: &mut Sequence, _index: usize) -> Option<Drawn> {
    let [a, b, c] = [0; 3].map(|_| *random.pick(&[-7, -5, -3, -2, -1, 1, 2, 3, 4, 6, 8, 9]));
    let source = match random.next_in(0, 3) {
        0 => format!("({a})*exp(({b})*x) + ({c})*y"),
        1 => format!("({a})*x^(-2) + ({b})*y*x + ({c})"),
        2 => format!("({a})*sin(({b})*x)*x + ({c})"),
        _ => format!("({a})*log(x) + ({b})*x + ({c})"),
    };
    let order = random.next_in(0, 4) as u64;
    let value = series_value(&term(&source), Assumptions::new(), order);
    let series = value.downcast_atom::<SeriesExpansion>()?;
    let state = series.coefficients().map_or("unevaluated", |_| "evaluated");
    let variants = vec![String::from(state)];
    Some((value, variants))
}

// ---------------------------------------------------------------------------
// Roots, sets, fields and polynomials

/// The terms of a monic cubic polynomial.
fn cubic(random: &mut Sequence) -> [(u64, i64); 4] {
    let [square, linear, constant] = [0; 3].map(|_| random.next_in(-9, 9));
    [(3, 1), (2, square), (1, linear), (0, constant)]
}

/// The largest index up to `index` for which `root` gives a root, and the root.
fn last_root<T>(index: u64, root: impl Fn(u64) -> Result<T>) -> (T, u64) {
    let found = (0..=index).rev().find_map(|index| match root(index) {
        Ok(root) => Some((root, index)),
        Err(error) => {
            // There are fewer roots.
            assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
            None
        }
    });
    found.unwrap()
}

/// A real root of a cubic polynomial, and its index among the real roots.
fn any_real_root(random: &mut Sequence) -> (RealAlgebraic, u64) {
    let polynomial = term_tests::polynomial(&cubic(random));
    last_root(random.next_in(0, 2) as u64, |index| {
        RealAlgebraic::from_root(&polynomial, index, &mut room())
    })
}

/// A root of a cubic polynomial.
fn any_complex_root(random: &mut Sequence) -> ComplexAlgebraic {
    let polynomial = term_tests::polynomial(&cubic(random));
    let (root, _) = last_root(random.next_in(0, 2) as u64, |index| {
        ComplexAlgebraic::from_root(&polynomial, index, &mut room())
    });
    root
}

/// The real roots of the product of a square and a quadratic polynomial.
fn any_real_roots(random: &mut Sequence, _index: usize) -> Option<Drawn> {
    let [a, b, c] = [0; 3].map(|_| random.next_in(-9, 9));
    let value = real_roots(&format!("(x - ({a}))^2*(x^2 + ({b})*x + ({c}))"));
    let roots = value.downcast_atom::<RealRoots>()?.roots().iter();
    let variants = roots.map(|root| match root.rational() {
        Some(_) => String::from("a rational root"),
        None => String::from("an irrational root"),
    });
    let variants = variants.collect();
    Some((value, variants))
}

/// The union of an interval between rationals and one from a root of a cubic
/// polynomial on, which can be a single interval.
fn any_real_set(random: &mut Sequence, _index: usize) -> Option<Drawn> {
    let context = &mut room();
    let lower = any_fraction(random, -300);
    let upper = lower.add(&any_fraction(random, 1), context).unwrap();
    let [lower, upper] = [lower, upper].map(|number| {
        Endpoint::Finite(RealAlgebraic::from_rational(&number, &mut room()).unwrap())
    });
    let root = Endpoint::Finite(any_real_root(random).0);
    let [holds_lower, holds_upper, holds_root] = [0; 3].map(|_| random.next_in(0, 1) == 0);
    let first = RealSet::interval(lower, upper, holds_lower, holds_upper, context).unwrap();
    let second = RealSet::interval(root, Endpoint::PositiveInfinity, holds_root, false, context);
    let set = first.union(&second.unwrap(), context).unwrap();
    let value = value_of("real-set", set);
    let set = value.downcast_atom::<RealSet>()?;
    let mut variants = vec![format!("{} intervals", set.intervals().len())];
    if has_irrational_end(set) {
        variants.push(String::from("an irrational endpoint"));
    }
    Some((value, variants))
}

fn has_irrational_end(set: &RealSet) -> bool {
    let intervals = set.intervals().iter();
    let mut ends = intervals.flat_map(|interval| [interval.lower(), interval.upper()]);
    ends.any(|end| {
        end.as_finite()
            .is_some_and(|end| end.as_rational().is_none())
    })
}

/// The solution of a quadratic comparison, of one that is not rational, or of
/// the disjunction of both, in turn.
fn any_relation(random: &mut Sequence, index: usize) -> Option<Drawn> {
    let [a, b, c] = [0; 3].map(|_| random.next_in(-9, 9));
    let quadratic = format!("x^2 + ({a})*x + ({b})");
    let sine = format!("sin(x) + ({c})");
    let comparisons = [
        (quadratic.as_str(), *random.pick(&RELATIONS)),
        (sine.as_str(), *random.pick(&RELATIONS)),
    ];
    let value = match index % 3 {
        0 => solved(&comparisons[..1], false),
        1 => solved(&comparisons[1..], false),
        _ => solved(&comparisons, false),
    };
    let relation = value.downcast_atom::<RealRelation>()?;
    let mut variants = vec![format!("{:?}", relation.completeness())];
    if has_irrational_end(relation.solutions()) {
        variants.push(String::from("an irrational endpoint"));
    }
    Some((value, variants))
}

/// The number field of a polynomial that is irreducible by the criterion of
/// Eisenstein for 3, with an embedding for an even index; the degree is 2 or 3,
/// two indices each in turn.
fn any_field(random: &mut Sequence, index: usize) -> NumberField {
    let degree = [2, 3][index / 2 % 2];
    let linear = 3 * random.next_in(-9, 9);
    let constant = 3 * *random.pick(&[-8, -7, -5, -4, -2, -1, 1, 2, 4, 5, 7, 8]);
    let embedding = index
        .is_multiple_of(2)
        .then(|| random.next_in(0, degree - 1) as u64);
    let pairs = [(degree as u64, 1), (1, linear), (0, constant)];
    field("x", &pairs, embedding)
}

/// Up to four terms of a degree up to `degree`, each with its coefficient.
fn pairs(random: &mut Sequence, degree: i64) -> Vec<(u64, i64)> {
    (0..random.next_in(0, 4))
        .map(|_| (random.next_in(0, degree) as u64, random.next_in(-400, 400)))
        .collect()
}

/// A monomial order of `variables` variables.
fn any_order(random: &mut Sequence, variables: usize) -> MonomialOrder {
    match random.next_in(0, 3) {
        0 => MonomialOrder::Lex,
        1 => MonomialOrder::GradedLex,
        2 => MonomialOrder::GradedReverseLex,
        _ => MonomialOrder::block(random.index(variables + 1)),
    }
}

fn order_name(order: MonomialOrder) -> String {
    String::from(match order {
        MonomialOrder::Lex => "lex",
        MonomialOrder::GradedLex => "grlex",
        MonomialOrder::GradedReverseLex => "grevlex",
        MonomialOrder::Block { .. } => "block",
    })
}

/// A ring in up to five variables.
fn any_flat_ring(random: &mut Sequence, _index: usize) -> Option<Drawn> {
    let names: Vec<String> = (0..random.next_in(0, 5))
        .map(|_| any_name(random, 8))
        .collect();
    let names: Vec<&str> = names.iter().map(String::as_str).collect();
    let order = any_order(random, names.len());
    // Fails when two of the names are equal.
    let ring = MultivariateRing::new(Rationals, &names, order, &mut room()).ok()?;
    let value = value_of("multivariate-ring", ring);
    Some((value, vec![order_name(order)]))
}

// ---------------------------------------------------------------------------
// Numbers

/// A fraction whose integers have up to five words.
fn any_number(random: &mut Sequence, _index: usize) -> Option<Drawn> {
    let (numerator, denominator) = (random_integer(random), random_integer(random));
    if denominator.is_zero() {
        return None;
    }
    let number = rational(numerator, denominator);
    let sign = if number.is_negative() {
        "negative"
    } else {
        "positive"
    };
    let mut variants = vec![String::from(sign)];
    if number.numerator().bits().max(number.denominator().bits()) > 64 {
        variants.push(String::from("beyond a word"));
    }
    Some((number_value(number), variants))
}

/// A fraction with a numerator from `least` to 300.
fn any_fraction(random: &mut Sequence, least: i64) -> Rational {
    let (numerator, denominator) = (random.next_in(least, 300), random.next_in(1, 40));
    rational(numerator.into(), denominator.into())
}

/// Settings with every field drawn; a draw with two tolerances of 0 gives none.
fn any_precision(random: &mut Sequence, _index: usize) -> Option<Drawn> {
    let context = &mut room();
    let rounding = *random.pick(&ROUNDINGS);
    let precision = Precision::new(random.next_in(1, 300) as u32, rounding, context).unwrap();
    let (absolute, relative) = (any_fraction(random, 0), any_fraction(random, 0));
    let precision = precision
        .with_tolerances(&absolute, &relative, context)
        .ok()?;
    let most = random.next_in(0, 500);
    let least = random.next_in(0, most);
    let precision = precision.with_guard_bits(least as u32, most as u32, context);
    let iterations = random_word(random) >> random.next_in(0, 63);
    let precision = precision
        .unwrap()
        .with_max_iterations(iterations as usize, context);
    let value = value_of("precision", precision.unwrap());
    Some((value, vec![format!("{rounding:?}")]))
}

/// An enclosure between two fractions, rounded outward to up to 64 bits.
fn any_ball(random: &mut Sequence) -> RealBall {
    let context = &mut room();
    let (lower, width) = (any_fraction(random, -300), any_fraction(random, 0));
    let upper = lower.add(&width, context).unwrap();
    RealBall::from_bounds(&lower, &upper, random.next_in(1, 64) as u32, context).unwrap()
}

/// The guarantee, the requested bits, the working bits, which are not below
/// them, and the method of an enclosure.
fn any_metadata(random: &mut Sequence) -> (Guarantee, u32, u32, NumericMethod) {
    let guarantee = *random.pick(&[
        Guarantee::Exact,
        Guarantee::Certified,
        Guarantee::Estimated,
        Guarantee::Heuristic,
    ]);
    let bits = random.next_in(1, 300) as u32;
    let working = bits + random.next_in(0, 300) as u32;
    (guarantee, bits, working, *random.pick(&METHODS))
}

/// A finite bit pattern; a draw of any other gives none.
fn any_binary64(random: &mut Sequence, _index: usize) -> Option<Drawn> {
    let bits = random_word(random);
    if !is_finite_bits(bits) {
        return None;
    }
    let sign = ["a positive sign", "a negative sign"][(bits >> 63) as usize];
    let exponent = ["an even exponent", "an odd exponent"][((bits >> 52) & 1) as usize];
    let variants = [sign, exponent].map(String::from);
    Some((binary64(bits), variants.to_vec()))
}

/// A stream with any key, whose counter is 0, anything or the greatest number,
/// and whose path has up to four labels.
fn any_stream(random: &mut Sequence, _index: usize) -> Option<Drawn> {
    let mut key = [0; 32];
    for part in key.chunks_mut(8) {
        part.copy_from_slice(&random_word(random).to_le_bytes());
    }
    let word = random_word(random);
    let (counter, use_of) = *random.pick(&[
        (0, "an unused stream"),
        (word, "a used stream"),
        (u64::MAX, "a used-up stream"),
    ]);
    let labels = random.index(5);
    let path: Vec<u64> = (0..labels)
        .map(|_| random_word(random) >> random.index(64))
        .collect();
    let origin = if path.is_empty() { "a root" } else { "a fork" };
    let stream = RandomStream::from_fields(RandomAlgorithm::ChaCha20, key, counter, path);
    let value = Value::from_random_stream(stream, &mut default_context()).unwrap();
    Some((value, [use_of, origin].map(String::from).to_vec()))
}

// ---------------------------------------------------------------------------
// Strings, collections and iterators

/// A string of at most `most` characters of one to four bytes.
fn any_text(random: &mut Sequence, most: i64) -> String {
    const CHARACTERS: [char; 16] = [
        'a', 'Z', '0', ' ', '"', '\\', '\n', '\0', '\u{1}', '\u{7F}', '\u{85}', 'é', 'ß', '中',
        '\u{FFFD}', '😀',
    ];
    (0..random.next_in(0, most))
        .map(|_| *random.pick(&CHARACTERS))
        .collect()
}

fn text_variants(content: &str) -> Vec<String> {
    let mut variants = Vec::new();
    if content.is_empty() {
        variants.push(String::from("no character"));
    }
    for character in content.chars() {
        if character == '"' {
            variants.push(String::from("a quotation mark"));
        }
        if character.is_control() {
            variants.push(String::from("a control character"));
        }
        variants.push(format!("{} bytes", character.len_utf8()));
    }
    variants
}

/// Up to `most` atoms, collections and iterators of at most two levels.
fn any_items(random: &mut Sequence, most: i64) -> Vec<Value> {
    (0..random.next_in(0, most))
        .map(|_| random_nested(random, 2).0)
        .collect()
}

fn sequence_variants(items: &[Value]) -> Vec<String> {
    let mut variants = vec![format!("{} elements", items.len())];
    let kinds = items.iter().map(|item| item.descriptor().name());
    variants.extend(kinds.map(String::from));
    variants
}

/// `items`, each under a key that `draw` gives and that no other has; and the
/// variants that both keyed collections have.
fn keyed<K: PartialOrd>(
    items: Vec<Value>,
    mut draw: impl FnMut() -> K,
) -> (Vec<(K, Value)>, Vec<String>) {
    let mut entries: Vec<(K, Value)> = Vec::new();
    for item in items {
        let key = drawn("new key", || {
            let key = draw();
            entries
                .iter()
                .all(|(known, _)| *known != key)
                .then_some(key)
        });
        entries.push((key, item));
    }
    let mut variants = vec![format!("{} entries", entries.len())];
    if entries.windows(2).any(|pair| pair[0].0 > pair[1].0) {
        variants.push(String::from("keys out of order"));
    }
    (entries, variants)
}

/// A record whose entries are given in the order in which they are drawn.
fn any_record(random: &mut Sequence, _index: usize) -> Option<Drawn> {
    let items = any_items(random, 4);
    let (entries, variants) = keyed(items, || any_name(random, 8));
    let entries: Vec<_> = entries.iter().map(|(k, v)| (&**k, v.clone())).collect();
    Some((record(&entries), variants))
}

/// A map whose entries are given in the order in which they are drawn, under
/// truth values, integers and strings.
fn any_map(random: &mut Sequence, _index: usize) -> Option<Drawn> {
    let items = any_items(random, 5);
    let (entries, mut variants) = keyed(items, || match random.next_in(0, 2) {
        0 => MapKey::Bool(random.next_in(0, 1) == 0),
        1 => MapKey::Integer(random_integer(random)),
        _ => MapKey::Text(any_text(random, 4)),
    });
    for (key, _) in &entries {
        match key {
            MapKey::Bool(_) => variants.push(String::from("a truth key")),
            MapKey::Integer(integer) => {
                if integer.is_negative() {
                    variants.push(String::from("a negative key"));
                }
                if integer.bits() > 64 {
                    variants.push(String::from("a key beyond a word"));
                }
            }
            MapKey::Text(_) => variants.push(String::from("a text key")),
        }
    }
    Some((map(&entries), variants))
}

/// The source of a program and that of a function, of a depth that goes with the
/// index.
fn any_sources(random: &mut Sequence, index: usize) -> (String, String) {
    let seed = random.next_in(0, 1 << 30) as u64;
    written_sources(seed, 4).swap_remove(index % 4)
}

/// A function that has captured up to three atoms, collections and iterators, under
/// names that are given in the order in which they are drawn.
fn any_function(random: &mut Sequence, index: usize) -> Option<Drawn> {
    let (_, source) = any_sources(random, index);
    let items = any_items(random, 3);
    let (entries, mut variants) = keyed(items, || any_name(random, 8));
    let entries: Vec<_> = entries.iter().map(|(k, v)| (&**k, v)).collect();
    let function = function(&source, &entries);
    let body = if source.contains(":=") {
        "a delayed body"
    } else {
        "an immediate body"
    };
    variants.push(String::from(body));
    Some((function, variants))
}

/// The list of up to `most` atoms, collections and iterators of one level.
fn any_source(random: &mut Sequence, most: i64) -> Value {
    let items: Vec<Value> = (0..random.next_in(0, most))
        .map(|_| random_nested(random, 1).0)
        .collect();
    list(&items)
}

fn any_range(random: &mut Sequence) -> IteratorValue {
    let (start, step) = (random.next_in(-300, 300), any_step(random));
    range(start, start + random.next_in(-1, 9) * step, step)
}

fn any_counter(random: &mut Sequence) -> IteratorValue {
    counter(random.next_in(-300, 300), any_step(random))
}

fn any_step(random: &mut Sequence) -> i64 {
    *random.pick(&[-400, -7, -3, -1, 1, 2, 5, 300])
}

/// One side of a zip.
fn any_side(random: &mut Sequence) -> IteratorValue {
    match random.next_in(0, 3) {
        0 => any_range(random),
        1 => any_counter(random),
        2 => repeat(&random_nested(random, 1).0),
        _ => elements(&any_source(random, 4)),
    }
}

/// The results of a function that has captured a value, or the values of a source for
/// which one gives true.
fn any_applied(random: &mut Sequence, is_filter: bool) -> IteratorValue {
    let source = any_side(random);
    let captured = random_nested(random, 1).0;
    if is_filter {
        let sources = ["fn f(x) := { true }", "fn g(k) := { let t = [k]; false }"];
        let function = function(random.pick(&sources), &[("k", &captured)]);
        filtered(&source, &function)
    } else {
        let sources = [
            "fn f(x) := { [x, k] }",
            "fn g(y) := { k }",
            "fn h(x) := { x }",
        ];
        let function = function(random.pick(&sources), &[("k", &captured)]);
        mapped(&source, &function)
    }
}

/// An iterator of each of the ten constructors in turn, after up to eight
/// steps. An enumeration without a choice is an iterator over the empty list.
fn any_iterator(random: &mut Sequence, index: usize) -> Option<Drawn> {
    let start = match index % 10 {
        0 => any_range(random),
        1 => any_counter(random),
        2 => repeat(&random_nested(random, 1).0),
        3 => elements(&any_source(random, 6)),
        4 => zip(&any_side(random), &any_side(random)),
        5 => {
            let count = random.next_in(0, 3);
            let sources: Vec<Value> = (0..count).map(|_| any_source(random, 3)).collect();
            choices(EnumerationKind::Product, &sources, 0)
        }
        constructor @ (8 | 9) => any_applied(random, constructor == 9),
        constructor => {
            let kind = match constructor {
                6 => EnumerationKind::Permutation,
                _ => EnumerationKind::Combination,
            };
            let source = any_source(random, 5);
            choices(kind, &[source], random.index(4))
        }
    };
    let iterator = after(random.index(9), &start);
    let mut variants = Vec::new();
    match &iterator.root.stage {
        Stage::Range { .. } => variants.push(String::from("range")),
        Stage::Count { .. } => variants.push(String::from("count")),
        Stage::Repeat(_) => variants.push(String::from("repeat")),
        Stage::List { position, .. } => {
            variants.push(String::from("list"));
            if *position > 0 {
                variants.push(String::from("a moved cursor"));
            }
        }
        Stage::Zip { pending, .. } => {
            variants.push(String::from("zip"));
            if pending.is_some() {
                variants.push(String::from("a waiting value"));
            }
        }
        Stage::Map { .. } => variants.push(String::from("map")),
        Stage::Filter { .. } => variants.push(String::from("filter")),
        Stage::Enumeration { kind, done, .. } => {
            variants.push(format!("{kind:?}"));
            if *done {
                variants.push(String::from("a finished enumeration"));
            }
        }
    }
    Some((valued(iterator), variants))
}
