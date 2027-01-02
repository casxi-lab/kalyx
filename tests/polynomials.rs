//! The univariate polynomials: the ring and its variable, the charges of
//! every operation, the limits of the degree and of the number of terms,
//! the storage formula, the expansion of terms with its failures and their
//! order, the conversion back to terms, the expansions and derivatives of
//! `vectors/r02.tsv`, deep terms on a small stack, the shared algorithms
//! instantiated through a generic helper, the polynomial ring as a
//! coefficient ring with its comparison of parents, its measure and the
//! charges of its methods, the maps of polynomials coefficient by
//! coefficient along the maps of the exact numbers, and the division with
//! remainder over a coefficient field: the charges of its one loop, the
//! zero divisor, and the fixtures of division, GCDs, expansions and
//! derivatives taken over from the earlier implementation; and the resource
//! bounds, cancellation and rollback of division with remainder, the GCD and
//! the maps, on representative inputs and on random ones. The rules are
//! those of `docs/components/polynomials/contract.md`. The property tests
//! of the arithmetic against an independent reference, and those of the
//! algorithms over a coefficient field, are separate files.

#![allow(
    clippy::expect_used,
    clippy::unwrap_used,
    clippy::panic,
    reason = "the helpers of the tests unwrap their results and panic on a column that is not a limit, as the tests do"
)]

use std::collections::BTreeSet;
use std::convert::Infallible;
use std::panic::catch_unwind;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering as AtomicOrdering};

use kalyx::coefficient::{
    CoefficientField, CoefficientMap, CoefficientRing, IntegerEmbedding, Integers, MapResult,
    PrimeField, PrimeResidue, RationalReduction, Rationals, ResidueRing, ZeroTest,
};
use kalyx::context::{CancelFlag, CancelProbe, Clock, Storage};
use kalyx::number::{Integer, Rational};
use kalyx::polynomial::{Polynomial, PolynomialRing};
use kalyx::syntax::parse;
use kalyx::term::{Relation, Term};
use kalyx::{
    Context, Error, ErrorKind, FaultKind, LimitAmount, LimitField, LimitId, LimitScope, Limits,
    Span,
};

const VECTORS: &str = include_str!("../vectors/r02.tsv");

// ---------------------------------------------------------------------------
// Helpers

fn context(limits: Limits) -> Context {
    Context::new(limits, CancelFlag::new())
}

fn default_context() -> Context {
    context(Limits::new())
}

/// Limits raised far beyond every polynomial and term of these tests, for
/// building deep terms and for comparing results with answers.
fn wide() -> Limits {
    Limits::new()
        .with_max_work(u64::MAX)
        .with_max_depth(1 << 20)
        .with_max_nodes(1 << 40)
        .with_max_storage_bytes(1 << 40)
        .with_max_output_bytes(u64::MAX)
        .with_max_exponent(1 << 20)
        .with_max_integer_bits(1 << 20)
}

/// The ring $\mathbb{Q}[x]$ for the variable `name`.
fn polynomial_ring(name: &str, c: &mut Context) -> PolynomialRing {
    PolynomialRing::new(Rationals, name, c).unwrap()
}

/// The term of `source`.
fn term(source: &str, c: &mut Context) -> Term {
    parse(source, c).expect(source)
}

/// The polynomial of `source` in `ring`.
fn polynomial(ring: &PolynomialRing, source: &str, c: &mut Context) -> Polynomial {
    let term = term(source, c);
    ring.expand(&term, c).expect(source)
}

/// The rational $n / d$.
fn rational(numerator: i64, denominator: i64) -> Rational {
    let c = &mut default_context();
    Rational::new(Integer::from(numerator), Integer::from(denominator), c).unwrap()
}

/// The terms of `polynomial` as pairs of a degree and the display text of
/// its coefficient, in increasing degree.
fn pairs(polynomial: &Polynomial) -> Vec<(u64, String)> {
    polynomial
        .degrees()
        .iter()
        .zip(polynomial.coefficients())
        .map(|(degree, coefficient)| (*degree, coefficient.to_string()))
        .collect()
}

/// `pairs` for coefficients written as integers or fractions.
fn expected(terms: &[(u64, &str)]) -> Vec<(u64, String)> {
    terms
        .iter()
        .map(|(degree, coefficient)| (*degree, (*coefficient).to_owned()))
        .collect()
}

/// The display text of `term`.
fn show(term: &Term, c: &mut Context) -> String {
    term.display(c).unwrap()
}

/// The work that `step` charges to `c`.
fn work<T>(c: &mut Context, step: impl FnOnce(&mut Context) -> T) -> u64 {
    let before = c.work_used();
    let _ = step(c);
    c.work_used() - before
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
// The answer vectors

/// One case of the vector file: its seven columns.
struct Case<'a> {
    id: &'a str,
    operation: &'a str,
    variable: &'a str,
    input: &'a str,
    result: &'a str,
    answer: &'a str,
    limits: &'a str,
}

/// The cases of `vectors/r02.tsv`, in their order, after the header row.
fn cases() -> Vec<Case<'static>> {
    VECTORS
        .lines()
        .skip(1)
        .map(|line| {
            let columns: Vec<&str> = line.split('\t').collect();
            let columns: [&str; 7] = columns.try_into().expect(line);
            let [id, operation, variable, input, result, answer, limits] = columns;
            Case {
                id,
                operation,
                variable,
                input,
                result,
                answer,
                limits,
            }
        })
        .collect()
}

/// The case `id` of the vector file.
fn case(id: &str) -> Case<'static> {
    cases().into_iter().find(|case| case.id == id).expect(id)
}

/// The fields that the `limits` column of a case sets, by their names in
/// `Limits`.
fn limit_field(name: &str) -> LimitField {
    match name {
        "max_work" => LimitField::Work,
        "max_input_bytes" => LimitField::InputBytes,
        "max_output_bytes" => LimitField::OutputBytes,
        "max_depth" => LimitField::Depth,
        "max_nodes" => LimitField::Nodes,
        "max_storage_bytes" => LimitField::StorageBytes,
        "max_integer_bits" => LimitField::IntegerBits,
        "max_exponent" => LimitField::Exponent,
        "max_frames" => LimitField::Frames,
        other => panic!("not a field of Limits: {other}"),
    }
}

/// The limits of a case, the defaults with the settings of its `limits`
/// column, and the fields that it sets.
fn case_limits(case: &Case<'_>) -> (Limits, Vec<LimitField>) {
    let mut limits = Limits::new();
    let mut fields = Vec::new();
    if case.limits == "-" {
        return (limits, fields);
    }
    for setting in case.limits.split(';') {
        let (name, value) = setting.split_once('=').unwrap();
        let value: u64 = value.parse().unwrap();
        let field = limit_field(name);
        limits = match field {
            LimitField::Work => limits.with_max_work(value),
            LimitField::InputBytes => limits.with_max_input_bytes(value),
            LimitField::OutputBytes => limits.with_max_output_bytes(value),
            LimitField::Depth => limits.with_max_depth(value),
            LimitField::Nodes => limits.with_max_nodes(value),
            LimitField::StorageBytes => limits.with_max_storage_bytes(value),
            LimitField::IntegerBits => limits.with_max_integer_bits(value),
            LimitField::Exponent => limits.with_max_exponent(value),
            _ => limits.with_max_frames(value),
        };
        fields.push(field);
    }
    (limits, fields)
}

/// The name of the kind of `error` in the `result` column.
fn result_name(error: &Error) -> String {
    match error.kind() {
        ErrorKind::Fault(fault) => format!("{fault:?}"),
        other => format!("{other:?}"),
    }
}

/// Runs an `expand` or `diff` case as one request under its limits: the
/// input is parsed, the ring of its variable is built, and the input is
/// expanded and converted back to a term, or differentiated.
fn run_case(case: &Case<'_>, limits: Limits) -> Result<Term, Error> {
    let c = &mut context(limits);
    let input = parse(case.input, c)?;
    let ring = PolynomialRing::new(Rationals, case.variable, c)?;
    if case.operation == "diff" {
        ring.differentiate(&input, c)
    } else {
        let polynomial = ring.expand(&input, c)?;
        ring.to_term(&polynomial, c)
    }
}

// ---------------------------------------------------------------------------
// The ring

// The variable follows the rule of symbol names of the term core, and the
// reserved names fail as `Term::symbol` fails; a ring charges one unit and
// one per byte of its name, after the check.
#[test]
fn the_variable_follows_the_rule_of_symbol_names() {
    let c = &mut default_context();
    for name in ["x", "t", "x_1", "_", "Var9"] {
        let before = c.work_used();
        let ring = polynomial_ring(name, c);
        assert_eq!(ring.variable(), name);
        assert_eq!(c.work_used() - before, 1 + name.len() as u64);
        assert_eq!(*ring.coefficient_ring(), Rationals);
    }
    for (name, start, end) in [("", 0, 0), ("1x", 0, 1), ("x-1", 1, 2), ("x y", 1, 2)] {
        let before = c.work_used();
        let error = PolynomialRing::new(Rationals, name, c).unwrap_err();
        assert_fault(&error, FaultKind::Syntax);
        assert_eq!(error.span(), Span::new(start, end), "{name:?}");
        assert_eq!(c.work_used(), before, "a rejected name charges nothing");
        let symbol = Term::symbol(name, c).unwrap_err();
        assert_eq!(symbol.kind(), error.kind());
        assert_eq!(symbol.span(), error.span());
    }
    for name in ["pi", "i", "undefined"] {
        let error = PolynomialRing::new(Rationals, name, c).unwrap_err();
        assert_fault(&error, FaultKind::Unsupported);
        assert_eq!(error.span(), Span::new(0, name.len()));
    }
}

// The polynomials of a ring are `Polynomial<Rationals>`, which is
// `Polynomial`, and their `Debug` view is shallow.
#[test]
fn polynomials_are_opaque_and_their_debug_view_is_shallow() {
    let c = &mut default_context();
    let ring: PolynomialRing<Rationals> = polynomial_ring("x", c);
    let x: Polynomial<Rationals> = ring.generator(c).unwrap();
    let same: Polynomial = x.clone();
    assert_eq!(
        format!("{same:?}"),
        "Polynomial { degree: Some(1), terms: 1, .. }"
    );
    let zero = ring.zero(c).unwrap();
    assert!(zero.is_zero());
    assert_eq!(zero.degree(), None);
    assert!(zero.degrees().is_empty() && zero.coefficients().is_empty());
    assert_eq!(
        format!("{zero:?}"),
        "Polynomial { degree: None, terms: 0, .. }"
    );
    let big = polynomial(&ring, "(x + 1)^40", c);
    assert_eq!(
        format!("{big:?}"),
        "Polynomial { degree: Some(40), terms: 41, .. }"
    );
}

// ---------------------------------------------------------------------------
// Charges

// Every operation charges fixed amounts: one unit per loop step, the
// coefficient operations of the rationals one unit each on the one-word
// coefficients here, and one unit for each result after its checks.
#[test]
fn operations_charge_the_amounts_of_the_charge_table() {
    let c = &mut default_context();
    let ring = polynomial_ring("x", c);
    // The zero: its result. The one and $x$: the one of $\mathbb{Q}$ and
    // the result. A constant: the result; the zero test is free.
    assert_eq!(work(c, |c| ring.zero(c).unwrap()), 1);
    assert_eq!(work(c, |c| ring.one(c).unwrap()), 1 + 1);
    assert_eq!(work(c, |c| ring.generator(c).unwrap()), 1 + 1);
    let five = Rational::from(5_i64);
    assert_eq!(work(c, |c| ring.constant(&five, c).unwrap()), 1);
    let zero = Rational::from(0_i64);
    assert_eq!(work(c, |c| ring.constant(&zero, c).unwrap()), 1);
    let x = ring.generator(c).unwrap();
    let one = ring.one(c).unwrap();
    // $x + 1$: two merge steps and the result.
    let sum = ring.add(&x, &one, c).unwrap();
    assert_eq!(work(c, |c| ring.add(&x, &one, c).unwrap()), 2 + 1);
    // $(x + 1) + (x + 1)$: two steps, two additions of coefficients and the
    // result; $(x + 1) - (x + 1)$ the same with subtractions.
    assert_eq!(work(c, |c| ring.add(&sum, &sum, c).unwrap()), 2 + 2 + 1);
    assert_eq!(
        work(c, |c| ring.subtract(&sum, &sum, c).unwrap()),
        2 + 2 + 1
    );
    // $1 - x$: two steps, the negation of the term of $x$ and the result.
    assert_eq!(work(c, |c| ring.subtract(&one, &x, c).unwrap()), 2 + 1 + 1);
    // $-(x + 1)$: one step and one negation per term, and the result.
    assert_eq!(work(c, |c| ring.negate(&sum, c).unwrap()), 2 * 2 + 1);
    // $(x + 1)(x + 1)$: two rows, four product steps with four products;
    // the second row is merged into the first, three steps and one
    // addition; and the result.
    let square = ring.multiply(&sum, &sum, c).unwrap();
    assert_eq!(
        work(c, |c| ring.multiply(&sum, &sum, c).unwrap()),
        2 + 4 * 2 + 3 + 1 + 1
    );
    // $(x + 1)^2$: a copy, one unit per term and the result; one bit below
    // the highest, one unit and a squaring. $(x + 1)^0$: the one.
    assert_eq!(
        work(c, |c| ring.power(&sum, 2, c).unwrap()),
        (2 + 1) + 1 + 15
    );
    assert_eq!(work(c, |c| ring.power(&sum, 0, c).unwrap()), 1 + 1);
    // $(x + 1)^5$, with $5 = 101_2$: the copy; the bit of value 2, unset,
    // one unit and a squaring of $x + 1$; the bit of value 1, set, one unit,
    // a squaring of $(x + 1)^2$ and a product by $x + 1$.
    let fourth = ring.power(&square, 2, c).unwrap();
    let squaring = work(c, |c| ring.multiply(&square, &square, c).unwrap());
    let times = work(c, |c| ring.multiply(&fourth, &sum, c).unwrap());
    assert_eq!(
        work(c, |c| ring.power(&sum, 5, c).unwrap()),
        3 + (1 + 15) + (1 + squaring + times)
    );
    // The derivative of $x^2 + 2x + 1$: one step per term, and for each term
    // of positive degree the integer $d \cdot 1$ and a product; the result.
    assert_eq!(
        work(c, |c| ring.derivative(&square, c).unwrap()),
        3 + 2 * 2 + 1
    );
}

// The expansion charges one unit per node it visits and one per byte of the
// shorter of a symbol name and the variable name, besides the operations of
// the ring.
#[test]
fn the_expansion_charges_its_nodes_and_the_operations_of_the_ring() {
    let c = &mut default_context();
    let ring = polynomial_ring("x", c);
    // A number: the node and its constant.
    let two = term("2", c);
    assert_eq!(work(c, |c| ring.expand(&two, c).unwrap()), 1 + 1);
    // The variable: the node, its byte and $x$.
    let x = term("x", c);
    assert_eq!(work(c, |c| ring.expand(&x, c).unwrap()), 1 + 1 + 2);
    // $x + 1$: the sum and its constant 1; the core $x$, 4; the constant of
    // its coefficient 1, the product of the constant and $x$, a row of one
    // step and one product and the result; the sum of the total 1 and $x$,
    // whose term comes after the constant: one appended term and the result.
    let sum = term("x + 1", c);
    assert_eq!(
        work(c, |c| ring.expand(&sum, c).unwrap()),
        (1 + 1) + 4 + (1 + (1 + 2 + 1) + (1 + 1))
    );
    // A power: its node, its base and the power of the ring.
    let square = term("x^2", c);
    let (base, exponent) = square.as_power().unwrap();
    let base_work = work(c, |c| ring.expand(base, c).unwrap());
    let base_polynomial = ring.expand(base, c).unwrap();
    let exponent = u64::try_from(exponent).unwrap();
    let power_work = work(c, |c| ring.power(&base_polynomial, exponent, c).unwrap());
    assert_eq!(
        work(c, |c| ring.expand(&square, c).unwrap()),
        1 + base_work + power_work
    );
    // A product: its node and the constant of its coefficient, then for each
    // stored factor in turn its expansion and the product with the total.
    let product = term("(x - 1)*(x + 2)", c);
    let (coefficient, factors) = product.as_product().unwrap();
    let mut product_work = 1 + work(c, |c| ring.constant(coefficient, c).unwrap());
    let mut total = ring.constant(coefficient, c).unwrap();
    for factor in factors {
        product_work += work(c, |c| ring.expand(factor, c).unwrap());
        let polynomial = ring.expand(factor, c).unwrap();
        product_work += work(c, |c| ring.multiply(&total, &polynomial, c).unwrap());
        total = ring.multiply(&total, &polynomial, c).unwrap();
    }
    assert_eq!(work(c, |c| ring.expand(&product, c).unwrap()), product_work);
    // A longer variable name charges the bytes of the shorter name.
    let long = PolynomialRing::new(Rationals, "abc", c).unwrap();
    let symbol = term("abc", c);
    assert_eq!(work(c, |c| long.expand(&symbol, c).unwrap()), 1 + 3 + 2);
    let short = term("ab", c);
    let error = long.expand(&short, c).unwrap_err();
    assert_fault(&error, FaultKind::UnknownSymbol);
    assert_eq!(work(c, |c| long.expand(&short, c).unwrap_err()), 1 + 2);
    // The conversion back: one unit per term and the constructors of the
    // term core, which it calls in this order.
    // A term of degree 1 is the product of its coefficient and the symbol
    // itself, with no power.
    let linear = polynomial(&ring, "2*x + 1", c);
    let converted = work(c, |c| ring.to_term(&linear, c).unwrap());
    let replayed = work(c, |c| {
        let x = Term::symbol("x", c).unwrap();
        let constant = Term::number(Rational::from(1_i64), c).unwrap();
        let two = Term::number(Rational::from(2_i64), c).unwrap();
        let monomial = Term::product(&[two, x], c).unwrap();
        Term::sum(&[constant, monomial], c).unwrap()
    });
    assert_eq!(converted, 2 + replayed);
    let polynomial = polynomial(&ring, "3*x^2 - 1", c);
    let converted = work(c, |c| ring.to_term(&polynomial, c).unwrap());
    let replayed = work(c, |c| {
        let x = Term::symbol("x", c).unwrap();
        let constant = Term::number(Rational::from(-1_i64), c).unwrap();
        let three = Term::number(Rational::from(3_i64), c).unwrap();
        let square = x.power(2, c).unwrap();
        let monomial = Term::product(&[three, square], c).unwrap();
        Term::sum(&[constant, monomial], c).unwrap()
    });
    assert_eq!(converted, 2 + replayed);
    // A constant builds no symbol: one unit for its term, the number and
    // the sum.
    let constant = ring.constant(&rational(7, 3), c).unwrap();
    let converted = work(c, |c| ring.to_term(&constant, c).unwrap());
    let replayed = work(c, |c| {
        let number = Term::number(rational(7, 3), c).unwrap();
        Term::sum(&[number], c).unwrap()
    });
    assert_eq!(converted, 1 + replayed);
    // The zero polynomial is the number 0, its empty sum.
    let zero = ring.zero(c).unwrap();
    let converted = work(c, |c| ring.to_term(&zero, c).unwrap());
    assert_eq!(converted, work(c, |c| Term::sum(&[], c).unwrap()));
}

// The charges are incremental: every operation, under every budget below
// its work, fails with `max_work` and returns nothing, and succeeds with
// its work; the work does not depend on the other limits.
#[test]
fn every_operation_is_charged_step_by_step() {
    type Operation = fn(&PolynomialRing, &Polynomial, &Polynomial, &Term, &mut Context) -> bool;
    let operations: [(&str, Operation); 6] = [
        ("add", |ring, a, b, _, c| ring.add(a, b, c).is_ok()),
        ("subtract", |ring, a, b, _, c| {
            ring.subtract(a, b, c).is_ok()
        }),
        ("multiply", |ring, a, b, _, c| {
            ring.multiply(a, b, c).is_ok()
        }),
        ("power", |ring, a, _, _, c| ring.power(a, 7, c).is_ok()),
        ("derivative", |ring, a, _, _, c| {
            ring.derivative(a, c).is_ok()
        }),
        ("expand", |ring, _, _, t, c| ring.expand(t, c).is_ok()),
    ];
    let setup = &mut default_context();
    let ring = polynomial_ring("x", setup);
    let a = polynomial(&ring, "x^3 - 2*x + 1/2", setup);
    let b = polynomial(&ring, "x^2 + 2*x - 5", setup);
    let input = term("(x - 1)*(x + 1)^3 - x^4", setup);
    for (name, operation) in operations {
        let mut charges = Vec::new();
        for limits in [Limits::new(), wide()] {
            let c = &mut context(limits);
            assert!(operation(&ring, &a, &b, &input, c), "{name}");
            charges.push(c.work_used());
        }
        assert_eq!(
            charges[0], charges[1],
            "{name}: the same work under every limits"
        );
        let full = charges[0];
        for budget in 0..full {
            let c = &mut context(Limits::new().with_max_work(budget));
            assert!(!operation(&ring, &a, &b, &input, c), "{name} with {budget}");
            assert!(c.work_used() <= budget, "{name} with {budget}");
        }
        let c = &mut context(Limits::new().with_max_work(full));
        assert!(operation(&ring, &a, &b, &input, c), "{name} with {full}");
        let c = &mut context(Limits::new().with_max_work(full - 1));
        let error = match name {
            "expand" => ring.expand(&input, c).unwrap_err(),
            "derivative" => ring.derivative(&a, c).unwrap_err(),
            "power" => ring.power(&a, 7, c).unwrap_err(),
            "multiply" => ring.multiply(&a, &b, c).unwrap_err(),
            "subtract" => ring.subtract(&a, &b, c).unwrap_err(),
            _ => ring.add(&a, &b, c).unwrap_err(),
        };
        assert_limit(&error, LimitField::Work);
    }
}

// A request failure of a charge ends an operation: a cancelled request
// fails at the first charge, with nothing built.
#[test]
fn a_cancelled_request_ends_an_operation_at_its_first_charge() {
    let flag = CancelFlag::new();
    let c = &mut Context::new(Limits::new(), flag.clone());
    let ring = polynomial_ring("x", c);
    let sum = polynomial(&ring, "x + 1", c);
    let input = term("(x + 1)^9", c);
    flag.cancel();
    let before = c.work_used();
    assert_eq!(
        ring.multiply(&sum, &sum, c).unwrap_err().kind(),
        ErrorKind::Cancelled
    );
    assert_eq!(
        ring.expand(&input, c).unwrap_err().kind(),
        ErrorKind::Cancelled
    );
    assert_eq!(ring.zero(c).unwrap_err().kind(), ErrorKind::Cancelled);
    assert_eq!(c.work_used(), before);
}

// ---------------------------------------------------------------------------
// The limits of the degree and of the number of terms

// The degree of a product, a power and the variable is checked against
// `max_exponent` before any charge of the operation, in checked arithmetic.
#[test]
fn the_degree_is_checked_against_max_exponent_before_the_work() {
    let limits = Limits::new().with_max_exponent(150);
    let c = &mut context(limits);
    let ring = polynomial_ring("x", c);
    let input = term("(x^100 + 1)*(x^100 - 1)", c);
    let before = c.work_used();
    let error = ring.expand(&input, c).unwrap_err();
    assert_limit(&error, LimitField::Exponent);
    let exceeded = error.exceeded().unwrap();
    assert_eq!(exceeded.allowed(), 150);
    assert_eq!(exceeded.amount(), LimitAmount::Required(200));
    assert_eq!(exceeded.scope(), None);
    assert!(c.work_used() > before, "the factors were expanded first");
    // The product itself charges nothing before it fails.
    let high = polynomial(&ring, "x^100 + 1", c);
    let rejected = work(c, |c| {
        let error = ring.multiply(&high, &high, c).unwrap_err();
        assert_limit(&error, LimitField::Exponent);
    });
    assert_eq!(rejected, 0);
    // A power checks its exponent, then its degree, before any charge: the
    // exponent also for a base of degree 0 and for the zero polynomial,
    // whose powers have no degree beyond the limit, and before a degree
    // beyond it.
    let x = ring.generator(c).unwrap();
    let square = ring.power(&x, 2, c).unwrap();
    let one = ring.one(c).unwrap();
    let zero = ring.zero(c).unwrap();
    for (base, exponent, amount) in [
        (&x, 151, 151),
        (&square, 76, 152),
        (&one, 151, 151),
        (&zero, 151, 151),
        (&square, 151, 151),
    ] {
        let rejected = work(c, |c| {
            let error = ring.power(base, exponent, c).unwrap_err();
            assert_limit(&error, LimitField::Exponent);
            assert_eq!(
                error.exceeded().unwrap().amount(),
                LimitAmount::Required(amount)
            );
        });
        assert_eq!(rejected, 0);
    }
    // A constant has the degree 0 under every exponent within the limit.
    assert_eq!(
        pairs(&ring.power(&one, 150, c).unwrap()),
        expected(&[(0, "1")])
    );
    // The degrees one above the limit fail, before any charge, and a degree
    // at the limit passes.
    let tall = polynomial(&ring, "x^100 + 1", c);
    let short = polynomial(&ring, "x^50 - 1", c);
    let below = &mut context(Limits::new().with_max_exponent(149));
    for rejected in [
        work(below, |below| {
            let error = ring.multiply(&tall, &short, below).unwrap_err();
            assert_limit(&error, LimitField::Exponent);
            assert_eq!(
                error.exceeded().unwrap().amount(),
                LimitAmount::Required(150)
            );
        }),
        work(below, |below| {
            let error = ring.power(&square, 75, below).unwrap_err();
            assert_limit(&error, LimitField::Exponent);
            assert_eq!(
                error.exceeded().unwrap().amount(),
                LimitAmount::Required(150)
            );
        }),
    ] {
        assert_eq!(rejected, 0);
    }
    let product = ring.multiply(&tall, &short, c).unwrap();
    assert_eq!(product.degree(), Some(150));
    assert_eq!(ring.power(&square, 75, c).unwrap().degree(), Some(150));
    // The variable itself has the degree 1.
    let c = &mut context(Limits::new().with_max_exponent(0));
    let ring = polynomial_ring("x", c);
    assert_limit(&ring.generator(c).unwrap_err(), LimitField::Exponent);
    assert_eq!(c.work_used(), 2, "only the ring was charged");
    // A degree beyond `u64::MAX` exceeds every limit.
    let c = &mut context(wide().with_max_exponent(u64::MAX));
    let ring = polynomial_ring("x", c);
    let x = ring.generator(c).unwrap();
    let high = ring.power(&x, i64::MAX as u64, c).unwrap();
    assert_eq!(high.degree(), Some(i64::MAX as u64));
    let error = ring.multiply(&high, &x, c).unwrap_err();
    assert_limit(&error, LimitField::Exponent);
    let exceeded = error.exceeded().unwrap();
    assert_eq!(exceeded.allowed(), i64::MAX as u64);
    let error = ring.multiply(&high, &high, c).unwrap_err();
    assert_eq!(
        error.exceeded().unwrap().amount(),
        LimitAmount::Required(u64::MAX - 1)
    );
    let error = ring.power(&high, 3, c).unwrap_err();
    assert_eq!(
        error.exceeded().unwrap().amount(),
        LimitAmount::Bound(u64::MAX)
    );
}

// The number of terms is bounded through the storage cost of a polynomial,
// checked with `check_storage` at scope `Value`: a polynomial of ten terms
// costs 53 nodes, so under `max_nodes = 40` the expansion of
// $1 + x + \dots + x^9$, whose term costs 18 nodes, fails when its total
// reaches eight terms.
#[test]
fn the_number_of_terms_is_bounded_through_the_storage_cost() {
    let source = "1 + x + x^2 + x^3 + x^4 + x^5 + x^6 + x^7 + x^8 + x^9";
    let wide_context = &mut context(wide());
    let ring = polynomial_ring("x", wide_context);
    let input = term(source, wide_context);
    assert_eq!(input.size(), 18);
    let all = ring.expand(&input, wide_context).unwrap();
    assert_eq!(all.degrees().len(), 10);
    assert_eq!(ring.storage(&all).nodes, 1 + 3 + 8 * 5 + 9);
    let c = &mut context(Limits::new().with_max_nodes(40));
    let error = ring.expand(&input, c).unwrap_err();
    assert_limit(&error, LimitField::Nodes);
    let exceeded = error.exceeded().unwrap();
    assert_eq!(exceeded.scope(), Some(LimitScope::Value));
    assert_eq!(exceeded.allowed(), 40);
    assert_eq!(exceeded.amount(), LimitAmount::Required(1 + 3 + 6 * 5 + 7));
    // The bytes are checked after the nodes: $1 + x + x^2 + x^3$ costs
    // $5 + 10 + 20 + 20 + 3 \cdot 4 = 67$ bytes.
    let c = &mut context(Limits::new().with_max_storage_bytes(64));
    let error = ring.expand(&input, c).unwrap_err();
    assert_limit(&error, LimitField::StorageBytes);
    let exceeded = error.exceeded().unwrap();
    assert_eq!(exceeded.scope(), Some(LimitScope::Value));
    assert_eq!(exceeded.amount(), LimitAmount::Required(67));
    // The open frames and the reserved temporaries count as well.
    let c = &mut default_context();
    let x = ring.generator(c).unwrap();
    let reserved = c.reserve(Storage::new(8_190, 0)).unwrap();
    let error = ring.add(&x, &x, c).unwrap_err();
    assert_limit(&error, LimitField::Nodes);
    c.release(reserved);
    assert_eq!(pairs(&ring.add(&x, &x, c).unwrap()), expected(&[(1, "2")]));
    // A product checks each partial sum of its rows: the first row of
    // $(x - 1)(x^3 + x^2 + x + 1)$ costs 17 nodes, although the product
    // $x^4 - 1$ costs 7.
    let a = polynomial(&ring, "x^3 + x^2 + x + 1", wide_context);
    let b = polynomial(&ring, "x - 1", wide_context);
    let product = ring.multiply(&b, &a, wide_context).unwrap();
    assert_eq!(pairs(&product), expected(&[(0, "-1"), (4, "1")]));
    assert_eq!(ring.storage(&product).nodes, 7);
    assert_eq!(ring.storage(&a).nodes, 17);
    let c = &mut context(Limits::new().with_max_nodes(16));
    let error = ring.multiply(&b, &a, c).unwrap_err();
    assert_limit(&error, LimitField::Nodes);
    assert_eq!(
        error.exceeded().unwrap().amount(),
        LimitAmount::Required(17)
    );
}

// A partial sum of the rows of a product can cost more than every row and
// than the product: the rows of $(1 + x + x^2)(1 - x^2 + x^4)$ cost at most
// 17 nodes and the product $1 + x - x^3 + x^5 + x^6$ costs 23, but the sum of
// the first two rows, $1 + x - x^2 - x^3 + x^4 + x^5$, costs 29.
#[test]
fn a_product_fails_at_a_partial_sum_above_every_row_and_the_product() {
    let wide_context = &mut context(wide());
    let ring = polynomial_ring("x", wide_context);
    let a = polynomial(&ring, "1 + x + x^2", wide_context);
    let b = polynomial(&ring, "1 - x^2 + x^4", wide_context);
    let product = ring.multiply(&a, &b, wide_context).unwrap();
    assert_eq!(ring.storage(&product).nodes, 23);
    let c = &mut context(Limits::new().with_max_nodes(28));
    let error = ring.multiply(&a, &b, c).unwrap_err();
    assert_limit(&error, LimitField::Nodes);
    assert_eq!(
        error.exceeded().unwrap().amount(),
        LimitAmount::Required(29)
    );
}

// A product with the zero polynomial runs no row, and its result is checked
// as every result is: under `max_nodes = 0` the zero polynomial itself does
// not fit.
#[test]
fn a_product_with_zero_is_checked_as_every_result() {
    let wide_context = &mut context(wide());
    let ring = polynomial_ring("x", wide_context);
    let zero = ring.zero(wide_context).unwrap();
    let x = ring.generator(wide_context).unwrap();
    let c = &mut context(Limits::new().with_max_nodes(0));
    assert_limit(&ring.zero(c).unwrap_err(), LimitField::Nodes);
    assert_limit(&ring.multiply(&zero, &x, c).unwrap_err(), LimitField::Nodes);
    assert_limit(&ring.multiply(&x, &zero, c).unwrap_err(), LimitField::Nodes);
}

// The storage formula of a polynomial: the zero polynomial $(1, 4)$; a
// constant $c$ its rational and the variable name once; a term of degree 1
// $(3, \mathrm{rb}(c) + \ell + 4)$, of degree $k \ge 2$
// $(5, \mathrm{rb}(c) + \ell + \lvert k \rvert + 12)$, and $(1, 4)$ per
// addition.
#[test]
fn the_storage_formula_of_polynomials() {
    let c = &mut context(wide());
    for (name, length) in [("x", 1_u64), ("abc", 3)] {
        let ring = polynomial_ring(name, c);
        let cost = |source: &str, c: &mut Context| {
            let input = parse(&source.replace('x', name), c).unwrap();
            let polynomial = ring.expand(&input, c).unwrap();
            ring.storage(&polynomial)
        };
        let zero = ring.zero(c).unwrap();
        assert_eq!(ring.storage(&zero), Storage::new(1, 4));
        // rb(5) = 3 + 1 + 3, rb(1/2) = 1 + 2 + 3.
        assert_eq!(cost("5", c), Storage::new(1, 7 + length));
        assert_eq!(cost("x", c), Storage::new(3, 5 + length + 4));
        assert_eq!(cost("2*x", c), Storage::new(3, 6 + length + 4));
        assert_eq!(cost("x^2", c), Storage::new(5, 5 + length + 2 + 12));
        assert_eq!(cost("x^5/2", c), Storage::new(5, 6 + length + 3 + 12));
        assert_eq!(
            cost("x^5/2 + 2*x - 5", c),
            Storage::new(5 + 3 + 1 + 2, (6 + length + 15) + (6 + length + 4) + 7 + 8)
        );
        // The coefficient $2^{100}$ costs its 101 bits.
        assert_eq!(
            cost("2^100*x^4096", c),
            Storage::new(5, 101 + 1 + 3 + length + 13 + 12)
        );
        // The cost of a polynomial is its terms' and the variable's, with
        // the cost of each coefficient from `measure` of the coefficient
        // ring.
        let polynomial = {
            let input = parse(&"3*x^7 + x".replace('x', name), c).unwrap();
            ring.expand(&input, c).unwrap()
        };
        let mut nodes = 0;
        let mut bytes = 0;
        for (degree, coefficient) in polynomial.degrees().iter().zip(polynomial.coefficients()) {
            let own = ring.coefficient_ring().measure(coefficient);
            nodes += own.nodes + if *degree == 1 { 2 } else { 4 };
            bytes += own.bytes + length + if *degree == 1 { 4 } else { 3 + 12 };
        }
        assert_eq!(
            ring.storage(&polynomial),
            Storage::new(nodes + 1, bytes + 4)
        );
    }
}

// ---------------------------------------------------------------------------
// The expansion

// Numbers, the variable, sums, products and powers expand into their
// polynomials, and coefficients that cancel leave no term.
#[test]
fn terms_expand_into_their_polynomials() {
    let c = &mut default_context();
    let ring = polynomial_ring("x", c);
    let cases: [(&str, &[(u64, &str)]); 9] = [
        ("0", &[]),
        ("-3/4", &[(0, "-3/4")]),
        ("x", &[(1, "1")]),
        ("2*x^3 - x + 1/2", &[(0, "1/2"), (1, "-1"), (3, "2")]),
        ("(x - 1)*(x + 1)", &[(0, "-1"), (2, "1")]),
        ("(x + 1)^3", &[(0, "1"), (1, "3"), (2, "3"), (3, "1")]),
        ("x*(x + 2)^2 - x^3", &[(1, "4"), (2, "4")]),
        ("(x/2 + 1/3)^2", &[(0, "1/9"), (1, "1/3"), (2, "1/4")]),
        ("(x + 1)^2 - x^2 - 2*x - 1", &[]),
    ];
    for (source, terms) in cases {
        let polynomial = polynomial(&ring, source, c);
        assert_eq!(pairs(&polynomial), expected(terms), "{source}");
    }
    // A sum of powers of a sum cancels in the polynomial, not in the term.
    let input = term("(x + 1)^2 - (x - 1)^2 - 4*x", c);
    assert_eq!(show(&input, c), "-4*x - (-1 + x)^2 + (1 + x)^2");
    assert!(ring.expand(&input, c).unwrap().is_zero());
    let partial = polynomial(&ring, "(x + 1)^2 - (x - 1)^2 + x^5", c);
    assert_eq!(pairs(&partial), expected(&[(1, "4"), (5, "1")]));
}

// Coefficients that cancel leave no term, in every operation: the zero
// polynomial has no term, and no polynomial keeps a coefficient 0.
#[test]
fn coefficients_that_cancel_leave_no_term() {
    let c = &mut default_context();
    let ring = polynomial_ring("x", c);
    let a = polynomial(&ring, "x^3 + 2*x - 1", c);
    let b = polynomial(&ring, "x^2 - 2*x + 1", c);
    let sum = ring.add(&a, &b, c).unwrap();
    assert_eq!(pairs(&sum), expected(&[(2, "1"), (3, "1")]));
    let difference = ring.subtract(&a, &a, c).unwrap();
    assert!(difference.is_zero());
    assert!(difference.degrees().is_empty() && difference.coefficients().is_empty());
    assert_eq!(ring.storage(&difference), Storage::new(1, 4));
    let negated = ring.negate(&a, c).unwrap();
    assert!(ring.add(&a, &negated, c).unwrap().is_zero());
    // The rows of $(x - 1)(x + 1)$ cancel in the degree 1.
    let product = polynomial(&ring, "(x - 1)*(x + 1)", c);
    assert_eq!(product.degrees(), &[0, 2]);
    // A constant of zero and the derivative of a constant are zero.
    assert!(ring.constant(&Rational::from(0_i64), c).unwrap().is_zero());
    let seven = polynomial(&ring, "7", c);
    assert!(ring.derivative(&seven, c).unwrap().is_zero());
    // The expansion of a sum whose monomials cancel is zero, and so is its
    // term.
    for source in [
        "(x + 1)^2 - x^2 - 2*x - 1",
        "(x + 1)^8 - (x + 1)^8",
        "x*(x + 1) - x^2 - x",
    ] {
        let zero = polynomial(&ring, source, c);
        assert!(zero.is_zero(), "{source}");
        assert_eq!(show(&ring.to_term(&zero, c).unwrap(), c), "0");
    }
    // A monomial whose core expands to zero leaves a total that is not zero
    // as it is.
    let cases: [(&str, &[(u64, &str)]); 3] = [
        ("1 + ((x + 1)^2 - x^2 - 2*x - 1)^2", &[(0, "1")]),
        ("x + ((x + 1)^2 - x^2 - 2*x - 1)^2", &[(1, "1")]),
        ("3*x^2 + 5*((x + 1)^2 - x^2 - 2*x - 1)^3", &[(2, "3")]),
    ];
    for (source, terms) in cases {
        let kept = polynomial(&ring, source, c);
        assert_eq!(pairs(&kept), expected(terms), "{source}");
    }
    for polynomial in [&sum, &product, &a, &negated] {
        let zero = Rational::from(0_i64);
        assert!(polynomial.coefficients().iter().all(|value| *value != zero));
        assert!(
            polynomial
                .degrees()
                .windows(2)
                .all(|pair| pair[0] < pair[1])
        );
    }
}

// A power with a negative exponent fails with `NotPolynomial` once its base
// is expanded, the witnesses of the term core among them: a base that holds
// the variable and no other symbol, even one whose polynomial is a
// constant.
#[test]
fn negative_powers_whose_base_holds_the_variable_are_not_polynomials() {
    let c = &mut default_context();
    let ring = polynomial_ring("x", c);
    for source in [
        "1/x",
        "x^(-2)",
        "(x^2 - 1)/(x - 1)",
        "x*x^(-1)",
        "x^2*x^(-1)",
        "0*x^(-1)",
        "(x^(-1))^0",
        "x^(-1) - x^(-1) + x",
        "((x + 1)^2 - x^2 - 2*x)^(-1)",
        "3 + 2*(1 + x)^(-3)",
    ] {
        let input = term(source, c);
        let error = ring.expand(&input, c).unwrap_err();
        assert_fault(&error, FaultKind::NotPolynomial);
        assert_eq!(error.span(), None, "{source}");
    }
    // The witnesses are kept by the term core.
    assert_eq!(show(&term("0*x^(-1)", c), c), "0*x^(-1)");
    assert_eq!(show(&term("x^(-1) - x^(-1) + x", c), c), "x + 0*x^(-1)");
    // The same terms in another variable fail at their first other symbol.
    let other = PolynomialRing::new(Rationals, "y", c).unwrap();
    let input = term("x*x^(-1)", c);
    assert_fault(
        &other.expand(&input, c).unwrap_err(),
        FaultKind::UnknownSymbol,
    );
}

// A named constant is not a polynomial over the rationals: `expand` of
// $\pi$ and of $\pi x$, and `differentiate` of $x + \pi$, fail with
// `NotPolynomial`, as a call does.
#[test]
fn constants_are_not_polynomials() {
    let c = &mut default_context();
    let ring = polynomial_ring("x", c);
    let x = Term::symbol("x", c).unwrap();
    let pi = Term::constant("pi", c).unwrap();
    let pi_x = Term::product(&[pi.clone(), x.clone()], c).unwrap();
    for input in [&pi, &pi_x] {
        let error = ring.expand(input, c).unwrap_err();
        assert_fault(&error, FaultKind::NotPolynomial);
    }
    let shifted = Term::sum(&[x, pi], c).unwrap();
    let error = ring.differentiate(&shifted, c).unwrap_err();
    assert_fault(&error, FaultKind::NotPolynomial);
}

// A condition has a shape in a term, and no value.
#[test]
fn conditions_are_not_polynomials() {
    let c = &mut default_context();
    let ring = polynomial_ring("x", c);
    let x = Term::symbol("x", c).unwrap();
    let zero = Term::number(Rational::from(0_i64), c).unwrap();
    let positive = Term::comparison(Relation::Gt, &x, &zero, c).unwrap();
    let error = ring.expand(&positive, c).unwrap_err();
    assert_fault(&error, FaultKind::NotPolynomial);
    let error = ring.differentiate(&positive, c).unwrap_err();
    assert_fault(&error, FaultKind::NotPolynomial);
}

// The first failure of the walk ends the expansion: the depth before any
// charge, then each node when it is entered, with its charge and the
// constant of a product or a sum, before its children, which follow in
// their stored order; the polynomial of a node is formed after theirs.
#[test]
fn failures_come_in_the_order_of_the_visit() {
    let c = &mut default_context();
    let ring = polynomial_ring("x", c);
    // A power is charged when it is entered, before its base: $y^{-1}$ and
    // $y^2$ charge their power, then $y$ and its byte, and only then fail
    // with `UnknownSymbol`, while $y$ alone fails with it within two units.
    for source in ["y^(-1)", "y^2"] {
        let input = term(source, c);
        for budget in 0..3 {
            let budgeted = &mut context(Limits::new().with_max_work(budget));
            let error = ring.expand(&input, budgeted).unwrap_err();
            assert_limit(&error, LimitField::Work);
        }
        let budgeted = &mut context(Limits::new().with_max_work(3));
        let error = ring.expand(&input, budgeted).unwrap_err();
        assert_fault(&error, FaultKind::UnknownSymbol);
        assert_eq!(budgeted.work_used(), 3, "{source}");
    }
    let input = term("y", c);
    let budgeted = &mut context(Limits::new().with_max_work(2));
    assert_fault(
        &ring.expand(&input, budgeted).unwrap_err(),
        FaultKind::UnknownSymbol,
    );
    // A product or a sum builds the constant of its coefficient or of its
    // constant when it is entered, before its first factor or core.
    for source in ["2*y", "y + 1"] {
        let input = term(source, c);
        let narrow = &mut context(Limits::new().with_max_nodes(0));
        let error = ring.expand(&input, narrow).unwrap_err();
        assert_limit(&error, LimitField::Nodes);
    }
    // A symbol is the variable only with the same bytes: another case of a
    // letter, or a later byte that differs, is another symbol.
    for (variable, symbol) in [("x", "X"), ("X", "x"), ("ab", "ac"), ("abc", "abd")] {
        let other = PolynomialRing::new(Rationals, variable, c).unwrap();
        let input = term(symbol, c);
        let error = other.expand(&input, c).unwrap_err();
        assert_fault(&error, FaultKind::UnknownSymbol);
    }
    for (source, fault) in [
        // A base that holds another symbol fails at that symbol, before its
        // negative exponent.
        ("(x + y)^(-1)", FaultKind::UnknownSymbol),
        ("y^(-1)", FaultKind::UnknownSymbol),
        // The factors of $x^{-1} y$ are sorted by their bases, $x$ first.
        ("y/x", FaultKind::NotPolynomial),
        ("x/y", FaultKind::UnknownSymbol),
        // The monomials of a sum are sorted by their cores: the symbol $y$
        // comes before the power $x^{-1}$.
        ("x^(-1) + y", FaultKind::UnknownSymbol),
        ("y^2 + x^(-1)", FaultKind::NotPolynomial),
    ] {
        let input = term(source, c);
        let error = ring.expand(&input, c).unwrap_err();
        assert_fault(&error, fault);
    }
    // A limit of an operation comes in the same order: the factor $x^{100}$
    // has the key $x$, before $z$, while the monomial $z$, a symbol, comes
    // before the power $x^{100}$. The terms are built under wider limits.
    let wide_context = &mut context(wide());
    let c = &mut context(Limits::new().with_max_exponent(50));
    for (source, exponent) in [("x^100*z", true), ("z*x^100", true), ("z + x^100", false)] {
        let input = term(source, wide_context);
        let error = ring.expand(&input, c).unwrap_err();
        if exponent {
            assert_limit(&error, LimitField::Exponent);
        } else {
            assert_fault(&error, FaultKind::UnknownSymbol);
        }
    }
    // The depth comes first of all, before any charge.
    let c = &mut context(Limits::new().with_max_depth(2));
    let input = term("(x + 1)^2*y", wide_context);
    assert_limit(&ring.expand(&input, c).unwrap_err(), LimitField::Depth);
    assert_eq!(c.work_used(), 0);
}

// The polynomials of a term are checked against the limits of the context
// that expands it, and a polynomial built under one context is checked
// against the limits of the context that uses it.
#[test]
fn polynomials_are_checked_against_the_receiving_limits() {
    let wide_context = &mut context(wide());
    let ring = polynomial_ring("x", wide_context);
    let input = term("2^5000*x^5000 + 1", wide_context);
    let high = ring.expand(&input, wide_context).unwrap();
    // The power $x^{5000}$ of the core comes before its coefficient.
    let c = &mut default_context();
    assert_limit(&ring.expand(&input, c).unwrap_err(), LimitField::Exponent);
    let c = &mut context(Limits::new().with_max_exponent(5000));
    assert_limit(
        &ring.expand(&input, c).unwrap_err(),
        LimitField::IntegerBits,
    );
    let c = &mut default_context();
    let one = ring.one(c).unwrap();
    let error = ring.add(&high, &one, c).unwrap_err();
    assert_limit(&error, LimitField::Exponent);
    let error = ring.to_term(&high, c).unwrap_err();
    assert_limit(&error, LimitField::IntegerBits);
    let c = &mut context(Limits::new().with_max_integer_bits(8192));
    let error = ring.to_term(&high, c).unwrap_err();
    assert_limit(&error, LimitField::Exponent);
    let c = &mut context(
        Limits::new()
            .with_max_integer_bits(8192)
            .with_max_exponent(5000),
    );
    let converted = ring.to_term(&high, c).unwrap();
    let back = ring.expand(&converted, c).unwrap();
    assert_eq!(pairs(&back), pairs(&high));
    // Every operation checks its result against the receiving limits, also
    // the copy with which a power of exponent 1 starts; the coefficients are
    // small, so that no coefficient operation fails first.
    let tall = polynomial(&ring, "x^5000 + 1", wide_context);
    let many = polynomial(
        &ring,
        "1 + x + x^2 + x^3 + x^4 + x^5 + x^6 + x^7 + x^8 + x^9",
        wide_context,
    );
    let narrow = &mut context(Limits::new().with_max_nodes(40));
    let error = ring.power(&many, 1, narrow).unwrap_err();
    assert_limit(&error, LimitField::Nodes);
    assert_eq!(
        error.exceeded().unwrap().amount(),
        LimitAmount::Required(53)
    );
    let c = &mut default_context();
    let one = ring.one(c).unwrap();
    for (error, degree) in [
        (ring.negate(&tall, c).unwrap_err(), 5000),
        (ring.derivative(&tall, c).unwrap_err(), 4999),
        (ring.subtract(&tall, &one, c).unwrap_err(), 5000),
    ] {
        assert_limit(&error, LimitField::Exponent);
        assert_eq!(
            error.exceeded().unwrap().amount(),
            LimitAmount::Required(degree)
        );
    }
    // The degree of a result is checked before its storage cost: a sum
    // beyond both reports the degree.
    let narrow = &mut context(Limits::new().with_max_nodes(3));
    let error = ring.add(&tall, &one, narrow).unwrap_err();
    assert_limit(&error, LimitField::Exponent);
    assert_eq!(
        error.exceeded().unwrap().amount(),
        LimitAmount::Required(5000)
    );
}

// The conversion back gives the canonical term of the polynomial, through
// the constructors of the term core, which reads back to the polynomial.
#[test]
fn polynomials_convert_back_to_canonical_terms() {
    let c = &mut default_context();
    let ring = polynomial_ring("x", c);
    for (source, text) in [
        ("0", "0"),
        ("7/3", "7/3"),
        ("x", "x"),
        ("-x", "-x"),
        ("(x - 1)*(x + 1)", "-1 + x^2"),
        ("(x + 1)^3", "1 + 3*x + 3*x^2 + x^3"),
        ("(x/2 - 1/3)^2", "1/9 - 1/3*x + 1/4*x^2"),
    ] {
        let polynomial = polynomial(&ring, source, c);
        let converted = ring.to_term(&polynomial, c).unwrap();
        assert_eq!(show(&converted, c), text, "{source}");
        let rebuilt = parse(text, c).unwrap();
        assert!(converted.equals(&rebuilt, c).unwrap(), "{source}");
        let back = ring.expand(&converted, c).unwrap();
        assert_eq!(pairs(&back), pairs(&polynomial), "{source}");
    }
    let t = PolynomialRing::new(Rationals, "t", c).unwrap();
    let polynomial = polynomial(&t, "(t - 2)^2", c);
    let converted = t.to_term(&polynomial, c).unwrap();
    assert_eq!(show(&converted, c), "4 - 4*t + t^2");
}

// The derivative by the variable: $(c x^d)' = (d \cdot 1) c x^{d - 1}$, with
// constants giving zero; `differentiate` is the expansion, the derivative
// and the conversion back.
#[test]
fn the_derivative_is_taken_by_the_variable() {
    let c = &mut default_context();
    let ring = polynomial_ring("x", c);
    for (source, terms) in [
        ("5", &[][..]),
        ("x", &[(0, "1")][..]),
        ("x^3/3 - 2*x + 7", &[(0, "-2"), (2, "1")][..]),
        ("(x + 1)^4", &[(0, "4"), (1, "12"), (2, "12"), (3, "4")][..]),
    ] {
        let polynomial = polynomial(&ring, source, c);
        let derivative = ring.derivative(&polynomial, c).unwrap();
        assert_eq!(pairs(&derivative), expected(terms), "{source}");
    }
    let input = term("(x + 1)^3", c);
    let derivative = ring.differentiate(&input, c).unwrap();
    assert_eq!(show(&derivative, c), "3 + 6*x + 3*x^2");
    let t = PolynomialRing::new(Rationals, "t", c).unwrap();
    let error = t.differentiate(&input, c).unwrap_err();
    assert_fault(&error, FaultKind::UnknownSymbol);
}

// Powers by repeated squaring agree with repeated products, $a^0 = 1$ also
// for $a = 0$, and powers of zero are zero.
#[test]
fn powers_agree_with_repeated_products() {
    let c = &mut context(wide());
    let ring = polynomial_ring("x", c);
    let base = polynomial(&ring, "x^2 - 3*x/2 + 1", c);
    let mut product = ring.one(c).unwrap();
    for exponent in 0..=17 {
        let power = ring.power(&base, exponent, c).unwrap();
        assert_eq!(pairs(&power), pairs(&product), "{exponent}");
        product = ring.multiply(&product, &base, c).unwrap();
    }
    let zero = ring.zero(c).unwrap();
    assert_eq!(
        pairs(&ring.power(&zero, 0, c).unwrap()),
        expected(&[(0, "1")])
    );
    assert!(ring.power(&zero, 5, c).unwrap().is_zero());
    let half = ring.constant(&rational(1, 2), c).unwrap();
    let power = ring.power(&half, 10, c).unwrap();
    assert_eq!(pairs(&power), expected(&[(0, "1/1024")]));
}

// Products take the operand with fewer terms as their rows, so a product of
// operands with different numbers of terms charges the same in both orders;
// with as many terms, the left operand gives the rows, and the two orders
// can charge differently.
#[test]
fn products_take_their_rows_from_the_operand_with_fewer_terms() {
    let c = &mut default_context();
    let ring = polynomial_ring("x", c);
    let small = polynomial(&ring, "x - 2", c);
    let large = polynomial(&ring, "x^9 + x^7 - x^4 + 3*x^2 + 1", c);
    let forward = work(c, |c| ring.multiply(&small, &large, c).unwrap());
    let backward = work(c, |c| ring.multiply(&large, &small, c).unwrap());
    assert_eq!(forward, backward);
    // Two rows of five products, the first row the total; the second row's
    // terms each lie between those of the total, so ten merge steps and no
    // addition.
    assert_eq!(forward, 2 + 2 * 5 * 2 + 10 + 1);
    // Two terms each: two rows of two products, the second row added to the
    // first, and the result. The rows of $x^2 + 1$ or $x^{10} + 1$ are
    // $x + 1$ and a row above it, appended in two steps, while the rows of
    // $x + 1$ interleave and are merged in four.
    let appended = 2 + 2 * 2 * 2 + 2 + 1;
    let merged = 2 + 2 * 2 * 2 + 4 + 1;
    assert_eq!((appended, merged), (13, 15));
    for source in ["x^2 + 1", "x^10 + 1"] {
        let wide_apart = polynomial(&ring, source, c);
        let linear = polynomial(&ring, "x + 1", c);
        let forward = work(c, |c| ring.multiply(&wide_apart, &linear, c).unwrap());
        let backward = work(c, |c| ring.multiply(&linear, &wide_apart, c).unwrap());
        assert_eq!((forward, backward), (appended, merged), "{source}");
        assert_eq!(
            pairs(&ring.multiply(&wide_apart, &linear, c).unwrap()),
            pairs(&ring.multiply(&linear, &wide_apart, c).unwrap())
        );
    }
}

// ---------------------------------------------------------------------------
// The answer vectors

// The non-polynomial input and the unknown symbol of the answer vectors,
// taken over from the profiles fixture: under their limits, their
// expansions fail with `NotPolynomial` and `UnknownSymbol`.
#[test]
fn rational_function_1_and_unknown_symbol_1_fail_with_their_faults() {
    for (id, fault) in [
        ("rational_function_1", FaultKind::NotPolynomial),
        ("unknown_symbol_1", FaultKind::UnknownSymbol),
    ] {
        let case = case(id);
        assert_eq!(case.operation, "expand");
        assert_eq!(case.result, format!("{fault:?}"));
        let (limits, _) = case_limits(&case);
        let error = run_case(&case, limits).unwrap_err();
        assert_fault(&error, fault);
    }
}

// The 27 expansions and derivatives of `vectors/r02.tsv` as host tests: each
// runs under its limits as one request, its result compared with the
// parsed answer through `Term::equals`, and each error by its kind and, for
// a resource limit, the field that its limits column sets.
#[test]
fn the_expand_and_diff_vectors_of_r02() {
    let selected: Vec<Case<'static>> = cases()
        .into_iter()
        .filter(|case| case.operation == "expand" || case.operation == "diff")
        .collect();
    let count = |operation: &str, result: Option<&str>| {
        selected
            .iter()
            .filter(|case| case.operation == operation)
            .filter(|case| result.is_none_or(|result| case.result == result))
            .count()
    };
    assert_eq!(selected.len(), 27);
    assert_eq!(count("expand", None), 21);
    assert_eq!(count("expand", Some("ok")), 18);
    assert_eq!(count("expand", Some("NotPolynomial")), 1);
    assert_eq!(count("expand", Some("UnknownSymbol")), 1);
    assert_eq!(count("expand", Some("ResourceLimit")), 1);
    assert_eq!(count("diff", None), 6);
    assert_eq!(count("diff", Some("ok")), 6);
    for case in &selected {
        let (limits, fields) = case_limits(case);
        match run_case(case, limits) {
            Ok(result) => {
                assert_eq!(case.result, "ok", "{}", case.id);
                let c = &mut context(wide());
                let answer = parse(case.answer, c).expect(case.id);
                assert!(
                    result.equals(&answer, c).unwrap(),
                    "{}: {} is not {}",
                    case.id,
                    show(&result, c),
                    case.answer
                );
            }
            Err(error) => {
                assert_eq!(result_name(&error), case.result, "{}: {error}", case.id);
                if error.kind() == ErrorKind::ResourceLimit {
                    let id = error.exceeded().unwrap().id().clone();
                    assert!(
                        fields.iter().any(|field| id == LimitId::Field(*field)),
                        "{}: {error}",
                        case.id
                    );
                }
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Depth

/// $t_0 = x + 1$ and $t_{i+1} = x t_i + 1$, of depth $2i + 2$: its polynomial
/// $1 + x + \dots + x^{i+1}$ grows with the depth.
fn growing_chain(steps: usize, c: &mut Context) -> Term {
    let x = Term::symbol("x", c).unwrap();
    let one = Term::number(Rational::from(1_i64), c).unwrap();
    let mut chain = Term::sum(&[x.clone(), one.clone()], c).unwrap();
    for _ in 0..steps {
        let scaled = Term::product(&[x.clone(), chain], c).unwrap();
        chain = Term::sum(&[scaled, one.clone()], c).unwrap();
    }
    chain
}

/// $t_0 = x + 1$ and $t_{i+1} = f t_i + 1$ with
/// $f = 1 + x + x^2 - x (x + 1)$, of depth $2i + 4$: $f$ expands to 1, so
/// the polynomial of $t_i$ is $x + 1 + i$, while the term keeps every level.
fn flat_chain(steps: usize, c: &mut Context) -> Term {
    let f = parse("1 + x + x^2 - x*(x + 1)", c).unwrap();
    let one = Term::number(Rational::from(1_i64), c).unwrap();
    let mut chain = parse("x + 1", c).unwrap();
    for _ in 0..steps {
        let scaled = Term::product(&[f.clone(), chain], c).unwrap();
        chain = Term::sum(&[scaled, one.clone()], c).unwrap();
    }
    chain
}

// Terms of depth beyond 100,000 are expanded and differentiated on a thread
// with a stack of 2 MiB, with `max_depth` above their depth: a chain whose
// polynomial stays small gives its result, and a chain whose polynomial
// grows with the depth runs out of work in the middle of the visit; neither
// overflows the stack.
#[test]
fn depth_100000_chains_expand_and_differentiate_on_a_2_mib_stack() {
    on_small_stack(|| {
        let c = &mut context(wide());
        let ring = polynomial_ring("x", c);
        let flat = flat_chain(50_000, c);
        assert_eq!(flat.depth(), 100_004);
        let polynomial = ring.expand(&flat, c).unwrap();
        assert_eq!(pairs(&polynomial), expected(&[(0, "50001"), (1, "1")]));
        let derivative = ring.differentiate(&flat, c).unwrap();
        assert_eq!(show(&derivative, c), "1");
        drop(flat);

        let growing = growing_chain(50_000, c);
        assert_eq!(growing.depth(), 100_002);
        let limits = Limits::new()
            .with_max_depth(1 << 20)
            .with_max_work(1_000_000);
        let c = &mut context(limits);
        let error = ring.expand(&growing, c).unwrap_err();
        assert_limit(&error, LimitField::Work);
        // The descent through the 50,000 levels was charged before the
        // budget ran out, while the visit returned through the levels.
        assert!(c.work_used() > 500_000, "{}", c.work_used());
        let c = &mut context(limits);
        assert_limit(
            &ring.differentiate(&growing, c).unwrap_err(),
            LimitField::Work,
        );
        drop(growing);
    });
}

// The entry compares the depth of the term with `max_depth` before any
// charge: a chain of depth 100,002 under the default limits fails at once.
#[test]
fn the_entry_rejects_a_term_deeper_than_max_depth() {
    on_small_stack(|| {
        let wide_context = &mut context(wide());
        let ring = polynomial_ring("x", wide_context);
        let deep = growing_chain(50_000, wide_context);
        let c = &mut default_context();
        let error = ring.expand(&deep, c).unwrap_err();
        assert_limit(&error, LimitField::Depth);
        let exceeded = error.exceeded().unwrap();
        assert_eq!(exceeded.allowed(), 128);
        assert_eq!(exceeded.amount(), LimitAmount::Required(100_002));
        assert_eq!(exceeded.scope(), None);
        assert_limit(
            &ring.differentiate(&deep, c).unwrap_err(),
            LimitField::Depth,
        );
        assert_eq!(c.work_used(), 0);
        // A term of depth `max_depth` passes the entry, and fails it under
        // a `max_depth` one below, before any charge.
        let shallow = growing_chain(63, wide_context);
        assert_eq!(shallow.depth(), 128);
        let polynomial = ring.expand(&shallow, c).unwrap();
        assert_eq!(polynomial.degree(), Some(64));
        let c = &mut context(Limits::new().with_max_depth(127));
        let error = ring.expand(&shallow, c).unwrap_err();
        assert_limit(&error, LimitField::Depth);
        assert_eq!(
            error.exceeded().unwrap().amount(),
            LimitAmount::Required(128)
        );
        assert_eq!(c.work_used(), 0);
    });
}

// ---------------------------------------------------------------------------
// One shared implementation

/// The product rule $(a b)' = a' b + a b'$ and the commutativity of the
/// product, written once for every coefficient ring whose zero test always
/// decides, through the methods of the ring alone.
fn product_rule_holds<K>(
    ring: &PolynomialRing<K>,
    a: &Polynomial<K>,
    b: &Polynomial<K>,
    c: &mut Context,
) -> bool
where
    K: CoefficientRing<Undecided = Infallible>,
{
    let product = ring.multiply(a, b, c).unwrap();
    let swapped = ring.multiply(b, a, c).unwrap();
    let left = ring.derivative(&product, c).unwrap();
    let first = ring
        .multiply(&ring.derivative(a, c).unwrap(), b, c)
        .unwrap();
    let second = ring
        .multiply(a, &ring.derivative(b, c).unwrap(), c)
        .unwrap();
    let right = ring.add(&first, &second, c).unwrap();
    let difference = ring.subtract(&left, &right, c).unwrap();
    let commutator = ring.subtract(&product, &swapped, c).unwrap();
    product.degrees() == swapped.degrees() && commutator.is_zero() && difference.is_zero()
}

/// $x^n$ through the methods of the ring alone: the generator and a power.
fn monomial<K>(ring: &PolynomialRing<K>, degree: u64, c: &mut Context) -> Polynomial<K>
where
    K: CoefficientRing<Undecided = Infallible>,
{
    let x = ring.generator(c).unwrap();
    ring.power(&x, degree, c).unwrap()
}

// The shared algorithms are generic over the coefficient-field trait: the
// helpers above are written for every such ring and instantiated here with
// $\mathbb{Q}$, and the polynomials of $\mathbb{Q}[x]$ have the one public
// type `Polynomial<K>`.
#[test]
fn the_shared_algorithms_are_generic_over_the_coefficient_trait() {
    let c = &mut default_context();
    let ring: PolynomialRing<Rationals> = polynomial_ring("x", c);
    let a = polynomial(&ring, "x^3 - 2*x + 1/2", c);
    let b = polynomial(&ring, "(x - 1/3)^4", c);
    assert!(product_rule_holds(&ring, &a, &b, c));
    let cube: Polynomial<Rationals> = monomial(&ring, 3, c);
    assert_eq!(pairs(&cube), expected(&[(3, "1")]));
    let three = ring
        .coefficient_ring()
        .from_integer(&Integer::from(3_i64), c)
        .unwrap();
    let scaled = ring.constant(&three, c).unwrap();
    let derivative = ring.derivative(&cube, c).unwrap();
    let square = monomial(&ring, 2, c);
    let expected_derivative = ring.multiply(&scaled, &square, c).unwrap();
    assert_eq!(pairs(&derivative), pairs(&expected_derivative));
}

// ---------------------------------------------------------------------------
// The polynomial ring as a coefficient ring

/// The work of `same_parent` of `left` and `right`, after asserting that it
/// gives `expected` in both orders, with the same work in both orders and
/// under the default and the wide limits, and that every budget below that
/// work fails with `max_work`.
fn compare<K>(
    left: &PolynomialRing<K>,
    right: &PolynomialRing<K>,
    expected: bool,
    label: &str,
) -> u64
where
    K: CoefficientRing<Undecided = Infallible>,
{
    let mut charges = Vec::new();
    for limits in [Limits::new(), wide()] {
        for (first, second) in [(left, right), (right, left)] {
            let c = &mut context(limits);
            assert_eq!(first.same_parent(second, c).unwrap(), expected, "{label}");
            charges.push(c.work_used());
        }
    }
    let full = charges[0];
    assert!(
        charges.iter().all(|charge| *charge == full),
        "{label}: {charges:?}"
    );
    for budget in 0..full {
        let c = &mut context(Limits::new().with_max_work(budget));
        let error = left.same_parent(right, c).unwrap_err();
        assert_limit(&error, LimitField::Work);
    }
    full
}

// `same_parent` of two polynomial rings is `true` exactly when their
// coefficient rings are the same parent and their variables have the same
// name: rings built apart from the same data are the same parent, and rings
// whose variables, coefficient rings or inner variables differ are not. It
// charges the `same_parent` of the coefficient ring, which is free for the
// rings of numbers, and then one unit per byte of the shorter variable
// name, also when the coefficient rings differ; so a budget of 0 fails even
// for $\mathbb F_5[x]$ and $\mathbb F_7[x]$. The amounts of the contract are
// pinned, and the others are the sum that the charge table states.
#[test]
fn polynomial_rings_compare_their_coefficient_rings_and_variables() {
    let c = &mut default_context();
    let q_x = polynomial_ring("x", c);
    let q_z = polynomial_ring("z", c);
    // The amounts that the contract states.
    let same_inner = compare(&q_x, &polynomial_ring("x", c), true, "Q[x]");
    assert_eq!(same_inner, 1);
    assert_eq!(
        compare(&q_x, &polynomial_ring("y", c), false, "Q[x], Q[y]"),
        1
    );
    let f5 = PrimeField::new(5, c).unwrap();
    let f7 = PrimeField::new(7, c).unwrap();
    let f7_x = PolynomialRing::new(f7, "x", c).unwrap();
    let f5_x = PolynomialRing::new(f5, "x", c).unwrap();
    assert_eq!(compare(&f5_x, &f7_x, false, "F_5[x], F_7[x]"), 1);
    assert_eq!(
        compare(
            &polynomial_ring("ab", c),
            &polynomial_ring("abc", c),
            false,
            "Q[ab], Q[abc]"
        ),
        2
    );
    let q_x_y = PolynomialRing::new(q_x.clone(), "y", c).unwrap();
    let other_q_x_y = PolynomialRing::new(polynomial_ring("x", c), "y", c).unwrap();
    assert_eq!(compare(&q_x_y, &other_q_x_y, true, "Q[x][y]"), 2);

    // The other amounts: the `same_parent` of the coefficient rings, then
    // the bytes of the shorter name.
    let other_f7 = PrimeField::new(7, c).unwrap();
    let other_f7_x = PolynomialRing::new(other_f7, "x", c).unwrap();
    let fields = work(c, |c| f7.same_parent(&other_f7, c).unwrap());
    assert_eq!(compare(&f7_x, &other_f7_x, true, "F_7[x]"), fields + 1);
    let six = ResidueRing::new(&Integer::from(6_i64), c).unwrap();
    let nine = ResidueRing::new(&Integer::from(9_i64), c).unwrap();
    let other_six = ResidueRing::new(&Integer::from(6_i64), c).unwrap();
    let residues = work(c, |c| six.same_parent(&nine, c).unwrap());
    let z6_x = PolynomialRing::new(six.clone(), "x", c).unwrap();
    let z9_x = PolynomialRing::new(nine, "x", c).unwrap();
    let other_z6_x = PolynomialRing::new(other_six, "x", c).unwrap();
    assert_eq!(compare(&z6_x, &z9_x, false, "Z/6[x], Z/9[x]"), residues + 1);
    assert_eq!(compare(&z6_x, &other_z6_x, true, "Z/6[x]"), residues + 1);
    // Inner variables that differ: $\mathbb{Q}[x]$ and $\mathbb{Q}[z]$ are
    // compared as polynomial rings in turn.
    let inner = compare(&q_x, &q_z, false, "Q[x], Q[z]");
    let q_z_y = PolynomialRing::new(q_z, "y", c).unwrap();
    assert_eq!(
        compare(&q_x_y, &q_z_y, false, "Q[x][y], Q[z][y]"),
        inner + 1
    );
    // A ring whose variable is also that of its coefficient ring is allowed
    // and compared as every other, over the same inner rings as above.
    let q_x_x = PolynomialRing::new(q_x.clone(), "x", c).unwrap();
    let other_q_x_x = PolynomialRing::new(polynomial_ring("x", c), "x", c).unwrap();
    assert_eq!(
        compare(&q_x_x, &other_q_x_x, true, "Q[x][x]"),
        same_inner + 1
    );
    assert_eq!(
        compare(&q_x_x, &q_x_y, false, "Q[x][x], Q[x][y]"),
        same_inner + 1
    );
}

// `measure` of the polynomial ring is its storage formula, with the
// `measure` of the coefficient ring for each coefficient, as the
// specification computes it: in $\mathbb{Q}[x]$, $0$ costs $(1, 4)$, $1$
// $(1, 6)$, $x$ $(3, 10)$ and $x^{256} - 1$ $(7, 36)$; with
// $\mathbb{Q}[x]$ as the coefficient ring of $\mathbb{Q}[x][y]$, $y + x$
// costs $(7, 25)$. It takes no context and charges nothing.
#[test]
fn polynomial_rings_measure_by_the_storage_formula() {
    let c = &mut default_context();
    let ring = polynomial_ring("x", c);
    // rb(1) = rb(-1) = 1 + 1 + 3; a term of degree 256, whose exponent has
    // 9 bits, costs (1 + 4, 5 + 1 + 9 + 12), and the addition (1, 4).
    let measure = <PolynomialRing as CoefficientRing>::measure;
    for (source, nodes, bytes) in [
        ("0", 1, 4),
        ("1", 1, 5 + 1),
        ("x", 3, 5 + 1 + 4),
        ("x^256 - 1", 1 + 5 + 1, 5 + 27 + 4),
    ] {
        let polynomial = polynomial(&ring, source, c);
        assert_eq!(
            measure(&ring, &polynomial),
            Storage::new(nodes, bytes),
            "{source}"
        );
        assert_eq!(
            measure(&ring, &polynomial),
            ring.storage(&polynomial),
            "{source}"
        );
    }

    // $\mathbb{Q}[x][y]$: the coefficient $x$ of $y^0$ costs $(3, 10)$ in
    // $\mathbb{Q}[x]$ and the coefficient $1$ of $y^1$ costs $(1, 6)$, so
    // the term $y$ costs $(1 + 2, 6 + 1 + 4)$, and the addition $(1, 4)$.
    let outer = PolynomialRing::new(ring.clone(), "y", c).unwrap();
    let x = ring.generator(c).unwrap();
    let one = ring.one(c).unwrap();
    assert_eq!(outer.coefficient_ring().measure(&x), Storage::new(3, 10));
    assert_eq!(outer.coefficient_ring().measure(&one), Storage::new(1, 6));
    let y = outer.generator(c).unwrap();
    let constant = outer.constant(&x, c).unwrap();
    let sum = outer.add(&y, &constant, c).unwrap();
    assert_eq!(outer.measure(&sum), Storage::new(7, 25));
    assert_eq!(outer.measure(&sum), outer.storage(&sum));
    // The constant $x$ costs its coefficient and the name `y` once; the
    // zero polynomial $(1, 4)$.
    assert_eq!(outer.measure(&constant), Storage::new(3, 10 + 1));
    assert_eq!(outer.measure(&outer.zero(c).unwrap()), Storage::new(1, 4));

    // $\mathbb F_7[x]$: the residue 6 costs $(1, 3 + 4)$ and 1 costs
    // $(1, 1 + 4)$, so $6x + 1$ costs $(1 + 2, 7 + 1 + 4) + (1, 5) + (1, 4)$.
    let f7 = PrimeField::new(7, c).unwrap();
    let residues = PolynomialRing::new(f7, "x", c).unwrap();
    let six = residues.from_integer(&Integer::from(6_i64), c).unwrap();
    let generator = residues.generator(c).unwrap();
    let product = residues.multiply(&six, &generator, c).unwrap();
    let one = residues.one(c).unwrap();
    let sum = residues.add(&product, &one, c).unwrap();
    assert_eq!(residues.measure(&sum), Storage::new(5, 21));
    assert_eq!(residues.measure(&sum), residues.storage(&sum));
}

// The charges of the trait methods that the contract states by amount, and
// a product whose coefficient cancels in the coefficient ring. The zero test
// of a polynomial ring charges nothing, for the zero polynomial and for any
// other. `from_integer` charges 2 in $\mathbb{Q}[x]$, 3 in $\mathbb F_7[x]$
// for an integer of at most 64 bits and 3 in $\mathbb{Q}[x][y]$, under the
// default and the wide limits. `same_parent` compares the coefficient rings
// before it charges the variable names: of $\mathbb{Q}[abc][y]$ and
// $\mathbb{Q}[abd][y]$, a budget of 3 covers the inner names and stops
// after them, and smaller budgets stop before them. In $\mathbb{Q}[x][y]$,
// $(y + x)(y - x) = y^2 - x^2$: the coefficient $x - x$ of $y$ is zero in
// $\mathbb{Q}[x]$, so the term is dropped, with the same charge under both
// limits.
#[test]
fn polynomial_rings_charge_their_trait_methods_as_the_contract_states() {
    let c = &mut default_context();
    let q_x = polynomial_ring("x", c);
    let f7 = PrimeField::new(7, c).unwrap();
    let f7_x = PolynomialRing::new(f7, "x", c).unwrap();
    let q_x_y = PolynomialRing::new(q_x.clone(), "y", c).unwrap();

    let zero = q_x.zero(c).unwrap();
    let x = q_x.generator(c).unwrap();
    for (polynomial, expected) in [(&zero, ZeroTest::Zero), (&x, ZeroTest::Nonzero)] {
        let before = c.work_used();
        let test = CoefficientRing::zero_test(&q_x, polynomial, c).unwrap();
        assert_eq!(test, expected);
        assert_eq!(c.work_used(), before);
    }
    let outer_zero = q_x_y.zero(c).unwrap();
    let before = c.work_used();
    let test = CoefficientRing::zero_test(&q_x_y, &outer_zero, c).unwrap();
    assert_eq!(test, ZeroTest::Zero);
    assert_eq!(c.work_used(), before);

    for limits in [Limits::new(), wide()] {
        let c = &mut context(limits);
        for value in [0_i64, 7, 12, -1, i64::MAX] {
            let n = Integer::from(value);
            let q = work(c, |c| CoefficientRing::from_integer(&q_x, &n, c).unwrap());
            let f = work(c, |c| CoefficientRing::from_integer(&f7_x, &n, c).unwrap());
            let nested = work(c, |c| CoefficientRing::from_integer(&q_x_y, &n, c).unwrap());
            assert_eq!((q, f, nested), (2, 3, 3), "{value}");
        }
    }

    let left = PolynomialRing::new(polynomial_ring("abc", c), "y", c).unwrap();
    let right = PolynomialRing::new(polynomial_ring("abd", c), "y", c).unwrap();
    assert_eq!(compare(&left, &right, false, "Q[abc][y], Q[abd][y]"), 4);
    for (budget, stopped) in [(0, 0), (2, 0), (3, 3)] {
        let c = &mut context(Limits::new().with_max_work(budget));
        let error = left.same_parent(&right, c).unwrap_err();
        assert_limit(&error, LimitField::Work);
        assert_eq!(c.work_used(), stopped, "{budget}");
    }

    let y = q_x_y.generator(c).unwrap();
    let inner = q_x_y.constant(&x, c).unwrap();
    let sum = q_x_y.add(&y, &inner, c).unwrap();
    let difference = q_x_y.subtract(&y, &inner, c).unwrap();
    let mut charges = Vec::new();
    for limits in [Limits::new(), wide()] {
        let c = &mut context(limits);
        let before = c.work_used();
        let product = q_x_y.multiply(&sum, &difference, c).unwrap();
        charges.push(c.work_used() - before);
        assert_eq!(product.degrees(), [0, 2]);
        assert_eq!(pairs(&product.coefficients()[0]), expected(&[(2, "-1")]));
        assert_eq!(pairs(&product.coefficients()[1]), expected(&[(0, "1")]));
    }
    assert_eq!(charges[0], charges[1]);
}

// ---------------------------------------------------------------------------
// Maps coefficient by coefficient

/// The primes of the prime fields of the property tests of the coefficient
/// fields.
const PRIMES: [u32; 5] = [2, 3, 7, 65_537, 4_294_967_291];

/// The moduli of the residue rings of the property tests of the coefficient
/// rings.
const MODULI: [u64; 6] = [2, 6, 9, 12, 65_536, 4_294_967_297];

/// The polynomials of $\mathbb{Z}[x]$ that the maps of the integers map, as
/// pairs of a degree and a coefficient in increasing degree: coefficients
/// that the primes and the moduli divide, so that some images vanish, and
/// coefficients beyond 64 bits.
const INTEGER_SOURCES: [&[(u64, i128)]; 10] = [
    &[],
    &[(0, 1)],
    &[(1, 1)],
    &[(0, 9), (2, 1)],
    &[(0, 1), (1, 7)],
    &[(0, -6), (1, 14), (3, -3)],
    &[(0, 12), (2, 6)],
    &[(2, -4_294_967_291), (5, 65_537)],
    &[(0, 4_294_967_297), (1, -1), (4, 1 << 70)],
    &[(0, -1), (7, 1)],
];

/// The polynomials of $\mathbb{Q}[x]$ that the reductions map: some with a
/// denominator that one of the primes divides, in the first, a middle or
/// the last place.
const RATIONAL_SOURCES: [&str; 15] = [
    "0",
    "1",
    "x",
    "x + 1/7",
    "x^3/2 + x/3 + 5",
    "5 + x/3 + x^2/7",
    "1/7 + x + x^2",
    "1 + x/7 + x^2",
    "1 + x + x^2/7",
    "(x - 1/3)^4",
    "x^5/65537 - 2",
    "x^2/4294967291 + 1/11",
    "(2*x + 3)^3/5",
    "2^70*x^4 - x/13 + 4294967297",
    "-3*x^3 + 14*x - 6",
];

/// The integer `value`, built through the arithmetic of `Integer`.
fn integer(value: i128) -> Integer {
    let c = &mut context(wide());
    let magnitude = value.unsigned_abs();
    let word = Integer::from(1_u64 << 32)
        .multiply(&Integer::from(1_u64 << 32), c)
        .unwrap();
    let high = Integer::from(u64::try_from(magnitude >> 64).unwrap());
    let low = Integer::from(u64::try_from(magnitude & u128::from(u64::MAX)).unwrap());
    let sum = high.multiply(&word, c).unwrap().add(&low, c).unwrap();
    if value < 0 {
        sum.negate(c).unwrap()
    } else {
        sum
    }
}

/// The value of `value`, read from its decimal text; the integers of these
/// tests fit in `i128`.
fn wide_integer(value: &Integer) -> i128 {
    value.to_string().parse().unwrap()
}

/// `value` modulo `modulus`, in `0..modulus`.
fn residue(value: i128, modulus: u64) -> u64 {
    u64::try_from(value.rem_euclid(i128::from(modulus))).unwrap()
}

/// The inverse of `value`, nonzero modulo the prime `p`, as
/// $\mathit{value}^{p - 2}$ modulo $p$.
fn inverse(value: u64, p: u64) -> u64 {
    let mut result = 1;
    let mut base = value % p;
    let mut exponent = p - 2;
    while exponent > 0 {
        if exponent % 2 == 1 {
            result = result * base % p;
        }
        base = base * base % p;
        exponent /= 2;
    }
    result
}

/// The residues modulo `modulus` of the coefficients of `terms`, without
/// those that are zero.
fn residue_terms(terms: &[(u64, i128)], modulus: u64) -> Vec<(u64, String)> {
    let mut residues = Vec::new();
    for (degree, value) in terms {
        let image = residue(*value, modulus);
        if image != 0 {
            residues.push((*degree, image.to_string()));
        }
    }
    residues
}

/// The images $a b^{-1}$ in $\mathbb F_p$ of the coefficients $a/b$ of
/// `source`, without those that are zero, or `None` when $p$ divides a
/// denominator.
fn reduced_terms(source: &Polynomial, p: u64) -> Option<Vec<(u64, String)>> {
    let mut images = Vec::new();
    for (degree, value) in source.degrees().iter().zip(source.coefficients()) {
        let denominator = residue(wide_integer(value.denominator()), p);
        if denominator == 0 {
            return None;
        }
        let numerator = residue(wide_integer(value.numerator()), p);
        let image = numerator * inverse(denominator, p) % p;
        if image != 0 {
            images.push((*degree, image.to_string()));
        }
    }
    Some(images)
}

/// The polynomial of `terms` in $\mathbb{Z}[x]$, through the operations of
/// the ring.
fn integer_polynomial(
    ring: &PolynomialRing<Integers>,
    terms: &[(u64, i128)],
    c: &mut Context,
) -> Polynomial<Integers> {
    let x = ring.generator(c).unwrap();
    let mut sum = ring.zero(c).unwrap();
    for (degree, coefficient) in terms {
        let constant = ring.constant(&integer(*coefficient), c).unwrap();
        let power = ring.power(&x, *degree, c).unwrap();
        let term = ring.multiply(&constant, &power, c).unwrap();
        sum = ring.add(&sum, &term, c).unwrap();
    }
    sum
}

/// The terms of `polynomial` as pairs of a degree and the text that `show`
/// gives for its coefficient, in increasing degree.
fn shown<K: CoefficientRing>(
    polynomial: &Polynomial<K>,
    show: &dyn Fn(&K::Element) -> String,
) -> Vec<(u64, String)> {
    polynomial
        .degrees()
        .iter()
        .zip(polynomial.coefficients())
        .map(|(degree, coefficient)| (*degree, show(coefficient)))
        .collect()
}

/// The text of a residue of a prime field.
fn residue_text(residue: &PrimeResidue) -> String {
    residue.value().to_string()
}

/// The image of a map, or `None` for `NotInDomain`.
fn image<E>(result: MapResult<E>) -> Option<E> {
    match result {
        MapResult::Mapped(image) => Some(image),
        MapResult::NotInDomain => None,
        _ => panic!("a result state that the maps do not return"),
    }
}

/// The image of `polynomial` along `map` in `target`, after asserting that
/// the map leaves the open frames and the retained total of the context as
/// it found them.
fn map_into<M, K>(
    target: &PolynomialRing<K>,
    map: &M,
    polynomial: &Polynomial<M::Source>,
    c: &mut Context,
) -> Option<Polynomial<K>>
where
    M: CoefficientMap<Target = K>,
    K: CoefficientRing<Undecided = Infallible>,
{
    let frames = c.open_frames();
    let retained = c.retained();
    let result = image(target.map(map, polynomial, c).unwrap());
    assert_eq!(c.open_frames(), frames);
    assert_eq!(c.retained(), retained);
    result
}

/// The number of pairs of `sources` whose images along `map` are defined,
/// after asserting for each that the images of their sum and of their
/// product are defined and are the sum and the product of their images,
/// compared through a difference in `target` and its zero test.
fn keeps_sums_and_products<M, K>(
    source: &PolynomialRing<M::Source>,
    target: &PolynomialRing<K>,
    map: &M,
    sources: &[Polynomial<M::Source>],
    c: &mut Context,
) -> usize
where
    M: CoefficientMap<Target = K>,
    M::Source: CoefficientRing<Undecided = Infallible>,
    K: CoefficientRing<Undecided = Infallible>,
{
    let mut pairs = 0;
    for (i, a) in sources.iter().enumerate() {
        for (j, b) in sources.iter().enumerate().skip(i) {
            let (Some(image_a), Some(image_b)) =
                (map_into(target, map, a, c), map_into(target, map, b, c))
            else {
                continue;
            };
            let sum = source.add(a, b, c).unwrap();
            let product = source.multiply(a, b, c).unwrap();
            let image_sum = map_into(target, map, &sum, c).expect("the domain keeps sums");
            let image_product =
                map_into(target, map, &product, c).expect("the domain keeps products");
            let expected_sum = target.add(&image_a, &image_b, c).unwrap();
            let expected_product = target.multiply(&image_a, &image_b, c).unwrap();
            let sum_difference = target.subtract(&image_sum, &expected_sum, c).unwrap();
            let product_difference = target
                .subtract(&image_product, &expected_product, c)
                .unwrap();
            assert!(sum_difference.is_zero(), "the sum of sources {i} and {j}");
            assert!(
                product_difference.is_zero(),
                "the product of sources {i} and {j}"
            );
            pairs += 1;
        }
    }
    pairs
}

/// The work of the map of `polynomial` along `map` into `target`, after
/// asserting that it is the same under the default and the wide limits and
/// that the image is defined exactly when `defined` holds; that every budget
/// below that work fails with `max_work`, with the open frames and the
/// retained total of the context as they were, a reservation made before
/// the call kept; and that the budget equal to it succeeds.
fn map_work<M, K>(
    target: &PolynomialRing<K>,
    map: &M,
    polynomial: &Polynomial<M::Source>,
    defined: bool,
) -> u64
where
    M: CoefficientMap<Target = K>,
    K: CoefficientRing<Undecided = Infallible>,
{
    let mut charges = Vec::new();
    for limits in [Limits::new(), wide()] {
        let c = &mut context(limits);
        assert_eq!(map_into(target, map, polynomial, c).is_some(), defined);
        charges.push(c.work_used());
    }
    let full = charges[0];
    assert_eq!(charges[1], full, "the same work under every limits");
    for budget in 0..=full {
        let c = &mut context(Limits::new().with_max_work(budget));
        let held = c.reserve(Storage::new(3, 5)).unwrap();
        let entry = c.retained();
        let result = target.map(map, polynomial, c);
        assert_eq!(c.retained(), entry, "with {budget}");
        assert_eq!(c.open_frames(), 0, "with {budget}");
        if budget < full {
            assert_limit(&result.unwrap_err(), LimitField::Work);
        } else {
            assert_eq!(image(result.unwrap()).is_some(), defined);
        }
        c.release(held);
    }
    full
}

// A polynomial is mapped along each of the four maps of the exact numbers,
// coefficient by coefficient: the integers into the rationals, into the
// prime fields of five primes and into the residue rings of six moduli,
// which are total, and the reduction of the rationals into the prime fields,
// which is partial. The image is the polynomial of the images of the
// coefficients without those that are zero, computed here from the
// coefficients, or `NotInDomain` when any coefficient lies outside the
// domain, in the first, a middle or the last place; each map leaves the
// open frames and the retained total of the context as it found them, an
// open frame and a reservation among them. Where the images are defined,
// they keep sums and products. The examples of the specification are
// pinned with the charges that the contract states, and every budget below
// those charges fails.
#[test]
fn coefficient_maps_extend_to_polynomials() {
    let c = &mut context(wide());
    let integers = PolynomialRing::new(Integers, "x", c).unwrap();
    let rationals = polynomial_ring("x", c);
    let integer_sources: Vec<Polynomial<Integers>> = INTEGER_SOURCES
        .iter()
        .map(|terms| integer_polynomial(&integers, terms, c))
        .collect();
    for (terms, source) in INTEGER_SOURCES.iter().zip(&integer_sources) {
        let written: Vec<(u64, String)> = terms
            .iter()
            .map(|(degree, value)| (*degree, value.to_string()))
            .collect();
        assert_eq!(shown(source, &|value: &Integer| value.to_string()), written);
    }
    let rational_sources: Vec<Polynomial> = RATIONAL_SOURCES
        .iter()
        .map(|source| polynomial(&rationals, source, c))
        .collect();

    // The examples of the specification, with the charges of the contract:
    // along the integers into $\mathbb F_7$, $x^2 + 9$ gives $x^2 + 2$ for
    // 8 units and $7x + 1$ gives $1$ for 7; along the reduction into
    // $\mathbb F_7$, $x + 1/7$ gives `NotInDomain` for 3,
    // $x^3/2 + x/3 + 5$ gives $4x^3 + 5x + 5$, and $5 + x/3 + x^2/7$ gives
    // `NotInDomain` at its last term.
    let f7 = PrimeField::new(7, c).unwrap();
    let into_f7 = PolynomialRing::new(f7, "x", c).unwrap();
    let embedding = IntegerEmbedding::new(f7);
    let reduction = RationalReduction::new(f7);
    let square = &integer_sources[3];
    let image_of_square = map_into(&into_f7, &embedding, square, c).unwrap();
    assert_eq!(
        shown(&image_of_square, &residue_text),
        expected(&[(0, "2"), (2, "1")])
    );
    assert_eq!(map_work(&into_f7, &embedding, square, true), 8);
    let linear = &integer_sources[4];
    let image_of_linear = map_into(&into_f7, &embedding, linear, c).unwrap();
    assert_eq!(
        shown(&image_of_linear, &residue_text),
        expected(&[(0, "1")])
    );
    assert_eq!(map_work(&into_f7, &embedding, linear, true), 7);
    let seventh = &rational_sources[3];
    assert!(map_into(&into_f7, &reduction, seventh, c).is_none());
    assert_eq!(map_work(&into_f7, &reduction, seventh, false), 3);
    let image_of_halves = map_into(&into_f7, &reduction, &rational_sources[4], c).unwrap();
    assert_eq!(
        shown(&image_of_halves, &residue_text),
        expected(&[(0, "5"), (1, "5"), (3, "4")])
    );
    assert!(map_into(&into_f7, &reduction, &rational_sources[5], c).is_none());

    // Each map runs with an open frame and a reservation of its caller.
    let outer = c.enter_frame().unwrap();
    c.set_frame_cost(&outer, Storage::new(2, 10)).unwrap();
    let held = c.reserve(Storage::new(3, 20)).unwrap();
    // Every pair of the ten integer sources, $10 \cdot 11 / 2$, has images
    // along the total maps.
    let all_pairs = INTEGER_SOURCES.len() * (INTEGER_SOURCES.len() + 1) / 2;
    assert_eq!(all_pairs, 55);

    // The integers into the rationals: the same coefficients.
    let into_q = polynomial_ring("x", c);
    let into_rationals = IntegerEmbedding::new(Rationals);
    for (terms, source) in INTEGER_SOURCES.iter().zip(&integer_sources) {
        let image = map_into(&into_q, &into_rationals, source, c).expect("a total map");
        let written: Vec<(u64, String)> = terms
            .iter()
            .map(|(degree, value)| (*degree, value.to_string()))
            .collect();
        assert_eq!(pairs(&image), written);
    }
    assert_eq!(
        keeps_sums_and_products(&integers, &into_q, &into_rationals, &integer_sources, c),
        all_pairs
    );

    // The integers into $\mathbb F_p$ and into $\mathbb{Z}/n$: the residues
    // of the coefficients, without those that are zero.
    for p in PRIMES {
        let field = PrimeField::new(p, c).unwrap();
        let target = PolynomialRing::new(field, "x", c).unwrap();
        let map = IntegerEmbedding::new(field);
        for (terms, source) in INTEGER_SOURCES.iter().zip(&integer_sources) {
            let image = map_into(&target, &map, source, c).expect("a total map");
            assert_eq!(
                shown(&image, &residue_text),
                residue_terms(terms, u64::from(p)),
                "{p}"
            );
        }
        assert_eq!(
            keeps_sums_and_products(&integers, &target, &map, &integer_sources, c),
            all_pairs
        );
    }
    for n in MODULI {
        let ring = ResidueRing::new(&Integer::from(n), c).unwrap();
        let target = PolynomialRing::new(ring.clone(), "x", c).unwrap();
        let map = IntegerEmbedding::new(ring);
        for (terms, source) in INTEGER_SOURCES.iter().zip(&integer_sources) {
            let image = map_into(&target, &map, source, c).expect("a total map");
            assert_eq!(
                shown(&image, &|value: &Integer| value.to_string()),
                residue_terms(terms, n),
                "{n}"
            );
        }
        assert_eq!(
            keeps_sums_and_products(&integers, &target, &map, &integer_sources, c),
            all_pairs
        );
    }

    // The rationals into $\mathbb F_p$: $a b^{-1}$ for each coefficient
    // $a/b$, or `NotInDomain` when $p$ divides a denominator. For each
    // prime, the number of the 15 rational sources outside the domain, and
    // the number of pairs of the others.
    for (p, outside_sources, inside_pairs) in [
        (2, 1, 14 * 15 / 2),
        (3, 3, 12 * 13 / 2),
        (7, 5, 10 * 11 / 2),
        (65_537, 1, 14 * 15 / 2),
        (4_294_967_291, 1, 14 * 15 / 2),
    ] {
        let field = PrimeField::new(p, c).unwrap();
        let target = PolynomialRing::new(field, "x", c).unwrap();
        let map = RationalReduction::new(field);
        let mut outside = 0;
        for (text, source) in RATIONAL_SOURCES.iter().zip(&rational_sources) {
            let image = map_into(&target, &map, source, c);
            assert_eq!(
                image.as_ref().map(|image| shown(image, &residue_text)),
                reduced_terms(source, u64::from(p)),
                "{text} into F_{p}"
            );
            outside += usize::from(image.is_none());
        }
        assert_eq!(outside, outside_sources, "{p}");
        // A coefficient outside the domain in the first, a middle or the
        // last place.
        for text in [
            format!("1/{p} + x + x^2"),
            format!("1 + x/{p} + x^2"),
            format!("1 + x + x^2/{p}"),
        ] {
            let source = polynomial(&rationals, &text, c);
            assert!(map_into(&target, &map, &source, c).is_none(), "{text}");
        }
        assert_eq!(
            keeps_sums_and_products(&rationals, &target, &map, &rational_sources, c),
            inside_pairs,
            "{p}"
        );
    }

    assert_eq!(c.open_frames(), 1);
    assert_eq!(c.retained(), Storage::new(5, 30));
    c.release(held);
    c.leave_frame(outer);
    assert_eq!(c.retained(), Storage::new(0, 0));
}

// ---------------------------------------------------------------------------
// The algorithms over a coefficient field

/// The polynomial of $\mathbb F_p[x]$ whose coefficients are the images of
/// the integers `coefficients`, from degree zero up.
fn residue_polynomial(
    ring: &PolynomialRing<PrimeField>,
    coefficients: &[i64],
    c: &mut Context,
) -> Polynomial<PrimeField> {
    let x = ring.generator(c).unwrap();
    let mut total = ring.zero(c).unwrap();
    for (degree, &n) in (0_u64..).zip(coefficients) {
        let value = ring
            .coefficient_ring()
            .from_integer(&Integer::from(n), c)
            .unwrap();
        let constant = ring.constant(&value, c).unwrap();
        let power = ring.power(&x, degree, c).unwrap();
        let term = ring.multiply(&constant, &power, c).unwrap();
        total = ring.add(&total, &term, c).unwrap();
    }
    total
}

/// The remainder of a long division of `dividend` by `divisor` that forms
/// the product of the divisor and each quotient term and then the
/// difference, replayed through the public operations, and the work that
/// the replay counts: the inverse $u$ of the leading coefficient of the
/// divisor, and for each step, while the remainder $w$ has at least the
/// degree $m$ of the divisor, the quotient coefficient $c u$ of its leading
/// term $c x^d$, the product of $(c u) x^{d - m}$ and the divisor, and the
/// difference of $w$ and that product. The monomials $(c u) x^{d - m}$ are
/// built outside the count and no quotient is written, so the count is
/// below the work of such a division.
fn product_then_difference(
    ring: &PolynomialRing<PrimeField>,
    dividend: &Polynomial<PrimeField>,
    divisor: &Polynomial<PrimeField>,
    c: &mut Context,
) -> (Polynomial<PrimeField>, u64) {
    let field = ring.coefficient_ring();
    let m = divisor.degree().unwrap();
    let x = ring.generator(c).unwrap();
    let before = c.work_used();
    let inverse = field
        .inverse(divisor.coefficients().last().unwrap(), c)
        .unwrap();
    let mut counted = c.work_used() - before;
    let mut remainder = dividend.clone();
    while let Some(degree) = remainder.degree().filter(|&degree| degree >= m) {
        let leading = *remainder.coefficients().last().unwrap();
        let before = c.work_used();
        let factor = field.multiply(&leading, &inverse, c).unwrap();
        counted += c.work_used() - before;
        let constant = ring.constant(&factor, c).unwrap();
        let shift = ring.power(&x, degree - m, c).unwrap();
        let monomial = ring.multiply(&constant, &shift, c).unwrap();
        let before = c.work_used();
        let product = ring.multiply(&monomial, divisor, c).unwrap();
        remainder = ring.subtract(&remainder, &product, c).unwrap();
        counted += c.work_used() - before;
    }
    (remainder, counted)
}

// A step of long division subtracts the shifted multiple of the divisor in
// one loop over the terms. Over $\mathbb F_7$ the division of
// $x^4 + 3 x^3 + 2 x + 1$ by $x^2 + 2 x + 3$, with the quotient
// $x^2 + x + 2$ and the remainder $2 x + 2$, charges 73, as the charge
// table of the contract gives it: the inverse 32, three steps of 13, 12 and
// 11, the three terms of the quotient and the two results; the remainder
// alone charges 69. A division that forms the product of the divisor and
// each quotient term and then the difference charges more: its replay
// through the public operations, without the monomials and the quotient,
// already counts 83, the inverse 32, the three quotient coefficients and
// three products and differences of 17, 16 and 15. Over $\mathbb{Q}$,
// $x^2 \div (x - 1)$ charges 21 and the remainder alone 18.
#[test]
fn division_subtracts_each_shifted_multiple_in_one_loop() {
    let c = &mut default_context();
    let field = PrimeField::new(7, c).unwrap();
    let ring = PolynomialRing::new(field, "x", c).unwrap();
    let a = residue_polynomial(&ring, &[1, 2, 0, 3, 1], c);
    let b = residue_polynomial(&ring, &[3, 2, 1], c);
    let before = c.work_used();
    let division = ring.divide_with_remainder(&a, &b, c).unwrap();
    assert_eq!(c.work_used() - before, 73);
    assert_eq!(
        shown(division.quotient(), &residue_text),
        expected(&[(0, "2"), (1, "1"), (2, "1")])
    );
    let remainder = shown(division.remainder(), &residue_text);
    assert_eq!(remainder, expected(&[(0, "2"), (1, "2")]));
    assert_eq!(work(c, |c| ring.remainder(&a, &b, c).unwrap()), 69);
    let (replayed, counted) = product_then_difference(&ring, &a, &b, c);
    assert_eq!(shown(&replayed, &residue_text), remainder);
    assert_eq!(counted, 83);
    assert!(73 < counted);

    let rationals = polynomial_ring("x", c);
    let a = polynomial(&rationals, "x^2", c);
    let b = polynomial(&rationals, "x - 1", c);
    let division = work(c, |c| rationals.divide_with_remainder(&a, &b, c).unwrap());
    assert_eq!(division, 21);
    assert_eq!(work(c, |c| rationals.remainder(&a, &b, c).unwrap()), 18);
}

/// Asserts that `result` is the fault `DivisionByZero` without a span.
fn assert_division_by_zero<T>(result: Result<T, Error>, what: &str) {
    let Err(error) = result else {
        panic!("{what}: expected DivisionByZero");
    };
    assert_eq!(
        error.kind(),
        ErrorKind::Fault(FaultKind::DivisionByZero),
        "{what}"
    );
    assert_eq!(error.span(), None, "{what}");
}

/// The contexts in which a division by zero is tried: the default limits,
/// no work, limits that no operand fits, with no node and the degree 0,
/// and a cancelled request.
fn zero_divisor_contexts() -> Vec<(&'static str, Context)> {
    let flag = CancelFlag::new();
    flag.cancel();
    vec![
        ("the default limits", default_context()),
        ("no work", context(Limits::new().with_max_work(0))),
        (
            "no room",
            context(Limits::new().with_max_nodes(0).with_max_exponent(0)),
        ),
        ("a cancelled request", Context::new(Limits::new(), flag)),
    ]
}

/// The division with remainder, the remainder alone and the modular powers
/// to the exponents 0, 1, 5 and `u64::MAX` of each of `dividends` by the
/// zero polynomial fail with `DivisionByZero` in each of the
/// [`zero_divisor_contexts`], and charge nothing.
fn zero_divisors_fail<K>(ring: &PolynomialRing<K>, dividends: &[Polynomial<K>], label: &str)
where
    K: CoefficientField<Undecided = Infallible>,
{
    let zero = ring.zero(&mut default_context()).unwrap();
    for (what, mut c) in zero_divisor_contexts() {
        let c = &mut c;
        for (index, a) in dividends.iter().enumerate() {
            let at = format!("{label}, {what}, dividend {index}");
            let division = ring.divide_with_remainder(a, &zero, c);
            assert_division_by_zero(division, &format!("{at}: a / 0"));
            assert_division_by_zero(ring.remainder(a, &zero, c), &format!("{at}: a rem 0"));
            for k in [0, 1, 5, u64::MAX] {
                let power = ring.power_mod(a, k, &zero, c);
                assert_division_by_zero(power, &format!("{at}: a^{k} mod 0"));
            }
        }
        assert_eq!(c.work_used(), 0, "{label}, {what}: the work");
    }
}

// Division by the zero polynomial fails with `DivisionByZero`, without a
// span, before any check or charge: the division with remainder, the
// remainder alone and the modular powers, to the exponents 0, 1, 5 and
// `u64::MAX`, which is not checked against `max_exponent`, over
// $\mathbb{Q}$ and the five prime fields, of the zero polynomial too; under
// a budget of no work, under limits that no operand fits and in a cancelled
// request as under the default limits, and with no work charged.
#[test]
fn division_by_the_zero_polynomial_fails_without_a_charge() {
    let c = &mut default_context();
    let rationals = polynomial_ring("x", c);
    let dividends: Vec<Polynomial> = ["0", "3", "x^2 + 1", "(x - 1/3)^5"]
        .iter()
        .map(|source| polynomial(&rationals, source, c))
        .collect();
    zero_divisors_fail(&rationals, &dividends, "Q");
    for p in PRIMES {
        let field = PrimeField::new(p, c).unwrap();
        let ring = PolynomialRing::new(field, "x", c).unwrap();
        let dividends: Vec<Polynomial<PrimeField>> = [&[][..], &[3], &[1, 0, 1], &[3, 2, 0, 1]]
            .iter()
            .map(|coefficients| residue_polynomial(&ring, coefficients, c))
            .collect();
        zero_divisors_fail(&ring, &dividends, &format!("F_{p}"));
    }
}

/// The header row of `tests/fixtures/polynomial_algorithms.tsv`.
const POLYNOMIAL_ALGORITHMS_HEADER: &str = "a\tb\tquotient\tremainder\tmonic gcd";

/// The header row of `tests/fixtures/coefficients.tsv`.
const COEFFICIENTS_HEADER: &str = "id\toperation\tsource\tdegree:numerator/denominator";

/// The rows of `N` columns of a fixture whose first line is `header`,
/// rejecting the first line that breaks the format: a first line that is
/// not the header row, a comment or empty line after it, or a row of
/// another number of columns.
fn fixture_rows<'a, const N: usize>(
    text: &'a str,
    header: &str,
) -> Result<Vec<[&'a str; N]>, String> {
    let mut lines = text.lines().enumerate();
    match lines.next() {
        Some((_, line)) if line == header => {}
        _ => return Err("line 1: expected the header row".to_owned()),
    }
    let mut rows = Vec::new();
    for (index, line) in lines {
        let at = format!("line {}", index + 1);
        if line.is_empty() || line.starts_with('#') {
            return Err(format!("{at}: an empty or comment line"));
        }
        let fields: Vec<&str> = line.split('\t').collect();
        match <[&str; N]>::try_from(fields.as_slice()) {
            Ok(row) => rows.push(row),
            Err(_) => return Err(format!("{at}: {} columns instead of {N}", fields.len())),
        }
    }
    Ok(rows)
}

/// The terms of a polynomial of $\mathbb{Q}[x]$ as `coefficients.tsv`
/// writes them: `k:n/d` for each term in increasing degree, joined by `;`,
/// or `zero`.
fn fixture_terms(polynomial: &Polynomial) -> String {
    let terms: Vec<String> = polynomial
        .degrees()
        .iter()
        .zip(polynomial.coefficients())
        .map(|(degree, c)| format!("{degree}:{}/{}", c.numerator(), c.denominator()))
        .collect();
    if terms.is_empty() {
        "zero".to_owned()
    } else {
        terms.join(";")
    }
}

// The fixtures taken over from the earlier implementation agree at the
// library level, under limits wide enough for every row. For each of the
// 320 rows of `tests/fixtures/polynomial_algorithms.tsv`, the division with
// remainder of $a$ by $b$ gives the quotient and the remainder of the row,
// with $\deg r \lt \deg b$, the remainder alone is the same, $b q + r = a$,
// and the GCD is the monic GCD of the row, which divides $a$ and $b$; 73
// quotients and 35 remainders are zero and 129 GCDs are not constant. For
// each of the 141 rows of `tests/fixtures/coefficients.tsv`, 106 expansions
// and 35 derivatives, the expansion of the source, or its derivative, has
// the terms of the row, zero for 37 rows, and the display of its term reads
// back to the same polynomial. The readers reject a file whose first line
// is not the header row, a comment or empty line after it and a row of
// another number of columns; the names of `coefficients.tsv` are unique,
// and the rows of `polynomial_algorithms.tsv` have no name.
#[test]
fn the_polynomial_fixtures_agree_at_the_library_level() {
    let header = POLYNOMIAL_ALGORITHMS_HEADER;
    let row = "0\t(1)*x^0\t0\t0\t(1)*x^0";
    for (text, rejection) in [
        (format!("{row}\n"), "line 1: expected the header row"),
        (
            format!("# {header}\n{row}\n"),
            "line 1: expected the header row",
        ),
        (
            format!("{header}\n# a note\n{row}\n"),
            "line 2: an empty or comment line",
        ),
        (
            format!("{header}\n{row}\n\n"),
            "line 3: an empty or comment line",
        ),
        (
            format!("{header}\n{row}\t0\n"),
            "line 2: 6 columns instead of 5",
        ),
    ] {
        assert_eq!(fixture_rows::<5>(&text, header), Err(rejection.to_owned()));
    }
    let short = format!("{COEFFICIENTS_HEADER}\na\texpand\tx\n");
    let rejection = "line 2: 3 columns instead of 4".to_owned();
    assert_eq!(
        fixture_rows::<4>(&short, COEFFICIENTS_HEADER),
        Err(rejection)
    );

    let c = &mut context(wide());
    let ring = polynomial_ring("x", c);
    let text = include_str!("fixtures/polynomial_algorithms.tsv");
    let rows = fixture_rows::<5>(text, POLYNOMIAL_ALGORITHMS_HEADER).unwrap();
    let mut counts = (0, 0, 0);
    for (index, columns) in rows.iter().enumerate() {
        let line = index + 2;
        let [a, b, quotient, remainder, gcd] = columns.map(|source| polynomial(&ring, source, c));
        let division = ring.divide_with_remainder(&a, &b, c).unwrap();
        assert_eq!(
            pairs(division.quotient()),
            pairs(&quotient),
            "line {line}: q"
        );
        assert_eq!(
            pairs(division.remainder()),
            pairs(&remainder),
            "line {line}: r"
        );
        assert!(
            remainder.degree() < b.degree(),
            "line {line}: deg r < deg b"
        );
        let alone = ring.remainder(&a, &b, c).unwrap();
        assert_eq!(pairs(&alone), pairs(&remainder), "line {line}: a rem b");
        let product = ring.multiply(&b, &quotient, c).unwrap();
        let recombined = ring.add(&product, &remainder, c).unwrap();
        assert_eq!(pairs(&recombined), pairs(&a), "line {line}: b q + r = a");
        let g = ring.gcd(&a, &b, c).unwrap();
        assert_eq!(pairs(&g), pairs(&gcd), "line {line}: the monic GCD");
        let leading = g.coefficients().last().map(ToString::to_string);
        assert_eq!(leading.as_deref(), Some("1"), "line {line}: monic");
        for (what, p) in [("a", &a), ("b", &b)] {
            let rest = ring.remainder(p, &g, c).unwrap();
            assert!(rest.is_zero(), "line {line}: g divides {what}");
        }
        counts.0 += usize::from(quotient.is_zero());
        counts.1 += usize::from(remainder.is_zero());
        counts.2 += usize::from(g.degree() > Some(0));
    }
    assert_eq!(rows.len(), 320);
    assert_eq!(counts, (73, 35, 129));

    let text = include_str!("fixtures/coefficients.tsv");
    let rows = fixture_rows::<4>(text, COEFFICIENTS_HEADER).unwrap();
    let mut names = BTreeSet::new();
    let mut counts = (0, 0, 0);
    for [name, operation, source, terms] in &rows {
        assert!(names.insert(*name), "a repeated name {name}");
        let expansion = polynomial(&ring, source, c);
        let result = match *operation {
            "expand" => {
                counts.0 += 1;
                expansion
            }
            "diff" => {
                counts.1 += 1;
                ring.derivative(&expansion, c).unwrap()
            }
            other => panic!("{name}: the operation {other}"),
        };
        assert_eq!(fixture_terms(&result), *terms, "{name}");
        counts.2 += usize::from(result.is_zero());
        let text = show(&ring.to_term(&result, c).unwrap(), c);
        let back = polynomial(&ring, &text, c);
        assert_eq!(pairs(&back), pairs(&result), "{name}: {text}");
    }
    assert_eq!((rows.len(), names.len()), (141, 141));
    assert_eq!(counts, (106, 35, 37));
}

// ---------------------------------------------------------------------------
// Resource bounds, cancellation and rollback of the representative algorithms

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
/// after the first `cancel_after` polls on, as in `tests/terms.rs`. Each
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
/// that every check of the run counts it and the run must leave
/// `Context::retained()` as it found it.
const HELD: Storage = Storage::new(1, 8);

/// A polynomial as the checks read it: its terms, as pairs of a degree and
/// the text of its coefficient in increasing degree, and its storage cost.
type Snapshot = (Vec<(u64, String)>, Storage);

/// What an operation gives, as the checks read it: the polynomials of its
/// result, or `None` where a map gives `NotInDomain`.
type Reading = Option<Vec<Snapshot>>;

/// One of the three representative operations of the shared algorithms and
/// the maps, with its inputs, built beforehand.
enum Operation {
    /// Division with remainder of the first polynomial by the second in
    /// $\mathbb{Q}[x]$.
    Division(PolynomialRing, Polynomial, Polynomial),
    /// The monic GCD of the two polynomials in $\mathbb F_7[x]$.
    Gcd(
        PolynomialRing<PrimeField>,
        Polynomial<PrimeField>,
        Polynomial<PrimeField>,
    ),
    /// The map of the polynomial of $\mathbb{Q}[x]$, the first ring, into
    /// $\mathbb F_7[x]$, the second, along the reduction of the rationals.
    Map(PolynomialRing, PolynomialRing<PrimeField>, Polynomial),
}

/// What an operation returns: the quotient and the remainder of a division,
/// a monic GCD, or the image of a map, `None` for `NotInDomain`.
#[derive(Debug)]
enum Computed {
    Division(Polynomial, Polynomial),
    Gcd(Polynomial<PrimeField>),
    Map(Option<Polynomial<PrimeField>>),
}

/// The snapshot of a polynomial of $\mathbb{Q}[x]$.
fn rational_snapshot(ring: &PolynomialRing, polynomial: &Polynomial) -> Snapshot {
    (pairs(polynomial), ring.storage(polynomial))
}

/// The snapshot of a polynomial of $\mathbb F_7[x]$.
fn residue_snapshot(
    ring: &PolynomialRing<PrimeField>,
    polynomial: &Polynomial<PrimeField>,
) -> Snapshot {
    (shown(polynomial, &residue_text), ring.storage(polynomial))
}

impl Operation {
    /// Runs the operation on its inputs under `c`.
    fn run(&self, c: &mut Context) -> kalyx::Result<Computed> {
        match self {
            Self::Division(ring, a, b) => {
                let division = ring.divide_with_remainder(a, b, c)?;
                Ok(Computed::Division(
                    division.quotient().clone(),
                    division.remainder().clone(),
                ))
            }
            Self::Gcd(ring, a, b) => Ok(Computed::Gcd(ring.gcd(a, b, c)?)),
            Self::Map(_, target, polynomial) => {
                let reduction = RationalReduction::new(*target.coefficient_ring());
                let result = target.map(&reduction, polynomial, c)?;
                Ok(Computed::Map(image(result)))
            }
        }
    }

    /// The snapshots of the inputs.
    fn inputs(&self) -> Vec<Snapshot> {
        match self {
            Self::Division(ring, a, b) => {
                vec![rational_snapshot(ring, a), rational_snapshot(ring, b)]
            }
            Self::Gcd(ring, a, b) => vec![residue_snapshot(ring, a), residue_snapshot(ring, b)],
            Self::Map(source, _, polynomial) => vec![rational_snapshot(source, polynomial)],
        }
    }

    /// What `computed`, a result of this operation, reads.
    fn read(&self, computed: &Computed) -> Reading {
        match (self, computed) {
            (Self::Division(ring, ..), Computed::Division(quotient, remainder)) => Some(vec![
                rational_snapshot(ring, quotient),
                rational_snapshot(ring, remainder),
            ]),
            (Self::Gcd(ring, ..), Computed::Gcd(gcd)) => Some(vec![residue_snapshot(ring, gcd)]),
            (Self::Map(_, target, _), Computed::Map(image)) => image
                .as_ref()
                .map(|image| vec![residue_snapshot(target, image)]),
            _ => panic!("a result of another operation"),
        }
    }
}

/// A representative input of the shared algorithms and the maps: its name,
/// its operation with its inputs, the terms of the polynomials of its
/// result, or `None` for `NotInDomain`, and what its run needs, computed
/// from the contracts apart from the run: its peak, the largest cost, in
/// each component, that one of its checks counts besides what the context
/// held on entry; the scope of the check that reaches the peak first; and
/// the frames that it opens.
struct Representative {
    name: &'static str,
    operation: Operation,
    result: Option<Vec<Vec<(u64, String)>>>,
    peak: Storage,
    scope: LimitScope,
    frames: u64,
}

/// The largest of `costs` in each component.
fn largest(costs: &[Storage]) -> Storage {
    costs.iter().fold(Storage::ZERO, |largest, cost| {
        Storage::new(largest.nodes.max(cost.nodes), largest.bytes.max(cost.bytes))
    })
}

/// The bit length $\lvert k \rvert$ of `k`, 0 for 0.
fn bit_length(k: u64) -> u64 {
    u64::from(u64::BITS - k.leading_zeros())
}

/// The cost that `from_integer` of $\mathbb F_7$ admits for the integer
/// $n$: the quotient $q$ and the remainder $r$ of $n$ by 7, which the
/// integer kernel admits at scope `Value`, $(2, \lvert q \rvert +
/// \lvert r \rvert + 8)$.
fn reduction_cost(n: u64) -> Storage {
    Storage::new(2, bit_length(n / 7) + bit_length(n % 7) + 8)
}

/// The peak of the map of the polynomial of `terms` from $\mathbb{Q}[x]$
/// into `ring`, $\mathbb F_7[x]$, along the reduction of the rationals,
/// computed from the contracts apart from the map: `terms` are triples of a
/// degree and a positive rational $a/b$ in lowest terms, in increasing
/// degree. The map walks the terms in this order. For each, the reduction
/// admits the division of $b$ by 7 and, when 7 does not divide $b$, that of
/// $a$, each beside the cost of the frame, which is the cost of the terms
/// written so far, or nothing before the first; a term whose image is not
/// zero is written, and the cost of the terms written so far becomes the
/// cost of the frame; and when every coefficient lies in the domain, the
/// image is checked after the frame is left, by itself. The peak is the
/// largest of these costs.
fn map_peak(
    ring: &PolynomialRing<PrimeField>,
    terms: &[(u64, u64, u64)],
    c: &mut Context,
) -> Storage {
    let mut written = Vec::new();
    let mut frame = Storage::ZERO;
    let mut costs = Vec::new();
    for &(degree, a, b) in terms {
        costs.push(frame.saturating_add(reduction_cost(b)));
        if b % 7 == 0 {
            return largest(&costs);
        }
        costs.push(frame.saturating_add(reduction_cost(a)));
        let image = a % 7 * inverse(b % 7, 7) % 7;
        if image != 0 {
            let residue = ring
                .coefficient_ring()
                .from_integer(&Integer::from(image), c)
                .unwrap();
            written.push((degree, residue));
            frame = ring.storage(&polynomial_of_terms(ring, &written, c));
            costs.push(frame);
        }
    }
    costs.push(ring.storage(&polynomial_of_terms(ring, &written, c)));
    largest(&costs)
}

/// The representative inputs of division with remainder, the Euclidean GCD
/// and the map coefficient by coefficient, and what each run needs:
///
/// - $(x^5 - 3x^2 + 1/2) \div (2x^2 + 1)$ in $\mathbb{Q}[x]$, with the
///   quotient $x^3/2 - x/4 - 3/2$ and the remainder $x/4 + 2$. The division
///   checks its two operands on entry and its two results, at scope
///   `Value`, and nothing else, so its peak is the largest of their four
///   costs.
/// - $\gcd(x^4 - 1, x^3 + 2x^2 + 2x + 1) = x + 1$ in $\mathbb F_7[x]$. Its
///   rounds divide $x^4 - 1$ by $x^3 + 2x^2 + 2x + 1$ with the remainder
///   $2x^2 + 3x + 1$, then $x^3 + 2x^2 + 2x + 1$ by that with the remainder
///   $6x + 6$, then $2x^2 + 3x + 1$ by that with the remainder 0, and the
///   monic form of $6x + 6$ is $x + 1$: its peak is the largest cost of
///   these operands, remainders and the monic form, each checked at scope
///   `Value`.
/// - $x^3/2 + x/3 + 5$ mapped into $\mathbb F_7[x]$ along the reduction of
///   the rationals, with the image $4x^3 + 5x + 5$. No coefficient maps to
///   zero, so the frame of the map holds the cost of the whole image after
///   its last term, at scope `Frame`, and the image, checked after the
///   frame is left, adds nothing to it: its peak is the cost of the image,
///   once, reached first by the cost of the frame.
/// - $5 + x/3 + x^2/7$ mapped along the same reduction, which builds the
///   images 5 and $5x$ of its first two terms in the frame and ends with
///   `NotInDomain` at $x^2/7$: its peak is the cost of $5x + 5$ in
///   $\mathbb F_7[x]$, held by the frame, together with the division of the
///   denominator 7 by 7 that the reduction admits at scope `Value`, more
///   than the frame ever holds.
///
/// The maps open one frame; division and the GCD open none.
fn polynomial_representatives() -> Vec<Representative> {
    let c = &mut context(wide());
    let rationals = polynomial_ring("x", c);
    let f7 = PrimeField::new(7, c).unwrap();
    let residues = PolynomialRing::new(f7, "x", c).unwrap();

    let dividend = polynomial(&rationals, "x^5 - 3*x^2 + 1/2", c);
    let divisor = polynomial(&rationals, "2*x^2 + 1", c);
    let quotient = polynomial(&rationals, "x^3/2 - x/4 - 3/2", c);
    let remainder = polynomial(&rationals, "x/4 + 2", c);
    let division_peak = largest(
        &[&dividend, &divisor, &quotient, &remainder].map(|p| rational_snapshot(&rationals, p).1),
    );
    let division_result = vec![pairs(&quotient), pairs(&remainder)];

    let left = residue_polynomial(&residues, &[-1, 0, 0, 0, 1], c);
    let right = residue_polynomial(&residues, &[1, 2, 2, 1], c);
    let checked: Vec<Polynomial<PrimeField>> = [&[1, 3, 2][..], &[6, 6], &[], &[1, 1]]
        .iter()
        .map(|coefficients| residue_polynomial(&residues, coefficients, c))
        .collect();
    let gcd_peak = largest(
        &[&left, &right]
            .into_iter()
            .chain(&checked)
            .map(|p| residues.storage(p))
            .collect::<Vec<Storage>>(),
    );
    let gcd_result = vec![shown(&checked[3], &residue_text)];

    let halves = polynomial(&rationals, "x^3/2 + x/3 + 5", c);
    let image = residue_polynomial(&residues, &[5, 5, 0, 4], c);
    let halves_peak = map_peak(&residues, &[(0, 5, 1), (1, 1, 3), (3, 1, 2)], c);
    assert_eq!(halves_peak, residues.storage(&image));
    let sevenths = polynomial(&rationals, "5 + x/3 + x^2/7", c);
    let sevenths_peak = map_peak(&residues, &[(0, 5, 1), (1, 1, 3), (2, 1, 7)], c);
    let written = residue_polynomial(&residues, &[5, 5], c);
    assert_eq!(
        sevenths_peak,
        residues.storage(&written).saturating_add(reduction_cost(7))
    );

    vec![
        Representative {
            name: "(x^5 - 3x^2 + 1/2) / (2x^2 + 1) over Q",
            operation: Operation::Division(rationals.clone(), dividend, divisor),
            result: Some(division_result),
            peak: division_peak,
            scope: LimitScope::Value,
            frames: 0,
        },
        Representative {
            name: "gcd(x^4 - 1, x^3 + 2x^2 + 2x + 1) over F_7",
            operation: Operation::Gcd(residues.clone(), left, right),
            result: Some(gcd_result),
            peak: gcd_peak,
            scope: LimitScope::Value,
            frames: 0,
        },
        Representative {
            name: "x^3/2 + x/3 + 5 from Q into F_7",
            operation: Operation::Map(rationals.clone(), residues.clone(), halves),
            result: Some(vec![shown(&image, &residue_text)]),
            peak: halves_peak,
            scope: LimitScope::Frame,
            frames: 1,
        },
        Representative {
            name: "5 + x/3 + x^2/7 from Q into F_7",
            operation: Operation::Map(rationals, residues, sevenths),
            result: None,
            peak: sevenths_peak,
            scope: LimitScope::Value,
            frames: 1,
        },
    ]
}

/// Runs `representative` on `context` while the context holds the
/// temporary `HELD`, checks that the run, failed or not, leaves its inputs,
/// the open frames and `Context::retained()` as it found them, and returns
/// its outcome and the work that it charged.
fn held_run(
    representative: &Representative,
    mut context: Context,
) -> (kalyx::Result<Computed>, u64) {
    let name = representative.name;
    let inputs = representative.operation.inputs();
    let token = context.reserve(HELD).unwrap();
    let retained = context.retained();
    let outcome = representative.operation.run(&mut context);
    assert_eq!(context.retained(), retained, "{name}: the retained storage");
    assert_eq!(context.open_frames(), 0, "{name}: the open frames");
    context.release(token);
    assert_eq!(
        representative.operation.inputs(),
        inputs,
        "{name}: the inputs"
    );
    (outcome, context.work_used())
}

/// Asserts that `outcome` is the result of `representative`.
fn assert_representative_result(representative: &Representative, outcome: kalyx::Result<Computed>) {
    let reading = representative.operation.read(&outcome.unwrap());
    let terms = reading.map(|snapshots| snapshots.into_iter().map(|(terms, _)| terms).collect());
    assert_eq!(terms, representative.result, "{}", representative.name);
}

/// `limits` with the limit of `field`, `max_work`, `max_nodes`,
/// `max_storage_bytes` or `max_frames`, set to `value`.
fn with_limit(limits: Limits, field: LimitField, value: u64) -> Limits {
    match field {
        LimitField::Work => limits.with_max_work(value),
        LimitField::Nodes => limits.with_max_nodes(value),
        LimitField::StorageBytes => limits.with_max_storage_bytes(value),
        LimitField::Frames => limits.with_max_frames(value),
        _ => panic!("a limit that the representatives do not lower"),
    }
}

/// Whether `field` is one of the two storage fields, the only ones reported
/// with a scope.
fn storage_field(field: LimitField) -> bool {
    matches!(field, LimitField::Nodes | LimitField::StorageBytes)
}

/// The least `max_nodes`, `max_storage_bytes` or `max_frames`, as `field`
/// names, under which `representative` passes with the other limits at
/// their defaults. From the held temporary on, or from no frame, a run that
/// fails names `field` with the amount that its check needed beyond the
/// limit, and that amount is the next limit, so the limit rises to the
/// largest total that a check of the run needs. A storage field is reported
/// at scope `Value`, or, for a map, at scope `Frame` for the cost of its
/// frame; the frames without a scope.
fn least_limit(representative: &Representative, field: LimitField) -> u64 {
    let name = representative.name;
    let mut limit = match field {
        LimitField::Nodes => HELD.nodes,
        LimitField::StorageBytes => HELD.bytes,
        _ => 0,
    };
    loop {
        let limits = with_limit(Limits::new(), field, limit);
        let (outcome, _) = held_run(representative, context(limits));
        let Err(error) = outcome else {
            return limit;
        };
        assert_limit(&error, field);
        let exceeded = error.exceeded().unwrap();
        let scope = exceeded.scope();
        if storage_field(field) {
            let frame = representative.frames > 0 && scope == Some(LimitScope::Frame);
            assert!(
                scope == Some(LimitScope::Value) || frame,
                "{name}: {field:?} at {scope:?}"
            );
        } else {
            assert_eq!(scope, None, "{name}: {field:?}");
        }
        let needed = exceeded.amount().value();
        assert_eq!(exceeded.amount(), LimitAmount::Required(needed), "{name}");
        assert!(needed > limit, "{name}: {needed} within {limit}");
        limit = needed;
    }
}

// Each representative input of division with remainder over $\mathbb{Q}$,
// the Euclidean GCD over $\mathbb F_7$ and the map from $\mathbb{Q}$ into
// $\mathbb F_7$, the image and `NotInDomain`, passes with exactly the work,
// the nodes, the bytes and the frames that it needs and fails with one
// unit, one node, one byte or one frame less, with `ResourceLimit` naming
// `max_work`, `max_nodes`, `max_storage_bytes` or `max_frames`, the allowed
// value and the amount that it needed, the storage fields at the scope of
// the check that reaches the peak: `Value` for division, the GCD and the
// map that ends outside its domain, and `Frame` for the map to an image.
// The amounts are measured in the run, not written here: the work of a run
// that no limit stops, and the least limits under which every check of the
// run, beside the temporary that the run holds, fits. The least node and
// byte limits are the peak of the run, which is then compared with the peak
// computed from the contracts apart from it. For the map to an image that
// is the cost of the image, once: its check, made after the frame is left,
// does not count the cost of the frame a second time. For the map that
// ends outside its domain it is the cost of the images of its first two
// terms in its frame together with the division of the denominator 7 by 7,
// more than its frame ever holds. Division and the GCD pass without a
// frame, and a map needs one. After every run, failed or not, the inputs,
// the open frames and `Context::retained()` are unchanged.
#[test]
fn representative_polynomial_algorithms_succeed_at_exact_limits_and_fail_one_below() {
    for representative in &polynomial_representatives() {
        let name = representative.name;
        let (outcome, work) = held_run(representative, default_context());
        assert_representative_result(representative, outcome);
        let nodes = least_limit(representative, LimitField::Nodes);
        let bytes = least_limit(representative, LimitField::StorageBytes);
        let frames = least_limit(representative, LimitField::Frames);
        let peak = representative.peak;
        println!(
            "{name}: work {work}, nodes {nodes} and bytes {bytes} with the held {HELD:?}, \
             a peak of {peak:?}, {frames} frames"
        );
        assert_eq!(
            Storage::new(nodes, bytes),
            HELD.saturating_add(peak),
            "{name}: the peak"
        );
        assert_eq!(frames, representative.frames, "{name}: the frames");
        let exact = Limits::new()
            .with_max_work(work)
            .with_max_nodes(nodes)
            .with_max_storage_bytes(bytes)
            .with_max_frames(frames);
        let (outcome, used) = held_run(representative, context(exact));
        assert_representative_result(representative, outcome);
        assert_eq!(used, work, "{name}");
        let mut needs = vec![
            (LimitField::Work, work),
            (LimitField::Nodes, nodes),
            (LimitField::StorageBytes, bytes),
        ];
        if frames > 0 {
            needs.push((LimitField::Frames, frames));
        }
        for (field, needed) in needs {
            let allowed = needed - 1;
            let (outcome, used) =
                held_run(representative, context(with_limit(exact, field, allowed)));
            let error = outcome.unwrap_err();
            assert_limit(&error, field);
            let exceeded = error.exceeded().unwrap();
            assert_eq!(exceeded.allowed(), allowed, "{name}: {field:?}");
            let amount = LimitAmount::Required(needed);
            assert_eq!(exceeded.amount(), amount, "{name}: {field:?}");
            let scope = storage_field(field).then_some(representative.scope);
            assert_eq!(exceeded.scope(), scope, "{name}: {field:?}");
            // A map that ends outside its domain charges nothing after the
            // check of its last denominator, so failing there on storage it
            // has charged its whole work; every other run stops short of it.
            if representative.result.is_none() && storage_field(field) {
                assert_eq!(used, work, "{name}: {field:?}");
            } else {
                assert!(used < work, "{name}: {field:?}");
            }
        }
    }
}

// Each representative input is run once with a probe that never cancels,
// which counts its charge points $K$, one poll per charge, and then once for
// each $k$ from 1 to $K$ with a probe that cancels at the $k$-th charge
// point: the run fails with `Cancelled` there, having polled $k$ times and
// charged less than the whole run, and leaves its inputs, the open frames
// and `Context::retained()` unchanged. A map cancelled after it has entered
// its frame, the image of its first terms written there among them,
// restores the mark of its entry.
#[test]
fn cancellation_at_every_charge_point_of_polynomial_algorithms() {
    for representative in &polynomial_representatives() {
        let name = representative.name;
        let probe = CountingProbe::never();
        let (outcome, work) = held_run(representative, observed(Limits::new(), &probe));
        assert_representative_result(representative, outcome);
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

/// The seed of the random cases: case `index` is drawn from the seed
/// `RANDOM_POLYNOMIAL_SEED + index` alone.
const RANDOM_POLYNOMIAL_SEED: u64 = 0x5EED_0000_0000_0305;

/// The number of random cases.
const RANDOM_POLYNOMIAL_CASES: u64 = 1_000;

/// The degrees of the random terms: small ones, at which the operations
/// take most of their steps, 64, and 5,000, beyond the default
/// `max_exponent`.
const RANDOM_DEGREES: [u64; 12] = [0, 0, 1, 1, 2, 2, 3, 4, 5, 7, 64, 5_000];

/// The coefficients of the random polynomials over $\mathbb{Q}$, as
/// numerator and denominator: integers, fractions, three fractions whose
/// denominators 7 divides, which lie outside the domain of the reduction
/// into $\mathbb F_7$, and $2^{70}/3$, beyond 64 bits.
const RANDOM_FRACTIONS: [(i128, i128); 12] = [
    (1, 1),
    (-1, 1),
    (2, 1),
    (3, 1),
    (-5, 1),
    (1, 2),
    (-3, 4),
    (2, 3),
    (1, 7),
    (-3, 14),
    (5, 49),
    (1 << 70, 3),
];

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

/// The polynomial of `terms`, pairs of a degree and a coefficient, through
/// the operations of `ring`; terms of the same degree add up.
fn polynomial_of_terms<K>(
    ring: &PolynomialRing<K>,
    terms: &[(u64, K::Element)],
    c: &mut Context,
) -> Polynomial<K>
where
    K: CoefficientRing<Undecided = Infallible>,
{
    let x = ring.generator(c).unwrap();
    let mut sum = ring.zero(c).unwrap();
    for (degree, coefficient) in terms {
        let constant = ring.constant(coefficient, c).unwrap();
        let power = ring.power(&x, *degree, c).unwrap();
        let term = ring.multiply(&constant, &power, c).unwrap();
        sum = ring.add(&sum, &term, c).unwrap();
    }
    sum
}

/// A random polynomial of $\mathbb{Q}[x]$ of at most four terms.
fn random_rational_polynomial(
    ring: &PolynomialRing,
    random: &mut SplitMix64,
    c: &mut Context,
) -> Polynomial {
    let mut terms = Vec::new();
    for _ in 0..random.below(5) {
        let degree = random.pick(&RANDOM_DEGREES);
        let (numerator, denominator) = random.pick(&RANDOM_FRACTIONS);
        let value = Rational::new(integer(numerator), integer(denominator), c).unwrap();
        terms.push((degree, value));
    }
    polynomial_of_terms(ring, &terms, c)
}

/// A random polynomial of $\mathbb F_7[x]$ of at most four terms.
fn random_residue_polynomial(
    ring: &PolynomialRing<PrimeField>,
    random: &mut SplitMix64,
    c: &mut Context,
) -> Polynomial<PrimeField> {
    let mut terms = Vec::new();
    for _ in 0..random.below(5) {
        let degree = random.pick(&RANDOM_DEGREES);
        let n = Integer::from(random.below(7));
        terms.push((degree, ring.coefficient_ring().from_integer(&n, c).unwrap()));
    }
    polynomial_of_terms(ring, &terms, c)
}

/// The default limits, or with one of `max_work`, `max_nodes`,
/// `max_storage_bytes`, `max_integer_bits`, `max_exponent` and `max_frames`
/// lowered to a random value, small enough that the random cases reach it,
/// with the field that was lowered.
fn random_polynomial_limits(random: &mut SplitMix64) -> (Limits, Option<LimitField>) {
    let limits = Limits::new();
    match random.below(10) {
        0 => (
            limits.with_max_work(random.below(400)),
            Some(LimitField::Work),
        ),
        1 => (
            limits.with_max_nodes(random.below(48)),
            Some(LimitField::Nodes),
        ),
        2 => (
            limits.with_max_storage_bytes(random.below(400)),
            Some(LimitField::StorageBytes),
        ),
        3 => (
            limits.with_max_integer_bits(random.below(12)),
            Some(LimitField::IntegerBits),
        ),
        4 => (
            limits.with_max_exponent(random.below(8)),
            Some(LimitField::Exponent),
        ),
        5 => (
            limits.with_max_frames(random.below(2)),
            Some(LimitField::Frames),
        ),
        _ => (limits, None),
    }
}

/// Asserts that `computed`, a result of `operation`, is right, under limits
/// of its own: the quotient $q$ and the remainder $r$ of $a \div b$ satisfy
/// $b q + r = a$ and $\deg r \lt \deg b$; the GCD is monic, or zero for two
/// zero operands, and divides both; and the image of a map is the
/// polynomial of the images $a b^{-1}$ of the coefficients $a/b$, or
/// `NotInDomain` exactly when 7 divides a denominator.
fn assert_right(operation: &Operation, computed: &Computed, index: u64) {
    let c = &mut context(wide());
    match (operation, computed) {
        (Operation::Division(ring, a, b), Computed::Division(q, r)) => {
            assert!(r.degree() < b.degree(), "case {index}: deg r < deg b");
            let product = ring.multiply(b, q, c).unwrap();
            let sum = ring.add(&product, r, c).unwrap();
            assert_eq!(pairs(&sum), pairs(a), "case {index}: b q + r = a");
        }
        (Operation::Gcd(ring, a, b), Computed::Gcd(g)) => {
            match g.coefficients().last() {
                Some(leading) => assert_eq!(leading.value(), 1, "case {index}: monic"),
                None => assert!(a.is_zero() && b.is_zero(), "case {index}: a zero GCD"),
            }
            if !g.is_zero() {
                for p in [a, b] {
                    let rest = ring.remainder(p, g, c).unwrap();
                    assert!(rest.is_zero(), "case {index}: g divides the operands");
                }
            }
        }
        (Operation::Map(_, _, source), Computed::Map(image)) => {
            let images = image.as_ref().map(|image| shown(image, &residue_text));
            assert_eq!(images, reduced_terms(source, 7), "case {index}: the image");
        }
        _ => panic!("case {index}: a result of another operation"),
    }
}

/// The outcome of a random case: what its result reads, or the kind of its
/// error and the exceeded limit with its allowance and amount; and the work
/// that it charged.
type RandomPolynomialOutcome = (
    std::result::Result<Reading, (ErrorKind, Option<(LimitId, u64, LimitAmount)>)>,
    u64,
);

/// Random case `index`: one of the three operations on random inputs,
/// built under limits of their own, run under random limits in a context
/// that holds the temporary `HELD` where the limits admit one, and its
/// result, if any, asserted right; under the default limits instead when
/// `defaults` is set. Returns its outcome, whether its divisor was the zero
/// polynomial, whether it left its inputs, the open frames and
/// `Context::retained()` unchanged, and the limit that was lowered, if any.
fn random_polynomial_case(
    index: u64,
    defaults: bool,
) -> (RandomPolynomialOutcome, bool, bool, Option<LimitField>) {
    let mut random = SplitMix64(RANDOM_POLYNOMIAL_SEED + index);
    let build = &mut context(wide());
    let rationals = polynomial_ring("x", build);
    let f7 = PrimeField::new(7, build).unwrap();
    let residues = PolynomialRing::new(f7, "x", build).unwrap();
    let operation = match random.below(3) {
        0 => {
            let a = random_rational_polynomial(&rationals, &mut random, build);
            let b = random_rational_polynomial(&rationals, &mut random, build);
            Operation::Division(rationals, a, b)
        }
        1 => {
            let a = random_residue_polynomial(&residues, &mut random, build);
            let b = random_residue_polynomial(&residues, &mut random, build);
            Operation::Gcd(residues, a, b)
        }
        _ => {
            let source = random_rational_polynomial(&rationals, &mut random, build);
            Operation::Map(rationals, residues, source)
        }
    };
    let zero_divisor = matches!(&operation, Operation::Division(_, _, b) if b.is_zero());
    let (limits, lowered) = if defaults {
        (Limits::new(), None)
    } else {
        random_polynomial_limits(&mut random)
    };
    let mut c = context(limits);
    let held = c.reserve(HELD);
    let retained = c.retained();
    let inputs = operation.inputs();
    let outcome = operation.run(&mut c);
    let unchanged =
        c.retained() == retained && c.open_frames() == 0 && operation.inputs() == inputs;
    if let Ok(token) = held {
        c.release(token);
    }
    let work = c.work_used();
    if let Ok(computed) = &outcome {
        assert_right(&operation, computed, index);
    }
    let outcome = outcome
        .map(|computed| operation.read(&computed))
        .map_err(|error| {
            let exceeded = error.exceeded();
            let limit = exceeded.map(|e| (e.id().clone(), e.allowed(), e.amount()));
            (error.kind(), limit)
        });
    ((outcome, work), zero_divisor, unchanged, lowered)
}

// 1,000 cases from fixed seeds, each one of the three representative
// operations, division with remainder over $\mathbb{Q}$, the Euclidean GCD
// over $\mathbb F_7$ and the map from $\mathbb{Q}$ into $\mathbb F_7$, on
// random polynomials of at most four terms, with degrees up to 5,000 and
// coefficients beyond 64 bits and outside the domain of the map, under the
// default limits or with one of `max_work`, `max_nodes`,
// `max_storage_bytes`, `max_integer_bits`, `max_exponent` and `max_frames`
// lowered: none panics, and each gives the same outcome and the same work
// when it is run again. Each returns its result, which is right, a map
// giving `NotInDomain` exactly when 7 divides a denominator of its source;
// or fails with `ResourceLimit` naming the lowered limit, or a limit that
// the inputs exceed under the default limits too, where the same case fails
// with the same limit, allowance and amount, or with `DivisionByZero` only
// where the divisor of a division was the zero polynomial; and each leaves
// its inputs, the open frames and `Context::retained()` unchanged. Every
// outcome occurs, and the failures name each of the six limits. The
// operations have no recursion, so there is no case of depth. The seed is
// `0x5EED_0000_0000_0305`, which no other test uses.
#[test]
fn seeded_random_polynomial_algorithms_do_not_panic() {
    let fields = [
        LimitField::Work,
        LimitField::Nodes,
        LimitField::StorageBytes,
        LimitField::IntegerBits,
        LimitField::Exponent,
        LimitField::Frames,
    ];
    let mut counts = [0_u64; 4];
    let mut limits = [0_u64; 6];
    for index in 0..RANDOM_POLYNOMIAL_CASES {
        let run = catch_unwind(|| random_polynomial_case(index, false));
        assert!(
            run.is_ok(),
            "case {index} of the seed {RANDOM_POLYNOMIAL_SEED:#x} panicked or gave a wrong result"
        );
        let (outcome, zero_divisor, unchanged, lowered) = run.unwrap();
        assert!(
            unchanged,
            "case {index}: the inputs, the open frames or the retained storage changed"
        );
        assert_eq!(
            random_polynomial_case(index, false).0,
            outcome,
            "case {index}: a second run"
        );
        let slot = match &outcome.0 {
            Ok(Some(_)) => 0,
            Ok(None) => 1,
            Err((ErrorKind::ResourceLimit, Some((LimitId::Field(field), _, _)))) => {
                let at = fields.iter().position(|f| f == field);
                assert!(at.is_some(), "case {index}: {field:?}");
                // A limit other than the lowered one is one that the inputs
                // exceed under the default limits too, such as the exponent
                // of a degree up to 5,000: the same case fails there with
                // the same limit, allowance and amount.
                if lowered != Some(*field) {
                    let again = random_polynomial_case(index, true).0;
                    assert_eq!(
                        again.0, outcome.0,
                        "case {index}: {field:?} with {lowered:?} lowered"
                    );
                }
                limits[at.unwrap()] += 1;
                2
            }
            Err((ErrorKind::Fault(FaultKind::DivisionByZero), None)) => {
                assert!(zero_divisor, "case {index}: DivisionByZero");
                3
            }
            Err(other) => panic!("case {index}: {other:?}"),
        };
        counts[slot] += 1;
    }
    println!(
        "values, NotInDomain, resource limits, division by zero: {counts:?}; \
         work, nodes, storage bytes, integer bits, exponent, frames: {limits:?}"
    );
    assert!(counts.iter().all(|count| *count > 0), "{counts:?}");
    assert!(limits.iter().all(|count| *count > 0), "{limits:?}");
}

// Monic normalization can enlarge rational coefficients relative to both
// input operands, so `PolynomialRing::gcd` must admit the monic result against
// storage limits; and multi-round Euclidean GCD must keep its exact work cost
// without building discarded quotients in `euclid`.
#[test]
fn gcd_monic_growth_checks_result_storage_and_pins_work() {
    let build = &mut context(wide());
    let ring = polynomial_ring("x", build);
    let f = polynomial(&ring, "(257/251)*x^2 + (263/241)*x + (269/239)", build);
    let g = polynomial(&ring, "(514/251)*x^2 + (526/241)*x + (538/239)", build);
    let expected_monic = polynomial(&ring, "x^2 + (66013/61937)*x + (67519/61423)", build);

    let f_storage = ring.storage(&f);
    let g_storage = ring.storage(&g);
    let monic_storage = ring.storage(&expected_monic);
    assert!(
        monic_storage.bytes > f_storage.bytes && monic_storage.bytes > g_storage.bytes,
        "expected monic storage {monic_storage:?} to exceed operands {f_storage:?} and {g_storage:?}"
    );

    // Probe the least storage byte and node limits required by `gcd`.
    let mut min_bytes = 0_u64;
    loop {
        let mut probe_ctx = context(Limits::new().with_max_storage_bytes(min_bytes));
        match ring.gcd(&f, &g, &mut probe_ctx) {
            Ok(_) => break,
            Err(err) => {
                assert_limit(&err, LimitField::StorageBytes);
                let exceeded = err.exceeded().unwrap();
                assert_eq!(exceeded.scope(), Some(LimitScope::Value));
                let needed = exceeded.amount().value();
                assert!(needed > min_bytes);
                min_bytes = needed;
            }
        }
    }
    let mut min_nodes = 0_u64;
    loop {
        let mut probe_ctx = context(Limits::new().with_max_nodes(min_nodes));
        match ring.gcd(&f, &g, &mut probe_ctx) {
            Ok(_) => break,
            Err(err) => {
                assert_limit(&err, LimitField::Nodes);
                let exceeded = err.exceeded().unwrap();
                assert_eq!(exceeded.scope(), Some(LimitScope::Value));
                let needed = exceeded.amount().value();
                assert!(needed > min_nodes);
                min_nodes = needed;
            }
        }
    }
    assert_eq!(min_bytes, monic_storage.bytes);
    assert_eq!(min_nodes, monic_storage.nodes);

    let f_snap = rational_snapshot(&ring, &f);
    let g_snap = rational_snapshot(&ring, &g);

    // Passes at the exact monic storage limit.
    let mut exact_ctx = context(
        Limits::new()
            .with_max_storage_bytes(min_bytes)
            .with_max_nodes(min_nodes),
    );
    let retained_before = exact_ctx.retained();
    let actual = ring.gcd(&f, &g, &mut exact_ctx).unwrap();
    assert_eq!(pairs(&actual), pairs(&expected_monic));
    assert_eq!(exact_ctx.retained(), retained_before);
    assert_eq!(exact_ctx.open_frames(), 0);
    assert_eq!(rational_snapshot(&ring, &f), f_snap);
    assert_eq!(rational_snapshot(&ring, &g), g_snap);

    // Fails one byte below the monic result's storage requirement.
    let mut below_ctx = context(
        Limits::new()
            .with_max_storage_bytes(min_bytes - 1)
            .with_max_nodes(min_nodes),
    );
    let err = ring.gcd(&f, &g, &mut below_ctx).unwrap_err();
    assert_limit(&err, LimitField::StorageBytes);
    let exceeded = err.exceeded().unwrap();
    assert_eq!(exceeded.allowed(), min_bytes - 1);
    assert_eq!(exceeded.amount(), LimitAmount::Required(min_bytes));
    assert_eq!(exceeded.scope(), Some(LimitScope::Value));
    assert_eq!(below_ctx.retained(), retained_before);
    assert_eq!(below_ctx.open_frames(), 0);
    assert_eq!(rational_snapshot(&ring, &f), f_snap);
    assert_eq!(rational_snapshot(&ring, &g), g_snap);

    // Multi-round Euclidean GCD (>= 3 remainder rounds) over Q[x]:
    // pinning exact work ensures later Euclidean rounds keep using remainder
    // only without building discarded quotient polynomials.
    let a = polynomial(&ring, "x^5 + x^3 + 2*x + 1", build);
    let b = polynomial(&ring, "x^4 + x^2 + x + 1", build);
    let mut work_ctx = default_context();
    let multi_gcd = ring.gcd(&a, &b, &mut work_ctx).unwrap();
    assert_eq!(pairs(&multi_gcd), expected(&[(0, "1")]));
    assert_eq!(work_ctx.work_used(), 95);
    assert_eq!(work_ctx.retained(), retained_before);
    assert_eq!(work_ctx.open_frames(), 0);
}
