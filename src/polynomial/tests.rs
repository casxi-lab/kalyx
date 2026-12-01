//! Unit tests of the polynomials that need their private parts: the measure
//! of the storage cost against a count written here, its amounts beyond
//! `u64::MAX`, the width of degrees, the highest bit of an exponent, the
//! degree guard of the conversion back to terms, the mark that a map of
//! polynomials restores when it stops outside its domain, read through a
//! crate-internal map that reports the context, and the divisions whose
//! degrees lie on both sides of $2^{32}$: the room of the lists of terms of
//! a sparse division, and a divisor whose cost, written with
//! `push_with_cost`, stands for more than $2^{32}$ coefficients.

use std::cell::RefCell;

use super::arithmetic::highest_bit;
use super::conversion::variable_power;
use super::terms::{self, DEGREE_WIDTH, PolynomialTerms};
use super::*;
use crate::coefficient::test_fields::ReportingMap;
use crate::coefficient::{PrimeField, RationalReduction};
use crate::context::CancelFlag;
use crate::number::Integer;
use crate::number::Rational;
use crate::{ErrorKind, FaultKind, LimitAmount, LimitField, LimitId, LimitScope, Limits, parse};

fn context(limits: Limits) -> Context {
    Context::new(limits, CancelFlag::new())
}

/// The bit length of `value`, by repeated halving.
fn bits(value: u64) -> u64 {
    let mut rest = value;
    let mut count = 0;
    while rest > 0 {
        rest /= 2;
        count += 1;
    }
    count
}

/// The cost of the terms `(degree, coefficient)` for a variable name of
/// `length` bytes, counted here from the formula of the contract.
fn recount(terms: &[(u64, Rational)], length: u64) -> Storage {
    if terms.is_empty() {
        return Storage::new(1, 4);
    }
    let mut nodes = 0;
    let mut bytes = 0;
    let mut positive = false;
    for (degree, coefficient) in terms {
        let rb = coefficient.numerator().bits() + coefficient.denominator().bits() + 3;
        match degree {
            0 => {
                nodes += 1;
                bytes += rb;
            }
            1 => {
                nodes += 3;
                bytes += rb + length + 4;
                positive = true;
            }
            k => {
                nodes += 5;
                bytes += rb + length + bits(*k) + 12;
                positive = true;
            }
        }
    }
    nodes += terms.len() as u64 - 1;
    bytes += 4 * (terms.len() as u64 - 1);
    if !positive {
        bytes += length;
    }
    Storage::new(nodes, bytes)
}

// The measure that a list of terms keeps as it grows is the cost that the
// formula gives, for every shape: zero, constants, terms of degree 1 and
// of higher degree, and every length of the variable name.
#[test]
fn the_measure_is_the_storage_formula() {
    let mut state: u64 = 0x5EED_0000_0000_00A1;
    let mut next = || {
        state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    };
    let c = &mut context(Limits::new());
    for case in 0..1_000 {
        let count = (next() % 6) as usize;
        let mut degree = next() % 3;
        let mut terms = Vec::new();
        for _ in 0..count {
            let numerator = (next() % 2_000) as i64 - 1_000;
            let numerator = if numerator == 0 { 7 } else { numerator };
            let denominator = (next() % 50) as i64 + 1;
            let value = Rational::new(
                crate::number::Integer::from(numerator),
                crate::number::Integer::from(denominator),
                c,
            )
            .unwrap();
            terms.push((degree, value));
            degree += 1 + next() % 800;
        }
        let mut list = PolynomialTerms::new();
        for (degree, value) in &terms {
            list.push(&Rationals, *degree, value.clone()).unwrap();
        }
        for name in ["x", "abc", "a_long_variable_name"] {
            let length = name.len() as u64;
            let (nodes, bytes) = list.cost(length);
            let expected = recount(&terms, length);
            assert_eq!(
                (nodes, bytes),
                (Some(expected.nodes), Some(expected.bytes)),
                "case {case}"
            );
            let ring = PolynomialRing::new(Rationals, name, c).unwrap();
            let polynomial = arithmetic::admit(&ring, list.clone(), c).unwrap();
            assert_eq!(ring.storage(&polynomial), expected, "case {case}");
        }
    }
}

// A measure beyond `u64::MAX` exceeds every limit, also `u64::MAX`: the
// nodes are reported before the bytes, with the amount
// `LimitAmount::Bound(u64::MAX)` and the scope `Value`, and the storage
// that the ring reports stops at `u64::MAX`.
#[test]
fn a_measure_beyond_u64_max_exceeds_every_limit() {
    let unlimited = Limits::new()
        .with_max_nodes(u64::MAX)
        .with_max_storage_bytes(u64::MAX);
    let c = &mut context(unlimited);
    let ring = PolynomialRing::new(Rationals, "x", c).unwrap();
    let check = |list: &PolynomialTerms<()>, c: &Context| terms::check(list, "x", c);

    let mut nodes = PolynomialTerms::new();
    nodes
        .push_with_cost(0, (), Storage::new(u64::MAX, 1))
        .unwrap();
    assert!(check(&nodes, c).is_ok());
    nodes.push_with_cost(1, (), Storage::new(1, 1)).unwrap();
    let error = check(&nodes, c).unwrap_err();
    let exceeded = error.exceeded().unwrap();
    assert_eq!(exceeded.id(), &LimitId::Field(LimitField::Nodes));
    assert_eq!(exceeded.amount(), LimitAmount::Bound(u64::MAX));
    assert_eq!(exceeded.scope(), Some(LimitScope::Value));

    let mut bytes = PolynomialTerms::new();
    bytes
        .push_with_cost(0, (), Storage::new(1, u64::MAX - 1))
        .unwrap();
    assert!(check(&bytes, c).is_ok());
    bytes.push_with_cost(2, (), Storage::new(1, 1)).unwrap();
    let error = check(&bytes, c).unwrap_err();
    let exceeded = error.exceeded().unwrap();
    assert_eq!(exceeded.id(), &LimitId::Field(LimitField::StorageBytes));
    assert_eq!(exceeded.amount(), LimitAmount::Bound(u64::MAX));
    // The variable name alone can take the bytes beyond `u64::MAX`.
    let mut named = PolynomialTerms::new();
    named
        .push_with_cost(0, (), Storage::new(1, u64::MAX))
        .unwrap();
    assert_eq!(named.cost(0), (Some(1), Some(u64::MAX)));
    assert_eq!(named.cost(1), (Some(1), None));
    // Both beyond: the nodes are reported.
    nodes
        .push_with_cost(3, (), Storage::new(1, u64::MAX))
        .unwrap();
    let error = check(&nodes, c).unwrap_err();
    assert_eq!(
        error.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::Nodes)
    );
    // Nodes within `u64::MAX` are checked before bytes beyond it: within
    // the limit, the bytes are reported; beyond it, the nodes.
    let c = &mut context(Limits::new());
    let error = check(&bytes, c).unwrap_err();
    let exceeded = error.exceeded().unwrap();
    assert_eq!(exceeded.id(), &LimitId::Field(LimitField::StorageBytes));
    assert_eq!(exceeded.amount(), LimitAmount::Bound(u64::MAX));
    let mut crowded = PolynomialTerms::new();
    crowded
        .push_with_cost(0, (), Storage::new(9_000, u64::MAX))
        .unwrap();
    crowded.push_with_cost(1, (), Storage::new(1, 1)).unwrap();
    let error = check(&crowded, c).unwrap_err();
    let exceeded = error.exceeded().unwrap();
    assert_eq!(exceeded.id(), &LimitId::Field(LimitField::Nodes));
    assert_eq!(exceeded.amount(), LimitAmount::Required(9_000 + 3 + 1));
    // The storage that the ring reports is the measure with the variable
    // name, and an amount beyond `u64::MAX` stops at `u64::MAX`. A ring
    // takes only rationals, whose measure cannot get there, so the
    // saturation is checked on its own.
    let mut constant = PolynomialTerms::new();
    constant.push(&Rationals, 0, Rational::from(1_i64)).unwrap();
    let polynomial = Polynomial { terms: constant };
    assert_eq!(ring.storage(&polynomial), Storage::new(1, 5 + 1));
    assert_eq!(saturated(None), u64::MAX);
    assert_eq!(saturated(Some(6)), 6);
    assert_eq!(saturated(Some(u64::MAX)), u64::MAX);
}

// Degrees are bounded by `max_exponent` and by the width of `i64`, whose
// smaller value is the effective bound that a `ResourceLimit` reports.
#[test]
fn degrees_are_bounded_by_the_width_of_i64() {
    let c = &mut context(Limits::new().with_max_exponent(u64::MAX));
    assert!(terms::check_degree(Some(DEGREE_WIDTH), c).is_ok());
    let error = terms::check_degree(Some(DEGREE_WIDTH + 1), c).unwrap_err();
    let exceeded = error.exceeded().unwrap();
    assert_eq!(exceeded.id(), &LimitId::Field(LimitField::Exponent));
    assert_eq!(exceeded.allowed(), DEGREE_WIDTH);
    assert_eq!(exceeded.amount(), LimitAmount::Required(DEGREE_WIDTH + 1));
    let error = terms::check_degree(None, c).unwrap_err();
    assert_eq!(
        error.exceeded().unwrap().amount(),
        LimitAmount::Bound(u64::MAX)
    );
    let mut list = PolynomialTerms::new();
    list.push(&Rationals, DEGREE_WIDTH + 1, Rational::from(1_i64))
        .unwrap();
    let error = terms::check(&list, "x", c).unwrap_err();
    assert_eq!(
        error.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::Exponent)
    );
}

// The highest bit of an exponent, from which a power starts.
#[test]
fn the_highest_bit_of_an_exponent() {
    for (value, bit) in [
        (1, 1),
        (2, 2),
        (3, 2),
        (5, 4),
        (4_096, 4_096),
        (4_097, 4_096),
        (u64::MAX, 1 << 63),
    ] {
        assert_eq!(highest_bit(value), bit, "{value}");
    }
}

// A degree beyond the width of `i64` never reaches a term: the conversion
// back reports it as a broken invariant, since every admitted polynomial
// has a degree within the width.
#[test]
fn a_degree_beyond_the_width_of_i64_is_an_internal_fault() {
    let c = &mut context(Limits::new());
    let x = Term::symbol("x", c).unwrap();
    let error = variable_power(&x, DEGREE_WIDTH + 1, c).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::Internal));
    let same = variable_power(&x, 1, c).unwrap();
    assert!(same.equals(&x, c).unwrap());
}

// The only writer of a list of terms keeps the degrees strictly increasing:
// a term at or below the last degree is a broken invariant of its caller,
// and nothing is appended.
#[test]
fn a_term_not_above_the_last_degree_is_an_internal_fault() {
    let mut list = PolynomialTerms::new();
    list.push(&Rationals, 2, Rational::from(3_i64)).unwrap();
    for degree in [0, 1, 2] {
        let error = list
            .push(&Rationals, degree, Rational::from(5_i64))
            .unwrap_err();
        assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::Internal));
    }
    assert_eq!(list.degrees(), &[2]);
    // rb(3) = 2 + 1 + 3.
    assert_eq!(list.cost(1), (Some(5), Some(6 + 1 + 2 + 12)));
    list.push(&Rationals, 3, Rational::from(5_i64)).unwrap();
    assert_eq!(list.degrees(), &[2, 3]);
}

// A map of polynomials that stops outside its domain after it has written
// terms restores the mark that it took on entry. The map of
// $5 + x/3 + x^2/7$ from $\mathbb{Q}[x]$ into $\mathbb F_7[x]$ writes the
// images of 5 and $x/3$ and stops at $x^2/7$: at the step before the exit
// the context retains more than on entry, after the exit it retains what it
// did on entry, an open frame and a reservation, and then a reservation of
// exactly the rest of the limits succeeds.
#[test]
fn a_map_stopped_outside_its_domain_restores_the_entry_mark() {
    let limits = Limits::new();
    let c = &mut context(limits);
    let rationals = PolynomialRing::new(Rationals, "x", c).unwrap();
    let f7 = PrimeField::new(7, c).unwrap();
    let residues = PolynomialRing::new(f7, "x", c).unwrap();
    let term = parse("5 + x/3 + x^2/7", c).unwrap();
    let source = rationals.expand(&term, c).unwrap();
    assert_eq!(source.degrees(), &[0, 1, 2]);

    let outer = c.enter_frame().unwrap();
    c.set_frame_cost(&outer, Storage::new(2, 10)).unwrap();
    let held = c.reserve(Storage::new(3, 20)).unwrap();
    let entry = c.retained();
    assert_eq!(entry, Storage::new(5, 30));

    let reports = RefCell::new(Vec::new());
    let report = |context: &Context| reports.borrow_mut().push(context.retained());
    let map = ReportingMap {
        inner: RationalReduction::new(f7),
        report: &report,
    };
    match residues.map(&map, &source, c).unwrap() {
        MapResult::NotInDomain => {}
        MapResult::Mapped(_) => panic!("1/7 is outside the domain of the reduction"),
    }
    let reports = reports.take();
    // Before the map of each coefficient: nothing written, then the image
    // 5 of 5, $(1, 7 + 1)$ with the variable name, then also the image
    // $5x$ of $x/3$ and the addition, $(1, 7) + (3, 7 + 1 + 4) + (1, 4)$.
    assert_eq!(
        reports,
        [
            entry,
            entry.saturating_add(Storage::new(1, 8)),
            entry.saturating_add(Storage::new(5, 23)),
        ]
    );
    let before = reports[reports.len() - 1];
    assert!(before.nodes > entry.nodes && before.bytes > entry.bytes);
    assert_eq!(c.retained(), entry);
    assert_eq!(c.open_frames(), 1);

    let rest = Storage::new(
        limits.max_nodes - entry.nodes,
        limits.max_storage_bytes - entry.bytes,
    );
    let room = c.reserve(rest).unwrap();
    c.release(room);
    let error = c
        .reserve(Storage::new(rest.nodes + 1, rest.bytes))
        .unwrap_err();
    let exceeded = error.exceeded().unwrap();
    assert_eq!(exceeded.id(), &LimitId::Field(LimitField::Nodes));
    assert_eq!(exceeded.scope(), Some(LimitScope::Temporary));
    c.release(held);
    c.leave_frame(outer);
    assert_eq!(c.retained(), Storage::ZERO);
}

/// Whether the elements `a` and `b` of `k` are equal: the zero test finds
/// their difference zero.
fn same_element<K>(k: &K, a: &K::Element, b: &K::Element, c: &mut Context) -> bool
where
    K: CoefficientRing<Undecided = Infallible>,
{
    let difference = k.subtract(a, b, c).unwrap();
    k.zero_test(&difference, c).unwrap() == crate::coefficient::ZeroTest::Zero
}

/// Whether `p` has the terms `terms`, pairs of a degree and an integer whose
/// image in the coefficient ring is the coefficient.
fn has_terms<K>(ring: &PolynomialRing<K>, p: &Polynomial<K>, terms: &[(u64, i64)]) -> bool
where
    K: CoefficientRing<Undecided = Infallible>,
{
    let c = &mut context(Limits::new());
    let k = ring.coefficient_ring();
    p.terms.len() == terms.len()
        && terms.iter().enumerate().all(|(index, &(degree, n))| {
            let image = k.from_integer(&Integer::from(n), c).unwrap();
            let (stored, coefficient) = p.terms.term(index).unwrap();
            stored == degree && same_element(k, coefficient, &image, c)
        })
}

/// The polynomial of `ring` with the terms `terms`, pairs of a degree in
/// increasing order and an integer whose image is the coefficient, written
/// directly into the list of terms.
fn sparse<K>(ring: &PolynomialRing<K>, terms: &[(u64, i64)]) -> Polynomial<K>
where
    K: CoefficientRing<Undecided = Infallible>,
{
    let c = &mut context(Limits::new());
    let k = ring.coefficient_ring();
    let mut list = PolynomialTerms::new();
    for &(degree, n) in terms {
        let image = k.from_integer(&Integer::from(n), c).unwrap();
        list.push(k, degree, image).unwrap();
    }
    Polynomial { terms: list }
}

/// The divisions of `sparse_division_across_two_to_the_thirty_two_allocates_by_terms`
/// for the degree $D$ = `degree`.
fn sparse_divisions<K>(ring: &PolynomialRing<K>, degree: u64, c: &mut Context)
where
    K: CoefficientField<Undecided = Infallible>,
{
    let d = degree;
    let a = sparse(ring, &[(0, 3), (d, 1), (d + 1, 1)]);
    let b = sparse(ring, &[(0, 1), (d, 1)]);
    let x = sparse(ring, &[(1, 1)]);
    let power = sparse(ring, &[(d, 1)]);
    for (dividend, divisor, quotient, remainder) in [
        (&a, &b, &[(0, 1), (1, 1)][..], &[(0, 2), (1, -1)][..]),
        (&x, &power, &[][..], &[(1, 1)][..]),
        (&power, &x, &[(d - 1, 1)][..], &[][..]),
    ] {
        let at = format!(
            "D = {d}: degrees {:?} by {:?}",
            dividend.degrees(),
            divisor.degrees()
        );
        let before = c.work_used();
        let division = ring.divide_with_remainder(dividend, divisor, c).unwrap();
        let work = c.work_used() - before;
        assert!(work < 100, "{at}: the work {work}");
        assert!(has_terms(ring, &division.quotient, quotient), "{at}: q");
        assert!(has_terms(ring, &division.remainder, remainder), "{at}: r");
        let room = dividend.terms.len() + divisor.terms.len();
        assert!(
            division.quotient.terms.capacity() <= room,
            "{at}: the room of q"
        );
        assert!(
            division.remainder.terms.capacity() <= room,
            "{at}: the room of r"
        );
        let alone = ring.remainder(dividend, divisor, c).unwrap();
        assert!(has_terms(ring, &alone, remainder), "{at}: a rem b");
        assert!(alone.terms.capacity() <= room, "{at}: the room of a rem b");
    }
}

// A division takes memory by the number of its terms, not by its degrees:
// under the default work budget and `max_exponent` $= 2^{40}$, for
// $D = 2^{32} - 1$, $2^{32}$ and $2^{32} + 1$, over $\mathbb{Q}$ and
// $\mathbb F_7$, $(x^{D + 1} + x^D + 3) \div (x^D + 1)$ gives $x + 1$ and
// $2 - x$, $x \div x^D$ gives 0 and $x$, and $x^D \div x$ gives $x^{D - 1}$
// and 0, each with fewer than 100 units of work, and the lists of terms of
// the quotient and the remainder, and of the remainder alone, have room for
// no more terms than the two operands have together.
#[test]
fn sparse_division_across_two_to_the_thirty_two_allocates_by_terms() {
    let c = &mut context(Limits::new().with_max_exponent(1 << 40));
    let rationals = PolynomialRing::new(Rationals, "x", c).unwrap();
    let f7 = PrimeField::new(7, c).unwrap();
    let residues = PolynomialRing::new(f7, "x", c).unwrap();
    for degree in [(1 << 32) - 1, 1 << 32, (1 << 32) + 1] {
        sparse_divisions(&rationals, degree, c);
        sparse_divisions(&residues, degree, c);
    }
}

/// Asserts that `result` fails with `ResourceLimit` naming `field` at the
/// scope `Value`.
fn assert_value_limit<T>(result: Result<T>, field: LimitField, what: &str) {
    let Err(error) = result else {
        panic!("{what}: expected ResourceLimit");
    };
    assert_eq!(error.kind(), ErrorKind::ResourceLimit, "{what}");
    let exceeded = error.exceeded().unwrap();
    assert_eq!(exceeded.id(), &LimitId::Field(field), "{what}");
    assert_eq!(exceeded.scope(), Some(LimitScope::Value), "{what}");
}

/// The polynomial $x^{\mathrm{degree}}$ of $\mathbb F_7[x]$ whose
/// coefficient 1 costs `cost`, written with `push_with_cost`.
fn costly(field: &PrimeField, degree: u64, cost: Storage) -> Polynomial<PrimeField> {
    let one = field.one(&mut context(Limits::new())).unwrap();
    let mut list = PolynomialTerms::new();
    list.push_with_cost(degree, one, cost).unwrap();
    Polynomial { terms: list }
}

// A divisor whose cost stands for more than $2^{32}$ coefficients fails on
// entry, before any allocation: over $\mathbb F_7$, the divisor $x^D$ whose
// coefficient costs $2^{32} + 1$ nodes, written with `push_with_cost`, for
// $D = 1$ under the default limits and for $D = 2^{32}$ under
// `max_exponent` $= 2^{40}$, fails the division with remainder of $x^{D + 1}$,
// the remainder alone and a modular power with `ResourceLimit` naming
// `max_nodes` at the scope `Value`, before any charge, and a GCD after the
// unit of its first round. A dividend that fails its own check is reported
// first: one whose bytes exceed `max_storage_bytes` names that limit, while a
// modular power with the exponent 0 does not read its base and returns the
// remainder of 1. Under limits that admit the cost, the same divisions return
// $x$ and 0, and for $D = 2^{32}$, $x \div x^D$ returns 0 and $x$, without a
// panic.
#[test]
fn prime_field_division_by_more_than_two_to_the_thirty_two_coefficients_does_not_panic() {
    let field = PrimeField::new(7, &mut context(Limits::new())).unwrap();
    let ring = PolynomialRing::new(field, "x", &mut context(Limits::new())).unwrap();
    let wide = Storage::new((1 << 32) + 1, 5);
    for (limits, degree) in [
        (Limits::new(), 1),
        (Limits::new().with_max_exponent(1 << 40), 1 << 32),
    ] {
        let c = &mut context(limits);
        let divisor = costly(&field, degree, wide);
        let dividend = costly(&field, degree + 1, Storage::new(1, 5));
        let at = format!("D = {degree}");
        let division = ring.divide_with_remainder(&dividend, &divisor, c);
        assert_value_limit(division, LimitField::Nodes, &format!("{at}: a / b"));
        let remainder = ring.remainder(&dividend, &divisor, c);
        assert_value_limit(remainder, LimitField::Nodes, &format!("{at}: a rem b"));
        let power = ring.power_mod(&dividend, 3, &divisor, c);
        assert_value_limit(power, LimitField::Nodes, &format!("{at}: a^3 mod b"));
        assert_eq!(c.work_used(), 0, "{at}: no charge");
        let gcd = ring.gcd(&dividend, &divisor, c);
        assert_value_limit(gcd, LimitField::Nodes, &format!("{at}: gcd(a, b)"));
        assert_eq!(c.work_used(), 1, "{at}: the unit of the first round");
        let heavy = costly(&field, degree + 1, Storage::new(1, u64::MAX / 2));
        let division = ring.divide_with_remainder(&heavy, &divisor, c);
        let what = format!("{at}: the dividend first");
        assert_value_limit(division, LimitField::StorageBytes, &what);
        assert_eq!(c.work_used(), 1, "{at}: no further charge");
        let x = costly(&field, 1, Storage::new(1, 5));
        let power = ring.power_mod(&heavy, 0, &x, c).unwrap();
        assert!(has_terms(&ring, &power, &[(0, 1)]), "{at}: a^0 mod x");

        let roomy = limits
            .with_max_nodes(u64::MAX)
            .with_max_storage_bytes(u64::MAX);
        let c = &mut context(roomy);
        let division = ring.divide_with_remainder(&dividend, &divisor, c).unwrap();
        assert!(has_terms(&ring, &division.quotient, &[(1, 1)]), "{at}: q");
        assert!(division.remainder.is_zero(), "{at}: r");
        let x = costly(&field, 1, Storage::new(1, 5));
        if degree > 1 {
            let division = ring.divide_with_remainder(&x, &divisor, c).unwrap();
            assert!(division.quotient.is_zero(), "{at}: x / b");
            assert!(
                has_terms(&ring, &division.remainder, &[(1, 1)]),
                "{at}: x rem b"
            );
        }
    }
}

// Over a ring that breaks the field laws, long division stops with
// `Fault(Internal)` at the first step that the laws would rule out, so that
// it ends under any work budget: in the residues modulo 4 the inverse of 2
// is 0, so a quotient coefficient tests zero, which ends the division after
// the unit of its first step and before the subtraction, and in the residues
// modulo 6
// the inverse of 5 is 1, so $x - 5x = 2x$ keeps the degree. A GCD meets the
// same step through its first division.
#[test]
fn long_division_over_a_ring_without_the_field_laws_is_an_internal_fault() {
    use crate::coefficient::test_fields::ExactResidues;
    let internal = Some(ErrorKind::Fault(FaultKind::Internal));
    let c = &mut context(Limits::new().with_max_work(1_000));
    let ring = PolynomialRing::new(ExactResidues { p: 4 }, "x", c).unwrap();
    let a = sparse(&ring, &[(1, 1)]);
    let b = sparse(&ring, &[(1, 2)]);
    let before = c.work_used();
    let error = ring.divide_with_remainder(&a, &b, c).err();
    assert_eq!(error.map(|error| error.kind()), internal, "modulo 4");
    assert_eq!(c.work_used() - before, 1, "modulo 4: the zero coefficient");
    let ring = PolynomialRing::new(ExactResidues { p: 6 }, "x", c).unwrap();
    let a = sparse(&ring, &[(1, 1)]);
    let b = sparse(&ring, &[(1, 5)]);
    let error = ring.divide_with_remainder(&a, &b, c).err();
    assert_eq!(error.map(|error| error.kind()), internal, "modulo 6");
    let error = ring.gcd(&a, &b, c).err();
    assert_eq!(error.map(|error| error.kind()), internal, "gcd modulo 6");
}
