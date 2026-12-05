//! The crate-internal pair check of the coefficient fields and the residue
//! rings, tested directly, since no layer of the library calls it yet. The
//! checks of the coefficient traits are in `tests/coefficient.rs`.

use super::{
    CoefficientRing, PrimeField, Rationals, ResidueRing, RingInverse, UnitInverse,
    require_same_parent,
};
use crate::context::CancelFlag;
use crate::multivariate::{MonomialOrder, MultivariateRing};
use crate::number::Integer;
use crate::{Context, ErrorClass, ErrorKind, FaultKind, Limits};

// Negative: the element 2 of F_5 and the element 2 of F_7 have the same
// residue, so only their parents tell them apart, and the pair check of the
// two parents fails with `VariableMismatch`, a fault of the input, in either
// order, under a work limit of 0 and without a charge. Each parent with
// itself passes.
#[test]
fn elements_of_different_prime_fields_fail_with_variable_mismatch() {
    let built = &mut Context::new(Limits::new(), CancelFlag::new());
    let five = PrimeField::new(5, built).unwrap();
    let seven = PrimeField::new(7, built).unwrap();
    let two = Integer::from(2_i64);
    let in_five = five.from_integer(&two, built).unwrap();
    let in_seven = seven.from_integer(&two, built).unwrap();
    assert_eq!((in_five.value(), in_seven.value()), (2, 2));
    let context = &mut Context::new(Limits::new().with_max_work(0), CancelFlag::new());
    for (left, right) in [(&five, &seven), (&seven, &five)] {
        let error = require_same_parent(left, right, context).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::VariableMismatch));
        assert_eq!(error.kind().class(), ErrorClass::Input);
        assert_eq!(error.span(), None);
        assert!(error.exceeded().is_none());
    }
    require_same_parent(&five, &five, context).unwrap();
    require_same_parent(&seven, &seven, context).unwrap();
    assert_eq!(context.work_used(), 0);
}

// Negative: the residue rings Z/6 and Z/9 are different parents, so their
// pair check fails with `VariableMismatch`, a fault of the input, in either
// order, under a work limit of 0 and without a charge, and so does that of
// Z/6 and Z/7, whose moduli have the same bits; and the quotient of a
// residue modulo 6 by the residue 0 modulo 9 fails with `VariableMismatch`,
// not `DivisionByZero`, since the pair check comes before the zero divisor.
// Each ring with itself, and with another ring of the same modulus, passes.
#[test]
fn residues_of_different_moduli_fail_with_variable_mismatch() {
    let built = &mut Context::new(Limits::new(), CancelFlag::new());
    let six = ResidueRing::new(&Integer::from(6_i64), built).unwrap();
    let nine = ResidueRing::new(&Integer::from(9_i64), built).unwrap();
    let seven = ResidueRing::new(&Integer::from(7_i64), built).unwrap();
    let context = &mut Context::new(Limits::new().with_max_work(0), CancelFlag::new());
    for (left, right) in [(&six, &nine), (&nine, &six), (&six, &seven), (&seven, &six)] {
        let error = require_same_parent(left, right, context).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::VariableMismatch));
        assert_eq!(error.kind().class(), ErrorClass::Input);
        assert_eq!(error.span(), None);
        assert!(error.exceeded().is_none());
    }
    require_same_parent(&six, &six, context).unwrap();
    require_same_parent(&nine, &nine, context).unwrap();
    let other_six = ResidueRing::new(&Integer::from(6_i64), built).unwrap();
    require_same_parent(&six, &other_six, context).unwrap();
    assert_eq!(context.work_used(), 0);
    let roomy = &mut Context::new(Limits::new(), CancelFlag::new());
    let error = tagged_quotient((6, 1), (9, 0), roomy).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::VariableMismatch));
    let error = tagged_quotient((9, 1), (9, 0), roomy).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::DivisionByZero));
}

/// The quotient of the pairs $(m, a)$ and $(n, b)$ of a modulus and a
/// residue, as the witnesses of the earlier implementation's specification
/// compose it: the residue rings of the two moduli, built in `context`, the
/// pair check of the two rings, then the unit inverse of the divisor, then
/// the product.
fn tagged_quotient(
    (m, a): (i64, i64),
    (n, b): (i64, i64),
    context: &mut Context,
) -> crate::Result<Integer> {
    let left = ResidueRing::new(&Integer::from(m), context)?;
    let right = ResidueRing::new(&Integer::from(n), context)?;
    require_same_parent(&left, &right, context)?;
    match right.unit_inverse(&Integer::from(b), context)? {
        RingInverse::Inverse(inverse) => left.multiply(&Integer::from(a), &inverse, context),
        RingInverse::NonUnit(divisor) => panic!("{b} is not a unit modulo {n}: {divisor}"),
    }
}

// The witnesses `residueTagged_mismatch_must_report` and
// `residueTagged_witness` of
// `cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:verification/Casxi/Spec/IntegerRings.lean`:
// the residue 3 modulo 5 divided by the residue 0 modulo 7 fails with
// `VariableMismatch` before the zero divisor, under the stated bounds of the
// first, 3 bits, 4 nodes and 24 bytes; the residue 1 modulo 7 divided by the
// residue 3 modulo 7 is 5.
#[test]
fn residue_witnesses_of_the_pair_check() {
    let stated = &mut Context::new(
        Limits::new()
            .with_max_integer_bits(3)
            .with_max_nodes(4)
            .with_max_storage_bytes(24),
        CancelFlag::new(),
    );
    let error = tagged_quotient((5, 3), (7, 0), stated).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::VariableMismatch));
    let roomy = &mut Context::new(Limits::new(), CancelFlag::new());
    assert_eq!(
        tagged_quotient((7, 1), (7, 3), roomy).unwrap(),
        Integer::from(5_i64)
    );
}

// Negative: multivariate rings differing in coefficient ring, variable names
// or order, variable count, or monomial order (including `Block(0)` vs
// `GradedReverseLex`) fail `require_same_parent` with `Fault(VariableMismatch)`,
// and `same_parent` charges deterministically: `coeffs.same_parent` + 1 +
// sum_{i < min(n1, n2)} (min(len_a, len_b) + 1), even when coefficient rings differ.
#[test]
fn different_multivariate_rings_fail_with_variable_mismatch() {
    let built = &mut Context::new(Limits::new(), CancelFlag::new());
    let f5 = PrimeField::new(5, built).unwrap();
    let f7 = PrimeField::new(7, built).unwrap();

    let f5_xy_lex = MultivariateRing::new(f5, &["x", "y"], MonomialOrder::Lex, built).unwrap();
    let f7_xy_lex = MultivariateRing::new(f7, &["x", "y"], MonomialOrder::Lex, built).unwrap();

    let q_xy_lex =
        MultivariateRing::new(Rationals, &["x", "y"], MonomialOrder::Lex, built).unwrap();
    let q_yx_lex =
        MultivariateRing::new(Rationals, &["y", "x"], MonomialOrder::Lex, built).unwrap();
    let q_xz_lex =
        MultivariateRing::new(Rationals, &["x", "z"], MonomialOrder::Lex, built).unwrap();
    let q_x_lex = MultivariateRing::new(Rationals, &["x"], MonomialOrder::Lex, built).unwrap();
    let q_xy_grlex =
        MultivariateRing::new(Rationals, &["x", "y"], MonomialOrder::GradedLex, built).unwrap();
    let q_xy_grevlex = MultivariateRing::new(
        Rationals,
        &["x", "y"],
        MonomialOrder::GradedReverseLex,
        built,
    )
    .unwrap();
    let q_xy_block0 =
        MultivariateRing::new(Rationals, &["x", "y"], MonomialOrder::block(0), built).unwrap();
    let q_xy_block1 =
        MultivariateRing::new(Rationals, &["x", "y"], MonomialOrder::block(1), built).unwrap();
    let q_ab_cde_lex =
        MultivariateRing::new(Rationals, &["ab", "cde"], MonomialOrder::Lex, built).unwrap();

    // PrimeField mismatch still charges 1 + (1+1) + (1+1) = 5 deterministically.
    let c = &mut Context::new(Limits::new(), CancelFlag::new());
    for (left, right) in [(&f5_xy_lex, &f7_xy_lex), (&f7_xy_lex, &f5_xy_lex)] {
        let before = c.work_used();
        let error = require_same_parent(left, right, c).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::VariableMismatch));
        assert_eq!(error.kind().class(), ErrorClass::Input);
        assert_eq!(error.span(), None);
        assert!(error.exceeded().is_none());
        assert_eq!(c.work_used() - before, 5);
    }

    for (left, right, expected_charge) in [
        (&q_xy_lex, &q_yx_lex, 5_u64),
        (&q_xy_lex, &q_xz_lex, 5),
        (&q_xy_lex, &q_x_lex, 3),
        (&q_xy_lex, &q_xy_grlex, 5),
        (&q_xy_grevlex, &q_xy_block0, 5),
        (&q_xy_block0, &q_xy_block1, 5),
        (&q_xy_lex, &q_ab_cde_lex, 5),
    ] {
        let before = c.work_used();
        let error = require_same_parent(left, right, c).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::VariableMismatch));
        assert_eq!(error.kind().class(), ErrorClass::Input);
        assert_eq!(error.span(), None);
        assert_eq!(c.work_used() - before, expected_charge);
    }

    // Identical rings (including freshly constructed equal rings) succeed.
    let q_xy_lex_copy =
        MultivariateRing::new(Rationals, &["x", "y"], MonomialOrder::Lex, built).unwrap();
    let before = c.work_used();
    require_same_parent(&q_xy_lex, &q_xy_lex_copy, c).unwrap();
    assert_eq!(c.work_used() - before, 5);
    require_same_parent(&q_xy_block0, &q_xy_block0, c).unwrap();
}
