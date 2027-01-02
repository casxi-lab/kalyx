use core::any::Any;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

use crate::algebra::factor_univariate;
use crate::assumptions::{Assumptions, Property};
use crate::binary64::Binary64;
use crate::coefficient::{
    CoefficientRing, Integers, NumberField, PrimeField, Rationals, ResidueRing,
};
use crate::command::{DivremAnswer, GcdexAnswer, QueryAnswer};
use crate::context::{CancelFlag, Storage, StorageCost};
use crate::functions::FunctionValue;
use crate::number::{Integer, Rational};
use crate::polynomial::PolynomialRing;
use crate::real_roots::{ComplexAlgebraic, RealAlgebraic};
use crate::term::{Relation, Term};
use crate::{
    Context, ErrorKind, Evidence, FaultKind, LimitField, LimitId, Limits, Settled, Truth, parse,
};

use super::polynomial::push_charged;
use super::{
    AtomPayload, BINARY64_DISPLAY_BYTES, BINARY64_STORAGE, BaseScalarRing, Binary64Value,
    ErasedPolynomial, KIND_BINARY64, KIND_ITERATOR, KIND_LIST, KIND_MAP, KIND_POLYNOMIAL,
    KIND_PROGRAM, KIND_RANDOM_STREAM, KIND_RECORD, KIND_TERM, KIND_TEXT, KIND_TRUTH, KIND_TUPLE,
    KIND_USER_FUNCTION, KindDescriptor, KindId, KindOrigin, KindRegistry, List, RESERVED_SLOTS,
    TRUTH_STORAGE, TagClass, VALUE_KINDS, Value, classify_tag, find_kind, find_kind_by_tag,
    find_reserved, find_reserved_by_tag, is_finite_bits, is_kind_name, resolve_constructible_name,
    resolve_constructible_tag, truth_equal, truth_from_bool, truth_stored_eq, truth_to_bool,
};

const SEMANTICS_DOC: &str = include_str!("../../docs/semantics.md");
const BINARY64_VALUE_SRC: &str = include_str!("binary64.rs");

pub(super) fn make_context(limits: Limits) -> Context {
    Context::new(limits, CancelFlag::new())
}

pub(crate) fn semantics_value_kind_names() -> Vec<String> {
    let header = "| Kind | Level | Component | Line | Condition | Scope | Display | Display tests | Reading | Round-trip tests | Value model and encoding |";
    let mut lines = SEMANTICS_DOC
        .lines()
        .map(str::trim_start)
        .skip_while(|line| *line != header);
    assert_eq!(lines.next(), Some(header), "missing value-kinds table");
    assert!(
        lines.next().is_some_and(|rule| rule.starts_with("| ---")),
        "missing table separator"
    );
    lines
        .take_while(|line| line.starts_with('|'))
        .map(|line| {
            let first_cell = line
                .trim_matches('|')
                .split(" | ")
                .next()
                .expect("first column");
            first_cell.trim().replace('`', "")
        })
        .collect()
}

fn make_number_field(
    poly_text: &str,
    embedding: Option<u64>,
    context: &mut Context,
) -> NumberField {
    let qx = PolynomialRing::new(Rationals, "x", context).unwrap();
    let term = parse(poly_text, context).unwrap();
    let poly = qx.expand(&term, context).unwrap();
    let Settled::Value(fac) = factor_univariate(&qx, &poly, context).unwrap() else {
        panic!("expected clean factorization for {poly_text}");
    };
    let cert = fac.factors()[0].certificate();
    match embedding {
        Some(idx) => NumberField::with_embedding(cert, idx, context).unwrap(),
        None => NumberField::new(cert, context).unwrap(),
    }
}

#[test]
fn all_53_semantics_value_kinds_have_registry_entries() {
    let semantics_kinds = semantics_value_kind_names();
    assert_eq!(
        semantics_kinds.len(),
        53,
        "expected 37 release 0.1-0.2 kinds, 4 numerical kinds, 5 collection kinds, iterator, user-function, program, binary64, random-stream, polynomial and assumption-scope"
    );

    let expected_53: [(&str, u8, KindOrigin); 53] = [
        ("term", 0x00, KindOrigin::Existing0102),
        ("divrem", 0x01, KindOrigin::Existing0102),
        ("gcdex", 0x02, KindOrigin::Existing0102),
        ("squarefree", 0x03, KindOrigin::Existing0102),
        ("roots", 0x04, KindOrigin::Existing0102),
        ("root-count", 0x05, KindOrigin::Existing0102),
        ("function-value", 0x06, KindOrigin::Existing0102),
        ("factorization", 0x07, KindOrigin::Existing0102),
        ("partial-fractions", 0x08, KindOrigin::Existing0102),
        ("rational-function", 0x09, KindOrigin::Existing0102),
        ("query", 0x0A, KindOrigin::Existing0102),
        ("multivariate-ring", 0x0B, KindOrigin::Existing0102),
        ("multivariate-polynomial", 0x0C, KindOrigin::Existing0102),
        ("multivariate-division", 0x0D, KindOrigin::Existing0102),
        ("multivariate-factorization", 0x0E, KindOrigin::Existing0102),
        ("series", 0x0F, KindOrigin::Existing0102),
        ("real-algebraic", 0x10, KindOrigin::Existing0102),
        ("complex-algebraic", 0x11, KindOrigin::Existing0102),
        ("complex-roots", 0x12, KindOrigin::Existing0102),
        ("real-set", 0x13, KindOrigin::Existing0102),
        ("relation", 0x14, KindOrigin::Existing0102),
        ("number-field", 0x15, KindOrigin::Existing0102),
        ("field-element", 0x16, KindOrigin::Existing0102),
        ("precision", 0x40, KindOrigin::Release03),
        ("real-ball", 0x41, KindOrigin::Release03),
        ("complex-ball", 0x42, KindOrigin::Release03),
        ("rounded-real", 0x43, KindOrigin::Release03),
        ("number", 0x17, KindOrigin::Existing0102),
        ("constant", 0x18, KindOrigin::Existing0102),
        ("algebraic-constant", 0x19, KindOrigin::Existing0102),
        ("complex-algebraic-constant", 0x1A, KindOrigin::Existing0102),
        ("symbol", 0x1B, KindOrigin::Existing0102),
        ("call", 0x1C, KindOrigin::Existing0102),
        ("piecewise", 0x1D, KindOrigin::Existing0102),
        ("formal-call", 0x1E, KindOrigin::Existing0102),
        ("power", 0x1F, KindOrigin::Existing0102),
        ("product", 0x20, KindOrigin::Existing0102),
        ("sum", 0x21, KindOrigin::Existing0102),
        ("condition", 0x22, KindOrigin::Existing0102),
        ("truth", 0x23, KindOrigin::Existing0102),
        ("evidence", 0x24, KindOrigin::Existing0102),
        ("text", 0x44, KindOrigin::Release03),
        ("list", 0x45, KindOrigin::Release03),
        ("tuple", 0x46, KindOrigin::Release03),
        ("record", 0x47, KindOrigin::Release03),
        ("map", 0x48, KindOrigin::Release03),
        ("iterator", 0x49, KindOrigin::Release03),
        ("user-function", 0x4A, KindOrigin::Release03),
        ("program", 0x4B, KindOrigin::Release03),
        ("binary64", 0x4C, KindOrigin::Release03),
        ("random-stream", 0x4D, KindOrigin::Release03),
        ("polynomial", 0x4E, KindOrigin::Release03),
        ("assumption-scope", 0x4F, KindOrigin::Release03),
    ];

    let expected_names: Vec<String> = expected_53
        .iter()
        .map(|(name, _, _)| (*name).to_owned())
        .collect();
    assert_eq!(semantics_kinds, expected_names);

    for (name, tag, origin) in expected_53 {
        assert!(is_kind_name(name), "invalid kind name {name}");
        let by_name = find_kind(name).unwrap_or_else(|| panic!("missing kind {name}"));
        assert_eq!(by_name.name(), name);
        assert_eq!(by_name.tag(), tag);
        assert_eq!(by_name.origin(), origin);
        assert_eq!(find_kind_by_tag(tag), Some(by_name));
        assert_eq!(classify_tag(tag), TagClass::Active(by_name));
        assert_eq!(resolve_constructible_tag(tag).unwrap(), by_name);
        assert_eq!(resolve_constructible_name(name).unwrap(), by_name);
        assert_eq!(KindId::from_tag(tag).unwrap(), by_name.id());
        assert_eq!(KindId::from_name(name).unwrap(), by_name.id());
    }

    // 53 active built-in kinds + 4 reserved slots = 57 slots total.
    assert_eq!(VALUE_KINDS.len(), 53);
    assert_eq!(VALUE_KINDS.len() + RESERVED_SLOTS.len(), 57);
    assert_eq!(find_kind("iterator"), Some(KIND_ITERATOR));
    assert!(!KIND_ITERATOR.has_input_syntax());
    for written in [KIND_USER_FUNCTION, KIND_PROGRAM] {
        assert_eq!(find_kind(written.name()), Some(written));
        assert!(written.has_input_syntax(), "{}", written.name());
    }
    assert_eq!(find_kind("binary64"), Some(KIND_BINARY64));
    assert_eq!(find_kind_by_tag(0x4C), Some(KIND_BINARY64));
    assert_eq!(KIND_BINARY64.origin(), KindOrigin::Release03);
    assert!(!KIND_BINARY64.has_input_syntax());
    assert_eq!(find_kind("random-stream"), Some(KIND_RANDOM_STREAM));
    assert_eq!(find_kind_by_tag(0x4D), Some(KIND_RANDOM_STREAM));
    assert!(!KIND_RANDOM_STREAM.has_input_syntax());
    assert_eq!(find_kind("polynomial"), Some(KIND_POLYNOMIAL));
    assert_eq!(find_kind_by_tag(0x4E), Some(KIND_POLYNOMIAL));
    assert_eq!(KIND_POLYNOMIAL.origin(), KindOrigin::Release03);
    assert!(!KIND_POLYNOMIAL.has_input_syntax());
    assert!(find_kind("assumption-scope").is_some_and(|kind| kind.has_input_syntax()));
    for collection in [KIND_TEXT, KIND_LIST, KIND_TUPLE, KIND_RECORD, KIND_MAP] {
        assert_eq!(find_kind(collection.name()), Some(collection));
        assert!(collection.has_input_syntax(), "{}", collection.name());
    }

    // All names and tags are pairwise distinct and valid.
    for (i, left) in VALUE_KINDS.iter().enumerate() {
        assert!(is_kind_name(left.name()), "{}", left.name());
        for right in &VALUE_KINDS[i + 1..] {
            assert_ne!(left.name(), right.name());
            assert_ne!(left.tag(), right.tag());
        }
    }

    // Excluded kinds are never registered.
    for absent in ["boolean", "array", "column", "data-table"] {
        assert!(find_kind(absent).is_none(), "{absent} must not exist");
        assert_eq!(
            resolve_constructible_name(absent).unwrap_err().kind(),
            ErrorKind::Fault(FaultKind::Unsupported)
        );
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct TestWidget {
    code: u64,
}

impl AtomPayload for TestWidget {
    fn write_display(&self, out: &mut String, context: &mut Context) -> crate::Result<()> {
        push_charged(out, &format!("widget({})", self.code), context)
    }

    fn atom_storage(&self) -> Storage {
        Storage::new(1, 8)
    }

    fn clone_box(&self) -> Box<dyn AtomPayload> {
        Box::new(self.clone())
    }

    fn stored_eq(&self, other: &dyn AtomPayload, context: &mut Context) -> crate::Result<bool> {
        context.charge(1)?;
        Ok(other
            .as_any()
            .downcast_ref::<Self>()
            .is_some_and(|rhs| self.code == rhs.code))
    }

    fn value_equal(&self, other: &dyn AtomPayload, context: &mut Context) -> crate::Result<Truth> {
        Ok(truth_from_bool(self.stored_eq(other, context)?))
    }

    fn as_any(&self) -> &dyn Any {
        self
    }
}

#[test]
fn test_only_kind_registers_and_constructs_without_central_enum_change() {
    let mut ctx = make_context(Limits::new());
    let custom = KindDescriptor::extension("test-widget", 0x60, false).unwrap();
    assert_eq!(custom.name(), "test-widget");
    assert_eq!(custom.tag(), 0x60);
    assert_eq!(custom.origin(), KindOrigin::Extension);
    assert!(!custom.has_input_syntax());

    let mut registry = KindRegistry::new();
    assert_eq!(registry.active_count(), VALUE_KINDS.len());
    registry.register_extension(custom).unwrap();
    assert_eq!(registry.active_count(), VALUE_KINDS.len() + 1);
    assert_eq!(registry.find_kind("test-widget"), Some(custom));
    assert_eq!(registry.find_kind_by_tag(0x60), Some(custom));
    assert_eq!(registry.resolve_constructible_tag(0x60).unwrap(), custom);
    assert_eq!(
        registry.resolve_constructible_name("test-widget").unwrap(),
        custom
    );

    // Duplicate registration fails with InvalidBinding.
    assert_eq!(
        registry.register_extension(custom).unwrap_err().kind(),
        ErrorKind::Fault(FaultKind::InvalidBinding)
    );
    let same_tag = KindDescriptor::extension("test-widget-2", 0x60, false).unwrap();
    assert_eq!(
        registry.register_extension(same_tag).unwrap_err().kind(),
        ErrorKind::Fault(FaultKind::InvalidBinding)
    );

    // Invalid names and out-of-range tags are rejected.
    for bad_name in ["", "TestWidget", "1widget", "test_widget", "-widget"] {
        assert!(!is_kind_name(bad_name), "{bad_name:?}");
        assert_eq!(
            KindDescriptor::extension(bad_name, 0x61, false)
                .unwrap_err()
                .kind(),
            ErrorKind::Fault(FaultKind::InvalidBinding)
        );
    }
    for bad_tag in [0x00, 0x24, 0x4E, 0x5F, 0xC4, 0xD0, 0xFF] {
        assert_eq!(
            KindDescriptor::extension("test-bad-tag", bad_tag, false)
                .unwrap_err()
                .kind(),
            ErrorKind::Fault(FaultKind::InvalidEncoding)
        );
    }

    // Construct Values of the test-only kind without modifying any enum.
    let a = Value::from_atom(custom, TestWidget { code: 42 }, &mut ctx).unwrap();
    let b = Value::from_atom(custom, TestWidget { code: 42 }, &mut ctx).unwrap();
    let c = Value::from_atom(custom, TestWidget { code: 99 }, &mut ctx).unwrap();
    let t = Value::from_truth(Truth::True, &mut ctx).unwrap();

    assert_eq!(a.descriptor(), custom);
    assert_eq!(a.kind_id(), custom.id());
    assert_eq!(a.kind_name(), "test-widget");
    assert_eq!(a.kind_tag(), 0x60);
    assert_eq!(a.storage(), Storage::new(1, 8));
    assert_eq!(
        a.downcast_atom::<TestWidget>(),
        Some(&TestWidget { code: 42 })
    );
    assert!(a.as_truth().is_none());
    assert!(a.as_term().is_none());
    assert!(a.as_polynomial().is_none());

    assert_eq!(a.equal(&b, &mut ctx).unwrap(), Truth::True);
    assert_eq!(a.equal(&c, &mut ctx).unwrap(), Truth::False);
    assert_eq!(a.equal(&t, &mut ctx).unwrap(), Truth::False);
    assert!(a.stored_eq(&b, &mut ctx).unwrap());
    assert!(!a.stored_eq(&c, &mut ctx).unwrap());
    assert!(!a.stored_eq(&t, &mut ctx).unwrap());

    let cloned = a.clone_checked(&mut ctx).unwrap();
    assert_eq!(cloned.storage(), a.storage());
    assert_eq!(cloned.equal(&a, &mut ctx).unwrap(), Truth::True);

    // The payload writes its own display, alone and inside a container.
    assert_eq!(a.display(&mut ctx).unwrap(), "widget(42)");
    let list = List::from_values(&[a, t, c], &mut ctx).unwrap();
    let list = Value::from_list(list, &mut ctx).unwrap();
    assert_eq!(
        list.display(&mut ctx).unwrap(),
        "list(widget(42), true, widget(99))"
    );
}

#[test]
fn collection_kinds_reject_atom_payloads() {
    // An atom under the descriptor of a collection kind would be a value of
    // that kind without its payload, at an atom position of every container,
    // and an atom under that of `iterator` an iterator without a stage.
    let mut ctx = make_context(Limits::new());
    for kind in [
        KIND_TEXT,
        KIND_LIST,
        KIND_TUPLE,
        KIND_RECORD,
        KIND_MAP,
        KIND_ITERATOR,
    ] {
        let error = Value::from_atom(kind, Truth::True, &mut ctx).unwrap_err();
        assert_eq!(
            error.kind(),
            ErrorKind::Fault(FaultKind::Unsupported),
            "{}",
            kind.name()
        );
    }
    assert_eq!(ctx.work_used(), 0);
}

#[test]
fn all_four_reserved_slots_are_unconstructible_with_unsupported() {
    let expected: [(&str, u8, &str); 4] = [
        ("quantity", 0xC0, "0.7"),
        ("date", 0xC1, "0.7"),
        ("distribution", 0xC2, "0.6"),
        ("geometry", 0xC3, "0.7"),
    ];
    assert_eq!(RESERVED_SLOTS.len(), 4);

    let registry = KindRegistry::new();
    for (index, (name, tag, target)) in expected.iter().enumerate() {
        let slot = RESERVED_SLOTS[index];
        assert_eq!(slot.name(), *name);
        assert_eq!(slot.tag(), *tag);
        assert_eq!(slot.target_release(), *target);

        assert_eq!(find_reserved(name), Some(slot));
        assert_eq!(find_reserved_by_tag(*tag), Some(slot));
        assert!(find_kind(name).is_none());
        assert!(find_kind_by_tag(*tag).is_none());
        assert_eq!(classify_tag(*tag), TagClass::Reserved(slot));
        assert_eq!(registry.classify_tag(*tag), TagClass::Reserved(slot));

        assert_eq!(
            resolve_constructible_tag(*tag).unwrap_err().kind(),
            ErrorKind::Fault(FaultKind::Unsupported)
        );
        assert_eq!(
            resolve_constructible_name(name).unwrap_err().kind(),
            ErrorKind::Fault(FaultKind::Unsupported)
        );
        assert_eq!(
            registry.resolve_constructible_tag(*tag).unwrap_err().kind(),
            ErrorKind::Fault(FaultKind::Unsupported)
        );
        assert_eq!(
            registry
                .resolve_constructible_name(name)
                .unwrap_err()
                .kind(),
            ErrorKind::Fault(FaultKind::Unsupported)
        );
        assert_eq!(
            KindId::from_tag(*tag).unwrap_err().kind(),
            ErrorKind::Fault(FaultKind::Unsupported)
        );
        assert_eq!(
            KindId::from_name(name).unwrap_err().kind(),
            ErrorKind::Fault(FaultKind::Unsupported)
        );
        assert_eq!(
            KindDescriptor::extension(name, 0x62, false)
                .unwrap_err()
                .kind(),
            ErrorKind::Fault(FaultKind::Unsupported)
        );
        assert_eq!(
            KindDescriptor::extension("test-reserved-tag", *tag, false)
                .unwrap_err()
                .kind(),
            ErrorKind::Fault(FaultKind::Unsupported)
        );
    }

    // Unassigned tags in every non-active partition fail with InvalidEncoding.
    for unassigned in [0x25, 0x3F, 0x50, 0x60, 0xBF, 0xC4, 0xCF, 0xD0, 0xE0, 0xFF] {
        assert_eq!(classify_tag(unassigned), TagClass::Unassigned);
        assert_eq!(
            resolve_constructible_tag(unassigned).unwrap_err().kind(),
            ErrorKind::Fault(FaultKind::InvalidEncoding)
        );
    }
}

#[test]
fn erased_polynomial_mixes_rationals_and_prime_field_and_downcasts_all_five_rings() {
    let mut ctx = make_context(Limits::new());
    assert_eq!(BaseScalarRing::ALL.len(), 5);

    // 1. Rationals: Q[x], x + 1/2
    let qx = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();
    let q_term = parse("x + 1/2", &mut ctx).unwrap();
    let q_poly = qx.expand(&q_term, &mut ctx).unwrap();
    let e_q = ErasedPolynomial::from_rationals(qx.clone(), q_poly.clone(), &mut ctx).unwrap();

    // 2. PrimeField: F_7[x], 2*x + 5
    let f7 = PrimeField::new(7, &mut ctx).unwrap();
    let f7x = PolynomialRing::new(f7, "x", &mut ctx).unwrap();
    let x_f7 = f7x.generator(&mut ctx).unwrap();
    let two_f7 = f7x
        .constant(
            &f7.from_integer(&Integer::from(2_i64), &mut ctx).unwrap(),
            &mut ctx,
        )
        .unwrap();
    let five_f7 = f7x
        .constant(
            &f7.from_integer(&Integer::from(5_i64), &mut ctx).unwrap(),
            &mut ctx,
        )
        .unwrap();
    let p_f7 = f7x
        .add(
            &f7x.multiply(&two_f7, &x_f7, &mut ctx).unwrap(),
            &five_f7,
            &mut ctx,
        )
        .unwrap();
    let e_f7 = ErasedPolynomial::from_prime_field(f7x.clone(), p_f7.clone(), &mut ctx).unwrap();

    // 3. NumberField: Q(a)[x] where a^2 - 2 = 0, poly = a*x + 1
    let nf = make_number_field("x^2 - 2", Some(0), &mut ctx);
    let nfx = PolynomialRing::new(nf.clone(), "x", &mut ctx).unwrap();
    let a_gen = nf.generator(&mut ctx).unwrap();
    let a_const = nfx.constant(&a_gen, &mut ctx).unwrap();
    let x_nf = nfx.generator(&mut ctx).unwrap();
    let one_nf = nfx.one(&mut ctx).unwrap();
    let p_nf = nfx
        .add(
            &nfx.multiply(&a_const, &x_nf, &mut ctx).unwrap(),
            &one_nf,
            &mut ctx,
        )
        .unwrap();
    let e_nf = ErasedPolynomial::from_number_field(nfx.clone(), p_nf.clone(), &mut ctx).unwrap();

    // 4. Integers: Z[x], 3*x - 4
    let zx = PolynomialRing::new(Integers, "x", &mut ctx).unwrap();
    let x_z = zx.generator(&mut ctx).unwrap();
    let three_z = zx.constant(&Integer::from(3_i64), &mut ctx).unwrap();
    let four_z = zx.constant(&Integer::from(4_i64), &mut ctx).unwrap();
    let p_z = zx
        .subtract(
            &zx.multiply(&three_z, &x_z, &mut ctx).unwrap(),
            &four_z,
            &mut ctx,
        )
        .unwrap();
    let e_z = ErasedPolynomial::from_integers(zx.clone(), p_z.clone(), &mut ctx).unwrap();

    // 5. ResidueRing: (Z/12Z)[x], 5*x + 7
    let z12 = ResidueRing::new(&Integer::from(12_i64), &mut ctx).unwrap();
    let z12x = PolynomialRing::new(z12.clone(), "x", &mut ctx).unwrap();
    let x_r = z12x.generator(&mut ctx).unwrap();
    let five_r = z12x
        .constant(
            &z12.from_integer(&Integer::from(5_i64), &mut ctx).unwrap(),
            &mut ctx,
        )
        .unwrap();
    let seven_r = z12x
        .constant(
            &z12.from_integer(&Integer::from(7_i64), &mut ctx).unwrap(),
            &mut ctx,
        )
        .unwrap();
    let p_r = z12x
        .add(
            &z12x.multiply(&five_r, &x_r, &mut ctx).unwrap(),
            &seven_r,
            &mut ctx,
        )
        .unwrap();
    let e_r = ErasedPolynomial::from_residue_ring(z12x.clone(), p_r.clone(), &mut ctx).unwrap();

    // Store Q[x], F_7[x], and all five rings in the same Value container.
    let container: Vec<Value> = vec![
        Value::from_polynomial(e_q.clone(), &mut ctx).unwrap(),
        Value::from_polynomial(e_f7.clone(), &mut ctx).unwrap(),
        Value::from_polynomial(e_nf.clone(), &mut ctx).unwrap(),
        Value::from_polynomial(e_z.clone(), &mut ctx).unwrap(),
        Value::from_polynomial(e_r.clone(), &mut ctx).unwrap(),
    ];

    for val in &container {
        assert_eq!(val.descriptor(), KIND_POLYNOMIAL);
        assert_eq!(val.kind_name(), "polynomial");
        assert_eq!(val.kind_tag(), 0x4E);
    }

    // Recover each concrete typed polynomial accurately.
    let (r_q, p_q_out) = container[0]
        .as_polynomial()
        .unwrap()
        .as_rationals()
        .unwrap();
    assert_eq!(r_q.variable(), "x");
    assert_eq!(p_q_out.degrees(), q_poly.degrees());
    assert_eq!(p_q_out.coefficients(), q_poly.coefficients());
    assert!(
        container[0]
            .as_polynomial()
            .unwrap()
            .as_prime_field()
            .is_none()
    );

    let (r_f7, p_f7_out) = container[1]
        .as_polynomial()
        .unwrap()
        .as_prime_field()
        .unwrap();
    assert_eq!(r_f7.coefficient_ring().modulus(), 7);
    assert_eq!(p_f7_out.degrees(), &[0, 1]);
    assert_eq!(p_f7_out.coefficients()[0].value(), 5);
    assert_eq!(p_f7_out.coefficients()[1].value(), 2);
    assert!(
        container[1]
            .as_polynomial()
            .unwrap()
            .as_rationals()
            .is_none()
    );

    let (r_nf, p_nf_out) = container[2]
        .as_polynomial()
        .unwrap()
        .as_number_field()
        .unwrap();
    assert_eq!(r_nf.coefficient_ring().degree(), 2);
    assert_eq!(p_nf_out.degrees(), &[0, 1]);
    assert!(
        container[2]
            .as_polynomial()
            .unwrap()
            .as_integers()
            .is_none()
    );

    let (r_z, p_z_out) = container[3].as_polynomial().unwrap().as_integers().unwrap();
    assert_eq!(r_z.variable(), "x");
    assert_eq!(
        p_z_out.coefficients(),
        &[Integer::from(-4_i64), Integer::from(3_i64)]
    );
    assert!(
        container[3]
            .as_polynomial()
            .unwrap()
            .as_residue_ring()
            .is_none()
    );

    let (r_r, p_r_out) = container[4]
        .as_polynomial()
        .unwrap()
        .as_residue_ring()
        .unwrap();
    assert_eq!(r_r.coefficient_ring().modulus(), &Integer::from(12_i64));
    assert_eq!(
        p_r_out.coefficients(),
        &[Integer::from(7_i64), Integer::from(5_i64)]
    );
    assert!(
        container[4]
            .as_polynomial()
            .unwrap()
            .as_number_field()
            .is_none()
    );

    // Owned downcasts recover each ring and reject wrong rings.
    assert!(e_q.clone().into_rationals().is_some());
    assert!(e_q.clone().into_prime_field().is_none());
    assert!(e_f7.clone().into_prime_field().is_some());
    assert!(e_nf.clone().into_number_field().is_some());
    assert!(e_z.clone().into_integers().is_some());
    assert!(e_r.clone().into_residue_ring().is_some());

    // Same-ring arithmetic works across all five rings: p + (-p) == 0.
    for poly in [&e_q, &e_f7, &e_nf, &e_z, &e_r] {
        let neg = poly.negate(&mut ctx).unwrap();
        let sum = poly.add(&neg, &mut ctx).unwrap();
        assert!(sum.is_zero(), "ring {:?}", poly.base_ring());
        let diff = poly.subtract(poly, &mut ctx).unwrap();
        assert!(diff.is_zero(), "ring {:?}", poly.base_ring());
        let sq = poly.multiply(poly, &mut ctx).unwrap();
        assert_eq!(sq.degree(), Some(2), "ring {:?}", poly.base_ring());
        assert!(poly.equals(poly, &mut ctx).unwrap());
    }

    // Direct Value::equal and Value::stored_eq wrapper assertions on
    // Value::from_polynomial values (equal, distinct same-ring, and
    // cross-ring mismatched pairs).
    let v_q_dup = Value::from_polynomial(e_q.clone(), &mut ctx).unwrap();
    let v_q_neg = Value::from_polynomial(e_q.negate(&mut ctx).unwrap(), &mut ctx).unwrap();
    assert_eq!(container[0].equal(&v_q_dup, &mut ctx).unwrap(), Truth::True);
    assert!(container[0].stored_eq(&v_q_dup, &mut ctx).unwrap());
    assert_eq!(
        container[0].equal(&v_q_neg, &mut ctx).unwrap(),
        Truth::False
    );
    assert!(!container[0].stored_eq(&v_q_neg, &mut ctx).unwrap());
    // Cross-ring comparison Q[x] vs F_7[x] (and every pair of distinct rings)
    // yields Truth::False / false through the Value wrapper.
    for (i, left) in container.iter().enumerate() {
        assert_eq!(left.equal(left, &mut ctx).unwrap(), Truth::True);
        assert!(left.stored_eq(left, &mut ctx).unwrap());
        for (j, right) in container.iter().enumerate() {
            if i != j {
                assert_eq!(left.equal(right, &mut ctx).unwrap(), Truth::False);
                assert!(!left.stored_eq(right, &mut ctx).unwrap());
            }
        }
    }
}

#[test]
fn erased_polynomial_mismatched_ring_or_parent_returns_variable_mismatch() {
    let mut ctx = make_context(Limits::new());

    let qx = PolynomialRing::new(Rationals, "x", &mut ctx).unwrap();
    let qy = PolynomialRing::new(Rationals, "y", &mut ctx).unwrap();
    let f5 = PrimeField::new(5, &mut ctx).unwrap();
    let f7 = PrimeField::new(7, &mut ctx).unwrap();
    let f5x = PolynomialRing::new(f5, "x", &mut ctx).unwrap();
    let f7x = PolynomialRing::new(f7, "x", &mut ctx).unwrap();
    let z7 = ResidueRing::new(&Integer::from(7_i64), &mut ctx).unwrap();
    let z12 = ResidueRing::new(&Integer::from(12_i64), &mut ctx).unwrap();
    let z7x = PolynomialRing::new(z7, "x", &mut ctx).unwrap();
    let z12x = PolynomialRing::new(z12, "x", &mut ctx).unwrap();
    let nf2_e0 = make_number_field("x^2 - 2", Some(0), &mut ctx);
    let nf2_e1 = make_number_field("x^2 - 2", Some(1), &mut ctx);
    let nf3_e0 = make_number_field("x^2 - 3", Some(0), &mut ctx);
    let nf2_e0x = PolynomialRing::new(nf2_e0, "x", &mut ctx).unwrap();
    let nf2_e1x = PolynomialRing::new(nf2_e1, "x", &mut ctx).unwrap();
    let nf3_e0x = PolynomialRing::new(nf3_e0, "x", &mut ctx).unwrap();
    let zx = PolynomialRing::new(Integers, "x", &mut ctx).unwrap();

    let p_qx = ErasedPolynomial::Rationals(qx.clone(), qx.generator(&mut ctx).unwrap());
    let p_qy = ErasedPolynomial::Rationals(qy.clone(), qy.generator(&mut ctx).unwrap());
    let p_f5x = ErasedPolynomial::PrimeField(f5x.clone(), f5x.generator(&mut ctx).unwrap());
    let p_f7x = ErasedPolynomial::PrimeField(f7x.clone(), f7x.generator(&mut ctx).unwrap());
    let p_z7x = ErasedPolynomial::ResidueRing(z7x.clone(), z7x.generator(&mut ctx).unwrap());
    let p_z12x = ErasedPolynomial::ResidueRing(z12x.clone(), z12x.generator(&mut ctx).unwrap());
    let p_nf2_e0 =
        ErasedPolynomial::NumberField(nf2_e0x.clone(), nf2_e0x.generator(&mut ctx).unwrap());
    let p_nf2_e1 =
        ErasedPolynomial::NumberField(nf2_e1x.clone(), nf2_e1x.generator(&mut ctx).unwrap());
    let p_nf3_e0 =
        ErasedPolynomial::NumberField(nf3_e0x.clone(), nf3_e0x.generator(&mut ctx).unwrap());
    let p_zx = ErasedPolynomial::Integers(zx.clone(), zx.generator(&mut ctx).unwrap());

    let mismatched_pairs = [
        (&p_qx, &p_f7x, "Q[x] vs F_7[x]"),
        (&p_qx, &p_qy, "Q[x] vs Q[y]"),
        (&p_f5x, &p_f7x, "F_5[x] vs F_7[x]"),
        (&p_f7x, &p_z7x, "F_7[x] vs (Z/7Z)[x]"),
        (&p_z7x, &p_z12x, "(Z/7Z)[x] vs (Z/12Z)[x]"),
        (&p_zx, &p_z12x, "Z[x] vs (Z/12Z)[x]"),
        (&p_nf2_e0, &p_nf2_e1, "Q(sqrt(2),0)[x] vs Q(sqrt(2),1)[x]"),
        (&p_nf2_e0, &p_nf3_e0, "Q(sqrt(2))[x] vs Q(sqrt(3))[x]"),
        (&p_qx, &p_nf2_e0, "Q[x] vs Q(sqrt(2))[x]"),
    ];

    for (left, right, label) in mismatched_pairs {
        assert!(!left.same_parent(right, &mut ctx).unwrap(), "{label}");
        assert!(!left.equals(right, &mut ctx).unwrap(), "{label}");
        assert_eq!(
            left.check_same_parent(right, &mut ctx).unwrap_err().kind(),
            ErrorKind::Fault(FaultKind::VariableMismatch),
            "check_same_parent: {label}"
        );
        assert_eq!(
            left.add(right, &mut ctx).unwrap_err().kind(),
            ErrorKind::Fault(FaultKind::VariableMismatch),
            "add: {label}"
        );
        assert_eq!(
            left.subtract(right, &mut ctx).unwrap_err().kind(),
            ErrorKind::Fault(FaultKind::VariableMismatch),
            "subtract: {label}"
        );
        assert_eq!(
            left.multiply(right, &mut ctx).unwrap_err().kind(),
            ErrorKind::Fault(FaultKind::VariableMismatch),
            "multiply: {label}"
        );
    }
}

#[test]
fn erased_polynomial_storage_charges_variable_length_for_zero_and_constant_while_bare_ring_stays_unchanged()
 {
    let mut ctx = make_context(Limits::new());

    for var in ["x", "alpha_var"] {
        let len = var.len() as u64;
        let qx = PolynomialRing::new(Rationals, var, &mut ctx).unwrap();
        let zero = qx.zero(&mut ctx).unwrap();
        let three = qx.constant(&Rational::from(3_i64), &mut ctx).unwrap();
        let var_poly = qx.generator(&mut ctx).unwrap();

        // Bare 0.2 PolynomialRing::storage stays untouched at (1, 4) for zero.
        assert_eq!(qx.storage(&zero), Storage::new(1, 4));

        // ErasedPolynomial charges variable name length `l` for BOTH zero and constant.
        let e_zero = ErasedPolynomial::from_rationals(qx.clone(), zero.clone(), &mut ctx).unwrap();
        let e_three =
            ErasedPolynomial::from_rationals(qx.clone(), three.clone(), &mut ctx).unwrap();
        let e_var =
            ErasedPolynomial::from_rationals(qx.clone(), var_poly.clone(), &mut ctx).unwrap();

        assert_eq!(e_zero.storage(), Storage::new(1, 4 + len));
        assert_eq!(e_three.storage(), qx.storage(&three));
        assert_eq!(e_three.storage(), Storage::new(1, 6 + len));
        assert_eq!(e_var.storage(), qx.storage(&var_poly));

        // Value caches the exact same ErasedPolynomial storage in O(1).
        let v_zero = Value::from_polynomial(e_zero, &mut ctx).unwrap();
        assert_eq!(v_zero.storage(), Storage::new(1, 4 + len));

        // Integers zero polynomial: (1, 4 + l).
        let zx = PolynomialRing::new(Integers, var, &mut ctx).unwrap();
        let z_zero = zx.zero(&mut ctx).unwrap();
        assert_eq!(zx.storage(&z_zero), Storage::new(1, 4));
        assert_eq!(
            ErasedPolynomial::Integers(zx, z_zero).storage(),
            Storage::new(1, 4 + len)
        );

        // PrimeField(7) zero polynomial: (1, 4 + l) + (1, |7| + 4) = (2, 11 + l).
        let f7 = PrimeField::new(7, &mut ctx).unwrap();
        let f7x = PolynomialRing::new(f7, var, &mut ctx).unwrap();
        let f7_zero = f7x.zero(&mut ctx).unwrap();
        assert_eq!(
            ErasedPolynomial::PrimeField(f7x, f7_zero).storage(),
            Storage::new(2, 11 + len)
        );

        // ResidueRing(12) zero polynomial: (1, 4 + l) + (1, |12| + 4) = (2, 12 + l).
        let z12 = ResidueRing::new(&Integer::from(12_i64), &mut ctx).unwrap();
        let z12x = PolynomialRing::new(z12, var, &mut ctx).unwrap();
        let z12_zero = z12x.zero(&mut ctx).unwrap();
        assert_eq!(
            ErasedPolynomial::ResidueRing(z12x, z12_zero).storage(),
            Storage::new(2, 12 + len)
        );

        // NumberField zero polynomial: (1, 4 + l) + nf.storage().
        let nf = make_number_field("x^2 - 2", Some(0), &mut ctx);
        let nf_storage = nf.storage();
        let nfx = PolynomialRing::new(nf, var, &mut ctx).unwrap();
        let nf_zero = nfx.zero(&mut ctx).unwrap();
        assert_eq!(
            ErasedPolynomial::NumberField(nfx, nf_zero).storage(),
            Storage::new(1, 4 + len).saturating_add(nf_storage)
        );
    }
}

#[test]
fn unified_truth_equality_negative_and_full_table() {
    let mut ctx = make_context(Limits::new());

    // Carried-in negative assertion: equal(Truth::True, Truth::True) is Truth::True, NOT Unknown.
    assert_eq!(truth_equal(Truth::True, Truth::True), Truth::True);
    assert_ne!(truth_equal(Truth::True, Truth::True), Truth::Unknown);

    let v_true = Value::from_truth(Truth::True, &mut ctx).unwrap();
    let v_bool_true = Value::from_truth(truth_from_bool(true), &mut ctx).unwrap();
    let v_false = Value::from_truth(Truth::False, &mut ctx).unwrap();
    let v_unknown = Value::from_truth(Truth::Unknown, &mut ctx).unwrap();

    assert_eq!(v_true.descriptor(), KIND_TRUTH);
    assert_eq!(v_true.storage(), TRUTH_STORAGE);
    assert_eq!(v_true.as_truth(), Some(Truth::True));
    assert_eq!(v_false.as_truth(), Some(Truth::False));
    assert_eq!(v_unknown.as_truth(), Some(Truth::Unknown));

    let eq_true_true = v_true.equal(&v_bool_true, &mut ctx).unwrap();
    assert_eq!(eq_true_true, Truth::True);
    assert_ne!(eq_true_true, Truth::Unknown);

    // Full 3x3 table for three-valued `truth_equal` and `Value::equal`,
    // and two-valued `truth_stored_eq` and `Value::stored_eq`.
    let cases = [
        (Truth::True, &v_true),
        (Truth::False, &v_false),
        (Truth::Unknown, &v_unknown),
    ];
    for (lt, lv) in cases {
        for (rt, rv) in cases {
            let expected_three = match (lt, rt) {
                (Truth::True, Truth::True) | (Truth::False, Truth::False) => Truth::True,
                (Truth::True, Truth::False) | (Truth::False, Truth::True) => Truth::False,
                _ => Truth::Unknown,
            };
            let expected_stored = lt == rt;
            assert_eq!(truth_equal(lt, rt), expected_three, "{lt:?} vs {rt:?}");
            assert_eq!(
                lv.equal(rv, &mut ctx).unwrap(),
                expected_three,
                "{lt:?} vs {rt:?}"
            );
            assert_eq!(truth_stored_eq(lt, rt), expected_stored, "{lt:?} vs {rt:?}");
            assert_eq!(
                lv.stored_eq(rv, &mut ctx).unwrap(),
                expected_stored,
                "{lt:?} vs {rt:?}"
            );
        }
    }

    // Stored equality treats Unknown == Unknown as true, matching Rust `==`.
    assert!(truth_stored_eq(Truth::Unknown, Truth::Unknown));
    assert!(v_unknown.stored_eq(&v_unknown, &mut ctx).unwrap());
    assert_eq!(
        v_unknown.equal(&v_unknown, &mut ctx).unwrap(),
        Truth::Unknown
    );

    // Boolean embedding round-trip.
    assert_eq!(truth_to_bool(truth_from_bool(true)), Some(true));
    assert_eq!(truth_to_bool(truth_from_bool(false)), Some(false));
    assert_eq!(truth_to_bool(Truth::Unknown), None);

    // Different kinds never compare equal (no implicit conversion).
    let one = Value::from_term(
        Term::number(Rational::from(1_i64), &mut ctx).unwrap(),
        &mut ctx,
    )
    .unwrap();
    assert_eq!(one.descriptor(), KIND_TERM);
    assert_eq!(v_true.equal(&one, &mut ctx).unwrap(), Truth::False);
    assert!(!v_true.stored_eq(&one, &mut ctx).unwrap());
}

/// The term of the expression `source`.
pub(super) fn term_of(source: &str) -> Term {
    let ctx = &mut make_context(Limits::new());
    parse(source, ctx).unwrap()
}

/// The value of the kind `name` with the payload `payload`.
pub(super) fn atom_of<P: AtomPayload>(name: &str, payload: P) -> Value {
    let kind = find_kind(name).unwrap();
    Value::from_atom(kind, payload, &mut make_context(Limits::new())).unwrap()
}

/// The condition `name != 0`.
fn nonzero(name: &str) -> Term {
    let ctx = &mut make_context(Limits::new());
    Term::comparison(Relation::Ne, &term_of(name), &term_of("0"), ctx).unwrap()
}

/// The scope that assumes `property` of every one of `names`.
fn scope_of(names: &[&str], property: Property) -> Assumptions {
    let ctx = &mut make_context(Limits::new());
    names.iter().fold(Assumptions::new(), |scope, name| {
        scope.with(name, property, true, ctx).unwrap()
    })
}

// The formulas are those of the contracts of the algebra, of the assumptions
// and of the shared results, summed by hand: a symbol costs its name, the
// number 0 four bytes, a relation one node with the bytes of its operator, and
// a scope one node and eight bytes with one node and the name and a byte per
// entry.
#[test]
fn results_made_of_terms_cost_the_sum_of_their_parts() {
    let sum = |parts: &[Storage]| {
        parts.iter().fold(Storage::ZERO, |sum, part| {
            Storage::new(sum.nodes + part.nodes, sum.bytes + part.bytes)
        })
    };
    let (left, right, gcd) = (term_of("x^2 - 1/2"), term_of("3"), term_of("x + 1"));
    let divrem = DivremAnswer::from_parts(left.clone(), right.clone());
    assert_eq!(divrem.storage(), sum(&[left.storage(), right.storage()]));
    let symbols = DivremAnswer::from_parts(term_of("alpha"), term_of("alpha"));
    assert_eq!(symbols.storage(), Storage::new(2, 10));

    let gcdex = GcdexAnswer::from_parts(left.clone(), right.clone(), gcd.clone());
    let parts = [left.storage(), right.storage(), gcd.storage()];
    assert_eq!(gcdex.storage(), sum(&parts));
    let symbols = GcdexAnswer::from_parts(term_of("x"), term_of("x"), term_of("x"));
    assert_eq!(symbols.storage(), Storage::new(3, 3));

    let scope = scope_of(&["alpha", "x"], Property::Real);
    let entries = Storage::new(3, 8 + (5 + 1) + (1 + 1));
    let query = |condition, scope| {
        QueryAnswer::new(Truth::True, Evidence::Proved, condition, scope).unwrap()
    };
    let own = Storage::new(1, 1);
    assert_eq!(
        query(None, Assumptions::new()).storage(),
        Storage::new(2, 9)
    );
    assert_eq!(query(None, scope.clone()).storage(), sum(&[own, entries]));
    let condition = nonzero("x");
    let parts = [own, entries, condition.storage()];
    assert_eq!(query(Some(condition), scope).storage(), sum(&parts));

    for evidence in [
        Evidence::Proved,
        Evidence::Refuted,
        Evidence::NumericEvidence,
        Evidence::Unknown,
    ] {
        assert_eq!(evidence.storage(), own);
        assert_eq!(atom_of("evidence", evidence).storage(), own);
    }
}

// A minimal polynomial with an index decides a number, and an evidence is what
// it is, so two different ones are not equal. A result that holds terms is
// equal when its parts are; different parts decide nothing, as for terms.
#[test]
fn algebraic_numbers_and_results_are_equal_by_their_stored_forms() {
    let ctx = &mut make_context(Limits::new());
    let ring = PolynomialRing::new(Rationals, "x", ctx).unwrap();
    let square = ring.power(&ring.generator(ctx).unwrap(), 2, ctx).unwrap();
    let two = ring.constant(&Rational::from(2_i64), ctx).unwrap();
    let polynomial = ring.subtract(&square, &two, ctx).unwrap();
    let mut real = |index| RealAlgebraic::from_root(&polynomial, index, ctx).unwrap();
    let reals = [real(0), real(0), real(1)];
    let mut complex = |index| ComplexAlgebraic::from_root(&polynomial, index, ctx).unwrap();
    let complexes = [complex(0), complex(0), complex(1)];

    let mut function =
        |source: &str| FunctionValue::from_term(&term_of(source), Assumptions::new(), ctx).unwrap();
    let functions = [function("log(x)"), function("log(x)"), function("log(y)")];
    let mut series = |order| functions[0].series("x", &term_of("1"), order, ctx).unwrap();
    let expansions = [series(2), series(2), series(3)];
    let divrem = |left: &str| DivremAnswer::from_parts(term_of(left), term_of("1"));
    let gcdex = |gcd: &str| GcdexAnswer::from_parts(term_of("0"), term_of("1"), term_of(gcd));
    let query = |condition, property| {
        let scope = scope_of(&["x"], property);
        QueryAnswer::new(Truth::True, Evidence::Proved, condition, scope).unwrap()
    };

    let [first, copy, other] = reals.map(|number| atom_of("real-algebraic", number));
    check_equality(&first, &copy, &other, Truth::False);
    let [first, copy, other] = complexes.map(|number| atom_of("complex-algebraic", number));
    check_equality(&first, &copy, &other, Truth::False);
    let [first, copy, other] = [Evidence::Proved, Evidence::Proved, Evidence::Unknown]
        .map(|evidence| atom_of("evidence", evidence));
    check_equality(&first, &copy, &other, Truth::False);
    let [first, copy, other] = functions.map(|function| atom_of("function-value", function));
    check_equality(&first, &copy, &other, Truth::Unknown);
    let [first, copy, other] = expansions.map(|expansion| atom_of("series", expansion));
    check_equality(&first, &copy, &other, Truth::Unknown);
    let [first, copy, other] = ["x", "x", "x^2"].map(|left| atom_of("divrem", divrem(left)));
    check_equality(&first, &copy, &other, Truth::Unknown);
    let [first, copy, other] = ["x", "x", "x^2"].map(|gcd| atom_of("gcdex", gcdex(gcd)));
    check_equality(&first, &copy, &other, Truth::Unknown);

    let real = Property::Real;
    let [first, copy, other] = ["x", "x", "y"].map(|name| query(Some(nonzero(name)), real));
    let answer = |answer| atom_of("query", answer);
    check_equality(
        &answer(first.clone()),
        &answer(copy),
        &answer(other),
        Truth::Unknown,
    );
    for other in [
        query(None, real),
        query(Some(nonzero("x")), Property::Integer),
    ] {
        check_equality(
            &answer(first.clone()),
            &answer(first.clone()),
            &answer(other),
            Truth::Unknown,
        );
    }
}

// The texts are those of the display sections of the contracts of the
// components, the same as the text field of an answer line. Each one is written
// within its exact length, refused with one byte less, and the same as an
// element of a list.
#[test]
fn algebraic_numbers_and_results_display_as_in_their_answers() {
    let ctx = &mut make_context(Limits::new());
    let ring = PolynomialRing::new(Rationals, "x", ctx).unwrap();
    let square = ring.power(&ring.generator(ctx).unwrap(), 2, ctx).unwrap();
    let one = ring.one(ctx).unwrap();
    let two = ring.add(&one, &one, ctx).unwrap();
    let real = ring.subtract(&square, &two, ctx).unwrap();
    let real = RealAlgebraic::from_root(&real, 1, ctx).unwrap();
    let imaginary = ring.add(&square, &one, ctx).unwrap();
    let imaginary = ComplexAlgebraic::from_root(&imaginary, 1, ctx).unwrap();
    let on_the_line = ComplexAlgebraic::from_real(&real, ctx).unwrap();
    let half = Rational::new(Integer::from(1_i64), Integer::from(2_i64), ctx).unwrap();
    let half = RealAlgebraic::from_rational(&half, ctx).unwrap();
    let function = FunctionValue::from_term(&term_of("log(x)"), Assumptions::new(), ctx).unwrap();
    let series = function.series("x", &term_of("1"), 2, ctx).unwrap();
    let divrem = DivremAnswer::from_parts(term_of("x + 1"), term_of("-2"));
    let gcdex = GcdexAnswer::from_parts(term_of("0"), term_of("1"), term_of("x"));
    let scope = scope_of(&["x"], Property::Real);
    let query = QueryAnswer::new(
        Truth::Unknown,
        Evidence::NumericEvidence,
        Some(nonzero("x")),
        scope,
    );

    for (value, text) in [
        (atom_of("real-algebraic", real), "root(-2 + x^2, 1)"),
        (atom_of("real-algebraic", half), "1/2"),
        (atom_of("complex-algebraic", imaginary), "croot(1 + x^2, 1)"),
        (
            atom_of("complex-algebraic", on_the_line),
            "root(-2 + x^2, 1)",
        ),
        (atom_of("evidence", Evidence::Proved), "proved"),
        (atom_of("evidence", Evidence::Refuted), "refuted"),
        (
            atom_of("evidence", Evidence::NumericEvidence),
            "numeric-evidence",
        ),
        (atom_of("evidence", Evidence::Unknown), "unknown"),
        (atom_of("function-value", function), "log(x)"),
        (
            atom_of("series", series),
            "series(x, center: 1, order: 2; coefficients: [1: 1]; O((x-(1))^2))",
        ),
        (atom_of("divrem", divrem), "quotient: 1 + x; remainder: -2"),
        (atom_of("gcdex", gcdex), "left: 0; right: 1; gcd: x"),
        (
            atom_of("query", query.unwrap()),
            "unknown; evidence: numeric-evidence",
        ),
    ] {
        let length = text.len() as u64;
        let mut exact = make_context(Limits::new().with_max_output_bytes(length));
        assert_eq!(value.display(&mut exact).unwrap(), text);
        assert_eq!(exact.output_used(), length);

        let mut tight = make_context(Limits::new().with_max_output_bytes(length - 1));
        let error = value.display(&mut tight).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::ResourceLimit);
        assert_eq!(
            error.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::OutputBytes)
        );

        let list = List::from_values(&[value], ctx).unwrap();
        let list = Value::from_list(list, ctx).unwrap();
        assert_eq!(list.display(ctx).unwrap(), format!("list({text})"));
    }
}

/// Checks that `copy` is equal to `first` and that `other`, of the same kind,
/// is another stored form, for which the equality of values is `different`.
pub(super) fn check_equality(first: &Value, copy: &Value, other: &Value, different: Truth) {
    let ctx = &mut make_context(Limits::new());
    let work = ctx.work_used();
    assert!(first.stored_eq(copy, ctx).unwrap());
    assert_eq!(first.equal(copy, ctx).unwrap(), Truth::True);
    assert!(!first.stored_eq(other, ctx).unwrap());
    assert_eq!(first.equal(other, ctx).unwrap(), different);
    assert_eq!(other.equal(first, ctx).unwrap(), different);
    assert!(ctx.work_used() > work, "a comparison is charged");
}

#[test]
fn value_caches_storage_and_charges_deterministically_without_ptr_eq() {
    let mut ctx = make_context(Limits::new());
    let term_a = parse("x^2 + 2*x + 1", &mut ctx).unwrap();
    let term_b = parse("1 + 2*x + x^2", &mut ctx).unwrap();
    let expected_storage = term_a.storage();

    let v_a = Value::from_term(term_a, &mut ctx).unwrap();
    let v_b = Value::from_term(term_b, &mut ctx).unwrap();
    let v_a_clone = v_a.clone_checked(&mut ctx).unwrap();
    assert_eq!(v_a.storage(), expected_storage);
    assert_eq!(v_a_clone.storage(), expected_storage);

    // Comparing cloned handles and independently constructed equal values
    // must charge the exact same work units (zero Rc::ptr_eq shortcut).
    let mut c1 = make_context(Limits::new());
    let mut c2 = make_context(Limits::new());
    assert_eq!(v_a.equal(&v_a_clone, &mut c1).unwrap(), Truth::True);
    assert_eq!(v_a.equal(&v_b, &mut c2).unwrap(), Truth::True);
    assert_eq!(c1.work_used(), c2.work_used());

    // Storage limit checks reject construction when limits are one below cost.
    let mut tight =
        make_context(Limits::new().with_max_nodes(expected_storage.nodes.saturating_sub(1)));
    let err = Value::from_term(v_a.as_term().unwrap().clone(), &mut tight).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        err.exceeded().unwrap().id().name(),
        LimitField::Nodes.name()
    );
}

/// Test-only nested payload with an explicit-stack destructor, clone, and
/// comparison, plus atomic counters recording every `atom_storage()` hook
/// invocation and depth traversal step.
#[derive(Debug)]
struct CountedDepthNode {
    tag: u64,
    child: Option<Box<CountedDepthNode>>,
}

impl Drop for CountedDepthNode {
    fn drop(&mut self) {
        let mut cursor = self.child.take();
        while let Some(mut node) = cursor {
            cursor = node.child.take();
        }
    }
}

#[derive(Debug)]
struct CountedDepthPayload {
    root: CountedDepthNode,
    storage_calls: Arc<AtomicUsize>,
    storage_steps: Arc<AtomicUsize>,
}

impl CountedDepthPayload {
    fn build(
        depth: usize,
        storage_calls: Arc<AtomicUsize>,
        storage_steps: Arc<AtomicUsize>,
    ) -> Self {
        let mut node = CountedDepthNode {
            tag: 0,
            child: None,
        };
        for level in 1..=depth {
            node = CountedDepthNode {
                tag: level as u64,
                child: Some(Box::new(node)),
            };
        }
        Self {
            root: node,
            storage_calls,
            storage_steps,
        }
    }

    fn clone_node(root: &CountedDepthNode) -> CountedDepthNode {
        let mut tags = Vec::new();
        let mut cursor = Some(root);
        while let Some(node) = cursor {
            tags.push(node.tag);
            cursor = node.child.as_deref();
        }
        let mut built: Option<Box<CountedDepthNode>> = None;
        while let Some(tag) = tags.pop() {
            built = Some(Box::new(CountedDepthNode { tag, child: built }));
        }
        *built.expect("non-empty depth chain")
    }
}

impl Clone for CountedDepthPayload {
    fn clone(&self) -> Self {
        Self {
            root: Self::clone_node(&self.root),
            storage_calls: Arc::clone(&self.storage_calls),
            storage_steps: Arc::clone(&self.storage_steps),
        }
    }
}

impl AtomPayload for CountedDepthPayload {
    fn write_display(&self, out: &mut String, context: &mut Context) -> crate::Result<()> {
        push_charged(out, "depth-chain", context)
    }

    fn atom_storage(&self) -> Storage {
        self.storage_calls.fetch_add(1, Ordering::SeqCst);
        let mut nodes = 0_u64;
        let mut cursor = Some(&self.root);
        while let Some(node) = cursor {
            self.storage_steps.fetch_add(1, Ordering::SeqCst);
            nodes += 1;
            cursor = node.child.as_deref();
        }
        Storage::new(nodes, nodes.saturating_mul(8))
    }

    fn clone_box(&self) -> Box<dyn AtomPayload> {
        Box::new(self.clone())
    }

    fn stored_eq(&self, other: &dyn AtomPayload, context: &mut Context) -> crate::Result<bool> {
        let Some(rhs) = other.as_any().downcast_ref::<Self>() else {
            return Ok(false);
        };
        let mut left = Some(&self.root);
        let mut right = Some(&rhs.root);
        while let (Some(l), Some(r)) = (left, right) {
            context.charge(1)?;
            if l.tag != r.tag {
                return Ok(false);
            }
            left = l.child.as_deref();
            right = r.child.as_deref();
        }
        Ok(left.is_none() && right.is_none())
    }

    fn value_equal(&self, other: &dyn AtomPayload, context: &mut Context) -> crate::Result<Truth> {
        Ok(truth_from_bool(self.stored_eq(other, context)?))
    }

    fn as_any(&self) -> &dyn Any {
        self
    }
}

#[test]
fn cached_storage_cost_is_o1_and_independent_of_value_depth() {
    let custom = KindDescriptor::extension("test-depth-chain", 0x65, false).unwrap();
    let repeats = 50_usize;
    let mut call_counts_during_admission = Vec::new();
    let mut call_counts_during_ops = Vec::new();
    let mut clone_work_per_depth = Vec::new();

    for depth in [4_usize, 64_usize, 256_usize] {
        let calls = Arc::new(AtomicUsize::new(0));
        let steps = Arc::new(AtomicUsize::new(0));
        let payload = CountedDepthPayload::build(depth, Arc::clone(&calls), Arc::clone(&steps));
        let mut ctx = make_context(Limits::new().with_max_work(1_000_000));

        // Construction invokes `atom_storage()` exactly once and caches the result.
        let value = Value::from_atom(custom, payload, &mut ctx).unwrap();
        let expected_nodes = (depth + 1) as u64;
        assert_eq!(
            value.storage(),
            Storage::new(expected_nodes, expected_nodes * 8)
        );
        assert_eq!(calls.load(Ordering::SeqCst), 1, "depth={depth}");
        assert_eq!(steps.load(Ordering::SeqCst), depth + 1, "depth={depth}");
        call_counts_during_admission.push(calls.load(Ordering::SeqCst));

        // Reset counters and perform k clones, bindings, storage queries, and comparisons.
        calls.store(0, Ordering::SeqCst);
        steps.store(0, Ordering::SeqCst);
        let mut bindings: Vec<(String, Value)> = Vec::with_capacity(repeats);
        let mut clone_ctx = make_context(Limits::new().with_max_work(1_000_000));
        for idx in 0..repeats {
            let cloned = value.clone_checked(&mut clone_ctx).unwrap();
            assert_eq!(
                cloned.storage(),
                Storage::new(expected_nodes, expected_nodes * 8)
            );
            let name = format!("v_{idx}");
            bindings.push((name, cloned));
            let bound = &bindings[idx].1;
            assert_eq!(bound.storage(), value.storage());
            assert_eq!(value.equal(bound, &mut ctx).unwrap(), Truth::True);
            assert!(value.stored_eq(bound, &mut ctx).unwrap());
        }

        // Neither `storage()`, `clone_checked()`, binding, nor equality ever
        // re-invokes `atom_storage()`, strictly independent of depth `d`.
        assert_eq!(calls.load(Ordering::SeqCst), 0, "depth={depth}");
        assert_eq!(steps.load(Ordering::SeqCst), 0, "depth={depth}");
        call_counts_during_ops.push(calls.load(Ordering::SeqCst));
        clone_work_per_depth.push(clone_ctx.work_used());
    }

    assert_eq!(call_counts_during_admission, [1, 1, 1]);
    assert_eq!(call_counts_during_ops, [0, 0, 0]);
    // Cloning work is strictly O(1) per clone, identical across d = 4, 64, 256.
    assert_eq!(
        clone_work_per_depth,
        [repeats as u64, repeats as u64, repeats as u64]
    );
}

#[test]
fn binary64_value_bit_pattern_equality_distinguishes_signed_zeros() {
    let mut ctx = make_context(Limits::new());
    let pos_zero = Binary64Value::from_bits(0x0000_0000_0000_0000, &mut ctx).unwrap();
    let neg_zero = Binary64Value::from_bits(0x8000_0000_0000_0000, &mut ctx).unwrap();
    let pos_zero_from_scalar =
        Binary64Value::from_scalar(Binary64::from_bits(0x0000_0000_0000_0000), &mut ctx).unwrap();
    let one_half = Binary64Value::from_bits(0x3ff8_0000_0000_0000, &mut ctx).unwrap();

    assert_eq!(pos_zero.to_bits(), 0x0000_0000_0000_0000);
    assert_eq!(neg_zero.to_bits(), 0x8000_0000_0000_0000);
    assert_eq!(pos_zero.to_scalar().to_bits(), 0x0000_0000_0000_0000);
    assert_eq!(pos_zero.storage(), BINARY64_STORAGE);
    assert_eq!(BINARY64_STORAGE, Storage::new(1, 8));

    // Bit-pattern equality distinguishes +0.0 and -0.0.
    assert_eq!(pos_zero, pos_zero_from_scalar);
    assert_ne!(pos_zero, neg_zero);
    assert!(pos_zero.equals(&pos_zero_from_scalar, &mut ctx).unwrap());
    assert!(!pos_zero.equals(&neg_zero, &mut ctx).unwrap());
    assert!(!neg_zero.equals(&pos_zero, &mut ctx).unwrap());
    assert!(neg_zero.equals(&neg_zero, &mut ctx).unwrap());
    assert!(!pos_zero.equals(&one_half, &mut ctx).unwrap());

    // Wrapped in Value: descriptor, storage, downcasts, and charged equality.
    let v_pos = Value::from_binary64(pos_zero, &mut ctx).unwrap();
    let v_neg = Value::from_binary64(neg_zero, &mut ctx).unwrap();
    let v_pos_2 = Value::from_binary64(pos_zero_from_scalar, &mut ctx).unwrap();
    let v_truth = Value::from_truth(Truth::False, &mut ctx).unwrap();

    assert_eq!(v_pos.descriptor(), KIND_BINARY64);
    assert_eq!(v_pos.kind_name(), "binary64");
    assert_eq!(v_pos.kind_tag(), 0x4C);
    assert_eq!(v_pos.storage(), BINARY64_STORAGE);
    assert_eq!(v_pos.as_binary64(), Some(pos_zero));
    assert_eq!(v_neg.as_binary64(), Some(neg_zero));
    assert!(v_pos.as_truth().is_none());
    assert!(v_pos.as_term().is_none());
    assert!(v_pos.as_polynomial().is_none());

    assert_eq!(v_pos.equal(&v_pos_2, &mut ctx).unwrap(), Truth::True);
    assert!(v_pos.stored_eq(&v_pos_2, &mut ctx).unwrap());
    assert_eq!(v_pos.equal(&v_neg, &mut ctx).unwrap(), Truth::False);
    assert!(!v_pos.stored_eq(&v_neg, &mut ctx).unwrap());
    assert_eq!(v_pos.equal(&v_truth, &mut ctx).unwrap(), Truth::False);
    assert!(!v_pos.stored_eq(&v_truth, &mut ctx).unwrap());
}

#[test]
fn binary64_value_rejects_nan_positive_infinity_and_negative_infinity() {
    let mut ctx = make_context(Limits::new());

    // Positive infinity (+inf)
    let pos_inf = 0x7FF0_0000_0000_0000_u64;
    assert!(!is_finite_bits(pos_inf));
    assert_eq!(
        Binary64Value::from_bits(pos_inf, &mut ctx)
            .unwrap_err()
            .kind(),
        ErrorKind::Fault(FaultKind::InvalidEncoding)
    );
    assert_eq!(
        Binary64Value::from_scalar(Binary64::from_bits(pos_inf), &mut ctx)
            .unwrap_err()
            .kind(),
        ErrorKind::Fault(FaultKind::InvalidEncoding)
    );

    // Negative infinity (-inf)
    let neg_inf = 0xFFF0_0000_0000_0000_u64;
    assert!(!is_finite_bits(neg_inf));
    assert_eq!(
        Binary64Value::from_bits(neg_inf, &mut ctx)
            .unwrap_err()
            .kind(),
        ErrorKind::Fault(FaultKind::InvalidEncoding)
    );
    assert_eq!(
        Binary64Value::from_scalar(Binary64::from_bits(neg_inf), &mut ctx)
            .unwrap_err()
            .kind(),
        ErrorKind::Fault(FaultKind::InvalidEncoding)
    );

    // NaNs: quiet NaN, signaling NaN, negative quiet NaN, max-payload NaN
    for nan_bits in [
        0x7FF8_0000_0000_0000_u64,
        0x7FF0_0000_0000_0001_u64,
        0xFFF8_0000_0000_0000_u64,
        0xFFFF_FFFF_FFFF_FFFF_u64,
    ] {
        assert!(!is_finite_bits(nan_bits), "{nan_bits:#018x}");
        assert_eq!(
            Binary64Value::from_bits(nan_bits, &mut ctx)
                .unwrap_err()
                .kind(),
            ErrorKind::Fault(FaultKind::InvalidEncoding),
            "{nan_bits:#018x}"
        );
        assert_eq!(
            Binary64Value::from_scalar(Binary64::from_bits(nan_bits), &mut ctx)
                .unwrap_err()
                .kind(),
            ErrorKind::Fault(FaultKind::InvalidEncoding),
            "{nan_bits:#018x}"
        );
    }

    // Largest finite positive/negative values and subnormals succeed.
    for finite_bits in [
        0x0000_0000_0000_0000_u64,
        0x8000_0000_0000_0000_u64,
        0x0000_0000_0000_0001_u64,
        0x7FEF_FFFF_FFFF_FFFF_u64,
        0xFFEF_FFFF_FFFF_FFFF_u64,
    ] {
        assert!(is_finite_bits(finite_bits), "{finite_bits:#018x}");
        let v = Binary64Value::from_bits(finite_bits, &mut ctx).unwrap();
        assert_eq!(v.to_bits(), finite_bits);
    }
}

#[test]
fn binary64_value_p0_pure_int_display_is_28_bytes_deterministic_and_zero_partial_output() {
    let cases: [(u64, &str); 6] = [
        (0x0000_0000_0000_0000, "binary64(0x0000000000000000)"),
        (0x8000_0000_0000_0000, "binary64(0x8000000000000000)"),
        (0x3ff8_0000_0000_0000, "binary64(0x3ff8000000000000)"),
        (0x3fb9_9999_9999_999a, "binary64(0x3fb999999999999a)"),
        (0x0000_0000_0000_0001, "binary64(0x0000000000000001)"),
        (0xffef_ffff_ffff_ffff, "binary64(0xffefffffffffffff)"),
    ];

    for (bits, expected) in cases {
        assert_eq!(expected.len(), BINARY64_DISPLAY_BYTES);
        assert_eq!(BINARY64_DISPLAY_BYTES, 28);

        let mut ctx_a = make_context(Limits::new());
        let val_a = Binary64Value::from_bits(bits, &mut ctx_a).unwrap();
        let mut ctx_b = make_context(Limits::new());
        let val_b = Binary64Value::from_scalar(Binary64::from_bits(bits), &mut ctx_b).unwrap();

        assert_eq!(val_a.display_bytes(), expected.as_bytes());
        let disp_a = val_a.display(&mut ctx_a).unwrap();
        let disp_b = val_b.display(&mut ctx_b).unwrap();
        assert_eq!(disp_a, expected);
        assert_eq!(disp_b, expected);
        assert!(disp_a.is_ascii());
        assert_eq!(ctx_a.output_used(), 28);
        assert_eq!(ctx_b.output_used(), 28);

        // Exact max_output_bytes = 28 succeeds.
        let mut exact_ctx = make_context(Limits::new().with_max_output_bytes(28));
        assert_eq!(val_a.display(&mut exact_ctx).unwrap(), expected);
        assert_eq!(exact_ctx.output_used(), 28);

        // Below 28 fails with ResourceLimit(OutputBytes) and emits 0 partial output.
        for cap in [0_u64, 14, 27] {
            let mut tight = make_context(Limits::new().with_max_output_bytes(cap));
            let err = val_a.display(&mut tight).unwrap_err();
            assert_eq!(err.kind(), ErrorKind::ResourceLimit);
            assert_eq!(
                err.exceeded().unwrap().id(),
                &LimitId::Field(LimitField::OutputBytes)
            );
            assert_eq!(tight.output_used(), 0);

            let mut buf = String::new();
            let mut tight_buf = make_context(Limits::new().with_max_output_bytes(cap));
            let err_buf = val_a.write_display(&mut buf, &mut tight_buf).unwrap_err();
            assert_eq!(err_buf.kind(), ErrorKind::ResourceLimit);
            assert_eq!(
                err_buf.exceeded().unwrap().id(),
                &LimitId::Field(LimitField::OutputBytes)
            );
            assert!(buf.is_empty(), "zero partial output on cap={cap}");
            assert_eq!(tight_buf.output_used(), 0);
        }
    }
}

#[test]
fn binary64_value_source_contains_zero_float_formatting() {
    let forbidden_tokens = [
        "f64",
        "f32",
        "ryu",
        "dtoa",
        "dragonbox",
        "format!",
        "format_args!",
        "write!",
        "writeln!",
        "to_string",
        "std::fmt",
        "core::fmt",
        "LowerExp",
        "UpperExp",
        "from_f64",
        "to_f64",
        "primitive",
    ];
    for forbidden in forbidden_tokens {
        assert!(
            !BINARY64_VALUE_SRC.contains(forbidden),
            "src/value/binary64.rs must not contain forbidden float/formatting token {forbidden:?}"
        );
    }
}
