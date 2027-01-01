//! Unit tests of the copy of a payload: nothing is copied before the check of
//! its storage and its charge have succeeded; and of the two conversions of a
//! scope, which no stateless request gives.

use std::cell::Cell;

use crate::assumptions::Assumptions;
use crate::context::{CancelFlag, Storage, StorageCost};
use crate::program::function_tests::{function, program_value};
use crate::syntax::parse_scope;
use crate::{Context, ErrorKind, LimitAmount, LimitField, LimitId, LimitScope, Limits};

use super::{Answer, answer_of, copied, value_of};

/// A payload that counts its clones.
struct Counted<'a>(&'a Cell<u64>);

impl Clone for Counted<'_> {
    fn clone(&self) -> Self {
        self.0.set(self.0.get() + 1);
        Self(self.0)
    }
}

/// The cost of the payload, of which each node and each byte is one unit.
const COST: Storage = Storage::new(3, 5);
const UNITS: u64 = 3 + 5;

#[test]
fn a_payload_is_copied_after_its_check_and_its_charge() {
    let clones = Cell::new(0);
    let payload = Counted(&clones);
    let exact = Limits::new()
        .with_max_nodes(COST.nodes)
        .with_max_storage_bytes(COST.bytes)
        .with_max_work(UNITS);
    let c = &mut Context::new(exact, CancelFlag::new());
    assert!(copied(&payload, COST, c).is_ok());
    assert_eq!((clones.get(), c.work_used()), (1, UNITS));

    // The storage is checked before the work, so it is the storage that fails
    // when neither fits, and no failure charges anything.
    clones.set(0);
    let value = Some(LimitScope::Value);
    for (limits, field, scope, required) in [
        (
            exact.with_max_nodes(2).with_max_work(0),
            LimitField::Nodes,
            value,
            3,
        ),
        (
            exact.with_max_storage_bytes(4).with_max_work(0),
            LimitField::StorageBytes,
            value,
            5,
        ),
        (
            exact.with_max_work(UNITS - 1),
            LimitField::Work,
            None,
            UNITS,
        ),
    ] {
        let c = &mut Context::new(limits, CancelFlag::new());
        let Err(error) = copied(&payload, COST, c) else {
            panic!("{field:?}: copied");
        };
        let exceeded = error.exceeded().unwrap();
        assert_eq!(exceeded.id(), &LimitId::Field(field));
        assert_eq!(exceeded.scope(), scope, "{field:?}");
        assert_eq!(exceeded.amount(), LimitAmount::Required(required));
        assert_eq!((clones.get(), c.work_used()), (0, 0), "{field:?}");
    }

    let cancelled = CancelFlag::new();
    cancelled.cancel();
    for (mut c, kind) in [
        (Context::new(exact, cancelled), ErrorKind::Cancelled),
        (
            Context::new(exact, CancelFlag::new()).with_deadline(0),
            ErrorKind::DeadlineExceeded,
        ),
    ] {
        let Err(error) = copied(&payload, COST, &mut c) else {
            panic!("{kind:?}: copied");
        };
        assert_eq!(error.kind(), kind);
        assert_eq!((clones.get(), c.work_used()), (0, 0), "{kind:?}");
    }
}

#[test]
fn a_scope_becomes_a_value_of_its_kind_and_comes_back() {
    let c = &mut Context::new(Limits::new(), CancelFlag::new());
    let facts = parse_scope("ab: !real, x: positive", c).unwrap();
    for (scope, cost) in [
        (Assumptions::new(), Storage::new(1, 8)),
        (facts, Storage::new(3, 8 + 3 + 2)),
    ] {
        assert_eq!(scope.storage(), cost);
        let value = value_of(&Answer::AssumptionScope(scope.clone()), c).unwrap();
        assert_eq!(
            (value.kind_name(), value.storage()),
            ("assumption-scope", cost)
        );
        assert_eq!(value.downcast_atom::<Assumptions>(), Some(&scope));
        match answer_of(value, c).unwrap() {
            Answer::AssumptionScope(read) => assert_eq!(read, scope),
            other => panic!("{other:?}"),
        }
    }
}

#[test]
fn truth_and_collection_answers_round_trip_with_exact_storage_cost() {
    use crate::Truth;
    use crate::number::{Integer, Rational};
    use crate::term::Term;
    use crate::value::{IteratorValue, Map, MapKey, Record, Text, Tuple, Value};

    let c = &mut Context::new(Limits::new(), CancelFlag::new());
    for truth in [Truth::True, Truth::False, Truth::Unknown] {
        let value = value_of(&Answer::Truth(truth), c).unwrap();
        assert_eq!(
            (value.kind_name(), value.storage()),
            ("truth", Storage::new(1, 1))
        );
        assert_eq!(value.as_truth(), Some(truth));
        match answer_of(value, c).unwrap() {
            Answer::Truth(read) => assert_eq!(read, truth),
            other => panic!("{other:?}"),
        }
    }

    let one = Value::from_term(Term::number(Rational::from(1_i64), c).unwrap(), c).unwrap();
    let text_val = Value::from_text(Text::new("hello", c).unwrap(), c).unwrap();
    let tuple_val = Value::from_tuple(
        Tuple::from_values(&[one.clone(), text_val.clone()], c).unwrap(),
        c,
    )
    .unwrap();
    let record_val = Value::from_record(
        Record::from_entries(&[("a".to_owned(), one.clone())], c).unwrap(),
        c,
    )
    .unwrap();
    let map_val = Value::from_map(
        Map::from_entries(&[(MapKey::Integer(Integer::from(1_i64)), one)], c).unwrap(),
        c,
    )
    .unwrap();
    let iter_val = Value::from_iterator(
        IteratorValue::range(
            Integer::from(0_u64),
            Integer::from(3_u64),
            Integer::from(1_u64),
            c,
        )
        .unwrap(),
        c,
    )
    .unwrap();

    let function = function("fn h(x) = x + a", &[("a", &text_val)]);
    let program = program_value("{ let a = 1; a }");

    for (kind, original, answer) in [
        ("text", text_val.clone(), Answer::Text(text_val)),
        ("tuple", tuple_val.clone(), Answer::Tuple(tuple_val)),
        ("record", record_val.clone(), Answer::Record(record_val)),
        ("map", map_val.clone(), Answer::Map(map_val)),
        ("iterator", iter_val.clone(), Answer::Iterator(iter_val)),
        (
            "user-function",
            function.clone(),
            Answer::UserFunction(function),
        ),
        ("program", program.clone(), Answer::Program(program)),
    ] {
        let expected_cost = original.storage();
        let value = value_of(&answer, c).unwrap();
        assert_eq!((value.kind_name(), value.storage()), (kind, expected_cost));
        assert!(value.stored_eq(&original, c).unwrap());
        let round_tripped = match answer_of(value, c).unwrap() {
            Answer::Text(v) if kind == "text" => v,
            Answer::Tuple(v) if kind == "tuple" => v,
            Answer::Record(v) if kind == "record" => v,
            Answer::Map(v) if kind == "map" => v,
            Answer::Iterator(v) if kind == "iterator" => v,
            Answer::UserFunction(v) if kind == "user-function" => v,
            Answer::Program(v) if kind == "program" => v,
            other => panic!("{kind}: unexpected {other:?}"),
        };
        assert_eq!(round_tripped.storage(), expected_cost);
        assert!(round_tripped.stored_eq(&original, c).unwrap());
    }
    assert_eq!(c.retained(), Storage::ZERO);
}

// A decoded value of a kind of a single term shape gives the term that it
// holds, and that answer is stored under the kind `term` again.
#[test]
fn the_kinds_that_only_an_encoding_gives_become_answers() {
    use crate::encoding::decode_value;
    use crate::random::RandomStream;
    use crate::value::Binary64Value;
    use crate::{Evidence, Truth};

    let c = &mut Context::new(Limits::new(), CancelFlag::new());
    let half = decode_value(&[0x01, 0x17, 0x00, 0x01, 0xFF, 0x02, 0xFF], c).unwrap();
    assert_eq!(
        (half.kind_name(), half.as_term().is_none()),
        ("number", true)
    );
    let Answer::Term(term) = answer_of(half, c).unwrap() else {
        panic!("a number is no term");
    };
    assert_eq!(term.display(c).unwrap(), "1/2");
    let stored = value_of(&Answer::Term(term), c).unwrap();
    assert_eq!(stored.kind_name(), "term");

    let evidence = value_of(&Answer::Evidence(Evidence::Refuted), c).unwrap();
    assert_eq!(evidence.kind_name(), "evidence");
    let read = answer_of(evidence, c).unwrap();
    assert!(matches!(read, Answer::Evidence(Evidence::Refuted)));

    let scalar = Binary64Value::from_bits(0x8000_0000_0000_0000, c).unwrap();
    let value = value_of(&Answer::Binary64Value(scalar), c).unwrap();
    assert_eq!(value.as_binary64(), Some(scalar));
    let read = answer_of(value, c).unwrap();
    assert!(matches!(read, Answer::Binary64Value(bits) if bits == scalar));

    let stream = RandomStream::from_key_bytes([7; 32]).fork(5, c).unwrap();
    let value = value_of(&Answer::RandomStream(stream.clone()), c).unwrap();
    assert_eq!(value.as_random_stream(), Some(&stream));
    assert_eq!(
        (value.kind_name(), value.storage()),
        ("random-stream", Storage::new(1, 56))
    );
    let read = answer_of(value, c).unwrap();
    assert!(matches!(read, Answer::RandomStream(again) if again == stream));

    let bytes = [
        0x01, 0x4E, 0x00, 0x01, 0xFF, 0x78, 0x01, 0xFF, 0x01, 0xFF, 0x00, 0x01, 0xFF, 0x01, 0xFF,
    ];
    let polynomial = decode_value(&bytes, c).unwrap();
    let Answer::Polynomial(read) = answer_of(polynomial.clone(), c).unwrap() else {
        panic!("no polynomial");
    };
    let value = value_of(&Answer::Polynomial(read), c).unwrap();
    assert!(value.stored_eq(&polynomial, c).unwrap());
    assert_eq!(value.equal(&polynomial, c).unwrap(), Truth::True);
    assert_eq!(c.retained(), Storage::ZERO);
}
