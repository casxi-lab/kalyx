//! Extensible value model: static value-kind registry, reserved slots,
//! erased univariate polynomials, finite `binary64` scalar values, collection
//! values, iterators, unified three-valued truth, and cached $O(1)$ logical
//! storage cost.
//!
//! A [`Value`] pairs a [`KindDescriptor`], a cached exact logical [`Storage`]
//! cost so [`StorageCost::storage`] runs in $O(1)$ time without traversing
//! nested payloads, and an isolated type-erased atom payload
//! (`src/value/atom.rs`, intentionally excluded from the provable subset).
//! Adding a new value kind registers a [`KindDescriptor`] without modifying a
//! central enumeration of all value variants.
//!
//! Booleans are unified into the single shared [`Truth`] kind (`0x23`); there
//! is no independent `boolean` kind. Four future value kinds (`quantity`,
//! `date`, `distribution`, and `geometry`) are pre-registered in
//! [`RESERVED_SLOTS`] (`0xC0..=0xC3`) with no constructor entry point and
//! reject construction with [`FaultKind::Unsupported`].
//!
//! The rules of this module are stated in the component contract,
//! `docs/components/value/contract.md`.

mod atom;
mod binary64;
mod collection;
mod kind;
#[cfg(test)]
mod payload_tests;
mod polynomial;
mod results;
#[cfg(test)]
pub(crate) mod tests;

use std::fmt;
use std::rc::Rc;

use crate::context::{Storage, StorageCost};
use crate::program::{CompiledProgram, StoredProgram, UserFunction};
use crate::random::RandomStream;
use crate::term::Term;
use crate::{Context, Error, FaultKind, LimitScope, Result, Truth};

use atom::{AtomBox, Costed};
use collection::Collection;

pub use atom::AtomPayload;
pub use binary64::{BINARY64_DISPLAY_BYTES, BINARY64_STORAGE, Binary64Value, is_finite_bits};
pub(crate) use collection::{
    Call, EnumerationKind, Iterated, Iteration, Key, LiteralItem, LiteralSource, Node, Progress,
    Stage, Tree, add_cost, admitted, applied_forecast, check_depth, compare_keys, container,
    finished, grow, is_identifier, own_cost, quoted, range_count, release_captures, write_integer,
    write_quoted, zip_forecast,
};
pub use collection::{
    IteratorAdvance, IteratorForecast, IteratorStep, IteratorValue, List, Map, MapKey, Record,
    Text, Tuple,
};
pub use kind::{
    KIND_BINARY64, KIND_ITERATOR, KIND_LIST, KIND_MAP, KIND_POLYNOMIAL, KIND_PROGRAM,
    KIND_RANDOM_STREAM, KIND_RECORD, KIND_TERM, KIND_TEXT, KIND_TRUTH, KIND_TUPLE,
    KIND_USER_FUNCTION, KindDescriptor, KindId, KindOrigin, KindRegistry, RESERVED_SLOTS,
    ReservedSlot, TagClass, VALUE_KINDS, classify_tag, find_kind, find_kind_by_tag, find_reserved,
    find_reserved_by_tag, is_kind_name, resolve_constructible_name, resolve_constructible_tag,
};
pub(crate) use polynomial::push_charged;
pub use polynomial::{BaseScalarRing, ErasedPolynomial};

/// Logical storage cost of a unified [`Truth`] value: 1 node and 1 logical
/// byte.
pub const TRUTH_STORAGE: Storage = Storage::new(1, 1);

/// Work units charged to admit, clone, or enter equality on a [`Value`].
const VALUE_CHARGE: u64 = 1;

/// Embeds a two-valued `bool` into the unified [`Truth`] type.
#[must_use]
pub const fn truth_from_bool(value: bool) -> Truth {
    if value { Truth::True } else { Truth::False }
}

/// Extracts a definite two-valued `bool` from a unified [`Truth`] value,
/// returning `None` on [`Truth::Unknown`].
#[must_use]
pub const fn truth_to_bool(value: Truth) -> Option<bool> {
    match value {
        Truth::True => Some(true),
        Truth::False => Some(false),
        Truth::Unknown => None,
    }
}

/// User-level three-valued structural equality on unified [`Truth`] values.
///
/// `truth_equal(Truth::True, Truth::True)` is `Truth::True`,
/// `truth_equal(Truth::False, Truth::False)` is `Truth::True`,
/// differing definite truth values yield `Truth::False`, and whenever either
/// operand is `Truth::Unknown`, the result is `Truth::Unknown`.
#[must_use]
pub const fn truth_equal(left: Truth, right: Truth) -> Truth {
    match (left, right) {
        (Truth::True, Truth::True) | (Truth::False, Truth::False) => Truth::True,
        (Truth::True, Truth::False) | (Truth::False, Truth::True) => Truth::False,
        (Truth::Unknown, _) | (_, Truth::Unknown) => Truth::Unknown,
    }
}

/// Stored-form two-valued equality on unified [`Truth`] values, matching
/// Rust `PartialEq`/`Eq` (where `Truth::Unknown` equals `Truth::Unknown`).
#[must_use]
pub const fn truth_stored_eq(left: Truth, right: Truth) -> bool {
    matches!(
        (left, right),
        (Truth::True, Truth::True)
            | (Truth::False, Truth::False)
            | (Truth::Unknown, Truth::Unknown)
    )
}

/// Shared immutable inner envelope of a [`Value`].
struct ValueInner {
    descriptor: KindDescriptor,
    storage: Storage,
    payload: AtomBox,
}

/// A dynamically typed runtime value in kalyx's extensible value model.
///
/// Each `Value` caches its exact logical [`Storage`] cost so
/// [`StorageCost::storage`] runs in $O(1)$ time without traversing children,
/// and clones in $O(1)$ time through reference counting. Equality operations
/// ([`Value::equal`] and [`Value::stored_eq`]) always compare structure
/// deterministically under a [`Context`] without using pointer identity.
#[derive(Clone)]
pub struct Value(Rc<ValueInner>);

impl Value {
    /// Constructs a `Value` of the unified `truth` kind (`0x23`).
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit` when `max_nodes`, `max_storage_bytes`, or
    /// `max_work` is exceeded, and `Cancelled` or `DeadlineExceeded` on
    /// interruption.
    pub fn from_truth(value: Truth, context: &mut Context) -> Result<Self> {
        Self::from_atom(KIND_TRUTH, value, context)
    }

    /// Constructs a `Value` of the `term` kind (`0x00`).
    ///
    /// # Errors
    ///
    /// As [`from_truth`](Self::from_truth).
    pub fn from_term(term: Term, context: &mut Context) -> Result<Self> {
        Self::from_atom(KIND_TERM, term, context)
    }

    /// Constructs a `Value` of the `polynomial` kind (`0x4E`) from an
    /// [`ErasedPolynomial`].
    ///
    /// # Errors
    ///
    /// As [`from_truth`](Self::from_truth).
    pub fn from_polynomial(polynomial: ErasedPolynomial, context: &mut Context) -> Result<Self> {
        Self::from_atom(KIND_POLYNOMIAL, polynomial, context)
    }

    /// Constructs a `Value` of the `binary64` kind (`0x4C`) from a finite
    /// [`Binary64Value`].
    ///
    /// # Errors
    ///
    /// As [`from_truth`](Self::from_truth).
    pub fn from_binary64(value: Binary64Value, context: &mut Context) -> Result<Self> {
        Self::from_atom(KIND_BINARY64, value, context)
    }

    /// Constructs a `Value` of the `random-stream` kind (`0x4D`).
    ///
    /// # Errors
    ///
    /// As [`from_truth`](Self::from_truth).
    pub fn from_random_stream(stream: RandomStream, context: &mut Context) -> Result<Self> {
        Self::from_atom(KIND_RANDOM_STREAM, stream, context)
    }

    /// Constructs a `Value` of the `text` kind (`0x44`), caching the storage
    /// cost of the string.
    ///
    /// # Errors
    ///
    /// As [`from_truth`](Self::from_truth).
    pub fn from_text(text: Text, context: &mut Context) -> Result<Self> {
        Self::from_collection(KIND_TEXT, text, context)
    }

    /// Constructs a `Value` of the `list` kind (`0x45`), computing the storage
    /// cost of the list by one charged traversal and caching it.
    ///
    /// ```
    /// use kalyx::context::{CancelFlag, Storage, StorageCost};
    /// use kalyx::value::{List, Text, Value};
    /// use kalyx::{Context, Limits, Truth};
    ///
    /// let mut context = Context::new(Limits::new(), CancelFlag::new());
    /// let text = Text::new("a", &mut context)?;
    /// let text = Value::from_text(text, &mut context)?;
    /// let truth = Value::from_truth(Truth::True, &mut context)?;
    /// let list = List::from_values(&[text, truth], &mut context)?;
    /// let list = Value::from_list(list, &mut context)?;
    /// // (1, 8) for the list, (1, 9) for the string and (1, 1) for the truth value.
    /// assert_eq!(list.storage(), Storage::new(3, 18));
    /// assert_eq!(list.equal(&list, &mut context)?, Truth::True);
    /// # Ok::<(), kalyx::Error>(())
    /// ```
    ///
    /// # Errors
    ///
    /// As [`from_truth`](Self::from_truth).
    pub fn from_list(list: List, context: &mut Context) -> Result<Self> {
        Self::from_collection(KIND_LIST, list, context)
    }

    /// Constructs a `Value` of the `tuple` kind (`0x46`), computing the
    /// storage cost of the tuple by one charged traversal and caching it.
    ///
    /// # Errors
    ///
    /// As [`from_truth`](Self::from_truth).
    pub fn from_tuple(tuple: Tuple, context: &mut Context) -> Result<Self> {
        Self::from_collection(KIND_TUPLE, tuple, context)
    }

    /// Constructs a `Value` of the `record` kind (`0x47`), computing the
    /// storage cost of the record by one charged traversal and caching it.
    ///
    /// # Errors
    ///
    /// As [`from_truth`](Self::from_truth).
    pub fn from_record(record: Record, context: &mut Context) -> Result<Self> {
        Self::from_collection(KIND_RECORD, record, context)
    }

    /// Constructs a `Value` of the `map` kind (`0x48`), computing the storage
    /// cost of the map by one charged traversal and caching it.
    ///
    /// # Errors
    ///
    /// As [`from_truth`](Self::from_truth).
    pub fn from_map(map: Map, context: &mut Context) -> Result<Self> {
        Self::from_collection(KIND_MAP, map, context)
    }

    /// Constructs a `Value` of the `iterator` kind (`0x49`), whose cost the
    /// iterator holds already.
    ///
    /// # Errors
    ///
    /// As [`from_truth`](Self::from_truth).
    pub fn from_iterator(iterator: IteratorValue, context: &mut Context) -> Result<Self> {
        Self::from_payload(KIND_ITERATOR, iterator, context)
    }

    /// Constructs a `Value` of the `user-function` kind (`0x4A`), whose cost
    /// the function holds already.
    ///
    /// # Errors
    ///
    /// As [`from_truth`](Self::from_truth).
    pub fn from_user_function(function: UserFunction, context: &mut Context) -> Result<Self> {
        Self::from_payload(KIND_USER_FUNCTION, function, context)
    }

    /// Constructs a `Value` of the `program` kind (`0x4B`), computing its cost
    /// and its depth by one charged pass over its nodes.
    ///
    /// # Errors
    ///
    /// As [`from_truth`](Self::from_truth), and `ResourceLimit` naming
    /// `max_depth`.
    pub fn from_program(program: CompiledProgram, context: &mut Context) -> Result<Self> {
        let program = StoredProgram::new(program, context)?;
        Self::from_payload(KIND_PROGRAM, program, context)
    }

    /// A value of a collection kind, whose cost is computed once here.
    fn from_collection<C: Collection>(
        descriptor: KindDescriptor,
        collection: C,
        context: &mut Context,
    ) -> Result<Self> {
        let payload = Costed::new(collection, context)?;
        Self::from_payload(descriptor, payload, context)
    }

    /// Constructs a `Value` from a validated [`KindDescriptor`] and an
    /// [`AtomPayload`], caching its logical storage cost for $O(1)$ queries.
    ///
    /// # Errors
    ///
    /// Returns `Fault(Unsupported)` if `descriptor` names a reserved slot, one
    /// of the collection kinds `0x44..=0x48` or one of the kinds `iterator`
    /// (`0x49`), `user-function` (`0x4A`) and `program` (`0x4B`), whose values
    /// are made only from their own payloads, as by
    /// [`from_list`](Self::from_list);
    /// `Fault(InvalidEncoding)` if its tag lies outside `0x00..=0xBF`;
    /// `Fault(Internal)` if `payload.atom_storage().nodes == 0`;
    /// `ResourceLimit` when storage or work limits are exceeded; and
    /// `Cancelled` or `DeadlineExceeded` on interruption.
    pub fn from_atom<T: AtomPayload>(
        descriptor: KindDescriptor,
        payload: T,
        context: &mut Context,
    ) -> Result<Self> {
        if find_reserved_by_tag(descriptor.tag()).is_some()
            || find_reserved(descriptor.name()).is_some()
        {
            return Err(Error::new(
                FaultKind::Unsupported,
                None,
                "reserved value-kind slot is not constructible in this release",
            ));
        }
        if descriptor.tag() > 0xBF {
            return Err(Error::new(
                FaultKind::InvalidEncoding,
                None,
                "value-kind tag lies outside the constructible data partition",
            ));
        }
        if (KIND_TEXT.tag()..=KIND_PROGRAM.tag()).contains(&descriptor.tag()) {
            return Err(Error::new(
                FaultKind::Unsupported,
                None,
                "a value of this kind is not constructible from an atom payload",
            ));
        }
        Self::from_payload(descriptor, payload, context)
    }

    /// A value of the constructible kind `descriptor`, whose cost is checked
    /// and cached.
    fn from_payload<T: AtomPayload>(
        descriptor: KindDescriptor,
        payload: T,
        context: &mut Context,
    ) -> Result<Self> {
        let storage = payload.atom_storage();
        if storage.nodes == 0 {
            return Err(Error::new(
                FaultKind::Internal,
                None,
                "atom payload reported zero storage nodes",
            ));
        }
        context.check_storage(storage, LimitScope::Value)?;
        context.charge(VALUE_CHARGE)?;
        Ok(Self(Rc::new(ValueInner {
            descriptor,
            storage,
            payload: AtomBox::new(payload),
        })))
    }

    /// Clones this value in $O(1)$ time after checking its cached storage cost
    /// against `context` and charging one work unit.
    ///
    /// # Errors
    ///
    /// As [`from_truth`](Self::from_truth).
    pub fn clone_checked(&self, context: &mut Context) -> Result<Self> {
        context.check_storage(self.0.storage, LimitScope::Value)?;
        context.charge(VALUE_CHARGE)?;
        Ok(Self(Rc::clone(&self.0)))
    }

    /// The static descriptor of this value's kind.
    #[must_use]
    pub fn descriptor(&self) -> KindDescriptor {
        self.0.descriptor
    }

    /// The canonical identifier of this value's kind.
    #[must_use]
    pub fn kind_id(&self) -> KindId {
        self.0.descriptor.id()
    }

    /// The canonical registry name of this value's kind.
    #[must_use]
    pub fn kind_name(&self) -> &'static str {
        self.0.descriptor.name()
    }

    /// The canonical 1-byte wire tag of this value's kind.
    #[must_use]
    pub fn kind_tag(&self) -> u8 {
        self.0.descriptor.tag()
    }

    /// Extracts the underlying [`Truth`] when this value has kind `truth`.
    #[must_use]
    pub fn as_truth(&self) -> Option<Truth> {
        if self.0.descriptor.tag() != KIND_TRUTH.tag() {
            return None;
        }
        self.0.payload.downcast_ref::<Truth>().copied()
    }

    /// Borrows the underlying [`Term`] when this value has kind `term`.
    #[must_use]
    pub fn as_term(&self) -> Option<&Term> {
        if self.0.descriptor.tag() != KIND_TERM.tag() {
            return None;
        }
        self.0.payload.downcast_ref::<Term>()
    }

    /// Borrows the underlying [`ErasedPolynomial`] when this value has kind
    /// `polynomial`.
    #[must_use]
    pub fn as_polynomial(&self) -> Option<&ErasedPolynomial> {
        if self.0.descriptor.tag() != KIND_POLYNOMIAL.tag() {
            return None;
        }
        self.0.payload.downcast_ref::<ErasedPolynomial>()
    }

    /// Extracts the underlying [`Binary64Value`] when this value has kind
    /// `binary64`.
    #[must_use]
    pub fn as_binary64(&self) -> Option<Binary64Value> {
        if self.0.descriptor.tag() != KIND_BINARY64.tag() {
            return None;
        }
        self.0.payload.downcast_ref::<Binary64Value>().copied()
    }

    /// Borrows the underlying [`RandomStream`] when this value has kind
    /// `random-stream`.
    #[must_use]
    pub fn as_random_stream(&self) -> Option<&RandomStream> {
        if self.0.descriptor.tag() != KIND_RANDOM_STREAM.tag() {
            return None;
        }
        self.0.payload.downcast_ref::<RandomStream>()
    }

    /// Borrows the underlying [`Text`] when this value has kind `text`.
    #[must_use]
    pub fn as_text(&self) -> Option<&Text> {
        self.as_collection(KIND_TEXT)
    }

    /// Borrows the underlying [`List`] when this value has kind `list`.
    #[must_use]
    pub fn as_list(&self) -> Option<&List> {
        self.as_collection(KIND_LIST)
    }

    /// Borrows the underlying [`Tuple`] when this value has kind `tuple`.
    #[must_use]
    pub fn as_tuple(&self) -> Option<&Tuple> {
        self.as_collection(KIND_TUPLE)
    }

    /// Borrows the underlying [`Record`] when this value has kind `record`.
    #[must_use]
    pub fn as_record(&self) -> Option<&Record> {
        self.as_collection(KIND_RECORD)
    }

    /// Borrows the underlying [`Map`] when this value has kind `map`.
    #[must_use]
    pub fn as_map(&self) -> Option<&Map> {
        self.as_collection(KIND_MAP)
    }

    /// Borrows the underlying [`IteratorValue`] when this value has kind
    /// `iterator`.
    #[must_use]
    pub fn as_iterator(&self) -> Option<&IteratorValue> {
        if self.0.descriptor.tag() != KIND_ITERATOR.tag() {
            return None;
        }
        self.0.payload.downcast_ref::<IteratorValue>()
    }

    /// Borrows the underlying [`UserFunction`] when this value has kind
    /// `user-function`.
    #[must_use]
    pub fn as_user_function(&self) -> Option<&UserFunction> {
        if self.0.descriptor.tag() != KIND_USER_FUNCTION.tag() {
            return None;
        }
        self.0.payload.downcast_ref::<UserFunction>()
    }

    /// Borrows the underlying [`CompiledProgram`] when this value has kind
    /// `program`.
    #[must_use]
    pub fn as_program(&self) -> Option<&CompiledProgram> {
        self.stored_program().map(|stored| &stored.program)
    }

    /// The depth of the program when this value has kind `program`.
    pub(crate) fn program_depth(&self) -> Option<u64> {
        self.stored_program().map(|stored| stored.depth)
    }

    fn stored_program(&self) -> Option<&StoredProgram> {
        if self.0.descriptor.tag() != KIND_PROGRAM.tag() {
            return None;
        }
        self.0.payload.downcast_ref::<StoredProgram>()
    }

    /// The collection payload `C` when this value has the kind `descriptor`.
    fn as_collection<C: Collection>(&self, descriptor: KindDescriptor) -> Option<&C> {
        if self.0.descriptor.tag() != descriptor.tag() {
            return None;
        }
        let costed = self.0.payload.downcast_ref::<Costed<C>>()?;
        Some(costed.collection())
    }

    /// Downcasts the underlying atom payload to `&T` when its concrete type
    /// matches `T`. The payload of a collection value is reached by the
    /// accessor of its kind, such as [`as_list`](Self::as_list), and not by
    /// this function.
    #[must_use]
    pub fn downcast_atom<T: 'static>(&self) -> Option<&T> {
        self.0.payload.downcast_ref::<T>()
    }

    /// User-level three-valued structural equality between two values, charged
    /// deterministically against `context` without pointer-identity shortcuts.
    ///
    /// Values of different kinds are always [`Truth::False`]. For `truth`,
    /// `equal(Truth::True, Truth::True)` is `Truth::True` and any operand
    /// `Truth::Unknown` yields `Truth::Unknown`. Two terms of different stored
    /// form are `Truth::False` only when both are numbers, and otherwise
    /// `Truth::Unknown`. Two iterators of different stored form are always
    /// `Truth::Unknown`, since they can yield the same sequence.
    ///
    /// # Errors
    ///
    /// Returns any request failure or limit error observed on `context`.
    pub fn equal(&self, other: &Self, context: &mut Context) -> Result<Truth> {
        context.charge(VALUE_CHARGE)?;
        if self.0.descriptor.tag() != other.0.descriptor.tag() {
            return Ok(Truth::False);
        }
        self.0.payload.value_equal(&other.0.payload, context)
    }

    /// Stored-form two-valued equality between two values, charged
    /// deterministically against `context` without pointer-identity shortcuts.
    ///
    /// Unlike [`equal`](Self::equal), stored-form equality is total and
    /// two-valued (for example, `Truth::Unknown` equals `Truth::Unknown`).
    ///
    /// # Errors
    ///
    /// Returns any request failure or limit error observed on `context`.
    pub fn stored_eq(&self, other: &Self, context: &mut Context) -> Result<bool> {
        context.charge(VALUE_CHARGE)?;
        if self.0.descriptor.tag() != other.0.descriptor.tag() {
            return Ok(false);
        }
        self.0.payload.stored_eq(&other.0.payload, context)
    }

    /// The canonical display text of this value, in the form that
    /// `docs/semantics.md` states for its kind.
    ///
    /// The text depends only on the stored form, so it is the same for every
    /// way of building the value and in every run. Every piece of it is charged
    /// as output before it is written, and a failure returns no text.
    ///
    /// ```
    /// use kalyx::context::CancelFlag;
    /// use kalyx::value::{List, Text, Tuple, Value};
    /// use kalyx::{Context, Limits, Truth};
    ///
    /// let mut context = Context::new(Limits::new(), CancelFlag::new());
    /// let text = Value::from_text(Text::new("a\n", &mut context)?, &mut context)?;
    /// let truth = Value::from_truth(Truth::True, &mut context)?;
    /// let tuple = Tuple::from_values(&[truth], &mut context)?;
    /// let tuple = Value::from_tuple(tuple, &mut context)?;
    /// let list = List::from_values(&[text, tuple], &mut context)?;
    /// let list = Value::from_list(list, &mut context)?;
    /// assert_eq!(list.display(&mut context)?, r#"list("a\n", tuple(true))"#);
    /// # Ok::<(), kalyx::Error>(())
    /// ```
    ///
    /// # Errors
    ///
    /// `ResourceLimit` naming `max_output_bytes`, `max_work`, or
    /// `max_integer_bits` for a number or integer key of more bits;
    /// `Cancelled` or `DeadlineExceeded` on interruption; and the other errors
    /// of the display of the payload.
    pub fn display(&self, context: &mut Context) -> Result<String> {
        let mut text = String::new();
        self.0.payload.write_display(&mut text, context)?;
        Ok(text)
    }
}

impl StorageCost for Value {
    /// Returns the cached exact logical `(nodes, bytes)` cost in $O(1)$ time.
    fn storage(&self) -> Storage {
        self.0.storage
    }
}

impl fmt::Debug for Value {
    /// A shallow $O(1)$ debug view showing kind name, wire tag, and cached
    /// storage cost without traversing nested payloads.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Value")
            .field("kind", &self.0.descriptor.name())
            .field("tag", &self.0.descriptor.tag())
            .field("storage", &self.0.storage)
            .finish_non_exhaustive()
    }
}
