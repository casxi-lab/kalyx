//! Isolated non-subset atom type-erasure adapter.
//!
//! This private module confines `Box<dyn AtomPayload>` and `core::any::{Any,
//! TypeId}` downcasting to a single file that is intentionally excluded from
//! the provable Rust subset module list (`docs/components/value/contract.md`):
//! the pinned Charon and Aeneas extraction pipeline does not translate trait
//! objects (`dyn Trait`) or `TypeId`.
//!
//! Using `core::any::{Any, TypeId}` introduces zero `std` dependencies and
//! requires no change to `guard/std-paths.txt`.

use core::any::{Any, TypeId};
use std::fmt;

use crate::command::{DivremAnswer, GcdexAnswer, QueryAnswer};
use crate::context::{Storage, StorageCost};
use crate::functions::{FunctionValue, SeriesExpansion};
use crate::real_roots::{ComplexAlgebraic, RealAlgebraic};
use crate::term::Term;
use crate::{Context, Evidence, Result, Truth};

use super::binary64::Binary64Value;
use super::collection::{self, Collection};
use super::polynomial::ErasedPolynomial;
use super::{TRUTH_STORAGE, truth_equal, truth_from_bool, truth_stored_eq};

/// Type-erased atom payload stored inside a [`Value`](super::Value).
///
/// New value kinds implement `AtomPayload` and register a
/// [`KindDescriptor`](super::KindDescriptor) without modifying a central
/// enumeration of all value variants.
pub trait AtomPayload: fmt::Debug + 'static {
    /// The exact logical `(nodes, bytes)` storage cost of this atom payload.
    ///
    /// Every atom payload must cost at least one node (`nodes >= 1`).
    fn atom_storage(&self) -> Storage;

    /// Clones this payload into a boxed trait object.
    fn clone_box(&self) -> Box<dyn AtomPayload>;

    /// Two-valued stored-form equality against another atom payload of the
    /// same concrete type, charged deterministically against `context`.
    ///
    /// # Errors
    ///
    /// Returns any request failure or limit error observed on `context`.
    fn stored_eq(&self, other: &dyn AtomPayload, context: &mut Context) -> Result<bool>;

    /// User-level three-valued structural equality against another atom
    /// payload of the same concrete type, charged deterministically against
    /// `context`: `True` for equal stored forms, `False` only where the stored
    /// forms decide that the values differ, and `Unknown` otherwise.
    ///
    /// # Errors
    ///
    /// Returns any request failure or limit error observed on `context`.
    fn value_equal(&self, other: &dyn AtomPayload, context: &mut Context) -> Result<Truth>;

    /// Upcasts this payload to `&dyn Any` for safe concrete-type downcasting.
    fn as_any(&self) -> &dyn Any;
}

/// Opaque type-erased atom box held inside [`Value`](super::Value).
pub(crate) struct AtomBox {
    inner: Box<dyn AtomPayload>,
}

impl AtomBox {
    /// Boxes a concrete atom payload.
    pub(crate) fn new<T: AtomPayload>(payload: T) -> Self {
        Self {
            inner: Box::new(payload),
        }
    }

    /// Returns the concrete `TypeId` of the boxed atom payload.
    pub(crate) fn type_id(&self) -> TypeId {
        self.inner.as_any().type_id()
    }

    /// Downcasts the boxed atom payload to `&T` when the concrete type matches.
    pub(crate) fn downcast_ref<T: 'static>(&self) -> Option<&T> {
        self.inner.as_any().downcast_ref::<T>()
    }

    /// Two-valued stored-form equality between two boxed atom payloads.
    pub(crate) fn stored_eq(&self, other: &Self, context: &mut Context) -> Result<bool> {
        if self.type_id() != other.type_id() {
            return Ok(false);
        }
        self.inner.stored_eq(other.inner.as_ref(), context)
    }

    /// Three-valued structural equality between two boxed atom payloads.
    pub(crate) fn value_equal(&self, other: &Self, context: &mut Context) -> Result<Truth> {
        if self.type_id() != other.type_id() {
            return Ok(Truth::False);
        }
        self.inner.value_equal(other.inner.as_ref(), context)
    }
}

impl Clone for AtomBox {
    fn clone(&self) -> Self {
        Self {
            inner: self.inner.clone_box(),
        }
    }
}

impl fmt::Debug for AtomBox {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.inner.as_ref(), f)
    }
}

impl AtomPayload for Truth {
    fn atom_storage(&self) -> Storage {
        TRUTH_STORAGE
    }

    fn clone_box(&self) -> Box<dyn AtomPayload> {
        Box::new(*self)
    }

    fn stored_eq(&self, other: &dyn AtomPayload, _context: &mut Context) -> Result<bool> {
        match other.as_any().downcast_ref::<Self>() {
            Some(rhs) => Ok(truth_stored_eq(*self, *rhs)),
            None => Ok(false),
        }
    }

    fn value_equal(&self, other: &dyn AtomPayload, _context: &mut Context) -> Result<Truth> {
        match other.as_any().downcast_ref::<Self>() {
            Some(rhs) => Ok(truth_equal(*self, *rhs)),
            None => Ok(Truth::False),
        }
    }

    fn as_any(&self) -> &dyn Any {
        self
    }
}

impl AtomPayload for Term {
    fn atom_storage(&self) -> Storage {
        self.storage()
    }

    fn clone_box(&self) -> Box<dyn AtomPayload> {
        Box::new(self.clone())
    }

    fn stored_eq(&self, other: &dyn AtomPayload, context: &mut Context) -> Result<bool> {
        match other.as_any().downcast_ref::<Self>() {
            Some(rhs) => self.equals(rhs, context),
            None => Ok(false),
        }
    }

    /// Two terms of equal stored form are equal and two different numbers
    /// differ. The stored forms decide nothing else: different symbols,
    /// constants, calls or compound terms may have equal values.
    fn value_equal(&self, other: &dyn AtomPayload, context: &mut Context) -> Result<Truth> {
        let Some(rhs) = other.as_any().downcast_ref::<Self>() else {
            return Ok(Truth::False);
        };
        if self.equals(rhs, context)? {
            Ok(Truth::True)
        } else if self.as_number().is_some() && rhs.as_number().is_some() {
            Ok(Truth::False)
        } else {
            Ok(Truth::Unknown)
        }
    }

    fn as_any(&self) -> &dyn Any {
        self
    }
}

impl AtomPayload for ErasedPolynomial {
    fn atom_storage(&self) -> Storage {
        self.storage()
    }

    fn clone_box(&self) -> Box<dyn AtomPayload> {
        Box::new(self.clone())
    }

    fn stored_eq(&self, other: &dyn AtomPayload, context: &mut Context) -> Result<bool> {
        match other.as_any().downcast_ref::<Self>() {
            Some(rhs) => self.equals(rhs, context),
            None => Ok(false),
        }
    }

    fn value_equal(&self, other: &dyn AtomPayload, context: &mut Context) -> Result<Truth> {
        match other.as_any().downcast_ref::<Self>() {
            Some(rhs) => Ok(truth_from_bool(self.equals(rhs, context)?)),
            None => Ok(Truth::False),
        }
    }

    fn as_any(&self) -> &dyn Any {
        self
    }
}

impl AtomPayload for Binary64Value {
    fn atom_storage(&self) -> Storage {
        self.storage()
    }

    fn clone_box(&self) -> Box<dyn AtomPayload> {
        Box::new(*self)
    }

    fn stored_eq(&self, other: &dyn AtomPayload, context: &mut Context) -> Result<bool> {
        match other.as_any().downcast_ref::<Self>() {
            Some(rhs) => self.equals(rhs, context),
            None => Ok(false),
        }
    }

    fn value_equal(&self, other: &dyn AtomPayload, context: &mut Context) -> Result<Truth> {
        match other.as_any().downcast_ref::<Self>() {
            Some(rhs) => Ok(truth_from_bool(self.equals(rhs, context)?)),
            None => Ok(Truth::False),
        }
    }

    fn as_any(&self) -> &dyn Any {
        self
    }
}

/// Implements [`AtomPayload`] for a payload type with a [`StorageCost`].
/// `$same` compares two stored forms, charged to the context, and `$different`
/// is the truth value that two different stored forms decide.
macro_rules! atom_payload {
    ($payload:ty, $same:path, $different:expr) => {
        impl AtomPayload for $payload {
            fn atom_storage(&self) -> Storage {
                StorageCost::storage(self)
            }

            fn clone_box(&self) -> Box<dyn AtomPayload> {
                Box::new(self.clone())
            }

            fn stored_eq(&self, other: &dyn AtomPayload, context: &mut Context) -> Result<bool> {
                match other.as_any().downcast_ref::<Self>() {
                    Some(rhs) => $same(self, rhs, context),
                    None => Ok(false),
                }
            }

            fn value_equal(&self, other: &dyn AtomPayload, context: &mut Context) -> Result<Truth> {
                match other.as_any().downcast_ref::<Self>() {
                    Some(rhs) => {
                        if $same(self, rhs, context)? {
                            Ok(Truth::True)
                        } else {
                            Ok($different)
                        }
                    }
                    None => Ok(Truth::False),
                }
            }

            fn as_any(&self) -> &dyn Any {
                self
            }
        }
    };
}

// A minimal polynomial with an index, and an evidence, each decide the value.
atom_payload!(RealAlgebraic, RealAlgebraic::equals, Truth::False);
atom_payload!(ComplexAlgebraic, same_complex, Truth::False);
atom_payload!(Evidence, same_evidence, Truth::False);

// The others hold terms, and different terms can have equal values.
atom_payload!(FunctionValue, FunctionValue::equals, Truth::Unknown);
atom_payload!(SeriesExpansion, SeriesExpansion::equals, Truth::Unknown);
atom_payload!(DivremAnswer, DivremAnswer::same_parts, Truth::Unknown);
atom_payload!(GcdexAnswer, GcdexAnswer::same_parts, Truth::Unknown);
atom_payload!(QueryAnswer, QueryAnswer::same_parts, Truth::Unknown);

/// Whether two complex algebraic numbers are equal, which always decides.
fn same_complex(
    left: &ComplexAlgebraic,
    right: &ComplexAlgebraic,
    context: &mut Context,
) -> Result<bool> {
    Ok(left.equals(right, context)? == Evidence::Proved)
}

/// Whether two evidence values are the same; charges one unit.
fn same_evidence(left: &Evidence, right: &Evidence, context: &mut Context) -> Result<bool> {
    context.charge(1)?;
    Ok(left == right)
}

/// A collection payload with the storage cost computed from its stored form
/// when it was made, so that no later reading of the cost walks the
/// collection.
#[derive(Clone, Debug)]
pub(super) struct Costed<C> {
    collection: C,
    storage: Storage,
}

impl<C: Collection> Costed<C> {
    /// `collection` with its cost, computed by one charged traversal.
    pub(super) fn new(collection: C, context: &mut Context) -> Result<Self> {
        let storage = collection::measure(&collection, context)?;
        Ok(Self {
            collection,
            storage,
        })
    }

    /// The collection payload.
    pub(super) const fn collection(&self) -> &C {
        &self.collection
    }
}

impl<C: Collection> AtomPayload for Costed<C> {
    fn atom_storage(&self) -> Storage {
        self.storage
    }

    fn clone_box(&self) -> Box<dyn AtomPayload> {
        Box::new(self.clone())
    }

    fn stored_eq(&self, other: &dyn AtomPayload, context: &mut Context) -> Result<bool> {
        match other.as_any().downcast_ref::<Self>() {
            Some(rhs) => self.collection.stored_equal(&rhs.collection, context),
            None => Ok(false),
        }
    }

    fn value_equal(&self, other: &dyn AtomPayload, context: &mut Context) -> Result<Truth> {
        match other.as_any().downcast_ref::<Self>() {
            Some(rhs) => self.collection.equal(&rhs.collection, context),
            None => Ok(Truth::False),
        }
    }

    fn as_any(&self) -> &dyn Any {
        self
    }
}
