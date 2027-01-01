//! Extensible static value-kind registry and reserved future slots.
//!
//! Every active constructible value kind has a static [`KindDescriptor`]
//! carrying its canonical registry name, 1-byte canonical wire tag in
//! `0x00..=0xBF`, release origin, and whether the input grammar accepts a
//! literal or constructor syntax. Four future value kinds (`quantity`, `date`,
//! `distribution`, and `geometry`) are pre-registered in [`RESERVED_SLOTS`] at
//! tags `0xC0..=0xC3` with no constructor entry point; any attempt to resolve
//! or construct a reserved slot fails with [`FaultKind::Unsupported`].
//!
//! Adding a new value kind (including test-only extension kinds) registers a
//! [`KindDescriptor`] without modifying a central enumeration of all value
//! variants and without global mutable state. The module follows the provable
//! Rust subset: explicit `while` index loops with at most one loop per helper,
//! no closures or iterator combinators, no interior mutability, no `static mut`,
//! and no `cfg` attributes outside test modules.

use crate::{Error, FaultKind, Result};

/// Minimum wire tag of the extension/future data-value partition (`0x60..=0xBF`).
const EXTENSION_TAG_MIN: u8 = 0x60;

/// Maximum wire tag of the data-value partition (`0x00..=0xBF`).
const DATA_TAG_MAX: u8 = 0xBF;

/// Canonical identifier of a value kind, keyed by its 1-byte wire tag.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct KindId {
    tag: u8,
}

impl KindId {
    /// Creates a `KindId` from a validated wire tag inside the crate.
    pub(crate) const fn from_tag_unchecked(tag: u8) -> Self {
        Self { tag }
    }

    /// Resolves a 1-byte wire tag in the built-in registry to its `KindId`.
    ///
    /// # Errors
    ///
    /// Returns `Fault(Unsupported)` for the four reserved non-constructible
    /// slot tags (`0xC0..=0xC3`), and `Fault(InvalidEncoding)` for any
    /// unassigned or non-data tag.
    pub fn from_tag(tag: u8) -> Result<Self> {
        let descriptor = resolve_constructible_tag(tag)?;
        Ok(descriptor.id())
    }

    /// Resolves a canonical registry name in the built-in registry to its
    /// `KindId`.
    ///
    /// # Errors
    ///
    /// Returns `Fault(Unsupported)` for the four reserved non-constructible
    /// names (`quantity`, `date`, `distribution`, `geometry`) and for any
    /// unregistered name.
    pub fn from_name(name: &str) -> Result<Self> {
        let descriptor = resolve_constructible_name(name)?;
        Ok(descriptor.id())
    }

    /// The canonical 1-byte wire tag of this value kind.
    #[must_use]
    pub const fn tag(self) -> u8 {
        self.tag
    }
}

/// Release origin of a registered constructible value kind.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum KindOrigin {
    /// Carried from releases 0.1 and 0.2 (wire tags `0x00..=0x24`).
    Existing0102,
    /// Introduced in release 0.3 (wire tags `0x40..=0x4F`).
    Release03,
    /// Registered as an extension kind in the future data-value partition
    /// (`0x60..=0xBF`) without modifying a central enumeration.
    Extension,
}

/// Static metadata entry for one constructible value kind.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KindDescriptor {
    name: &'static str,
    tag: u8,
    origin: KindOrigin,
    has_input_syntax: bool,
}

impl KindDescriptor {
    /// Private constructor for entries of the static built-in table.
    const fn builtin(
        name: &'static str,
        tag: u8,
        origin: KindOrigin,
        has_input_syntax: bool,
    ) -> Self {
        Self {
            name,
            tag,
            origin,
            has_input_syntax,
        }
    }

    /// Creates a validated descriptor for an extension value kind in the
    /// `0x60..=0xBF` partition without modifying any central enumeration.
    ///
    /// # Errors
    ///
    /// Returns `Fault(InvalidBinding)` if `name` is not a valid canonical kind
    /// name or collides with a built-in kind name; `Fault(Unsupported)` if
    /// `name` or `tag` names a reserved non-constructible slot (`0xC0..=0xC3`);
    /// and `Fault(InvalidEncoding)` if `tag` lies outside `0x60..=0xBF`.
    pub fn extension(name: &'static str, tag: u8, has_input_syntax: bool) -> Result<Self> {
        if !is_kind_name(name) {
            return Err(Error::new(
                FaultKind::InvalidBinding,
                None,
                "invalid value-kind registry name",
            ));
        }
        if find_reserved(name).is_some() || find_reserved_by_tag(tag).is_some() {
            return Err(Error::new(
                FaultKind::Unsupported,
                None,
                "reserved value-kind slot cannot be constructed",
            ));
        }
        if find_kind(name).is_some() {
            return Err(Error::new(
                FaultKind::InvalidBinding,
                None,
                "value-kind registry name is already registered",
            ));
        }
        if !(EXTENSION_TAG_MIN..=DATA_TAG_MAX).contains(&tag) {
            return Err(Error::new(
                FaultKind::InvalidEncoding,
                None,
                "extension value-kind tag must lie in 0x60..=0xBF",
            ));
        }
        Ok(Self {
            name,
            tag,
            origin: KindOrigin::Extension,
            has_input_syntax,
        })
    }

    /// The canonical identifier of this kind.
    #[must_use]
    pub const fn id(&self) -> KindId {
        KindId::from_tag_unchecked(self.tag)
    }

    /// The canonical registry name (lowercase ASCII letters, digits, and `-`).
    #[must_use]
    pub const fn name(&self) -> &'static str {
        self.name
    }

    /// The canonical 1-byte wire tag in `0x00..=0xBF`.
    #[must_use]
    pub const fn tag(&self) -> u8 {
        self.tag
    }

    /// The release origin of this value kind.
    #[must_use]
    pub const fn origin(&self) -> KindOrigin {
        self.origin
    }

    /// Whether the input grammar of release 0.3 has a literal or constructor
    /// syntax for this kind.
    #[must_use]
    pub const fn has_input_syntax(&self) -> bool {
        self.has_input_syntax
    }
}

/// Static metadata entry for one reserved non-constructible future value-kind
/// slot.
///
/// Reserved slots have no constructor entry point in release 0.3; any attempt
/// to construct or resolve one for construction fails with
/// [`FaultKind::Unsupported`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReservedSlot {
    name: &'static str,
    tag: u8,
    target_release: &'static str,
}

impl ReservedSlot {
    /// Private constructor for entries of [`RESERVED_SLOTS`].
    const fn new(name: &'static str, tag: u8, target_release: &'static str) -> Self {
        Self {
            name,
            tag,
            target_release,
        }
    }

    /// The reserved registry name.
    #[must_use]
    pub const fn name(&self) -> &'static str {
        self.name
    }

    /// The reserved 1-byte wire tag (`0xC0..=0xC3`).
    #[must_use]
    pub const fn tag(&self) -> u8 {
        self.tag
    }

    /// The planned release in which this slot becomes constructible.
    #[must_use]
    pub const fn target_release(&self) -> &'static str {
        self.target_release
    }
}

/// Partition classification of a 1-byte value-kind wire tag.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum TagClass {
    /// An active constructible value kind in the data-value partition.
    Active(KindDescriptor),
    /// A reserved non-constructible future slot (`0xC0..=0xC3`).
    Reserved(ReservedSlot),
    /// An unassigned or non-data byte in the 1-byte tag space.
    Unassigned,
}

/// Canonical descriptor for the `term` value kind (`0x00`).
pub const KIND_TERM: KindDescriptor =
    KindDescriptor::builtin("term", 0x00, KindOrigin::Existing0102, true);

/// Canonical descriptor for the unified `truth` value kind (`0x23`).
pub const KIND_TRUTH: KindDescriptor =
    KindDescriptor::builtin("truth", 0x23, KindOrigin::Existing0102, true);

/// Canonical descriptor for the `text` value kind (`0x44`).
pub const KIND_TEXT: KindDescriptor =
    KindDescriptor::builtin("text", 0x44, KindOrigin::Release03, true);

/// Canonical descriptor for the `list` value kind (`0x45`).
pub const KIND_LIST: KindDescriptor =
    KindDescriptor::builtin("list", 0x45, KindOrigin::Release03, true);

/// Canonical descriptor for the `tuple` value kind (`0x46`).
pub const KIND_TUPLE: KindDescriptor =
    KindDescriptor::builtin("tuple", 0x46, KindOrigin::Release03, true);

/// Canonical descriptor for the `record` value kind (`0x47`).
pub const KIND_RECORD: KindDescriptor =
    KindDescriptor::builtin("record", 0x47, KindOrigin::Release03, true);

/// Canonical descriptor for the `map` value kind (`0x48`).
pub const KIND_MAP: KindDescriptor =
    KindDescriptor::builtin("map", 0x48, KindOrigin::Release03, true);

/// Canonical descriptor for the `iterator` value kind (`0x49`).
pub const KIND_ITERATOR: KindDescriptor =
    KindDescriptor::builtin("iterator", 0x49, KindOrigin::Release03, false);

/// Canonical descriptor for the `user-function` value kind (`0x4A`).
pub const KIND_USER_FUNCTION: KindDescriptor =
    KindDescriptor::builtin("user-function", 0x4A, KindOrigin::Release03, true);

/// Canonical descriptor for the `program` value kind (`0x4B`).
pub const KIND_PROGRAM: KindDescriptor =
    KindDescriptor::builtin("program", 0x4B, KindOrigin::Release03, true);

/// Canonical descriptor for the finite `binary64` scalar value kind
/// (`0x4C`).
pub const KIND_BINARY64: KindDescriptor =
    KindDescriptor::builtin("binary64", 0x4C, KindOrigin::Release03, false);

/// Canonical descriptor for the `random-stream` value kind (`0x4D`).
pub const KIND_RANDOM_STREAM: KindDescriptor =
    KindDescriptor::builtin("random-stream", 0x4D, KindOrigin::Release03, false);

/// Canonical descriptor for the erased univariate `polynomial` value kind
/// (`0x4E`).
pub const KIND_POLYNOMIAL: KindDescriptor =
    KindDescriptor::builtin("polynomial", 0x4E, KindOrigin::Release03, false);

/// Static table of built-in constructible value kinds currently implemented in
/// kalyx: all 37 existing kinds from releases 0.1 and 0.2 (`0x00..=0x24`), the
/// 4 merged release 0.3 numerical kinds (`0x40..=0x43`), the 5 collection kinds
/// (`0x44..=0x48`), `iterator` (`0x49`), `user-function` (`0x4A`), `program`
/// (`0x4B`), `binary64` (`0x4C`), `random-stream` (`0x4D`), `polynomial`
/// (`0x4E`), and `assumption-scope` (`0x4F`). The grammar of the collection
/// literals is read by [`parse_literal`](crate::syntax::parse_literal), and that
/// of a scope by [`parse_scope`](crate::syntax::parse_scope).
///
/// There is no separate `boolean` kind: booleans are unified into `truth`
/// (`0x23`).
pub const VALUE_KINDS: [KindDescriptor; 53] = [
    KIND_TERM,
    KindDescriptor::builtin("divrem", 0x01, KindOrigin::Existing0102, false),
    KindDescriptor::builtin("gcdex", 0x02, KindOrigin::Existing0102, false),
    KindDescriptor::builtin("squarefree", 0x03, KindOrigin::Existing0102, false),
    KindDescriptor::builtin("roots", 0x04, KindOrigin::Existing0102, false),
    KindDescriptor::builtin("root-count", 0x05, KindOrigin::Existing0102, false),
    KindDescriptor::builtin("function-value", 0x06, KindOrigin::Existing0102, true),
    KindDescriptor::builtin("factorization", 0x07, KindOrigin::Existing0102, false),
    KindDescriptor::builtin("partial-fractions", 0x08, KindOrigin::Existing0102, false),
    KindDescriptor::builtin("rational-function", 0x09, KindOrigin::Existing0102, false),
    KindDescriptor::builtin("query", 0x0A, KindOrigin::Existing0102, false),
    KindDescriptor::builtin("multivariate-ring", 0x0B, KindOrigin::Existing0102, false),
    KindDescriptor::builtin(
        "multivariate-polynomial",
        0x0C,
        KindOrigin::Existing0102,
        false,
    ),
    KindDescriptor::builtin(
        "multivariate-division",
        0x0D,
        KindOrigin::Existing0102,
        false,
    ),
    KindDescriptor::builtin(
        "multivariate-factorization",
        0x0E,
        KindOrigin::Existing0102,
        false,
    ),
    KindDescriptor::builtin("series", 0x0F, KindOrigin::Existing0102, false),
    KindDescriptor::builtin("real-algebraic", 0x10, KindOrigin::Existing0102, true),
    KindDescriptor::builtin("complex-algebraic", 0x11, KindOrigin::Existing0102, true),
    KindDescriptor::builtin("complex-roots", 0x12, KindOrigin::Existing0102, false),
    KindDescriptor::builtin("real-set", 0x13, KindOrigin::Existing0102, true),
    KindDescriptor::builtin("relation", 0x14, KindOrigin::Existing0102, false),
    KindDescriptor::builtin("number-field", 0x15, KindOrigin::Existing0102, true),
    KindDescriptor::builtin("field-element", 0x16, KindOrigin::Existing0102, true),
    KindDescriptor::builtin("number", 0x17, KindOrigin::Existing0102, true),
    KindDescriptor::builtin("constant", 0x18, KindOrigin::Existing0102, true),
    KindDescriptor::builtin("algebraic-constant", 0x19, KindOrigin::Existing0102, true),
    KindDescriptor::builtin(
        "complex-algebraic-constant",
        0x1A,
        KindOrigin::Existing0102,
        true,
    ),
    KindDescriptor::builtin("symbol", 0x1B, KindOrigin::Existing0102, true),
    KindDescriptor::builtin("call", 0x1C, KindOrigin::Existing0102, true),
    KindDescriptor::builtin("piecewise", 0x1D, KindOrigin::Existing0102, true),
    KindDescriptor::builtin("formal-call", 0x1E, KindOrigin::Existing0102, true),
    KindDescriptor::builtin("power", 0x1F, KindOrigin::Existing0102, true),
    KindDescriptor::builtin("product", 0x20, KindOrigin::Existing0102, true),
    KindDescriptor::builtin("sum", 0x21, KindOrigin::Existing0102, true),
    KindDescriptor::builtin("condition", 0x22, KindOrigin::Existing0102, true),
    KIND_TRUTH,
    KindDescriptor::builtin("evidence", 0x24, KindOrigin::Existing0102, false),
    KindDescriptor::builtin("precision", 0x40, KindOrigin::Release03, false),
    KindDescriptor::builtin("real-ball", 0x41, KindOrigin::Release03, false),
    KindDescriptor::builtin("complex-ball", 0x42, KindOrigin::Release03, false),
    KindDescriptor::builtin("rounded-real", 0x43, KindOrigin::Release03, false),
    KIND_TEXT,
    KIND_LIST,
    KIND_TUPLE,
    KIND_RECORD,
    KIND_MAP,
    KIND_ITERATOR,
    KIND_USER_FUNCTION,
    KIND_PROGRAM,
    KIND_BINARY64,
    KIND_RANDOM_STREAM,
    KIND_POLYNOMIAL,
    KindDescriptor::builtin("assumption-scope", 0x4F, KindOrigin::Release03, true),
];

/// The four reserved non-constructible future value-kind slots (`0xC0..=0xC3`).
pub const RESERVED_SLOTS: [ReservedSlot; 4] = [
    ReservedSlot::new("quantity", 0xC0, "0.7"),
    ReservedSlot::new("date", 0xC1, "0.7"),
    ReservedSlot::new("distribution", 0xC2, "0.6"),
    ReservedSlot::new("geometry", 0xC3, "0.7"),
];

/// Whether `byte` is a lowercase ASCII letter `a..=z`.
const fn is_ascii_lower(byte: u8) -> bool {
    byte >= b'a' && byte <= b'z'
}

/// Whether `byte` is an ASCII decimal digit `0..=9`.
const fn is_ascii_digit(byte: u8) -> bool {
    byte >= b'0' && byte <= b'9'
}

/// Whether `left` and `right` contain the exact same bytes.
fn bytes_equal(left: &[u8], right: &[u8]) -> bool {
    if left.len() != right.len() {
        return false;
    }
    bytes_equal_same_len(left, right)
}

/// Bytewise equality for two slices known to have equal length.
fn bytes_equal_same_len(left: &[u8], right: &[u8]) -> bool {
    let mut index = 0_usize;
    while index < left.len() {
        if left[index] != right[index] {
            return false;
        }
        index += 1;
    }
    true
}

/// Whether all tail bytes of a canonical kind name are lowercase ASCII letters,
/// decimal digits, or `-`.
fn valid_kind_name_tail(bytes: &[u8]) -> bool {
    let mut index = 1_usize;
    while index < bytes.len() {
        let byte = bytes[index];
        if !(is_ascii_lower(byte) || is_ascii_digit(byte) || byte == b'-') {
            return false;
        }
        index += 1;
    }
    true
}

/// Whether `name` is a valid canonical value-kind registry name: non-empty,
/// starting with a lowercase ASCII letter, followed by lowercase ASCII letters,
/// digits, or `-`.
#[must_use]
pub fn is_kind_name(name: &str) -> bool {
    let bytes = name.as_bytes();
    if bytes.is_empty() || !is_ascii_lower(bytes[0]) {
        return false;
    }
    valid_kind_name_tail(bytes)
}

/// Looks up an active constructible kind in [`VALUE_KINDS`] by canonical name.
#[must_use]
pub fn find_kind(name: &str) -> Option<KindDescriptor> {
    find_kind_in_slice(&VALUE_KINDS, name)
}

/// Looks up an active constructible kind in `entries` by canonical name.
fn find_kind_in_slice(entries: &[KindDescriptor], name: &str) -> Option<KindDescriptor> {
    let target = name.as_bytes();
    let mut index = 0_usize;
    while index < entries.len() {
        if bytes_equal(entries[index].name.as_bytes(), target) {
            return Some(entries[index]);
        }
        index += 1;
    }
    None
}

/// Looks up an active constructible kind in [`VALUE_KINDS`] by 1-byte wire tag.
#[must_use]
pub fn find_kind_by_tag(tag: u8) -> Option<KindDescriptor> {
    find_kind_by_tag_in_slice(&VALUE_KINDS, tag)
}

/// Looks up an active constructible kind in `entries` by 1-byte wire tag.
fn find_kind_by_tag_in_slice(entries: &[KindDescriptor], tag: u8) -> Option<KindDescriptor> {
    let mut index = 0_usize;
    while index < entries.len() {
        if entries[index].tag == tag {
            return Some(entries[index]);
        }
        index += 1;
    }
    None
}

/// Looks up a reserved non-constructible slot in [`RESERVED_SLOTS`] by name.
#[must_use]
pub fn find_reserved(name: &str) -> Option<ReservedSlot> {
    let target = name.as_bytes();
    let mut index = 0_usize;
    while index < RESERVED_SLOTS.len() {
        if bytes_equal(RESERVED_SLOTS[index].name.as_bytes(), target) {
            return Some(RESERVED_SLOTS[index]);
        }
        index += 1;
    }
    None
}

/// Looks up a reserved non-constructible slot in [`RESERVED_SLOTS`] by 1-byte
/// wire tag.
#[must_use]
pub fn find_reserved_by_tag(tag: u8) -> Option<ReservedSlot> {
    let mut index = 0_usize;
    while index < RESERVED_SLOTS.len() {
        if RESERVED_SLOTS[index].tag == tag {
            return Some(RESERVED_SLOTS[index]);
        }
        index += 1;
    }
    None
}

/// Classifies a 1-byte wire tag into an active constructible kind, a reserved
/// non-constructible slot, or an unassigned tag.
#[must_use]
pub fn classify_tag(tag: u8) -> TagClass {
    match find_kind_by_tag(tag) {
        Some(descriptor) => TagClass::Active(descriptor),
        None => match find_reserved_by_tag(tag) {
            Some(slot) => TagClass::Reserved(slot),
            None => TagClass::Unassigned,
        },
    }
}

/// Resolves a 1-byte wire tag at the construction or decoding boundary.
///
/// # Errors
///
/// Returns `Fault(Unsupported)` for the four reserved non-constructible slots
/// (`0xC0..=0xC3`), and `Fault(InvalidEncoding)` for any unassigned or
/// non-data tag.
pub fn resolve_constructible_tag(tag: u8) -> Result<KindDescriptor> {
    match classify_tag(tag) {
        TagClass::Active(descriptor) => Ok(descriptor),
        TagClass::Reserved(_) => Err(Error::new(
            FaultKind::Unsupported,
            None,
            "reserved value-kind slot is not constructible in this release",
        )),
        TagClass::Unassigned => Err(Error::new(
            FaultKind::InvalidEncoding,
            None,
            "unassigned value-kind wire tag",
        )),
    }
}

/// Resolves a canonical value-kind name at the construction boundary.
///
/// # Errors
///
/// Returns `Fault(Unsupported)` for the four reserved non-constructible slots
/// (`quantity`, `date`, `distribution`, `geometry`) and for any unknown name.
pub fn resolve_constructible_name(name: &str) -> Result<KindDescriptor> {
    match find_kind(name) {
        Some(descriptor) => Ok(descriptor),
        None => match find_reserved(name) {
            Some(_) => Err(Error::new(
                FaultKind::Unsupported,
                None,
                "reserved value-kind slot is not constructible in this release",
            )),
            None => Err(Error::new(
                FaultKind::Unsupported,
                None,
                "unknown value-kind registry name",
            )),
        },
    }
}

/// A local, non-global registry view combining the static built-in table
/// [`VALUE_KINDS`] with zero or more caller-registered extension
/// [`KindDescriptor`]s in the `0x60..=0xBF` partition.
///
/// Registering an extension modifies no central enumeration and uses no global
/// mutable state, lock, or hash table.
#[derive(Clone, Debug, Default)]
pub struct KindRegistry {
    extensions: Vec<KindDescriptor>,
}

impl KindRegistry {
    /// Creates a registry containing only the built-in kinds in [`VALUE_KINDS`]
    /// and the reserved slots in [`RESERVED_SLOTS`].
    #[must_use]
    pub const fn new() -> Self {
        Self {
            extensions: Vec::new(),
        }
    }

    /// Registers an additional extension [`KindDescriptor`] without modifying
    /// any central enumeration.
    ///
    /// # Errors
    ///
    /// Returns `Fault(Unsupported)` if `descriptor` names or tags a reserved
    /// slot; `Fault(InvalidEncoding)` if its origin is not
    /// [`KindOrigin::Extension`] or its tag lies outside `0x60..=0xBF`; and
    /// `Fault(InvalidBinding)` if its name or tag duplicates an existing
    /// built-in or extension entry.
    pub fn register_extension(&mut self, descriptor: KindDescriptor) -> Result<()> {
        if find_reserved(descriptor.name).is_some()
            || find_reserved_by_tag(descriptor.tag).is_some()
        {
            return Err(Error::new(
                FaultKind::Unsupported,
                None,
                "reserved value-kind slot cannot be registered as constructible",
            ));
        }
        match descriptor.origin {
            KindOrigin::Extension => {}
            KindOrigin::Existing0102 | KindOrigin::Release03 => {
                return Err(Error::new(
                    FaultKind::InvalidEncoding,
                    None,
                    "only extension descriptors may be registered dynamically",
                ));
            }
        }
        if !(EXTENSION_TAG_MIN..=DATA_TAG_MAX).contains(&descriptor.tag) {
            return Err(Error::new(
                FaultKind::InvalidEncoding,
                None,
                "extension value-kind tag must lie in 0x60..=0xBF",
            ));
        }
        if find_kind(descriptor.name).is_some()
            || find_kind_in_slice(&self.extensions, descriptor.name).is_some()
            || find_kind_by_tag(descriptor.tag).is_some()
            || find_kind_by_tag_in_slice(&self.extensions, descriptor.tag).is_some()
        {
            return Err(Error::new(
                FaultKind::InvalidBinding,
                None,
                "duplicate value-kind name or wire tag",
            ));
        }
        self.extensions.push(descriptor);
        Ok(())
    }

    /// The number of active constructible kinds known to this registry (the
    /// built-in table plus registered extensions).
    #[must_use]
    pub fn active_count(&self) -> usize {
        VALUE_KINDS.len() + self.extensions.len()
    }

    /// Looks up a constructible kind by canonical name across both built-in
    /// kinds and registered extensions.
    #[must_use]
    pub fn find_kind(&self, name: &str) -> Option<KindDescriptor> {
        match find_kind(name) {
            Some(descriptor) => Some(descriptor),
            None => find_kind_in_slice(&self.extensions, name),
        }
    }

    /// Looks up a constructible kind by 1-byte wire tag across both built-in
    /// kinds and registered extensions.
    #[must_use]
    pub fn find_kind_by_tag(&self, tag: u8) -> Option<KindDescriptor> {
        match find_kind_by_tag(tag) {
            Some(descriptor) => Some(descriptor),
            None => find_kind_by_tag_in_slice(&self.extensions, tag),
        }
    }

    /// Classifies a 1-byte wire tag against built-in kinds, registered
    /// extensions, and [`RESERVED_SLOTS`].
    #[must_use]
    pub fn classify_tag(&self, tag: u8) -> TagClass {
        match self.find_kind_by_tag(tag) {
            Some(descriptor) => TagClass::Active(descriptor),
            None => match find_reserved_by_tag(tag) {
                Some(slot) => TagClass::Reserved(slot),
                None => TagClass::Unassigned,
            },
        }
    }

    /// Resolves a 1-byte wire tag against built-in kinds, registered
    /// extensions, and [`RESERVED_SLOTS`].
    ///
    /// # Errors
    ///
    /// Returns `Fault(Unsupported)` for reserved slots and
    /// `Fault(InvalidEncoding)` for unassigned tags.
    pub fn resolve_constructible_tag(&self, tag: u8) -> Result<KindDescriptor> {
        match self.classify_tag(tag) {
            TagClass::Active(descriptor) => Ok(descriptor),
            TagClass::Reserved(_) => Err(Error::new(
                FaultKind::Unsupported,
                None,
                "reserved value-kind slot is not constructible in this release",
            )),
            TagClass::Unassigned => Err(Error::new(
                FaultKind::InvalidEncoding,
                None,
                "unassigned value-kind wire tag",
            )),
        }
    }

    /// Resolves a canonical kind name against built-in kinds, registered
    /// extensions, and [`RESERVED_SLOTS`].
    ///
    /// # Errors
    ///
    /// Returns `Fault(Unsupported)` for reserved slots and unknown names.
    pub fn resolve_constructible_name(&self, name: &str) -> Result<KindDescriptor> {
        match self.find_kind(name) {
            Some(descriptor) => Ok(descriptor),
            None => match find_reserved(name) {
                Some(_) => Err(Error::new(
                    FaultKind::Unsupported,
                    None,
                    "reserved value-kind slot is not constructible in this release",
                )),
                None => Err(Error::new(
                    FaultKind::Unsupported,
                    None,
                    "unknown value-kind registry name",
                )),
            },
        }
    }
}
