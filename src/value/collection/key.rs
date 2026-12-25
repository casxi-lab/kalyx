//! The keys of records and maps: identifier strings and typed [`MapKey`]s.
//!
//! The traversals of the `tree` module reach a key only through the
//! crate-internal trait `Key`, its logical bytes, its order and its copy, so
//! they contain no operation of the integers that a map key may hold.

use std::cmp::Ordering;

use crate::context::StorageCost;
use crate::number::Integer;
use crate::term::{continues_name, starts_name};
use crate::{Error, FaultKind, Result, Truth};

/// What the collection trees need of the keys of records and maps.
pub(crate) trait Key: Sized {
    /// The logical bytes $b(k)$ that the key adds to the storage cost of its
    /// container; they also bound the work of a comparison.
    fn logical_bytes(&self) -> u64;
    /// The total order of the keys of one container.
    fn order(&self, other: &Self) -> Ordering;
    /// An uncharged copy; callers charge first.
    fn copy(&self) -> Self;
}

/// A record key costs its UTF-8 bytes and is ordered by them.
impl Key for String {
    fn logical_bytes(&self) -> u64 {
        self.len() as u64
    }

    fn order(&self, other: &Self) -> Ordering {
        self.cmp(other)
    }

    fn copy(&self) -> Self {
        self.clone()
    }
}

/// A typed key of a [`Map`](super::Map).
///
/// The derived order is the total order of map keys: every truth key comes
/// before every integer key, and every integer key before every text key;
/// truth keys are ordered `false` before `true`, integer keys by their value
/// and text keys by their UTF-8 bytes. Text is not normalized, so a
/// precomposed and a decomposed character make different keys. Keys of
/// different kinds are never equal: the integer 1, the text `1` and `true`
/// are three keys.
///
/// ```
/// use kalyx::number::Integer;
/// use kalyx::value::MapKey;
///
/// let one = MapKey::Integer(Integer::from(1_i64));
/// let text = MapKey::Text("1".to_owned());
/// assert!(MapKey::Bool(true) < one && one < text);
/// ```
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[non_exhaustive]
pub enum MapKey {
    /// A definite truth value. The key adds 1 byte.
    Bool(bool),
    /// An integer $z$ of any size. The key adds $\lvert z \rvert + 4$ bytes,
    /// where $\lvert z \rvert$ is the bit length of $z$, the bytes that $z$
    /// costs as a value.
    Integer(Integer),
    /// A string. The key adds its UTF-8 bytes.
    Text(String),
}

impl MapKey {
    /// The key of a truth value.
    ///
    /// # Errors
    ///
    /// `Fault(Unsupported)` for [`Truth::Unknown`], which determines no key.
    pub fn from_truth(value: Truth) -> Result<Self> {
        match value {
            Truth::False => Ok(Self::Bool(false)),
            Truth::True => Ok(Self::Bool(true)),
            Truth::Unknown => Err(Error::new(
                FaultKind::Unsupported,
                None,
                "an unknown truth value is not a map key",
            )),
        }
    }
}

impl Key for MapKey {
    fn logical_bytes(&self) -> u64 {
        match self {
            Self::Bool(_) => 1,
            Self::Integer(integer) => integer.storage().bytes,
            Self::Text(text) => text.len() as u64,
        }
    }

    fn order(&self, other: &Self) -> Ordering {
        self.cmp(other)
    }

    fn copy(&self) -> Self {
        self.clone()
    }
}

/// Whether `name` is an identifier: an ASCII letter or `_`, followed by ASCII
/// letters, digits and `_`. The names that the term core reserves for
/// constants are identifiers as well.
pub(super) fn is_identifier(name: &str) -> bool {
    let bytes = name.as_bytes();
    if bytes.is_empty() || !starts_name(bytes[0]) {
        return false;
    }
    continues_identifier(bytes)
}

/// Whether every byte after the first continues an identifier.
fn continues_identifier(bytes: &[u8]) -> bool {
    let mut index = 1;
    while index < bytes.len() {
        if !continues_name(bytes[index]) {
            return false;
        }
        index += 1;
    }
    true
}
