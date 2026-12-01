//! The maps between the coefficient structures: the total maps
//! $n \mapsto n \cdot 1$ of the integers into a ring, [`IntegerEmbedding`],
//! and the partial reduction of the rationals into a prime field,
//! [`RationalReduction`].
//!
//! A ring homomorphism out of $\mathbb{Z}$ is unique, so the map of the
//! integers into a ring is its `from_integer`, with its checks and charges,
//! and the parallel paths from the integers agree: the integers into
//! $\mathbb F_p$ through the rationals give the map of the integers into
//! $\mathbb F_p$. A map holds its target parent and never fails for an
//! element outside its domain, which is the result state
//! [`MapResult::NotInDomain`]. The rules are stated in the component
//! contract, `docs/components/numbers/contract.md`.

use crate::coefficient::{
    CoefficientField, CoefficientMap, CoefficientRing, Integers, MapResult, PrimeField,
    PrimeResidue, Rationals, ZeroTest, sealed,
};
use crate::number::{Integer, Rational};
use crate::{Context, Result};

/// The total map $n \mapsto n \cdot 1$ of the integers into the ring `K`,
/// for every coefficient ring `K`, such as the integers themselves, the
/// rationals, a prime field or a residue ring.
///
/// The image of $n$ is [`from_integer`](CoefficientRing::from_integer) of
/// the target, with its checks and charges; the map is always
/// [`MapResult::Mapped`].
///
/// ```
/// use kalyx::coefficient::{CoefficientMap, IntegerEmbedding, MapResult, PrimeField};
/// use kalyx::context::CancelFlag;
/// use kalyx::number::Integer;
/// use kalyx::{Context, Limits};
///
/// let mut context = Context::new(Limits::new(), CancelFlag::new());
/// let into_f7 = IntegerEmbedding::new(PrimeField::new(7, &mut context)?);
/// match into_f7.map(&Integer::from(-1_i64), &mut context)? {
///     MapResult::Mapped(image) => assert_eq!(image.value(), 6),
///     _ => unreachable!("the map of the integers is total"),
/// }
/// # Ok::<(), kalyx::Error>(())
/// ```
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct IntegerEmbedding<K> {
    target: K,
}

impl<K: CoefficientRing> IntegerEmbedding<K> {
    /// The map of the integers into `target`.
    #[must_use]
    pub const fn new(target: K) -> Self {
        Self { target }
    }
}

impl<K: CoefficientRing> sealed::Sealed for IntegerEmbedding<K> {}

impl<K: CoefficientRing> CoefficientMap for IntegerEmbedding<K> {
    type Source = Integers;
    type Target = K;

    fn source(&self) -> &Integers {
        &Integers
    }

    fn target(&self) -> &K {
        &self.target
    }

    /// `from_integer` of the target, always mapped.
    fn map(&self, a: &Integer, context: &mut Context) -> Result<MapResult<K::Element>> {
        let image = self.target.from_integer(a, context)?;
        Ok(MapResult::Mapped(image))
    }
}

/// The partial reduction $\mathbb{Q} \to \mathbb F_p$: a rational $a/b$ in
/// lowest terms whose denominator $p$ does not divide maps to $a b^{-1}$,
/// and any other rational is [`MapResult::NotInDomain`].
///
/// The map reduces the denominator with
/// [`from_integer`](CoefficientRing::from_integer) of the field and tests it
/// for zero; only for a nonzero reduced denominator does it reduce the
/// numerator, invert the denominator and multiply, with the checks and
/// charges of those operations. A rational outside the domain is a result
/// state, never `OutsideDomain`, and keeps the charges of the reduction and
/// the zero test.
///
/// ```
/// use kalyx::coefficient::{CoefficientMap, MapResult, PrimeField, RationalReduction};
/// use kalyx::context::CancelFlag;
/// use kalyx::number::{Integer, Rational};
/// use kalyx::{Context, Limits};
///
/// let mut context = Context::new(Limits::new(), CancelFlag::new());
/// let into_f7 = RationalReduction::new(PrimeField::new(7, &mut context)?);
/// let half = Rational::new(Integer::from(1_i64), Integer::from(2_i64), &mut context)?;
/// match into_f7.map(&half, &mut context)? {
///     MapResult::Mapped(image) => assert_eq!(image.value(), 4),
///     _ => unreachable!("2 is a unit modulo 7"),
/// }
/// let seventh = Rational::new(Integer::from(1_i64), Integer::from(7_i64), &mut context)?;
/// assert!(matches!(into_f7.map(&seventh, &mut context)?, MapResult::NotInDomain));
/// # Ok::<(), kalyx::Error>(())
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct RationalReduction {
    target: PrimeField,
}

impl RationalReduction {
    /// The reduction of the rationals into `target`.
    #[must_use]
    pub const fn new(target: PrimeField) -> Self {
        Self { target }
    }
}

impl sealed::Sealed for RationalReduction {}

impl CoefficientMap for RationalReduction {
    type Source = Rationals;
    type Target = PrimeField;

    fn source(&self) -> &Rationals {
        &Rationals
    }

    fn target(&self) -> &PrimeField {
        &self.target
    }

    /// $a b^{-1}$ in $\mathbb F_p$ when $p \nmid b$, and otherwise
    /// [`MapResult::NotInDomain`].
    fn map(&self, a: &Rational, context: &mut Context) -> Result<MapResult<PrimeResidue>> {
        let denominator = self.target.from_integer(a.denominator(), context)?;
        match self.target.zero_test(&denominator, context)? {
            ZeroTest::Zero => Ok(MapResult::NotInDomain),
            ZeroTest::Nonzero | ZeroTest::Undecided(_) => {
                let numerator = self.target.from_integer(a.numerator(), context)?;
                let inverse = self.target.inverse(&denominator, context)?;
                let image = self.target.multiply(&numerator, &inverse, context)?;
                Ok(MapResult::Mapped(image))
            }
        }
    }
}
