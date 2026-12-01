//! The ring $\mathbb{Z}$ of integers as a coefficient ring: the zero-sized
//! parent [`Integers`], whose elements are the library's [`Integer`]s.
//!
//! The ring operations are those of [`Integer`], with their checks and
//! charges. The integers are not a field, so they implement the two
//! result-state subtraits instead of `CoefficientField`: exact division,
//! which gives the quotient or `Inexact`, and the inverse of a unit, which
//! gives the inverse of $\pm 1$ or `NonUnit` with the absolute value of any
//! other nonzero integer. The rules are stated in the component contract,
//! `docs/components/numbers/contract.md`.

use std::convert::Infallible;

use crate::coefficient::{
    CoefficientRing, ExactDivision, RingInverse, RingQuotient, UnitInverse, ZeroTest, sealed,
};
use crate::context::{Storage, StorageCost};
use crate::number::{ExactQuotient, Integer};
use crate::{Context, Error, FaultKind, LimitField, Result};

/// The ring $\mathbb{Z}$ of integers, whose elements are the [`Integer`]s.
///
/// Each integer is its own canonical form, and the integers have no parent
/// value: `Integers` is zero-sized and only receives the methods, so
/// [`same_parent`](CoefficientRing::same_parent) is always `true`. The zero
/// test is structural and always decides, so its reason type is
/// [`Infallible`]. The ring operations are those of [`Integer`], with the
/// same checks and charges; [`zero`](CoefficientRing::zero),
/// [`one`](CoefficientRing::one) and
/// [`from_integer`](CoefficientRing::from_integer) check the bits of the new
/// element and charge one unit each. [`measure`](CoefficientRing::measure)
/// is the storage cost of an integer, one node and $\lvert z \rvert + 4$
/// bytes for $z$.
///
/// ```
/// use kalyx::coefficient::{ExactDivision, Integers, RingInverse, RingQuotient, UnitInverse};
/// use kalyx::context::CancelFlag;
/// use kalyx::number::Integer;
/// use kalyx::{Context, Limits};
///
/// let mut context = Context::new(Limits::new(), CancelFlag::new());
/// let twelve = Integer::from(12_i64);
/// assert_eq!(
///     Integers.exact_divide(&twelve, &Integer::from(4_i64), &mut context)?,
///     RingQuotient::Quotient(Integer::from(3_i64))
/// );
/// assert_eq!(
///     Integers.exact_divide(&twelve, &Integer::from(5_i64), &mut context)?,
///     RingQuotient::Inexact
/// );
/// assert_eq!(
///     Integers.unit_inverse(&Integer::from(-1_i64), &mut context)?,
///     RingInverse::Inverse(Integer::from(-1_i64))
/// );
/// assert_eq!(
///     Integers.unit_inverse(&Integer::from(-6_i64), &mut context)?,
///     RingInverse::NonUnit(Integer::from(6_i64))
/// );
/// # Ok::<(), kalyx::Error>(())
/// ```
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Integers;

impl sealed::Sealed for Integers {}

/// The work units charged for a new element of [`Integers`] and for the
/// inverse of a unit.
const ELEMENT_CHARGE: u64 = 1;

/// Checks `bits` against `max_integer_bits`, then charges one unit. The
/// caller builds the element only afterwards.
fn admit_element(bits: u64, context: &mut Context) -> Result<()> {
    context.check(LimitField::IntegerBits, bits)?;
    context.charge(ELEMENT_CHARGE)
}

/// The fault of a zero divisor or a zero element to invert.
fn division_by_zero() -> Error {
    Error::new(FaultKind::DivisionByZero, None, "division by zero")
}

impl CoefficientRing for Integers {
    type Element = Integer;
    type Undecided = Infallible;

    /// Always `true`, without a charge.
    fn same_parent(&self, _other: &Self, _context: &mut Context) -> Result<bool> {
        Ok(true)
    }

    /// 0.
    fn zero(&self, context: &mut Context) -> Result<Integer> {
        admit_element(0, context)?;
        Ok(Integer::from(0_i64))
    }

    /// 1.
    fn one(&self, context: &mut Context) -> Result<Integer> {
        admit_element(1, context)?;
        Ok(Integer::from(1_i64))
    }

    /// $n$ itself.
    fn from_integer(&self, n: &Integer, context: &mut Context) -> Result<Integer> {
        admit_element(n.bits(), context)?;
        Ok(n.clone())
    }

    fn negate(&self, a: &Integer, context: &mut Context) -> Result<Integer> {
        a.negate(context)
    }

    fn add(&self, a: &Integer, b: &Integer, context: &mut Context) -> Result<Integer> {
        a.add(b, context)
    }

    fn subtract(&self, a: &Integer, b: &Integer, context: &mut Context) -> Result<Integer> {
        a.subtract(b, context)
    }

    fn multiply(&self, a: &Integer, b: &Integer, context: &mut Context) -> Result<Integer> {
        a.multiply(b, context)
    }

    /// [`ZeroTest::Zero`] exactly for 0, otherwise [`ZeroTest::Nonzero`],
    /// without a charge.
    fn zero_test(&self, a: &Integer, _context: &mut Context) -> Result<ZeroTest<Infallible>> {
        if a.is_zero() {
            Ok(ZeroTest::Zero)
        } else {
            Ok(ZeroTest::Nonzero)
        }
    }

    /// One node and $\lvert z \rvert + 4$ bytes for $z$, saturating at
    /// `u64::MAX`.
    fn measure(&self, a: &Integer) -> Storage {
        a.storage()
    }
}

impl ExactDivision for Integers {
    /// The quotient $a / b$ when $b$ divides $a$, and otherwise
    /// [`RingQuotient::Inexact`], with the checks and charges of
    /// [`Integer::exact_quotient`]: a zero divisor fails first, then the
    /// bound $\max(\lvert a \rvert, \lvert b \rvert)$ is checked, then the
    /// division is charged.
    fn exact_divide(
        &self,
        a: &Integer,
        b: &Integer,
        context: &mut Context,
    ) -> Result<RingQuotient<Integer>> {
        if b.is_zero() {
            return Err(division_by_zero());
        }
        match a.exact_quotient(b, context)? {
            ExactQuotient::Quotient(quotient) => Ok(RingQuotient::Quotient(quotient)),
            ExactQuotient::NotDivisible => Ok(RingQuotient::Inexact),
        }
    }
}

impl UnitInverse for Integers {
    /// The units of $\mathbb{Z}$ are $1$ and $-1$, each its own inverse;
    /// every other nonzero integer $a$ is not a unit, shown by the divisor
    /// $\lvert a \rvert \ge 2$. Zero fails first; then the bits of $a$ are
    /// checked against `max_integer_bits` and one unit is charged, and a
    /// non-unit pays for its absolute value as [`Integer::absolute`] does.
    fn unit_inverse(&self, a: &Integer, context: &mut Context) -> Result<RingInverse<Integer>> {
        if a.is_zero() {
            return Err(division_by_zero());
        }
        admit_element(a.bits(), context)?;
        if a.bits() == 1 {
            Ok(RingInverse::Inverse(a.clone()))
        } else {
            Ok(RingInverse::NonUnit(a.absolute(context)?))
        }
    }
}
