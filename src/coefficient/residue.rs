//! The residue rings $\mathbb{Z}/n$ as coefficient rings: the parent
//! [`ResidueRing`], which holds its modulus $n \ge 1$, and its elements, the
//! least nonnegative residues $0 \le a \lt n$ as [`Integer`]s.
//!
//! A residue at or above $n$, or a negative one, can belong only to another
//! ring and fails with `Fault(OutsideDomain)` before any check or charge, as
//! in the prime fields. Each operation then checks the bits of its work
//! against `max_integer_bits`, charges, and only then computes, on one path
//! under every limit: zero, one, a negation, a sum and a difference never
//! leave the $\lvert n \rvert$ bits of the modulus, a product needs
//! $\lvert a \rvert + \lvert b \rvert$ bits before its remainder, and the
//! image of an integer $m$ needs $\max(\lvert m \rvert, \lvert n \rvert)$.
//! The residues are computed by crate-internal functions of the integer
//! kernel, which take no context, and the new residue is admitted by its
//! storage cost as an integer result is. The ring is not a field, so it implements the
//! result-state subtrait of the inverse of a unit instead of
//! `CoefficientField`. The rules are stated in the component contract,
//! `docs/components/numbers/contract.md`.

use std::convert::Infallible;

use crate::coefficient::{CoefficientRing, RingInverse, UnitInverse, ZeroTest, sealed};
use crate::context::{Storage, StorageCost};
use crate::number::{
    Integer, ModularInverse, modular_inverse, residue_difference, residue_product,
    residue_remainder, residue_sum, words,
};
use crate::{Context, Error, FaultKind, LimitField, LimitScope, Result};

/// The residue ring $\mathbb{Z}/n$ of a modulus $n \ge 1$, whose elements
/// are the least nonnegative residues $0 \le a \lt n$, as [`Integer`]s.
///
/// A residue ring is built only by [`ResidueRing::new`], which rejects a
/// modulus $n \le 0$. $\mathbb{Z}/1$ is the zero ring, in which $0 = 1$ is a
/// unit with the inverse 0. Two residue rings are the same parent exactly
/// when their moduli are equal, which the derived `PartialEq`, `Eq` and
/// `Hash` and [`same_parent`](CoefficientRing::same_parent) compare;
/// $\mathbb{Z}/p$ and the prime field $\mathbb F_p$ are different parents.
/// The zero test is structural and always decides, so its reason type is
/// [`Infallible`]. A residue $a$ is a unit exactly when $\gcd(a, n) = 1$.
///
/// ```
/// use kalyx::coefficient::{CoefficientRing, ResidueRing, RingInverse, UnitInverse};
/// use kalyx::context::{CancelFlag, Storage};
/// use kalyx::number::Integer;
/// use kalyx::{Context, ErrorKind, FaultKind, Limits};
///
/// let mut context = Context::new(Limits::new(), CancelFlag::new());
/// let z9 = ResidueRing::new(&Integer::from(9_i64), &mut context)?;
/// let two = z9.from_integer(&Integer::from(11_i64), &mut context)?;
/// assert_eq!(two, Integer::from(2_i64));
/// assert_eq!(
///     z9.unit_inverse(&two, &mut context)?,
///     RingInverse::Inverse(Integer::from(5_i64))
/// );
/// let three = z9.from_integer(&Integer::from(3_i64), &mut context)?;
/// assert_eq!(
///     z9.unit_inverse(&three, &mut context)?,
///     RingInverse::NonUnit(Integer::from(3_i64))
/// );
/// let six = z9.multiply(&two, &three, &mut context)?;
/// // The residue 6 costs one node and |6| + 4 = 7 bytes.
/// assert_eq!(z9.measure(&six), Storage::new(1, 7));
/// let error = ResidueRing::new(&Integer::from(0_i64), &mut context).unwrap_err();
/// assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
/// # Ok::<(), kalyx::Error>(())
/// ```
///
/// Its field is private, so a residue ring cannot be built from a modulus
/// that the constructor did not check:
///
/// ```compile_fail,E0451
/// use kalyx::coefficient::ResidueRing;
/// use kalyx::number::Integer;
///
/// let zero = ResidueRing { n: Integer::from(0_i64) };
/// ```
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ResidueRing {
    // Invariant: n >= 1.
    n: Integer,
}

impl sealed::Sealed for ResidueRing {}

/// The work units charged for zero, one and the parent's copy of its
/// modulus.
const ELEMENT_CHARGE: u64 = 1;

/// The fault of a modulus that is not positive.
fn non_positive_modulus() -> Error {
    Error::new(
        FaultKind::OutsideDomain,
        None,
        "the modulus of a residue ring is not positive",
    )
}

/// The fault of a zero element to invert in a ring other than the zero ring.
fn division_by_zero() -> Error {
    Error::new(FaultKind::DivisionByZero, None, "division by zero")
}

impl ResidueRing {
    /// The residue ring $\mathbb{Z}/n$ of the modulus `n`.
    ///
    /// A modulus $n \le 0$ fails before any check or charge. Otherwise the
    /// bits of $n$ are checked against `max_integer_bits` and one unit is
    /// charged for the copy of the modulus that the ring holds.
    ///
    /// # Errors
    ///
    /// `Fault(OutsideDomain)` when $n \le 0$; otherwise the limits and
    /// request failures of the context.
    pub fn new(n: &Integer, context: &mut Context) -> Result<Self> {
        if !n.is_positive() {
            return Err(non_positive_modulus());
        }
        context.check(LimitField::IntegerBits, n.bits())?;
        context.charge(ELEMENT_CHARGE)?;
        Ok(Self { n: n.clone() })
    }

    /// The modulus $n$.
    #[must_use]
    pub const fn modulus(&self) -> &Integer {
        &self.n
    }

    /// Whether this is the zero ring $\mathbb{Z}/1$.
    fn is_zero_ring(&self) -> bool {
        self.n.bits() == 1
    }

    /// Fails with `Fault(OutsideDomain)` unless $0 \le a \lt n$: a residue
    /// outside that range belongs to another ring.
    fn residue(&self, a: &Integer) -> Result<()> {
        if a.is_negative() || *a >= self.n {
            Err(Error::new(
                FaultKind::OutsideDomain,
                None,
                "a residue outside the range of the residue ring",
            ))
        } else {
            Ok(())
        }
    }

    /// The machine words $W(n)$ of the modulus.
    fn modulus_words(&self) -> u64 {
        words(self.n.bits())
    }

    /// Checks `bits` against `max_integer_bits`, then charges `units`.
    fn admit(bits: u64, units: u64, context: &mut Context) -> Result<()> {
        context.check(LimitField::IntegerBits, bits)?;
        context.charge(units)
    }

    /// The new residue `value` after the check of its storage cost, as an
    /// integer result is admitted.
    fn admitted(value: Integer, context: &Context) -> Result<Integer> {
        context.check_storage(value.storage(), LimitScope::Value)?;
        Ok(value)
    }
}

impl CoefficientRing for ResidueRing {
    type Element = Integer;
    type Undecided = Infallible;

    /// Whether the moduli are equal, without a charge.
    fn same_parent(&self, other: &Self, _context: &mut Context) -> Result<bool> {
        Ok(self.n == other.n)
    }

    /// The residue 0, after the check of $\lvert n \rvert$ bits and one
    /// unit.
    fn zero(&self, context: &mut Context) -> Result<Integer> {
        Self::admit(self.n.bits(), ELEMENT_CHARGE, context)?;
        Self::admitted(Integer::from(0_i64), context)
    }

    /// The residue 1, or 0 in the zero ring, after the check of
    /// $\lvert n \rvert$ bits and one unit.
    fn one(&self, context: &mut Context) -> Result<Integer> {
        Self::admit(self.n.bits(), ELEMENT_CHARGE, context)?;
        let one = if self.is_zero_ring() { 0_i64 } else { 1_i64 };
        Self::admitted(Integer::from(one), context)
    }

    /// The least nonnegative residue of $m$ modulo $n$, within
    /// $\max(\lvert m \rvert, \lvert n \rvert)$ bits and $W(m) W(n)$ units,
    /// the bound and the charge of a remainder of the integer kernel; only
    /// the residue is admitted, not a quotient.
    fn from_integer(&self, m: &Integer, context: &mut Context) -> Result<Integer> {
        let bits = if m.bits() < self.n.bits() {
            self.n.bits()
        } else {
            m.bits()
        };
        Self::admit(
            bits,
            words(m.bits()).saturating_mul(self.modulus_words()),
            context,
        )?;
        Self::admitted(residue_remainder(m, &self.n), context)
    }

    /// $(-a) \bmod n$, within $\lvert n \rvert$ bits and $W(n)$ units.
    fn negate(&self, a: &Integer, context: &mut Context) -> Result<Integer> {
        self.residue(a)?;
        Self::admit(self.n.bits(), self.modulus_words(), context)?;
        let zero = Integer::from(0_i64);
        Self::admitted(residue_difference(&zero, a, &self.n), context)
    }

    /// $(a + b) \bmod n$, within $\lvert n \rvert$ bits and $W(n)$ units.
    fn add(&self, a: &Integer, b: &Integer, context: &mut Context) -> Result<Integer> {
        self.residue(a)?;
        self.residue(b)?;
        Self::admit(self.n.bits(), self.modulus_words(), context)?;
        Self::admitted(residue_sum(a, b, &self.n), context)
    }

    /// $(a - b) \bmod n$, within $\lvert n \rvert$ bits and $W(n)$ units.
    fn subtract(&self, a: &Integer, b: &Integer, context: &mut Context) -> Result<Integer> {
        self.residue(a)?;
        self.residue(b)?;
        Self::admit(self.n.bits(), self.modulus_words(), context)?;
        Self::admitted(residue_difference(a, b, &self.n), context)
    }

    /// $a b \bmod n$: the product, within $\lvert a \rvert + \lvert b \rvert$
    /// bits and $W(a) W(b)$ units, then its remainder, $W(a b) W(n)$ units
    /// with $\lvert a b \rvert$ taken as $\lvert a \rvert + \lvert b \rvert$.
    fn multiply(&self, a: &Integer, b: &Integer, context: &mut Context) -> Result<Integer> {
        self.residue(a)?;
        self.residue(b)?;
        let bits = a.bits().saturating_add(b.bits());
        let units = words(a.bits())
            .saturating_mul(words(b.bits()))
            .saturating_add(words(bits).saturating_mul(self.modulus_words()));
        Self::admit(bits, units, context)?;
        Self::admitted(residue_product(a, b, &self.n), context)
    }

    /// [`ZeroTest::Zero`] exactly for the residue 0, otherwise
    /// [`ZeroTest::Nonzero`], without a charge. A residue outside the range
    /// fails with `Fault(OutsideDomain)`, also without a charge.
    fn zero_test(&self, a: &Integer, _context: &mut Context) -> Result<ZeroTest<Infallible>> {
        self.residue(a)?;
        if a.is_zero() {
            Ok(ZeroTest::Zero)
        } else {
            Ok(ZeroTest::Nonzero)
        }
    }

    /// One node and $\lvert a \rvert + 4$ bytes for the residue $a$, the
    /// cost of the integer $a$.
    fn measure(&self, a: &Integer) -> Storage {
        a.storage()
    }
}

impl UnitInverse for ResidueRing {
    /// The inverse of a unit $a$, with $\gcd(a, n) = 1$, and otherwise
    /// [`RingInverse::NonUnit`] with $d = \gcd(a, n)$, $1 \lt d \lt n$, for
    /// a nonzero residue. In $\mathbb{Z}/n$ with $n \gt 1$ the residue 0
    /// fails with `Fault(DivisionByZero)` after the range test and before
    /// any check or charge; in the zero ring 0 is the unit with the inverse
    /// 0. The checks and charges are those of
    /// [`modular_inverse`](crate::number::modular_inverse).
    fn unit_inverse(&self, a: &Integer, context: &mut Context) -> Result<RingInverse<Integer>> {
        self.residue(a)?;
        if a.is_zero() && !self.is_zero_ring() {
            return Err(division_by_zero());
        }
        match modular_inverse(a, &self.n, context)? {
            ModularInverse::Inverse(inverse) => Ok(RingInverse::Inverse(inverse)),
            ModularInverse::NonUnit(divisor) => Ok(RingInverse::NonUnit(divisor)),
        }
    }
}
