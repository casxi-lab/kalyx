//! Closed five-ring erased univariate polynomials (`ErasedPolynomial`).
//!
//! Because trait-object erasure (`&dyn` / `Box<dyn>`) is not supported by the
//! pinned Charon and Aeneas extraction pipeline, heterogeneous univariate
//! polynomials in the value layer are represented by the closed enum
//! [`ErasedPolynomial`] covering the five base scalar coefficient rings of
//! release 0.3 (`Rationals`, `PrimeField`, `NumberField`, `Integers`, and
//! `ResidueRing`), leaving `CoefficientRing`, `CoefficientField`,
//! `PolynomialRing<K>`, and `Polynomial<K>` untouched.
//!
//! Storage accounting for `ErasedPolynomial` (value kind `polynomial`, wire
//! tag `0x4E`) charges the variable name length $\ell$ for both zero and
//! constant polynomials (plus the parent ring header cost) so that canonical
//! wire length stays $O(\mathrm{storage})$ even for zero polynomials with long
//! variable names or large ring moduli, while bare
//! [`PolynomialRing::storage`] keeps its release 0.2 formula `(1, 4)` for the
//! zero polynomial.
//!
//! The module follows the provable Rust subset: explicit `while` index loops
//! with at most one loop per helper, no closures or iterator combinators, no
//! interior mutability, no `static mut`, and no `cfg` attributes outside test
//! modules.

use crate::coefficient::{
    CoefficientRing, Integers, NumberField, NumberFieldElement, PrimeField, PrimeResidue,
    Rationals, ResidueRing,
};
use crate::context::{Storage, StorageCost};
use crate::number::Integer;
use crate::polynomial::{Polynomial, PolynomialRing};
use crate::{Context, Error, FaultKind, LimitScope, Result};

/// Work units charged for a single erased-polynomial admission or ring-tag
/// check.
const CHECK_CHARGE: u64 = 1;

/// Work units charged per compared term in polynomial equality.
const TERM_CHARGE: u64 = 1;

/// The five closed base scalar coefficient rings supported by
/// [`ErasedPolynomial`] in release 0.3.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum BaseScalarRing {
    /// The field of rational numbers $\mathbb{Q}$.
    Rationals,
    /// A machine-word prime field $\mathbb{F}_p$ ($p < 2^{32}$).
    PrimeField,
    /// A simple algebraic number field $\mathbb{Q}(a)$.
    NumberField,
    /// The ring of integers $\mathbb{Z}$.
    Integers,
    /// A residue ring $\mathbb{Z}/n\mathbb{Z}$ ($n \ge 1$).
    ResidueRing,
}

impl BaseScalarRing {
    /// All five closed base scalar coefficient rings of release 0.3.
    pub const ALL: [Self; 5] = [
        Self::Rationals,
        Self::PrimeField,
        Self::NumberField,
        Self::Integers,
        Self::ResidueRing,
    ];
}

/// An erased univariate polynomial pairing a parent [`PolynomialRing`] and a
/// [`Polynomial`] over one of the five closed base scalar coefficient rings of
/// release 0.3.
#[derive(Clone, Debug)]
#[non_exhaustive]
pub enum ErasedPolynomial {
    /// A univariate polynomial over $\mathbb{Q}$.
    Rationals(PolynomialRing<Rationals>, Polynomial<Rationals>),
    /// A univariate polynomial over $\mathbb{F}_p$.
    PrimeField(PolynomialRing<PrimeField>, Polynomial<PrimeField>),
    /// A univariate polynomial over $\mathbb{Q}(a)$.
    NumberField(PolynomialRing<NumberField>, Polynomial<NumberField>),
    /// A univariate polynomial over $\mathbb{Z}$.
    Integers(PolynomialRing<Integers>, Polynomial<Integers>),
    /// A univariate polynomial over $\mathbb{Z}/n\mathbb{Z}$.
    ResidueRing(PolynomialRing<ResidueRing>, Polynomial<ResidueRing>),
}

/// Builds a `Fault(VariableMismatch)` error for incompatible polynomial
/// parents or base coefficient rings.
fn variable_mismatch() -> Error {
    Error::new(
        FaultKind::VariableMismatch,
        None,
        "polynomials belong to different base rings or parent polynomial rings",
    )
}

/// Builds a `Fault(Internal)` error for a violated internal index invariant.
fn invariant_fault(message: &str) -> Error {
    Error::new(FaultKind::Internal, None, message)
}

/// Bit length of a `u32`: `0` for `0`, otherwise $\lfloor\log_2 v\rfloor + 1$.
const fn u32_bit_length(value: u32) -> u64 {
    if value == 0 {
        0
    } else {
        (u32::BITS - value.leading_zeros()) as u64
    }
}

/// Computes the polynomial body storage for `ErasedPolynomial`: starts from
/// `ring.storage(poly)` and adds `(0, l)` for the zero polynomial so both zero
/// and constant polynomials account for the variable name length `l`.
fn polynomial_body_storage<K: CoefficientRing>(
    ring: &PolynomialRing<K>,
    poly: &Polynomial<K>,
) -> Storage {
    let base = ring.storage(poly);
    if poly.is_zero() {
        base.saturating_add(Storage::new(0, ring.variable().len() as u64))
    } else {
        base
    }
}

/// Checks `erased.storage()` at `LimitScope::Value` and charges admission work
/// before returning `erased`.
fn admit_erased(erased: ErasedPolynomial, context: &mut Context) -> Result<ErasedPolynomial> {
    let cost = erased.storage();
    context.check_storage(cost, LimitScope::Value)?;
    context.charge(CHECK_CHARGE)?;
    Ok(erased)
}

/// Compares two polynomials over `Rationals` of equal term count.
fn equal_rational_terms(
    left: &Polynomial<Rationals>,
    right: &Polynomial<Rationals>,
    context: &mut Context,
) -> Result<bool> {
    let ld = left.degrees();
    let rd = right.degrees();
    let lc = left.coefficients();
    let rc = right.coefficients();
    let count = ld.len();
    let mut index = 0_usize;
    let mut same = true;
    while index < count {
        context.charge(TERM_CHARGE)?;
        let term_same = match (ld.get(index), rd.get(index), lc.get(index), rc.get(index)) {
            (Some(a), Some(b), Some(ca), Some(cb)) => *a == *b && *ca == *cb,
            _ => return Err(invariant_fault("polynomial term index out of range")),
        };
        if !term_same {
            same = false;
        }
        index += 1;
    }
    Ok(same)
}

/// Compares two polynomials over `PrimeField` of equal term count.
fn equal_prime_terms(
    left: &Polynomial<PrimeField>,
    right: &Polynomial<PrimeField>,
    context: &mut Context,
) -> Result<bool> {
    let ld = left.degrees();
    let rd = right.degrees();
    let lc: &[PrimeResidue] = left.coefficients();
    let rc: &[PrimeResidue] = right.coefficients();
    let count = ld.len();
    let mut index = 0_usize;
    let mut same = true;
    while index < count {
        context.charge(TERM_CHARGE)?;
        let term_same = match (ld.get(index), rd.get(index), lc.get(index), rc.get(index)) {
            (Some(a), Some(b), Some(ca), Some(cb)) => *a == *b && ca.value() == cb.value(),
            _ => return Err(invariant_fault("polynomial term index out of range")),
        };
        if !term_same {
            same = false;
        }
        index += 1;
    }
    Ok(same)
}

/// Compares two polynomials over `Integers` or `ResidueRing` of equal term
/// count.
fn equal_integer_terms(
    ld: &[u64],
    rd: &[u64],
    lc: &[Integer],
    rc: &[Integer],
    context: &mut Context,
) -> Result<bool> {
    let count = ld.len();
    let mut index = 0_usize;
    let mut same = true;
    while index < count {
        context.charge(TERM_CHARGE)?;
        let term_same = match (ld.get(index), rd.get(index), lc.get(index), rc.get(index)) {
            (Some(a), Some(b), Some(ca), Some(cb)) => *a == *b && *ca == *cb,
            _ => return Err(invariant_fault("polynomial term index out of range")),
        };
        if !term_same {
            same = false;
        }
        index += 1;
    }
    Ok(same)
}

/// Compares two `NumberFieldElement`s structurally under `context`.
fn equal_number_field_element(
    left: &NumberFieldElement,
    right: &NumberFieldElement,
    context: &mut Context,
) -> Result<bool> {
    let lp = left.as_polynomial();
    let rp = right.as_polynomial();
    if lp.degrees().len() != rp.degrees().len() {
        return Ok(false);
    }
    equal_rational_terms(lp, rp, context)
}

/// Compares two polynomials over `NumberField` of equal term count.
fn equal_number_field_terms(
    left: &Polynomial<NumberField>,
    right: &Polynomial<NumberField>,
    context: &mut Context,
) -> Result<bool> {
    let ld = left.degrees();
    let rd = right.degrees();
    let lc = left.coefficients();
    let rc = right.coefficients();
    let count = ld.len();
    let mut index = 0_usize;
    let mut same = true;
    while index < count {
        context.charge(TERM_CHARGE)?;
        let (deg_same, ca, cb) = match (ld.get(index), rd.get(index), lc.get(index), rc.get(index))
        {
            (Some(a), Some(b), Some(ca), Some(cb)) => (*a == *b, ca, cb),
            _ => return Err(invariant_fault("polynomial term index out of range")),
        };
        let coeff_same = equal_number_field_element(ca, cb, context)?;
        if !(deg_same && coeff_same) {
            same = false;
        }
        index += 1;
    }
    Ok(same)
}

/// Checks whether two polynomials over `Rationals` have equal terms after
/// parent compatibility has been verified.
fn compare_rational_polys(
    left: &Polynomial<Rationals>,
    right: &Polynomial<Rationals>,
    context: &mut Context,
) -> Result<bool> {
    context.charge(CHECK_CHARGE)?;
    if left.degrees().len() != right.degrees().len() {
        return Ok(false);
    }
    equal_rational_terms(left, right, context)
}

/// Checks whether two polynomials over `PrimeField` have equal terms after
/// parent compatibility has been verified.
fn compare_prime_polys(
    left: &Polynomial<PrimeField>,
    right: &Polynomial<PrimeField>,
    context: &mut Context,
) -> Result<bool> {
    context.charge(CHECK_CHARGE)?;
    if left.degrees().len() != right.degrees().len() {
        return Ok(false);
    }
    equal_prime_terms(left, right, context)
}

/// Checks whether two polynomials over `NumberField` have equal terms after
/// parent compatibility has been verified.
fn compare_number_field_polys(
    left: &Polynomial<NumberField>,
    right: &Polynomial<NumberField>,
    context: &mut Context,
) -> Result<bool> {
    context.charge(CHECK_CHARGE)?;
    if left.degrees().len() != right.degrees().len() {
        return Ok(false);
    }
    equal_number_field_terms(left, right, context)
}

/// Checks whether two polynomials over `Integers` have equal terms after
/// parent compatibility has been verified.
fn compare_integers_polys(
    left: &Polynomial<Integers>,
    right: &Polynomial<Integers>,
    context: &mut Context,
) -> Result<bool> {
    context.charge(CHECK_CHARGE)?;
    if left.degrees().len() != right.degrees().len() {
        return Ok(false);
    }
    equal_integer_terms(
        left.degrees(),
        right.degrees(),
        left.coefficients(),
        right.coefficients(),
        context,
    )
}

/// Checks whether two polynomials over `ResidueRing` have equal terms after
/// parent compatibility has been verified.
fn compare_residue_polys(
    left: &Polynomial<ResidueRing>,
    right: &Polynomial<ResidueRing>,
    context: &mut Context,
) -> Result<bool> {
    context.charge(CHECK_CHARGE)?;
    if left.degrees().len() != right.degrees().len() {
        return Ok(false);
    }
    equal_integer_terms(
        left.degrees(),
        right.degrees(),
        left.coefficients(),
        right.coefficients(),
        context,
    )
}

/// Appends `text` to `out` after charging `text.len()` output bytes on
/// `context`.
pub(super) fn push_charged(out: &mut String, text: &str, context: &mut Context) -> Result<()> {
    context.charge_output(text.len() as u64)?;
    out.push_str(text);
    Ok(())
}

/// Appends the canonical unsigned base-10 decimal spelling of `value` to
/// `out`, charging its output bytes on `context`.
fn push_u64_decimal(out: &mut String, value: u64, context: &mut Context) -> Result<()> {
    if value == 0 {
        return push_charged(out, "0", context);
    }
    let mut digits = [0_u8; 20];
    let mut start = digits.len();
    let mut rem = value;
    while rem > 0 {
        start -= 1;
        digits[start] = b'0' + (rem % 10) as u8;
        rem /= 10;
    }
    let count = digits.len() - start;
    context.charge_output(count as u64)?;
    push_ascii_slice(out, &digits[start..]);
    Ok(())
}

/// Appends an ASCII byte slice to `out` one character at a time.
fn push_ascii_slice(out: &mut String, bytes: &[u8]) {
    let mut index = 0_usize;
    while index < bytes.len() {
        out.push(bytes[index] as char);
        index += 1;
    }
}

/// Writes canonical sparse terms of a `Polynomial<Rationals>` to `out`: `"0"`
/// for the zero polynomial, or comma-separated `(<deg>,<coeff>)` pairs in
/// strictly ascending degree order.
fn write_rational_terms(
    out: &mut String,
    poly: &Polynomial<Rationals>,
    context: &mut Context,
) -> Result<()> {
    let degrees = poly.degrees();
    let coeffs = poly.coefficients();
    if degrees.is_empty() {
        return push_charged(out, "0", context);
    }
    let mut index = 0_usize;
    while index < degrees.len() {
        if index > 0 {
            push_charged(out, ",", context)?;
        }
        let (deg, coeff) = match (degrees.get(index), coeffs.get(index)) {
            (Some(d), Some(c)) => (*d, c),
            _ => return Err(invariant_fault("polynomial term index out of range")),
        };
        push_charged(out, "(", context)?;
        push_u64_decimal(out, deg, context)?;
        push_charged(out, ",", context)?;
        let coeff_text = coeff.to_string();
        push_charged(out, &coeff_text, context)?;
        push_charged(out, ")", context)?;
        index += 1;
    }
    Ok(())
}

/// Writes canonical sparse terms of a `Polynomial<PrimeField>` to `out`.
fn write_prime_terms(
    out: &mut String,
    poly: &Polynomial<PrimeField>,
    context: &mut Context,
) -> Result<()> {
    let degrees = poly.degrees();
    let coeffs: &[PrimeResidue] = poly.coefficients();
    if degrees.is_empty() {
        return push_charged(out, "0", context);
    }
    let mut index = 0_usize;
    while index < degrees.len() {
        if index > 0 {
            push_charged(out, ",", context)?;
        }
        let (deg, coeff) = match (degrees.get(index), coeffs.get(index)) {
            (Some(d), Some(c)) => (*d, c.value() as u64),
            _ => return Err(invariant_fault("polynomial term index out of range")),
        };
        push_charged(out, "(", context)?;
        push_u64_decimal(out, deg, context)?;
        push_charged(out, ",", context)?;
        push_u64_decimal(out, coeff, context)?;
        push_charged(out, ")", context)?;
        index += 1;
    }
    Ok(())
}

/// Writes canonical sparse terms of a `Polynomial<Integers>` or
/// `Polynomial<ResidueRing>` to `out`.
fn write_integer_terms(
    out: &mut String,
    degrees: &[u64],
    coeffs: &[Integer],
    context: &mut Context,
) -> Result<()> {
    if degrees.is_empty() {
        return push_charged(out, "0", context);
    }
    let mut index = 0_usize;
    while index < degrees.len() {
        if index > 0 {
            push_charged(out, ",", context)?;
        }
        let (deg, coeff) = match (degrees.get(index), coeffs.get(index)) {
            (Some(d), Some(c)) => (*d, c),
            _ => return Err(invariant_fault("polynomial term index out of range")),
        };
        push_charged(out, "(", context)?;
        push_u64_decimal(out, deg, context)?;
        push_charged(out, ",", context)?;
        let coeff_text = coeff.to_string();
        push_charged(out, &coeff_text, context)?;
        push_charged(out, ")", context)?;
        index += 1;
    }
    Ok(())
}

/// Writes canonical sparse terms of a `Polynomial<NumberField>` to `out`,
/// encoding each `NumberFieldElement` coefficient as `[<rational_terms>]`.
fn write_number_field_terms(
    out: &mut String,
    poly: &Polynomial<NumberField>,
    context: &mut Context,
) -> Result<()> {
    let degrees = poly.degrees();
    let coeffs = poly.coefficients();
    if degrees.is_empty() {
        return push_charged(out, "0", context);
    }
    let mut index = 0_usize;
    while index < degrees.len() {
        if index > 0 {
            push_charged(out, ",", context)?;
        }
        let (deg, coeff) = match (degrees.get(index), coeffs.get(index)) {
            (Some(d), Some(c)) => (*d, c),
            _ => return Err(invariant_fault("polynomial term index out of range")),
        };
        push_charged(out, "(", context)?;
        push_u64_decimal(out, deg, context)?;
        push_charged(out, ",[", context)?;
        write_rational_terms(out, coeff.as_polynomial(), context)?;
        push_charged(out, "])", context)?;
        index += 1;
    }
    Ok(())
}

impl ErasedPolynomial {
    /// Wraps a `(PolynomialRing<Rationals>, Polynomial<Rationals>)` pair after
    /// checking its erased storage cost against `context`.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit` when `max_nodes`, `max_storage_bytes`, or
    /// `max_work` is exceeded, and `Cancelled` or `DeadlineExceeded` on
    /// interruption.
    pub fn from_rationals(
        ring: PolynomialRing<Rationals>,
        polynomial: Polynomial<Rationals>,
        context: &mut Context,
    ) -> Result<Self> {
        admit_erased(Self::Rationals(ring, polynomial), context)
    }

    /// Wraps a `(PolynomialRing<PrimeField>, Polynomial<PrimeField>)` pair
    /// after checking its erased storage cost against `context`.
    ///
    /// # Errors
    ///
    /// As [`from_rationals`](Self::from_rationals).
    pub fn from_prime_field(
        ring: PolynomialRing<PrimeField>,
        polynomial: Polynomial<PrimeField>,
        context: &mut Context,
    ) -> Result<Self> {
        admit_erased(Self::PrimeField(ring, polynomial), context)
    }

    /// Wraps a `(PolynomialRing<NumberField>, Polynomial<NumberField>)` pair
    /// after checking its erased storage cost against `context`.
    ///
    /// # Errors
    ///
    /// As [`from_rationals`](Self::from_rationals).
    pub fn from_number_field(
        ring: PolynomialRing<NumberField>,
        polynomial: Polynomial<NumberField>,
        context: &mut Context,
    ) -> Result<Self> {
        admit_erased(Self::NumberField(ring, polynomial), context)
    }

    /// Wraps a `(PolynomialRing<Integers>, Polynomial<Integers>)` pair after
    /// checking its erased storage cost against `context`.
    ///
    /// # Errors
    ///
    /// As [`from_rationals`](Self::from_rationals).
    pub fn from_integers(
        ring: PolynomialRing<Integers>,
        polynomial: Polynomial<Integers>,
        context: &mut Context,
    ) -> Result<Self> {
        admit_erased(Self::Integers(ring, polynomial), context)
    }

    /// Wraps a `(PolynomialRing<ResidueRing>, Polynomial<ResidueRing>)` pair
    /// after checking its erased storage cost against `context`.
    ///
    /// # Errors
    ///
    /// As [`from_rationals`](Self::from_rationals).
    pub fn from_residue_ring(
        ring: PolynomialRing<ResidueRing>,
        polynomial: Polynomial<ResidueRing>,
        context: &mut Context,
    ) -> Result<Self> {
        admit_erased(Self::ResidueRing(ring, polynomial), context)
    }

    /// The base scalar coefficient ring of this erased polynomial.
    #[must_use]
    pub const fn base_ring(&self) -> BaseScalarRing {
        match self {
            Self::Rationals(_, _) => BaseScalarRing::Rationals,
            Self::PrimeField(_, _) => BaseScalarRing::PrimeField,
            Self::NumberField(_, _) => BaseScalarRing::NumberField,
            Self::Integers(_, _) => BaseScalarRing::Integers,
            Self::ResidueRing(_, _) => BaseScalarRing::ResidueRing,
        }
    }

    /// The variable name of the parent polynomial ring.
    #[must_use]
    pub fn variable(&self) -> &str {
        match self {
            Self::Rationals(ring, _) => ring.variable(),
            Self::PrimeField(ring, _) => ring.variable(),
            Self::NumberField(ring, _) => ring.variable(),
            Self::Integers(ring, _) => ring.variable(),
            Self::ResidueRing(ring, _) => ring.variable(),
        }
    }

    /// Whether the underlying polynomial is the zero polynomial.
    #[must_use]
    pub fn is_zero(&self) -> bool {
        match self {
            Self::Rationals(_, poly) => poly.is_zero(),
            Self::PrimeField(_, poly) => poly.is_zero(),
            Self::NumberField(_, poly) => poly.is_zero(),
            Self::Integers(_, poly) => poly.is_zero(),
            Self::ResidueRing(_, poly) => poly.is_zero(),
        }
    }

    /// The degree of the underlying polynomial, or `None` for zero.
    #[must_use]
    pub fn degree(&self) -> Option<u64> {
        match self {
            Self::Rationals(_, poly) => poly.degree(),
            Self::PrimeField(_, poly) => poly.degree(),
            Self::NumberField(_, poly) => poly.degree(),
            Self::Integers(_, poly) => poly.degree(),
            Self::ResidueRing(_, poly) => poly.degree(),
        }
    }

    /// The degrees of the nonzero terms, in strictly ascending order.
    pub(crate) fn degrees(&self) -> &[u64] {
        match self {
            Self::Rationals(_, poly) => poly.degrees(),
            Self::PrimeField(_, poly) => poly.degrees(),
            Self::NumberField(_, poly) => poly.degrees(),
            Self::Integers(_, poly) => poly.degrees(),
            Self::ResidueRing(_, poly) => poly.degrees(),
        }
    }

    /// The number of nonzero terms in the underlying polynomial.
    #[must_use]
    pub fn term_count(&self) -> usize {
        match self {
            Self::Rationals(_, poly) => poly.degrees().len(),
            Self::PrimeField(_, poly) => poly.degrees().len(),
            Self::NumberField(_, poly) => poly.degrees().len(),
            Self::Integers(_, poly) => poly.degrees().len(),
            Self::ResidueRing(_, poly) => poly.degrees().len(),
        }
    }

    /// Downcasts to `(&PolynomialRing<Rationals>, &Polynomial<Rationals>)`.
    #[must_use]
    pub const fn as_rationals(
        &self,
    ) -> Option<(&PolynomialRing<Rationals>, &Polynomial<Rationals>)> {
        match self {
            Self::Rationals(ring, poly) => Some((ring, poly)),
            _ => None,
        }
    }

    /// Downcasts to `(&PolynomialRing<PrimeField>, &Polynomial<PrimeField>)`.
    #[must_use]
    pub const fn as_prime_field(
        &self,
    ) -> Option<(&PolynomialRing<PrimeField>, &Polynomial<PrimeField>)> {
        match self {
            Self::PrimeField(ring, poly) => Some((ring, poly)),
            _ => None,
        }
    }

    /// Downcasts to `(&PolynomialRing<NumberField>, &Polynomial<NumberField>)`.
    #[must_use]
    pub const fn as_number_field(
        &self,
    ) -> Option<(&PolynomialRing<NumberField>, &Polynomial<NumberField>)> {
        match self {
            Self::NumberField(ring, poly) => Some((ring, poly)),
            _ => None,
        }
    }

    /// Downcasts to `(&PolynomialRing<Integers>, &Polynomial<Integers>)`.
    #[must_use]
    pub const fn as_integers(&self) -> Option<(&PolynomialRing<Integers>, &Polynomial<Integers>)> {
        match self {
            Self::Integers(ring, poly) => Some((ring, poly)),
            _ => None,
        }
    }

    /// Downcasts to `(&PolynomialRing<ResidueRing>, &Polynomial<ResidueRing>)`.
    #[must_use]
    pub const fn as_residue_ring(
        &self,
    ) -> Option<(&PolynomialRing<ResidueRing>, &Polynomial<ResidueRing>)> {
        match self {
            Self::ResidueRing(ring, poly) => Some((ring, poly)),
            _ => None,
        }
    }

    /// Consumes `self` and recovers `(PolynomialRing<Rationals>,
    /// Polynomial<Rationals>)` when the base ring is `Rationals`.
    #[must_use]
    pub fn into_rationals(self) -> Option<(PolynomialRing<Rationals>, Polynomial<Rationals>)> {
        match self {
            Self::Rationals(ring, poly) => Some((ring, poly)),
            _ => None,
        }
    }

    /// Consumes `self` and recovers `(PolynomialRing<PrimeField>,
    /// Polynomial<PrimeField>)` when the base ring is `PrimeField`.
    #[must_use]
    pub fn into_prime_field(self) -> Option<(PolynomialRing<PrimeField>, Polynomial<PrimeField>)> {
        match self {
            Self::PrimeField(ring, poly) => Some((ring, poly)),
            _ => None,
        }
    }

    /// Consumes `self` and recovers `(PolynomialRing<NumberField>,
    /// Polynomial<NumberField>)` when the base ring is `NumberField`.
    #[must_use]
    pub fn into_number_field(
        self,
    ) -> Option<(PolynomialRing<NumberField>, Polynomial<NumberField>)> {
        match self {
            Self::NumberField(ring, poly) => Some((ring, poly)),
            _ => None,
        }
    }

    /// Consumes `self` and recovers `(PolynomialRing<Integers>,
    /// Polynomial<Integers>)` when the base ring is `Integers`.
    #[must_use]
    pub fn into_integers(self) -> Option<(PolynomialRing<Integers>, Polynomial<Integers>)> {
        match self {
            Self::Integers(ring, poly) => Some((ring, poly)),
            _ => None,
        }
    }

    /// Consumes `self` and recovers `(PolynomialRing<ResidueRing>,
    /// Polynomial<ResidueRing>)` when the base ring is `ResidueRing`.
    #[must_use]
    pub fn into_residue_ring(
        self,
    ) -> Option<(PolynomialRing<ResidueRing>, Polynomial<ResidueRing>)> {
        match self {
            Self::ResidueRing(ring, poly) => Some((ring, poly)),
            _ => None,
        }
    }

    /// Whether `self` and `other` share both the same base scalar ring variant
    /// and equal parent polynomial rings (`same_parent == true`).
    ///
    /// # Errors
    ///
    /// Returns any request failure or limit error observed on `context`.
    pub fn same_parent(&self, other: &Self, context: &mut Context) -> Result<bool> {
        context.charge(CHECK_CHARGE)?;
        match (self, other) {
            (Self::Rationals(left, _), Self::Rationals(right, _)) => {
                left.same_parent(right, context)
            }
            (Self::PrimeField(left, _), Self::PrimeField(right, _)) => {
                left.same_parent(right, context)
            }
            (Self::NumberField(left, _), Self::NumberField(right, _)) => {
                left.same_parent(right, context)
            }
            (Self::Integers(left, _), Self::Integers(right, _)) => left.same_parent(right, context),
            (Self::ResidueRing(left, _), Self::ResidueRing(right, _)) => {
                left.same_parent(right, context)
            }
            _ => Ok(false),
        }
    }

    /// Verifies that `self` and `other` share the same base scalar ring and
    /// equal parent polynomial rings.
    ///
    /// # Errors
    ///
    /// Returns `Fault(VariableMismatch)` when `self` and `other` come from
    /// different base rings or unequal parent rings, and any request failure
    /// observed on `context`.
    pub fn check_same_parent(&self, other: &Self, context: &mut Context) -> Result<()> {
        if self.same_parent(other, context)? {
            Ok(())
        } else {
            Err(variable_mismatch())
        }
    }

    /// Structural equality of two erased polynomials (including parent rings
    /// and canonical sparse terms), charged deterministically against `context`.
    ///
    /// # Errors
    ///
    /// Returns any request failure or limit error observed on `context`.
    pub fn equals(&self, other: &Self, context: &mut Context) -> Result<bool> {
        if !self.same_parent(other, context)? {
            return Ok(false);
        }
        match (self, other) {
            (Self::Rationals(_, a), Self::Rationals(_, b)) => compare_rational_polys(a, b, context),
            (Self::PrimeField(_, a), Self::PrimeField(_, b)) => compare_prime_polys(a, b, context),
            (Self::NumberField(_, a), Self::NumberField(_, b)) => {
                compare_number_field_polys(a, b, context)
            }
            (Self::Integers(_, a), Self::Integers(_, b)) => compare_integers_polys(a, b, context),
            (Self::ResidueRing(_, a), Self::ResidueRing(_, b)) => {
                compare_residue_polys(a, b, context)
            }
            _ => Ok(false),
        }
    }

    /// Negates this erased polynomial in its parent ring.
    ///
    /// # Errors
    ///
    /// Returns any ring arithmetic or storage limit error observed on
    /// `context`.
    pub fn negate(&self, context: &mut Context) -> Result<Self> {
        match self {
            Self::Rationals(ring, poly) => {
                let negated = ring.negate(poly, context)?;
                admit_erased(Self::Rationals(ring.clone(), negated), context)
            }
            Self::PrimeField(ring, poly) => {
                let negated = ring.negate(poly, context)?;
                admit_erased(Self::PrimeField(ring.clone(), negated), context)
            }
            Self::NumberField(ring, poly) => {
                let negated = ring.negate(poly, context)?;
                admit_erased(Self::NumberField(ring.clone(), negated), context)
            }
            Self::Integers(ring, poly) => {
                let negated = ring.negate(poly, context)?;
                admit_erased(Self::Integers(ring.clone(), negated), context)
            }
            Self::ResidueRing(ring, poly) => {
                let negated = ring.negate(poly, context)?;
                admit_erased(Self::ResidueRing(ring.clone(), negated), context)
            }
        }
    }

    /// Adds `self` and `other` in their shared parent polynomial ring.
    ///
    /// # Errors
    ///
    /// Returns `Fault(VariableMismatch)` when `self` and `other` have
    /// different base rings or unequal parent rings, and any ring arithmetic
    /// or context limit error.
    pub fn add(&self, other: &Self, context: &mut Context) -> Result<Self> {
        self.check_same_parent(other, context)?;
        match (self, other) {
            (Self::Rationals(ring, a), Self::Rationals(_, b)) => {
                let sum = ring.add(a, b, context)?;
                admit_erased(Self::Rationals(ring.clone(), sum), context)
            }
            (Self::PrimeField(ring, a), Self::PrimeField(_, b)) => {
                let sum = ring.add(a, b, context)?;
                admit_erased(Self::PrimeField(ring.clone(), sum), context)
            }
            (Self::NumberField(ring, a), Self::NumberField(_, b)) => {
                let sum = ring.add(a, b, context)?;
                admit_erased(Self::NumberField(ring.clone(), sum), context)
            }
            (Self::Integers(ring, a), Self::Integers(_, b)) => {
                let sum = ring.add(a, b, context)?;
                admit_erased(Self::Integers(ring.clone(), sum), context)
            }
            (Self::ResidueRing(ring, a), Self::ResidueRing(_, b)) => {
                let sum = ring.add(a, b, context)?;
                admit_erased(Self::ResidueRing(ring.clone(), sum), context)
            }
            _ => Err(variable_mismatch()),
        }
    }

    /// Subtracts `other` from `self` in their shared parent polynomial ring.
    ///
    /// # Errors
    ///
    /// As [`add`](Self::add).
    pub fn subtract(&self, other: &Self, context: &mut Context) -> Result<Self> {
        self.check_same_parent(other, context)?;
        match (self, other) {
            (Self::Rationals(ring, a), Self::Rationals(_, b)) => {
                let diff = ring.subtract(a, b, context)?;
                admit_erased(Self::Rationals(ring.clone(), diff), context)
            }
            (Self::PrimeField(ring, a), Self::PrimeField(_, b)) => {
                let diff = ring.subtract(a, b, context)?;
                admit_erased(Self::PrimeField(ring.clone(), diff), context)
            }
            (Self::NumberField(ring, a), Self::NumberField(_, b)) => {
                let diff = ring.subtract(a, b, context)?;
                admit_erased(Self::NumberField(ring.clone(), diff), context)
            }
            (Self::Integers(ring, a), Self::Integers(_, b)) => {
                let diff = ring.subtract(a, b, context)?;
                admit_erased(Self::Integers(ring.clone(), diff), context)
            }
            (Self::ResidueRing(ring, a), Self::ResidueRing(_, b)) => {
                let diff = ring.subtract(a, b, context)?;
                admit_erased(Self::ResidueRing(ring.clone(), diff), context)
            }
            _ => Err(variable_mismatch()),
        }
    }

    /// Multiplies `self` and `other` in their shared parent polynomial ring.
    ///
    /// # Errors
    ///
    /// As [`add`](Self::add).
    pub fn multiply(&self, other: &Self, context: &mut Context) -> Result<Self> {
        self.check_same_parent(other, context)?;
        match (self, other) {
            (Self::Rationals(ring, a), Self::Rationals(_, b)) => {
                let prod = ring.multiply(a, b, context)?;
                admit_erased(Self::Rationals(ring.clone(), prod), context)
            }
            (Self::PrimeField(ring, a), Self::PrimeField(_, b)) => {
                let prod = ring.multiply(a, b, context)?;
                admit_erased(Self::PrimeField(ring.clone(), prod), context)
            }
            (Self::NumberField(ring, a), Self::NumberField(_, b)) => {
                let prod = ring.multiply(a, b, context)?;
                admit_erased(Self::NumberField(ring.clone(), prod), context)
            }
            (Self::Integers(ring, a), Self::Integers(_, b)) => {
                let prod = ring.multiply(a, b, context)?;
                admit_erased(Self::Integers(ring.clone(), prod), context)
            }
            (Self::ResidueRing(ring, a), Self::ResidueRing(_, b)) => {
                let prod = ring.multiply(a, b, context)?;
                admit_erased(Self::ResidueRing(ring.clone(), prod), context)
            }
            _ => Err(variable_mismatch()),
        }
    }
    /// Renders the canonical ASCII display `<domain_header>:<var>:<sparse_terms>`,
    /// charging every output byte against `context` before returning.
    ///
    /// If `max_output_bytes` or `max_work` is exceeded or the request is
    /// interrupted, returns the error with zero partial output.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit` naming `max_output_bytes` or `max_work` when
    /// limits are exceeded, and `Cancelled` or `DeadlineExceeded` on
    /// interruption.
    pub fn display(&self, context: &mut Context) -> Result<String> {
        let mut out = String::new();
        match self {
            Self::Rationals(ring, poly) => {
                push_charged(&mut out, "Q:", context)?;
                push_charged(&mut out, ring.variable(), context)?;
                push_charged(&mut out, ":", context)?;
                write_rational_terms(&mut out, poly, context)?;
            }
            Self::Integers(ring, poly) => {
                push_charged(&mut out, "Z:", context)?;
                push_charged(&mut out, ring.variable(), context)?;
                push_charged(&mut out, ":", context)?;
                write_integer_terms(&mut out, poly.degrees(), poly.coefficients(), context)?;
            }
            Self::PrimeField(ring, poly) => {
                push_charged(&mut out, "F(", context)?;
                push_u64_decimal(&mut out, ring.coefficient_ring().modulus() as u64, context)?;
                push_charged(&mut out, "):", context)?;
                push_charged(&mut out, ring.variable(), context)?;
                push_charged(&mut out, ":", context)?;
                write_prime_terms(&mut out, poly, context)?;
            }
            Self::ResidueRing(ring, poly) => {
                push_charged(&mut out, "Z/(", context)?;
                let modulus = ring.coefficient_ring().modulus().to_string();
                push_charged(&mut out, &modulus, context)?;
                push_charged(&mut out, "):", context)?;
                push_charged(&mut out, ring.variable(), context)?;
                push_charged(&mut out, ":", context)?;
                write_integer_terms(&mut out, poly.degrees(), poly.coefficients(), context)?;
            }
            Self::NumberField(ring, poly) => {
                let field = ring.coefficient_ring();
                push_charged(&mut out, "Q(a|", context)?;
                write_rational_terms(&mut out, field.minimal_polynomial(), context)?;
                push_charged(&mut out, "|", context)?;
                match field.embedding() {
                    Some(idx) => push_u64_decimal(&mut out, idx, context)?,
                    None => push_charged(&mut out, "-", context)?,
                }
                push_charged(&mut out, "):", context)?;
                push_charged(&mut out, ring.variable(), context)?;
                push_charged(&mut out, ":", context)?;
                write_number_field_terms(&mut out, poly, context)?;
            }
        }
        Ok(out)
    }
}

impl StorageCost for ErasedPolynomial {
    /// Exact logical `(nodes, bytes)` storage cost of an erased polynomial
    /// (`polynomial`, wire tag `0x4E`):
    ///
    /// - polynomial body cost: `ring.storage(poly)`, plus `(0, l)` when `poly`
    ///   is the zero polynomial so both zero and constant polynomials account
    ///   for the variable name length `l`;
    /// - plus the parent coefficient-ring header cost: `(0, 0)` for `Rationals`
    ///   and `Integers`, `(1, |p| + 4)` for `PrimeField(p)`,
    ///   `modulus.storage()` for `ResidueRing`, and `field.storage()` for
    ///   `NumberField`.
    fn storage(&self) -> Storage {
        match self {
            Self::Rationals(ring, poly) => polynomial_body_storage(ring, poly),
            Self::Integers(ring, poly) => polynomial_body_storage(ring, poly),
            Self::PrimeField(ring, poly) => {
                let body = polynomial_body_storage(ring, poly);
                let p_bits = u32_bit_length(ring.coefficient_ring().modulus());
                let header = Storage::new(1, p_bits.saturating_add(4));
                body.saturating_add(header)
            }
            Self::ResidueRing(ring, poly) => {
                let body = polynomial_body_storage(ring, poly);
                let header = ring.coefficient_ring().modulus().storage();
                body.saturating_add(header)
            }
            Self::NumberField(ring, poly) => {
                let body = polynomial_body_storage(ring, poly);
                let header = ring.coefficient_ring().storage();
                body.saturating_add(header)
            }
        }
    }
}
