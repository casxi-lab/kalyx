//! The identity of an algebraic number: its minimal polynomial and the index
//! of the root, without isolating data.
//!
//! Two numbers are equal exactly when their identities are, and the isolating
//! data follow from the identity, so a [`RootIdentity`] is what an encoding of
//! the number holds. [`RealAlgebraic::from_identity`] and
//! [`ComplexAlgebraic::from_identity`] build the number again: they factor the
//! polynomial to see that it is irreducible and isolate the root.
//! [`decoded_number_field`] does the same for a number field, whose encoding
//! holds its minimal polynomial and the index of its embedding, and
//! [`ComplexRoots::from_identities`] for a complete list of complex roots.

use std::boxed::Box;
use std::cmp::Ordering;

use crate::algebra::{
    FACTOR_MAX_PRIMES, Factorization, compare_canonical_polynomial, irreducible_factorization,
};
use crate::coefficient::{NumberField, Rationals};
use crate::context::{Storage, StorageCost};
use crate::number::Rational;
use crate::polynomial::{Polynomial, PolynomialRing};
use crate::{Completeness, Context, Result};

use super::algebraic::{RealAlgebraic, RealAlgebraicRepr};
use super::complex::{
    ComplexAlgebraic, ComplexRoot, ComplexRoots, isolate_factor_entries,
    isolate_irreducible_complex_roots,
};
use super::isolate_real_roots;
use super::sturm::{bit_length, internal, sparse_storage_no_var};

/// A monic polynomial over $\mathbb{Q}$ and the index of one of its roots.
///
/// In the identity of a number the polynomial is the minimal polynomial. The
/// fields that an input declares are held in the same form before
/// `from_identity` decides whether they name a number.
#[derive(Clone, Debug)]
pub(crate) struct RootIdentity {
    /// The degrees of the nonzero coefficients in strictly ascending order;
    /// the last one, at least 1, is the degree of the polynomial.
    pub(crate) degrees: Vec<u64>,
    /// The coefficient of each degree, none of them 0; the last one is 1.
    pub(crate) coefficients: Vec<Rational>,
    /// The index of the root, from 0.
    pub(crate) index: u64,
}

impl RootIdentity {
    /// The degree of the polynomial.
    pub(crate) fn degree(&self) -> u64 {
        self.degrees.last().copied().unwrap_or(0)
    }

    /// The identity of the rational `value`: the root of $x - q$.
    fn of_rational(value: &Rational, context: &mut Context) -> Result<Self> {
        let one = Rational::from(1_i64);
        let (degrees, coefficients) = if value.is_zero() {
            (vec![1], vec![one])
        } else {
            (vec![0, 1], vec![value.negate(context)?, one])
        };
        Ok(Self {
            degrees,
            coefficients,
            index: 0,
        })
    }

    /// The identity of the root `index` of `minpoly`, for one unit per term.
    fn of_polynomial(
        minpoly: &Polynomial<Rationals>,
        index: usize,
        context: &mut Context,
    ) -> Result<Self> {
        context.charge(minpoly.degrees().len() as u64)?;
        Ok(Self {
            degrees: minpoly.degrees().to_vec(),
            coefficients: minpoly.coefficients().to_vec(),
            index: index as u64,
        })
    }

    /// The rational of an identity of degree 1, whose only index is 0.
    fn rational(&self, context: &mut Context) -> Result<Option<Rational>> {
        if self.index != 0 {
            return Ok(None);
        }
        match self.coefficients.first() {
            Some(constant) if self.coefficients.len() > 1 => Ok(Some(constant.negate(context)?)),
            _ => Ok(Some(Rational::from(0_i64))),
        }
    }

    /// The polynomial, of degree at least 2, in `ring` when it is irreducible.
    fn irreducible_polynomial(
        &self,
        ring: &PolynomialRing<Rationals>,
        context: &mut Context,
    ) -> Result<Option<Polynomial<Rationals>>> {
        let polynomial = ring.sparse_polynomial(&self.degrees, &self.coefficients, context)?;
        match irreducible_factorization(ring, &polynomial, FACTOR_MAX_PRIMES, context)? {
            Some(_) => Ok(Some(polynomial)),
            None => Ok(None),
        }
    }

    /// The storage cost of a number with this identity apart from its isolating
    /// data: $(1, 4)$ and the rational for degree 1, and otherwise the index
    /// and the polynomial. A rational has no isolating data.
    pub(crate) fn storage(&self) -> Storage {
        let index = if self.degree() < 2 {
            0
        } else {
            bit_length(self.index)
        };
        self.storage_without_index()
            .saturating_add(Storage::new(0, index))
    }

    /// As [`storage`](Self::storage), without the bits of the index: a real root
    /// is stored with its index among the real roots, which may be smaller.
    pub(crate) fn storage_without_index(&self) -> Storage {
        if self.degree() < 2 {
            let value = match self.coefficients.first() {
                Some(constant) if self.coefficients.len() > 1 => constant.storage(),
                _ => Rational::from(0_i64).storage(),
            };
            return Storage::new(1, 4).saturating_add(value);
        }
        Storage::new(1, 4).saturating_add(sparse_storage_no_var(&self.degrees, &self.coefficients))
    }

    /// Whether `other` has the same polynomial, for one unit and one for each
    /// compared term.
    fn has_polynomial_of(&self, other: &Self, context: &mut Context) -> Result<bool> {
        context.charge(1)?;
        if self.degrees.len() != other.degrees.len() {
            return Ok(false);
        }
        for (position, degree) in self.degrees.iter().enumerate() {
            context.charge(1)?;
            if *degree != other.degrees[position]
                || self.coefficients[position] != other.coefficients[position]
            {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

impl RealAlgebraic {
    /// The minimal polynomial and the index among its real roots.
    pub(crate) fn identity(&self, context: &mut Context) -> Result<RootIdentity> {
        match &self.repr {
            RealAlgebraicRepr::Rational(value) => RootIdentity::of_rational(value, context),
            RealAlgebraicRepr::Irrational { minpoly, index, .. } => {
                RootIdentity::of_polynomial(minpoly, *index, context)
            }
        }
    }

    /// The number with this identity, whose index counts the real roots, or
    /// `None` when the polynomial is reducible or has no such root.
    ///
    /// # Errors
    ///
    /// `ResourceLimit` when the factorization, the isolation or the number
    /// exceeds a limit; the request failures of the charges; and
    /// `Fault(Internal)` for a broken invariant.
    pub(crate) fn from_identity(
        identity: &RootIdentity,
        context: &mut Context,
    ) -> Result<Option<Self>> {
        if identity.degree() < 2 {
            return match identity.rational(context)? {
                Some(value) => Ok(Some(Self::from_rational(&value, context)?)),
                None => Ok(None),
            };
        }
        restoring(context, |context| {
            let ring = PolynomialRing::new(Rationals, "x", context)?;
            let Some(minpoly) = identity.irreducible_polynomial(&ring, context)? else {
                return Ok(None);
            };
            let isolated = isolate_real_roots(&ring, &minpoly, context)?;
            let Some((index, root)) = selected(isolated.roots(), identity.index) else {
                return Ok(None);
            };
            let (lower, upper) = root.interval();
            let number = Self::from_repr(RealAlgebraicRepr::Irrational {
                minpoly,
                index,
                interval: (lower.clone(), upper.clone()),
            });
            number.check(context)?;
            Ok(Some(number))
        })
    }
}

impl ComplexAlgebraic {
    /// The minimal polynomial and the stored index: that among the real roots
    /// for a real number and that among all roots otherwise. The index among
    /// all roots of every number is
    /// [`index_among_all_roots`](ComplexAlgebraic::index_among_all_roots).
    pub(crate) fn identity(&self, context: &mut Context) -> Result<RootIdentity> {
        match (self.as_real(), self.nonreal_minpoly()) {
            (Some(real), _) => real.identity(context),
            (None, Some(minpoly)) => {
                RootIdentity::of_polynomial(minpoly, self.root_index(), context)
            }
            (None, None) => Err(internal("a complex number without a representation")),
        }
    }

    /// The index among all roots of the minimal polynomial, ordered by real
    /// and then imaginary part. The number holds it unless it is real and
    /// irrational; then all roots of the polynomial are isolated to find it.
    ///
    /// # Errors
    ///
    /// `ResourceLimit` when the isolation exceeds a limit; the request
    /// failures of the charges; and `Fault(Internal)` for a broken invariant.
    pub(crate) fn index_among_all_roots(&self, context: &mut Context) -> Result<u64> {
        let Some(minpoly) = self.as_real().and_then(RealAlgebraic::irrational_minpoly) else {
            return Ok(self.root_index() as u64);
        };
        restoring(context, |context| {
            let ring = PolynomialRing::new(Rationals, "x", context)?;
            let roots = isolate_irreducible_complex_roots(&ring, minpoly, context)?;
            roots
                .iter()
                .position(|root| root.as_real().is_some() && root.root_index() == self.root_index())
                .map(|position| position as u64)
                .ok_or_else(|| internal("a real root is missing from the list of all roots"))
        })
    }

    /// The number with this identity, whose index counts all roots, or `None`
    /// when the polynomial is reducible or has no such root.
    ///
    /// # Errors
    ///
    /// As [`RealAlgebraic::from_identity`].
    pub(crate) fn from_identity(
        identity: &RootIdentity,
        context: &mut Context,
    ) -> Result<Option<Self>> {
        if identity.degree() < 2 {
            return match RealAlgebraic::from_identity(identity, context)? {
                Some(real) => Ok(Some(Self::from_real(&real, context)?)),
                None => Ok(None),
            };
        }
        restoring(context, |context| {
            let ring = PolynomialRing::new(Rationals, "x", context)?;
            let Some(minpoly) = identity.irreducible_polynomial(&ring, context)? else {
                return Ok(None);
            };
            let roots = isolate_irreducible_complex_roots(&ring, &minpoly, context)?;
            let Some((_, number)) = selected(&roots, identity.index) else {
                return Ok(None);
            };
            number.check(context)?;
            Ok(Some(number.clone()))
        })
    }
}

impl ComplexRoots {
    /// The multiplicity and the identity of each root, whose index counts all
    /// roots of its polynomial.
    ///
    /// The list holds all roots of each polynomial in ascending order, so the
    /// index of a root is the number of the entries before it with the same
    /// polynomial, and nothing is isolated. Only that of an irrational real root
    /// is counted, for the charges of comparing its polynomial with those of the
    /// entries before it; the list has every other index.
    ///
    /// # Errors
    ///
    /// The request failures of the charges and `Fault(Internal)` for a broken
    /// invariant.
    pub(crate) fn identities(&self, context: &mut Context) -> Result<Vec<(u64, RootIdentity)>> {
        let mut entries: Vec<(u64, RootIdentity)> = Vec::with_capacity(self.roots.len());
        for root in &self.roots {
            let mut identity = root.value.identity(context)?;
            if root.value.as_real().is_some() && identity.degree() > 1 {
                identity.index = 0;
                for (_, earlier) in &entries {
                    if identity.has_polynomial_of(earlier, context)? {
                        identity.index += 1;
                    }
                }
            }
            entries.push((root.multiplicity, identity));
        }
        Ok(entries)
    }

    /// The list whose [`identities`](Self::identities) are `entries`, or `None`
    /// when there is none: the list that [`isolate_complex_roots`] gives for the
    /// product of the different polynomials of `entries` with their
    /// multiplicities.
    ///
    /// The number of the entries is compared with the degrees of the polynomials
    /// first, so nothing is factored or isolated for a list that is not
    /// complete.
    ///
    /// # Errors
    ///
    /// As [`isolate_complex_roots`], and `Fault(Unsupported)` for a reserved name
    /// of the variable.
    ///
    /// [`isolate_complex_roots`]: super::isolate_complex_roots
    pub(crate) fn from_identities(
        variable: &str,
        entries: &[(u64, RootIdentity)],
        context: &mut Context,
    ) -> Result<Option<Self>> {
        restoring(context, |context| {
            let ring = PolynomialRing::new(Rationals, variable, context)?;
            let Some(factors) = listed_factors(&ring, entries, context)? else {
                return Ok(None);
            };
            let mut borrowed = Vec::with_capacity(factors.len());
            for (polynomial, multiplicity) in &factors {
                borrowed.push((polynomial, *multiplicity));
            }
            let mut roots = Vec::with_capacity(entries.len());
            for (value, multiplicity) in isolate_factor_entries(&ring, &borrowed, true, context)? {
                roots.push(ComplexRoot {
                    value,
                    multiplicity,
                });
            }
            let list = Self {
                variable: Box::from(variable),
                roots,
                completeness: Completeness::Complete,
            };
            list.check(context)?;
            for (made, read) in list.identities(context)?.iter().zip(entries) {
                if made.0 != read.0
                    || made.1.index != read.1.index
                    || !made.1.has_polynomial_of(&read.1, context)?
                {
                    return Ok(None);
                }
            }
            Ok(Some(list))
        })
    }
}

/// The different polynomials of `entries` in the canonical order, each with the
/// multiplicity of its first entry, or `None` when their degrees do not add up
/// to the number of the entries or one of them is reducible.
fn listed_factors(
    ring: &PolynomialRing<Rationals>,
    entries: &[(u64, RootIdentity)],
    context: &mut Context,
) -> Result<Option<Vec<(Polynomial<Rationals>, u64)>>> {
    let mut different: Vec<&(u64, RootIdentity)> = Vec::new();
    let mut roots = 0_u64;
    for entry in entries {
        let mut known = false;
        for (_, earlier) in &different {
            if entry.1.has_polynomial_of(earlier, context)? {
                known = true;
                break;
            }
        }
        if !known {
            roots = roots.saturating_add(entry.1.degree());
            different.push(entry);
        }
    }
    if roots != entries.len() as u64 {
        return Ok(None);
    }
    let mut factors: Vec<(Polynomial<Rationals>, u64)> = Vec::with_capacity(different.len());
    for (multiplicity, identity) in different {
        let polynomial = if identity.degree() < 2 {
            ring.sparse_polynomial(&identity.degrees, &identity.coefficients, context)?
        } else {
            match identity.irreducible_polynomial(ring, context)? {
                Some(polynomial) => polynomial,
                None => return Ok(None),
            }
        };
        let mut position = factors.len();
        factors.push((polynomial, *multiplicity));
        while position > 0
            && compare_canonical_polynomial(
                &factors[position - 1].0,
                &factors[position].0,
                context,
            )? == Ordering::Greater
        {
            factors.swap(position - 1, position);
            position -= 1;
        }
    }
    Ok(Some(factors))
}

/// The number field whose minimal polynomial has these `degrees`, strictly
/// ascending up to the degree of the field, and `coefficients`, none 0 and the
/// last one 1, with this `embedding`; `None` when the polynomial is reducible or
/// the embedding is not below its degree. The polynomial is factored first, so
/// that a limit which the factorization exceeds is reported in either case.
///
/// # Errors
///
/// `ResourceLimit` when the factorization or the field exceeds a limit; the
/// request failures of the charges; and `Fault(Internal)` for a broken
/// invariant.
pub(crate) fn decoded_number_field(
    degrees: &[u64],
    coefficients: &[Rational],
    embedding: Option<u64>,
    context: &mut Context,
) -> Result<Option<NumberField>> {
    restoring(context, |context| {
        let ring = PolynomialRing::new(Rationals, "x", context)?;
        let polynomial = ring.sparse_polynomial(degrees, coefficients, context)?;
        let factorization =
            irreducible_factorization(&ring, &polynomial, FACTOR_MAX_PRIMES, context)?;
        let Some([only]) = factorization.as_ref().map(Factorization::factors) else {
            return Ok(None);
        };
        match embedding {
            None => Ok(Some(NumberField::new(only.certificate(), context)?)),
            Some(index) if polynomial.degree().is_some_and(|degree| index < degree) => {
                let field = NumberField::with_embedding(only.certificate(), index, context)?;
                Ok(Some(field))
            }
            Some(_) => Ok(None),
        }
    })
}

/// The result of `operation`, after which the context retains what it did
/// before.
fn restoring<T>(
    context: &mut Context,
    operation: impl FnOnce(&mut Context) -> Result<T>,
) -> Result<T> {
    let mark = context.mark();
    let result = operation(context);
    context.restore(mark);
    result
}

/// The root of `roots` at `index` with its position, or `None` past the last.
fn selected<R>(roots: &[R], index: u64) -> Option<(usize, &R)> {
    let position = usize::try_from(index).ok()?;
    roots.get(position).map(|root| (position, root))
}
