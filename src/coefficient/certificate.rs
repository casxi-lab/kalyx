//! Crate-internal irreducibility certificates for univariate polynomials over
//! $\mathbb{Q}$.
//!
//! An [`IrreducibleCertificate`] witnesses that a univariate polynomial over
//! [`Rationals`] is monic, has degree at least `1`, and passed the checked
//! factorization and irreducibility verification path. Its field is private
//! and its only constructor, [`IrreducibleCertificate::new_checked`], requires
//! a [`VerifiedIrreducible`] token minted exclusively by the checked
//! factorization pipeline while re-verifying the structural invariants.
//!
//! The module lies in the provable-subset directory `src/coefficient/` and
//! uses no loops, closures, `unsafe`, interior mutability, or conditional
//! compilation outside test modules.

use crate::algebra::VerifiedIrreducible;
use crate::coefficient::Rationals;
use crate::number::Rational;
use crate::polynomial::Polynomial;
use crate::{Error, FaultKind, Result};

/// A crate-internal certificate attesting that its polynomial in
/// $\mathbb{Q}[x]$ is monic, of degree at least `1`, and verified irreducible.
///
/// Downstream number-field constructors consume this certificate so they never
/// accept an unverified polynomial. External crates cannot name or construct
/// this type.
#[derive(Clone, Debug)]
pub(crate) struct IrreducibleCertificate {
    // Invariant: monic, degree >= 1, and verified irreducible over Q.
    polynomial: Polynomial<Rationals>,
}

/// Builds the internal fault returned when a structural invariant of an
/// irreducibility certificate fails.
fn invariant_fault(message: &str) -> Error {
    Error::new(FaultKind::Internal, None, message)
}

impl IrreducibleCertificate {
    /// Constructs an [`IrreducibleCertificate`] from a verified polynomial
    /// and a [`VerifiedIrreducible`] witness minted by the checked
    /// factorization path.
    ///
    /// Re-verifies that `polynomial` is non-zero, has degree at least `1`, and
    /// has leading coefficient `1`.
    ///
    /// # Errors
    ///
    /// Returns `Fault(Internal)` if `polynomial` is zero, constant, or not
    /// monic.
    pub(crate) fn new_checked(
        polynomial: Polynomial<Rationals>,
        _witness: VerifiedIrreducible,
    ) -> Result<Self> {
        let degree = match polynomial.degree() {
            Some(deg) => deg,
            None => {
                return Err(invariant_fault(
                    "irreducible certificate requires a non-zero polynomial",
                ));
            }
        };
        if degree < 1 {
            return Err(invariant_fault(
                "irreducible certificate requires degree at least 1",
            ));
        }
        let coefficients = polynomial.coefficients();
        let leading = match coefficients.last() {
            Some(coeff) => coeff,
            None => {
                return Err(invariant_fault(
                    "irreducible certificate is missing its leading coefficient",
                ));
            }
        };
        if *leading != Rational::from(1_i64) {
            return Err(invariant_fault(
                "irreducible certificate requires a monic polynomial",
            ));
        }
        Ok(Self { polynomial })
    }

    /// The verified monic irreducible polynomial of degree at least `1`.
    #[must_use]
    pub(crate) const fn polynomial(&self) -> &Polynomial<Rationals> {
        &self.polynomial
    }
}
