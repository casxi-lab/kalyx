//! Real relations ([`RealRelation`]) pairing a variable with its solution set,
//! domain set, [`Completeness`], and optional unsolved residual condition.

use std::boxed::Box;
use std::marker::PhantomData;
use std::rc::Rc;

use crate::context::{Storage, StorageCost};
use crate::term::Term;
use crate::{Completeness, Context, Error, FaultKind, LimitScope, Result};

use super::interval::RealSet;
use super::{check_storage_parts, internal};

/// Result of solving or combining univariate real inequalities and boolean
/// conditions over $\mathbb{R}$.
///
/// A `RealRelation` carries:
///
/// - [`variable`](RealRelation::variable): the univariate symbol name;
/// - [`solutions`](RealRelation::solutions): canonical [`RealSet`] of proved
///   solutions (always a subset of [`domain`](RealRelation::domain));
/// - [`domain`](RealRelation::domain): canonical [`RealSet`] where all
///   rational subexpressions are defined (excluding poles and removable holes);
/// - [`completeness`](RealRelation::completeness): [`Completeness::Complete`]
///   when exact rational analysis settled the relation,
///   [`Completeness::PartialWithResidual`] when part was settled and a residual
///   condition remains, or [`Completeness::Unsolved`] when only a residual
///   condition remains;
/// - [`residual`](RealRelation::residual): `None` when `Complete`, or
///   `Some(&Term)` (a condition term) when `PartialWithResidual` or `Unsolved`.
///
/// `RealRelation` keeps all fields private, omits `PartialEq`, `Eq`, `Ord`,
/// and `Hash`, and is not `Send`:
///
/// ```compile_fail,E0369
/// use kalyx::context::CancelFlag;
/// use kalyx::real_sets::solve_condition;
/// use kalyx::term::Term;
/// use kalyx::{Context, Limits};
///
/// let mut context = Context::new(Limits::new(), CancelFlag::new());
/// let cond = Term::truth(true, &mut context).unwrap();
/// let rel = solve_condition(&cond, "x", &mut context).unwrap();
/// let _same = rel == rel.clone();
/// ```
///
/// ```compile_fail,E0277
/// use kalyx::context::CancelFlag;
/// use kalyx::real_sets::solve_condition;
/// use kalyx::term::Term;
/// use kalyx::{Context, Limits};
///
/// let mut context = Context::new(Limits::new(), CancelFlag::new());
/// let cond = Term::truth(true, &mut context).unwrap();
/// let rel = solve_condition(&cond, "x", &mut context).unwrap();
/// std::thread::spawn(move || drop(rel));
/// ```
#[derive(Clone, Debug)]
pub struct RealRelation {
    variable: Box<str>,
    solutions: RealSet,
    domain: RealSet,
    completeness: Completeness,
    residual: Option<Term>,
    _not_send: PhantomData<Rc<()>>,
}

impl RealRelation {
    pub(crate) fn from_parts(
        variable: &str,
        solutions: RealSet,
        domain: RealSet,
        completeness: Completeness,
        residual: Option<Term>,
        context: &mut Context,
    ) -> Result<Self> {
        let relation = Self {
            variable: Box::from(variable),
            solutions,
            domain,
            completeness,
            residual,
            _not_send: PhantomData,
        };
        relation.check_storage_exact(context)?;
        Ok(relation)
    }

    /// Name of the univariate symbol.
    #[must_use]
    pub fn variable(&self) -> &str {
        &self.variable
    }

    /// Canonical solution set (always a subset of [`domain`](Self::domain)).
    #[must_use]
    pub const fn solutions(&self) -> &RealSet {
        &self.solutions
    }

    /// Canonical domain set (excluding poles and removable denominator holes).
    #[must_use]
    pub const fn domain(&self) -> &RealSet {
        &self.domain
    }

    /// Completeness witness for this relation.
    #[must_use]
    pub const fn completeness(&self) -> Completeness {
        self.completeness
    }

    /// Unsolved residual condition term when [`completeness`](Self::completeness)
    /// is not [`Completeness::Complete`], or `None` when complete.
    #[must_use]
    pub const fn residual(&self) -> Option<&Term> {
        self.residual.as_ref()
    }

    /// Logical storage cost of this relation.
    #[must_use]
    pub fn storage(&self) -> Storage {
        <Self as StorageCost>::storage(self)
    }

    /// Charged structural equality of two canonical relations.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit`, `Cancelled`, `DeadlineExceeded`, or
    /// `Fault(Internal)`.
    pub fn equals(&self, other: &Self, context: &mut Context) -> Result<bool> {
        let mark = context.mark();
        let result = self.equals_inner(other, context);
        context.restore(mark);
        result
    }

    fn equals_inner(&self, other: &Self, context: &mut Context) -> Result<bool> {
        self.check(context)?;
        other.check(context)?;
        context.charge(1)?;
        if self.variable != other.variable || self.completeness != other.completeness {
            return Ok(false);
        }
        if !self.solutions.equals_inner(&other.solutions, context)? {
            return Ok(false);
        }
        if !self.domain.equals_inner(&other.domain, context)? {
            return Ok(false);
        }
        match (&self.residual, &other.residual) {
            (None, None) => Ok(true),
            (Some(a), Some(b)) => a.equals(b, context),
            (Some(_), None) | (None, Some(_)) => Ok(false),
        }
    }

    /// Conjunction `self ∧ other` of two relations over the same variable.
    ///
    /// Intersects both domains and solution sets (`domain = self.domain ∩ other.domain`,
    /// `solutions = (self.solutions ∩ other.solutions) ∩ domain`), combines
    /// completeness conservatively via [`Completeness::and`], and retains any
    /// unsolved residual condition.
    ///
    /// # Errors
    ///
    /// Returns `Fault(VariableMismatch)` when variables differ, `ResourceLimit`,
    /// `Cancelled`, `DeadlineExceeded`, or `Fault(Internal)`.
    pub fn and(&self, other: &Self, context: &mut Context) -> Result<Self> {
        let mark = context.mark();
        let result = self.and_inner(other, context);
        context.restore(mark);
        result
    }

    pub(crate) fn and_inner(&self, other: &Self, context: &mut Context) -> Result<Self> {
        self.check(context)?;
        other.check(context)?;
        if self.variable != other.variable {
            return Err(Error::new(
                FaultKind::VariableMismatch,
                None,
                "real relations have different variables",
            ));
        }
        context.charge(1)?;

        let domain = self.domain.intersection_inner(&other.domain, context)?;
        let raw_solutions = self
            .solutions
            .intersection_inner(&other.solutions, context)?;
        let solutions = raw_solutions.intersection_inner(&domain, context)?;
        let completeness = self.completeness.and(other.completeness);
        let residual = match (&self.residual, &other.residual) {
            (None, None) => None,
            (Some(r), None) | (None, Some(r)) => Some(r.clone()),
            (Some(a), Some(b)) => Some(Term::and(&[a.clone(), b.clone()], context)?),
        };
        Self::from_parts(
            &self.variable,
            solutions,
            domain,
            completeness,
            residual,
            context,
        )
    }

    /// Disjunction `self ∨ other` of two relations over the same variable.
    ///
    /// Intersects the domains (`domain = self.domain ∩ other.domain`), restricts
    /// the union of solution sets to `domain`, combines completeness
    /// conservatively via [`Completeness::and`], and retains any unsolved
    /// residual condition.
    ///
    /// # Errors
    ///
    /// Returns `Fault(VariableMismatch)` when variables differ, `ResourceLimit`,
    /// `Cancelled`, `DeadlineExceeded`, or `Fault(Internal)`.
    pub fn or(&self, other: &Self, context: &mut Context) -> Result<Self> {
        let mark = context.mark();
        let result = self.or_inner(other, context);
        context.restore(mark);
        result
    }

    pub(crate) fn or_inner(&self, other: &Self, context: &mut Context) -> Result<Self> {
        self.check(context)?;
        other.check(context)?;
        if self.variable != other.variable {
            return Err(Error::new(
                FaultKind::VariableMismatch,
                None,
                "real relations have different variables",
            ));
        }
        context.charge(1)?;

        let domain = self.domain.intersection_inner(&other.domain, context)?;
        let raw_solutions = self.solutions.union_inner(&other.solutions, context)?;
        let solutions = raw_solutions.intersection_inner(&domain, context)?;
        let completeness = self.completeness.and(other.completeness);
        let residual = match (&self.residual, &other.residual) {
            (None, None) => None,
            (Some(r), None) | (None, Some(r)) => Some(r.clone()),
            (Some(a), Some(b)) => Some(Term::or(&[a.clone(), b.clone()], context)?),
        };
        Self::from_parts(
            &self.variable,
            solutions,
            domain,
            completeness,
            residual,
            context,
        )
    }

    /// Negation `¬self` within `self.domain`.
    ///
    /// Keeps `domain` unchanged. When `self` is [`Completeness::Complete`], the
    /// solution set is the exact relative complement `domain \ solutions`. When
    /// `self` carries an unsolved residual, the negated residual is retained
    /// conservatively and `solutions` is empty so no unproven point is claimed.
    ///
    /// # Errors
    ///
    /// Returns `ResourceLimit`, `Cancelled`, `DeadlineExceeded`, or
    /// `Fault(Internal)`.
    pub fn not(&self, context: &mut Context) -> Result<Self> {
        let mark = context.mark();
        let result = self.not_inner(context);
        context.restore(mark);
        result
    }

    pub(crate) fn not_inner(&self, context: &mut Context) -> Result<Self> {
        self.check(context)?;
        context.charge(1)?;

        let domain = self.domain.clone();
        match self.completeness {
            Completeness::Complete => {
                let solutions = domain.difference_inner(&self.solutions, context)?;
                Self::from_parts(
                    &self.variable,
                    solutions,
                    domain,
                    Completeness::Complete,
                    None,
                    context,
                )
            }
            Completeness::PartialWithResidual | Completeness::Unsolved => {
                let Some(res) = &self.residual else {
                    return Err(internal("non-complete real relation is missing residual"));
                };
                let solutions = RealSet::empty_inner(context)?;
                let neg_residual = Term::not(res, context)?;
                Self::from_parts(
                    &self.variable,
                    solutions,
                    domain,
                    self.completeness,
                    Some(neg_residual),
                    context,
                )
            }
        }
    }

    pub(crate) fn storage_checked(&self) -> (Option<u64>, Option<u64>) {
        let header_bytes = (self.variable.len() as u64).checked_add(8);
        let (sn, sb) = self.solutions.storage_checked();
        let (dn, db) = self.domain.storage_checked();
        let (res_nodes, res_bytes) = match &self.residual {
            Some(term) => {
                let s = term.storage();
                (Some(s.nodes), Some(s.bytes))
            }
            None => (Some(0), Some(0)),
        };
        let nodes = sn
            .and_then(|x| 1_u64.checked_add(x))
            .and_then(|acc| dn.and_then(|y| acc.checked_add(y)))
            .and_then(|acc| res_nodes.and_then(|z| acc.checked_add(z)));
        let bytes = header_bytes
            .and_then(|h| sb.and_then(|x| h.checked_add(x)))
            .and_then(|acc| db.and_then(|y| acc.checked_add(y)))
            .and_then(|acc| res_bytes.and_then(|z| acc.checked_add(z)));
        (nodes, bytes)
    }

    pub(crate) fn check_storage_exact(&self, context: &Context) -> Result<()> {
        check_storage_parts(&[self.storage_checked()], context, LimitScope::Value)
    }

    pub(crate) fn check(&self, context: &mut Context) -> Result<()> {
        self.solutions.check(context)?;
        self.domain.check(context)?;
        match (self.completeness, &self.residual) {
            (Completeness::Complete, None) => {}
            (Completeness::PartialWithResidual | Completeness::Unsolved, Some(term)) => {
                if !term.is_condition() {
                    return Err(internal("real relation residual is not a condition term"));
                }
                context.check_storage(term.storage(), LimitScope::Value)?;
            }
            _ => {
                return Err(internal(
                    "real relation completeness and residual presence disagree",
                ));
            }
        }
        self.check_storage_exact(context)
    }
}

impl StorageCost for RealRelation {
    /// Logical storage cost: `(1, variable.len() + 8) + solutions.storage() +
    /// domain.storage() + residual.storage()`, saturating at `u64::MAX`.
    fn storage(&self) -> Storage {
        let mut total = Storage::new(1, (self.variable.len() as u64).saturating_add(8))
            .saturating_add(self.solutions.storage())
            .saturating_add(self.domain.storage());
        if let Some(term) = &self.residual {
            total = total.saturating_add(term.storage());
        }
        total
    }
}
