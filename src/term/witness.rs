//! The bases that occur with a negative exponent, and the witnesses that keep
//! the points where a term is undefined when a simplification would drop them.
//!
//! Write $N(t)$ for the set of bases that occur with a negative exponent in
//! a term $t$. A constant is an exact number other than 0, so it is never an
//! element of $N$: a negative power of a constant adds no base, and its node
//! does not count as holding a negative power.
//!
//! A *scoped call* ([`formal::is_scoped_call`]) is a `piecewise` that holds a
//! negative power, a `substitute` whose target holds one, or a `derivative`
//! whose first operand holds a scoped call. A negative power inside it does
//! not say where the call is undefined: its base may lie in a branch that is
//! not selected, or in the scope of a bound name. So the witnesses keep such
//! a call as a whole and read nothing inside it.
//!
//! The *open poles* $P(t)$ of a term are the bases of its negative powers
//! outside every scoped call, and its scoped calls outside every other one. An
//! open pole $e$ is kept by one factor $w(e)$, its *keeper*: $w(b) = b^{-1}$
//! for a base and $w(p) = p$ for a call. $\max P(t)$ are the elements of $P(t)$
//! that are open poles of no base in $P(t)$; what a call holds inside is no open
//! pole. Sums, products and powers never shrink $P$:
//! where they would lose an open pole, the term keeps a witness of it. A
//! special form that becomes a scoped call covers the open poles of its
//! operands by itself, and $N$ holds the bases inside it too, so no constructor
//! of a value shrinks $N$, except a `piecewise` that selects a branch. There
//! are three witness shapes:
//!
//! - the zero product $0 \cdot \prod_{e \in \max P} w(e)$, or the number 0
//!   when the set is empty;
//! - the one $w(e)^0$, a power with exponent 0 of such a factor; for a set, the
//!   product of the ones of its maximal elements;
//! - in a sum, one monomial with coefficient 0 whose core is
//!   $\prod_{e} w(e)$ over the open poles that the other monomials do not
//!   cover.
//!
//! Since every open pole that is not maximal lies inside a maximal one, the
//! witnesses of $\max P$ keep all of $P$. The traversal that collects $P$ also
//! collects its inner poles, the open poles of the bases of its negative powers,
//! so $\max P$ is $P$ without its inner poles, one set difference away.
//!
//! A base that is a sum is taken by its primitive part, here and inside the
//! witnesses: a power raises the primitive part $p$ of a sum $s = c \cdot p$,
//! so every base of a canonical term that is a sum is primitive, and $N$ and
//! the witnesses read them as they are. The content $c$ is not 0, so $s$ and
//! $p$ are 0 at the same points, and keeping $p$ keeps every point where $s$
//! raised to a negative power is undefined.

use std::cmp::Ordering;

use crate::number::Rational;
use crate::{Context, Result};

use super::Term;
use super::formal;
use super::node::{self, TermShape, first_child};
use super::order;
use super::sort;

/// Open poles of some terms: the bases and the scoped calls among them, each
/// list sorted and without repetitions.
pub(super) struct Poles {
    bases: Vec<Term>,
    calls: Vec<Term>,
}

impl Poles {
    /// Whether there is no pole.
    pub(super) fn is_empty(&self) -> bool {
        self.bases.is_empty() && self.calls.is_empty()
    }

    /// The poles that `covered` does not hold.
    pub(super) fn without(&self, covered: &Self, context: &mut Context) -> Result<Self> {
        Ok(Self {
            bases: difference(&self.bases, &covered.bases, context)?,
            calls: difference(&self.calls, &covered.calls, context)?,
        })
    }
}

/// The poles that a traversal found, in the order of the walk and with their
/// repetitions; the inner ones are open poles of the base of a negative power
/// and are in the other lists too.
struct Occurrences {
    bases: Vec<Term>,
    inner_bases: Vec<Term>,
    calls: Vec<Term>,
    inner_calls: Vec<Term>,
}

/// $N$ of `roots`: the bases that occur with a negative exponent in any of
/// `roots`, inside a scoped call too, sorted and without repetitions. Charges
/// one unit per node visited; a subterm without a negative power is not
/// entered.
pub(super) fn negative_bases(roots: &[Term], context: &mut Context) -> Result<Vec<Term>> {
    let found = occurrences(roots, true, context)?;
    sort::unique_sorted(&found.bases, context)
}

/// $P$ of `roots`, from one traversal as in [`negative_bases`] that enters no
/// scoped call.
pub(super) fn open_poles(roots: &[Term], context: &mut Context) -> Result<Poles> {
    let found = occurrences(roots, false, context)?;
    unique_poles(&found.bases, &found.calls, context)
}

/// $P$ of `roots` and its inner poles, the open poles of the bases of its
/// negative powers, from one traversal: one unit per node visited, then the
/// sorting and merging of the lists.
pub(super) fn open_poles_with_inner(
    roots: &[Term],
    context: &mut Context,
) -> Result<(Poles, Poles)> {
    let found = occurrences(roots, false, context)?;
    let all = unique_poles(&found.bases, &found.calls, context)?;
    let inner = unique_poles(&found.inner_bases, &found.inner_calls, context)?;
    Ok((all, inner))
}

/// $\max P$ of `roots`: $P$ without its inner poles.
pub(super) fn maximal_poles(roots: &[Term], context: &mut Context) -> Result<Poles> {
    let (all, inner) = open_poles_with_inner(roots, context)?;
    all.without(&inner, context)
}

/// The poles `bases` and `calls`, sorted and without repetitions.
fn unique_poles(bases: &[Term], calls: &[Term], context: &mut Context) -> Result<Poles> {
    Ok(Poles {
        bases: sort::unique_sorted(bases, context)?,
        calls: sort::unique_sorted(calls, context)?,
    })
}

/// Every occurrence of a pole in `roots`. With `enter_scoped`, a scoped call
/// is entered like any other term, and the bases found are all of $N$;
/// otherwise it is recorded as a whole. A frame of the stack holds a term and
/// whether it lies inside the base of a negative power.
fn occurrences(roots: &[Term], enter_scoped: bool, context: &mut Context) -> Result<Occurrences> {
    let mut found = Occurrences {
        bases: Vec::new(),
        inner_bases: Vec::new(),
        calls: Vec::new(),
        inner_calls: Vec::new(),
    };
    let mut stack = Vec::with_capacity(roots.len());
    push_tagged(&mut stack, roots, false);
    while let Some((term, inside)) = stack.pop() {
        context.charge(1)?;
        visit(&term, inside, enter_scoped, &mut stack, &mut found)?;
    }
    Ok(found)
}

/// Takes one term of the walk: nothing when it holds no negative power, the
/// call itself for a scoped call that is not entered, and otherwise its own
/// base when it is a negative power, and its children. They lie inside the
/// base of a negative power when `term` does or is a negative power itself.
fn visit(
    term: &Term,
    inside: bool,
    enter_scoped: bool,
    stack: &mut Vec<(Term, bool)>,
    found: &mut Occurrences,
) -> Result<()> {
    if !term.0.negative {
        return Ok(());
    }
    if !enter_scoped && formal::is_scoped_call(term) {
        record(term, inside, &mut found.calls, &mut found.inner_calls);
        return Ok(());
    }
    let negative_power = node::is_negative_power(&term.0.shape);
    if negative_power {
        let base = first_child(term)?;
        record(&base, inside, &mut found.bases, &mut found.inner_bases);
    }
    push_tagged(stack, &term.0.children, inside || negative_power);
    Ok(())
}

/// Adds `pole` to `all`, and to `inner` too when it lies inside the base of a
/// negative power.
fn record(pole: &Term, inside: bool, all: &mut Vec<Term>, inner: &mut Vec<Term>) {
    if inside {
        inner.push(pole.clone());
    }
    all.push(pole.clone());
}

/// Pushes clones of `terms` onto `stack`, each with the flag `inside`.
fn push_tagged(stack: &mut Vec<(Term, bool)>, terms: &[Term], inside: bool) {
    let mut index = 0;
    while index < terms.len() {
        stack.push((terms[index].clone(), inside));
        index += 1;
    }
}

/// The elements of the sorted list `all` that the sorted list `covered` does
/// not hold, in order; one unit per element of `all` and the comparisons of
/// a binary search.
fn difference(all: &[Term], covered: &[Term], context: &mut Context) -> Result<Vec<Term>> {
    let mut rest = Vec::new();
    let mut index = 0;
    while index < all.len() {
        context.charge(1)?;
        if !sort::contains(covered, &all[index], context)? {
            rest.push(all[index].clone());
        }
        index += 1;
    }
    Ok(rest)
}

/// The keepers of `poles` in the order of the factors of a product, that of
/// their keys: $b$ for $b^{-1}$ and $p$ for a call $p$. A call that is also a
/// base is an inner pole, so no two maximal poles have the same key.
fn keepers(poles: &Poles, context: &mut Context) -> Result<Vec<Term>> {
    let (bases, calls) = (&poles.bases, &poles.calls);
    let mut result = Vec::with_capacity(bases.len().saturating_add(calls.len()));
    let mut base = 0;
    let mut call = 0;
    while base < bases.len() || call < calls.len() {
        if takes_call(bases, base, calls, call, context)? {
            result.push(calls[call].clone());
            call += 1;
        } else {
            result.push(reciprocal(&bases[base], context)?);
            base += 1;
        }
    }
    Ok(result)
}

/// Whether the next factor of the merge in [`keepers`] is the call at `call`
/// and not the reciprocal of the base at `base`; at least one list has an
/// element left.
fn takes_call(
    bases: &[Term],
    base: usize,
    calls: &[Term],
    call: usize,
    context: &mut Context,
) -> Result<bool> {
    if call >= calls.len() {
        return Ok(false);
    }
    if base >= bases.len() {
        return Ok(true);
    }
    Ok(order::compare(&calls[call], &bases[base], context)? == Ordering::Less)
}

/// $b^{-1}$. A base with a negative exponent is never a number or a product,
/// a base that is a sum is primitive, and the power never merges with it, so
/// the node is canonical.
fn reciprocal(base: &Term, context: &mut Context) -> Result<Term> {
    node::make(TermShape::Power(-1), vec![base.clone()], context)
}

/// The ones $w(e)^0$ of `poles`, in the order of the factors of a product:
/// the key of a one is $w(e)$ itself, and a call comes before a power.
pub(super) fn ones(poles: &Poles, context: &mut Context) -> Result<Vec<Term>> {
    let calls = ones_of_calls(&poles.calls, context)?;
    with_ones_of_bases(calls, &poles.bases, context)
}

/// The ones $p^0$ of the scoped calls `calls`, in order.
fn ones_of_calls(calls: &[Term], context: &mut Context) -> Result<Vec<Term>> {
    let mut result = Vec::with_capacity(calls.len());
    let mut index = 0;
    while index < calls.len() {
        result.push(one(calls[index].clone(), context)?);
        index += 1;
    }
    Ok(result)
}

/// `ones` and then the ones $(b^{-1})^0$ of `bases`, in order.
fn with_ones_of_bases(
    mut ones: Vec<Term>,
    bases: &[Term],
    context: &mut Context,
) -> Result<Vec<Term>> {
    let mut index = 0;
    while index < bases.len() {
        let inverse = reciprocal(&bases[index], context)?;
        ones.push(one(inverse, context)?);
        index += 1;
    }
    Ok(ones)
}

/// The one $w^0$ of the keeper $w$.
fn one(keeper: Term, context: &mut Context) -> Result<Term> {
    node::make(TermShape::Power(0), vec![keeper], context)
}

/// $0 \cdot \prod_{e} w(e)$ over `poles`, or the number 0 when there are
/// none.
pub(super) fn zero_with(poles: &Poles, context: &mut Context) -> Result<Term> {
    if poles.is_empty() {
        return node::number(Rational::from(0), context);
    }
    let factors = keepers(poles, context)?;
    node::make(TermShape::Product(Rational::from(0)), factors, context)
}

/// $t^0$: the number 1 when $t$ holds no negative power, and otherwise the
/// product of the ones $w(e)^0$ of $\max P(t)$.
pub(super) fn power_zero(term: &Term, context: &mut Context) -> Result<Term> {
    if !term.0.negative {
        return node::number(Rational::from(1), context);
    }
    let top = maximal_poles(std::slice::from_ref(term), context)?;
    let factors = ones(&top, context)?;
    lone_or_product(factors, context)
}

/// The core of the zero monomial of a sum: $\prod_{e} w(e)$ over `poles`,
/// which are not empty, or the factor alone for one pole.
pub(super) fn witness_core(poles: &Poles, context: &mut Context) -> Result<Term> {
    let factors = keepers(poles, context)?;
    lone_or_product(factors, context)
}

/// The only one of `factors`, or their product with the coefficient 1.
fn lone_or_product(mut factors: Vec<Term>, context: &mut Context) -> Result<Term> {
    if factors.len() == 1 {
        return match factors.pop() {
            Some(factor) => Ok(factor),
            None => Err(node::internal("a witness disappeared")),
        };
    }
    node::make(TermShape::Product(Rational::from(1)), factors, context)
}
