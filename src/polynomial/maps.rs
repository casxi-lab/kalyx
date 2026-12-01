//! The map of a polynomial along a map of coefficients, coefficient by
//! coefficient: the polynomial over the source of a `CoefficientMap` mapped
//! into the polynomial ring over its target.
//!
//! The terms are mapped in increasing degree. The image of each coefficient
//! is tested for zero by the coefficient ring of the target and written at
//! the degree of its term when it is not zero; the first coefficient outside
//! the domain of the map ends the walk with the result state
//! `MapResult::NotInDomain`. While the image is built, a frame of the
//! context holds its storage cost: the map takes a mark of the context on
//! entry, enters the frame, and after each term that it writes records the
//! cost of the terms written so far as the cost of the frame. A walk that
//! ends outside the domain, or with an error, restores the mark, which
//! closes the frame; a walk that ends inside the domain leaves the frame and
//! then checks the image as every result is checked.
//!
//! The walk charges only the map of each coefficient, the zero test of each
//! image and the frame: one unit to enter it and one for each cost that it
//! records, each a charge point of the context. A map charges at least one
//! unit for every element, so every step of the walk is charged.

use std::convert::Infallible;

use crate::coefficient::{CoefficientMap, CoefficientRing, MapResult};
use crate::context::{Frame, Storage};
use crate::{Context, Result};

use super::terms::{PolynomialTerms, internal};
use super::{Polynomial, PolynomialRing, arithmetic, saturated};

/// The polynomial `polynomial` over the source of `map`, mapped by `map`
/// coefficient by coefficient into `ring`, whose coefficient ring is the
/// target of `map`; or `MapResult::NotInDomain` when a coefficient lies
/// outside the domain of `map`.
pub(super) fn map<K, M>(
    ring: &PolynomialRing<K>,
    map: &M,
    polynomial: &Polynomial<M::Source>,
    context: &mut Context,
) -> Result<MapResult<Polynomial<K>>>
where
    K: CoefficientRing<Undecided = Infallible>,
    M: CoefficientMap<Target = K>,
{
    let mark = context.mark();
    let frame = context.enter_frame()?;
    match mapped_terms(ring, map, &polynomial.terms, &frame, context) {
        Ok(Some(terms)) => {
            // The frame is left first, so that the check of the image does
            // not count its cost twice.
            context.leave_frame(frame);
            let image = arithmetic::admit(ring, terms, context)?;
            Ok(MapResult::Mapped(image))
        }
        Ok(None) => {
            // Closes the frame, whose token is then stale and dropped.
            context.restore(mark);
            Ok(MapResult::NotInDomain)
        }
        Err(error) => {
            context.restore(mark);
            Err(error)
        }
    }
}

/// The images of `terms` in increasing degree, without those that the zero
/// test of the coefficient ring of `ring` finds zero, or `None` at the first
/// coefficient outside the domain of `map`. Records the cost of the terms
/// written so far as the cost of `frame` after each term that it writes.
fn mapped_terms<K, M>(
    ring: &PolynomialRing<K>,
    map: &M,
    terms: &PolynomialTerms<<M::Source as CoefficientRing>::Element>,
    frame: &Frame,
    context: &mut Context,
) -> Result<Option<PolynomialTerms<K::Element>>>
where
    K: CoefficientRing<Undecided = Infallible>,
    M: CoefficientMap<Target = K>,
{
    let mut mapped = PolynomialTerms::with_capacity(terms.len());
    let mut index = 0;
    while index < terms.len() {
        if !map_term(ring, map, (terms, index), &mut mapped, frame, context)? {
            return Ok(None);
        }
        index += 1;
    }
    Ok(Some(mapped))
}

/// Maps the term at `index` of `terms`: `false` when its coefficient lies
/// outside the domain of `map`; otherwise its image is written to `mapped`
/// unless the zero test finds it zero, and after a written term the cost of
/// `mapped` is recorded as the cost of `frame`.
fn map_term<K, M>(
    ring: &PolynomialRing<K>,
    map: &M,
    source: (
        &PolynomialTerms<<M::Source as CoefficientRing>::Element>,
        usize,
    ),
    mapped: &mut PolynomialTerms<K::Element>,
    frame: &Frame,
    context: &mut Context,
) -> Result<bool>
where
    K: CoefficientRing<Undecided = Infallible>,
    M: CoefficientMap<Target = K>,
{
    let (terms, index) = source;
    let (degree, coefficient) = match terms.term(index) {
        Some(term) => term,
        None => return Err(internal("a mapped term past the last term")),
    };
    let image = match map.map(coefficient, context)? {
        MapResult::Mapped(image) => image,
        MapResult::NotInDomain => return Ok(false),
    };
    if arithmetic::is_zero(&ring.coefficients, &image, context)? {
        return Ok(true);
    }
    // The degrees of the source strictly increase, so the term is written
    // above the last one.
    mapped.push(&ring.coefficients, degree, image)?;
    context.set_frame_cost(frame, written_cost(ring, mapped))?;
    Ok(true)
}

/// The storage cost of the terms written so far, by the formula of
/// [`PolynomialRing::storage`], with the variable name of `ring`.
fn written_cost<K: CoefficientRing>(
    ring: &PolynomialRing<K>,
    terms: &PolynomialTerms<K::Element>,
) -> Storage {
    let (nodes, bytes) = terms.cost(ring.variable.len() as u64);
    Storage::new(saturated(nodes), saturated(bytes))
}
