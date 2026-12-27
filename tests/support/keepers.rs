//! What the witnesses of a canonical form keep, straight from the rules of
//! "Negative exponents and witnesses" in `docs/components/terms/contract.md`
//! and through the public interface of a term only. The unit tests of
//! `src/term.rs` check it on fixed terms, and `tests/scoped_calls.rs` on random
//! ones.

use super::{CallClass, Context, Term, TermKind};

/// Whether `term` holds a negative power of a base that is not a constant.
fn holds_negative(term: &Term) -> bool {
    matches!(term.as_power(), Some((base, k)) if k < 0 && base.kind() != TermKind::Constant)
        || term.children().iter().any(holds_negative)
}

/// Whether `term` is a scoped call: a `piecewise` that holds a negative power
/// of a base that is not a constant, a `substitute` whose target holds one, or
/// a `derivative` whose first operand holds a scoped call.
pub fn is_scoped(term: &Term) -> bool {
    match (term.call_class(), term.as_call()) {
        (Some(CallClass::Formal), Some("piecewise")) => holds_negative(term),
        (Some(CallClass::Formal), Some("substitute")) => holds_negative(&term.children()[0]),
        (Some(CallClass::Formal), Some("derivative")) => holds_scoped(&term.children()[0]),
        _ => false,
    }
}

/// Whether `term` is a scoped call or holds one at any depth.
pub fn holds_scoped(term: &Term) -> bool {
    is_scoped(term) || term.children().iter().any(holds_scoped)
}

/// Whether `term` is a keeper: the reciprocal of a base that is not a constant,
/// or a scoped call.
fn is_keeper(term: &Term) -> bool {
    is_scoped(term)
        || matches!(term.as_power(), Some((base, -1)) if base.kind() != TermKind::Constant)
}

/// The open poles of `terms`, each written as its keeper.
fn open_poles(terms: &[Term], c: &mut Context) -> Vec<Term> {
    let mut found = Vec::new();
    for term in terms {
        if is_scoped(term) {
            found.push(term.clone());
            continue;
        }
        if let Some((base, k)) = term.as_power()
            && k < 0
            && base.kind() != TermKind::Constant
        {
            found.push(base.power(-1, c).unwrap());
        }
        found.extend(open_poles(term.children(), c));
    }
    found
}

fn is_one_of(term: &Term, terms: &[Term], c: &mut Context) -> bool {
    terms.iter().any(|other| other.equals(term, c).unwrap())
}

/// Checks the factors of a zero witness, the bases of the ones of a product or
/// the factors of the core of a witness monomial: each is a keeper that lies
/// inside no other one and is no open pole of `others`.
fn check_keepers(keepers: &[Term], others: &[Term], c: &mut Context) -> Result<(), String> {
    let covered = open_poles(others, c);
    for (index, keeper) in keepers.iter().enumerate() {
        if !is_keeper(keeper) {
            return Err("a witness of a term that is no keeper".into());
        }
        if is_one_of(keeper, &covered, c) {
            return Err("a witness of an open pole of another part".into());
        }
        for (_, other) in keepers.iter().enumerate().filter(|(i, _)| *i != index) {
            if let Some((base, _)) = other.as_power() {
                let inside = open_poles(std::slice::from_ref(base), c);
                if is_one_of(keeper, &inside, c) {
                    return Err("a witness inside another one".into());
                }
            }
        }
    }
    Ok(())
}

/// Checks the witnesses that the node `term` itself holds: a one, the factors
/// of a product with the coefficient 0, the ones among those of any other
/// product, and the monomials of a sum with the coefficient 0.
pub fn check_witnesses(term: &Term, c: &mut Context) -> Result<(), String> {
    if let Some((base, 0)) = term.as_power() {
        return check_keepers(std::slice::from_ref(base), &[], c);
    }
    if let Some((coefficient, factors)) = term.as_product() {
        if coefficient.is_zero() {
            return check_keepers(factors, &[], c);
        }
        let (mut bases, mut others) = (Vec::new(), Vec::new());
        for factor in factors {
            match factor.as_power() {
                Some((base, 0)) => bases.push(base.clone()),
                _ => others.push(factor.clone()),
            }
        }
        return check_keepers(&bases, &others, c);
    }
    let Some((_, coefficients, cores)) = term.as_sum() else {
        return Ok(());
    };
    for (index, core) in cores.iter().enumerate() {
        if coefficients[index].is_zero() {
            let mut others = cores.to_vec();
            others.remove(index);
            let keepers = core
                .as_product()
                .map_or(std::slice::from_ref(core), |(_, factors)| factors);
            check_keepers(keepers, &others, c)?;
        }
    }
    Ok(())
}
