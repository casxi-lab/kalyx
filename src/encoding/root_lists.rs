//! The lists of real and of complex roots, and the counts of real roots.
//!
//! The constructors of the library validate the fields again.

use std::cmp::Ordering;

use crate::coefficient::Rationals;
use crate::context::{Storage, StorageCost};
use crate::number::Rational;
use crate::polynomial::PolynomialRing;
use crate::real_roots::{ComplexRoots, RealRoot, RealRoots, RootCount, RootIdentity};
use crate::{Context, Result};

use super::algebra::{PolynomialForm, polynomial_of, read_poly, write_poly};
use super::fields::{AnswerFields, FieldReader, SparseTerms, bit_length};
use super::invalid;
use super::terms::{read_identity, read_name, write_identity};
use super::writer::Writer;

/// The fields of a list of complex roots.
pub(super) struct ComplexRootFields {
    variable: String,
    /// The multiplicity and the identity of each root.
    entries: Vec<(u64, RootIdentity)>,
}

impl AnswerFields for ComplexRootFields {
    type Answer = ComplexRoots;

    fn write(answer: &ComplexRoots, writer: &mut Writer, context: &mut Context) -> Result<()> {
        let entries = answer.identities(context)?;
        writer.identifier(answer.variable(), context)?;
        writer.size(entries.len() as u64, context)?;
        write_complex_entries(&entries, writer, context)
    }

    /// The cost of a root is added without its isolating data and without its
    /// index, which the library may hold as a smaller one.
    fn read(state: &mut FieldReader<'_>, context: &mut Context) -> Result<Self> {
        let variable = read_counted_name(state, context)?;
        let count = state.count(context)?;
        Ok(Self {
            variable,
            entries: read_complex_entries(count, state, context)?,
        })
    }

    fn join(&self, context: &mut Context) -> Result<Option<ComplexRoots>> {
        ComplexRoots::from_identities(&self.variable, &self.entries, context)
    }
}

/// Writes the multiplicity and the identity of each entry.
fn write_complex_entries(
    entries: &[(u64, RootIdentity)],
    writer: &mut Writer,
    context: &mut Context,
) -> Result<()> {
    let mut index = 0;
    while index < entries.len() {
        writer.size(entries[index].0, context)?;
        write_identity(&entries[index].1, writer, context)?;
        index += 1;
    }
    Ok(())
}

/// Reads the name of a list, which counts as a node of its own.
fn read_counted_name(state: &mut FieldReader<'_>, context: &Context) -> Result<String> {
    let name = read_name(&mut state.reader, context)?;
    state.add(Storage::new(1, name.len() as u64), context)?;
    Ok(name)
}

/// Reads the multiplicity and the identity of `count` roots.
fn read_complex_entries(
    count: usize,
    state: &mut FieldReader<'_>,
    context: &mut Context,
) -> Result<Vec<(u64, RootIdentity)>> {
    let mut entries = Vec::new();
    while entries.len() < count {
        let multiplicity = state.power_above(0, context)?;
        let used = Some(state.meter.used_nodes());
        let root = read_identity(used, &mut state.reader, context)?;
        state.add(root.storage_without_index(), context)?;
        entries.push((multiplicity, root));
    }
    Ok(entries)
}

/// The fields of a list of real roots.
pub(super) struct RealRootFields {
    variable: String,
    entries: Vec<RealEntry>,
}

/// The fields of one real root.
struct RealEntry {
    multiplicity: u64,
    lower: Rational,
    upper: Rational,
    /// The defining polynomial, which a root with equal endpoints does not have.
    polynomial: Option<SparseTerms>,
}

impl AnswerFields for RealRootFields {
    type Answer = RealRoots;

    fn write(answer: &RealRoots, writer: &mut Writer, context: &mut Context) -> Result<()> {
        writer.identifier(answer.variable(), context)?;
        write_real_entries(answer.roots(), writer, context)
    }

    fn read(state: &mut FieldReader<'_>, context: &mut Context) -> Result<Self> {
        let variable = read_counted_name(state, context)?;
        let count = state.count(context)?;
        Ok(Self {
            variable,
            entries: read_real_entries(count, state, context)?,
        })
    }

    fn join(&self, context: &mut Context) -> Result<Option<RealRoots>> {
        let ring = PolynomialRing::new(Rationals, &self.variable, context)?;
        let roots = real_roots_of(&ring, &self.entries, context)?;
        RealRoots::from_roots(&ring, roots, context)
    }
}

/// Writes the number of `roots` and of each the multiplicity, the endpoints and,
/// when they differ, the defining polynomial.
fn write_real_entries(
    roots: &[RealRoot],
    writer: &mut Writer,
    context: &mut Context,
) -> Result<()> {
    writer.size(roots.len() as u64, context)?;
    let mut index = 0;
    while index < roots.len() {
        let (lower, upper) = roots[index].interval();
        writer.size(roots[index].multiplicity(), context)?;
        writer.rational(lower, context)?;
        writer.rational(upper, context)?;
        if let Some(polynomial) = roots[index].defining_polynomial() {
            write_poly(polynomial, writer, context)?;
        }
        index += 1;
    }
    Ok(())
}

/// Reads the fields of `count` roots.
fn read_real_entries(
    count: usize,
    state: &mut FieldReader<'_>,
    context: &mut Context,
) -> Result<Vec<RealEntry>> {
    let mut entries: Vec<RealEntry> = Vec::new();
    while entries.len() < count {
        let entry = read_real_entry(entries.last(), state, context)?;
        entries.push(entry);
    }
    Ok(entries)
}

/// Reads the fields of the root after `previous`, whose interval is below its
/// own.
fn read_real_entry(
    previous: Option<&RealEntry>,
    state: &mut FieldReader<'_>,
    context: &mut Context,
) -> Result<RealEntry> {
    let multiplicity = state.power_above(0, context)?;
    let lower = state.reader.rational(context)?;
    if let Some(previous) = previous
        && lower.compare(&previous.upper, context)? != Ordering::Greater
    {
        return Err(invalid("a root is not above the one before it"));
    }
    state.add(lower.storage(), context)?;
    let upper = state.reader.rational(context)?;
    let order = lower.compare(&upper, context)?;
    if order == Ordering::Greater {
        return Err(invalid("the endpoints of a root are not in order"));
    }
    state.add(upper.storage(), context)?;
    let polynomial = if order == Ordering::Less {
        // The cost of a root leaves out the name of the variable.
        Some(read_poly(PolynomialForm::Monic(2), 0, state, context)?)
    } else {
        None
    };
    Ok(RealEntry {
        multiplicity,
        lower,
        upper,
        polynomial,
    })
}

/// The roots with these fields, which are not validated yet.
fn real_roots_of(
    ring: &PolynomialRing<Rationals>,
    entries: &[RealEntry],
    context: &mut Context,
) -> Result<Vec<RealRoot>> {
    let mut roots = Vec::with_capacity(entries.len());
    let mut index = 0;
    while index < entries.len() {
        roots.push(real_root_of(ring, &entries[index], context)?);
        index += 1;
    }
    Ok(roots)
}

/// The root with these fields, which are not validated yet.
fn real_root_of(
    ring: &PolynomialRing<Rationals>,
    entry: &RealEntry,
    context: &mut Context,
) -> Result<RealRoot> {
    let polynomial = match &entry.polynomial {
        Some(terms) => Some(polynomial_of(ring, terms, context)?),
        None => None,
    };
    let interval = (entry.lower.clone(), entry.upper.clone());
    Ok(RealRoot::from_parts(
        polynomial,
        interval,
        entry.multiplicity,
    ))
}

/// The two numbers of a count of real roots.
pub(super) struct CountFields {
    distinct: u64,
    with_multiplicity: u64,
}

impl AnswerFields for CountFields {
    type Answer = RootCount;

    fn write(answer: &RootCount, writer: &mut Writer, context: &mut Context) -> Result<()> {
        writer.size(answer.distinct() as u64, context)?;
        writer.size(answer.with_multiplicity() as u64, context)
    }

    fn read(state: &mut FieldReader<'_>, context: &mut Context) -> Result<Self> {
        let distinct = state.reader.degree(context)?;
        let with_multiplicity = state.reader.degree(context)?;
        if with_multiplicity < distinct || (distinct == 0 && with_multiplicity > 0) {
            return Err(invalid("a count of roots does not count one polynomial"));
        }
        let bits = bit_length(distinct) + bit_length(with_multiplicity);
        state.add(Storage::new(1, bits + 8), context)?;
        Ok(Self {
            distinct,
            with_multiplicity,
        })
    }

    fn join(&self, _context: &mut Context) -> Result<Option<RootCount>> {
        Ok(Some(RootCount::from_counts(
            self.distinct as usize,
            self.with_multiplicity as usize,
        )))
    }
}
