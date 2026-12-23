//! The lists of complex roots.
//!
//! The constructors of the library validate the fields again.

use crate::context::Storage;
use crate::real_roots::{ComplexRoots, RootIdentity};
use crate::{Context, Result};

use super::fields::{AnswerFields, FieldReader};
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
