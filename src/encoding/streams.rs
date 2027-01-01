//! The states of random streams.
//!
//! A stream has no length before its fields. The number of its labels is
//! compared with `max_depth` by itself, in writing and in reading, and adds
//! nothing to the depth of the value.

use crate::context::Storage;
use crate::random::{RandomStream, stream_bytes};
use crate::{Context, LimitField, Result};

use super::codes::{algorithm_code, algorithm_from_code};
use super::fields::Standing;
use super::reader::Reader;
use super::writer::Writer;

/// The bytes of a key.
const KEY_BYTES: usize = 32;

/// Writes the fields of `stream`: the algorithm, the key, the counter and the
/// labels of the path after their number. The storage cost is left to the
/// caller.
///
/// # Errors
///
/// `ResourceLimit` for a path longer than `max_depth`, and the request failures
/// of the charges, one unit for each number.
pub(super) fn write_stream(stream: &RandomStream, context: &mut Context) -> Result<Vec<u8>> {
    let path = stream.fork_path();
    context.check(LimitField::Depth, path.len() as u64)?;
    let mut writer = Writer::scratch();
    writer.byte(algorithm_code(stream.algorithm()), context)?;
    writer.append(stream.key(), context)?;
    writer.size(stream.counter(), context)?;
    writer.size(path.len() as u64, context)?;
    let mut index = 0;
    while index < path.len() {
        writer.size(path[index], context)?;
        index += 1;
    }
    Ok(writer.into_bytes())
}

/// Reads the fields of a stream. Its storage cost is known with the number of
/// its labels, and is compared, together with what was read before the stream,
/// before the first label is read. That the key is the one of the path is not
/// checked, since neither the seed nor the parent is a part of the value.
///
/// # Errors
///
/// `Fault(InvalidEncoding)` for an unassigned algorithm or bytes that spell no
/// stream; `ResourceLimit` for a counter or a label above $2^{64} - 1$, as
/// `LimitField::IntegerBits`, for more labels than `max_depth`, and for the
/// storage cost.
pub(super) fn read_stream(
    standing: Standing,
    reader: &mut Reader<'_>,
    context: &Context,
) -> Result<RandomStream> {
    let algorithm = algorithm_from_code(reader.byte()?)?;
    let key = read_key(reader)?;
    let counter = read_word(reader, context)?;
    let labels = reader.size(LimitField::Depth, context)?;
    check_cost(standing.held(), labels, context)?;
    let mut path = Vec::new();
    while (path.len() as u64) < labels {
        path.push(read_word(reader, context)?);
    }
    Ok(RandomStream::from_fields(algorithm, key, counter, path))
}

/// Compares the cost of a stream with `labels` labels together with `held`, the
/// cost of what was read before it. The sum is exact: one beyond `u64::MAX`
/// exceeds every limit.
///
/// # Errors
///
/// `ResourceLimit` for `max_nodes`, or else for `max_storage_bytes`.
fn check_cost(held: Storage, labels: u64, context: &Context) -> Result<()> {
    let nodes = held.nodes.checked_add(1);
    let bytes = match stream_bytes(labels) {
        Some(bytes) => held.bytes.checked_add(bytes),
        None => None,
    };
    context.check_bound_at(LimitField::Nodes, nodes, None)?;
    context.check_bound_at(LimitField::StorageBytes, bytes, None)?;
    Ok(())
}

/// The 32 bytes of a key.
fn read_key(reader: &mut Reader<'_>) -> Result<[u8; KEY_BYTES]> {
    let bytes = reader.take(KEY_BYTES as u64)?;
    let mut key = [0; KEY_BYTES];
    let mut index = 0;
    while index < KEY_BYTES {
        key[index] = bytes[index];
        index += 1;
    }
    Ok(key)
}

/// A counter or a label, which the width of its type limits, and not the value
/// of `max_integer_bits`.
fn read_word(reader: &mut Reader<'_>, context: &Context) -> Result<u64> {
    reader.amount(u64::MAX, 0, LimitField::IntegerBits, u64::MAX, context)
}
