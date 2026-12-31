//! Reading a line of the input: at most as many bytes as a request may have,
//! and the one place that clears the flag of Ctrl-C.

use std::io::{BufRead, ErrorKind};

use crate::signal::Interrupt;

/// The result of reading one line.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LineRead {
    /// A line was read, without its line feed.
    Line,
    /// The line has more bytes than it may; it was read to its end, and
    /// nothing of it is kept.
    TooLong,
    /// Ctrl-C came after a part of the line had been read; the line was read
    /// to its end, and nothing of it is kept.
    Dropped,
    /// The input has ended, and no byte of a further line was read.
    End,
    /// Reading failed.
    Failed,
}

/// Reads the next line of `reader` into `line`, without its line feed; the
/// last line may lack its own. A line of more than `most` bytes, a carriage
/// return at its end counted, is not kept.
///
/// The flag of `interrupt` is cleared each time that `reader` has given bytes
/// or the end, also when the bytes were read before. The request of the line
/// before is then over and that of this line has not started, so a Ctrl-C
/// until then cancels no request. If a part of this line had been read, it
/// drops the line; one that comes later cancels the request of this line.
pub fn read_line<R: BufRead>(
    reader: &mut R,
    line: &mut Vec<u8>,
    most: u64,
    interrupt: &Interrupt,
) -> LineRead {
    let most = usize::try_from(most).unwrap_or(usize::MAX);
    line.clear();
    let mut started = false;
    let mut dropped = false;
    let mut long = false;
    loop {
        let buffer = match reader.fill_buf() {
            Ok(buffer) => buffer,
            Err(error) if error.kind() == ErrorKind::Interrupted => continue,
            Err(_) => return LineRead::Failed,
        };
        if interrupt.take() && started {
            dropped = true;
        }
        let feed = buffer.iter().position(|byte| *byte == b'\n');
        let part = &buffer[..feed.unwrap_or(buffer.len())];
        let ended = feed.is_some() || buffer.is_empty();
        if buffer.is_empty() && !started {
            return LineRead::End;
        }
        started = true;
        long = long || part.len() > most - line.len();
        if long || dropped {
            line.clear();
        } else {
            line.extend_from_slice(part);
        }
        let used = part.len() + usize::from(feed.is_some());
        reader.consume(used);
        if ended {
            return if dropped {
                LineRead::Dropped
            } else if long {
                LineRead::TooLong
            } else {
                LineRead::Line
            };
        }
    }
}
