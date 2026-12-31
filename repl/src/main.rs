//! `kalyx-repl`, the interactive session of kalyx.
//!
//! The session is not implemented yet: the program says so on standard error
//! and exits with status 2.

#![forbid(unsafe_code)]

use std::io::Write;
use std::process::ExitCode;

fn main() -> ExitCode {
    // A standard error that cannot be written to changes nothing: the status
    // says the same.
    let _ = writeln!(
        std::io::stderr(),
        "kalyx-repl: the interactive session is not implemented yet"
    );
    ExitCode::from(2)
}
