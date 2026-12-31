//! `kalyx-repl`, the interactive session of kalyx.
//!
//! The session is in the library target of this crate, so that its tests run
//! the code of the program; `docs/components/repl/contract.md` states what it
//! does.

use std::process::ExitCode;

fn main() -> ExitCode {
    ExitCode::from(kalyx_repl::run(std::env::args_os().skip(1).collect()))
}
