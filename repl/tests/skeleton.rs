//! The program while the session is not implemented.

use std::process::{Command, Stdio};

#[test]
fn the_program_says_that_the_session_is_not_implemented() {
    let output = Command::new(env!("CARGO_BIN_EXE_kalyx-repl"))
        .stdin(Stdio::null())
        .output()
        .expect("the program starts");
    assert_eq!(output.status.code(), Some(2));
    assert_eq!(output.stdout, b"");
    assert_eq!(
        output.stderr,
        b"kalyx-repl: the interactive session is not implemented yet\n"
    );
}
