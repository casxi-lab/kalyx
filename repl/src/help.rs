//! The text of `:help`. The operations, their operands and their summaries
//! come from the dispatch table of the library.

use kalyx::command::{OperationMeta, RolePresence, operations};

/// The help before the list of the operations.
const TEXT: &str = "\
A line is one of these:
  OPERATION INPUT; ROLE=TEXT; ...   runs an operation, listed below
  let NAME = CALCULATION            binds NAME to the value of a calculation:
                                    an operation as above, or an expression
  EXPRESSION                        runs literal on a line that starts with no
                                    operation, such as 1/3 + 1/6
  :get NAME                         writes the value bound to NAME
  :vars                             writes the names that are bound
  :clear [NAME]                     removes the binding of NAME, or every one
  :help [OPERATION]                 writes this help, or that of an operation
  :quit, :exit                      end the session, as the end of input does

A ; inside brackets or a string is text; elsewhere, \\; writes one, and so do
\\\\, \\\", \\( and the other brackets, a \\ before a space, \\t, \\n and \\r.

Options come before the operation or the let, for its request alone:
  --var NAME           the variable, such as --var x diff x^2
  --limits LIMITS      settings field=value separated by ;, such as
                       max_work=1000;max_depth=32
  --work N             the limit max_work
  --deadline DURATION  the time that the request may take, such as 500ms

Ctrl-C stops the request that is running; the session goes on.

Operations, each with its operands. VARIABLE stands for --var NAME, and a name
in lower case is a role. [role] may be left out, role... is given once or more,
and [role]... any number of times.
";

/// The whole help.
pub(crate) fn text() -> String {
    operations()
        .iter()
        .map(of)
        .fold(TEXT.to_string(), |text, operation| text + &operation)
}

/// The help of `operation`: its name with its operands, and its summary.
pub(crate) fn of(operation: &OperationMeta) -> String {
    let variable = if operation.reads_variable() {
        " VARIABLE"
    } else {
        ""
    };
    let input = if operation.reads_input() {
        " INPUT"
    } else {
        ""
    };
    let mut text = format!("  {}{variable}{input}", operation.name());
    for role in operation.roles() {
        let name = role.name();
        text += &match role.presence() {
            RolePresence::Optional => format!(" [{name}]"),
            RolePresence::Repeatable => format!(" [{name}]..."),
            RolePresence::RequiredRepeatable => format!(" {name}..."),
            _ => format!(" {name}"),
        };
    }
    text += "\n      ";
    text += operation.summary();
    text.push('\n');
    text
}
