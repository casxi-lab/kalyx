//! The commands that a program may run, with the way in which it writes the
//! operands of each.
//!
//! The list is what `run name(...)` is read with. It registers no operation:
//! the dispatch table of the command entry does. An operand is a value or a
//! word: a value is an expression, a literal, a call or another command, and a
//! word is an identifier that stands for itself, such as a field name or a
//! rounding mode, whatever is bound to it.

use ProgramOperandKind::{AnyWord, Value, Word};

/// A command that a program may run.
#[derive(Clone, Copy, Debug)]
pub(crate) struct ProgramCommand {
    /// The name, which is that of its operation.
    pub(crate) name: &'static str,
    /// The numbers of operands that it may have, or `None` for any number.
    pub(crate) counts: Option<&'static [usize]>,
    /// What its second operand is; every other operand is a value.
    pub(crate) second: ProgramOperandKind,
}

/// What an operand of a command is.
#[derive(Clone, Copy, Debug)]
pub(crate) enum ProgramOperandKind {
    /// A value.
    Value,
    /// Any identifier as a word, a reserved name and a truth value included.
    AnyWord,
    /// One of these words.
    Word(&'static [&'static str]),
}

/// The commands that a program may run.
pub(crate) const PROGRAM_COMMANDS: [ProgramCommand; 22] = [
    command("iter-range", Some(&[2, 3]), Value),
    command("iter-counter", Some(&[1, 2]), Value),
    command("iter-repeat", Some(&[1]), Value),
    command("iter-list", Some(&[1]), Value),
    command("iter-collect", Some(&[1]), Value),
    command("iter-step", Some(&[1]), Value),
    command("iter-map", Some(&[2]), Value),
    command("iter-filter", Some(&[2]), Value),
    command("iter-zip", Some(&[2]), Value),
    command("iter-permutations", Some(&[2]), Value),
    command("iter-combinations", Some(&[2]), Value),
    command("iter-product", None, Value),
    command("col-len", Some(&[1]), Value),
    command("col-elem", Some(&[2]), Value),
    command("col-concat", Some(&[2]), Value),
    command("col-equal", Some(&[2]), Value),
    command("col-lookup", Some(&[2]), Value),
    command("col-contains", Some(&[2]), Value),
    command("col-slice", Some(&[3]), Value),
    command("col-field", Some(&[2]), AnyWord),
    command("precision", Some(&[2, 4, 6, 7]), Word(&ROUNDINGS)),
    command("approx", Some(&[2]), Value),
];

/// The rounding modes that the second operand of `precision` names.
const ROUNDINGS: [&str; 5] = ["nearest", "down", "up", "zero", "away"];

/// The row of the command `name`.
const fn command(
    name: &'static str,
    counts: Option<&'static [usize]>,
    second: ProgramOperandKind,
) -> ProgramCommand {
    ProgramCommand {
        name,
        counts,
        second,
    }
}

/// The command `name`, or `None` when no program may run one of that name.
pub(crate) fn program_command(name: &str) -> Option<ProgramCommand> {
    let mut index = 0;
    while index < PROGRAM_COMMANDS.len() {
        if PROGRAM_COMMANDS[index].name == name {
            return Some(PROGRAM_COMMANDS[index]);
        }
        index += 1;
    }
    None
}

impl ProgramCommand {
    /// Whether the command may have `count` operands.
    pub(crate) fn takes(&self, count: usize) -> bool {
        match self.counts {
            Some(counts) => counts.contains(&count),
            None => true,
        }
    }

    /// What the operand after `index` others is.
    pub(crate) const fn operand(&self, index: usize) -> ProgramOperandKind {
        if index == 1 { self.second } else { Value }
    }
}
