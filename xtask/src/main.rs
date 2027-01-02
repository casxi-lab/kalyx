//! Repository tasks for kalyx, run from the repository root as
//! `cargo xtask <command>`.

mod check;
mod commits;
mod docs;
mod formal;
mod guard;
mod interfaces;
mod receipt;
mod repo;
mod scan;
#[cfg(test)]
mod scratch;
mod subset;
mod symbols;
mod workflows;

use std::process::ExitCode;

/// A command of `cargo xtask`, possibly with subcommands of its own.
pub struct Command {
    pub name: &'static str,
    pub about: &'static str,
    pub subcommands: &'static [Command],
}

/// Every command that `cargo xtask` provides, with what it does.
pub const COMMANDS: &[Command] = &[
    Command {
        name: "check",
        about: "Run the repository checks: format and Clippy of xtask and kalyx, then at once the debug lane (tests of xtask, allocation check, checks of the interactive session, documentation, commits, workflows, Lean source, provable subset and guard), the package lane (tests of kalyx and symbol check) and the formal step (cargo xtask formal check and the fixture replay in the pinned image, which --skip-formal records as not run); the first failure or a stop signal cancels the other steps, and a summary gives the seconds of each step; --help lists the options",
        subcommands: &[],
    },
    Command {
        name: "formal",
        about: "The proof tooling; without a subcommand, list its commands",
        subcommands: formal::COMMANDS,
    },
    Command {
        name: "interfaces",
        about: "Export the interfaces of the standard library that the library and its non-test dependencies use, and compare them with api/std-interfaces.txt; --write writes the file",
        subcommands: &[],
    },
    Command {
        name: "help",
        about: "List the commands",
        subcommands: &[],
    },
];

fn print_help() {
    println!("Usage: cargo xtask <command>\n\nCommands:");
    for command in COMMANDS {
        println!("  {:<10} {}", command.name, command.about);
        for subcommand in command.subcommands {
            println!(
                "  {:<10} {:<16} {}",
                command.name, subcommand.name, subcommand.about
            );
        }
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let words: Vec<&str> = args.iter().map(String::as_str).collect();
    // The options of the check may also be written before `check`.
    if let Some(rest) = check::arguments(&words) {
        return check::command(repo::root(), &rest);
    }
    match words.as_slice() {
        ["formal", rest @ ..] => formal::run(&repo::root(), rest),
        ["interfaces", rest @ ..] => interfaces::command(&repo::root(), rest),
        [] | ["help"] => {
            print_help();
            ExitCode::SUCCESS
        }
        _ => {
            eprintln!("unknown command: cargo xtask {}\n", args.join(" "));
            print_help();
            ExitCode::from(2)
        }
    }
}
