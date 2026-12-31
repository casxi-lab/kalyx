//! `cargo xtask check`: the repository checks, in two segments of lanes
//! that stop together.
//!
//! The first segment is the lint lane: the format and Clippy steps of xtask
//! and of the kalyx package, one after another. Once it has passed, the
//! second segment starts its lanes at once, and each lane runs its steps one
//! after another: the debug lane holds the tests of xtask, the allocation
//! check, the checks of the interactive session, and the documentation, commit
//! message, workflow, Lean source, provable-subset and guard checks; the
//! package lane holds the tests of the kalyx package and the symbol check,
//! which build into the same `target/`; the formal lane holds the formal step
//! ([`formal`]), which runs `cargo xtask formal check` and the fixture replay
//! in the pinned image.
//! `--sequential` runs every step in one lane instead, in the order of
//! [`steps`], which is also the order of the summary and of the receipt; each
//! step keeps its lane there.
//! `--skip-formal` records the formal step as not run, which CI does not
//! accept. `--lanes` runs the steps of the lanes that it lists and records
//! the others as not run ([`select`]).
//!
//! Once a step fails or ends as a tool failure, or SIGINT, SIGTERM or SIGHUP
//! (unless it is ignored) reaches the check, no further step or command
//! starts. A running command of a step that runs commands or supervises them,
//! as the formal step does, is killed with its process group, and its step is
//! recorded as cancelled. A check written in this crate runs inside the check
//! process, and the commands it starts run in the process group of the check:
//! one that is running is not stopped, finishes and keeps its own result. The
//! runner is in [`lanes`].
//!
//! The check ends with a summary table, one row per step with its segment,
//! lane, status, start and seconds, writes the receipt if one was asked for
//! ([`crate::receipt`]) and exits with 0 when every step passed or was
//! skipped, 1 when a step failed or ended as a tool failure or the receipt
//! could not be written, and 128 plus the number of the stop signal when one
//! reached it before the summary, which takes precedence; a stop signal that
//! arrives later is ignored.

mod formal;
mod lanes;

use std::ffi::OsString;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use clap::{Arg, ArgAction, value_parser};
use time::UtcDateTime;
use yaml_rust2::YamlLoader;

use crate::formal::{Layout, lean, process, toolchain as tools};
use crate::repo::{Entry, Tree};
use crate::{commits, docs, guard, receipt, subset, symbols, workflows};

/// The manifest of the xtask workspace, which the `fmt`, `clippy` and `test`
/// steps cover, relative to the repository root.
pub const MANIFEST: &str = "xtask/Cargo.toml";

/// The manifest of the kalyx package at the repository root, which the
/// `kalyx-fmt`, `kalyx-clippy` and `kalyx-test` steps cover.
pub const PACKAGE_MANIFEST: &str = "Cargo.toml";

/// The manifest of the allocation check, a workspace of its own outside the
/// package, which the `kalyx-allocation` step covers and runs.
pub const ALLOCATION_MANIFEST: &str = "checks/allocation/Cargo.toml";

/// The manifest of the interactive session, a workspace of its own outside
/// the package, which the `kalyx-repl` step covers.
pub const REPL_MANIFEST: &str = "repl/Cargo.toml";

/// The directory below the repository root in which each run creates the
/// directory of its step logs.
pub const LOGS: &str = "artifacts/check";

/// The flags of every container of the formal step and of the gate besides
/// the user, the mount and the working directory.
pub const GATE_FLAGS: &str = "--pull never --init --read-only --tmpfs /tmp --cap-drop ALL \
                              --security-opt no-new-privileges --network none";

/// The test that the formal step runs in the image to replay the fixture of
/// the test vectors with the pinned Lean.
pub const FIXTURE: &str = "formal::vectors::tests::the_fixture_replays_with_the_pinned_lean";

/// The start of the line of libtest that the replay passed with: an exact
/// filter that matches no test passes as well.
pub const REPLAYED: &str = "test result: ok. 1 passed; 0 failed";

/// A command run in the repository root.
#[derive(Debug, Clone)]
pub struct Cmd {
    pub program: OsString,
    pub args: Vec<String>,
}

/// Named values that a step observed, in the order it observed them, for the
/// receipt. A step adds them as it goes, so they are kept when it fails.
pub type Facts = Vec<(String, String)>;

/// A check written in this crate, run with the repository root. Lanes run on
/// threads of their own, so a check can be shared with them.
pub type Check = Box<dyn Fn(&Path, &mut Facts) -> Result<(), String> + Send + Sync>;

/// A step written in this crate that runs its commands as the runner does,
/// with the repository root, the log of its step and how the check stops,
/// and gives the status of its step.
pub type Supervisor = Box<dyn Fn(&Path, &Path, &lanes::Stop, &mut Facts) -> Status + Send + Sync>;

/// What a step does.
pub enum Action {
    /// Run commands in order; each must exit with status 0.
    Commands(Vec<Cmd>),
    /// Run a check written in this crate.
    Internal(Check),
    /// Run a step that supervises its own commands.
    Supervised(Supervisor),
    /// Record the step as not run because an option, which is the detail,
    /// asked for that.
    Skip(&'static str),
}

/// A lane of the check: a sequence of steps that runs beside the other lanes
/// of its segment.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Lane {
    Lint,
    Debug,
    Package,
    Formal,
}

impl Lane {
    /// Every lane, in the order of the summary and the receipt.
    pub const ALL: [Lane; 4] = [Lane::Lint, Lane::Debug, Lane::Package, Lane::Formal];

    /// The name of the lane in the output and the receipt.
    pub fn name(self) -> &'static str {
        match self {
            Lane::Lint => "lint",
            Lane::Debug => "debug",
            Lane::Package => "package",
            Lane::Formal => "formal",
        }
    }

    /// The lanes of `list`, names of lanes separated by commas, each at most
    /// once, in the order of [`Lane::ALL`].
    pub fn list(list: &str) -> Result<Vec<Lane>, String> {
        let mut lanes = Vec::new();
        for name in list.split(',') {
            match Lane::ALL.into_iter().find(|lane| lane.name() == name) {
                None => return Err(format!("{name:?} is not lint, debug, package or formal")),
                Some(lane) if lanes.contains(&lane) => {
                    return Err(format!("the lane {name} is given twice"));
                }
                Some(lane) => lanes.push(lane),
            }
        }
        Ok(Vec::from_iter(
            Lane::ALL.into_iter().filter(|lane| lanes.contains(lane)),
        ))
    }

    /// The segment of the lane: the lint lane runs first, alone, and the
    /// other lanes run after it, at once.
    pub fn segment(self) -> u32 {
        match self {
            Lane::Lint => 1,
            Lane::Debug | Lane::Package | Lane::Formal => 2,
        }
    }
}

/// How the check runs its steps.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Mode {
    /// The lanes of a segment at once.
    Parallel,
    /// Every step in one lane, in order.
    Sequential,
}

impl Mode {
    /// The name of the mode in the output and the receipt.
    pub fn name(self) -> &'static str {
        match self {
            Mode::Parallel => "parallel",
            Mode::Sequential => "sequential",
        }
    }
}

/// A named step of the check, in its lane.
pub struct Step {
    pub name: &'static str,
    pub lane: Lane,
    pub action: Action,
}

/// How a step ended.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Status {
    /// The step passed.
    Passed,
    /// The step failed, and why.
    Failed(String),
    /// The step could not run its tools, such as Docker, the pinned image or
    /// a tool in it, and why; it fails the check like a failed step.
    ToolFailure(String),
    /// The check stopped while the step ran, and why: the step that failed
    /// or the stop signal. Its running command was killed with its group, or
    /// its next command did not start.
    Cancelled(String),
    /// The check stopped before the step started.
    NotRun,
    /// The step did not run because an option, which is the detail, asked
    /// for that; the check does not fail for it.
    Skipped(String),
}

impl Status {
    /// The name of the status in the output and the receipt.
    pub fn name(&self) -> &'static str {
        match self {
            Status::Passed => "passed",
            Status::Failed(_) => "failed",
            Status::ToolFailure(_) => "tool failure",
            Status::Cancelled(_) => "cancelled",
            Status::NotRun | Status::Skipped(_) => "not run",
        }
    }
}

/// The result of one step.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Outcome {
    pub step: &'static str,
    pub lane: Lane,
    pub status: Status,
    /// The time from the start of the check to the start of the step, or
    /// `None` for a step that did not run.
    pub offset: Option<Duration>,
    pub duration: Duration,
    pub facts: Facts,
}

/// A lane with the names of its steps, in order.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LaneSteps {
    pub lane: Lane,
    pub steps: Vec<&'static str>,
}

/// Every lane of [`Lane::ALL`] with the steps of `steps` in it; a lane
/// without steps is listed with none.
pub fn layout(steps: &[Step]) -> Vec<LaneSteps> {
    Lane::ALL
        .iter()
        .map(|&lane| LaneSteps {
            lane,
            steps: (steps.iter().filter(|step| step.lane == lane))
                .map(|step| step.name)
                .collect(),
        })
        .collect()
}

/// How a run ended.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Verdict {
    Passed,
    Failed,
    /// A stop signal reached the check, with its number.
    Interrupted(i32),
}

impl Verdict {
    /// The name of the verdict in the receipt.
    pub fn name(self) -> &'static str {
        match self {
            Verdict::Passed => "passed",
            Verdict::Failed => "failed",
            Verdict::Interrupted(_) => "interrupted",
        }
    }
}

/// A finished run, as the summary and the receipt record it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Report {
    pub mode: Mode,
    pub layout: Vec<LaneSteps>,
    /// The lanes whose steps the run selected, every lane without `--lanes`.
    pub selected: Vec<Lane>,
    /// One outcome per step, in the order of the steps.
    pub outcomes: Vec<Outcome>,
    /// The time from the start of the first step until the last one ended.
    pub elapsed: Duration,
    /// The stop signal that reached the check by the time the report was
    /// made, once its steps had ended and before the summary.
    pub signal: Option<i32>,
}

impl Report {
    /// `Interrupted` whenever a stop signal reached the check, whatever the
    /// steps did; otherwise `Passed` only if every step passed or was
    /// skipped.
    pub fn verdict(&self) -> Verdict {
        let passed =
            |outcome: &Outcome| matches!(outcome.status, Status::Passed | Status::Skipped(_));
        match self.signal {
            Some(signal) => Verdict::Interrupted(signal),
            None if self.outcomes.iter().all(passed) => Verdict::Passed,
            None => Verdict::Failed,
        }
    }
}

/// The name of `signal`, such as `SIGTERM`.
pub fn signal_name(signal: i32) -> String {
    signal_hook::low_level::signal_name(signal)
        .map_or_else(|| format!("signal {signal}"), str::to_string)
}

/// The Cargo that the steps run: `CARGO`, which Cargo sets for the commands it
/// runs, or else `cargo` from the search path.
pub fn cargo() -> OsString {
    std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into())
}

/// A Cargo command on the package or workspace of `manifest`: `args`, the
/// manifest, then `trailing`.
fn cargo_on(manifest: &str, args: &[&str], trailing: &[&str]) -> Cmd {
    let mut all: Vec<String> = args.iter().map(|arg| arg.to_string()).collect();
    all.push("--manifest-path".into());
    all.push(manifest.into());
    all.extend(trailing.iter().map(|arg| arg.to_string()));
    Cmd {
        program: cargo(),
        args: all,
    }
}

/// The steps of `cargo xtask check`, in the order in which `--sequential`
/// runs them, each in its lane; with `skip_formal` the formal step does not
/// run.
pub fn steps(skip_formal: bool) -> Vec<Step> {
    let internal = |name, lane, check: Check| Step {
        name,
        lane,
        action: Action::Internal(check),
    };
    let commands = |name, lane, commands| Step {
        name,
        lane,
        action: Action::Commands(commands),
    };
    vec![
        commands(
            "fmt",
            Lane::Lint,
            vec![cargo_on(MANIFEST, &["fmt", "--all", "--check"], &[])],
        ),
        commands(
            "clippy",
            Lane::Lint,
            vec![cargo_on(
                MANIFEST,
                &["clippy", "--workspace", "--all-targets", "--locked"],
                &["--", "-D", "warnings"],
            )],
        ),
        commands(
            "kalyx-fmt",
            Lane::Lint,
            vec![cargo_on(
                PACKAGE_MANIFEST,
                &["fmt", "--all", "--check"],
                &[],
            )],
        ),
        commands(
            "kalyx-clippy",
            Lane::Lint,
            vec![cargo_on(
                PACKAGE_MANIFEST,
                &["clippy", "--all-targets", "--locked"],
                &["--", "-D", "warnings"],
            )],
        ),
        commands(
            "test",
            Lane::Debug,
            vec![cargo_on(
                MANIFEST,
                &["test", "--workspace", "--locked"],
                &[],
            )],
        ),
        commands(
            "kalyx-test",
            Lane::Package,
            vec![cargo_on(PACKAGE_MANIFEST, &["test", "--locked"], &[])],
        ),
        internal("kalyx-symbols", Lane::Package, Box::new(symbols::run)),
        commands(
            "kalyx-allocation",
            Lane::Debug,
            vec![
                cargo_on(ALLOCATION_MANIFEST, &["fmt", "--all", "--check"], &[]),
                cargo_on(
                    ALLOCATION_MANIFEST,
                    &["clippy", "--all-targets", "--locked"],
                    &["--", "-D", "warnings"],
                ),
                cargo_on(ALLOCATION_MANIFEST, &["test", "--locked"], &[]),
                cargo_on(ALLOCATION_MANIFEST, &["run", "--locked"], &[]),
            ],
        ),
        commands(
            "kalyx-repl",
            Lane::Debug,
            vec![
                cargo_on(REPL_MANIFEST, &["fmt", "--all", "--check"], &[]),
                cargo_on(
                    REPL_MANIFEST,
                    &["clippy", "--all-targets", "--locked"],
                    &["--", "-D", "warnings"],
                ),
                cargo_on(REPL_MANIFEST, &["test", "--locked"], &[]),
            ],
        ),
        internal("docs", Lane::Debug, Box::new(|root, _| docs::run(root))),
        internal("commits", Lane::Debug, Box::new(commits::run)),
        internal("workflows", Lane::Debug, Box::new(check_workflows)),
        internal("lean", Lane::Debug, Box::new(|root, _| check_lean(root))),
        internal("subset", Lane::Debug, Box::new(subset::run)),
        internal("guard", Lane::Debug, Box::new(guard::run)),
        Step {
            name: "formal",
            lane: Lane::Formal,
            action: Action::Supervised(formal::step(skip_formal)),
        },
    ]
}

/// `steps` with each step of a lane that `lanes` leaves out recorded as not
/// run, with the option `--lanes` as the detail.
pub fn select(steps: Vec<Step>, lanes: &[Lane]) -> Vec<Step> {
    let skip = |step: Step| match lanes.contains(&step.lane) {
        true => step,
        false => Step {
            action: Action::Skip("--lanes"),
            ..step
        },
    };
    steps.into_iter().map(skip).collect()
}

/// The workflows step on the tracked files; the files it read become facts.
fn check_workflows(root: &Path, facts: &mut Facts) -> Result<(), String> {
    let tree = Tree::load(root)?;
    let tracked = || {
        tree.entries().map(|(path, entry)| match entry {
            Entry::File(bytes) => (path, Some(bytes.as_slice())),
            Entry::Symlink(_) | Entry::Submodule => (path, None),
        })
    };
    let files: Vec<&str> = tracked()
        .map(|(path, _)| path)
        .filter(|path| workflows::is_workflow(path))
        .collect();
    if files.is_empty() {
        println!("workflows: no workflow files");
    } else {
        println!("workflows: {}", files.join(", "));
    }
    facts.push(("files".to_string(), files.join(", ")));
    let mut problems = workflows::check(tracked());
    problems.extend(image_problems(&tree));
    problems.extend(cache_problems(&tree));
    if problems.is_empty() {
        Ok(())
    } else {
        Err(problems.join("\n"))
    }
}

/// The problems of the image references in the workflows of `tree` that run
/// on pull requests, against its image pin.
pub fn image_problems(tree: &Tree) -> Vec<String> {
    let pull = |file: &(&str, &str)| workflows::runs_on_pull_request(file.1);
    let files = tree
        .texts()
        .filter(|file| workflows::is_workflow(file.0) && pull(file));
    let pin = tree.text(Layout::PRODUCTION.image_pin).unwrap_or_default();
    tools::image_references(pin, &files.collect::<Vec<_>>())
}

/// The actions that save a cache: `actions/cache` saves one when its job
/// ends, and `actions/cache/save` saves one in its step.
pub const CACHE_SAVES: [&str; 2] = ["actions/cache", "actions/cache/save"];

/// The problems of the caches in the workflows of `tree` that run on pull
/// requests, or whose triggers cannot be read: no step uses an action of
/// [`CACHE_SAVES`], at any pin. Both the `uses` of each step, as YAML
/// decodes it, and the text of the file, comments included, are read, in
/// any letter case, so that neither an escape nor a comment hides a use.
/// As the steps of a reusable workflow or of a local action are not read,
/// a job of such a file that calls a workflow, and a step that uses a local
/// action, are problems too. Other actions that can save a cache as a side
/// effect, such as the setup actions of language toolchains with a cache
/// input, are not read; the workflows of pull requests do not use them.
pub fn cache_problems(tree: &Tree) -> Vec<String> {
    // The actions of [`CACHE_SAVES`] that `text` names with a pin, and those
    // that it starts with.
    let named = |text: &str| {
        let text = text.to_ascii_lowercase();
        (CACHE_SAVES.into_iter()).filter(move |action| text.contains(&format!("{action}@")))
    };
    let used = |uses: &str| {
        let uses = uses.to_ascii_lowercase();
        (CACHE_SAVES.into_iter()).filter(move |action| uses.starts_with(&format!("{action}@")))
    };
    let saves = |action: &str| {
        format!("{action}, which saves a cache, in a workflow that runs on pull_request")
    };
    let unread = |what: String| {
        format!(
            "{what}, whose steps this check does not read, in a workflow that runs on pull_request"
        )
    };
    let mut problems = Vec::new();
    let files = (tree.texts()).filter(|(path, text)| {
        workflows::is_workflow(path) && workflows::runs_on_pull_request(text)
    });
    for (path, text) in files {
        for (at, line) in text.lines().enumerate() {
            for action in named(line) {
                problems.push(format!("{path}:{}: names {}", at + 1, saves(action)));
            }
        }
        let documents = YamlLoader::load_from_str(text).unwrap_or_default();
        let jobs = (documents.iter())
            .filter_map(|document| document["jobs"].as_hash())
            .flatten();
        for (key, job) in jobs {
            let key = key.as_str().unwrap_or_default();
            if !job["uses"].is_badvalue() {
                let called = job["uses"].as_str().unwrap_or_default();
                problems.push(format!(
                    "{path}: job `{key}` {}",
                    unread(format!("calls the workflow `{called}`"))
                ));
            }
            let uses: Vec<&str> = (job["steps"].as_vec().into_iter().flatten())
                .filter_map(|step| step["uses"].as_str())
                .collect();
            for local in uses.iter().filter(|uses| uses.starts_with("./")) {
                problems.push(format!(
                    "{path}: job `{key}` {}",
                    unread(format!("uses the local action `{local}`"))
                ));
            }
            for action in uses.into_iter().flat_map(used) {
                problems.push(format!(
                    "{path}: job `{key}` uses {}; such a job restores a cache with \
                     actions/cache/restore",
                    saves(action)
                ));
            }
        }
    }
    problems
}

/// The `lean` step on the tracked files: the source rules of the
/// hand-written Lean of the production project.
fn check_lean(root: &Path) -> Result<(), String> {
    let problems = lean_problems(&Tree::load(root)?, &Layout::PRODUCTION);
    if problems.is_empty() {
        Ok(())
    } else {
        Err(problems.join("\n"))
    }
}

/// The problems of the source rules in the tracked Lean files of the Lake
/// project in `tree`, each of which must be a UTF-8 regular file, with the
/// items of its `tcb.json`, which must be read.
pub fn lean_problems(tree: &Tree, layout: &Layout) -> Vec<String> {
    let unread = || "it is not a tracked UTF-8 regular file".to_string();
    let tcb = tree.text(layout.tcb).ok_or_else(unread);
    let (items, mut problems) = match tcb.and_then(lean::load_tcb) {
        Ok(items) => (items, Vec::new()),
        Err(error) => (Vec::new(), vec![format!("{}: {error}", layout.tcb)]),
    };
    let project = format!("{}/", layout.project);
    let own = |path: &str| !crate::formal::guard::in_calibration(path, layout);
    let file = |path: &&str| path.starts_with(&project) && path.ends_with(".lean") && own(path);
    for (path, _) in tree.entries().filter(|(path, _)| file(path)) {
        match tree.text(path) {
            Some(text) => problems.extend(lean::source_problems(path, text, &items, layout)),
            None => problems.push(format!("{path}: {}", unread())),
        }
    }
    problems
}

/// The first step in the order of the steps that failed or ended as a tool
/// failure, and why, if one did.
pub fn failure(outcomes: &[Outcome]) -> Option<(&'static str, &str)> {
    outcomes.iter().find_map(|outcome| match &outcome.status {
        Status::Failed(detail) | Status::ToolFailure(detail) => {
            Some((outcome.step, detail.as_str()))
        }
        _ => None,
    })
}

/// The summary table of a run: a line with the mode, the elapsed seconds and
/// `logs`, which says where the step logs are, then one row per step in the
/// order of the steps, with its segment, lane, status, start and seconds
/// from the start of the check (`-` for a step that did not run), and a row
/// for each lane without steps.
pub fn summary(report: &Report, logs: &str) -> String {
    let longest = report.outcomes.iter().map(|outcome| outcome.step.len());
    let width = longest.max().unwrap_or(0).max("step".len()) + 2;
    let row = |cells: [&str; 6]| {
        let [segment, lane, step, status, start, seconds] = cells;
        let line = format!("{segment:<9}{lane:<9}{step:<width$}{status:<13}{start:>6}{seconds:>9}");
        format!("{}\n", line.trim_end())
    };
    let seconds = |duration: Duration| format!("{:.1}", duration.as_secs_f64());
    let mut text = format!(
        "summary: {}, {} s; {logs}\n",
        report.mode.name(),
        seconds(report.elapsed)
    );
    text.push_str(&row([
        "segment", "lane", "step", "status", "start", "seconds",
    ]));
    for outcome in &report.outcomes {
        let (start, took) = match outcome.offset {
            Some(offset) => (seconds(offset), seconds(outcome.duration)),
            None => ("-".to_string(), "-".to_string()),
        };
        let segment = outcome.lane.segment().to_string();
        let lane = outcome.lane.name();
        text.push_str(&row([
            &segment,
            lane,
            outcome.step,
            outcome.status.name(),
            &start,
            &took,
        ]));
    }
    for empty in report.layout.iter().filter(|lane| lane.steps.is_empty()) {
        let segment = empty.lane.segment().to_string();
        text.push_str(&row([
            &segment,
            empty.lane.name(),
            "(no steps)",
            "",
            "",
            "",
        ]));
    }
    text
}

/// The last line of a run, after the summary: on standard output (`Ok`)
/// when the check passed or was interrupted, on standard error (`Err`) with
/// the detail of the failed step before it when it failed.
pub fn ending(report: &Report) -> Result<String, String> {
    match report.verdict() {
        Verdict::Passed => Ok("check passed\n".to_string()),
        Verdict::Interrupted(signal) => {
            Ok(format!("check interrupted by {}\n", signal_name(signal)))
        }
        Verdict::Failed => Err(match failure(&report.outcomes) {
            Some((step, detail)) => format!("{detail}\ncheck failed at step {step}\n"),
            None => "check failed\n".to_string(),
        }),
    }
}

/// The exit status of a run: 128 plus the number of the stop signal of an
/// interrupted run, which takes precedence; otherwise 1 when a step failed
/// or the receipt that was asked for could not be written, and 0 when the
/// check passed.
pub fn exit_code(verdict: Verdict, receipt_written: bool) -> u8 {
    match verdict {
        Verdict::Interrupted(signal) => u8::try_from(128 + signal).unwrap_or(u8::MAX),
        Verdict::Failed => 1,
        Verdict::Passed if receipt_written => 0,
        Verdict::Passed => 1,
    }
}

/// The options of `cargo xtask check`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Options {
    pub sequential: bool,
    pub skip_formal: bool,
    pub receipt: Option<PathBuf>,
    /// The lanes of `--lanes`, or every lane without it.
    pub lanes: Vec<Lane>,
}

/// The command line of `cargo xtask check`.
fn cli() -> clap::Command {
    let about = (crate::COMMANDS.iter())
        .find(|command| command.name == "check")
        .map_or("", |command| command.about);
    clap::Command::new("check")
        .bin_name("cargo xtask check")
        .about(about)
        .arg(
            Arg::new("sequential")
                .long("sequential")
                .help("Run every step in one lane, in order, and stop at the first failure")
                .action(ArgAction::SetTrue),
        )
        .arg(
            Arg::new("skip-formal")
                .long("skip-formal")
                .help("Record the formal step as not run; CI does not accept it")
                .action(ArgAction::SetTrue),
        )
        .arg(
            Arg::new("receipt")
                .long("receipt")
                .value_name("PATH")
                .help(
                    "Write a JSON receipt of the run to PATH, whether the check passes, fails or \
                     is interrupted",
                )
                .value_parser(value_parser!(PathBuf)),
        )
        .arg(
            Arg::new("lanes")
                .long("lanes")
                .value_name("LIST")
                .help(
                    "Run only the steps of the lanes of LIST, names of lint, debug, package and \
                     formal separated by commas, and record the other steps as not run",
                )
                .value_parser(Lane::list),
        )
}

/// The arguments of the check when `args`, the arguments of `cargo xtask`,
/// name it: `check` with options of the check after it, before it or both,
/// in any order. The options before `check` come first, and the value of an
/// option that takes one is not read as the command, so that
/// `cargo xtask --receipt check check` writes the receipt `check`. `None`
/// when no `check` follows the options of the check that start `args`.
pub fn arguments<'a>(args: &[&'a str]) -> Option<Vec<&'a str>> {
    let cli = cli();
    let mut at = 0;
    loop {
        let arg = *args.get(at)?;
        if arg == "check" {
            return Some([&args[..at], &args[at + 1..]].concat());
        }
        let name = arg.strip_prefix("--")?;
        let (long, inline) = (name.split_once('=')).map_or((name, false), |(long, _)| (long, true));
        let option = (cli.get_arguments()).find(|option| option.get_long() == Some(long))?;
        at += if option.get_action().takes_values() && !inline {
            2
        } else {
            1
        };
    }
}

/// The options in `args`, the arguments of the check that [`arguments`]
/// gives.
fn options(args: &[&str]) -> Result<Options, clap::Error> {
    let matches =
        cli().try_get_matches_from(std::iter::once("check").chain(args.iter().copied()))?;
    Ok(Options {
        sequential: matches.get_flag("sequential"),
        skip_formal: matches.get_flag("skip-formal"),
        receipt: matches.get_one::<PathBuf>("receipt").cloned(),
        lanes: (matches.get_one::<Vec<Lane>>("lanes").cloned()).unwrap_or(Lane::ALL.to_vec()),
    })
}

/// Entry point of `cargo xtask check`, with the arguments of the check that
/// [`arguments`] gives. `--help` prints the help and exits with 0, and a
/// usage error exits with 2.
pub fn command(root: PathBuf, args: &[&str]) -> ExitCode {
    match options(args) {
        Err(error) => {
            let _ = error.print();
            ExitCode::from(u8::try_from(error.exit_code()).unwrap_or(2))
        }
        Ok(options) => {
            let steps = select(steps(options.skip_formal), &options.lanes);
            ExitCode::from(run(&root, &options, &steps))
        }
    }
}

/// The current UTC time in the basic ISO 8601 form `%Y%m%dT%H%M%S.%fZ`, for
/// names of run directories.
fn utc_stamp() -> String {
    let since = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default();
    let seconds = i64::try_from(since.as_secs()).unwrap_or(0);
    let at = UtcDateTime::from_unix_timestamp(seconds).unwrap_or(UtcDateTime::UNIX_EPOCH);
    format!(
        "{:04}{:02}{:02}T{:02}{:02}{:02}.{:06}Z",
        at.year(),
        u8::from(at.month()),
        at.day(),
        at.hour(),
        at.minute(),
        at.second(),
        since.subsec_micros(),
    )
}

/// Creates the directory of the step logs of a new run below `root`.
fn create_logs(root: &Path) -> Result<PathBuf, String> {
    let name = format!("{}-{}", utc_stamp(), std::process::id());
    let dir = root.join(LOGS).join(name);
    match fs::create_dir_all(&dir) {
        Ok(()) => Ok(dir),
        Err(error) => Err(format!("cannot create {}: {error}", dir.display())),
    }
}

/// Runs `steps` in `root` with `options`, prints the summary, writes the
/// receipt if one was asked for and returns the exit status. A stop signal
/// that arrives from before the first step until the report is made, once
/// the steps have ended and the Git state after them has been read, stops
/// the check instead of ending it; one that arrives later, while the summary
/// is printed or the receipt written, is ignored.
pub fn run(root: &Path, options: &Options, steps: &[Step]) -> u8 {
    process::init();
    let before = options
        .receipt
        .as_ref()
        .map(|_| (receipt::GitState::read(root), receipt::rustc_version(root)));
    let logs = create_logs(root);
    let mode = if options.sequential {
        Mode::Sequential
    } else {
        Mode::Parallel
    };
    let ran = lanes::run(root, steps, mode, logs.as_deref().map_err(String::as_str));
    let after = options
        .receipt
        .as_ref()
        .map(|_| receipt::GitState::read(root));
    let report = Report {
        mode,
        layout: layout(steps),
        selected: options.lanes.clone(),
        outcomes: ran.outcomes,
        elapsed: ran.elapsed,
        signal: process::stop_signal(),
    };
    let logs = match &logs {
        Ok(dir) => format!(
            "step logs in {}",
            dir.strip_prefix(root).unwrap_or(dir).display()
        ),
        Err(error) => format!("no step logs: {error}"),
    };
    print!("{}", summary(&report, &logs));
    match ending(&report) {
        Ok(line) => print!("{line}"),
        Err(lines) => eprint!("{lines}"),
    }
    let mut written = true;
    if let (Some(path), Some((before, rustc)), Some(after)) = (&options.receipt, before, after) {
        let text = receipt::render(
            &before,
            &after,
            rustc.as_deref(),
            &report,
            &receipt::Environment::read(),
        );
        match receipt::write(path, &text) {
            Ok(()) => println!("receipt written to {}", path.display()),
            Err(error) => {
                eprintln!("cannot write the receipt {}: {error}", path.display());
                written = false;
            }
        }
    }
    exit_code(report.verdict(), written)
}

#[cfg(test)]
mod tests {
    use std::fs::File;
    use std::process::{Command, Stdio};
    use std::time::Instant;

    use serde_json::Value;
    use yaml_rust2::Yaml;

    use super::*;
    use crate::formal::process::tests::{probe, with_hangup};
    use crate::scratch::Scratch;

    /// The steps in the order in which `--sequential` runs them.
    pub(super) const ORDER: [&str; 16] = [
        "fmt",
        "clippy",
        "kalyx-fmt",
        "kalyx-clippy",
        "test",
        "kalyx-test",
        "kalyx-symbols",
        "kalyx-allocation",
        "kalyx-repl",
        "docs",
        "commits",
        "workflows",
        "lean",
        "subset",
        "guard",
        "formal",
    ];

    /// The variable that makes the process of a test the check that the
    /// test stops, in the directory that it names.
    const STOPPED: &str = "KALYX_XTASK_CHECK_STOP";

    #[test]
    fn the_committed_workflows_pull_the_pinned_image() {
        let mut tree = Tree::load(&crate::repo::root()).expect("the tracked files");
        assert_eq!(image_problems(&tree), Vec::<String>::new());
        let pin = Layout::PRODUCTION.image_pin;
        let text = tree.text(pin).expect("the pin is tracked").to_string();
        let (_, pinned) = tools::image_pin(&text).expect("the pin reads");
        // A workflow that runs on pull requests only, or on push only.
        let workflow =
            |on: &str, image: &str| format!("on: {on}\njobs:\n  j:\n    image: {image}\n");
        let (repository, digest) = pinned.split_once('@').expect("a digest");
        let tag = format!("{repository}:latest");
        tree.insert(
            ".github/workflows/push.yml",
            Entry::File(workflow("push", &tag).into()),
        );
        tree.insert("docs/image.md", Entry::File(tag.clone().into()));
        assert_eq!(image_problems(&tree), Vec::<String>::new());
        let path = ".github/workflows/z.yml";
        tree.insert(path, Entry::File(workflow("pull_request", &tag).into()));
        assert_eq!(image_problems(&tree), [format!("{path}:4: not {pinned}")]);
        // Another pin than the one the workflows name.
        let other = text.replace(&digest[7..], &"0".repeat(64));
        tree.insert(path, Entry::File(workflow("pull_request", &pinned).into()));
        tree.insert(pin, Entry::File(other.clone().into()));
        let problems = image_problems(&tree);
        let (_, reference) = tools::image_pin(&other).expect("the other pin reads");
        assert!(
            problems.contains(&format!("no workflow names {reference}")),
            "{problems:?}"
        );
        assert!(
            problems.contains(&format!("{path}:4: not {reference}")),
            "{problems:?}"
        );
        // No pull request workflow names the image.
        let mut tree = Tree::from_files(&[(pin, &text), (".github/workflows/a.yml", "on: push\n")]);
        assert_eq!(
            image_problems(&tree),
            [format!("no workflow names {pinned}")]
        );
        tree.insert(pin, Entry::Symlink("elsewhere".to_string()));
        assert_eq!(image_problems(&tree).len(), 1);
    }

    #[test]
    fn the_workflows_step_checks_the_image_references() {
        // A repository that tracks the committed pin and the committed
        // workflow of the gate, which names the pinned image or a tag of it.
        let root = crate::repo::root();
        let scratch = Scratch::temporary("workflows");
        let pin = Layout::PRODUCTION.image_pin;
        let text = std::fs::read_to_string(root.join(pin)).expect("the pin");
        let (repository, pinned) = tools::image_pin(&text).expect("the pin reads");
        let path = ".github/workflows/formal.yml";
        let workflow = std::fs::read_to_string(root.join(path)).expect("the workflow");
        assert!(workflow.contains(&pinned), "{path} names {pinned}");
        scratch.write(pin, &text);
        let git = |args: &[&str]| {
            let status = Command::new("git")
                .args(args)
                .current_dir(&scratch.0)
                .env("GIT_CONFIG_NOSYSTEM", "1")
                .env("GIT_CONFIG_GLOBAL", "/dev/null")
                .status()
                .expect("run git");
            assert!(status.success(), "git {args:?}");
        };
        git(&["init", "--quiet"]);
        let tag = format!("{repository}:latest");
        for image in [pinned.as_str(), tag.as_str()] {
            scratch.write(path, &workflow.replace(&pinned, image));
            git(&["add", "--all"]);
            let mut facts = Facts::new();
            let result = check_workflows(&scratch.0, &mut facts);
            assert_eq!(facts, [("files".to_string(), path.to_string())]);
            if image == pinned {
                assert_eq!(result, Ok(()));
            } else {
                let problems = result.expect_err("a tag fails the step");
                assert!(problems.contains(&format!("no workflow names {pinned}")));
                let line = workflow.lines().position(|line| line.contains(&pinned));
                let line = line.expect("the line of the reference") + 1;
                let named = format!("{path}:{line}: not {pinned}");
                assert!(
                    problems.lines().any(|problem| problem == named),
                    "{problems}"
                );
            }
        }
    }

    #[test]
    fn cache_problems_reject_a_save_in_a_pull_request_workflow() {
        let tree = Tree::load(&crate::repo::root()).expect("the tracked files");
        assert_eq!(cache_problems(&tree), Vec::<String>::new());
        let path = ".github/workflows/a.yml";
        let sha = "0123456789abcdef0123456789abcdef01234567";
        let workflow = |on: &str, uses: &str| {
            format!("on: {on}\njobs:\n  j:\n    steps:\n      - uses: {uses}\n")
        };
        let problems =
            |text: &str| cache_problems(&Tree::from_files(&[(path, text), ("README.md", text)]));
        let saves = "which saves a cache, in a workflow that runs on pull_request";
        let named = |line: usize, action: &str| format!("{path}:{line}: names {action}, {saves}");
        let used = |action: &str| {
            format!(
                "{path}: job `j` uses {action}, {saves}; such a job restores a cache with \
                 actions/cache/restore"
            )
        };
        for action in CACHE_SAVES {
            let uses = format!("{action}@{sha}");
            let both = [named(5, action), used(action)];
            assert_eq!(problems(&workflow("pull_request", &uses)), both);
            assert_eq!(problems(&workflow("[push, pull_request]", &uses)), both);
            assert_eq!(problems(&workflow("Pull_Request", &uses)), both);
            let upper = uses.to_ascii_uppercase();
            assert_eq!(problems(&workflow("pull_request", &upper)), both);
            // A workflow whose triggers cannot be read counts as one that
            // runs on pull requests.
            assert_eq!(problems(&workflow("", &uses)), both);
            // A workflow that does not run on pull requests may save.
            assert_eq!(problems(&workflow("push", &uses)), Vec::<String>::new());
            assert_eq!(
                problems(&workflow(
                    "{push: {branches: [main]}, schedule: [{cron: '1 2 * * *'}]}",
                    &uses
                )),
                Vec::<String>::new()
            );
        }
        // Restoring is what a pull request workflow does.
        let restore = format!("actions/cache/restore@{sha}");
        assert_eq!(
            problems(&workflow("pull_request", &restore)),
            Vec::<String>::new()
        );
        // A comment counts, and so does a use that an escape hides.
        let comment = format!(
            "on: pull_request\n# then actions/cache/save@{sha}\njobs:\n  j:\n    steps:\n      \
             - uses: {restore}\n"
        );
        assert_eq!(problems(&comment), [named(2, "actions/cache/save")]);
        let escaped = format!(
            "on: pull_request\njobs:\n  j:\n    steps:\n      - uses: \"actions/cache\\x2Fsave@{sha}\"\n"
        );
        assert_eq!(problems(&escaped), [used("actions/cache/save")]);
        // The steps of a reusable workflow or of a local action are not
        // read, so a pull request workflow uses neither.
        let unread =
            "whose steps this check does not read, in a workflow that runs on pull_request";
        let reusable =
            |called: &str| format!("on: pull_request\njobs:\n  j:\n    uses: {called}\n");
        for called in [
            "./.github/workflows/b.yml".to_string(),
            format!("owner/repo/.github/workflows/b.yml@{sha}"),
        ] {
            let text = reusable(&called);
            let problem = format!("{path}: job `j` calls the workflow `{called}`, {unread}");
            assert_eq!(problems(&text), [problem]);
            assert_eq!(
                problems(&text.replace("pull_request", "push")),
                Vec::<String>::new()
            );
        }
        let local = "./.github/actions/x";
        let problem = format!("{path}: job `j` uses the local action `{local}`, {unread}");
        assert_eq!(problems(&workflow("pull_request", local)), [problem]);
        assert_eq!(problems(&workflow("push", local)), Vec::<String>::new());
    }

    #[test]
    fn the_workflows_step_rejects_a_cache_save_in_a_pull_request_workflow() {
        // A repository with the committed pin and the committed workflow of
        // the gate, as in the test of the image references, and a workflow
        // that runs on pull requests and uses a cache.
        let root = crate::repo::root();
        let scratch = Scratch::temporary("workflows-cache");
        let pin = Layout::PRODUCTION.image_pin;
        let formal = ".github/workflows/formal.yml";
        for file in [pin, formal] {
            let text = std::fs::read_to_string(root.join(file)).expect("a committed file");
            scratch.write(file, &text);
        }
        let git = |args: &[&str]| {
            let status = Command::new("git")
                .args(args)
                .current_dir(&scratch.0)
                .env("GIT_CONFIG_NOSYSTEM", "1")
                .env("GIT_CONFIG_GLOBAL", "/dev/null")
                .status()
                .expect("run git");
            assert!(status.success(), "git {args:?}");
        };
        git(&["init", "--quiet"]);
        let path = ".github/workflows/cache.yml";
        let sha = "0123456789abcdef0123456789abcdef01234567";
        for (action, saves) in [
            ("actions/cache/save", true),
            ("actions/cache", true),
            ("actions/cache/restore", false),
        ] {
            let workflow = format!(
                "on: pull_request\njobs:\n  j:\n    permissions: {{}}\n    steps:\n      \
                 - uses: {action}@{sha}\n"
            );
            scratch.write(path, &workflow);
            git(&["add", "--all"]);
            let result = check_workflows(&scratch.0, &mut Facts::new());
            if saves {
                let problems = result.expect_err("a save fails the step");
                let expected = format!("{path}: job `j` uses {action}, which saves a cache");
                assert!(problems.contains(&expected), "{problems}");
            } else {
                assert_eq!(result, Ok(()));
            }
        }
    }

    #[test]
    fn every_step_is_in_one_segment_or_lane() {
        let expected = [
            (
                Lane::Lint,
                vec!["fmt", "clippy", "kalyx-fmt", "kalyx-clippy"],
            ),
            (
                Lane::Debug,
                vec![
                    "test",
                    "kalyx-allocation",
                    "kalyx-repl",
                    "docs",
                    "commits",
                    "workflows",
                    "lean",
                    "subset",
                    "guard",
                ],
            ),
            (Lane::Package, vec!["kalyx-test", "kalyx-symbols"]),
            (Lane::Formal, vec!["formal"]),
        ]
        .map(|(lane, steps)| LaneSteps { lane, steps });
        for skip_formal in [false, true] {
            let steps = steps(skip_formal);
            let names: Vec<&str> = steps.iter().map(|step| step.name).collect();
            assert_eq!(names, ORDER, "the order of --sequential");
            assert_eq!(layout(&steps), expected);
            // Each step is in exactly one lane, and so in one segment.
            let mut placed: Vec<&str> = layout(&steps)
                .into_iter()
                .flat_map(|lane| lane.steps)
                .collect();
            placed.sort_unstable();
            let mut sorted = ORDER;
            sorted.sort_unstable();
            assert_eq!(placed, sorted);
        }
        let segments: Vec<(&str, u32)> = (Lane::ALL.iter())
            .map(|lane| (lane.name(), lane.segment()))
            .collect();
        assert_eq!(
            segments,
            [("lint", 1), ("debug", 2), ("package", 2), ("formal", 2)]
        );
    }

    /// The lanes of `run`, the whole command of a step of the check workflow,
    /// if it is the check under its deadline and nothing else.
    fn lanes_of(run: &str) -> Option<Vec<Lane>> {
        match Vec::from_iter(run.split(' ')).as_slice() {
            [
                "exec",
                "bash",
                ".github/scripts/deadline.sh",
                _,
                _,
                "cargo",
                "xtask",
                "check",
                "--lanes",
                list,
                "--receipt",
                "artifacts/check-receipt.json",
            ] => Lane::list(list).ok(),
            _ => None,
        }
    }

    /// The jobs of the check workflow `text`, each with its id, its name and
    /// the lanes that its steps run. A step that names xtask in any other form
    /// than [`lanes_of`] reads counts as a run of every lane.
    fn jobs_and_lanes(text: &str) -> Vec<(String, String, Vec<Lane>)> {
        let documents = YamlLoader::load_from_str(text).expect("valid YAML");
        let jobs = (documents.first())
            .and_then(|document| document["jobs"].as_hash())
            .expect("the workflow defines jobs");
        let lanes = |job: &Yaml| {
            let steps = job["steps"].as_vec().into_iter().flatten();
            let checks = (steps.filter_map(|step| step["run"].as_str()))
                .filter(|run| run.contains("xtask"))
                .flat_map(|run| lanes_of(run).unwrap_or_else(|| Lane::ALL.to_vec()));
            Vec::from_iter(checks)
        };
        let named = |(id, job): (&Yaml, &Yaml)| {
            let id = id.as_str().expect("a string job id").to_string();
            let name = job["name"].as_str().expect("a job name").to_string();
            (id, name, lanes(job))
        };
        jobs.iter().map(named).collect()
    }

    /// The script of the job `summary`. Its last command fails unless every
    /// job in `needs` has succeeded; one that was cancelled or skipped has not.
    const SUMMARY_SCRIPT: &str = r#"jq -r 'to_entries[] | "\(.key): \(.value.result)"' <<< "$NEEDS"
jq -e 'all(.[]; .result == "success")' <<< "$NEEDS" > /dev/null"#;

    /// The problems of the check workflow `text`: each lane is run by exactly
    /// one job, once; no job or step sets `continue-on-error`; and the job
    /// `summary`, which runs whatever the others did, needs exactly the other
    /// jobs, whatever they are, and runs [`SUMMARY_SCRIPT`] on their results.
    fn check_workflow_problems(text: &str) -> Vec<String> {
        let jobs = jobs_and_lanes(text);
        let mut problems = Vec::new();
        for lane in Lane::ALL {
            let runs = (jobs.iter())
                .flat_map(|(id, _, lanes)| lanes.iter().map(move |found| (id.as_str(), *found)));
            let by = Vec::from_iter(runs.filter(|run| run.1 == lane).map(|(id, _)| id));
            if by.len() != 1 {
                problems.push(format!("the lane {} is run by {by:?}", lane.name()));
            }
        }
        let documents = YamlLoader::load_from_str(text).expect("valid YAML");
        for (id, job) in documents[0]["jobs"].as_hash().expect("jobs") {
            let steps = job["steps"].as_vec().into_iter().flatten();
            if (steps.chain([job])).any(|part| !part["continue-on-error"].is_badvalue()) {
                problems.push(format!(
                    "{} continues on an error",
                    id.as_str().expect("an id")
                ));
            }
        }
        let summary = &documents[0]["jobs"]["summary"];
        if summary["if"].as_str() != Some("always()") {
            problems.push("summary does not always run".to_string());
        }
        let step = &summary["steps"][0];
        let script = step["run"].as_str().map(str::trim_end);
        if summary["steps"].as_vec().map(Vec::len) != Some(1)
            || !step["if"].is_badvalue()
            || step["env"]["NEEDS"].as_str() != Some("${{ toJSON(needs) }}")
            || script != Some(SUMMARY_SCRIPT)
        {
            problems.push("summary does not run its script".to_string());
        }
        let mut needs = Vec::from_iter(
            (summary["needs"].as_vec().into_iter().flatten())
                .map(|entry| entry.as_str().expect("a string job id in needs")),
        );
        needs.sort_unstable();
        let mut others = Vec::from_iter(
            (jobs.iter().map(|(id, _, _)| id.as_str())).filter(|id| *id != "summary"),
        );
        others.sort_unstable();
        if needs != others {
            problems.push(format!("summary needs {needs:?}, not {others:?}"));
        }
        problems
    }

    #[test]
    fn the_committed_check_workflow_partitions_every_lane_and_summarizes_every_job() {
        let tree = Tree::load(&crate::repo::root()).expect("the tracked files");
        let path = ".github/workflows/check.yml";
        let text = tree.text(path).expect("the check workflow is tracked");
        assert_eq!(check_workflow_problems(text), Vec::<String>::new());
        let jobs = jobs_and_lanes(text);
        let jobs = Vec::from_iter(
            (jobs.iter()).map(|(id, name, lanes)| (id.as_str(), name.as_str(), lanes.as_slice())),
        );
        let expected: [(&str, &str, &[Lane]); 4] = [
            ("check", "cargo xtask check", &[Lane::Lint, Lane::Debug]),
            ("package", "package checks", &[Lane::Package]),
            ("formal", "formal step", &[Lane::Formal]),
            ("summary", "check summary", &[]),
        ];
        assert_eq!(jobs, expected);
        // `text` with the only occurrence of `from` replaced by `to`.
        let changed = |from: &str, to: &str| {
            assert_eq!(text.matches(from).count(), 1, "{from}");
            check_workflow_problems(&text.replace(from, to))
        };
        // A summary that does not wait for the job of the package lane.
        let needs = "needs: [check, package, formal]";
        assert_eq!(
            changed(needs, "needs: [check, formal]"),
            [r#"summary needs ["check", "formal"], not ["check", "formal", "package"]"#]
        );
        // A summary that is skipped, which GitHub counts as a success, once a
        // job that it needs has failed.
        assert_eq!(
            changed(&format!("{needs}\n    if: always()"), needs),
            ["summary does not always run"]
        );
        // A lane that no job runs, and one that two jobs run.
        assert_eq!(
            changed("--lanes package", "--lanes formal"),
            [
                "the lane package is run by []",
                r#"the lane formal is run by ["package", "formal"]"#
            ]
        );
        // A command that runs every lane, and one with more after it.
        let command = "--lanes package --receipt artifacts/check-receipt.json";
        for to in [
            "--receipt artifacts/check-receipt.json".to_string(),
            format!("{command} || true"),
        ] {
            assert_eq!(
                changed(command, &to),
                [
                    r#"the lane lint is run by ["check", "package"]"#,
                    r#"the lane debug is run by ["check", "package"]"#,
                    r#"the lane formal is run by ["package", "formal"]"#
                ]
            );
        }
        // A job and a step that succeed although the tests failed.
        let job = "    name: package checks\n";
        for (from, to) in [
            (job, format!("{job}    continue-on-error: true\n")),
            (
                command,
                format!("{command}\n        continue-on-error: true"),
            ),
        ] {
            assert_eq!(changed(from, &to), ["package continues on an error"]);
        }
        // A summary that counts a cancelled or skipped job as a success.
        assert_eq!(
            changed(r#".result == "success""#, r#".result != "failure""#),
            ["summary does not run its script"]
        );
    }

    /// The step of the workflow job `job` named `name`, and its place among
    /// the steps.
    fn step_named<'a>(job: &'a Yaml, name: &str) -> (usize, &'a Yaml) {
        let mut steps = job["steps"].as_vec().into_iter().flatten().enumerate();
        let found = steps.find(|(_, step)| step["name"].as_str() == Some(name));
        found.unwrap_or_else(|| panic!("a step {name}"))
    }

    /// Writes the shell script `text` as the program `file` of `scratch`, and
    /// gives a path that finds the programs of its directory `bin` first.
    fn stand_in(scratch: &Scratch, file: &str, text: &str) -> String {
        use std::os::unix::fs::PermissionsExt;
        scratch.write(file, &format!("#!/bin/sh\n{text}"));
        let executable = fs::Permissions::from_mode(0o755);
        fs::set_permissions(scratch.0.join(file), executable).expect("chmod");
        let path = std::env::var("PATH").unwrap_or_default();
        format!("{}:{path}", scratch.0.join("bin").display())
    }

    /// Whether jq is on the path, as on the runners.
    fn has_jq() -> bool {
        let jq = Command::new("jq")
            .arg("--version")
            .stdout(Stdio::null())
            .status();
        jq.is_ok_and(|status| status.success())
    }

    #[test]
    fn the_guard_reads_the_labels_of_the_pull_request_as_they_are() {
        let tree = Tree::load(&crate::repo::root()).expect("the tracked files");
        let text = tree.text(".github/workflows/formal.yml");
        let documents = YamlLoader::load_from_str(text.expect("the workflow is tracked"));
        let documents = documents.expect("valid YAML");
        let guard = &documents[0]["jobs"]["guard"];
        let permission = guard["permissions"]["pull-requests"].as_str();
        assert_eq!(permission, Some("read"));
        let (at, step) = step_named(guard, "Read the labels of the pull request");
        let (next, check) = step_named(guard, "Check the pull request with formal guard");
        assert_eq!(next, at + 1);
        let judged = check["run"].as_str().expect("a script");
        assert!(judged.contains("formal guard --event artifacts/formal/event.json"));
        assert!(!judged.contains("GITHUB_EVENT_PATH"), "{judged}");
        let number = step["env"]["NUMBER"].as_str();
        assert_eq!(number, Some("${{ github.event.pull_request.number }}"));
        let token = step["env"]["GH_TOKEN"].as_str();
        assert_eq!(token, Some("${{ github.token }}"));
        let script = step["run"].as_str().expect("a script");
        assert!(!script.contains("${{"), "{script}");
        if !has_jq() {
            eprintln!("skipped: jq is not on the path");
            return;
        }
        // On an event with the action `action` of the label `spec` and the
        // labels `labels`, while the API gives the pull request the head
        // `head` and the labels `now`: whether the step passes, and the event
        // that it writes. An empty head stands for a request that fails.
        let event = |action: &str, labels: &[&str]| {
            let labels =
                Vec::from_iter(labels.iter().map(|name| serde_json::json!({"name": name})));
            serde_json::json!({
                "action": action,
                "label": {"name": "spec"},
                "pull_request": {
                    "body": "b",
                    "base": {"sha": "0"},
                    "head": {"sha": "abc"},
                    "labels": labels,
                },
            })
        };
        let run = |action: &str, labels: &[&str], head: &str, now: &[&str]| {
            let scratch = Scratch::temporary("labels");
            let gh = "[ \"$*\" = \"api repos/casxi-lab/kalyx/pulls/7\" ] && cat pull.json\n";
            let path = stand_in(&scratch, "bin/gh", gh);
            scratch.write("event.json", &event(action, labels).to_string());
            if !head.is_empty() {
                let mut pull = event("", now)["pull_request"].clone();
                pull["body"] = "other".into();
                pull["base"]["sha"] = "1".into();
                pull["head"]["sha"] = head.into();
                scratch.write("pull.json", &pull.to_string());
            }
            // With the shell of the steps, in the directory `scratch`.
            scratch.write("step.sh", script);
            let output = Command::new("bash")
                .args(["--noprofile", "--norc", "-eo", "pipefail", "step.sh"])
                .current_dir(&scratch.0)
                .env_clear()
                .env("PATH", path)
                .env("GITHUB_REPOSITORY", "casxi-lab/kalyx")
                .env("GITHUB_EVENT_PATH", "event.json")
                .env("NUMBER", "7")
                .output()
                .expect("run the script of the step");
            let written = fs::read_to_string(scratch.0.join("artifacts/formal/event.json"));
            let written = serde_json::from_str::<Value>(&written.unwrap_or_default());
            (output.status.success(), written.ok())
        };
        // The labels are those of the API, whether the event has fewer or
        // more, and everything else is that of the event.
        let hostile = "$(exit 1)`exit 1`'\"::error::x";
        let taken: [(&str, &[&str], &[&str]); 5] = [
            ("opened", &[], &["spec"]),
            ("opened", &["spec"], &[]),
            ("edited", &["spec"], &["proof", hostile]),
            ("labeled", &["spec"], &["proof", "spec"]),
            ("unlabeled", &["proof"], &["proof"]),
        ];
        for (action, labels, now) in taken {
            let expected = (true, Some(event(action, now)));
            assert_eq!(run(action, labels, "abc", now), expected, "{action}");
        }
        // Another head, a request that fails, and labels that lack the one
        // that the event added or hold the one that it removed fail the step,
        // which then leaves no event for the guard.
        let refused: [(&str, &str, &[&str]); 4] = [
            ("opened", "def", &["spec"]),
            ("opened", "", &[]),
            ("labeled", "abc", &["proof"]),
            ("unlabeled", "abc", &["proof", "spec"]),
        ];
        for (action, head, now) in refused {
            assert_eq!(run(action, &["spec"], head, now), (false, None), "{action}");
        }
    }

    #[test]
    fn the_committed_repository_has_no_calibration_project_files() {
        let tree = Tree::load(&crate::repo::root()).expect("the tracked files");
        let calibration = Layout::CALIBRATION.project;
        assert_eq!(calibration, "verification/qualification/calibration");
        let found: Vec<&str> = tree
            .entries()
            .map(|(path, _)| path)
            .filter(|path| crate::repo::is_within(path, calibration))
            .collect();
        assert_eq!(found, Vec::<&str>::new());
    }

    #[test]
    fn command_steps_cover_the_xtask_workspace_the_package_the_allocation_check_and_the_session() {
        let mut seen = Vec::new();
        for step in steps(false) {
            if let Action::Commands(commands) = step.action {
                for cmd in commands {
                    let at = cmd.args.iter().position(|arg| arg == "--manifest-path");
                    let at = at.expect("each command names a manifest");
                    seen.push((step.name, cmd.args[at + 1].clone()));
                }
            }
        }
        assert_eq!(
            seen,
            [
                ("fmt", MANIFEST.to_string()),
                ("clippy", MANIFEST.to_string()),
                ("kalyx-fmt", PACKAGE_MANIFEST.to_string()),
                ("kalyx-clippy", PACKAGE_MANIFEST.to_string()),
                ("test", MANIFEST.to_string()),
                ("kalyx-test", PACKAGE_MANIFEST.to_string()),
                ("kalyx-allocation", ALLOCATION_MANIFEST.to_string()),
                ("kalyx-allocation", ALLOCATION_MANIFEST.to_string()),
                ("kalyx-allocation", ALLOCATION_MANIFEST.to_string()),
                ("kalyx-allocation", ALLOCATION_MANIFEST.to_string()),
                ("kalyx-repl", REPL_MANIFEST.to_string()),
                ("kalyx-repl", REPL_MANIFEST.to_string()),
                ("kalyx-repl", REPL_MANIFEST.to_string()),
            ]
        );
    }

    /// The arguments of each command of the step `name`.
    fn commands_of(name: &str) -> Vec<Vec<String>> {
        let steps = steps(false);
        let step = steps.iter().find(|step| step.name == name).unwrap();
        match &step.action {
            Action::Commands(commands) => commands.iter().map(|cmd| cmd.args.clone()).collect(),
            _ => panic!("{name} runs a command"),
        }
    }

    /// The arguments of the single command of the step `name`.
    fn args_of(name: &str) -> Vec<String> {
        let commands = commands_of(name);
        assert_eq!(commands.len(), 1, "{name}");
        commands[0].clone()
    }

    #[test]
    fn clippy_denies_warnings_and_cargo_uses_the_lock_file() {
        for (fmt, clippy, test) in [
            ("fmt", "clippy", "test"),
            ("kalyx-fmt", "kalyx-clippy", "kalyx-test"),
        ] {
            let warnings = ["--".to_string(), "-D".to_string(), "warnings".to_string()];
            assert!(args_of(clippy).ends_with(&warnings), "{clippy}");
            assert!(args_of(clippy).contains(&"--all-targets".to_string()));
            assert!(args_of(clippy).contains(&"--locked".to_string()));
            assert!(args_of(test).contains(&"--locked".to_string()));
            assert!(args_of(fmt).contains(&"--check".to_string()));
        }
    }

    // The allocation step format-checks the check crate, lints it with
    // warnings as errors, runs the tests of its verdict and then runs it,
    // each with its own lock file.
    #[test]
    fn the_allocation_step_checks_and_runs_the_allocation_crate() {
        let commands = commands_of("kalyx-allocation");
        let subcommands: Vec<&str> = commands.iter().map(|args| args[0].as_str()).collect();
        assert_eq!(subcommands, ["fmt", "clippy", "test", "run"]);
        assert!(commands[0].contains(&"--check".to_string()));
        let warnings = ["--".to_string(), "-D".to_string(), "warnings".to_string()];
        assert!(commands[1].ends_with(&warnings));
        assert!(commands[1].contains(&"--all-targets".to_string()));
        assert!(commands[1].contains(&"--locked".to_string()));
        assert!(commands[2].contains(&"--locked".to_string()));
        assert!(commands[3].contains(&"--locked".to_string()));
    }

    // The step of the interactive session format-checks its crate, lints it
    // with warnings as errors and runs its tests, each with its own lock file.
    #[test]
    fn the_repl_step_checks_the_repl_crate() {
        let commands = commands_of("kalyx-repl");
        let subcommands: Vec<&str> = commands.iter().map(|args| args[0].as_str()).collect();
        assert_eq!(subcommands, ["fmt", "clippy", "test"]);
        assert!(commands[0].contains(&"--check".to_string()));
        let warnings = ["--".to_string(), "-D".to_string(), "warnings".to_string()];
        assert!(commands[1].ends_with(&warnings));
        assert!(commands[1].contains(&"--all-targets".to_string()));
        assert!(commands[1].contains(&"--locked".to_string()));
        assert!(commands[2].contains(&"--locked".to_string()));
    }

    #[test]
    fn the_command_line_takes_the_options_in_any_order() {
        let all = ["--sequential", "--skip-formal", "--receipt p"];
        let expected = Options {
            sequential: true,
            skip_formal: true,
            receipt: Some(PathBuf::from("p")),
            lanes: Lane::ALL.to_vec(),
        };
        // Every order of the three options.
        let orders = (0..27).map(|n| [n % 3, n / 3 % 3, n / 9]);
        let orders = orders.filter(|order| {
            let mut sorted = *order;
            sorted.sort_unstable();
            sorted == [0, 1, 2]
        });
        for order in orders {
            // `check` before all the options, between them and after them.
            for split in 0..=order.len() {
                let mut words = order.map(|at| all[at]).to_vec();
                words.insert(split, "check");
                let line = words.join(" ");
                let words: Vec<&str> = line.split(' ').collect();
                let args = arguments(&words).expect("the line names the check");
                assert_eq!(
                    options(&args).expect("the options parse"),
                    expected,
                    "{line}"
                );
            }
        }
        let none = Options {
            sequential: false,
            skip_formal: false,
            receipt: None,
            lanes: Lane::ALL.to_vec(),
        };
        assert_eq!(options(&[]).expect("no option"), none);
        for wrong in [
            &["--receipt"][..],
            &["--fast"],
            &["--sequential", "--sequential"],
            &["--skip-formal", "--skip-formal"],
            &["--receipt", "a", "--receipt", "b"],
            &["extra"],
        ] {
            let error = options(wrong).expect_err("a usage error");
            assert_eq!(error.exit_code(), 2, "{wrong:?}");
        }
        let help = options(&["--help"]).expect_err("help is printed");
        assert_eq!(help.exit_code(), 0);
        let text = help.to_string();
        for option in ["--sequential", "--skip-formal", "--receipt <PATH>"] {
            assert!(text.contains(option), "{text}");
        }
    }

    #[test]
    fn only_options_of_the_check_come_before_it() {
        let cases: [(&[&str], &[&str]); 4] = [
            (&["check"], &[]),
            (
                &["--receipt=p", "check", "--sequential"],
                &["--receipt=p", "--sequential"],
            ),
            (&["--receipt", "check", "check"], &["--receipt", "check"]),
            (
                &["--sequential", "check", "--sequential"],
                &["--sequential", "--sequential"],
            ),
        ];
        for (line, args) in cases {
            assert_eq!(arguments(line).as_deref(), Some(args), "{line:?}");
        }
        let receipt = options(&arguments(&["--receipt", "check", "check"]).expect("the check"));
        assert_eq!(
            receipt.expect("a receipt").receipt,
            Some(PathBuf::from("check"))
        );
        let twice =
            options(&arguments(&["--sequential", "check", "--sequential"]).expect("the check"));
        assert_eq!(twice.expect_err("a usage error").exit_code(), 2);
        for other in [
            &[][..],
            &["help"],
            &["--sequential"],
            &["--receipt", "check"],
            &["--fast", "check"],
            &["extra", "check"],
            &["formal", "run", "check"],
        ] {
            assert_eq!(arguments(other), None, "{other:?}");
        }
    }

    #[test]
    fn the_lanes_option_runs_its_lanes_and_records_the_other_steps_as_not_run() {
        // The names of lanes, once each and in any order, in the order of the
        // lanes; every lane without the option.
        let lanes = |line: &[&str]| options(line).map(|options| options.lanes);
        let given = lanes(&["--lanes", "formal,lint"]).expect("two lanes");
        assert_eq!(given, [Lane::Lint, Lane::Formal]);
        assert_eq!(lanes(&[]).expect("no option"), Lane::ALL);
        for wrong in ["", "lint,", "lint,lint", "fast", "Lint", "lint debug"] {
            let error = lanes(&["--lanes", wrong]).expect_err("a usage error");
            assert_eq!(error.exit_code(), 2, "{wrong:?}");
        }
        let twice = lanes(&["--lanes", "lint", "--lanes", "debug"]);
        assert_eq!(twice.expect_err("a usage error").exit_code(), 2);
        let help = options(&["--help"]).expect_err("help").to_string();
        assert!(help.contains("--lanes <LIST>"), "{help}");
        // The steps that a selection leaves out, with the detail, whatever
        // --skip-formal says of the formal step.
        let skipped = |steps: Vec<Step>| {
            let skip = |step: Step| match step.action {
                Action::Skip(option) => Some((step.name, option)),
                _ => None,
            };
            Vec::from_iter(steps.into_iter().filter_map(skip))
        };
        assert_eq!(
            skipped(select(steps(true), &Lane::ALL)),
            Vec::<(&str, &str)>::new()
        );
        let others = ORDER.into_iter().filter(|name| *name != "formal");
        let expected = Vec::from_iter(others.map(|name| (name, "--lanes")));
        assert_eq!(skipped(select(steps(true), &[Lane::Formal])), expected);
        // Runs of a step in each lane, of the debug and formal lanes, in both
        // modes; the receipt lists every lane and the selected ones.
        for mode in [None, Some("--sequential")] {
            let scratch = Scratch::temporary("lanes");
            let path = scratch.0.join("receipt.json").display().to_string();
            let mut line = vec!["--lanes", "debug,formal", "--receipt", path.as_str()];
            line.extend(mode);
            let options = options(&line).expect("the options");
            let fake = |lane: Lane| Step {
                name: lane.name(),
                lane,
                action: Action::Internal(Box::new(|_, _| Ok(()))),
            };
            let steps = select(Lane::ALL.map(fake).into(), &options.lanes);
            assert_eq!(run(&scratch.0, &options, &steps), 0);
            let text = fs::read_to_string(&path).expect("the receipt");
            let receipt: Value = serde_json::from_str(&text).expect("JSON");
            assert_eq!(receipt["format"], 3);
            assert_eq!(receipt["result"], "passed");
            assert_eq!(
                receipt["selected_lanes"],
                serde_json::json!(["debug", "formal"])
            );
            assert_eq!(receipt["lanes"].as_array().map(Vec::len), Some(4));
            let steps = receipt["steps"].as_array().expect("the steps");
            let shown = Vec::from_iter(steps.iter().map(|step| {
                let detail = step.get("detail").and_then(Value::as_str);
                (step["status"].as_str(), detail, step["offset_ms"].is_null())
            }));
            let not_run = (Some("not run"), Some("--lanes"), true);
            let passed = (Some("passed"), None, false);
            assert_eq!(shown, [not_run, passed, not_run, passed], "{mode:?}");
        }
        // The formal lane alone with --skip-formal: the formal step keeps the
        // detail of that option.
        let scratch = Scratch::temporary("lanes-formal");
        let path = scratch.0.join("receipt.json").display().to_string();
        let options = options(&[
            "--lanes",
            "formal",
            "--skip-formal",
            "--receipt",
            path.as_str(),
        ]);
        let options = options.expect("the options");
        let steps = select(steps(options.skip_formal), &options.lanes);
        assert_eq!(run(&scratch.0, &options, &steps), 0);
        let text = fs::read_to_string(&path).expect("the receipt");
        let receipt: Value = serde_json::from_str(&text).expect("JSON");
        let details = Vec::from_iter(
            (receipt["steps"].as_array().into_iter().flatten())
                .map(|step| (step["name"].as_str(), step["detail"].as_str())),
        );
        let mut expected = Vec::from_iter(
            ORDER[..ORDER.len() - 1]
                .iter()
                .map(|name| (Some(*name), Some("--lanes"))),
        );
        expected.push((Some("formal"), Some("--skip-formal")));
        assert_eq!(details, expected);
    }

    #[test]
    fn a_stop_keeps_the_detail_of_the_steps_that_the_lanes_option_leaves_out() {
        // The lint lane fails, which stops the check before the steps of the
        // other lanes, in both modes.
        for mode in [None, Some("--sequential")] {
            let scratch = Scratch::temporary("lanes-stop");
            let path = scratch.0.join("receipt.json").display().to_string();
            let mut line = vec!["--lanes", "lint", "--receipt", path.as_str()];
            line.extend(mode);
            let options = options(&line).expect("the options");
            let fake = |lane: Lane| Step {
                name: lane.name(),
                lane,
                action: match lane {
                    Lane::Lint => Action::Internal(Box::new(|_, _| Err("forced".to_string()))),
                    _ => Action::Internal(Box::new(|_, _| Ok(()))),
                },
            };
            let steps = select(Lane::ALL.map(fake).into(), &options.lanes);
            assert_eq!(run(&scratch.0, &options, &steps), 1);
            let text = fs::read_to_string(&path).expect("the receipt");
            let receipt: Value = serde_json::from_str(&text).expect("JSON");
            assert_eq!(receipt["result"], "failed");
            let steps = receipt["steps"].as_array().expect("the steps");
            let shown = Vec::from_iter(
                (steps.iter()).map(|step| (step["status"].as_str(), step["detail"].as_str())),
            );
            let not_run = (Some("not run"), Some("--lanes"));
            let failed = (Some("failed"), Some("forced"));
            assert_eq!(shown, [failed, not_run, not_run, not_run], "{mode:?}");
        }
    }

    /// An outcome of a step that ran from `start` for `seconds`.
    fn ran(step: &'static str, lane: Lane, status: Status, start: f64, seconds: f64) -> Outcome {
        Outcome {
            step,
            lane,
            status,
            offset: Some(Duration::from_secs_f64(start)),
            duration: Duration::from_secs_f64(seconds),
            facts: Facts::new(),
        }
    }

    /// A report of four steps, with the package and formal lanes empty.
    fn sample() -> Report {
        let not_run = Outcome {
            step: "docs",
            lane: Lane::Debug,
            status: Status::NotRun,
            offset: None,
            duration: Duration::ZERO,
            facts: Facts::new(),
        };
        let outcomes = vec![
            ran("fmt", Lane::Lint, Status::Passed, 0.0, 0.43),
            ran(
                "test",
                Lane::Debug,
                Status::Cancelled("step formal failed".to_string()),
                15.72,
                3.021,
            ),
            ran(
                "formal",
                Lane::Formal,
                Status::Failed("`cargo test` exited with exit status: 101".to_string()),
                15.72,
                3.0,
            ),
            not_run,
        ];
        let lane = |lane, steps| LaneSteps { lane, steps };
        Report {
            mode: Mode::Parallel,
            layout: vec![
                lane(Lane::Lint, vec!["fmt"]),
                lane(Lane::Debug, vec!["test", "docs"]),
                lane(Lane::Package, vec![]),
                lane(Lane::Formal, vec![]),
            ],
            selected: Lane::ALL.to_vec(),
            outcomes,
            elapsed: Duration::from_millis(18_760),
            signal: None,
        }
    }

    #[test]
    fn the_summary_has_a_row_with_seconds_for_every_step() {
        let report = sample();
        let expected = "\
summary: parallel, 18.8 s; step logs in artifacts/check/x
segment  lane     step    status        start  seconds
1        lint     fmt     passed          0.0      0.4
2        debug    test    cancelled      15.7      3.0
2        formal   formal  failed         15.7      3.0
2        debug    docs    not run           -        -
2        package  (no steps)
2        formal   (no steps)
";
        assert_eq!(summary(&report, "step logs in artifacts/check/x"), expected);
        assert_eq!(
            ending(&report),
            Err("`cargo test` exited with exit status: 101\n\
                 check failed at step formal\n"
                .to_string())
        );
        let mut passed = report.clone();
        passed.outcomes.truncate(1);
        assert_eq!(ending(&passed), Ok("check passed\n".to_string()));
        let mut stopped = report.clone();
        stopped.signal = Some(libc::SIGTERM);
        assert_eq!(
            ending(&stopped),
            Ok("check interrupted by SIGTERM\n".to_string())
        );
        // A sequential run of other steps: the column of the names widens,
        // and that of the statuses holds a tool failure.
        let mut other = passed;
        other.mode = Mode::Sequential;
        other.outcomes[0].step = "a-much-longer-step";
        let mut formal = ran("formal", Lane::Formal, Status::Passed, 1.0, 2.0);
        formal.status = Status::ToolFailure("no docker".to_string());
        other.outcomes.push(formal);
        other.layout.clear();
        let text = summary(&other, "no step logs: cannot create x");
        assert_eq!(
            text.lines().collect::<Vec<_>>(),
            [
                "summary: sequential, 18.8 s; no step logs: cannot create x",
                "segment  lane     step                status        start  seconds",
                "1        lint     a-much-longer-step  passed          0.0      0.4",
                "2        formal   formal              tool failure    1.0      2.0",
            ]
        );
        assert_eq!(
            ending(&other),
            Err("no docker\ncheck failed at step formal\n".to_string())
        );
    }

    #[test]
    fn an_interrupted_run_exits_with_128_plus_the_signal() {
        let report = sample();
        assert_eq!(report.verdict(), Verdict::Failed);
        assert_eq!(exit_code(report.verdict(), true), 1);
        let mut passed = report.clone();
        passed.outcomes.truncate(1);
        assert_eq!(passed.verdict(), Verdict::Passed);
        assert_eq!(exit_code(passed.verdict(), true), 0);
        assert_eq!(exit_code(passed.verdict(), false), 1);
        // The interruption takes precedence over a failed step, a passed
        // run and a receipt that could not be written.
        for (signal, code) in [
            (libc::SIGTERM, 143),
            (libc::SIGINT, 130),
            (libc::SIGHUP, 129),
        ] {
            for mut stopped in [report.clone(), passed.clone()] {
                stopped.signal = Some(signal);
                assert_eq!(stopped.verdict(), Verdict::Interrupted(signal));
                assert_eq!(exit_code(stopped.verdict(), true), code);
                assert_eq!(exit_code(stopped.verdict(), false), code);
            }
        }
        assert_eq!(signal_name(libc::SIGINT), "SIGINT");
        assert_eq!(signal_name(libc::SIGHUP), "SIGHUP");
    }

    #[test]
    fn a_term_signal_interrupts_the_check_with_143() {
        let sleepers = ["debug-sleeper", "formal-sleeper"];
        if let Some(root) = std::env::var_os(STOPPED) {
            // The check that the test stops: one sleeper in each of two
            // lanes, which write the numbers of their groups and wait.
            let root = PathBuf::from(root);
            let steps = [
                lanes::tests::sleeper(sleepers[0], Lane::Debug),
                lanes::tests::sleeper(sleepers[1], Lane::Formal),
            ];
            let options = Options {
                sequential: false,
                skip_formal: false,
                receipt: Some(root.join("receipt.json")),
                lanes: Lane::ALL.to_vec(),
            };
            std::process::exit(i32::from(run(&root, &options, &steps)));
        }
        let (_, tests) = module_path!()
            .split_once("::")
            .expect("a module path below the crate");
        let name = format!("{tests}::a_term_signal_interrupts_the_check_with_143");
        // Outside the repository, so that the receipt reads no Git state.
        let scratch = Scratch::temporary("check-term");
        let (stdout, stderr) = (scratch.0.join("stdout"), scratch.0.join("stderr"));
        let mut command = Command::new(std::env::current_exe().expect("the test executable"));
        command
            .args([name.as_str(), "--exact", "--test-threads=1", "--nocapture"])
            .env(STOPPED, &scratch.0)
            .stdin(Stdio::null())
            .stdout(File::create(&stdout).expect("create the output file"))
            .stderr(File::create(&stderr).expect("create the error file"));
        // Under `nohup`, the check would inherit SIGHUP ignored.
        with_hangup(&mut command, libc::SIG_DFL);
        let mut child = command.spawn().expect("start the test executable");
        let said = || {
            let read = |path: &Path| fs::read_to_string(path).unwrap_or_default();
            format!("{}{}", read(&stdout), read(&stderr))
        };
        // A bound for a check that hangs before both lanes run, not a bound
        // on how long a step takes.
        let deadline = Instant::now() + Duration::from_secs(120);
        let groups: Vec<i32> = loop {
            let read = |name: &str| fs::read_to_string(scratch.0.join(format!("{name}.pgid")));
            if let [Ok(first), Ok(second)] = sleepers.map(read) {
                let number = |text: String| text.trim().parse().expect("a process number");
                break vec![number(first), number(second)];
            }
            let ended = child.try_wait().expect("look at the check").is_some();
            assert!(!ended && Instant::now() < deadline, "{}", said());
            std::thread::sleep(Duration::from_millis(10));
        };
        // SAFETY: kill touches no memory of this process; the check is a
        // child of it that has not been collected.
        unsafe { libc::kill(child.id() as libc::pid_t, libc::SIGTERM) };
        let status = child.wait().expect("collect the check");
        // The check exits; the signal does not end it.
        assert_eq!(status.code(), Some(143), "{}", said());
        let output = fs::read_to_string(&stdout).expect("the output");
        for sleeper in sleepers {
            let row = output.lines().find(|line| {
                line.split_whitespace().nth(2) == Some(sleeper) && line.starts_with('2')
            });
            let row = row.unwrap_or_else(|| panic!("a summary row for {sleeper}: {output}"));
            assert_eq!(row.split_whitespace().nth(3), Some("cancelled"), "{row}");
        }
        assert!(output.contains("\nsummary: parallel, "), "{output}");
        assert!(
            output.contains("\ncheck interrupted by SIGTERM\n"),
            "{output}"
        );
        let text = fs::read_to_string(scratch.0.join("receipt.json")).expect("the receipt");
        let receipt: Value = serde_json::from_str(&text).expect("the receipt is JSON");
        assert_eq!(receipt["result"], "interrupted");
        assert_eq!(receipt["signal"], 15);
        assert_eq!(receipt["mode"], "parallel");
        let steps = receipt["steps"].as_array().expect("the steps");
        assert_eq!(steps.len(), 2);
        for step in steps {
            assert_eq!(step["status"], "cancelled", "{step}");
            assert_eq!(step["detail"], "SIGTERM", "{step}");
        }
        for group in groups {
            assert_eq!(probe(group), Some(libc::ESRCH));
        }
    }
}

/// The kalyx steps run for real on a temporary copy of the package: its
/// manifest with the lint configuration, its lock file, `clippy.toml`,
/// `rust-toolchain.toml` and the crate attributes of `src/lib.rs`, with a
/// minimal library and program.
#[cfg(test)]
mod package_tests {
    use std::fs;
    use std::path::PathBuf;
    use std::process::Command;
    use std::sync::atomic::{AtomicUsize, Ordering};

    use super::*;
    use crate::repo;

    /// The files copied unchanged from the repository root.
    const COPIED: [&str; 4] = [
        "Cargo.toml",
        "Cargo.lock",
        "clippy.toml",
        "rust-toolchain.toml",
    ];

    /// Library code that the rules allow: an `#[allow]` with its reason, and
    /// `unwrap`, `expect` and `panic!` in tests.
    const ALLOWED: &str = r#"
#[allow(dead_code, reason = "only the tests call it")]
fn half(value: u32) -> Option<u32> {
    value.checked_div(2)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn halves() {
        assert_eq!(half(4).unwrap(), 2);
        assert_eq!(half(6).expect("six halves"), 3);
        if half(8) != Some(4) {
            panic!("eight halves to four");
        }
    }
}
"#;

    /// A temporary copy of the package in the system temporary directory,
    /// removed when dropped. Each copy has a build directory of its own:
    /// copies share the package name and their files are written within
    /// moments of each other, so a shared build directory could take one
    /// copy's build for another's.
    struct Package {
        dir: PathBuf,
    }

    impl Package {
        fn new() -> Package {
            static NEXT: AtomicUsize = AtomicUsize::new(0);
            let root = repo::root();
            let dir = std::env::temp_dir().join(format!(
                "kalyx-xtask-package-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
            if dir.exists() {
                fs::remove_dir_all(&dir).unwrap();
            }
            fs::create_dir_all(dir.join("src")).unwrap();
            for name in COPIED {
                fs::copy(root.join(name), dir.join(name)).unwrap();
            }
            let lib = fs::read_to_string(root.join("src/lib.rs")).unwrap();
            let attributes: Vec<&str> =
                lib.lines().filter(|line| line.starts_with("#![")).collect();
            for required in [
                "#![forbid(unsafe_code)]",
                "#![deny(clippy::float_arithmetic)]",
            ] {
                assert!(
                    attributes.contains(&required),
                    "src/lib.rs lacks {required}"
                );
            }
            let package = Package { dir };
            package.write(
                "src/lib.rs",
                &format!(
                    "//! A minimal copy of the kalyx library.\n\n{}\n",
                    attributes.join("\n")
                ),
            );
            package.write(
                "src/main.rs",
                "//! A minimal copy of the kalyx program.\n\nfn main() {}\n",
            );
            package
        }

        fn write(&self, path: &str, text: &str) {
            fs::write(self.dir.join(path), text).unwrap();
        }

        fn append(&self, path: &str, text: &str) {
            let mut content = fs::read_to_string(self.dir.join(path)).unwrap();
            content.push_str(text);
            self.write(path, &content);
        }

        /// Runs the commands of the step `name` in the copy, as the check
        /// runs them in the repository root; whether every command passed,
        /// and the output.
        fn run(&self, name: &str) -> (bool, String) {
            let steps = steps(false);
            let step = steps.iter().find(|step| step.name == name).unwrap();
            let Action::Commands(commands) = &step.action else {
                panic!("{name} runs commands");
            };
            let mut text = String::new();
            for cmd in commands {
                let output = Command::new(&cmd.program)
                    .args(&cmd.args)
                    .current_dir(&self.dir)
                    .env("CARGO_TARGET_DIR", self.dir.join("target"))
                    .output()
                    .expect("cargo runs");
                text.push_str(&String::from_utf8_lossy(&output.stdout));
                text.push_str(&String::from_utf8_lossy(&output.stderr));
                if !output.status.success() {
                    return (false, text);
                }
            }
            (true, text)
        }

        fn passes(&self, name: &str) {
            let (passed, output) = self.run(name);
            assert!(passed, "{name} failed:\n{output}");
        }

        /// Asserts that the step `name` fails and that its output names
        /// each of `reasons`, with `-` read as `_`.
        fn fails(&self, name: &str, reasons: &[&str]) {
            let (passed, output) = self.run(name);
            assert!(!passed, "{name} passed:\n{output}");
            let normalized = output.replace('-', "_");
            for reason in reasons {
                assert!(
                    normalized.contains(reason),
                    "{name} failed without naming `{reason}`:\n{output}"
                );
            }
        }
    }

    impl Drop for Package {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.dir);
        }
    }

    #[test]
    fn the_package_with_allowed_code_passes_every_package_step() {
        let package = Package::new();
        package.append("src/lib.rs", ALLOWED);
        package.passes("kalyx-fmt");
        package.passes("kalyx-clippy");
        package.passes("kalyx-test");
    }

    #[test]
    fn unformatted_code_fails_the_package_format_step() {
        let package = Package::new();
        package.append("src/lib.rs", "\npub fn one( )->u8{1}\n");
        package.fails("kalyx-fmt", &["Diff in"]);
    }

    #[test]
    fn each_explicit_panic_in_library_code_fails_the_package_clippy_step() {
        let package = Package::new();
        package.append(
            "src/lib.rs",
            r#"
pub fn denied(value: Option<u8>, kind: u8) -> u8 {
    match kind {
        0 => value.unwrap(),
        1 => value.expect("a value"),
        2 => panic!("no value"),
        3 => unreachable!(),
        4 => todo!(),
        _ => unimplemented!(),
    }
}
"#,
        );
        package.fails(
            "kalyx-clippy",
            &[
                "clippy::unwrap_used",
                "clippy::expect_used",
                "clippy::panic",
                "clippy::unreachable",
                "clippy::todo",
                "clippy::unimplemented",
            ],
        );
    }

    #[test]
    fn an_allow_without_a_reason_fails_the_package_clippy_step() {
        let package = Package::new();
        package.append("src/lib.rs", "\n#[allow(dead_code)]\nfn unused() {}\n");
        package.fails("kalyx-clippy", &["clippy::allow_attributes_without_reason"]);
    }

    #[test]
    fn a_failing_test_fails_the_package_test_step() {
        let package = Package::new();
        package.append(
            "src/lib.rs",
            r#"
#[cfg(test)]
mod tests {
    #[test]
    fn fails() {
        assert_eq!(2_u8.pow(2), 5, "a failing test");
    }
}
"#,
        );
        package.passes("kalyx-clippy");
        package.fails("kalyx-test", &["tests::fails"]);
    }

    #[test]
    fn unsafe_code_fails_in_the_library_and_in_the_program() {
        let package = Package::new();
        package.append(
            "src/lib.rs",
            "\npub fn read(value: &u8) -> u8 {\n    unsafe { *std::ptr::from_ref(value) }\n}\n",
        );
        package.fails("kalyx-clippy", &["unsafe_code"]);
        let package = Package::new();
        package.write(
            "src/main.rs",
            "fn main() {\n    let value = 1_u8;\n    let _copy = unsafe { *std::ptr::from_ref(&value) };\n}\n",
        );
        package.fails("kalyx-clippy", &["unsafe_code"]);
    }

    #[test]
    fn float_arithmetic_fails_in_the_library_and_in_the_program() {
        let package = Package::new();
        package.append(
            "src/lib.rs",
            "\npub fn double(value: f64) -> f64 {\n    value * 2.0\n}\n",
        );
        package.fails("kalyx-clippy", &["clippy::float_arithmetic"]);
        let package = Package::new();
        package.write(
            "src/main.rs",
            "fn main() {\n    let value: f64 = 1.5;\n    let _sum = value + 1.0;\n}\n",
        );
        package.fails("kalyx-clippy", &["clippy::float_arithmetic"]);
    }

    #[test]
    fn a_libm_function_fails_the_package_clippy_step_whatever_the_path() {
        let package = Package::new();
        package.append(
            "src/lib.rs",
            r#"
type Float = f64;

pub fn through_an_alias(value: Float) -> Float {
    Float::sin(value)
}

pub fn through_a_method(value: f32) -> f32 {
    value.cbrt()
}

pub fn through_a_trait<T: Copy>(value: T, apply: fn(T) -> T) -> T {
    apply(value)
}

pub fn through_a_function_value(value: f64) -> f64 {
    through_a_trait(value, f64::exp)
}
"#,
        );
        package.fails(
            "kalyx-clippy",
            &[
                "clippy::disallowed_methods",
                "disallowed method `f64::sin`",
                "disallowed method `f32::cbrt`",
                "disallowed method `f64::exp`",
            ],
        );
    }

    #[test]
    fn clippy_disallows_every_libm_function_of_the_floats_and_their_traits() {
        let config = fs::read_to_string(repo::root().join("clippy.toml")).unwrap();
        let mut expected = 0usize;
        for owner in [
            "f32",
            "f64",
            "num_traits::float::Float",
            "num_traits::real::Real",
        ] {
            for name in crate::scan::LIBM {
                expected += 1;
                assert!(
                    config.contains(&format!("path = \"{owner}::{name}\"")),
                    "clippy.toml does not disallow {owner}::{name}"
                );
            }
        }
        for name in crate::scan::DISALLOWED_F64_METHODS
            .iter()
            .copied()
            .chain(["mul_add"])
        {
            expected += 1;
            assert!(
                config.contains(&format!("path = \"f64::{name}\"")),
                "clippy.toml does not disallow f64::{name}"
            );
        }
        assert_eq!(expected, 115);
        let actual = config
            .lines()
            .filter(|line| line.trim_start().starts_with("{ path = \""))
            .count();
        assert_eq!(actual, 115);
    }

    #[test]
    fn disallowed_f64_methods_and_mul_add_outside_primitive_fma_fail_clippy() {
        let package = Package::new();
        package.append(
            "src/lib.rs",
            r#"
pub fn bad_methods(a: f64, b: f64, c: f64) -> (f64, f64, f64, f64) {
    (a.floor(), a.min(b), a.powi(3), a.mul_add(b, c))
}
"#,
        );
        package.fails(
            "kalyx-clippy",
            &[
                "clippy::disallowed_methods",
                "disallowed method `f64::floor`",
                "disallowed method `f64::min`",
                "disallowed method `f64::powi`",
                "disallowed method `f64::mul_add`",
            ],
        );
    }

    #[test]
    fn primitive_module_shape_passes_clippy_and_guard() {
        let package = Package::new();
        fs::create_dir_all(package.dir.join("src/binary64")).unwrap();
        package.append("src/lib.rs", "\npub mod binary64;\n");
        package.write("src/binary64.rs", "pub mod primitive;\n");
        let primitive = r#"#![allow(
    clippy::float_arithmetic,
    reason = "the binary64 primitive module is the only code that computes with f64"
)]

pub fn add(a: f64, b: f64) -> f64 {
    a + b
}

pub fn sqrt(a: f64) -> f64 {
    a.sqrt()
}

#[allow(
    clippy::disallowed_methods,
    reason = "the only permitted call to f64::mul_add"
)]
pub fn fma(a: f64, b: f64, c: f64) -> f64 {
    a.mul_add(b, c)
}
"#;
        package.write("src/binary64/primitive.rs", primitive);
        package.passes("kalyx-clippy");
        let std_list = ["f64::mul_add".to_string(), "f64::sqrt".to_string()];
        let allowed = |path: &str| crate::guard::std_allows(&std_list, path);
        let scanned = crate::scan::scan("src/binary64/primitive.rs", primitive, &allowed)
            .expect("primitive parses");
        assert_eq!(scanned.findings, Vec::new());
    }
}
