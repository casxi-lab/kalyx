//! The mutants of a target, as "Mutants" in `docs/formal-verification.md`
//! describes: the registered ones, which a run builds after their target is
//! verified and judges by where the errors of each build fall; and the
//! source mutants that `cargo xtask formal mutants` generates with a set of
//! operators, judged the same way, with the list of those that survive.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::iter::successors;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Condvar, Mutex, MutexGuard, PoisonError, mpsc};
use std::time::Duration;

use proc_macro2::{LineColumn, Span};
use serde::{Deserialize, Serialize};
use syn::visit::{self, Visit};
use syn::{BinOp, Expr, Lit, UnOp};
use walkdir::WalkDir;

use super::Layout;
use super::lean::{self, Ranges};
use super::outcome::{self, Class, Site, Status};
use super::process::Ran;
use super::receipt::{self, Receipt};
use super::registry::{self, Mutant, Target};
use super::run::{self, Gate, Request, RunDir};
use super::toolchain::{environment::Tool, sha256};
use super::{externals, extract, inventory, merge, paths, qualify, storage};
use crate::repo::Tree;

/// The budget of a run of `cargo xtask formal mutants`, in place of that of
/// the gate and its targets.
pub const RUN_BUDGET: Duration = Duration::from_secs(14_400);

/// The operators of the source mutants, by the names that `--operator`
/// takes.
pub const OPERATORS: &str =
    "ordering equality arithmetic bitwise logical negation literal condition method";

/// What each operator replaces, `<operator> <text> <replacement>`, where
/// `_` is no text.
const CHANGES: &str = "ordering < <=,ordering <= <,ordering > >=,ordering >= >,\
    equality == !=,equality != ==,arithmetic + -,arithmetic - +,arithmetic * +,\
    arithmetic / *,arithmetic % /,arithmetic += -=,arithmetic -= +=,arithmetic *= +=,\
    arithmetic /= *=,arithmetic %= /=,bitwise & |,bitwise | &,bitwise ^ |,bitwise << >>,\
    bitwise >> <<,bitwise &= |=,bitwise |= &=,bitwise ^= |=,bitwise <<= >>=,bitwise >>= <<=,\
    logical && ||,logical || &&,negation ! _,method checked_add checked_sub,\
    method checked_sub checked_add,method wrapping_add wrapping_sub,\
    method wrapping_sub wrapping_add,method saturating_add saturating_sub,\
    method saturating_sub saturating_add,method min max,method max min";

/// The schema of a list of survivors.
pub const SCHEMA: u32 = 3;

/// The variable that names the directory below which a run of `formal
/// mutants` finds the qualification receipt of its run, by default the runs
/// directory of the checkout.
pub const QUALIFICATION: &str = "KALYX_FORMAL_QUALIFICATION";

/// What separates a target's unit from the name of a registered mutant in
/// the unit of the mutant.
const MUTANT: &str = "/mutant/";

/// The file of the list of survivors that a run of `formal mutants` writes
/// in its work directory, before the receipt is written.
pub const DRAFT: &str = "mutants.json";

/// The build directory of a Lake project, below the project.
const BUILD: &str = ".lake/build";

/// The build of a target that the stage of each of its mutants starts from.
const SEED: &str = "the build that seeded the mutants";

/// The unit of the registered mutant `mutant` of the target `target`.
pub fn unit(target: &str, mutant: &str) -> String {
    format!("{}{MUTANT}{mutant}", run::target_unit(target))
}

/// The unit of the source mutants of `target` in a run of `formal mutants`.
pub fn generated_unit(target: &str) -> String {
    format!("mutants/{target}")
}

/// The unit whose budget the commands of `unit` share: that of its target
/// for a registered mutant, and its own otherwise.
pub fn owner(unit: &str) -> &str {
    unit.split_once(MUTANT).map_or(unit, |(target, _)| target)
}

/// What a run of `formal mutants` generates: the source mutants of
/// `operators`, and with `part`, `(i, k)`, only the `i`-th of `k` intervals
/// of those of its one operator, in the order in which they are generated.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Source {
    pub operators: Vec<String>,
    pub part: Option<(usize, usize)>,
}

/// What the receipt of a run of `formal mutants` holds of it: the
/// qualification receipt of its CI run that it read, its part, `<i>/<k>`,
/// and its untranslated mutants, none in a receipt written before they were.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Record {
    pub qualification: Option<Qualified>,
    pub part: Option<String>,
    #[serde(default)]
    pub untranslated: Vec<Untranslated>,
}

/// A source mutant whose extraction is not complete, whose generated files
/// cannot be installed or whose generated definitions do not build: its
/// point, operator and edit, in a list of survivors the SHA-256 of the
/// receipt of its run, and the reason, which starts with `extraction` or
/// `generated build`.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Untranslated {
    pub point: String,
    pub operator: String,
    pub find: String,
    pub replace: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub receipt_sha256: Option<String>,
    pub reason: String,
}

/// The untranslated mutants that a run of `generated` source mutants
/// allows: one in twenty, at least one.
pub fn allowed(generated: usize) -> usize {
    (generated / 20).max(1)
}

/// A qualification receipt that a run of `formal mutants` read: its
/// SHA-256, the ID of its CI run, its commit, tree and image, its status and
/// whether it is complete.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Qualified {
    pub sha256: String,
    pub run_id: Option<String>,
    pub commit: Option<String>,
    pub tree: Option<String>,
    pub image: Option<String>,
    pub status: Status,
    pub complete: bool,
}

impl Qualified {
    /// The qualification receipt `receipt` of the SHA-256 `sha256` as a run of
    /// `formal mutants` records it.
    pub fn of(sha256: &str, receipt: &Receipt) -> Qualified {
        Qualified {
            sha256: sha256.to_string(),
            run_id: receipt.trigger.run_id.clone(),
            commit: receipt.commit.clone(),
            tree: receipt.tree.clone(),
            image: (receipt.image.as_ref()).and_then(|image| image.reference.clone()),
            status: receipt.status,
            complete: receipt.complete,
        }
    }
}

/// The mutants of `n` that the part `(i, k)`, if any, runs, by their indices
/// from 0: from `(i - 1) * n / k` up to `i * n / k`, rounded down.
pub fn interval(n: usize, part: Option<(usize, usize)>) -> std::ops::Range<usize> {
    part.map_or(0..n, |(i, k)| (i - 1) * n / k..i * n / k)
}

/// The units of the mutants of the selected formal target `target`: that
/// of its source mutants when the run generates them, and otherwise one for
/// each registered mutant, unless it registers more than it may.
pub fn units(target: &Target, generate: bool) -> Vec<String> {
    match generate {
        true => vec![generated_unit(&target.name)],
        false if target.mutants.len() > registry::MUTANTS => Vec::new(),
        false => Vec::from_iter(target.mutants.iter().map(|m| unit(&target.name, &m.name))),
    }
}

/// The path of the list of survivors of `target` in `layout`.
pub fn list_path(layout: &Layout, target: &str) -> String {
    format!("{}/{target}.json", layout.mutants)
}

/// Fills in the seconds of each target of `receipt` that has a unit, those
/// during which a command of its unit or of its mutants ran, the length of
/// the union of their intervals, and those of the commands of each mutant.
pub fn seconds(receipt: &mut Receipt) {
    let mut by_unit: BTreeMap<&str, f64> = BTreeMap::new();
    for command in &receipt.commands {
        *by_unit
            .entry(command.unit.as_deref().unwrap_or(""))
            .or_default() += command.seconds;
    }
    let round = |sum: f64| receipt::seconds(Duration::from_secs_f64(sum));
    for target in receipt.proof_targets.values_mut() {
        let Some(own) = target.unit.as_deref() else {
            continue;
        };
        let mine = (receipt.commands.iter()).filter(|c| c.unit.as_deref().map(owner) == Some(own));
        target.seconds = round(run::covered(
            mine.map(|c| (c.started, c.started + c.seconds)),
        ));
        let mutants = by_unit.iter().filter_map(|(unit, seconds)| {
            let name = unit.strip_prefix(own)?.strip_prefix(MUTANT)?;
            Some((name.to_string(), round(*seconds)))
        });
        target.mutants = mutants.collect();
    }
}

/// How the build of a mutant ended: the declarations that failed, and the
/// positions of errors outside every declaration, or what else may explain
/// the failure.
#[derive(Debug, PartialEq)]
pub enum Verdict {
    /// The build failed in the proof modules alone, in a named theorem.
    Rejected {
        failed: BTreeSet<String>,
        outside: Vec<String>,
    },
    /// The build passed, or failed in the proof modules alone but in no named
    /// theorem.
    Accepted {
        failed: BTreeSet<String>,
        outside: Vec<String>,
    },
    /// Something besides errors in the proof modules may explain the failure.
    Inconclusive(Vec<String>),
    /// The build failed in the generated modules of the target alone, for
    /// the reason.
    Untranslated(String),
    /// Lake or a Lean process it ran was killed or ran out of time, so the
    /// build tells nothing about the mutant.
    Killed(String),
}

/// Classifies the build of a mutant, given the proof modules with their
/// declaration ranges in the target's build, the theorems of which one
/// must fail and the prefix of the generated modules of the target, such
/// as `KalyxGen.Fdt`. An error counts against the top-level declaration
/// whose range contains its position; an error outside every range counts
/// against none and is listed by its position.
pub fn verdict(
    build: &Ran,
    modules: &[String],
    ranges: &Ranges,
    fails: &[String],
    generated: &str,
) -> Verdict {
    if let Some(reason) = outcome::killed(build) {
        return Verdict::Killed(reason);
    }
    let (mut failed, mut outside) = (BTreeSet::new(), Vec::new());
    let status = build.code().unwrap_or_default();
    if status == 0 {
        return Verdict::Accepted { failed, outside };
    }
    let errors = match lean::confined_errors(status, &build.output, modules) {
        Ok(errors) => errors,
        Err(problems) => {
            return match lean::generated_errors(status, &build.output, generated) {
                Some(reason) => Verdict::Untranslated(reason),
                None => Verdict::Inconclusive(problems),
            };
        }
    };
    for (module, line, column) in errors {
        match ranges.at(module, line, column) {
            Some(declared) => failed.extend(declared.names.keys().cloned()),
            None => {
                let position = position(module, line, column);
                if !outside.contains(&position) {
                    outside.push(position);
                }
            }
        }
    }
    if fails.iter().any(|name| failed.contains(name)) {
        Verdict::Rejected { failed, outside }
    } else {
        Verdict::Accepted { failed, outside }
    }
}

/// The problem with a mutant when a theorem of `fails`, of which one must
/// fail, is not a top-level theorem of the target's proof modules, against
/// which no error could count.
pub fn unknown_failures(fails: &[String], ranges: &Ranges) -> Option<String> {
    let unknown = Vec::from_iter(fails.iter().filter(|name| !ranges.theorem(name)));
    let unknown = Vec::from_iter(unknown.into_iter().map(String::as_str)).join(", ");
    (!unknown.is_empty()).then(|| format!("not a theorem of the target's proof modules: {unknown}"))
}

/// A position in a proof module, as Lean prints it in a message.
fn position(module: &str, line: usize, column: usize) -> String {
    format!("{}:{line}:{column}", lean::module_file(module))
}

/// Classifies a failed build of the proofs of a target, `build`: a proof
/// failure, the problem, when Lean reports an error or a warning, which
/// fails the build as well, in one of its proof `modules`, wherever in the
/// file, and otherwise a tool failure, the error, as when Lake or a Lean
/// process it ran was killed.
pub fn build_failure(modules: &[String], build: &Ran) -> Result<String, String> {
    if let Some(reason) = outcome::killed(build) {
        return Err(reason);
    }
    let found = lean::proof_messages(&build.output, modules);
    let messages = messages(&build.output);
    if found.is_empty() {
        return Err(format!("generated or model code did not build: {messages}"));
    }
    let at = found
        .into_iter()
        .map(|(module, line, column)| position(module, line, column));
    Ok(format!(
        "the proofs failed at {}: {messages}",
        Vec::from_iter(at).join(", ")
    ))
}

/// The errors and the warnings that Lean and Lake printed in `output`, as
/// one line: a Lake build fails on a warning as well.
fn messages(output: &str) -> String {
    let lines = output.lines().map(str::trim);
    let kept = lines.filter(|line| lean::reports_error(line) || line.starts_with("warning:"));
    kept.collect::<Vec<_>>().join(" | ")
}

/// Builds the proofs of `modules` in the stage project `project`, with the
/// hand-written Lean of the export and the root module that imports them,
/// with warnings as errors, as a command of `unit`.
pub fn prove(
    gate: &Gate,
    unit: &str,
    project: &Path,
    modules: &[String],
) -> Result<(Option<Ran>, outcome::Verdict), String> {
    let layout = *gate.layout();
    for file in gate.handwritten.clone() {
        lean::copy_into(&gate.source().join(layout.project), project, &file)?;
    }
    let root = lean::root_source(&BTreeSet::from_iter(modules.iter().cloned()));
    let path = project.join(lean::module_file(layout.namespace));
    fs::write(&path, root).map_err(at(&path))?;
    let args = lean::build_args(&[format!("+{}", layout.namespace)], true);
    let build = qualify::lake(Site::TargetBuild, &args, project);
    let (ran, verdict, _) = gate.run(unit, &build, |_| Ok(()));
    Ok((ran, verdict))
}

/// The text of an error of a file operation on `path`.
fn at(path: &Path) -> impl Fn(std::io::Error) -> String + '_ {
    move |error| format!("{}: {error}", path.display())
}

/// A mutant: an edit of a file of the package of its target, and the build
/// of the target that its stage starts from, if there is one.
struct Mutation<'a> {
    file: &'a str,
    find: &'a str,
    replace: &'a str,
    seed: Option<&'a Path>,
}

/// What a mutant tells.
enum Judged {
    /// The proofs reject it.
    Rejected,
    /// It survives: it was built and judged accepted, for the reason.
    Survived(String),
    /// Cargo does not build it.
    Unbuildable,
    /// It was not translated, for the reason.
    Untranslated(String),
    /// It tells nothing, for the reason, with the status of its unit.
    Failed(Status, String),
}

/// A mutant that its preparation made ready: the stage project where its
/// proofs are to build, or what it told before its build.
enum Ready {
    Stage(PathBuf),
    Told(Judged),
}

/// Copies the package of `target` from the export into `work`, with the
/// Cargo configuration of the export, edits it, and, when `check`, checks
/// that Cargo builds it; then extracts it, installs what the tools generated
/// in a stage and copies the build of the target there, so that Lake builds
/// again only the modules whose sources or imports differ, all as commands
/// of `unit`. A pattern that does not occur once is a rejection; an
/// extraction that is not complete, unless one of its commands failed as a
/// tool or met the budget, and generated files that cannot be installed
/// leave the mutant untranslated.
///
/// The check is the `cargo build` that Charon runs itself: `cargo check`
/// passes code that the compiler refuses only when it generates code, such
/// as a constant index past the end of an array, and Charon then fails.
fn prepare(
    gate: &Gate,
    target: &Target,
    unit: &str,
    mutation: &Mutation,
    work: &Path,
    check: bool,
) -> Result<Ready, String> {
    let (layout, source) = (*gate.layout(), gate.source());
    let (from, root) = (source.join(layout.kernel), work.join("source"));
    let package = root.join(layout.kernel);
    let rejected = |why: String| Ok(Ready::Told(Judged::Failed(Status::Rejected, why)));
    let original = from.join(mutation.file);
    let text = fs::read_to_string(&original).map_err(at(&original))?;
    if text.matches(mutation.find).count() != 1 {
        return rejected(format!(
            "the pattern must occur exactly once in {}",
            mutation.file
        ));
    }
    copy_tree("the package", &from, &package)?;
    if source.join(paths::CARGO_CONFIG).is_file() {
        let config = root.join(paths::CARGO_CONFIG);
        fs::create_dir_all(root.join(".cargo")).map_err(at(&root))?;
        fs::copy(source.join(paths::CARGO_CONFIG), &config).map_err(at(&config))?;
    }
    let path = package.join(mutation.file);
    fs::write(&path, text.replacen(mutation.find, mutation.replace, 1)).map_err(at(&path))?;
    if check {
        let (target_dir, args) = (
            work.join("check"),
            ["build", "--lib", "--locked", "--quiet"],
        );
        let mut args = Vec::from_iter(
            args.iter()
                .chain(&["--target", layout.triple])
                .map(|a| a.to_string()),
        );
        if let Some(vendor_dir) = gate.vendor() {
            let host_linker = gate.host_linker();
            args.extend(super::vendor::cargo_config_args(
                vendor_dir,
                host_linker.as_deref(),
            )?);
        }
        let tool = Tool::Charon {
            target_dir: &target_dir,
        };
        let (program, cwd, stdin) = ("cargo", &package, None);
        let request = Request {
            site: Site::CargoCheck,
            tool,
            program,
            args: &args,
            cwd,
            stdin,
        };
        let (_, verdict, _) = gate.run(unit, &request, |_| Ok(()));
        let _ = fs::remove_dir_all(&target_dir);
        let failed =
            |why: Option<String>| Judged::Failed(Status::ToolFailure, why.unwrap_or_default());
        match verdict.class {
            Class::Passed => {}
            Class::ProofFailure => return Ok(Ready::Told(Judged::Unbuildable)),
            _ => return Ok(Ready::Told(failed(verdict.reason))),
        }
    }
    let opaque = Vec::from_iter(target.opaque.iter().map(|opaque| opaque.pattern.clone()));
    let request = extract::Request {
        unit,
        module: target.module.as_deref().unwrap_or_default(),
        package: &package,
        start_from: &target.start_from,
        opaque: &opaque,
        work: &work.join("extract"),
        triple: Some(layout.triple),
        vendor: gate.vendor(),
    };
    let extraction = extract::extract(gate, &request)?;
    let untranslated = |why: String| Ok(Ready::Told(Judged::Untranslated(why)));
    if !extraction.complete {
        let why = extraction.diagnostics.join("; ");
        // Such a command forces the conclusion of the unit.
        let dirs = [package, work.join("extract")];
        let forced = (gate.records().commands.iter()).any(|c| {
            let forces = matches!(c.class, Class::ToolFailure | Class::Budget)
                || (c.class == Class::NotRun && c.limit_seconds <= 0.0);
            c.unit.as_deref() == Some(unit) && forces && dirs.iter().any(|d| d.ends_with(&c.cwd))
        });
        return match forced {
            true => rejected(format!("inconclusive, its extraction failed: {why}")),
            false => untranslated(format!("extraction: not complete: {why}")),
        };
    }
    let stage = work.join("stage");
    if let Err(why) = externals::stage(gate, target, &extraction, &stage)? {
        return untranslated(format!(
            "extraction: generated files cannot be installed: {why}"
        ));
    }
    let project = stage.join(Path::new(layout.project).file_name().unwrap_or_default());
    if let Some(seed) = mutation.seed {
        copy_tree(SEED, seed, &project.join(BUILD))?;
    }
    Ok(Ready::Stage(project))
}

/// Builds the proofs of a mutant that `ready` made ready, of which one of
/// the theorems `fails` must fail, as a command of `unit`, and judges the
/// build with `ranges`.
fn judge(
    gate: &Gate,
    target: &Target,
    unit: &str,
    fails: &[String],
    ranges: &Ranges,
    ready: Ready,
) -> Result<Judged, String> {
    let project = match ready {
        Ready::Stage(project) => project,
        Ready::Told(judged) => return Ok(judged),
    };
    let (ran, verdict) = prove(gate, unit, &project, &target.proof_modules)?;
    let modules = &target.proof_modules;
    let module = target.module.as_deref().unwrap_or_default();
    let generated = format!("{}.{module}", gate.layout().generated);
    let judged = ran.map(|ran| self::verdict(&ran, modules, ranges, fails, &generated));
    Ok(
        match judged.unwrap_or_else(|| Verdict::Killed(verdict.reason.unwrap_or_default())) {
            Verdict::Rejected { .. } => Judged::Rejected,
            Verdict::Untranslated(why) => Judged::Untranslated(why),
            Verdict::Accepted { outside, .. } => {
                let mut why = format!("the mutant was not rejected by {}", fails.join(", "));
                if !outside.is_empty() {
                    why += &format!(
                        "; errors outside every declaration at {}",
                        outside.join(", ")
                    );
                }
                Judged::Survived(why)
            }
            Verdict::Inconclusive(problems) => {
                let mut shown = Vec::from_iter(problems.iter().take(3).map(String::as_str));
                shown.extend((problems.len() > 3).then_some("…"));
                let shown = shown.join("; ");
                let why =
                    format!("inconclusive, the build did not fail in the proofs alone: {shown}");
                Judged::Failed(Status::Rejected, why)
            }
            Verdict::Killed(why) => {
                Judged::Failed(Status::ToolFailure, format!("inconclusive, {why}"))
            }
        },
    )
}

/// Copies the files below `from`, which `what` names, to the same paths
/// below `to`.
fn copy_tree(what: &str, from: &Path, to: &Path) -> Result<(), String> {
    for entry in WalkDir::new(from) {
        let entry = entry.map_err(|error| format!("cannot copy {what}: {error}"))?;
        let path = to.join(entry.path().strip_prefix(from).unwrap_or(entry.path()));
        let copied = match entry.file_type().is_dir() {
            true => fs::create_dir_all(&path),
            false => fs::copy(entry.path(), &path).map(|_| ()),
        };
        copied.map_err(at(&path))?;
    }
    Ok(())
}

/// Runs the mutants of the selected formal target `target` after its unit:
/// with `project`, the stage project where its proofs built and passed the
/// audit, its registered mutants, or the source mutants of `source` when
/// the run generates them; without it, concludes their units as not run.
/// The declaration ranges of that build, printed as a command of the
/// target's unit, attribute the errors of every mutant's build; when they
/// make no table, every mutant is inconclusive, and the tool failure of the
/// target is returned. Each mutant starts from that build, which is listed
/// before the first and after the last: a change is the tool failure of the
/// target. The work directory of a registered mutant is removed once it is
/// concluded, unless the run keeps its work directory.
pub fn after(
    gate: &mut Gate,
    target: &Target,
    project: Option<&Path>,
    source: Option<&Source>,
) -> Result<Option<String>, String> {
    let units = units(target, source.is_some());
    let conclude = |gate: &mut Gate, status, why: &str| {
        let why = Some(why.to_string());
        units
            .iter()
            .for_each(|unit| _ = gate.conclude(unit, (status, why.clone())));
    };
    let Some(project) = project else {
        conclude(gate, Status::NotRun, "the target is not verified");
        return Ok(None);
    };
    let own = run::target_unit(&target.name);
    let ranges = match lean::declaration_ranges(gate, &own, project, &target.proof_modules)? {
        Ok(ranges) => ranges,
        Err(problems) => {
            let why = "the declaration ranges of its proofs make no table: ".to_string();
            let why = why + &problems.join("; ");
            conclude(gate, Status::Rejected, &format!("inconclusive, {why}"));
            return Ok(Some(why));
        }
    };
    let seed = Some(project.join(BUILD)).filter(|seed| seed.is_dir());
    let listed = |before| lean::listing_of(SEED, &Vec::from_iter(seed.clone()), before);
    let before = listed(None)?;
    if let Some(source) = source {
        generated(gate, target, &ranges, source, seed.as_deref())?;
        return Ok(listed(Some(&before)).err());
    }
    let work = gate
        .work()
        .join("targets")
        .join(&target.name)
        .join("mutants");
    let (gate, unit) = (&*gate, |mutant: &Mutant| unit(&target.name, &mutant.name));
    workers(
        &target.mutants,
        |mutant| match unknown_failures(&mutant.fails, &ranges) {
            Some(problem) => Ok(Ready::Told(Judged::Failed(Status::Rejected, problem))),
            None => {
                let (file, find, replace) = (&mutant.file, &mutant.find, &mutant.replace);
                let mutation = Mutation {
                    file,
                    find,
                    replace,
                    seed: seed.as_deref(),
                };
                let work = work.join(&mutant.name);
                run::in_work(&work, || {
                    prepare(gate, target, &unit(mutant), &mutation, &work, false)
                })
            }
        },
        |mutant, ready| {
            let (unit, work) = (unit(mutant), work.join(&mutant.name));
            let judged = || judge(gate, target, &unit, &mutant.fails, &ranges, ready?);
            let conclusion = match run::in_work(&work, judged)? {
                Judged::Rejected => (Status::Verified, None),
                Judged::Survived(why) => (Status::Rejected, Some(why)),
                Judged::Unbuildable => (Status::Rejected, Some("it does not build".into())),
                Judged::Untranslated(why) => {
                    (Status::Rejected, Some(format!("untranslated, {why}")))
                }
                Judged::Failed(status, why) => (status, Some(why)),
            };
            gate.conclude(&unit, conclusion);
            // Nothing reads the stage of a mutant, with its copy of the build
            // of the target, once the mutant is concluded.
            match gate.keep {
                true => Ok(()),
                false => storage::remove(&[work]),
            }
        },
    )?;
    Ok(listed(Some(&before)).err())
}

/// The two parts of the work on a mutant: its preparation, which extracts
/// it, and its build.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Work {
    Preparation,
    Build,
}

impl Work {
    /// The most that the work under way of both workers may count together:
    /// two preparations, or one beside two builds. The extraction of a large
    /// target holds several times the memory of its build near its end, so
    /// no build runs beside two of them.
    const LIMIT: usize = 4;

    /// What the work counts.
    fn count(self) -> usize {
        match self {
            Work::Preparation => 2,
            Work::Build => 1,
        }
    }
}

/// What a worker has under way, and whether a mutant that it prepared waits
/// for its build.
#[derive(Debug, Clone, Copy, Default)]
struct Worker {
    prepares: bool,
    prepared: bool,
    builds: bool,
}

/// The work that the workers of a target have under way.
struct Underway {
    workers: Mutex<Vec<Worker>>,
    changed: Condvar,
}

/// Work under way, until it is dropped.
struct Started<'a> {
    underway: &'a Underway,
    worker: usize,
    work: Work,
}

impl Underway {
    fn new(workers: usize) -> Underway {
        Underway {
            workers: Mutex::new(vec![Worker::default(); workers]),
            changed: Condvar::new(),
        }
    }

    fn lock(&self) -> MutexGuard<'_, Vec<Worker>> {
        self.workers.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// Starts `work` of the worker `worker` once [`may_start`] allows it,
    /// or gives nothing once `stopped` holds, which [`Underway::wake`] must
    /// follow.
    fn start(&self, worker: usize, work: Work, stopped: impl Fn() -> bool) -> Option<Started<'_>> {
        let mut workers = self.lock();
        while !stopped() {
            if may_start(&workers, work) {
                match work {
                    Work::Preparation => workers[worker].prepares = true,
                    Work::Build => {
                        workers[worker].prepared = false;
                        workers[worker].builds = true;
                        // A preparation may have waited for this build alone.
                        self.changed.notify_all();
                    }
                }
                return Some(Started {
                    underway: self,
                    worker,
                    work,
                });
            }
            workers = (self.changed.wait(workers)).unwrap_or_else(PoisonError::into_inner);
        }
        None
    }

    /// Makes the work that waits look again whether it may start.
    fn wake(&self) {
        // With the lock, no thread is between its look and its wait.
        let _workers = self.lock();
        self.changed.notify_all();
    }
}

impl Drop for Started<'_> {
    fn drop(&mut self) {
        let mut workers = self.underway.lock();
        let worker = &mut workers[self.worker];
        match self.work {
            Work::Preparation => (worker.prepares, worker.prepared) = (false, true),
            Work::Build => worker.builds = false,
        }
        self.underway.changed.notify_all();
    }
}

/// Whether `work` may start beside what `workers` have under way: together
/// they count at most [`Work::LIMIT`], and no preparation starts while a
/// prepared mutant could be built, that is, while its worker builds none.
/// Builds go first because a preparation that took their place would leave
/// processors idle.
fn may_start(workers: &[Worker], work: Work) -> bool {
    let count = |worker: &Worker| {
        usize::from(worker.prepares) * Work::Preparation.count()
            + usize::from(worker.builds) * Work::Build.count()
    };
    let due = |worker: &Worker| worker.prepared && !worker.builds;
    workers.iter().map(count).sum::<usize>() + work.count() <= Work::LIMIT
        && (work == Work::Build || !workers.iter().any(due))
}

/// Runs `finish` on each of `items` with what `prepare` gave for it on
/// [`merge::WORKERS`] workers, of which the `w`-th takes every
/// `WORKERS`-th item from the `w`-th on, in order, through [`pipeline`],
/// each `prepare` as a [`Work::Preparation`] and each `finish` as a
/// [`Work::Build`], which wait until they [`may_start`]. A worker that stops
/// at an error or panics stops the others before their next item, even while
/// its own next item is prepared; once all have ended, the first error, in
/// the order of the workers, is returned.
fn workers<T: Sync, P: Send>(
    items: &[T],
    prepare: impl Fn(&T) -> Result<P, String> + Sync,
    finish: impl Fn(&T, Result<P, String>) -> Result<(), String> + Sync,
) -> Result<(), String> {
    let failed = AtomicBool::new(false);
    workers_of(merge::WORKERS, &failed, items, &prepare, &finish)
}

/// [`workers`] with `count` workers, which stop once `failed` holds and set
/// it when one of them stops at an error.
fn workers_of<T: Sync, P: Send>(
    count: usize,
    failed: &AtomicBool,
    items: &[T],
    prepare: &(impl Fn(&T) -> Result<P, String> + Sync),
    finish: &(impl Fn(&T, Result<P, String>) -> Result<(), String> + Sync),
) -> Result<(), String> {
    let stopped = || failed.load(Ordering::SeqCst);
    let underway = &Underway::new(count);
    let ended = std::thread::scope(|scope| {
        let workers = Vec::from_iter((0..count).map(|first| {
            let part = Vec::from_iter(items.iter().skip(first).step_by(count));
            scope.spawn(move || {
                // Nothing is prepared, and what was is not finished, once a
                // worker has stopped.
                let prepare = |item: &&T| {
                    let started = underway.start(first, Work::Preparation, stopped);
                    started.map(|_started| prepare(item)).transpose()
                };
                let finish = |item: &&T, prepared: Result<Option<P>, String>| {
                    let started = underway.start(first, Work::Build, stopped);
                    let Some((_started, prepared)) = started.zip(prepared.transpose()) else {
                        return Ok(());
                    };
                    let ended = run::caught(|| finish(item, prepared)).and_then(|ended| ended);
                    // Before the drop of `_started`, which wakes those that wait.
                    failed.fetch_or(ended.is_err(), Ordering::SeqCst);
                    ended
                };
                let ended = run::caught(|| pipeline(&part, stopped, prepare, finish));
                let ended = ended.and_then(|ended| ended);
                failed.fetch_or(ended.is_err(), Ordering::SeqCst);
                // Preparations wait for the build of a mutant whose own
                // preparation panicked, which never comes: this wakes them.
                underway.wake();
                ended
            })
        }));
        let ended = workers.into_iter().map(|worker| worker.join());
        Vec::from_iter(ended.map(|ended| ended.unwrap_or(Err("a worker panicked".into()))))
    });
    ended.into_iter().collect()
}

/// Runs `run` on each of `items` in order, with what `prepare` gave for
/// it, and stops at the first error, which it returns. A thread of its own
/// prepares the next item while `run` works on the one before it: the
/// preparations are made in order, one at a time and at most one item
/// ahead, and a finished one waits until `run` takes it. `run` must stop at
/// a preparation that is an error, after which nothing more is prepared;
/// nor is anything prepared once `run` has stopped at an error of its own.
/// A preparation then under way finishes and is dropped, and the error is
/// returned once the preparing thread has ended. A `run` that goes on after
/// a preparation that is an error ends with an error once no preparation
/// follows. Once `stopped` holds, no item is prepared or run any more, and
/// the run ends without an error.
fn pipeline<T: Sync, P: Send>(
    items: &[T],
    stopped: impl Fn() -> bool + Sync,
    prepare: impl Fn(&T) -> Result<P, String> + Sync,
    mut run: impl FnMut(&T, Result<P, String>) -> Result<(), String>,
) -> Result<(), String> {
    std::thread::scope(|scope| {
        // A channel without a buffer hands each preparation over only when
        // `run` asks for it; the next one starts after that.
        let (sender, receiver) = mpsc::sync_channel(0);
        let (prepare, stopped) = (&prepare, &stopped);
        scope.spawn(move || {
            for item in items.iter().take_while(|_| !stopped()) {
                let prepared = prepare(item);
                let stops = prepared.is_err();
                if sender.send(prepared).is_err() || stops {
                    break;
                }
            }
        });
        // The receiver is dropped when this closure returns, which ends a
        // preparing thread that waits to hand over a preparation.
        for item in items.iter().take_while(|_| !stopped()) {
            // The preparing thread ends without handing anything over once
            // `stopped` holds, which never stops holding, or when it
            // panicked, which the scope then passes on; else `run` went on
            // after a preparation that was an error.
            let Ok(prepared) = receiver.recv() else {
                if stopped() {
                    break;
                }
                return Err("no mutant was prepared after a failed preparation".to_string());
            };
            run(item, prepared)?;
        }
        Ok(())
    })
}

/// A source mutant: the point of its edit, `<file>:<line>:<column>` with
/// the file of the repository, its operator, the edit, the inventory key of
/// the function that it edits, and, in a list of survivors, the SHA-256 of
/// the receipt of the run of the list that it survived, and the class and
/// the reason that a reviewer gives it.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Survivor {
    pub point: String,
    pub operator: String,
    pub find: String,
    pub replace: String,
    pub function: String,
    pub receipt_sha256: String,
    pub class: Option<Category>,
    pub reason: Option<String>,
}

/// Why a survivor survives: a lemma that the proofs lack, no theorem about
/// the function that it edits, or a mutant with the meaning of the source.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Category {
    MissingLemma,
    NoTheorem,
    Equivalent,
}

/// The list of survivors of a target, `<mutants>/<target>.json`, with the
/// commit and the operators of its runs, the inventory keys of the functions
/// whose bodies they searched, the runs, their counts added up, their survivors
/// and their untranslated mutants. A list written before the functions were
/// recorded has none of them.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct List {
    pub schema: u32,
    pub target: String,
    pub commit: String,
    pub operators: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub functions: Option<BTreeSet<String>>,
    pub runs: Vec<Run>,
    pub generated: usize,
    pub killed: usize,
    pub unbuildable: usize,
    pub not_unique: usize,
    pub survivors: Vec<Survivor>,
    pub untranslated: Vec<Untranslated>,
}

/// A run of `formal mutants` in a list of survivors: its run directory, the
/// ID of its CI run, if any, its operators and part, `<i>/<k>`, the number
/// of mutants that it generated, and the SHA-256 of its receipt and of the
/// qualification receipt that it read.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Run {
    pub run: String,
    pub run_id: Option<String>,
    pub operators: Vec<String>,
    pub part: Option<String>,
    pub generated: usize,
    pub receipt_sha256: String,
    pub qualification_sha256: Option<String>,
}

/// The points of the body of a function: the start and the end of the
/// text to replace, the operator and the replacement.
#[derive(Default)]
struct Points(Vec<(LineColumn, LineColumn, &'static str, String)>);

impl Points {
    /// The points of the token `text` at `span`, one for each change.
    fn token(&mut self, span: Span, text: &str) {
        let (start, mut end) = (span.start(), span.start());
        end.column += text.chars().count();
        for change in CHANGES
            .split(',')
            .map(|c| Vec::from_iter(c.split_whitespace()))
        {
            if let [operator, from, to] = change[..]
                && from == text
            {
                self.0.push((
                    start,
                    end,
                    operator,
                    [to, ""][usize::from(to == "_")].to_string(),
                ));
            }
        }
    }

    /// The points of the condition from `start` to `end`: `true` and `false`.
    fn condition(&mut self, start: LineColumn, end: LineColumn) {
        for to in [" true ", " false "] {
            self.0.push((start, end, "condition", to.to_string()));
        }
    }
}

/// The span of the first token of a binary operator, and its text.
fn binary(op: &BinOp) -> Option<(Span, &'static str)> {
    macro_rules! table {
        ($($variant:ident $text:literal)*) => {
            match op { $(BinOp::$variant(t) => Some((t.spans[0], $text)),)* _ => None }
        };
    }
    table!(Add "+" Sub "-" Mul "*" Div "/" Rem "%" And "&&" Or "||" BitXor "^" BitAnd "&"
        BitOr "|" Shl "<<" Shr ">>" Eq "==" Lt "<" Le "<=" Ne "!=" Ge ">=" Gt ">"
        AddAssign "+=" SubAssign "-=" MulAssign "*=" DivAssign "/=" RemAssign "%="
        BitXorAssign "^=" BitAndAssign "&=" BitOrAssign "|=" ShlAssign "<<=" ShrAssign ">>=")
}

/// The points of a function body: operators, integer literals, the
/// conditions of `if` and of the guards of `match` arms, and integer methods,
/// but not in patterns, types, attributes, macro calls, nested items, array
/// lengths or generic arguments. The conditions of `while` stay, since a loop
/// may then not end.
impl<'ast> Visit<'ast> for Points {
    fn visit_expr_binary(&mut self, node: &'ast syn::ExprBinary) {
        if let Some((span, text)) = binary(&node.op) {
            self.token(span, text);
        }
        visit::visit_expr_binary(self, node);
    }
    fn visit_expr_unary(&mut self, node: &'ast syn::ExprUnary) {
        if let UnOp::Not(not) = &node.op {
            self.token(not.spans[0], "!");
        }
        visit::visit_expr_unary(self, node);
    }
    fn visit_expr_lit(&mut self, node: &'ast syn::ExprLit) {
        let Lit::Int(lit) = &node.lit else {
            return;
        };
        let (Ok(value), text) = (lit.base10_parse::<u128>(), lit.to_string()) else {
            return;
        };
        let next = match value {
            0 => 1,
            1 => 0,
            n => n.saturating_add(1),
        };
        let digits = match text.get(..2) {
            Some("0x") => format!("{next:#x}"),
            Some("0o") => format!("{next:#o}"),
            Some("0b") => format!("{next:#b}"),
            _ => next.to_string(),
        };
        let (start, mut end) = (lit.span().start(), lit.span().start());
        end.column += text.chars().count();
        self.0.push((start, end, "literal", digits + lit.suffix()));
    }
    fn visit_expr_if(&mut self, node: &'ast syn::ExprIf) {
        if !matches!(*node.cond, Expr::Let(_)) {
            let end = node.then_branch.brace_token.span.open().start();
            self.condition(node.if_token.span.end(), end);
        }
        visit::visit_expr_if(self, node);
    }
    fn visit_expr_method_call(&mut self, node: &'ast syn::ExprMethodCall) {
        self.token(node.method.span(), &node.method.to_string());
        visit::visit_expr_method_call(self, node);
    }
    fn visit_expr_repeat(&mut self, node: &'ast syn::ExprRepeat) {
        self.visit_expr(&node.expr);
    }
    fn visit_arm(&mut self, node: &'ast syn::Arm) {
        // syn reads the guard of an arm as the outermost part of its pattern.
        if let syn::Pat::Guard(pat) = &node.pat {
            if !matches!(*pat.guard, Expr::Let(_)) {
                let end = node.fat_arrow_token.spans[0].start();
                self.condition(pat.if_token.span.end(), end);
            }
            self.visit_expr(&pat.guard);
        }
        self.visit_expr(&node.body);
    }
    fn visit_pat(&mut self, _: &'ast syn::Pat) {}
    fn visit_type(&mut self, _: &'ast syn::Type) {}
    fn visit_attribute(&mut self, _: &'ast syn::Attribute) {}
    fn visit_macro(&mut self, _: &'ast syn::Macro) {}
    fn visit_item(&mut self, _: &'ast syn::Item) {}
    fn visit_generic_argument(&mut self, _: &'ast syn::GenericArgument) {}
}

/// The functions of a file outside test code, with their bodies, by the
/// part of their inventory key after `#`.
#[derive(Default)]
struct Bodies<'ast> {
    inline: Vec<String>,
    owner: Option<String>,
    found: Vec<(String, &'ast syn::Block)>,
}

impl<'ast> Bodies<'ast> {
    fn function(&mut self, attrs: &[syn::Attribute], ident: &syn::Ident, body: &'ast syn::Block) {
        if !inventory::is_test(attrs) {
            let prefix = self
                .inline
                .iter()
                .chain(&self.owner)
                .map(|part| part.clone() + "::");
            self.found
                .push((prefix.collect::<String>() + &ident.to_string(), body));
        }
    }
}

impl<'ast> Visit<'ast> for Bodies<'ast> {
    fn visit_item(&mut self, item: &'ast syn::Item) {
        let attrs = match item {
            syn::Item::Fn(item) => return self.function(&item.attrs, &item.sig.ident, &item.block),
            syn::Item::Mod(item) => &item.attrs,
            syn::Item::Impl(item) => &item.attrs,
            syn::Item::Trait(item) => &item.attrs,
            _ => return,
        };
        if !inventory::is_test(attrs) {
            visit::visit_item(self, item);
        }
    }
    fn visit_item_mod(&mut self, item: &'ast syn::ItemMod) {
        self.inline.push(item.ident.to_string());
        visit::visit_item_mod(self, item);
        self.inline.pop();
    }
    fn visit_item_impl(&mut self, item: &'ast syn::ItemImpl) {
        let outer = std::mem::replace(&mut self.owner, inventory::owner(&item.self_ty));
        visit::visit_item_impl(self, item);
        self.owner = outer;
    }
    fn visit_item_trait(&mut self, item: &'ast syn::ItemTrait) {
        let outer = self.owner.replace(item.ident.to_string());
        visit::visit_item_trait(self, item);
        self.owner = outer;
    }
    fn visit_impl_item_fn(&mut self, item: &'ast syn::ImplItemFn) {
        self.function(&item.attrs, &item.sig.ident, &item.block);
    }
    fn visit_trait_item_fn(&mut self, item: &'ast syn::TraitItemFn) {
        if let Some(body) = &item.default {
            self.function(&item.attrs, &item.sig.ident, body);
        }
    }
}

/// The byte offset of `at` in `text`, whose lines start at `starts`.
fn offset(text: &str, starts: &[usize], at: LineColumn) -> Option<usize> {
    let line = &text[*starts.get(at.line.checked_sub(1)?)?..];
    let columns = line.char_indices().map(|(at, _)| at).chain([line.len()]);
    Some(text.len() - line.len() + columns.into_iter().nth(at.column)?)
}

/// The most lines that the text of a point takes beyond its own.
const LINES: usize = 8;

/// The text of `text` that holds the bytes from `start` to `end` and occurs
/// once, by its start and end: the shortest within their lines that does not
/// cut a word, or else those lines with the fewest more, at most [`LINES`],
/// rather below than above.
fn unique(text: &str, start: usize, end: usize) -> Option<(usize, usize)> {
    let first = text[..start].rfind('\n').map_or(0, |at| at + 1);
    let last = text[end..].find('\n').map_or(text.len(), |at| end + at);
    let word = |c: char| c.is_alphanumeric() || c == '_';
    let cuts = |at: usize| {
        let (before, after) = (text[..at].chars().next_back(), text[at..].chars().next());
        !(before.is_some_and(word) && after.is_some_and(word))
    };
    let once = |window: &str| text.find(window) == text.rfind(window);
    for length in (end - start)..=(last - first) {
        for from in first.max(end.saturating_sub(length))..=start.min(last - length) {
            let (to, ok) = (
                from + length,
                text.is_char_boundary(from) && text.is_char_boundary(from + length),
            );
            if ok && cuts(from) && cuts(to) && once(&text[from..to]) {
                return Some((from, to));
            }
        }
    }
    // The starts of the first line and of those above it, and the ends of the
    // last line and of those below it.
    let starts = successors(Some(first), |at| {
        Some(text[..at.checked_sub(1)?].rfind('\n').map_or(0, |n| n + 1))
    });
    let ends = successors(Some(last), |at| {
        let next = text.get(at + 1..)?;
        Some(next.find('\n').map_or(text.len(), |n| at + 1 + n))
    });
    let (starts, ends) = (
        Vec::from_iter(starts.take(LINES + 1)),
        Vec::from_iter(ends.take(LINES + 1)),
    );
    let windows = (1..=LINES).flat_map(|more| (0..=more).map(move |up| (up, more - up)));
    let mut windows = windows.filter_map(|(up, down)| Some((*starts.get(up)?, *ends.get(down)?)));
    windows.find(|(from, to)| once(&text[*from..*to]))
}

/// The source mutants of the functions of `proves` of `target` with
/// `operators` in the files that `read` gives by their paths, by the path of
/// their file and then by the line and column of their point, the number of
/// points without a text that occurs once in their file, and the inventory
/// keys of the functions whose bodies it found. No theorem of the target is
/// about a function of `unclosed`, so a survivor in one tells nothing.
pub fn generate(
    read: &dyn Fn(&str) -> Option<String>,
    target: &Target,
    operators: &[String],
) -> Result<(Vec<Survivor>, usize, BTreeSet<String>), String> {
    let mut files: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    for key in &target.proves {
        let (file, name) = key
            .split_once('#')
            .ok_or(format!("{key}: not an inventory key"))?;
        files.entry(file).or_default().insert(name);
    }
    let (mut mutants, mut not_unique, mut seen) = (Vec::new(), 0, BTreeSet::new());
    let mut functions = BTreeSet::new();
    for (file, names) in files {
        let text = read(file).ok_or(format!("{file} cannot be read"))?;
        let text = text.as_str();
        let parsed = syn::parse_file(text).map_err(|error| format!("{file}: {error}"))?;
        let mut bodies = Bodies::default();
        bodies.visit_file(&parsed);
        let starts = Vec::from_iter(
            [0].into_iter()
                .chain(text.match_indices('\n').map(|(at, _)| at + 1)),
        );
        for (name, body) in bodies
            .found
            .iter()
            .filter(|(name, _)| names.contains(name.as_str()))
        {
            let function = format!("{file}#{name}");
            functions.insert(function.clone());
            let mut points = Points::default();
            points.visit_block(body);
            points.0.sort_by_key(|(start, ..)| *start);
            for (start, end, operator, to) in points.0 {
                let bytes = offset(text, &starts, start).zip(offset(text, &starts, end));
                let Some((from, until)) =
                    bytes.filter(|_| operators.iter().any(|op| op == operator))
                else {
                    continue;
                };
                let Some((left, right)) = unique(text, from, until) else {
                    not_unique += 1;
                    continue;
                };
                let (find, replace) = (
                    &text[left..right],
                    [&text[left..from], &to, &text[until..right]].concat(),
                );
                if seen.insert((file, find.to_string(), replace.clone())) {
                    mutants.push(Survivor {
                        point: format!("{file}:{}:{}", start.line, start.column + 1),
                        operator: operator.to_string(),
                        find: find.to_string(),
                        replace,
                        function: function.clone(),
                        receipt_sha256: String::new(),
                        class: None,
                        reason: None,
                    });
                }
            }
        }
    }
    Ok((mutants, not_unique, functions))
}

/// Generates the source mutants of `target` that `mutants` selects from the
/// export and runs each in a stage of its own, which starts from the build
/// of the target, `seed`, with the theorems of all its obligations to
/// fail, as commands of its unit; concludes the unit, and
/// writes the draft of its list of survivors when every mutant was decided:
/// killed, survived, not built, or untranslated while the run has no more
/// untranslated mutants than it [`allowed`]. The receipt records those.
/// A theorem of the obligations outside the top-level theorems of the
/// proofs rejects the unit before any mutant runs. The points without a
/// text that occurs once count in the first part alone.
fn generated(
    gate: &mut Gate,
    target: &Target,
    ranges: &Ranges,
    mutants: &Source,
    seed: Option<&Path>,
) -> Result<(), String> {
    let (layout, unit) = (*gate.layout(), generated_unit(&target.name));
    let fails = Vec::from_iter(target.obligations.iter().flat_map(|o| o.theorems.clone()));
    if let Some(problem) = unknown_failures(&fails, ranges) {
        gate.conclude(&unit, (Status::Rejected, Some(problem)));
        return Ok(());
    }
    let source = gate.source();
    let read = |file: &str| fs::read_to_string(source.join(file)).ok();
    let (points, not_unique, functions) = generate(&read, target, &mutants.operators)?;
    let range = interval(points.len(), mutants.part);
    let not_unique = not_unique * usize::from(mutants.part.is_none_or(|(i, _)| i == 1));
    let points = (points.into_iter().enumerate()).skip(range.start);
    let points = Vec::from_iter(points.take(range.len()));
    let (operators, generated) = (mutants.operators.clone(), points.len());
    let (target_name, schema) = (target.name.clone(), SCHEMA);
    let mut list = List {
        schema,
        target: target_name,
        operators,
        functions: Some(functions),
        generated,
        not_unique,
        ..List::default()
    };
    let (mut failed, work) = (Vec::new(), gate.work().join("mutants").join(&target.name));
    let (shared, judged) = (&*gate, Mutex::new(BTreeMap::new()));
    workers(
        &points,
        |(index, point)| {
            let file = point.point.split(':').next().unwrap_or_default();
            let file = file
                .strip_prefix(&format!("{}/", layout.kernel))
                .unwrap_or(file);
            let (find, replace) = (&point.find, &point.replace);
            let mutation = Mutation {
                file,
                find,
                replace,
                seed,
            };
            let work = work.join(index.to_string());
            run::in_work(&work, || {
                prepare(shared, target, &unit, &mutation, &work, true)
            })
        },
        |(index, _), ready| {
            let work = work.join(index.to_string());
            let told = run::in_work(&work, || {
                judge(shared, target, &unit, &fails, ranges, ready?)
            })?;
            let _ = fs::remove_dir_all(work);
            let mut judged = judged.lock().unwrap_or_else(PoisonError::into_inner);
            judged.insert(*index, told);
            Ok(())
        },
    )?;
    let mut judged = judged.into_inner().unwrap_or_else(PoisonError::into_inner);
    for (index, point) in points {
        let Some(told) = judged.remove(&index) else {
            failed.push(format!("{}: it was not judged", point.point));
            continue;
        };
        match told {
            Judged::Rejected => list.killed += 1,
            Judged::Survived(_) => list.survivors.push(point),
            Judged::Unbuildable => list.unbuildable += 1,
            Judged::Untranslated(reason) => list.untranslated.push(Untranslated {
                point: point.point,
                operator: point.operator,
                find: point.find,
                replace: point.replace,
                receipt_sha256: None,
                reason,
            }),
            Judged::Failed(_, why) => failed.push(format!("{}: {why}", point.point)),
        }
    }
    let (count, allows) = (list.untranslated.len(), allowed(generated));
    let each = (list.untranslated.iter()).map(|u| format!("{}: {}", u.point, u.reason));
    let each = Vec::from_iter(each).join("; ");
    let over = format!("{count} untranslated mutants, more than the {allows} that {generated}");
    let mut why =
        Vec::from_iter((count > allows).then(|| over + " generated mutants allow: " + &each));
    let count = failed.len();
    why.extend((count > 0).then(|| format!("{count} mutants tell nothing: {}", failed.join("; "))));
    let record = (gate.receipt.source_mutants).get_or_insert_with(Record::default);
    record.untranslated.clone_from(&list.untranslated);
    let status = [Status::Verified, Status::Rejected][usize::from(!why.is_empty())];
    let why = Some(why.join("; ")).filter(|why| !why.is_empty());
    if gate.conclude(&unit, (status, why)) == Status::Verified {
        let path = gate.work().join(DRAFT);
        fs::write(&path, serde_json::to_string_pretty(&list).expect("a list"))
            .map_err(at(&path))?;
    }
    Ok(())
}

/// After a run of `formal mutants` of `target` that ended with `code`,
/// writes its list of survivors from `draft`, the draft that the run `run`
/// read before it removed its work directory, with the commit and the run,
/// as `<mutants>/<target>.json` of `root`, and prints its counts; a run that
/// is not `SCOPED` or left no draft writes no list.
pub fn write_list(
    root: &Path,
    layout: &Layout,
    target: &str,
    draft: Option<&str>,
    run: &RunDir,
    receipt: &Receipt,
    code: ExitCode,
) -> ExitCode {
    let (true, Some(Ok(mut list)), Ok(bytes)) = (
        receipt.status == Status::Scoped,
        draft.map(serde_json::from_str::<List>),
        fs::read(run.receipt()),
    ) else {
        println!("formal mutants: no list of survivors");
        return ExitCode::FAILURE;
    };
    let record = receipt.source_mutants.clone().unwrap_or_default();
    let item = Run {
        run: receipt.run.clone(),
        run_id: receipt.trigger.run_id.clone(),
        operators: list.operators.clone(),
        part: record.part,
        generated: list.generated,
        receipt_sha256: sha256(&bytes),
        qualification_sha256: record.qualification.map(|read| read.sha256),
    };
    list.commit = receipt.commit.clone().unwrap_or_default();
    (list.survivors.iter_mut()).for_each(|s| s.receipt_sha256.clone_from(&item.receipt_sha256));
    let sha256 = Some(item.receipt_sha256.clone());
    (list.untranslated.iter_mut()).for_each(|u| u.receipt_sha256.clone_from(&sha256));
    list.runs = vec![item];
    let path = root.join(list_path(layout, target));
    let text = serde_json::to_string_pretty(&list).expect("a list") + "\n";
    if let Err(error) =
        fs::create_dir_all(root.join(layout.mutants)).and_then(|()| fs::write(&path, text))
    {
        eprintln!("cannot write {}: {error}", path.display());
        return ExitCode::FAILURE;
    }
    let (generated, killed, survived) = (list.generated, list.killed, list.survivors.len());
    let (unbuildable, not_unique, path) = (list.unbuildable, list.not_unique, path.display());
    let untranslated = list.untranslated.len();
    println!(
        "formal mutants: {generated} generated, {killed} killed, {survived} survived, {unbuildable} do not build, {untranslated} untranslated, {not_unique} points without a text that occurs once; {path}"
    );
    code
}

/// The problems of the lists of survivors in `tree` of `layout`, whose
/// registry has `targets`: a list that does not parse, of another schema,
/// of a target that the registry does not have or not at its path, the
/// problems of its runs, two runs of the same receipt, operators or a number
/// of mutants that are not those of its runs, a number of mutants that is
/// not the sum of those killed, survived, not built and untranslated, an
/// untranslated mutant without a reason that starts with `extraction` or
/// `generated build`, of no run of the list or of an operator that its run
/// did not take, a run with more untranslated mutants than it allows, a
/// survivor of no run of the list, without a class or a reason, and one in a
/// function of `unclosed` of another class than `no-theorem`; the inventory
/// keys of the functions of the survivors that no theorem covers; and what
/// [`untried`] tells of each list, which is no problem.
pub fn list_problems(
    tree: &Tree,
    layout: &Layout,
    targets: &[Target],
) -> (Vec<String>, BTreeSet<String>, Vec<String>) {
    let (mut problems, mut uncovered, mut left) = (Vec::new(), BTreeSet::new(), Vec::new());
    let below = |path: &&str| {
        path.strip_prefix(layout.mutants)
            .is_some_and(|r| r.starts_with('/'))
    };
    for (path, text) in tree.texts().filter(|(path, _)| below(path)) {
        let list = match serde_json::from_str::<List>(text) {
            Ok(list) if list.schema == SCHEMA => list,
            Ok(list) => {
                problems.push(format!(
                    "{path}: schema {} where {SCHEMA} is expected",
                    list.schema
                ));
                continue;
            }
            Err(error) => {
                problems.push(format!("{path}: not a list of survivors: {error}"));
                continue;
            }
        };
        let registered = targets.iter().find(|target| target.name == list.target);
        if registered.is_none() || path != list_path(layout, &list.target) {
            problems.push(format!("{path}: not the list of a registered target"));
        }
        left.extend(registered.and_then(|target| untried(&list, target)));
        let runs = inventory::runs_problems(&list).into_iter();
        problems.extend(runs.map(|problem| format!("{path}: {problem}")));
        let receipts = BTreeSet::from_iter(list.runs.iter().map(|run| &run.receipt_sha256));
        if receipts.len() != list.runs.len() {
            problems.push(format!("{path}: two of its runs have the same receipt"));
        }
        let ran = BTreeSet::from_iter(list.runs.iter().flat_map(|run| &run.operators));
        if ran != BTreeSet::from_iter(&list.operators) {
            problems.push(format!("{path}: its operators are not those of its runs"));
        }
        let sum: usize = list.runs.iter().map(|run| run.generated).sum();
        if list.generated != sum {
            let generated = list.generated;
            problems.push(format!("{path}: {generated} generated, its runs {sum}"));
        }
        let (survived, untranslated) = (list.survivors.len(), list.untranslated.len());
        let decided = list.killed + survived + list.unbuildable + untranslated;
        if list.generated != decided {
            let generated = list.generated;
            problems.push(format!(
                "{path}: {generated} generated, {decided} killed, survived, not built or untranslated"
            ));
        }
        for mutant in &list.untranslated {
            let (point, reason) = (&mutant.point, &mutant.reason);
            let of = |run: &&Run| mutant.receipt_sha256.as_ref() == Some(&run.receipt_sha256);
            if !["extraction", "generated build"]
                .iter()
                .any(|r| reason.starts_with(r))
            {
                problems.push(format!(
                    "{path}: the untranslated mutant at {point} has no reason that starts with extraction or generated build"
                ));
            }
            match list.runs.iter().find(of) {
                None => problems.push(format!(
                    "{path}: the untranslated mutant at {point} is of no run of the list"
                )),
                Some(run) if !run.operators.contains(&mutant.operator) => problems.push(format!(
                    "{path}: the untranslated mutant at {point} is of an operator that its run did not take"
                )),
                Some(_) => {}
            }
        }
        for run in &list.runs {
            let of = |m: &&Untranslated| m.receipt_sha256.as_ref() == Some(&run.receipt_sha256);
            let count = list.untranslated.iter().filter(of).count();
            let (allows, generated, name) = (allowed(run.generated), run.generated, &run.run);
            if count > allows {
                problems.push(format!(
                    "{path}: the run {name} has {count} untranslated mutants, more than the {allows} that {generated} generated mutants allow"
                ));
            }
        }
        for survivor in &list.survivors {
            let point = &survivor.point;
            if !receipts.contains(&survivor.receipt_sha256) {
                problems.push(format!(
                    "{path}: the survivor at {point} is of no run of the list"
                ));
            }
            let blank = survivor
                .reason
                .as_deref()
                .is_none_or(|reason| reason.trim().is_empty());
            let unclosed = registered.is_some_and(|t| t.unclosed.contains(&survivor.function));
            match survivor.class {
                None => problems.push(format!("{path}: the survivor at {point} has no class")),
                Some(_) if blank => {
                    problems.push(format!("{path}: the survivor at {point} has no reason"))
                }
                Some(Category::NoTheorem) => _ = uncovered.insert(survivor.function.clone()),
                Some(_) if unclosed => problems.push(format!(
                    "{path}: the survivor at {point} is in an unclosed function, not no-theorem"
                )),
                Some(_) => {}
            }
        }
    }
    (problems, uncovered, left)
}

/// The functions of `proves` of `target` that its `list` did not try, or that
/// the list does not record them, as one written before they were recorded.
fn untried(list: &List, target: &Target) -> Option<String> {
    let name = &target.name;
    let Some(tried) = &list.functions else {
        return Some(format!(
            "the list of {name} does not record which functions it tried"
        ));
    };
    let keys = target.proves.iter().filter(|key| !tried.contains(*key));
    let keys = Vec::from_iter(keys.map(String::as_str)).join(", ");
    let left = format!("functions of proves that the list of {name} did not try: {keys}");
    (!keys.is_empty()).then_some(left)
}

/// The command line of `cargo xtask formal mutants`, with the text `about`.
pub fn cli(about: &'static str) -> clap::Command {
    let target = clap::Arg::new("target").value_name("TARGET").required(true);
    let operator = clap::Arg::new("operator")
        .long("operator")
        .value_name("NAME");
    let parser = clap::builder::PossibleValuesParser::new(OPERATORS.split(' '));
    let operator = operator
        .action(clap::ArgAction::Append)
        .value_parser(parser);
    let operator = operator.help("Generate the mutants of this operator only; may be repeated");
    let part = clap::Arg::new("part").long("part").value_name("I/K");
    let part = part.requires("operator").value_parser(part_of);
    let part = part.help(
        "Run only the I-th of K intervals of the mutants of the one operator, 1 <= I <= K <= 4",
    );
    let calibration = clap::arg!(--calibration "Run in the layout of the calibration target");
    clap::Command::new("mutants")
        .about(about)
        .args([target, operator, part, calibration])
}

/// The part `<i>/<k>` of `--part`, with `1 <= i <= k <= 4`.
pub fn part_of(text: &str) -> Result<(usize, usize), String> {
    let (i, k) = text.split_once('/').unwrap_or_default();
    match (i.parse::<usize>(), k.parse::<usize>()) {
        (Ok(i), Ok(k)) if 1 <= i && i <= k && k <= registry::PARTS.0 => Ok((i, k)),
        _ => Err(format!(
            "{text} is not <i>/<k> with 1 <= i <= k <= {}",
            registry::PARTS.0
        )),
    }
}

/// What `cargo xtask formal mutants` was given: its operators, or all of
/// them, in the order of [`OPERATORS`], and its part, which takes one.
pub fn source(matches: &clap::ArgMatches) -> Result<Source, String> {
    let given = BTreeSet::from_iter(matches.get_many::<String>("operator").into_iter().flatten());
    let kept = OPERATORS
        .split(' ')
        .filter(|op| given.is_empty() || given.contains(&op.to_string()));
    let (operators, part) = (
        Vec::from_iter(kept.map(str::to_string)),
        matches.get_one("part"),
    );
    match part.is_some() && operators.len() != 1 {
        true => Err("--part takes exactly one --operator".to_string()),
        false => Ok(Source {
            operators,
            part: part.copied(),
        }),
    }
}

#[cfg(test)]
mod tests {
    //! The logs and range tables are those of `fixtures/mutants/`, which the
    //! tests of `lean.rs` describe; the runs are those of the fixture of the
    //! targets of `run.rs`.

    use std::sync::atomic::AtomicUsize;
    use std::time::Duration;

    use super::*;
    use crate::formal::fixture::{self, Fixture};
    use crate::formal::process::{Ended, Limit, LimitBy};
    use crate::formal::run::tests::{
        Done, gate, gate_as, generating_run, plenty, register, source_run, target_run, translate_f,
        two_targets, with_targets,
    };

    const FAILED: &str = include_str!("fixtures/mutants/failed.txt");
    const MUTANT: &str = include_str!("fixtures/mutants/calibration-mutant.txt");
    const RANGES: &str = include_str!("fixtures/mutants/ranges.txt");
    const CALIBRATION_RANGES: &str = include_str!("fixtures/mutants/calibration-ranges.txt");
    const GENERATED: &str = include_str!("fixtures/mutants/generated-build.txt");

    /// The reason of a mutant of the target `t` whose build printed
    /// [`generated_log`].
    const UNTRANSLATED: &str = "generated build: KalyxGen/T/Funs.lean:1619:5: failed to synthesize";

    /// The log of [`GENERATED`], of a build that failed in `KalyxGen.Fdt.Funs`
    /// alone, in `KalyxGen.T.Funs`, the generated module of the target `t`.
    fn generated_log() -> String {
        let log = captured(GENERATED).replace("KalyxGen/Fdt", "KalyxGen/T");
        log.replace("KalyxGen.Fdt", "KalyxGen.T")
    }

    /// [`super::verdict`] of a target whose generated modules are those of
    /// the calibration.
    fn verdict(build: &Ran, modules: &[String], ranges: &Ranges, fails: &[String]) -> Verdict {
        super::verdict(build, modules, ranges, fails, "KalyxGen.Calibration")
    }

    /// A captured text without its first line, which names the command.
    fn captured(text: &str) -> &str {
        text.split_once('\n').expect("a header line").1
    }

    fn names(names: &[&str]) -> Vec<String> {
        names.iter().map(|name| name.to_string()).collect()
    }

    /// A build that ended as `ended` and printed `output`.
    fn lake(ended: Ended, output: &str) -> Ran {
        let limit = Limit {
            duration: Duration::from_secs(60),
            by: LimitBy::Cap,
        };
        let (name, group, output) = ("target-build".to_string(), None, output.to_string());
        let (seconds, stdout, stderr, survivors) = (Duration::ZERO, None, None, false);
        Ran {
            name,
            group,
            ended,
            limit,
            seconds,
            stdout,
            stderr,
            output,
            survivors,
        }
    }

    /// The table of the fixture module and that of the calibration proofs.
    fn tables() -> (Ranges, Ranges) {
        let fixture = captured(RANGES).replace("kalyx-ranges-missing Kalyx.Proofs.Missing\n", "");
        let fixture = Ranges::parse(&fixture, &names(&["Kalyx.Proofs.Fixture"]));
        let calibration = Ranges::parse(
            captured(CALIBRATION_RANGES),
            &names(&["Kalyx.Proofs.Calibration"]),
        );
        (fixture.expect("a table"), calibration.expect("a table"))
    }

    #[test]
    fn a_mutant_is_rejected_only_by_errors_in_the_proofs() {
        let (fixture, calibration) = tables();
        let theorem = |name: &str| format!("Kalyx.Proofs.Calibration.{name}");
        let modules = names(&["Kalyx.Proofs.Calibration"]);
        let mutant = lake(Ended::Exited(1), captured(MUTANT));
        let failed = BTreeSet::from([theorem("alloc_spec")]);
        let rejected = Verdict::Rejected {
            failed: failed.clone(),
            outside: vec![],
        };
        assert_eq!(
            verdict(&mutant, &modules, &calibration, &[theorem("alloc_spec")]),
            rejected
        );
        let accepted = Verdict::Accepted {
            failed,
            outside: vec![],
        };
        assert_eq!(
            verdict(&mutant, &modules, &calibration, &[theorem("charge_spec")]),
            accepted
        );
        let passed = lake(
            Ended::Exited(0),
            "Build completed successfully (1806 jobs).\n",
        );
        let empty = Verdict::Accepted {
            failed: BTreeSet::new(),
            outside: vec![],
        };
        assert_eq!(
            verdict(&passed, &modules, &calibration, &[theorem("alloc_spec")]),
            empty
        );
        // The private theorem `hidden` of the fixture is a named theorem; the
        // errors in a definition, a `where` function and the attribute of
        // another theorem count against those, and those outside every
        // declaration are listed.
        let fixture_modules = names(&["Kalyx.Proofs.Fixture"]);
        let build = lake(Ended::Exited(1), captured(FAILED));
        let of = |name: &str| format!("Kalyx.Proofs.Fixture.{name}");
        let failed = BTreeSet::from_iter(["documented", "double", "hidden", "withHelper"].map(of));
        let outside = vec![
            "Kalyx/Proofs/Fixture.lean:45:0".to_string(),
            "Kalyx/Proofs/Fixture.lean:48:26".into(),
        ];
        let rejected = Verdict::Rejected {
            failed: failed.clone(),
            outside: outside.clone(),
        };
        assert_eq!(
            verdict(&build, &fixture_modules, &fixture, &[of("hidden")]),
            rejected
        );
        assert_eq!(
            verdict(&build, &fixture_modules, &fixture, &[of("plain")]),
            Verdict::Accepted { failed, outside }
        );
        // A log that does not keep its rules tells nothing.
        let other = lake(Ended::Exited(2), captured(MUTANT));
        let found = verdict(&other, &modules, &calibration, &[theorem("alloc_spec")]);
        assert_eq!(
            found,
            Verdict::Inconclusive(vec!["Lake ended with status 2".to_string()])
        );
    }

    #[test]
    fn a_killed_build_of_a_mutant_tells_nothing_about_it() {
        let (_, calibration) = tables();
        let modules = names(&["Kalyx.Proofs.Calibration"]);
        let fails = names(&["Kalyx.Proofs.Calibration.alloc_spec"]);
        for ended in [Ended::Signaled(9), Ended::TimedOut, Ended::Exited(137)] {
            let build = lake(ended, captured(MUTANT));
            let found = verdict(&build, &modules, &calibration, &fails);
            assert!(matches!(found, Verdict::Killed(_)), "{found:?}");
        }
        let killed = captured(MUTANT).replace(
            "Some required",
            "error: Lean exited with code 137\nSome required",
        );
        let found = verdict(
            &lake(Ended::Exited(1), &killed),
            &modules,
            &calibration,
            &fails,
        );
        assert!(matches!(found, Verdict::Killed(_)), "{found:?}");
    }

    #[test]
    fn a_build_that_failed_in_the_generated_modules_alone_is_untranslated() {
        // The log as CI kept it, which has no job of a proof module: Lake
        // builds none that imports a module that failed.
        let (_, ranges) = tables();
        let (modules, fails) = (names(&["Kalyx.Proofs.Fdt"]), names(&["Kalyx.Proofs.Fdt.a"]));
        let build = lake(Ended::Exited(1), captured(GENERATED));
        let judged = |generated| super::verdict(&build, &modules, &ranges, &fails, generated);
        let reason = "generated build: KalyxGen/Fdt/Funs.lean:1619:5: failed to synthesize";
        assert_eq!(judged("KalyxGen.Fdt"), Verdict::Untranslated(reason.into()));
        // The generated modules of another target are not those of this one.
        assert!(matches!(judged("KalyxGen.Fd"), Verdict::Inconclusive(_)));
    }

    /// [`generated_log`] with `line` before its failure summary.
    fn generated_log_with(line: &str) -> String {
        let summary = "Some required targets";
        generated_log().replace(summary, &format!("{line}\n{summary}"))
    }

    /// [`super::verdict`] of a mutant of the target `t` whose build ended as
    /// `ended` and printed [`generated_log_with`] `line`.
    fn generated_with(ended: Ended, line: &str) -> Verdict {
        let (_, ranges) = tables();
        let (modules, fails) = (
            names(&["Kalyx.Proofs.T"]),
            names(&["Kalyx.Proofs.T.f_spec"]),
        );
        let log = generated_log_with(line);
        super::verdict(&lake(ended, &log), &modules, &ranges, &fails, "KalyxGen.T")
    }

    #[test]
    fn a_generated_build_with_an_exit_code_or_process_output_stays_inconclusive() {
        for line in ["error: Lean exited with code 3", "info: stdout:"] {
            let found = generated_with(Ended::Exited(1), line);
            assert!(matches!(found, Verdict::Inconclusive(_)), "{found:?}");
        }
        // In a run, the unit of the source mutants is rejected and no list
        // is written.
        let fixture = literal_fixture(
            "generated-exited",
            &first("cat \"$lake/exited.log\"; exit 1"),
        );
        let log = generated_log_with("error: Lean exited with code 3");
        fixture.write("artifacts/lake/exited.log", &log);
        let done = literal_run(&fixture);
        let (status, reason) = fixture::status(&done, "mutants/t");
        let inconclusive = "inconclusive, the build did not fail in the proofs alone: ";
        assert_eq!(status, Status::Rejected);
        assert!(
            reason.is_some_and(|r| r.contains(inconclusive)),
            "{reason:?}"
        );
        assert!(written(&fixture, &done).is_none());
    }

    #[test]
    fn a_killed_generated_build_stays_a_tool_failure() {
        let killed = [
            (Ended::Signaled(9), ""),
            (Ended::Exited(1), "error: Lean exited with code 137"),
        ];
        for (ended, line) in killed {
            let found = generated_with(ended, line);
            assert!(matches!(found, Verdict::Killed(_)), "{found:?}");
        }
        let fixture = literal_fixture(
            "generated-killed",
            &first("cat \"$lake/killed.log\"; exit 1"),
        );
        let log = generated_log_with("error: Lean exited with code 137");
        fixture.write("artifacts/lake/killed.log", &log);
        let done = literal_run(&fixture);
        assert_eq!(fixture::status(&done, "mutants/t").0, Status::ToolFailure);
        assert_eq!(
            done.receipt.source_mutants.expect("a record").untranslated,
            []
        );
    }

    #[test]
    fn each_rule_of_a_build_that_failed_in_the_generated_modules_is_kept() {
        let g = |status, log: &str| lean::generated_errors(status, log, "KalyxGen.T");
        let (log, item) = (generated_log(), "- KalyxGen.T.Funs\n");
        assert_eq!(g(1, &log).as_deref(), Some(UNTRANSLATED));
        let job = |mark, module| format!("{mark} [1837/1861] Building {module} (1s)");
        let warned = generated_log_with(&job('⚠', "KalyxGen.T.Types"));
        let listed = warned.replace(item, &format!("{item}- KalyxGen.T.Types\n"));
        let summary = format!("Some required targets logged failures:\n{item}");
        // Lake's status, a message outside the generated files, a job of
        // another module, a failed job without an error, no summary, and a
        // summary that names a module that only warned.
        let broken = [
            (2, log.clone()),
            (1, generated_log_with("warning: Kalyx/Spec/T.lean:1:1: w")),
            (1, generated_log_with(&job('⚠', "Kalyx.Spec.T"))),
            (1, generated_log_with(&job('✖', "KalyxGen.T.Types"))),
            (1, log.replace(&summary, "")),
            (1, listed),
        ];
        for (rule, (status, log)) in [1, 4, 5, 6, 8, 9].into_iter().zip(broken) {
            assert_eq!(g(status, &log), None, "U{rule}");
        }
        let errors = "error: KalyxGen/T/Funs.lean:1:1: a\nerror: KalyxGen/T/Funs.lean:2:1: b";
        let shown =
            format!("{UNTRANSLATED}; KalyxGen/T/Funs.lean:1:1: a; KalyxGen/T/Funs.lean:2:1: b; …");
        let more = generated_log_with(&format!("{errors}\nerror: KalyxGen/T/Funs.lean:3:1: c"));
        assert_eq!(g(1, &more), Some(shown));
    }

    #[test]
    fn a_mutant_names_theorems_of_the_proofs() {
        let (fixture, _) = tables();
        let of = |name: &str| format!("Kalyx.Proofs.Fixture.{name}");
        assert_eq!(
            unknown_failures(&[of("plain"), of("hidden")], &fixture),
            None
        );
        let unknown = unknown_failures(&[of("plain"), of("double"), of("absent")], &fixture);
        let expected = "not a theorem of the target's proof modules: Kalyx.Proofs.Fixture.double, Kalyx.Proofs.Fixture.absent";
        assert_eq!(unknown.as_deref(), Some(expected));
    }

    #[test]
    fn a_failed_target_build_is_a_proof_failure_only_with_a_message_in_the_proofs() {
        let modules = names(&["Kalyx.Proofs.Calibration"]);
        let build = lake(Ended::Exited(1), captured(MUTANT));
        let failure = build_failure(&modules, &build).expect("a proof failure");
        assert!(
            failure
                .starts_with("the proofs failed at Kalyx/Proofs/Calibration.lean:120:2: error: "),
            "{failure}"
        );
        let other = captured(MUTANT).replace(
            "Kalyx/Proofs/Calibration.lean",
            "KalyxGen/Calibration/Funs.lean",
        );
        let failure =
            build_failure(&modules, &lake(Ended::Exited(1), &other)).expect_err("a tool failure");
        assert!(
            failure.starts_with("generated or model code did not build: "),
            "{failure}"
        );
        let killed = build_failure(&modules, &lake(Ended::Signaled(9), captured(MUTANT)));
        assert_eq!(
            killed,
            Err("target-build was ended by signal 9".to_string())
        );
    }

    /// The registry of the target `t` and `p` of the fixture with the mutant
    /// of `t` given `entries`.
    fn with_mutant(entries: serde_json::Value) -> String {
        let mut registry: serde_json::Value =
            serde_json::from_str(&two_targets(1_800, 1)).expect("JSON");
        let mutant = registry[0]["mutants"][0]
            .as_object_mut()
            .expect("the mutant");
        mutant.extend(entries.as_object().expect("entries").clone());
        registry.to_string()
    }

    #[test]
    fn a_mutant_is_rejected_unless_it_is_judged_rejected_by_its_proofs() {
        let (absent, theorem) = ("Kalyx.Proofs.T.absent", "Kalyx.Proofs.T.f_spec");
        let once = "the pattern must occur exactly once in src/lib.rs";
        let cases = [
            // The pattern occurs neither once nor twice.
            (
                serde_json::json!({"find": "no_alloc"}),
                None,
                once.to_string(),
            ),
            (
                serde_json::json!({}),
                Some("#![no_std]\n// no_std\n"),
                once.to_string(),
            ),
            // It names a theorem outside the proofs.
            (
                serde_json::json!({"fails": [theorem, absent]}),
                None,
                format!("not a theorem of the target's proof modules: {absent}"),
            ),
        ];
        for (index, (entries, source, reason)) in cases.into_iter().enumerate() {
            let fixture = with_targets(&format!("mutant-{index}"), &with_mutant(entries));
            if let Some(source) = source {
                fixture.write("src/lib.rs", source);
                fixture.commit_all();
            }
            let done = gate(&fixture, &[], target_run(&fixture, &[]));
            assert_eq!(
                fixture::status(&done, "target/t"),
                (Status::Verified, None),
                "case {index}"
            );
            let rejected = (Status::Rejected, Some(reason.as_str()));
            assert_eq!(
                fixture::status(&done, "target/t/mutant/m0"),
                rejected,
                "case {index}"
            );
            assert!(fixture::commands(&done, "target/t/mutant/m0").is_empty());
            assert_eq!(done.receipt.status, Status::Rejected);
        }
    }

    #[test]
    fn a_mutant_whose_extraction_fails_or_that_survives_fails_the_run() {
        // Charon fails in the package of the mutant.
        let fixture = with_targets("mutant-extraction", &two_targets(1_800, 1));
        let failing = format!(
            "case $PWD in */mutants/*) echo 'error: no crate' >&2; exit 1 ;; esac\n{}",
            fixture::CHARON
        );
        fixture.tool("charon", &failing);
        let done = gate(&fixture, &[], target_run(&fixture, &[]));
        let (status, reason) = fixture::status(&done, "target/t/mutant/m0");
        assert_eq!(status, Status::Rejected);
        assert_eq!(
            reason,
            Some("untranslated, extraction: not complete: error: no crate")
        );
        assert_eq!(done.receipt.status, Status::Rejected);
        // The proofs build in the stage of the mutant: it survives.
        let fixture = with_targets("mutant-survives", &two_targets(1_800, 1));
        fixture::lake_script(&fixture, "+Kalyx", "");
        let done = gate(&fixture, &[], target_run(&fixture, &[]));
        let survived = (
            Status::Rejected,
            Some("the mutant was not rejected by Kalyx.Proofs.T.f_spec"),
        );
        assert_eq!(fixture::status(&done, "target/t/mutant/m0"), survived);
        // The seconds of the mutant are those of its commands, and count in
        // those of its target.
        let target = &done.receipt.proof_targets["t"];
        let own: f64 = fixture::commands(&done, "target/t/mutant/m0")
            .iter()
            .map(|c| c.seconds)
            .sum();
        assert_eq!(Vec::from_iter(target.mutants.keys()), ["m0"]);
        assert!((target.mutants["m0"] - own).abs() < 0.01 && target.seconds >= own);
    }

    #[test]
    fn a_run_of_source_mutants_writes_the_list_of_its_target() {
        let fixture = with_targets("generated", &two_targets(1_800, 1));
        let operators = Vec::from_iter(OPERATORS.split(' ').map(str::to_string));
        // The run removes its work directory, as the command does without
        // `--keep`, after it has read the draft.
        let done = gate_as(
            &fixture,
            &["t"],
            generating_run(&fixture, &["t"], Some(operators.clone())),
            false,
            plenty,
        );
        assert_eq!(done.receipt.status, Status::Scoped, "{:?}", done.failures());
        assert_eq!(
            fixture::status(&done, "mutants/t"),
            (Status::Verified, None)
        );
        assert!(!done.receipt.units.contains_key("target/t/mutant/m0"));
        assert!(!done.run.path.join("work").exists());
        assert!(done.draft.is_some());
        let code = write_list(
            fixture.root(),
            &Layout::PRODUCTION,
            "t",
            done.draft.as_deref(),
            &done.run,
            &done.receipt,
            done.code,
        );
        assert_eq!(code, ExitCode::SUCCESS);
        let path = fixture.root().join("verification/mutants/t.json");
        assert_eq!(
            list_path(&Layout::PRODUCTION, "t"),
            "verification/mutants/t.json"
        );
        let list: List =
            serde_json::from_str(&fs::read_to_string(path).expect("the list")).expect("a list");
        let receipt = fs::read(done.run.receipt()).expect("the receipt");
        assert_eq!(
            (list.schema, list.target.as_str(), &list.operators),
            (SCHEMA, "t", &operators)
        );
        // Its one run, of which a run outside `formal mutants` records no
        // qualification receipt and no part.
        let run = Run {
            run: done.receipt.run.clone(),
            run_id: None,
            operators,
            part: None,
            generated: list.generated,
            receipt_sha256: sha256(&receipt),
            qualification_sha256: None,
        };
        assert_eq!(list.runs, [run]);
        assert_eq!(Some(list.commit), done.receipt.commit);
        // A survivor of the draft is written with the SHA-256 of the receipt
        // of the run in which it survived.
        let mut draft: List =
            serde_json::from_str(done.draft.as_deref().expect("a draft")).expect("a draft list");
        let survivor: List = serde_json::from_str(&self::list("t", None, None)).expect("a list");
        draft.survivors = Vec::from_iter(survivor.survivors.into_iter().map(|mut s| {
            s.receipt_sha256 = String::new();
            s
        }));
        let text = serde_json::to_string(&draft).expect("JSON");
        let code = write_list(
            fixture.root(),
            &Layout::PRODUCTION,
            "t",
            Some(&text),
            &done.run,
            &done.receipt,
            done.code,
        );
        assert_eq!(code, ExitCode::SUCCESS);
        let path = fixture.root().join("verification/mutants/t.json");
        let list: List =
            serde_json::from_str(&fs::read_to_string(path).expect("the list")).expect("a list");
        let runs = Vec::from_iter(list.survivors.iter().map(|s| s.receipt_sha256.as_str()));
        assert_eq!(runs, [sha256(&receipt)]);
        // Without a verified target, no list is written.
        fixture::lake_script(&fixture, "+Kalyx", "exit 1\n");
        let done = gate(
            &fixture,
            &["t"],
            generating_run(&fixture, &["t"], Some(vec!["literal".into()])),
        );
        assert_eq!(fixture::status(&done, "mutants/t").0, Status::NotRun);
        let code = write_list(
            fixture.root(),
            &Layout::PRODUCTION,
            "t",
            done.draft.as_deref(),
            &done.run,
            &done.receipt,
            done.code,
        );
        assert_eq!(code, ExitCode::FAILURE);
    }

    #[test]
    fn a_run_of_source_mutants_that_is_not_scoped_writes_no_list() {
        let fixture = with_targets("generated-failed", &two_targets(1_800, 1));
        let operators = Some(vec!["literal".to_string()]);
        let done = gate(
            &fixture,
            &["t"],
            generating_run(&fixture, &["t"], operators.clone()),
        );
        assert_eq!(done.receipt.status, Status::Scoped, "{:?}", done.failures());
        let path = fixture.root().join(list_path(&Layout::PRODUCTION, "t"));
        let write = |done: &Done, receipt: &Receipt| {
            let (root, layout) = (fixture.root(), &Layout::PRODUCTION);
            let draft = done.draft.as_deref();
            write_list(
                root,
                layout,
                "t",
                draft,
                &done.run,
                receipt,
                ExitCode::FAILURE,
            )
        };
        // The draft of a verified unit of mutants, in a run that another
        // unit failed.
        let mut receipt = done.receipt.clone();
        receipt.status = Status::Rejected;
        assert_eq!(write(&done, &receipt), ExitCode::FAILURE);
        assert!(!path.exists());
        // A source mutant of `f`, which the target proves, Aeneas translates
        // and Cargo builds, whose build writes the build of the target that
        // seeded it, makes the target a tool failure. It writes there only
        // when its own stage starts with what the build of the target left.
        let mut registry: serde_json::Value = serde_json::from_str(&two_targets(1_800, 1)).unwrap();
        registry[0]["proves"] = serde_json::json!(["src/lib.rs#f"]);
        translate_f(&fixture, "t");
        register(&fixture, &registry.to_string());
        let cargo = "artifacts/formal/tools/cargo/bin/cargo";
        let real = fs::read_to_string(fixture.root().join(cargo)).expect("the Cargo stand-in");
        let checks = real.replacen("\n", "\n[ \"$1\" = build ] && exit 0\n", 1);
        fixture.write(cargo, &checks);
        fixture.chmod(cargo, 0o755);
        let seed = "${PWD%/mutants/*}/targets/t/stage/verification/.lake/build";
        let script = format!(
            "case $PWD in */mutants/*) if [ -e {BUILD}/seeded ]; then : > {seed}/x; fi ;; *) mkdir -p {BUILD} && : > {BUILD}/seeded ;; esac"
        );
        fixture::lake_script(&fixture, "+Kalyx", &script);
        let run = generating_run(&fixture, &["t"], operators.clone());
        let done = gate(&fixture, &["t"], run);
        assert_eq!(done.receipt.status, Status::ToolFailure);
        let (status, reason) = fixture::status(&done, "target/t");
        assert!(status == Status::ToolFailure && reason.is_some_and(|r| r.starts_with(SEED)));
        let sites = Vec::from_iter(fixture::commands(&done, "mutants/t").iter().map(|c| c.site));
        assert!(sites.contains(&Site::TargetBuild), "{sites:?}");
        assert_eq!(write(&done, &done.receipt), ExitCode::FAILURE);
        assert!(!path.exists());
        // A theorem of the obligations that the ranges do not hold as a
        // theorem rejects the unit before a mutant runs.
        let ranges = "echo 'kalyx-ranges-module Kalyx.Proofs.T 0'; exit 0\n";
        fixture::lake_script(&fixture, "ranges", ranges);
        let done = gate(
            &fixture,
            &["t"],
            generating_run(&fixture, &["t"], operators),
        );
        let reason = "not a theorem of the target's proof modules: Kalyx.Proofs.T.f_spec";
        assert_eq!(
            fixture::status(&done, "mutants/t"),
            (Status::Rejected, Some(reason))
        );
        assert!(fixture::commands(&done, "mutants/t").is_empty());
        assert_eq!(write(&done, &done.receipt), ExitCode::FAILURE);
        assert!(!path.exists());
    }

    #[test]
    fn a_part_of_the_source_mutants_runs_its_interval_of_those_of_its_operator() {
        // Three mutants of `literal` in `f`, which the target proves, and which
        // Cargo does not build, and two points of it without a text that
        // occurs once, each in the middle of the same lines.
        let fixture = with_targets("generated-parts", &two_targets(1_800, 1));
        let mut registry: serde_json::Value = serde_json::from_str(&two_targets(1_800, 1)).unwrap();
        registry[0]["proves"] = serde_json::json!(["src/lib.rs#f"]);
        let same = "    let b = a;\n".repeat(LINES);
        let same = format!("{same}    let a = 6;\n{same}").repeat(2);
        let source =
            format!("#![no_std]\npub fn f(a: u32) -> u32 {{\n{same}    a + 7 + 8 + 9\n}}\n");
        fixture.write("src/lib.rs", &source);
        register(&fixture, &registry.to_string());
        let shape = fixture.root().join("artifacts/shapes/t");
        fixture.write(
            "artifacts/shapes/KalyxGen.T.from",
            shape.to_str().expect("UTF-8"),
        );
        let function = r#"{"rust_name": "kalyx::f", "lean_name": "KalyxGen.T.f",
            "lean_file": "KalyxGen/T/Funs.lean", "is_local": true, "is_opaque": false,
            "source": {"file": "src/lib.rs"}}"#;
        let translation = format!("{{\"functions\": [{function}], \"types\": []}}");
        fixture.write("artifacts/shapes/t/translation.json", &translation);
        for file in ["Types", "Funs"] {
            fixture.write(&format!("artifacts/shapes/t/KalyxGen/T/{file}.lean"), "");
        }
        let cargo = "artifacts/formal/tools/cargo/bin/cargo";
        let real = fs::read_to_string(fixture.root().join(cargo)).expect("the Cargo stand-in");
        fixture.write(
            cargo,
            &real.replacen(
                "\n",
                "\n[ \"$1\" = build ] && { echo 'error: x\n --> a.rs:1:1' >&2; exit 1; }\n",
                1,
            ),
        );
        fixture.chmod(cargo, 0o755);
        // The whole operator, its two parts, of 1 and 2 mutants, and the first
        // and the last of four parts, of none and 1; the first part alone
        // counts the points without a text that occurs once. Each is numbered
        // by the order in which they are generated, from 0 in the work
        // directory of the run.
        let runs: [(_, &[usize], _); 5] = [
            (None, &[0, 1, 2], 2),
            (Some((1, 2)), &[0], 2),
            (Some((2, 2)), &[1, 2], 0),
            (Some((1, 4)), &[], 2),
            (Some((4, 4)), &[2], 0),
        ];
        for (part, indices, not_unique) in runs {
            let count = indices.len();
            let generate = Source {
                operators: vec!["literal".to_string()],
                part,
            };
            let done = gate(
                &fixture,
                &["t"],
                source_run(&fixture, &["t"], Some(generate)),
            );
            let verified = (Status::Verified, None);
            assert_eq!(fixture::status(&done, "mutants/t"), verified, "{part:?}");
            let draft: List =
                serde_json::from_str(done.draft.as_deref().expect("a draft")).expect("a list");
            let counts = (
                draft.generated,
                draft.unbuildable,
                draft.killed,
                draft.not_unique,
            );
            assert_eq!(counts, (count, count, 0, not_unique), "{part:?}");
            let checks = fixture::commands(&done, "mutants/t");
            let index = |c: &receipt::Command| {
                let at = c.cwd.split("/mutants/t/").nth(1)?.split('/').next()?;
                at.parse::<usize>()
                    .ok()
                    .filter(|_| c.site == Site::CargoCheck)
            };
            let run = BTreeSet::from_iter(checks.iter().filter_map(|c| index(c)));
            assert_eq!(Vec::from_iter(run), indices, "{part:?}");
        }
    }

    /// The script of the builds of the mutants of [`with_targets`], which
    /// the proofs reject.
    fn rejecting() -> String {
        let failed = "error: Kalyx/Proofs/T.lean:3:0: unsolved goals";
        let failing = fixture::failing("Kalyx.Proofs.T", &[failed], 1);
        format!("case $PWD in */mutants/*) {failing};; esac\n")
    }

    /// The script of the builds of the source mutants in which the first runs
    /// `script` and the proofs reject the others.
    fn first(script: &str) -> String {
        format!(
            "case $PWD in */mutants/t/0/*) {script} ;; esac\n{}",
            rejecting()
        )
    }

    /// The fixture `label` of [`with_targets`] whose target `t` proves `f`,
    /// with two mutants of `literal`, `6` to `7` and then `7` to `8`, which
    /// Cargo builds and Aeneas translates, with [`generated_log`] in the
    /// directory of the Lake stand-in and `build` as the script of the builds.
    fn literal_fixture(label: &str, build: &str) -> Fixture {
        literals(label, "6 + 7", build)
    }

    /// [`literal_fixture`] whose `f` is the expression `sum`, with a mutant
    /// for each literal of it.
    fn literals(label: &str, sum: &str, build: &str) -> Fixture {
        let fixture = with_targets(label, &two_targets(1_800, 1));
        let mut registry: serde_json::Value = serde_json::from_str(&two_targets(1_800, 1)).unwrap();
        registry[0]["proves"] = serde_json::json!(["src/lib.rs#f"]);
        let source = format!("#![no_std]\npub fn f() -> u32 {{\n    {sum}\n}}\n");
        fixture.write("src/lib.rs", &source);
        register(&fixture, &registry.to_string());
        let shape = fixture.root().join("artifacts/shapes/t");
        let from = shape.to_str().expect("UTF-8");
        fixture.write("artifacts/shapes/KalyxGen.T.from", from);
        let function = r#"{"rust_name": "kalyx::f", "lean_name": "KalyxGen.T.f",
            "lean_file": "KalyxGen/T/Funs.lean", "is_local": true, "is_opaque": false,
            "source": {"file": "src/lib.rs"}}"#;
        let translation = format!("{{\"functions\": [{function}], \"types\": []}}");
        fixture.write("artifacts/shapes/t/translation.json", &translation);
        for file in ["Types", "Funs"] {
            fixture.write(&format!("artifacts/shapes/t/KalyxGen/T/{file}.lean"), "");
        }
        let cargo = "artifacts/formal/tools/cargo/bin/cargo";
        let real = fs::read_to_string(fixture.root().join(cargo)).expect("the Cargo stand-in");
        let checks = real.replacen("\n", "\n[ \"$1\" = build ] && exit 0\n", 1);
        fixture.write(cargo, &checks);
        fixture.chmod(cargo, 0o755);
        fixture.write("artifacts/lake/generated.log", &generated_log());
        fixture::lake_script(&fixture, "+Kalyx", build);
        fixture
    }

    /// The run of the source mutants of `literal` of the target `t` of
    /// `fixture`.
    fn literal_run(fixture: &Fixture) -> Done {
        let operators = Some(vec!["literal".to_string()]);
        gate(fixture, &["t"], generating_run(fixture, &["t"], operators))
    }

    /// The list of survivors that the run `done` of `fixture` writes, if any,
    /// which it then removes, so that the gate inputs stay clean.
    fn written(fixture: &Fixture, done: &Done) -> Option<List> {
        let (root, draft) = (fixture.root(), done.draft.as_deref());
        let (path, receipt) = (root.join("verification/mutants/t.json"), &done.receipt);
        let code = write_list(
            root,
            &Layout::PRODUCTION,
            "t",
            draft,
            &done.run,
            receipt,
            done.code,
        );
        let text = fs::read_to_string(&path);
        assert_eq!(
            (code == ExitCode::SUCCESS, fs::remove_file(path).is_ok()),
            (text.is_ok(), text.is_ok())
        );
        text.ok()
            .map(|text| serde_json::from_str(&text).expect("a list"))
    }

    /// Checks that the run of [`literal_fixture`] `fixture` is `SCOPED`, its
    /// first mutant untranslated for `reason`, in its list and its receipt,
    /// and its second killed.
    fn first_untranslated(fixture: &Fixture, reason: &str) {
        let done = literal_run(fixture);
        assert_eq!(done.receipt.status, Status::Scoped, "{:?}", done.failures());
        assert_eq!(
            fixture::status(&done, "mutants/t"),
            (Status::Verified, None)
        );
        let list = written(fixture, &done).expect("a list");
        let counts = (
            list.generated,
            list.killed,
            list.survivors.len(),
            list.unbuildable,
        );
        assert_eq!(counts, (2, 1, 0, 0));
        let functions = BTreeSet::from(["src/lib.rs#f".to_string()]);
        assert_eq!(list.functions, Some(functions));
        let receipt = Some(sha256(&fs::read(done.run.receipt()).expect("the receipt")));
        let (point, operator) = ("src/lib.rs:3:5".to_string(), "literal".to_string());
        let (find, replace, reason) = ("6".to_string(), "7".to_string(), reason.to_string());
        let mutant = Untranslated {
            point,
            operator,
            find,
            replace,
            receipt_sha256: None,
            reason,
        };
        let record = done.receipt.source_mutants.expect("a record");
        assert_eq!(record.untranslated, std::slice::from_ref(&mutant));
        assert_eq!(
            list.untranslated,
            [Untranslated {
                receipt_sha256: receipt,
                ..mutant
            }]
        );
    }

    #[test]
    fn a_source_mutant_whose_extraction_is_not_complete_is_untranslated() {
        // Charon fails in the package of the first mutant.
        let fixture = literal_fixture("untranslated-extraction", &rejecting());
        let charon = "case $PWD in */mutants/t/0/*) echo 'error: no crate' >&2; exit 1 ;; esac\n";
        fixture.tool("charon", &format!("{charon}{}", fixture::CHARON));
        first_untranslated(&fixture, "extraction: not complete: error: no crate");
        // An extraction whose command was killed tells nothing.
        let killed = charon.replace("echo 'error: no crate' >&2; exit 1", "kill -9 $$");
        fixture.tool("charon", &format!("{killed}{}", fixture::CHARON));
        let done = literal_run(&fixture);
        assert_eq!(fixture::status(&done, "mutants/t").0, Status::ToolFailure);
        assert_eq!(
            done.receipt.source_mutants.expect("a record").untranslated,
            []
        );
    }

    #[test]
    fn a_source_mutant_that_only_code_generation_refuses_does_not_build() {
        // `cargo check` passes the first mutant, whose constant index is past
        // the end of its array, and `cargo build` refuses it.
        let fixture = literal_fixture("unbuildable", &rejecting());
        let cargo = "artifacts/formal/tools/cargo/bin/cargo";
        let stand_in = fs::read_to_string(fixture.root().join(cargo)).expect("the Cargo stand-in");
        let with = |build: &str| {
            let script = format!(
                "\ncase \"$1 $PWD\" in check*) exit 0 ;; build*/mutants/t/0/*) {build} ;; esac\n"
            );
            fixture.write(cargo, &stand_in.replacen('\n', &script, 1));
            fixture.chmod(cargo, 0o755);
            literal_run(&fixture)
        };
        let refused =
            r"printf 'error: this operation will panic at runtime\n --> src/lib.rs:3:5\n' >&2";
        let done = with(&format!("{refused}; exit 101"));
        assert_eq!(done.receipt.status, Status::Scoped, "{:?}", done.failures());
        let list = written(&fixture, &done).expect("a list");
        assert_eq!(
            (list.unbuildable, list.killed, list.untranslated),
            (1, 1, vec![])
        );
        let commands = fixture::commands(&done, "mutants/t");
        let first = commands.iter().filter(|c| c.cwd.contains("/mutants/t/0/"));
        let first = Vec::from_iter(first.map(|c| (c.site, c.argv[1..].join(" "))));
        let build = "build --lib --locked --quiet --target aarch64-unknown-linux-gnu".to_string();
        assert_eq!(first, [(Site::CargoCheck, build)]);
        // A compiler that a signal ended tells nothing about the mutant.
        let done = with(
            "echo \"process didn't exit successfully: (signal: 9, SIGKILL: kill)\" >&2; exit 101",
        );
        assert_eq!(fixture::status(&done, "mutants/t").0, Status::ToolFailure);
        assert!(written(&fixture, &done).is_none());
    }

    #[test]
    fn an_aeneas_that_writes_no_translation_leaves_no_untranslated_mutant() {
        // The Aeneas of the first mutant ends well without a file: it failed
        // as a tool, and what it did not write says nothing about the mutant.
        let fixture = literal_fixture("untranslated-nothing", &rejecting());
        let bin = fixture.root().join("artifacts/formal/tools/bin");
        fs::rename(bin.join("aeneas"), bin.join("aeneas-stand-in")).expect("rename");
        let first = |script: &str| {
            let stand_in = "exec \"$(dirname \"$0\")/aeneas-stand-in\" \"$@\"\n";
            let first = format!("case $PWD in */mutants/t/0/*) {script} ;; esac\n");
            fixture.tool("aeneas", &(first + stand_in));
        };
        first("exit 0");
        let done = literal_run(&fixture);
        assert_eq!(fixture::status(&done, "mutants/t").0, Status::ToolFailure);
        let record = done.receipt.source_mutants.expect("a record");
        assert_eq!(record.untranslated, []);
        // One that writes its `translation.json` and no Lean file ran, and
        // left the mutant untranslated.
        first(
            r#"for a in "$@"; do
                 [ "$d" = -dest ] && mkdir -p "$a" &&
                   echo '{"functions": [], "types": []}' > "$a/translation.json"
                 d=$a
               done
               exit 0"#,
        );
        first_untranslated(&fixture, "extraction: not complete: ");
    }

    #[test]
    fn a_tool_failure_of_another_mutant_does_not_force_this_one() {
        // The Charon of the first mutant fails once that of the second was
        // killed and its work directory removed.
        let fixture = literal_fixture("untranslated-other", &rejecting());
        let charon = format!(
            "w() {{ i=0; while eval \"$1\" && [ $i -lt 6000 ]; do sleep 0.01; i=$((i+1)); done; }}\n\
            case $PWD in */mutants/t/0/*) w '[ ! -e ../../../1.on ]'; w '[ -d ../../../1 ]'; exit 1 ;; \
            */mutants/t/1/*) : > ../../../1.on; kill -9 $$ ;; esac\n{}",
            fixture::CHARON
        );
        fixture.tool("charon", &charon);
        let done = literal_run(&fixture);
        assert_eq!(fixture::status(&done, "mutants/t").0, Status::ToolFailure);
        let record = done.receipt.source_mutants.expect("a record");
        let points = Vec::from_iter(record.untranslated.iter().map(|u| u.point.as_str()));
        assert_eq!(points, ["src/lib.rs:3:5"]);
    }

    #[test]
    fn an_extraction_that_meets_the_budget_is_no_untranslated_mutant() {
        let fixture = literal_fixture("untranslated-budget", &rejecting());
        let sleeping = "case $PWD in */mutants/*) exec sleep 30 ;; esac\n";
        fixture.tool("charon", &(sleeping.to_string() + fixture::CHARON));
        let operators = Some(vec!["literal".to_string()]);
        let mut phases = generating_run(&fixture, &["t"], operators);
        let (duration, by) = (Duration::from_secs(1), LimitBy::Target);
        let limited = run::tests::phase("limited", run::tests::LONG, &[], move |run| {
            run.overrides = Some((Site::Charon, Limit { duration, by }, "charon".to_string()));
            Ok(())
        });
        phases.insert(2, limited);
        let done = gate(&fixture, &["t"], phases);
        assert_eq!(fixture::status(&done, "mutants/t").0, Status::Budget);
        let record = done.receipt.source_mutants.expect("a record");
        assert_eq!(record.untranslated, []);
    }

    #[test]
    fn a_source_mutant_whose_generated_definitions_do_not_build_is_untranslated() {
        let script = first("cat \"$lake/generated.log\"; exit 1");
        first_untranslated(
            &literal_fixture("untranslated-build", &script),
            UNTRANSLATED,
        );
    }

    #[test]
    fn more_untranslated_mutants_than_a_run_allows_reject_its_unit() {
        assert_eq!(Vec::from_iter([2, 39, 40, 103].map(allowed)), [1, 1, 2, 5]);
        // Neither of the two mutants builds, of which 2 generated mutants
        // allow 1.
        let script = "case $PWD in */mutants/*) cat \"$lake/generated.log\"; exit 1 ;; esac\n";
        let fixture = literal_fixture("untranslated-over", script);
        let done = literal_run(&fixture);
        let at = |column| format!("src/lib.rs:3:{column}: {UNTRANSLATED}");
        let over = "2 untranslated mutants, more than the 1 that 2 generated mutants allow";
        let reason = format!("{over}: {}; {}", at(5), at(9));
        let unit = fixture::status(&done, "mutants/t");
        assert_eq!(unit, (Status::Rejected, Some(reason.as_str())));
        assert!(written(&fixture, &done).is_none());
        assert_eq!(
            done.receipt
                .source_mutants
                .expect("a record")
                .untranslated
                .len(),
            2
        );
        // A list in which a run has more of them than it allows fails the
        // check.
        let problems = checked(|list| {
            (list.generated, list.runs[0].generated) = (3, 3);
            list.untranslated = vec![untranslated("generated build: x"); 2];
        });
        let over =
            "the run r has 2 untranslated mutants, more than the 1 that 3 generated mutants allow";
        assert_eq!(problems, [over]);
    }

    #[test]
    fn the_untranslated_mutants_over_the_cap_are_named_before_those_that_tell_nothing() {
        // Three mutants: the generated definitions of the first two do not
        // build, and the Lean of the third ends with a status of its own.
        let ends = "echo 'error: Lean exited with code 3'; exit 1";
        let script = format!(
            "case $PWD in */mutants/t/2/*) {ends} ;; \
             */mutants/*) cat \"$lake/generated.log\"; exit 1 ;; esac\n"
        );
        let fixture = literals("untranslated-order", "6 + 7 + 8", &script);
        let done = literal_run(&fixture);
        let (status, reason) = fixture::status(&done, "mutants/t");
        let at = |column| format!("src/lib.rs:3:{column}: {UNTRANSLATED}");
        let over = "2 untranslated mutants, more than the 1 that 3 generated mutants allow";
        let nothing = "1 mutants tell nothing: src/lib.rs:3:13: inconclusive, ";
        let expected = format!("{over}: {}; {}; {nothing}", at(5), at(9));
        assert_eq!(status, Status::Rejected);
        assert!(
            reason.is_some_and(|reason| reason.starts_with(&expected)),
            "{reason:?}"
        );
    }

    #[test]
    fn the_cap_of_a_merged_list_is_counted_for_each_run() {
        // 2 of the 20 mutants of r, which the 120 of the list would allow.
        let problems = checked(|list| {
            let mut s = run("s", &["literal"], None, "1");
            (s.generated, list.runs[0].generated) = (100, 20);
            list.runs.push(s);
            list.operators.push("literal".into());
            (list.generated, list.killed) = (120, 117);
            list.untranslated = vec![untranslated("generated build: x"); 2];
        });
        let over =
            "the run r has 2 untranslated mutants, more than the 1 that 20 generated mutants allow";
        assert_eq!(problems, [over]);
    }

    /// The registered mutant of [`with_targets`] `label`, whose build runs
    /// `build`, after a run of its target.
    fn registered(label: &str, build: &str) -> Done {
        let fixture = with_targets(label, &two_targets(1_800, 1));
        fixture.write("artifacts/lake/generated.log", &generated_log());
        fixture::lake_script(&fixture, "+Kalyx", build);
        let done = gate(&fixture, &[], target_run(&fixture, &[]));
        assert_eq!(done.receipt.status, Status::Rejected);
        done
    }

    #[test]
    fn a_registered_mutant_whose_generated_definitions_do_not_build_is_rejected_untranslated() {
        let build = "case $PWD in */mutants/*) cat \"$lake/generated.log\"; exit 1 ;; esac\n";
        let done = registered("mutant-untranslated", build);
        let reason = format!("untranslated, {UNTRANSLATED}");
        let rejected = (Status::Rejected, Some(reason.as_str()));
        assert_eq!(fixture::status(&done, "target/t/mutant/m0"), rejected);
    }

    #[test]
    fn a_registered_mutant_whose_generated_files_cannot_be_installed_is_untranslated() {
        // Aeneas writes a template that uses `sorry` for the mutant alone.
        let fixture = with_targets("mutant-install", &two_targets(1_800, 1));
        let bin = fixture.root().join("artifacts/formal/tools/bin");
        fs::rename(bin.join("aeneas"), bin.join("aeneas-stand-in")).expect("rename");
        let template = "case $PWD in */mutants/*) ;; *) exit 0 ;; esac\n\
            while [ $# -gt 0 ]; do case \"$1\" in -subdir) s=$2 ;; -dest) d=$2 ;; esac; shift; done\n\
            echo sorry > \"$d/$s/FunsExternal_Template.lean\"\n";
        let stand_in = "\"$(dirname \"$0\")/aeneas-stand-in\" \"$@\" || exit\n";
        fixture.tool("aeneas", &format!("{stand_in}{template}"));
        let done = gate(&fixture, &[], target_run(&fixture, &[]));
        let why = "generated files cannot be installed: t: FunsExternal.lean uses sorry";
        let reason = format!("untranslated, extraction: {why}");
        let rejected = (Status::Rejected, Some(reason.as_str()));
        assert_eq!(fixture::status(&done, "target/t/mutant/m0"), rejected);
    }

    #[test]
    fn a_failure_in_the_generated_modules_of_another_target_stays_inconclusive() {
        let other = "sed -e 's/KalyxGen\\.T/KalyxGen.U/' -e 's#KalyxGen/T/#KalyxGen/U/#'";
        let build =
            format!("case $PWD in */mutants/*) {other} \"$lake/generated.log\"; exit 1 ;; esac\n");
        let done = registered("mutant-another", &build);
        let (status, reason) = fixture::status(&done, "target/t/mutant/m0");
        let inconclusive = "inconclusive, the build did not fail in the proofs alone: ";
        assert!(status == Status::Rejected && reason.is_some_and(|r| r.starts_with(inconclusive)));
    }

    #[test]
    fn a_registered_mutant_with_an_error_in_another_module_stays_inconclusive() {
        let error = "error: Kalyx/Spec/T.lean:3:0: unknown identifier 'f'";
        let failing = fixture::failing("Kalyx.Spec.T", &[error], 1);
        let done = registered(
            "mutant-other",
            &format!("case $PWD in */mutants/*) {failing};; esac\n"),
        );
        let (status, reason) = fixture::status(&done, "target/t/mutant/m0");
        let inconclusive = "inconclusive, the build did not fail in the proofs alone: ";
        assert_eq!(status, Status::Rejected);
        assert!(
            reason.is_some_and(|r| r.starts_with(inconclusive)),
            "{reason:?}"
        );
    }

    /// The source of the tests of the generation, in the file `FILE`.
    const SOURCE: &str = r#"pub struct Table { used: u32 }

impl Table {
    pub fn charge(&mut self, cost: u32) -> Option<u32> {
        if self.used + cost > LIMIT && !self.full() {
            return None;
        }
        let [a, b] = [0u8; 2];
        while self.used < 0x10 {
            self.used += 1;
        }
        match cost { 3 => Some(1), _ => self.used.checked_sub(cost).map(|c| c.min(9)) }
    }
}

const LIMIT: u32 = 7;

pub fn plain(x: u32) -> bool { x == 4 || x >> 2 != 0 }

pub fn other(x: u32) -> bool { x == 4 }

pub fn twice(x: u32) -> u32 {
    let y = x + 1;
    let y = x + 1;
    y
}

#[cfg(test)]
mod tests { fn t() { let _ = 1 + 1; } }
"#;

    const FILE: &str = "kernel/src/lib.rs";

    /// The source mutants of the functions `keys` of [`SOURCE`] with
    /// `operators`, which the target proves.
    fn generated_from(keys: &[&str], operators: &[&str]) -> (Vec<Survivor>, usize) {
        generated_in("proves", keys, operators)
    }

    /// The source mutants of the functions `keys` of [`SOURCE`], in the
    /// list `list` of the target, with `operators`.
    fn generated_in(list: &str, keys: &[&str], operators: &[&str]) -> (Vec<Survivor>, usize) {
        let tree = Tree::from_files(&[(FILE, SOURCE)]);
        let registry = serde_json::json!({"schema": 3, "specifications": [], "targets": [{"name": "t", list: keys}]});
        let target = registry::parse(&registry.to_string())
            .expect("a registry")
            .targets
            .remove(0);
        let read = |file: &str| tree.text(file).map(str::to_string);
        let (mutants, missing, functions) =
            generate(&read, &target, &names(operators)).expect("mutants");
        let proved = target.proves.iter().cloned();
        assert_eq!(functions, BTreeSet::from_iter(proved));
        (mutants, missing)
    }

    /// The source that `mutant` gives.
    fn applied(mutant: &Survivor) -> String {
        assert_eq!(SOURCE.matches(&mutant.find).count(), 1, "{mutant:?}");
        SOURCE.replacen(&mutant.find, &mutant.replace, 1)
    }

    #[test]
    fn the_operators_change_the_bodies_of_the_functions_of_the_target() {
        let all = Vec::from_iter(OPERATORS.split(' '));
        let (mutants, missing) = generated_from(&["kernel/src/lib.rs#Table::charge"], &all);
        let sources = Vec::from_iter(mutants.iter().map(|m| (m.operator.as_str(), applied(m))));
        let expected = [
            (
                "condition",
                "if self.used + cost > LIMIT && !self.full() {",
                "if true {",
            ),
            (
                "condition",
                "if self.used + cost > LIMIT && !self.full() {",
                "if false {",
            ),
            ("logical", "LIMIT && !", "LIMIT || !"),
            ("ordering", "cost > LIMIT", "cost >= LIMIT"),
            ("arithmetic", "used + cost", "used - cost"),
            ("negation", "!self", "self"),
            ("literal", "[0u8; 2]", "[1u8; 2]"),
            ("ordering", "used < 0x10", "used <= 0x10"),
            ("literal", "0x10", "0x11"),
            ("arithmetic", "used += 1", "used -= 1"),
            ("literal", "+= 1", "+= 0"),
            ("literal", "Some(1)", "Some(0)"),
            ("method", "checked_sub", "checked_add"),
            ("method", "c.min(9)", "c.max(9)"),
            ("literal", "min(9)", "min(10)"),
        ];
        for (operator, from, to) in expected {
            let source = SOURCE.replacen(from, to, 1);
            assert!(
                sources.contains(&(operator, source)),
                "{operator}: {from} -> {to}"
            );
        }
        // Not the pattern of a `match` arm, the length of an array, a `let`
        // pattern, a `while` condition, a constant or the test module.
        assert_eq!(
            (mutants.len(), missing),
            (expected.len(), 0),
            "{sources:#?}"
        );
        assert!(
            mutants
                .iter()
                .all(|m| m.function == "kernel/src/lib.rs#Table::charge")
        );
        assert!(
            mutants
                .iter()
                .all(|m| m.point.starts_with("kernel/src/lib.rs:"))
        );
        let (some, _) = generated_from(&["kernel/src/lib.rs#Table::charge"], &["method"]);
        assert_eq!(some.len(), 2);
        // An unclosed function, which no theorem of the target is about, has
        // none.
        assert!(mutants.iter().all(|m| m.class.is_none()));
        let unclosed = generated_in("unclosed", &["kernel/src/lib.rs#other"], &["equality"]);
        assert_eq!(unclosed, (vec![], 0));
    }

    #[test]
    fn a_function_without_a_body_in_its_file_does_not_count_as_tried() {
        let registry = serde_json::json!({"schema": 3, "specifications": [], "targets": [
            {"name": "t", "proves": [format!("{FILE}#other"), format!("{FILE}#gone")]}]});
        let target = registry::parse(&registry.to_string()).expect("a registry");
        let read = |_: &str| Some(SOURCE.to_string());
        let generated = generate(&read, &target.targets[0], &names(&["equality"]));
        let (mutants, _, functions) = generated.expect("mutants");
        assert_eq!(mutants.len(), 1);
        assert_eq!(functions, BTreeSet::from([format!("{FILE}#other")]));
    }

    #[test]
    fn a_registered_mutant_of_an_unclosed_function_is_run() {
        let fixture = literal_fixture("registered-unclosed", &rejecting());
        let mut registry: serde_json::Value = serde_json::from_str(&two_targets(1_800, 1)).unwrap();
        registry[0]["unclosed"] = serde_json::json!(["src/lib.rs#f"]);
        let mutant = &mut registry[0]["mutants"][0];
        (mutant["find"], mutant["replace"]) = ("6".into(), "7".into());
        register(&fixture, &registry.to_string());
        let done = gate(&fixture, &[], target_run(&fixture, &[]));
        for unit in ["target/t", "target/t/mutant/m0"] {
            assert_eq!(fixture::status(&done, unit), (Status::Verified, None));
        }
        let commands = fixture::commands(&done, "target/t/mutant/m0");
        let sites = Vec::from_iter(commands.iter().map(|command| command.site));
        assert_eq!(sites, [Site::Charon, Site::Aeneas, Site::TargetBuild]);
    }

    #[test]
    fn the_guard_of_a_match_arm_is_edited_and_its_pattern_is_not() {
        let source = "pub fn f(x: Option<u32>) -> u32 {\n    match x {\n        \
                      Some(n) if n > 5 => n,\n        Some(3) => 1,\n        \
                      Some(n) if let Some(m) = n.checked_sub(7) => m,\n        _ => 0,\n    }\n}\n";
        let registry = serde_json::json!({"schema": 3, "specifications": [],
            "targets": [{"name": "t", "proves": [format!("{FILE}#f")]}]});
        let target = registry::parse(&registry.to_string()).expect("a registry");
        let operators = Vec::from_iter(OPERATORS.split(' ').map(String::from));
        let read = |_: &str| Some(source.to_string());
        let generated = generate(&read, &target.targets[0], &operators);
        let (mutants, missing, _) = generated.expect("mutants");
        let applied = mutants
            .iter()
            .map(|m| source.replacen(&m.find, &m.replace, 1));
        let expected = [
            ("if n > 5 =>", "if true =>"),
            ("if n > 5 =>", "if false =>"),
            ("n > 5", "n >= 5"),
            ("n > 5", "n > 6"),
            ("=> 1", "=> 0"),
            ("checked_sub", "checked_add"),
            ("(7)", "(8)"),
            ("=> 0", "=> 1"),
        ];
        let expected = expected.map(|(from, to)| source.replacen(from, to, 1));
        assert_eq!(Vec::from_iter(applied), expected);
        assert_eq!(missing, 0);
    }

    #[test]
    fn a_point_takes_the_shortest_text_that_occurs_once_or_whole_lines_or_none() {
        let keys = [
            "kernel/src/lib.rs#plain",
            "kernel/src/lib.rs#other",
            "kernel/src/lib.rs#twice",
        ];
        let (mutants, missing) = generated_from(&keys, &["equality", "bitwise", "arithmetic"]);
        let edits = Vec::from_iter(
            mutants
                .iter()
                .map(|m| (m.find.as_str(), m.replace.as_str())),
        );
        // `x == 4` occurs twice, and the two lines of `twice` are the same,
        // so that each takes the next line too; in the order of their places,
        // `>>` before the `!=` that holds it.
        let line = "    let y = x + 1;";
        let (two, next) = (format!("{line}\n{line}"), format!("{line}\n    y"));
        let minus = |text: &str| text.replacen('+', "-", 1);
        let (first, second) = (minus(&two), minus(&next));
        let expected = [
            ("== 4 |", "!= 4 |"),
            (">>", "<<"),
            ("!=", "=="),
            ("== 4 }", "!= 4 }"),
            (&two, &first),
            (&next, &second),
        ];
        assert_eq!(edits, expected);
        assert_eq!(missing, 0);
        assert_eq!(unique("ab ab abc", 6, 7), Some((6, 9)));
        assert_eq!(unique("ab\nab", 3, 4), Some((0, 5)));
        // Below before above, and no more than `LINES` lines.
        assert_eq!(unique("c\nab\nab\nd", 2, 3), Some((2, 7)));
        let block = "x\n".repeat(LINES) + "ab\n" + &"x\n".repeat(LINES);
        let at = block.find('a').expect("the point");
        assert_eq!(unique(&block.repeat(2), at, at + 1), None);
        let once = block.clone() + "y\n" + &block;
        assert_eq!(unique(&once, at, at + 1), None);
        // Exactly `LINES` more.
        let last = block.clone() + "ab\n" + &"x\n".repeat(LINES - 1) + "y\n";
        let at = last.rfind('a').expect("the point");
        assert_eq!(unique(&last, at, at + 1), Some((at, last.len() - 1)));
    }

    #[test]
    fn a_function_of_proves_that_a_list_did_not_try_is_named() {
        let registry = r#"{"schema": 3, "specifications": [],
            "targets": [{"name": "t", "proves": ["a.rs#f", "a.rs#g"], "unclosed": ["a.rs#h"]}]}"#;
        let targets = registry::parse(registry).expect("a registry").targets;
        let untried = |functions: Option<&[&str]>| {
            let text = list("t", Some(Category::NoTheorem), Some("No theorem."));
            let mut list: List = serde_json::from_str(&text).expect("a list");
            list.survivors[0].function = "a.rs#h".into();
            let functions = functions.map(|keys| keys.iter().map(|key| key.to_string()));
            list.functions = functions.map(BTreeSet::from_iter);
            let text = serde_json::to_string(&list).expect("JSON");
            assert_eq!(text.contains("functions"), list.functions.is_some());
            let tree = Tree::from_files(&[("verification/mutants/t.json", &text)]);
            // Neither is a problem, nor is a survivor of an unclosed function.
            let (problems, _, left) = list_problems(&tree, &Layout::PRODUCTION, &targets);
            assert_eq!(problems, Vec::<String>::new());
            left
        };
        let named = "functions of proves that the list of t did not try: a.rs#g";
        assert_eq!(untried(Some(&["a.rs#f"])), [named]);
        assert_eq!(untried(Some(&["a.rs#f", "a.rs#g"])), Vec::<String>::new());
        // A list of before the functions were recorded.
        let silent = "the list of t does not record which functions it tried";
        assert_eq!(untried(None), [silent]);
    }

    /// A run `run` of a list of survivors, of the CI run `run_id`, with
    /// `operators` and `part`, and a receipt of its own, [`receipt_of`].
    fn run(run: &str, operators: &[&str], part: Option<&str>, run_id: &str) -> Run {
        Run {
            run: run.into(),
            run_id: Some(run_id.into()),
            operators: Vec::from_iter(operators.iter().map(|op| op.to_string())),
            part: part.map(str::to_string),
            receipt_sha256: receipt_of(run),
            ..Run::default()
        }
    }

    /// The SHA-256 of the receipt of the run `run` of [`run`].
    fn receipt_of(run: &str) -> String {
        run.repeat(64)
    }

    /// A list of `target` with one survivor of class `class` and `reason`.
    fn list(target: &str, class: Option<Category>, reason: Option<&str>) -> String {
        let survivor = Survivor {
            point: "kernel/src/lib.rs:5:22".into(),
            operator: "arithmetic".into(),
            find: "used + cost".into(),
            replace: "used - cost".into(),
            function: "kernel/src/lib.rs#Table::charge".into(),
            receipt_sha256: receipt_of("r"),
            class,
            reason: reason.map(str::to_string),
        };
        let list = List {
            schema: SCHEMA,
            target: target.into(),
            operators: vec!["arithmetic".into()],
            runs: vec![Run {
                generated: 1,
                ..run("r", &["arithmetic"], None, "1")
            }],
            generated: 1,
            survivors: vec![survivor],
            ..List::default()
        };
        serde_json::to_string_pretty(&list).expect("JSON")
    }

    /// An untranslated mutant of the run `r` of [`list`], for `reason`.
    fn untranslated(reason: &str) -> Untranslated {
        Untranslated {
            point: "kernel/src/lib.rs:5:15".into(),
            operator: "arithmetic".into(),
            find: "used + cost".into(),
            replace: "used - cost".into(),
            receipt_sha256: Some(receipt_of("r")),
            reason: reason.into(),
        }
    }

    #[test]
    fn a_list_whose_counts_or_untranslated_mutants_do_not_hold_fails_the_check() {
        let at = "the untranslated mutant at kernel/src/lib.rs:5:15";
        let with = |mutant: Untranslated| {
            checked(|list| {
                (list.generated, list.runs[0].generated) = (2, 2);
                list.untranslated.push(mutant);
            })
        };
        assert_eq!(
            with(untranslated("extraction: not complete: x")),
            Vec::<String>::new()
        );
        let sum = checked(|list| list.killed = 1);
        assert_eq!(
            sum,
            ["1 generated, 2 killed, survived, not built or untranslated"]
        );
        let reason = format!("{at} has no reason that starts with extraction or generated build");
        for blank in [
            " ",
            "inconclusive, the build did not fail in the proofs alone: x",
        ] {
            assert_eq!(with(untranslated(blank)), [reason.as_str()]);
        }
        let mut other = untranslated("generated build: x");
        other.receipt_sha256 = Some(receipt_of("s"));
        assert_eq!(with(other), [format!("{at} is of no run of the list")]);
        let mut other = untranslated("generated build: x");
        other.operator = "literal".into();
        let operator = format!("{at} is of an operator that its run did not take");
        assert_eq!(with(other), [operator]);
        // A list of schema 2, which has no untranslated mutants, is refused.
        assert_eq!(
            checked(|list| list.schema = 2),
            ["schema 2 where 3 is expected"]
        );
        let text = list("t", Some(Category::Equivalent), Some("Same meaning."));
        let mut value: serde_json::Value = serde_json::from_str(&text).expect("JSON");
        value
            .as_object_mut()
            .expect("an object")
            .remove("untranslated");
        let tree = Tree::from_files(&[("verification/mutants/t.json", &value.to_string())]);
        let registry = r#"{"schema": 3, "specifications": [], "targets": [{"name": "t"}]}"#;
        let targets = registry::parse(registry).expect("a registry").targets;
        let problems = list_problems(&tree, &Layout::PRODUCTION, &targets).0;
        assert!(
            problems[0].contains("missing field `untranslated`"),
            "{problems:?}"
        );
    }

    #[test]
    fn a_survivor_without_a_class_fails_the_check() {
        let registry = r#"{"schema": 3, "specifications": [], "targets": [{"name": "t"}]}"#;
        let targets = registry::parse(registry).expect("a registry").targets;
        let path = "verification/mutants/t.json";
        let check = |text: &str| {
            list_problems(
                &Tree::from_files(&[(path, text)]),
                &Layout::PRODUCTION,
                &targets,
            )
        };
        let (problems, ..) = check(&list("t", None, None));
        assert_eq!(
            problems,
            [format!(
                "{path}: the survivor at kernel/src/lib.rs:5:22 has no class"
            )]
        );
        let (problems, ..) = check(&list("t", Some(Category::MissingLemma), Some(" ")));
        assert_eq!(
            problems,
            [format!(
                "{path}: the survivor at kernel/src/lib.rs:5:22 has no reason"
            )]
        );
        let (problems, uncovered, _) = check(&list(
            "t",
            Some(Category::NoTheorem),
            Some("No theorem covers it."),
        ));
        assert!(problems.is_empty());
        assert_eq!(
            Vec::from_iter(uncovered),
            ["kernel/src/lib.rs#Table::charge"]
        );
        let lemma = list(
            "t",
            Some(Category::MissingLemma),
            Some("No lemma bounds it."),
        );
        let (problems, uncovered, _) = check(&lemma);
        assert_eq!((problems, uncovered), (Vec::new(), BTreeSet::new()));
        // A survivor in an unclosed function has no theorem.
        let registry = r#"{"schema": 3, "specifications": [],
            "targets": [{"name": "t", "unclosed": ["kernel/src/lib.rs#Table::charge"]}]}"#;
        let unclosed = registry::parse(registry).expect("a registry").targets;
        let tree = Tree::from_files(&[(path, &lemma)]);
        assert_eq!(
            list_problems(&tree, &Layout::PRODUCTION, &unclosed).0,
            [format!(
                "{path}: the survivor at kernel/src/lib.rs:5:22 is in an unclosed function, not no-theorem"
            )]
        );
        let (problems, ..) = check(&list(
            "u",
            Some(Category::Equivalent),
            Some("Same meaning."),
        ));
        assert_eq!(
            problems,
            [format!("{path}: not the list of a registered target")]
        );
        let (problems, ..) = check("{}");
        assert!(
            problems[0].starts_with(&format!("{path}: not a list of survivors: ")),
            "{problems:?}"
        );
    }

    /// The problems of the list of the target `t` with `runs`, their
    /// operators and a survivor of the run `survived`.
    fn runs_checked(mut runs: Vec<Run>, survived: &str) -> Vec<String> {
        if let Some(run) = runs.first_mut() {
            run.generated = 1;
        }
        let operators = BTreeSet::from_iter(runs.iter().flat_map(|run| run.operators.clone()));
        checked(|list| {
            list.survivors[0].receipt_sha256 = receipt_of(survived);
            (list.operators, list.runs) = (Vec::from_iter(operators), runs);
        })
    }

    /// The problems of the list of the target `t` of [`list`], with one
    /// survivor of class `equivalent`, as `change` changes it.
    fn checked(change: impl FnOnce(&mut List)) -> Vec<String> {
        let mut list: List = serde_json::from_str(&list(
            "t",
            Some(Category::Equivalent),
            Some("Same meaning."),
        ))
        .expect("a list");
        change(&mut list);
        let registry = r#"{"schema": 3, "specifications": [], "targets": [{"name": "t"}]}"#;
        let targets = registry::parse(registry).expect("a registry").targets;
        let text = serde_json::to_string(&list).expect("JSON");
        let tree = Tree::from_files(&[("verification/mutants/t.json", &text)]);
        let problems = list_problems(&tree, &Layout::PRODUCTION, &targets).0;
        let prefix = "verification/mutants/t.json: ";
        Vec::from_iter(
            problems
                .iter()
                .map(|p| p.strip_prefix(prefix).unwrap_or(p).to_string()),
        )
    }

    /// The problem of the runs of `operator` with the parts `parts`, `k` of them.
    fn uncovered(operator: &str, k: usize, parts: &str) -> String {
        format!(
            "the runs of the operator {operator} are neither one without a part nor its parts 1/{k} to {k}/{k} alone: {parts}"
        )
    }

    #[test]
    fn the_runs_of_a_list_of_survivors_take_each_operator_whole_or_in_all_its_parts() {
        // One run of several operators and the parts of another, of one CI run.
        let runs = vec![
            run("a", &["ordering", "equality"], None, "1"),
            run("b", &["literal"], Some("2/3"), "1"),
            run("c", &["literal"], Some("1/3"), "1"),
            run("d", &["literal"], Some("3/3"), "1"),
        ];
        assert_eq!(runs_checked(runs.clone(), "c"), Vec::<String>::new());
        assert_eq!(runs_checked(runs[..1].to_vec(), "a"), Vec::<String>::new());
        // A survivor of no run of the list.
        assert_eq!(
            runs_checked(runs, "e"),
            ["the survivor at kernel/src/lib.rs:5:22 is of no run of the list"]
        );
        // A part that takes two operators, and a list without runs.
        let two = vec![run("a", &["ordering", "literal"], Some("1/1"), "1")];
        assert_eq!(
            runs_checked(two, "a"),
            [
                uncovered("literal", 1, "1/1"),
                uncovered("ordering", 1, "1/1")
            ]
        );
        assert_eq!(
            runs_checked(Vec::new(), "a"),
            [
                "its runs are of 0 CI runs, not one",
                "1 generated, its runs 0",
                "the survivor at kernel/src/lib.rs:5:22 is of no run of the list"
            ]
        );
    }

    #[test]
    fn two_runs_of_a_list_whose_intervals_meet_fail_the_check() {
        // The same interval twice, and the whole operator beside one of its
        // parts.
        let twice = vec![
            run("a", &["literal"], Some("1/2"), "1"),
            run("b", &["literal"], Some("1/2"), "1"),
        ];
        assert_eq!(
            runs_checked(twice, "a"),
            [uncovered("literal", 2, "1/2, 1/2")]
        );
        let both = vec![
            run("a", &["literal", "method"], None, "1"),
            run("b", &["literal"], Some("1/1"), "1"),
        ];
        assert_eq!(
            runs_checked(both, "a"),
            [uncovered("literal", 2, "none, 1/1")]
        );
        let whole = vec![
            run("a", &["literal"], None, "1"),
            run("b", &["literal"], None, "1"),
        ];
        assert_eq!(
            runs_checked(whole, "a"),
            [uncovered("literal", 2, "none, none")]
        );
    }

    #[test]
    fn a_list_whose_runs_miss_an_interval_fails_the_check() {
        let missing = vec![
            run("a", &["literal"], Some("1/3"), "1"),
            run("b", &["literal"], Some("3/3"), "1"),
        ];
        assert_eq!(
            runs_checked(missing, "a"),
            [uncovered("literal", 2, "1/3, 3/3")]
        );
        let alone = vec![run("a", &["literal"], Some("2/2"), "1")];
        assert_eq!(runs_checked(alone, "a"), [uncovered("literal", 1, "2/2")]);
        // An operator of the list that none of its runs took.
        let none = checked(|list| list.operators.push("method".into()));
        assert_eq!(none, ["its operators are not those of its runs"]);
    }

    #[test]
    fn two_runs_of_a_list_with_the_same_receipt_fail_the_check() {
        // Two jobs whose run directories have the same name, and their
        // survivors, are told apart by their receipts.
        let mut runs = vec![
            run("a", &["literal"], Some("1/2"), "1"),
            run("a", &["literal"], Some("2/2"), "1"),
        ];
        runs[1].receipt_sha256 = receipt_of("b");
        assert_eq!(runs_checked(runs.clone(), "b"), Vec::<String>::new());
        runs[1].receipt_sha256 = receipt_of("a");
        assert_eq!(
            runs_checked(runs, "a"),
            ["two of its runs have the same receipt"]
        );
    }

    #[test]
    fn a_list_whose_number_of_mutants_is_not_that_of_its_runs_fails_the_check() {
        let sum = checked(|list| {
            (list.generated, list.killed) = (3, 2);
            list.runs[0].generated = 2;
        });
        assert_eq!(sum, ["3 generated, its runs 2"]);
        let more = checked(|list| {
            (list.generated, list.killed) = (3, 2);
            list.runs[0].generated = 1;
            list.runs.push(run("s", &["literal"], None, "1"));
            list.runs[1].generated = 2;
            list.operators.push("literal".into());
        });
        assert_eq!(more, Vec::<String>::new());
    }

    #[test]
    fn a_list_with_the_runs_of_two_ci_runs_fails_the_check() {
        let two = vec![
            run("a", &["literal"], Some("1/2"), "1"),
            run("b", &["literal"], Some("2/2"), "2"),
        ];
        assert_eq!(
            runs_checked(two, "a"),
            ["its runs are of 2 CI runs, not one"]
        );
        // A run outside CI is of no CI run, which is another.
        let mut local = run("b", &["literal"], Some("2/2"), "1");
        local.run_id = None;
        let runs = vec![run("a", &["literal"], Some("1/2"), "1"), local];
        assert_eq!(
            runs_checked(runs, "a"),
            ["its runs are of 2 CI runs, not one"]
        );
    }

    #[test]
    fn a_part_of_an_operator_takes_its_interval_of_the_mutants() {
        // The intervals of the parts of one operator meet nowhere and cover its
        // mutants, each from (i - 1) * n / k to i * n / k, rounded down.
        assert_eq!(interval(10, None), 0..10);
        assert_eq!(interval(10, Some((1, 3))), 0..3);
        assert_eq!(interval(10, Some((2, 3))), 3..6);
        assert_eq!(interval(10, Some((3, 3))), 6..10);
        assert_eq!(interval(2, Some((1, 4))), 0..0);
        for n in 0..40 {
            for k in 1..=registry::PARTS.0 {
                let ranges = Vec::from_iter((1..=k).map(|i| interval(n, Some((i, k)))));
                assert_eq!(ranges[0].start, 0);
                assert_eq!(ranges[k - 1].end, n);
                assert!(ranges.windows(2).all(|pair| pair[0].end == pair[1].start));
                let sizes = Vec::from_iter(ranges.iter().map(ExactSizeIterator::len));
                assert!(sizes.iter().max().unwrap_or(&0) - sizes.iter().min().unwrap_or(&0) <= 1);
            }
        }
        // The mutants of an operator are numbered by their places in their
        // file, not by the syntax tree, in which the `-` holds `a * b + a`:
        // the first of three parts takes the `*`.
        let registry = serde_json::json!({"schema": 3, "specifications": [],
            "targets": [{"name": "t", "proves": [format!("{FILE}#f")]}]});
        let target = registry::parse(&registry.to_string()).expect("a registry");
        let source = "pub fn f(a: u32, b: u32) -> u32 {\n    a * b + a - b\n}\n";
        let read = |_: &str| Some(source.to_string());
        let generated = generate(&read, &target.targets[0], &names(&["arithmetic"]));
        let (mutants, ..) = generated.expect("mutants");
        let points = Vec::from_iter(mutants.iter().map(|m| m.point.as_str()));
        let places = ["2:7", "2:11", "2:15"].map(|at| format!("{FILE}:{at}"));
        assert_eq!(points, places);
        let first = &mutants[interval(mutants.len(), Some((1, 3)))];
        assert_eq!(Vec::from_iter(first.iter().map(|m| &m.point)), [&places[0]]);
    }

    #[test]
    fn a_pipeline_stops_at_the_first_error_with_what_ran_so_far() {
        let (never, ready) = (|| false, |_: &&str| Ok(()));
        let (mut ran, prepared) = (Vec::new(), Mutex::new(Vec::new()));
        let result = pipeline(&["a", "b", "c"], never, ready, |&name, _| {
            ran.push(name);
            match name {
                "b" => Err(format!("{name}: No space left on device")),
                _ => Ok(()),
            }
        });
        assert_eq!(ran, ["a", "b"]);
        assert_eq!(result, Err("b: No space left on device".to_string()));
        // Every item runs in order when none fails, and no items run none.
        let mut ran = Vec::new();
        let result = pipeline(&["a", "c"], never, ready, |&name, _| {
            ran.push(name);
            Ok(())
        });
        assert_eq!((ran, result), (vec!["a", "c"], Ok(())));
        assert_eq!(
            pipeline(&[] as &[&str], never, ready, |_, _| Ok(())),
            Ok(())
        );
        // A preparation that fails is handed over, and nothing after it is
        // prepared.
        let prepare = |&name: &&'static str| {
            prepared.lock().expect("prepared").push(name);
            (name != "b")
                .then_some(())
                .ok_or(format!("cannot copy {name}"))
        };
        let mut ran = Vec::new();
        let result = pipeline(&["a", "b", "c"], never, prepare, |&name, ready| {
            ran.push(name);
            ready
        });
        assert_eq!(
            (ran, result),
            (vec!["a", "b"], Err("cannot copy b".to_string()))
        );
        assert_eq!(*prepared.lock().expect("prepared"), ["a", "b"]);
        // A run that goes on after a preparation that failed does not end as
        // if every item had run.
        let mut ran = Vec::new();
        let result = pipeline(&["a", "b", "c"], never, prepare, |&name, _| {
            ran.push(name);
            Ok(())
        });
        let none = "no mutant was prepared after a failed preparation".to_string();
        assert_eq!((ran, result), (vec!["a", "b"], Err(none)));
        // Once the run is told to stop, nothing more is prepared or run, and
        // it ends without an error.
        let stop = AtomicBool::new(false);
        prepared.lock().expect("prepared").clear();
        let record = |&name: &&'static str| {
            prepared.lock().expect("prepared").push(name);
            Ok::<_, String>(())
        };
        let mut ran = Vec::new();
        let stopped = || stop.load(Ordering::SeqCst);
        let result = pipeline(&["a", "b", "c"], stopped, record, |&name, _| {
            ran.push(name);
            stop.store(name == "a", Ordering::SeqCst);
            Ok(())
        });
        assert_eq!((ran, result), (vec!["a"], Ok(())));
        assert!(!prepared.lock().expect("prepared").contains(&"c"));
        // It may be told to stop while it waits for the next preparation:
        // the preparing thread then ends without one. That thread sets the
        // flag only once the run has looked at it before the second item.
        let (stop, looks, ahead) = (
            AtomicBool::new(false),
            AtomicUsize::new(0),
            AtomicUsize::new(0),
        );
        let run = std::thread::current().id();
        let stopped = || {
            if std::thread::current().id() == run {
                let stopped = stop.load(Ordering::SeqCst);
                looks.fetch_add(1, Ordering::SeqCst);
                return stopped;
            }
            if ahead.fetch_add(1, Ordering::SeqCst) == 0 {
                return false;
            }
            let looked = || looks.load(Ordering::SeqCst) == 2;
            fixture::wait_until(looked, "the run never looked before the second item");
            stop.store(true, Ordering::SeqCst);
            true
        };
        let mut ran = Vec::new();
        let result = pipeline(&["a", "b", "c"], stopped, ready, |&name, _| {
            ran.push(name);
            Ok(())
        });
        assert_eq!((ran, result), (vec!["a"], Ok(())));
    }

    #[test]
    fn a_worker_that_stops_at_an_error_stops_the_others_before_their_next_item() {
        // Of two workers, the first takes a and c, and the second b and d.
        // b fails once a runs, which waits for it, while d is prepared. The
        // preparation of a starts before that of b ends: one that started
        // later could wait for that of d, which waits for b.
        let (failed, ran) = (AtomicBool::new(false), Mutex::new(Vec::new()));
        let (prepares, runs) = (AtomicBool::new(false), AtomicBool::new(false));
        let has_failed = || fixture::wait_until(|| failed.load(Ordering::SeqCst), "b never failed");
        let prepare = |&name: &&str| {
            match name {
                "a" => prepares.store(true, Ordering::SeqCst),
                "b" => fixture::wait_until(|| prepares.load(Ordering::SeqCst), "a never prepared"),
                "d" => has_failed(),
                _ => {}
            }
            Ok(())
        };
        let finish = |&name: &&'static str, ready: Result<(), String>| {
            if name == "a" {
                runs.store(true, Ordering::SeqCst);
                has_failed();
            } else if name == "b" {
                fixture::wait_until(|| runs.load(Ordering::SeqCst), "a never ran");
                return Err(format!("cannot copy {name}"));
            }
            ready?;
            ran.lock().expect("ran").push(name);
            Ok(())
        };
        let result = workers_of(2, &failed, &["a", "b", "c", "d"], &prepare, &finish);
        assert_eq!(result, Err("cannot copy b".to_string()));
        assert_eq!(*ran.lock().expect("ran"), ["a"]);
        // Without an error each item runs on its worker, and a worker that
        // panics stops the run.
        let failed = AtomicBool::new(false);
        let ok = |_: &&str| Ok(());
        let finish = |&name: &&str, _| match name {
            "d" => panic!("asked to by the test"),
            _ => Ok(()),
        };
        assert_eq!(
            workers_of(3, &failed, &["a", "b", "c"], &ok, &finish),
            Ok(())
        );
        let result = workers_of(3, &failed, &["a", "b", "c", "d"], &ok, &finish);
        assert_eq!(result, Err("panicked: asked to by the test".to_string()));
    }

    #[test]
    fn at_most_two_preparations_or_one_beside_two_builds_are_under_way() {
        // What may start beside two workers that prepare, wait to build and
        // build as given.
        let may = |given: [[bool; 3]; 2], work| {
            let workers = given.map(|[prepares, prepared, builds]| Worker {
                prepares,
                prepared,
                builds,
            });
            may_start(&workers, work)
        };
        let (idle, prepares, builds) = (
            [false, false, false],
            [true, false, false],
            [false, false, true],
        );
        let (due, both) = ([false, true, false], [true, false, true]);
        let ahead = [false, true, true];
        for (given, preparation, build) in [
            ([idle, idle], true, true),
            ([prepares, idle], true, true),
            ([prepares, prepares], false, false),
            ([prepares, builds], false, true),
            ([builds, builds], true, true),
            ([both, builds], false, false),
            // A build that could start goes first, and one whose worker
            // still builds holds nothing up.
            ([due, idle], false, true),
            ([due, builds], false, true),
            ([ahead, idle], true, true),
            ([ahead, builds], true, true),
        ] {
            assert_eq!(may(given, Work::Preparation), preparation, "{given:?}");
            assert_eq!(may(given, Work::Build), build, "{given:?}");
        }
        // The runs of eight mutants on the two workers. The first two
        // preparations wait for each other, and the first two builds for a
        // preparation beside both and then for the other one, which only the
        // end of the first lets start.
        let (now, seen) = (Mutex::new((0, 0)), Mutex::new(BTreeSet::new()));
        let change = |preparations: isize, builds: isize| {
            let mut now = now.lock().expect("now");
            *now = (now.0 + preparations, now.1 + builds);
            seen.lock().expect("seen").insert(*now);
        };
        let sees = |both| {
            let has = || seen.lock().expect("seen").contains(&both);
            fixture::wait_until(has, &format!("never {both:?} under way"));
        };
        let (built, begun) = (Mutex::new(Vec::new()), AtomicUsize::new(0));
        let prepare = |&item: &usize| {
            change(1, 0);
            begun.fetch_add(1, Ordering::SeqCst);
            if item < merge::WORKERS {
                sees((2, 0));
            } else {
                // The build of the mutant before it on its worker started.
                let before = item - merge::WORKERS;
                let started = || built.lock().expect("built").contains(&before);
                fixture::wait_until(started, &format!("{item} went before {before}"));
            }
            change(-1, 0);
            Ok(item)
        };
        let finish = |&item: &usize, prepared: Result<usize, String>| {
            change(0, 1);
            built.lock().expect("built").push(prepared?);
            if item < merge::WORKERS {
                sees((1, 2));
                let both = || begun.load(Ordering::SeqCst) >= 2 * merge::WORKERS;
                fixture::wait_until(both, "the end of a preparation let none start");
            }
            change(0, -1);
            Ok(())
        };
        let items = Vec::from_iter(0..8);
        assert_eq!(workers(&items, prepare, finish), Ok(()));
        let mut built = built.into_inner().expect("built");
        built.sort_unstable();
        assert_eq!(built, items);
        let seen = seen.into_inner().expect("seen");
        let allowed = |&(preparations, builds): &(isize, isize)| {
            builds <= 2 && (preparations <= 1 || (preparations, builds) == (2, 0))
        };
        assert!(seen.iter().all(allowed), "{seen:?}");
        // The first two preparations wait for each other. Beside the first
        // two builds one of the next two preparations is under way, and the
        // other waits; it never starts once a build has failed.
        let (failed, prepared) = (AtomicBool::new(false), Mutex::new(Vec::new()));
        let has_failed = || fixture::wait_until(|| failed.load(Ordering::SeqCst), "no failure");
        let begun = |count: usize| {
            let has = || prepared.lock().expect("prepared").len() >= count;
            fixture::wait_until(has, &format!("no {count} preparations begun"));
        };
        let prepare = |&item: &usize| {
            prepared.lock().expect("prepared").push(item);
            match item {
                0 | 1 => begun(2),
                _ => has_failed(),
            }
            Ok(())
        };
        let finish = |&item: &usize, _: Result<(), String>| {
            begun(3);
            if item == 1 {
                return Err("the build failed".to_string());
            }
            has_failed();
            Ok(())
        };
        let result = workers_of(2, &failed, &[0, 1, 2, 3], &prepare, &finish);
        assert_eq!(result, Err("the build failed".to_string()));
        assert_eq!(prepared.into_inner().expect("prepared").len(), 3);
        // Nothing builds the mutant whose preparation panics, so the next
        // preparation of the other worker waits for good unless the end of
        // this worker wakes it. That takes the right moment, which the
        // rounds look for.
        for round in 0..200 {
            let prepare = |&item: &usize| {
                assert!(item > 0, "asked to by the test");
                std::thread::sleep(Duration::from_micros(round));
                Ok(())
            };
            let result = workers(&items, prepare, |_, ready: Result<(), String>| ready);
            let panicked = "panicked: a scoped thread panicked".to_string();
            assert_eq!(result, Err(panicked));
        }
    }

    #[test]
    fn the_units_of_the_mutants_share_the_budget_of_their_target() {
        assert_eq!(unit("t", "m"), "target/t/mutant/m");
        assert_eq!(owner(&unit("t", "m")), "target/t");
        assert_eq!(owner("target/t"), "target/t");
        assert_eq!(owner(&generated_unit("t")), "mutants/t");
        let fixture = Fixture::new("units");
        register(&fixture, &two_targets(1_800, 31));
        let target = registry::parse(
            &fs::read_to_string(fixture.root().join("verification/targets.json"))
                .expect("the registry"),
        )
        .expect("a registry");
        assert!(units(&target.targets[0], false).is_empty());
        assert_eq!(units(&target.targets[0], true), ["mutants/t"]);
    }

    #[test]
    fn the_limits_of_the_workflows_cover_the_deadlines_of_their_gates_and_receipts() {
        use crate::formal::merge::{EXTRACTION_MARGIN, SHARD_LIMIT, SHARD_MARGIN};
        use crate::formal::run::{GATE_BUDGET, RECEIPT_MARGIN};
        use yaml_rust2::{Yaml, YamlLoader};
        let minutes = |seconds: u64| seconds.div_ceil(60);
        let (gate, margin) = (GATE_BUDGET.as_secs(), RECEIPT_MARGIN.as_secs());
        let (extraction, shard_margin) = (EXTRACTION_MARGIN.as_secs(), SHARD_MARGIN.as_secs());
        // `formal.yml` computes them from these numbers, which are those of
        // xtask.
        let formal = include_str!("../../../.github/workflows/formal.yml");
        for (name, value) in [
            ("shard_margin", shard_margin),
            ("receipt_margin", margin),
            ("shard_limit", SHARD_LIMIT.as_secs()),
        ] {
            let line = format!("{name}={value}\n");
            assert!(formal.contains(&line), "{line}");
        }
        // With these lines, which give each part of a target, and a planned
        // target that a pull request affects run alone with the budgets of
        // its parts, the minutes of its budget and margins, as
        // `merge::shards` and `merge::budget_problems` group and check them,
        // and the parts that the registry allows a target.
        let budget = registry::BUDGET;
        let default = format!(
            "| {{name, budgets: (if (.parts // []) == [] then [.budget // {budget}] else [.parts[] | .budget // {budget}] end)}}]"
        );
        let (most, sum) = registry::PARTS;
        let split = format!(
            r#"split=$(jq -r '[.targets[] | select((.parts // [] | length) > {most} or ([.parts[]? | .budget // {budget}] | add // 0) > {sum}) | .name] | join(" ")' "$registry")"#
        );
        for line in [
            r#"jq -e 'all(.targets[]; .name | test("^[a-z0-9][a-z0-9-]*$"))' "$registry" > /dev/null"#,
            split.as_str(),
            r#"jq -c --arg state "$1" --argjson names "$2" '"#,
            r#"[.targets[] | select((.state // "formal") == $state and ($names == null or (.name | IN($names[]))))"#,
            default.as_str(),
            r#"| group_by(.name) | map({name: .[0].name, budgets: (map(.budgets) | transpose | map(add))})' \"#,
            r#"jq -c --argjson margin "$((shard_margin + receipt_margin))" \"#,
            r"'map(.step = ((.budget + $margin + 59) / 60 | floor) + 2 | .job = 15 + .step + 3)'",
            r#"shards=$(rows formal null | jq -c '[.[] | .name as $target | .budgets | to_entries[] | (.key + 1) as $i"#,
            r#"| {name: "\($target)/\($i)", budget: .value, part: "target/\($target)/\($i)", key: "target-\($target)-\($i)"}]' | limits)"#,
            r#"lanes=$(jq -c --argjson margin "$((shard_margin + extraction_margin + receipt_margin))" '"#,
            r#"[.lanes[] | {name, budget: (.budget // 2400), part: "lane/\(.name)", key: "lane-\(.name)"}]"#,
            r"| map(.step = ((.budget + $margin + 59) / 60 | floor) + 2 | .job = 15 + .step + 37 + 3)' \",
            r#"scoped=$(rows planned "$SCOPED" | jq -c 'map({name, budget: (.budgets | add)})' | limits)"#,
            r#"over=$(jq -r --argjson limit "$shard_limit" \"#,
            r#"'[.[] | select(.budget > $limit) | .name] | join(" ")' <<< "$shards")"#,
            r#"long=$(jq -r '[.[] | select(.job > 360) | .name] | join(" ")' <<< "$scoped")"#,
            r#"echo "lanes=$lanes""#,
            r#"echo "shards=$shards""#,
            r#"echo "scoped=$scoped""#,
        ] {
            assert!(formal.lines().any(|l| l.trim_start() == line), "{line}");
        }
        // The qualification job has the step of the gate, the minutes of its
        // deadline and receipt and two more, 15 minutes before it and 3
        // after; a lane the step of its base run, of the shard margin, its
        // registered budget and the extraction margin, and that of its
        // comparator.
        let qualification = minutes(gate + margin) + 2;
        let comparator = minutes(crate::formal::comparator::BUDGET.as_secs() + margin) + 2;
        let qualification_job = 15 + qualification + 3;
        assert_eq!(
            (qualification, comparator, qualification_job),
            (127, 37, 145)
        );
        let lane = |budget: u64| {
            let step = minutes(shard_margin + budget + extraction + margin) + 2;
            (step, 15 + step + comparator + 3)
        };
        assert_eq!(lane(crate::formal::lanes::BUDGET), (62, 117));
        assert_eq!(lane(SHARD_LIMIT.as_secs() - extraction), (67, 122));
        let shard = |budget: u64| {
            let step = minutes(shard_margin + budget + margin) + 2;
            (step, 15 + step + 3)
        };
        assert_eq!(shard(SHARD_LIMIT.as_secs()), (67, 85));
        assert_eq!(shard(1_800), (42, 60));
        // The shard limit keeps every shard within a job of the hosted
        // runners.
        assert!(shard(SHARD_LIMIT.as_secs()).1 <= 360);
        // The qualification job has them written; the shards take theirs
        // from the job `formal limits`.
        let document = YamlLoader::load_from_str(formal).expect("YAML").remove(0);
        let jobs = &document["jobs"];
        let find_step = |job: &Yaml, key: &str, value: &str| {
            let steps = job["steps"].as_vec().expect("steps");
            let found = steps.iter().find(|s| s[key].as_str() == Some(value));
            found.cloned().expect(value)
        };
        let gate_job = &jobs["gate"];
        let number = |value: &Yaml| value.as_i64().and_then(|value| u64::try_from(value).ok());
        let limit = |step: &Yaml| number(&step["timeout-minutes"]);
        assert_eq!(limit(gate_job), Some(qualification_job));
        assert_eq!(
            limit(&find_step(gate_job, "id", "gate")),
            Some(qualification)
        );
        assert!(
            gate_job["steps"]
                .as_vec()
                .expect("steps")
                .iter()
                .all(|s| s["id"].as_str() != Some("comparator"))
        );
        assert_eq!(
            limit(&find_step(&jobs["lane"], "id", "comparator")),
            Some(comparator)
        );
        let outputs = jobs["limits"]["outputs"].as_hash().expect("the outputs");
        let outputs = Vec::from_iter(
            outputs
                .iter()
                .map(|(name, value)| (name.as_str(), value.as_str())),
        );
        assert_eq!(
            outputs,
            [
                (Some("lanes"), Some("${{ steps.limits.outputs.lanes }}")),
                (Some("shards"), Some("${{ steps.limits.outputs.shards }}")),
                (Some("scoped"), Some("${{ steps.limits.outputs.scoped }}")),
                (Some("mutants"), Some("${{ steps.limits.outputs.mutants }}")),
            ]
        );
        for (key, rows) in [("lane", "lanes"), ("shard", "shards"), ("scoped", "scoped")] {
            let job = &jobs[key];
            let include = format!("${{{{ fromJSON(needs.limits.outputs.{rows}) }}}}");
            let matrix = &job["strategy"]["matrix"]["include"];
            assert_eq!(matrix.as_str(), Some(include.as_str()));
            assert_eq!(job["strategy"]["fail-fast"].as_bool(), Some(false));
            assert_eq!(job["timeout-minutes"].as_str(), Some("${{ matrix.job }}"));
            let run = find_step(job, "id", key);
            assert_eq!(run["timeout-minutes"].as_str(), Some("${{ matrix.step }}"));
            let script = run["run"].as_str().expect("the script");
            assert!(script.contains("limit=$(( (STEP - 2) * 60 ))s"), "{script}");
            assert!(
                script.contains(r#"deadline.sh --stop-commands "$limit" 1m"#),
                "{script}"
            );
        }
        let deadline = minutes(RUN_BUDGET.as_secs() + margin);
        // `formal.yml` runs it with the same deadline, in a step two minutes
        // longer and a job 20 minutes longer than the step.
        let job = &jobs["mutants"];
        assert!(formal.contains(&format!("deadline.sh --stop-commands {deadline}m 1m")));
        assert_eq!(limit(&find_step(job, "id", "mutants")), Some(deadline + 2));
        assert_eq!(limit(job), Some(deadline + 22));
    }
}
