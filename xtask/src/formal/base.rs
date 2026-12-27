//! The base round of `cargo xtask formal run`, as "Base round" in
//! `docs/formal-verification.md` describes it: the hand-written Lean of a
//! part of the snapshot, a lane or the qualification job with the generated
//! modules of the proof cases of the qualification, or all of it in a run
//! without a part, built in a stage of its own from a generated root module,
//! audited, replayed by `leanchecker --fresh` and counted in heartbeats.
//! Its units are `base`, or `base/lane/<name>` in a lane, one for each proved
//! statement of `statements.json` of the part and, except in a lane, that of
//! the premises. In the qualification job and in a lane it leaves out what the
//! waivers that hold leave out.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;
use std::time::Duration;

use serde::{Deserialize, Serialize};

use super::Layout;
use super::guard::{self, State, Statement, Statements};
use super::lanes::{self, Home, Homes};
use super::lean::{self, Item, Kind, Sources};
use super::outcome::{Class, Site, Status};
use super::paths::Files;
use super::process::{self, Ran};
use super::qualify::{self, conclusion, lake};
use super::receipt::{Command, Role};
use super::registry::{self, Target, declared_axioms};
use super::run::{self, Gate, Phase, Request};
use super::toolchain::sha256;
use super::{inventory, merge, premises, waiver};
use crate::repo::{Entry, Tree};

/// The name of the phase, and the first part of the name of its units.
pub const PHASE: &str = "base";

/// The program that the audit runs after its own, with names for `MODULES`:
/// the public constants of these modules, which a merge compares, each with
/// its kind and the hash of its type with its universe parameters.
const NAMES: &str = "
open Lean in
run_cmd do
  let env ← getEnv
  let mine : Array Name := #[MODULES]
  for (module, data) in env.header.moduleNames.zip env.header.moduleData do
    unless mine.contains module do continue
    for decl in data.constNames, info in data.constants do
      unless isPrivateName decl || decl.isInternalDetail do
        let kind := if info.isTheorem then \"theorem\" else \"other\"
        let params := \",\".intercalate (info.levelParams.map toString)
        logInfo m!\"kalyx-name {decl} {kind} {info.type.hash}[{params}]\"
";

/// The record of the base round in the receipt: the registries, the
/// statement hash, the modules that the root imports, those whose messages
/// decide a failed build and those built without `--wfail`, each audited or
/// registered theorem, `leanchecker`, the heartbeats and the problems.
#[derive(Debug, Clone, Default, PartialEq, Serialize, Deserialize)]
pub struct Record {
    pub statements_sha256: String,
    pub axioms_sha256: String,
    pub tcb_sha256: String,
    pub statement_hash: Hash,
    pub modules: Vec<String>,
    pub own: Vec<String>,
    pub planned: Vec<String>,
    pub theorems: BTreeMap<String, Theorem>,
    pub leanchecker: Leanchecker,
    pub heartbeats: Heartbeats,
    pub problems: Vec<String>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Hash {
    pub recorded: String,
    pub computed: String,
}

/// A theorem: its axioms when it was audited, and its conclusion.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Theorem {
    pub module: String,
    pub kind: Kind,
    pub state: Option<State>,
    pub axioms: Option<Vec<String>>,
    pub status: Status,
    pub problems: Vec<String>,
}

/// The replay: its versions, mode, prefixes and module, seconds, and the largest
/// resident set of a process collected by its end, its own when it grew then.
#[derive(Debug, Clone, Default, PartialEq, Serialize, Deserialize)]
pub struct Leanchecker {
    pub version: Option<String>,
    pub sha256: String,
    pub mode: String,
    pub prefixes: Vec<String>,
    pub module: String,
    pub seconds: f64,
    pub max_rss: Option<u64>,
    pub max_rss_own: bool,
}

/// The heartbeats of each theorem, and why a file or a theorem has none.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Heartbeats {
    pub method: String,
    pub counts: BTreeMap<String, u64>,
    pub missing: BTreeMap<String, String>,
}

/// The unit of the statement that `theorem` proves.
pub fn unit(theorem: &str) -> String {
    format!("{PHASE}/{theorem}")
}

/// The unit of the base round of the part `shard`: `base/lane/<name>` in a
/// lane, and `base` otherwise.
pub fn unit_of(shard: Option<&str>) -> String {
    let lane = shard.filter(|shard| merge::lane(shard).is_some());
    lane.map_or(PHASE.to_string(), |lane| format!("{PHASE}/{lane}"))
}

/// The lanes of `layout` in `dir`, a checkout or an export.
pub fn lanes(dir: &Path, layout: &Layout) -> Result<Vec<lanes::Lane>, String> {
    let lanes = lanes::parse(&read(&dir.join(layout.lanes))?);
    let at = |error| format!("{}: {error}", layout.lanes);
    Ok(lanes.map_err(at)?.lanes)
}

/// The homes of the hand-written `modules` of `layout`, by name, as
/// [`inventory::homes`] gives them for their files.
pub fn homes(layout: &Layout, modules: impl IntoIterator<Item = String>) -> Homes {
    let mut tree = Tree::default();
    for module in modules {
        let file = format!("{}/{}", layout.project, lean::module_file(&module));
        tree.insert(&file, Entry::File(Vec::new()));
    }
    inventory::homes(&tree, layout)
}

/// The part whose base round holds the hand-written `module` of `home`
/// among `lanes`: the qualification job, the lane of its component or the
/// lane that lists it, or none.
pub fn part_of(lanes: &[lanes::Lane], module: &str, home: Option<&Home>) -> Option<String> {
    let lane = match home? {
        Home::Qualification => return Some(qualify::PHASE.to_string()),
        Home::Component(component) => lanes.iter().find(|l| l.components.contains(component)),
        Home::Shared => lanes.iter().find(|l| l.modules.iter().any(|m| m == module)),
    };
    lane.map(|lane| format!("lane/{}", lane.name))
}

/// Whether the part `shard` holds what `part` names: every module in a run
/// without a part, and otherwise those of the part alone, so that a module of
/// no lane is in no part.
fn holds(shard: Option<&str>, part: Option<String>) -> bool {
    shard.is_none_or(|shard| part.as_deref() == Some(shard))
}

/// The base round of the part `shard`, with the statements of
/// `statements.json` and the lanes of the checkout `root`, which is clean at
/// the start of the run, for its units. The phase stops when a file cannot be
/// read, or when `statements.json` differs from the export's.
pub fn phase<'a>(root: &Path, layout: &'a Layout, shard: Option<&str>) -> Phase<'a> {
    let path = layout.statements;
    let read = read(&root.join(path))
        .and_then(|text| Ok((guard::load_statements(&text, layout)?, text)))
        .map_err(|error| format!("cannot read {path}: {error}"));
    let lanes = shard.map_or(Ok(Vec::new()), |_| lanes(root, layout));
    let all = read.iter().flat_map(|(file, _)| &file.statements);
    let homes = homes(layout, all.clone().map(|s| s.module.clone()));
    let held = lanes.as_deref().unwrap_or_default();
    let part = |s: &Statement| part_of(held, &s.module, homes.get(&s.module));
    let mine = Vec::from_iter(all.filter(|s| holds(shard, part(s))).cloned());
    let proved = mine.iter().filter(|s| s.state == State::Proved);
    let global = shard.and_then(merge::lane).is_none();
    let units = [unit_of(shard)].into_iter();
    let units = units.chain(global.then(|| premises::UNIT.to_string()));
    let shard = shard.map(str::to_string);
    Phase {
        name: PHASE.to_string(),
        budget: Duration::from_secs(3_600),
        units: units.chain(proved.map(|s| unit(&s.theorem))).collect(),
        body: Box::new(move |gate| {
            let ((statements, text), lanes) = (read?, lanes?);
            round(gate, &statements, &mine, &text, (shard.as_deref(), &lanes))
        }),
    }
}

/// The text of `path`, or why it cannot be read.
pub fn read(path: &Path) -> Result<String, String> {
    fs::read_to_string(path).map_err(|error| format!("{}: {error}", path.display()))
}

/// Writes `text` to `path`, with its directories.
pub(super) fn write(path: &Path, text: &str) -> Result<(), String> {
    let at = |error: std::io::Error| format!("{}: {error}", path.display());
    fs::create_dir_all(path.parent().unwrap_or(path)).map_err(at)?;
    fs::write(path, text).map_err(at)
}

/// The hand-written module files of the Lake project among `tracked`, the
/// Lean files of the snapshot, as the export `source` holds them, by their
/// paths in the project: each one below the namespace that is no symbolic
/// link, names a Lean module and starts with `module`, which the stages of
/// the base round and of the targets hold. With the problems of the other
/// Lean files and those of the source rules with the trusted base `tcb`.
pub fn handwritten(
    layout: &Layout,
    source: &Path,
    tracked: &Files,
    tcb: &[Item],
) -> Result<(Vec<String>, Vec<String>), String> {
    let (mut files, mut problems) = (Vec::new(), Vec::new());
    let mine = format!("{}/", layout.namespace);
    for (path, entry) in tracked.iter().filter(|(path, _)| path.ends_with(".lean")) {
        let file = &path[layout.project.len() + 1..];
        if entry.mode == "120000" {
            problems.push(format!("{path} is a symbolic link"));
            continue;
        }
        let text = read(&source.join(path))?;
        problems.extend(lean::source_problems(path, &text, tcb, layout));
        let named = qualify::is_module(&file.trim_end_matches(".lean").replace('/', "."));
        problems.extend((!named).then(|| format!("{path} does not name a Lean module")));
        if named && guard::header_imports(&lean::tokens(&text)).0 && file.starts_with(&mine) {
            files.push(file.to_string());
        }
    }
    Ok((files, problems))
}

/// The header imports of the Lean file `path`.
pub(super) fn header(path: &Path) -> Result<Vec<String>, String> {
    Ok(guard::header_imports(&lean::tokens(&read(path)?)).1)
}

/// The targets of `targets` whose generated modules, `<generated>.<module>.`
/// and a file, `imports` names, by name.
pub(super) fn generating(
    layout: &Layout,
    imports: &[String],
    targets: &[Target],
) -> BTreeSet<String> {
    let of = |import: &String| {
        let (prefix, _) = import.rsplit_once('.')?;
        let module = prefix.strip_prefix(&format!("{}.", layout.generated))?;
        (targets.iter()).find(|target| target.module.as_deref() == Some(module))
    };
    let names = imports.iter().filter_map(of);
    BTreeSet::from_iter(names.map(|target| target.name.clone()))
}

/// The planned targets of `targets` whose generated modules a Lean file below
/// the namespace of the Lake project in `dir`, a checkout or an export,
/// imports, by name; links are not followed.
pub fn planned_imports(
    dir: &Path,
    layout: &Layout,
    targets: &[Target],
) -> Result<BTreeSet<String>, String> {
    let mine = dir.join(layout.project).join(layout.namespace);
    let mut found = BTreeSet::new();
    let planned = (targets.iter()).filter(|t| t.state == registry::State::Planned);
    let planned = Vec::from_iter(planned.cloned());
    if !mine.is_dir() {
        return Ok(found);
    }
    for entry in walkdir::WalkDir::new(&mine) {
        let entry = entry.map_err(|error| format!("cannot list {}: {error}", mine.display()))?;
        if entry.file_type().is_file() && entry.path().extension().is_some_and(|e| e == "lean") {
            found.extend(generating(layout, &header(entry.path())?, &planned));
        }
    }
    Ok(found)
}

/// The target of `targets` whose generated modules each hand-written module
/// reaches alone, directly or through the hand-written modules that it
/// imports, by module, from the `imports` of each.
pub(super) fn owners(
    layout: &Layout,
    imports: &BTreeMap<String, Vec<String>>,
    targets: &[Target],
) -> BTreeMap<String, String> {
    let own = |(module, header): (&String, &Vec<String>)| {
        (module.clone(), generating(layout, header, targets))
    };
    let mut reach = BTreeMap::from_iter(imports.iter().map(own));
    // Each pass adds the targets of the imported modules, until none is added.
    loop {
        let before = reach.clone();
        for (module, header) in imports {
            let of = (header.iter())
                .filter_map(|i| before.get(i))
                .flatten()
                .cloned();
            reach.get_mut(module).expect("each module").extend(of);
        }
        if reach == before {
            break;
        }
    }
    let alone = |(module, found): (String, BTreeSet<String>)| {
        let [target] = <[String; 1]>::try_from(Vec::from_iter(found)).ok()?;
        Some((module, target))
    };
    reach.into_iter().filter_map(alone).collect()
}

/// Runs `request` as a command of the unit of the round whose files `read`
/// reads, unless `stop` says why it does not start; a command that did not
/// end by itself stops the later ones.
fn step<T>(
    gate: &mut Gate,
    stop: &mut Option<String>,
    request: &Request,
    read: impl FnMut(&Ran) -> Result<T, String>,
) -> (Class, String, Option<T>) {
    let unit = unit_of(gate.receipt.shard.as_deref());
    if let Some(reason) = stop {
        gate.skip(&unit, request, reason);
        return (Class::NotRun, String::new(), None);
    }
    let (ran, verdict, value) = gate.run(&unit, request, read);
    if [Class::ToolFailure, Class::Budget, Class::NotRun].contains(&verdict.class) {
        *stop = Some(format!("{} before it did not finish", request.program));
    }
    let output = ran.map(|ran| ran.output).unwrap_or_default();
    (verdict.class, output, value)
}

/// Runs the base round of the part `shard` among `lanes` on `mine`, the
/// statements of the part among `statements`, read from the checkout as
/// `text`. An error is an internal error of the gate, which stops the phase.
fn round(
    gate: &mut Gate,
    statements: &Statements,
    mine: &[Statement],
    text: &str,
    (shard, lanes): (Option<&str>, &[lanes::Lane]),
) -> Result<(), String> {
    let (layout, source, work) = (*gate.layout(), gate.source(), gate.work().join(PHASE));
    let (round, global) = (unit_of(shard), shard.and_then(merge::lane).is_none());
    let input = |path: &str| read(&source.join(path));
    if input(layout.statements)? != text {
        let path = layout.statements;
        return Err(format!("{path} differs from the one read at the start"));
    }
    let (axioms, tcb) = (input(layout.axioms)?, input(layout.tcb)?);
    let mut sources = Sources::of(layout, &axioms, &tcb)?;
    let installation = gate.installation()?;
    // No command may write the library, with its packages, or Lean.
    let read_only = [installation.backend(), installation.lean_bin().join("..")];
    let listing = lean::listing(&read_only, None)?;
    let checker = installation.lean_bin().join("leanchecker");
    let checker = fs::read(&checker).map_err(|e| format!("{}: {e}", checker.display()))?;
    let mut record = Record {
        statements_sha256: sha256(text.as_bytes()),
        axioms_sha256: sha256(axioms.as_bytes()),
        tcb_sha256: sha256(tcb.as_bytes()),
        ..Record::default()
    };
    // The statement hash, and the file and source rules of the Lean files,
    // of which only module files named as modules reach the stage, which a
    // lane leaves to the qualification job.
    let commit = gate.receipt.commit.clone().unwrap_or_default();
    fs::create_dir_all(&work).map_err(|error| format!("{}: {error}", work.display()))?;
    let mut problems = Vec::new();
    let mut files = if !global {
        // A Lean file outside the namespaces rejects every round; read as an
        // empty module, a file is judged by its path alone.
        let (files, tracked) = merge::handwritten(gate)?;
        let listed = tracked.keys().filter(|path| path.ends_with(".lean"));
        let outside = |path: &String| lean::source_problems(path, "module", &[], &layout);
        problems.extend(listed.flat_map(outside));
        files
    } else {
        let (computed, tracked) = guard::statement_hash(gate, &commit, &layout, &work)?;
        let recorded = statements.hash.clone();
        if computed != recorded {
            let side = format!("the statement side of the snapshot is {computed}");
            problems.push(format!("{} records {recorded}, {side}", layout.statements));
        }
        record.statement_hash = Hash { recorded, computed };
        let (files, found) = handwritten(&layout, &source, &tracked, &sources.tcb)?;
        problems.extend(found);
        files
    };
    let (stage, export) = (work.join("stage"), source.join(layout.project));
    let pins = source.join(layout.root_project);
    let project = lean::create_stage(&export, &pins, &stage, &installation.backend())?;
    // What the waivers leave out, read here in the qualification job, and each
    // module that imports what is left out unless a formal target lists it.
    let text = input(layout.registry)?;
    let at = |e| format!("{}: {e}", layout.registry);
    let registered = registry::parse(&text).map_err(at)?.targets;
    if shard == Some(qualify::PHASE) {
        gate.waived = run::waive(gate, &registered)?.1;
    }
    let module = |file: &String| file.trim_end_matches(".lean").replace('/', ".");
    // The premises, compared in every hand-written module: no waiver covers
    // their unit.
    if global {
        let texts = premises::texts(&export, &files)?;
        let mut found = registry::premise_rules(&registered);
        let compared = premises::problems(&layout, &texts, &registered, &statements.statements);
        found.extend(compared);
        gate.conclude(premises::UNIT, conclusion(&found));
    }
    let mut left = gate.waived.clone();
    let waived = BTreeSet::from_iter(left.values().cloned());
    let formal = (registered.iter()).filter(|t| t.state == registry::State::Formal);
    let listed = formal.filter(|t| !waived.contains(&t.name));
    let listed = listed.flat_map(|t| t.proof_modules.clone());
    let (listed, mut imports) = (BTreeSet::from_iter(listed), Vec::new());
    for file in files.iter().filter(|file| !listed.contains(&module(file))) {
        let header = guard::header_imports(&lean::tokens(&read(&export.join(file))?));
        imports.push((module(file), header.1));
    }
    // A generated module is left out by the prefix of its target's modules.
    let found = |left: &waiver::LeftOut, (module, imports): &(String, Vec<String>)| {
        let of = |import: &String| {
            let prefix = format!("{}.", import.rsplit_once('.').unwrap_or_default().0);
            (left.get(import)).or(left.get(&prefix)).cloned()
        };
        let target = (imports.iter().find_map(of)).filter(|_| !left.contains_key(module));
        target.map(|target| (module.clone(), target))
    };
    while let Some((module, target)) = imports.iter().find_map(|entry| found(&left, entry)) {
        left.insert(module, target);
    }
    // The hand-written modules of the part, those left out included, which
    // the root imports but those left out.
    let homes = homes(&layout, files.iter().map(module));
    let ours = |m: &String| holds(shard, part_of(lanes, m, homes.get(m)));
    let mut held = gate.receipt.lane.clone().unwrap_or_default();
    held.modules = Vec::from_iter(files.iter().map(module).filter(ours));
    let ours = |(m, _): &(&String, &String)| held.modules.contains(m);
    let left_out = left.iter().filter(ours);
    held.left_out = BTreeMap::from_iter(left_out.map(|(m, t)| (m.clone(), t.clone())));
    if shard == Some(qualify::PHASE) {
        let home = |home: &Home| match home {
            Home::Component(component) => component.clone(),
            other => format!("{other:?}").to_lowercase(),
        };
        let listed = homes.iter().map(|(module, h)| (module.clone(), home(h)));
        (gate.receipt.handwritten, held.name) = (Some(listed.collect()), qualify::PHASE.into());
        gate.receipt.left_out = Some(left.clone());
    }
    files.retain(|file| !left.contains_key(&module(file)));
    let rooted = files.iter().map(module);
    let mut rooted = BTreeSet::from_iter(rooted.filter(|m| held.modules.contains(m)));
    let (waived, kept): (Vec<Statement>, Vec<Statement>) =
        (mine.iter().cloned()).partition(|s| left.contains_key(&s.module));
    for file in &files {
        lean::copy_into(&export, &project, file)?;
    }
    gate.handwritten.clone_from(&files);
    // The generated modules of each proof case whose generated code built,
    // and the declarations of the case by its proof and external modules,
    // when its proofs are in this project.
    let (mut cases, mut missing) = (BTreeMap::new(), Vec::new());
    let qualification = gate.receipt.qualification.clone().unwrap_or_default();
    let here = layout.project == layout.root_project && global;
    for case in qualify::load_cases(&input(layout.cases)?, &layout)?
        .into_iter()
        .filter(|_| here)
    {
        let Some(proof) = &case.proof else { continue };
        let unit = qualify::unit(&case.name);
        let built = (gate.records().commands.iter())
            .filter(|c| c.unit == Some(unit.clone()))
            .find(|command| command.site == Site::QualificationBuild)
            .is_some_and(|build| build.class == Class::Passed);
        let Some(case_record) = qualification.cases.get(&case.name).filter(|_| built) else {
            missing.push((unit.clone(), format!("{unit} did not build its code")));
            continue;
        };
        let from = qualify::case_stage(gate, &case.name).join(layout.root_project);
        // The templates were installed under the names of their reviewed files.
        for file in (case_record.generated.keys()).map(|file| file.replace("_Template", "")) {
            lean::copy_into(&from, &project, &file)?;
            (sources.declared).extend(declared_axioms(&read(&project.join(&file))?));
            rooted.insert(module(&file));
            files.push(file);
        }
        let external = |name| format!("{}.{}.{name}", layout.generated, case.module);
        let externals = (case.models.iter()).flat_map(|_| ["FunsExternal", "TypesExternal"]);
        let modules = externals.map(external).chain([proof.module.clone()]);
        cases.extend(modules.map(|module| (module, case_record.declarations.clone())));
    }
    // The generated modules of each target that the run extracted, whose
    // definitions type-check, as its stage holds them, which the root imports
    // but those of other lanes, and what the theorems of its proof modules may
    // use beyond the registry of library axioms: the declarations of its
    // templates and its trusted axioms.
    let mut targets = BTreeMap::new();
    let rooting = |name: &String| held.targets.get(name) != Some(&Role::Cone);
    let mut planned = BTreeMap::new();
    for (name, target) in gate.receipt.proof_targets.clone() {
        let lacks = format!("the target {name} has no generated definitions that type-check");
        if !target.typed {
            missing.push((target.unit.unwrap_or(round.clone()), lacks));
            continue;
        }
        let from = run::target_project(gate, &name);
        for file in (target.generated.keys()).map(|file| file.replace("_Template", "")) {
            lean::copy_into(&from, &project, &file)?;
            (sources.declared).extend(declared_axioms(&read(&project.join(&file))?));
            rooted.extend(rooting(&name).then(|| module(&file)));
            files.push(file);
        }
        let own = (registered.iter()).filter(|registered| registered.name == name);
        let trusted = own.flat_map(|registered| &registered.trusted_axioms);
        let mut allowed = target.declarations.clone();
        allowed.extend(trusted.map(|axiom| axiom.name.clone()));
        if target.state == registry::State::Planned {
            planned.insert(name, allowed.clone());
        }
        targets.extend((target.proof_modules.into_iter()).map(|m| (m, allowed.clone())));
    }
    // A module that reaches the generated modules of one planned target alone
    // may use what a proof module of the target could.
    let mut imports = BTreeMap::new();
    for file in &gate.handwritten {
        imports.insert(module(file), header(&project.join(file))?);
    }
    for (module, owner) in owners(&layout, &imports, &registered) {
        if let Some(allowed) = (planned.get(&owner)).filter(|_| !targets.contains_key(&module)) {
            targets.insert(module, allowed.clone());
        }
    }
    // A case whose commands force its conclusion forces the round's.
    let forced = |unit: &&String| {
        let records = gate.records();
        let mut commands = (records.commands.iter()).filter(|c| c.unit.as_ref() == Some(unit));
        commands.any(|command| matches!(command.class, Class::ToolFailure | Class::Budget))
    };
    let first = missing
        .iter()
        .find(|(unit, _)| forced(&unit))
        .or(missing.first())
        .cloned();
    let missing = first.as_ref().map(|(unit, _)| unit.clone());
    // The modules of the stage, kalyx's own, the part's, which the root
    // imports, and those of planned statements, each of which needs a file.
    let modules = (files.iter()).map(|file| file.trim_end_matches(".lean").replace('/', "."));
    let modules = BTreeSet::from_iter(modules);
    let kalyx = format!("{}.", layout.namespace);
    let is_own = |m: &&String| m.starts_with(&kalyx) || cases.contains_key(*m);
    let own = Vec::from_iter(modules.iter().filter(is_own).cloned());
    let ours = Vec::from_iter(rooted.iter().filter(is_own).cloned());
    let (proved, planned): (Vec<&Statement>, Vec<&Statement>) =
        (kept.iter()).partition(|statement| statement.state == State::Proved);
    let planned: BTreeSet<&String> = planned.into_iter().map(|planned| &planned.module).collect();
    let others = (statements.statements.iter()).filter(|s| global && s.state == State::Planned);
    let others = others.map(|s| &s.module).filter(|m| !left.contains_key(*m));
    let absent = BTreeSet::from_iter(others.filter(|module| !modules.contains(*module)));
    problems.extend(
        absent
            .iter()
            .map(|m| format!("the planned module {m} has no file")),
    );
    let root = project.join(lean::module_file(layout.namespace));
    write(&root, &lean::root_source(&rooted))?;
    // The builds: all but the planned modules with `--wfail`, then the root.
    // A build that failed, or a kernel report of `leanchecker`, stops every
    // theorem from being checked.
    gate.own = own.clone();
    let mut inherited = Vec::from_iter(first.map(|(_, why)| why));
    let mut stop = inherited.first().cloned();
    let root = format!("+{}", layout.namespace);
    let unplanned = (rooted.iter()).filter(|module| !planned.contains(module));
    let unplanned = unplanned.map(|module| format!("+{module}")).collect();
    let mut builds = vec![(unplanned, true), (vec![root.clone()], false)];
    if planned.is_empty() {
        builds = vec![(vec![root], true)];
    }
    for (targets, wfail) in builds {
        let args = lean::build_args(&targets, wfail);
        let build = lake(Site::BaseBuild, &args, &project);
        let (class, output, _) = step(gate, &mut stop, &build, |_| Ok(()));
        let at = lean::proof_messages(&output, &own).into_iter();
        let at = at.map(|(m, l, c)| format!("{}:{l}:{c}", lean::module_file(m)));
        let at: Vec<String> = at.collect();
        if class == Class::ProofFailure {
            inherited.push(format!("the base build failed: {}", at.join(", ")));
            stop = Some("the base build did not pass".to_string());
        } else if class == Class::Passed && !wfail {
            let files: Vec<String> = planned.iter().map(|m| lean::module_file(m)).collect();
            let other = lean::planned_problems(&output, &files).into_iter();
            let message = "a planned module has a message other than declaration uses `sorry`";
            problems.extend(other.map(|line| format!("{message}: {line}")));
        }
    }
    // The audit, with the public constants of the modules of the root,
    // `leanchecker --fresh` of the root, and the version of Lean.
    let names = Vec::from_iter(rooted.iter().map(|module| format!("`{module}")));
    let audit = lean::audit_source(layout.namespace, &kept, &ours);
    let audit = audit + &NAMES.replace("MODULES", &names.join(", "));
    write(&project.join(lean::AUDIT), &audit)?;
    let args = lean::check_args(lean::AUDIT);
    let request = lake(Site::AxiomAudit, &args, &project);
    let (class, output, _) = step(gate, &mut stop, &request, |_| Ok(()));
    let ended = matches!(class, Class::Passed | Class::ProofFailure);
    let audit = ended.then(|| lean::audit_output(&output));
    let declared = output
        .lines()
        .filter_map(|line| line.split_once("kalyx-name "));
    let declared = BTreeSet::from_iter(declared.map(|(_, name)| name.trim().to_string()));
    held.constants = Vec::from_iter(declared);
    let args = ["env", "leanchecker", "--fresh", layout.namespace].map(str::to_string);
    let request = lake(Site::Leanchecker, &args, &project);
    let before = process::largest_child_rss();
    let (class, output, _) = step(gate, &mut stop, &request, lean::leanchecker_read);
    let (checked, rss) = (&mut record.leanchecker, process::largest_child_rss());
    (checked.max_rss, checked.max_rss_own) = (rss, rss > before);
    let replay = |c: &&Command| c.site == Site::Leanchecker;
    let replay = gate
        .records()
        .commands
        .iter()
        .rev()
        .find(replay)
        .map(|c| c.seconds);
    (checked.seconds, checked.module) = (replay.unwrap_or_default(), layout.namespace.into());
    if class == Class::ProofFailure {
        let lines: Vec<&str> = output.lines().map(str::trim).collect();
        let replay = format!("leanchecker --fresh {}", layout.namespace);
        inherited.push(format!("{replay}: {}", lines.join(" ")));
    }
    problems.extend(inherited.iter().cloned());
    let args = ["--version".to_string()];
    let mut version = lake(Site::Leanchecker, &args, &project);
    version.program = "lean";
    let checked = &mut record.leanchecker;
    checked.version = step(gate, &mut stop, &version, lean::lean_version).2;
    (checked.sha256, checked.mode) = (sha256(&checker), "fresh".to_string());
    checked.prefixes = vec![layout.namespace.to_string()];
    // The heartbeats of the theorems of each own file, which decide nothing.
    let counted = &mut record.heartbeats;
    counted.method = "count_heartbeats".to_string();
    let mut ranges: BTreeMap<&String, Vec<(String, usize)>> = BTreeMap::new();
    let audited = audit.iter().flat_map(|audit| &audit.ranges);
    for (name, (module, line)) in audited.filter(|(_, (module, _))| ours.contains(module)) {
        (ranges.entry(module).or_default()).push((name.clone(), *line));
    }
    for (module, at) in ranges {
        let file = lean::module_file(module);
        let (copy, inserted) = lean::heartbeat_copy(&read(&project.join(&file))?, &at);
        let left = (at.iter()).filter(|(name, _)| !inserted.values().any(|n| n == name));
        let why = "its declaration range starts inside another command";
        (counted.missing).extend(left.map(|(name, _)| (name.clone(), why.to_string())));
        let copied = format!(".heartbeats/{file}");
        write(&project.join(&copied), &copy)?;
        let args = ["env", "lean", "--json", &copied].map(str::to_string);
        let request = lake(Site::AxiomAudit, &args, &project);
        let (class, output, _) = step(gate, &mut stop, &request, |_| Ok(()));
        if class == Class::Passed {
            counted.counts.extend(lean::heartbeats(&output, &inserted));
        } else if class == Class::ProofFailure {
            let error = output.lines().find(|line| line.contains("error"));
            (counted.missing).insert(file, error.unwrap_or_default().to_string());
        }
    }
    // The audit's judgment: the axioms of each theorem by the kind of its
    // module, the markers, the statements and the modules that define them.
    let mut theorems = BTreeMap::<String, Theorem>::new();
    let proofs = format!("{}.", layout.proofs);
    if let Some(audit) = &audit {
        let unmarked = ours.iter().filter(|m| !audit.modules.contains(*m));
        problems.extend(unmarked.map(|module| format!("the audit has no marker of {module}")));
        let examples = lean::FIRST_EXAMPLE..lean::FIRST_EXAMPLE + proved.len();
        let other = (audit.errors.iter()).filter(|(line, _)| !examples.contains(*line));
        problems.extend(other.map(|(_, errors)| errors.join(" ")));
        sources.native.clone_from(&audit.native);
        for (name, (module, axioms)) in &audit.theorems {
            let theorem = theorems.entry(name.clone()).or_default();
            let case = cases.get(module);
            theorem.kind = match case {
                Some(_) => Kind::Qualification,
                None if module.starts_with(&proofs) => Kind::Target,
                None => Kind::Specification,
            };
            let mut sources = sources.clone();
            sources.case = case.cloned().unwrap_or_default();
            sources
                .registry
                .extend(targets.get(module).into_iter().flatten().cloned());
            let rejected = (axioms.iter()).filter(|a| !lean::allows(theorem.kind, a, &sources));
            theorem.problems = Vec::from_iter(rejected.map(|a| format!("{name} depends on {a}")));
            (theorem.module, theorem.axioms) = (module.clone(), Some(axioms.clone()));
        }
    }
    for statement in &kept {
        let (name, module) = (&statement.name, &statement.module);
        let theorem = theorems.entry(statement.theorem.clone()).or_default();
        (theorem.state, theorem.status) = (Some(statement.state), Status::NotRun);
        theorem.module.clone_from(module);
        let at = (proved.iter()).position(|proved| proved.theorem == statement.theorem);
        let (Some(audit), Some(at)) = (&audit, at) else {
            continue;
        };
        let problems = &mut theorem.problems;
        if (audit.theorems.get(&statement.theorem)).is_none_or(|(found, _)| found != module) {
            problems.push(format!("the audit did not report it in {module}"));
        }
        // The type of the theorem must be the statement itself, which an
        // `example` with a coercion or an instance of the proofs would not check.
        let (defined, exact) = audit.statements.get(name).cloned().unwrap_or_default();
        if !exact || audit.errors.contains_key(&(lean::FIRST_EXAMPLE + at)) {
            problems.push(format!("its type is not the statement {name}"));
        }
        if defined.is_none_or(|found| found.starts_with(&proofs) || !own.contains(&found)) {
            let outside = format!("a module of kalyx outside {}", layout.proofs);
            problems.push(format!("the statement {name} is not defined in {outside}"));
        }
    }
    // The conclusions: from a case whose generated code did not build, or
    // from the round, whose problems hold those of unregistered theorems.
    let unregistered = (theorems.values()).filter(|theorem| theorem.state.is_none());
    problems.extend(unregistered.flat_map(|theorem| theorem.problems.clone()));
    let of = missing.unwrap_or(round.clone());
    let base = gate.conclude_from(&round, &of, conclusion(&problems));
    let checked = (theorems.iter_mut()).filter(|(_, t)| t.state != Some(State::Planned));
    let forced = matches!(base, Status::ToolFailure | Status::Budget);
    for (name, theorem) in checked {
        theorem.problems.extend(inherited.iter().cloned());
        let status = conclusion(&theorem.problems);
        theorem.status = match theorem.state {
            Some(_) => gate.conclude_from(&unit(name), &of, status),
            None if forced => base,
            None => status.0,
        };
    }
    // A statement whose module is left out is not checked: it is `SCOPED`.
    for statement in &waived {
        let module = &statement.module;
        let reason = format!("its module {module} is left out of the base round by the waiver");
        let reason = Some(format!("{reason} of {}", left[module]));
        let theorem = theorems.entry(statement.theorem.clone()).or_default();
        (theorem.module, theorem.state) = (module.clone(), Some(statement.state));
        theorem.status = match statement.state {
            State::Proved => gate.conclude(&unit(&statement.theorem), (Status::Scoped, reason)),
            State::Planned => Status::NotRun,
        };
    }
    record.modules = rooted.into_iter().collect();
    record.planned = planned.into_iter().cloned().collect();
    (record.own, record.theorems, record.problems) = (own, theorems, problems);
    gate.receipt.base = Some(record);
    gate.receipt.lane = shard.is_some().then_some(held);
    lean::listing(&read_only, Some(&listing)).map(|_| ())
}

#[cfg(test)]
pub(crate) mod tests {
    //! The base round runs after the qualification of the case `arithmetic`
    //! in a fixture of `fixture.rs`, whose stand-ins answer for Lake, `lean`
    //! and `leanchecker`, with a statement side, two proof files, the
    //! registries and the statement `S`, proved by `Kalyx.Proofs.Counter.t`.
    //! The texts of the measured forms are what the pinned Lean 4.35.0
    //! printed for the same files (`fixtures/base/`), with the modules of
    //! the fixture.

    use std::collections::BTreeSet;
    use std::path::PathBuf;
    use std::process::{Command, ExitCode};

    use serde_json::{Value, json};

    use super::*;
    use crate::formal::fixture::{
        self, Fixture, MUL_MOD, arithmetic, commands, lake_script, status,
    };
    use crate::formal::outcome::{conventions, word};
    use crate::formal::process::LimitBy;
    use crate::formal::run::tests::{Done, gate};
    use crate::formal::{merge, receipt};

    const LAYOUT: Layout = Layout::PRODUCTION;

    pub(crate) const S: &str = "Kalyx.Statements.Counter.S";
    pub(crate) const T: &str = "Kalyx.Proofs.Counter.t";

    /// The proof of `S`, whose theorem starts at line 9.
    const COUNTER: &str = "module\n\npublic import Kalyx.Statements.Counter\n\n\
        namespace Kalyx.Proofs.Counter\n\nopen Kalyx.Statements.Counter Kalyx.Spec.Counter\n\n\
        public theorem t : S := by\n  intro n\n  unfold step\n  omega\n\n\
        end Kalyx.Proofs.Counter\n";

    /// A proof file without a statement, whose theorem starts at line 5.
    const MAIN: &str = "module\n\nnamespace Kalyx.Proofs.Main\n\n\
        public theorem m : True := trivial\n\nend Kalyx.Proofs.Main\n";

    /// The files of the stage `counter` of the captures.
    const CAPTURED: [(&str, &str); 5] = [
        (
            "Kalyx/Spec/Counter.lean",
            include_str!("fixtures/base/counter/Kalyx/Spec/Counter.lean"),
        ),
        (
            "Kalyx/Statements/Counter.lean",
            include_str!("fixtures/base/counter/Kalyx/Statements/Counter.lean"),
        ),
        (
            "Kalyx/Proofs/Counter.lean",
            include_str!("fixtures/base/counter/Kalyx/Proofs/Counter.lean"),
        ),
        (
            "Kalyx/Proofs/Other.lean",
            include_str!("fixtures/base/counter/Kalyx/Proofs/Other.lean"),
        ),
        (
            "Kalyx/Proofs/Coerced.lean",
            include_str!("fixtures/base/counter/Kalyx/Proofs/Coerced.lean"),
        ),
    ];

    /// The file of the captures at `path`, below `verification/`.
    fn captured(path: &str) -> &'static str {
        let found = CAPTURED.iter().find(|(file, _)| *file == path);
        found.expect("a captured file").1
    }

    /// The base fixture: the qualification of `arithmetic`, the captured
    /// specification and statements, [`COUNTER`], [`MAIN`], empty
    /// registries and the statement `S`.
    pub(crate) fn base(label: &str) -> Fixture {
        let fixture = fixture::qualification(label, &json!([arithmetic()]));
        for path in ["Kalyx/Spec/Counter.lean", "Kalyx/Statements/Counter.lean"] {
            fixture.write(&format!("verification/{path}"), captured(path));
        }
        fixture.write("verification/Kalyx/Proofs/Counter.lean", COUNTER);
        fixture.write("verification/Kalyx/Proofs/Main.lean", MAIN);
        fixture.write(LAYOUT.axioms, "{\"schema\": 1, \"axioms\": []}\n");
        fixture.write(LAYOUT.tcb, "{\"schema\": 1, \"items\": []}\n");
        register(&fixture, &[(S, T, "proved")]);
        fixture
    }

    /// Writes `statements.json` with `statements`, as name, theorem and
    /// state, each in the module of its theorem; [`run`] records the hash.
    pub(crate) fn register(fixture: &Fixture, statements: &[(&str, &str, &str)]) {
        let statements: Vec<Value> = (statements.iter())
            .map(|(name, theorem, state)| {
                let (module, _) = theorem.rsplit_once('.').expect("a theorem in a module");
                json!({"name": name, "theorem": theorem, "module": module, "state": state})
            })
            .collect();
        let file = json!({"schema": 1, "hash": "0".repeat(40), "statements": statements});
        let text = serde_json::to_string_pretty(&file).expect("JSON");
        fixture.write(LAYOUT.statements, &format!("{text}\n"));
    }

    /// The statement hash of the head of `fixture`.
    fn hash(fixture: &mut Fixture) -> String {
        let work = fixture.root().join("artifacts/guard");
        fs::create_dir_all(&work).expect("create the work directory");
        guard::statement_hash(fixture, "HEAD", &LAYOUT, &work)
            .expect("the statement hash")
            .0
    }

    /// Commits what changed, with the statement hash of the commit in
    /// `statements.json`, and runs both phases.
    fn run(fixture: &mut Fixture) -> Done {
        hashed(fixture);
        gate(fixture, &[], phases(fixture))
    }

    /// Writes the one lane `a` of `fixture`, with each component of its
    /// hand-written modules and of its targets and every shared module, unless
    /// it has a lane.
    pub(crate) fn one_lane(fixture: &Fixture) {
        let text = fs::read_to_string(fixture.root().join(LAYOUT.lanes)).unwrap_or_default();
        if lanes::parse(&text).is_ok_and(|lanes| !lanes.lanes.is_empty()) {
            return;
        }
        let below = fixture.root().join("verification");
        let files = walkdir::WalkDir::new(below.join("Kalyx"))
            .into_iter()
            .flatten();
        let files = files.filter(|entry| entry.path().extension().is_some_and(|e| e == "lean"));
        let module = |path: &Path| {
            let file = path.strip_prefix(&below).expect("below the project");
            file.with_extension("").to_string_lossy().replace('/', ".")
        };
        let homes = homes(&LAYOUT, files.map(|entry| module(entry.path())));
        let shared = homes.iter().filter(|(_, home)| **home == Home::Shared);
        let mut components = BTreeSet::from_iter(homes.values().filter_map(|home| match home {
            Home::Component(component) => Some(component.clone()),
            _ => None,
        }));
        let registry = fs::read_to_string(fixture.root().join(LAYOUT.registry));
        let registry = registry.ok().and_then(|text| registry::parse(&text).ok());
        let targets = registry.into_iter().flat_map(|registry| registry.targets);
        components.extend(targets.filter_map(|target| target.module));
        let lane = json!({"name": "a", "components": components,
            "modules": Vec::from_iter(shared.map(|(module, _)| module))});
        let lanes = json!({"schema": 1, "lanes": [lane]});
        fixture.write(LAYOUT.lanes, &format!("{lanes:#}\n"));
    }

    /// Commits what changed, with [`one_lane`] and the statement hash of the
    /// commit in `statements.json`.
    pub(crate) fn hashed(fixture: &mut Fixture) {
        one_lane(fixture);
        if !Fixture::git(fixture, &["status", "--porcelain"]).is_empty() {
            fixture.commit_all();
        }
        let hash = hash(fixture);
        let path = fixture.root().join(LAYOUT.statements);
        let mut file: Value =
            serde_json::from_str(&fs::read_to_string(path).expect("the statements")).expect("JSON");
        if file["hash"] != hash {
            file["hash"] = json!(hash);
            let text = serde_json::to_string_pretty(&file).expect("JSON");
            fixture.write(LAYOUT.statements, &format!("{text}\n"));
            fixture.commit_all();
        }
    }

    /// The qualification and the base round of `fixture`.
    fn phases(fixture: &Fixture) -> Vec<Phase<'_>> {
        let root = fixture.root();
        vec![qualify::phase(root, &LAYOUT), phase(root, &LAYOUT, None)]
    }

    /// A script of the Lake stand-in that prints `log` and exits with `code`.
    fn log(log: &str, code: i32) -> String {
        format!("cat <<'EOF'\n{log}EOF\nexit {code}\n")
    }

    /// Makes the audit report `axioms` for `theorem`, or no line for `none`.
    pub(crate) fn axioms(fixture: &Fixture, theorem: &str, axioms: &str) {
        fixture.write(&format!("artifacts/lake/axioms/{theorem}"), axioms);
    }

    /// The record of the base round.
    fn record(done: &Done) -> &Record {
        done.receipt.base.as_ref().expect("a base record")
    }

    /// The command lines of the unit `base`.
    fn argv(done: &Done) -> Vec<String> {
        let commands = commands(done, PHASE).into_iter();
        commands.map(|command| command.argv.join(" ")).collect()
    }

    /// The class of the command of `base` whose command line is `line`.
    fn class(done: &Done, line: &str) -> Class {
        let commands = commands(done, PHASE).into_iter();
        let found = commands
            .into_iter()
            .find(|command| command.argv.join(" ") == line);
        found.unwrap_or_else(|| panic!("no command {line}")).class
    }

    /// The project of the stage of the base round of `done`.
    pub(crate) fn stage(done: &Done) -> PathBuf {
        done.run.path.join("work/base/stage/verification")
    }

    /// Copies the captured shape of `arithmetic` into the fixture with
    /// `files` written into its generated directory, and makes Aeneas
    /// write it.
    fn reshape(fixture: &Fixture, files: &[(&str, &str)]) {
        let copy = fixture.root().join("artifacts/arithmetic");
        let copied = Command::new("cp")
            .arg("-R")
            .arg(fixture::captured("arithmetic"))
            .arg(&copy)
            .status();
        assert!(copied.expect("cp runs").success());
        for (file, text) in files {
            let path = format!("artifacts/arithmetic/KalyxGen/Qual/Arithmetic/{file}");
            fixture.write(&path, text);
        }
        let from = "artifacts/shapes/KalyxGen.Qual.Arithmetic.from";
        fixture.write(from, copy.to_str().expect("a UTF-8 path"));
    }

    const BUILD: &str = "lake build --no-cache --wfail +Kalyx";
    const AUDIT: &str = "lake env lean Audit.lean";
    const LEANCHECKER: &str = "lake env leanchecker --fresh Kalyx";
    const VERSION: &str = "lean --version";

    #[test]
    fn a_passing_base_round_is_verified_and_recorded() {
        let mut fixture = base("passes");
        let done = run(&mut fixture);
        assert_eq!(done.code, ExitCode::SUCCESS, "{:?}", done.failures());
        let receipt = done.written();
        assert_eq!(receipt.status, Status::Verified);
        assert!(receipt.complete);
        assert_eq!(receipt.phases[PHASE].budget_seconds, 3_600);
        assert_eq!(status(&done, PHASE), (Status::Verified, None));
        assert_eq!(status(&done, &unit(T)), (Status::Verified, None));
        let (record, hash) = (record(&done), hash(&mut fixture));
        let file = |path: &str| fs::read(fixture.root().join(path)).expect("a registry");
        assert_eq!(record.statements_sha256, sha256(&file(LAYOUT.statements)));
        assert_eq!(record.axioms_sha256, sha256(&file(LAYOUT.axioms)));
        assert_eq!(record.tcb_sha256, sha256(&file(LAYOUT.tcb)));
        assert_eq!(
            (
                &record.statement_hash.recorded,
                &record.statement_hash.computed
            ),
            (&hash, &hash)
        );
        let own = [
            "Kalyx.Proofs.Counter",
            "Kalyx.Proofs.Main",
            "Kalyx.Qualification.Arithmetic",
            "Kalyx.Spec.Counter",
            "Kalyx.Statements.Counter",
        ];
        assert_eq!(record.own, own);
        let generated = [
            "KalyxGen.Qual.Arithmetic.Funs",
            "KalyxGen.Qual.Arithmetic.Types",
        ];
        assert_eq!(record.modules, [&own[..], &generated[..]].concat());
        assert!(record.planned.is_empty() && record.problems.is_empty());
        let theorem = |module: &str, kind, state, status| Theorem {
            module: module.to_string(),
            kind,
            state,
            axioms: Some(Vec::new()),
            status,
            problems: Vec::new(),
        };
        assert_eq!(
            record.theorems,
            BTreeMap::from([
                (
                    "Kalyx.Proofs.Main.m".to_string(),
                    theorem("Kalyx.Proofs.Main", Kind::Target, None, Status::Verified)
                ),
                (
                    T.to_string(),
                    theorem(
                        "Kalyx.Proofs.Counter",
                        Kind::Target,
                        Some(State::Proved),
                        Status::Verified
                    )
                ),
            ])
        );
        let leanchecker = &record.leanchecker;
        let version = include_str!("fixtures/base/lean-version.txt")
            .lines()
            .nth(1);
        assert_eq!(leanchecker.version.as_deref(), version);
        assert_eq!(leanchecker.sha256, sha256(b"leanchecker\n"));
        assert_eq!(leanchecker.mode, "fresh");
        assert_eq!(leanchecker.prefixes, ["Kalyx"]);
        // The stage holds the hand-written files, the generated modules of
        // the case and the generated root.
        let stage = stage(&done);
        let root = fs::read_to_string(stage.join("Kalyx.lean")).expect("the root");
        let modules = BTreeSet::from_iter(record.modules.iter().cloned());
        assert_eq!(root, lean::root_source(&modules));
        for module in &record.modules {
            assert!(stage.join(lean::module_file(module)).is_file(), "{module}");
        }
        let audit = fs::read_to_string(stage.join(lean::AUDIT)).expect("the audit file");
        let statements = guard::load_statements(
            &String::from_utf8(file(LAYOUT.statements)).expect("UTF-8"),
            &LAYOUT,
        );
        let statements = statements.expect("the statements").statements;
        let audited = lean::audit_source("Kalyx", &statements, &record.own);
        let names = Vec::from_iter(record.modules.iter().map(|module| format!("`{module}")));
        assert_eq!(
            audit,
            audited + &NAMES.replace("MODULES", &names.join(", "))
        );
    }

    #[test]
    fn the_base_round_runs_its_commands_in_order() {
        let mut fixture = base("order");
        let done = run(&mut fixture);
        let heartbeats =
            |module: &str| format!("lake env lean --json .heartbeats/Kalyx/Proofs/{module}.lean");
        let passing = [
            BUILD.to_string(),
            AUDIT.to_string(),
            LEANCHECKER.to_string(),
            VERSION.to_string(),
            heartbeats("Counter"),
            heartbeats("Main"),
        ];
        assert_eq!(argv(&done), passing);
        let limits: Vec<LimitBy> = (commands(&done, PHASE).into_iter())
            .map(|command| command.limit)
            .collect();
        use LimitBy::{Cap, Phase};
        assert_eq!(limits, [Phase, Cap, Phase, Phase, Cap, Cap]);
        let sites: Vec<Site> = (commands(&done, PHASE).into_iter())
            .map(|command| command.site)
            .collect();
        use Site::{AxiomAudit, BaseBuild, Leanchecker};
        assert_eq!(
            sites,
            [
                BaseBuild,
                AxiomAudit,
                Leanchecker,
                Leanchecker,
                AxiomAudit,
                AxiomAudit
            ]
        );
        for command in commands(&done, PHASE) {
            assert_eq!(
                fixture.root().join(&command.cwd),
                stage(&done),
                "{command:?}"
            );
        }
        let git: Vec<&str> = (done.receipt.commands.iter())
            .filter(|command| command.phase.as_deref() == Some(PHASE) && command.unit.is_none())
            .map(|command| command.argv[3].as_str())
            .collect();
        // Git lists the files and writes the statement hash, one tree for each
        // directory with statement-side files, from the deepest up.
        assert_eq!(
            git,
            [
                "ls-tree", "mktree", "mktree", "mktree", "mktree", "mktree", "mktree"
            ]
        );
        // With a planned statement, every module but the planned one is
        // built with `--wfail`, then the root without it.
        fixture.write(
            "verification/Kalyx/Proofs/Other.lean",
            captured("Kalyx/Proofs/Other.lean"),
        );
        register(
            &fixture,
            &[
                (S, T, "proved"),
                (
                    "Kalyx.Statements.Counter.W",
                    "Kalyx.Proofs.Other.u",
                    "planned",
                ),
            ],
        );
        let done = run(&mut fixture);
        assert_eq!(
            done.receipt.status,
            Status::Verified,
            "{:?}",
            done.receipt.units
        );
        let modules = &record(&done).modules;
        let unplanned = modules
            .iter()
            .filter(|module| *module != "Kalyx.Proofs.Other");
        let first: Vec<String> = unplanned.map(|module| format!("+{module}")).collect();
        let mut planned = vec![
            lean::build_args(&first, true).join(" "),
            "build --no-cache +Kalyx".to_string(),
        ];
        planned
            .iter_mut()
            .for_each(|line| *line = format!("lake {line}"));
        assert_eq!(argv(&done)[..2], planned);
        assert_eq!(record(&done).planned, ["Kalyx.Proofs.Other"]);
        assert_eq!(argv(&done).len(), 8);
    }
    #[test]
    fn every_convention_has_its_class_at_the_base_round_sites() {
        // Each row of the conventions at each site of the base round that it
        // applies to, through the call site: the stand-in at that site is the
        // row's tool. The first command at the build site is build 1, at the
        // audit site the audit, which runs before the heartbeat pass, and at
        // the site of `leanchecker` `leanchecker` itself, before the version
        // query.
        let base_sites = [
            (Site::BaseBuild, BUILD),
            (Site::AxiomAudit, AUDIT),
            (Site::Leanchecker, LEANCHECKER),
        ];
        let mut fixture = base("conventions");
        assert_eq!(run(&mut fixture).receipt.status, Status::Verified);
        let (mut pairs, mut met) = (0, BTreeSet::new());
        for row in conventions::rows() {
            let program = fixture.root().join("artifacts/rows").join(row.name);
            if let Some(script) = row.script {
                let path = format!("artifacts/rows/{}", row.name);
                fixture.write(&path, &format!("#!/bin/sh\n{script}\n"));
                fixture.chmod(&path, 0o755);
            }
            let program = program.to_str().expect("a UTF-8 path").to_string();
            for (site, first) in base_sites
                .iter()
                .filter(|(site, _)| row.sites.contains(site))
            {
                let (site, context) = (*site, format!("{} at {}", row.name, word(site)));
                pairs += 1;
                met.insert(site);
                let set = (row.limit, program.clone());
                let mut phases = phases(&fixture);
                let base = phases.pop().expect("the base round");
                let body = base.body;
                phases.push(Phase {
                    body: Box::new(move |gate: &mut Gate| {
                        gate.overrides = Some((site, set.0, set.1));
                        body(gate)
                    }),
                    ..base
                });
                let done = gate(&fixture, &[], phases);
                let commands = commands(&done, PHASE);
                let at = (commands.iter()).position(|command| command.site == site);
                let at = at.unwrap_or_else(|| panic!("{context}: no command at the site"));
                // The program is the row's, the arguments the call site's.
                let (_, args) = first.split_once(' ').expect("a program and its arguments");
                assert_eq!(commands[at].argv[1..].join(" "), args, "{context}");
                assert_eq!(
                    commands[at].class, row.class,
                    "{context}: {:?}",
                    commands[at]
                );
                for later in &commands[at + 1..] {
                    assert_eq!(later.class, Class::NotRun, "{context}: {later:?}");
                    assert!(later.limit_seconds > 0.0, "{context}: {later:?}");
                }
                let (status, reason) = match row.class {
                    Class::ProofFailure => (
                        Status::Rejected,
                        Some("the base build failed: Kalyx/Proofs/Main.lean:3:8"),
                    ),
                    Class::Budget => (Status::Budget, None),
                    _ => (Status::ToolFailure, None),
                };
                let concluded = super::tests::status(&done, PHASE);
                assert_eq!(concluded.0, status, "{context}");
                if let Some(reason) = reason {
                    assert_eq!(concluded.1, Some(reason), "{context}");
                }
                assert_eq!(super::tests::status(&done, &unit(T)).0, status, "{context}");
                assert_eq!(done.receipt.status, status, "{context}");
            }
        }
        assert_eq!(pairs, 19);
        assert_eq!(met.len(), 3);
    }

    /// The failure of a build with `--wfail` that Lean 4.35.0 printed for a
    /// warning in `module` at `at`.
    fn warned(module: &str, at: &str, message: &str) -> String {
        let file = lean::module_file(module);
        log(
            &format!(
                "\u{26a0} [1806/1806] Building {module} (1.5s)\nwarning: {file}:{at}: {message}\n\
                 Some required targets logged failures:\n- {module}\nerror: build failed\n"
            ),
            1,
        )
    }

    const SORRY: &str = "declaration uses `sorry`";

    #[test]
    fn a_sorry_in_a_proved_proof_file_fails_the_base_build() {
        let mut fixture = base("proved-sorry");
        let other = "Kalyx/Proofs/Other.lean";
        fixture.write(&format!("verification/{other}"), captured(other));
        let planned = (
            "Kalyx.Statements.Counter.W",
            "Kalyx.Proofs.Other.u",
            "planned",
        );
        register(&fixture, &[(S, T, "proved"), planned]);
        lake_script(
            &fixture,
            "build",
            &warned("Kalyx.Proofs.Counter", "10:15", SORRY),
        );
        let done = run(&mut fixture);
        let build = &commands(&done, PHASE)[0];
        assert!(build.argv.contains(&"--wfail".to_string()), "{build:?}");
        assert!(build.argv.contains(&"+Kalyx.Proofs.Counter".to_string()));
        assert!(!build.argv.contains(&"+Kalyx.Proofs.Other".to_string()));
        assert_eq!(build.class, Class::ProofFailure);
        let failed = "the base build failed: Kalyx/Proofs/Counter.lean:10:15";
        assert_eq!(status(&done, PHASE), (Status::Rejected, Some(failed)));
        assert_eq!(status(&done, &unit(T)), (Status::Rejected, Some(failed)));
        // Nothing after the failed build starts.
        let classes = commands(&done, PHASE)
            .into_iter()
            .skip(1)
            .map(|command| command.class);
        assert!(classes.into_iter().all(|class| class == Class::NotRun));
    }

    #[test]
    fn a_sorry_on_the_statement_side_fails_the_base_build() {
        let mut fixture = base("statement-sorry");
        let statements = "Kalyx.Statements.Counter";
        lake_script(&fixture, "build", &warned(statements, "8:21", SORRY));
        let done = run(&mut fixture);
        assert_eq!(argv(&done)[0], BUILD);
        assert_eq!(class(&done, BUILD), Class::ProofFailure);
        let failed = "the base build failed: Kalyx/Statements/Counter.lean:8:21";
        assert_eq!(status(&done, PHASE), (Status::Rejected, Some(failed)));
        // With a planned statement, the statement side is among the targets
        // that build with `--wfail`.
        let other = "Kalyx/Proofs/Other.lean";
        fixture.write(&format!("verification/{other}"), captured(other));
        let planned = (
            "Kalyx.Statements.Counter.W",
            "Kalyx.Proofs.Other.u",
            "planned",
        );
        register(&fixture, &[(S, T, "proved"), planned]);
        let done = run(&mut fixture);
        let build = &commands(&done, PHASE)[0];
        assert!(build.argv.contains(&format!("+{statements}")), "{build:?}");
        assert!(build.argv.contains(&"--wfail".to_string()));
        assert_eq!(build.class, Class::ProofFailure);
        assert_eq!(status(&done, PHASE), (Status::Rejected, Some(failed)));
    }

    #[test]
    fn a_planned_proof_file_with_another_warning_rejects_the_base_round() {
        let mut fixture = base("planned-warning");
        let other = "Kalyx/Proofs/Other.lean";
        fixture.write(&format!("verification/{other}"), captured(other));
        let planned = (
            "Kalyx.Statements.Counter.W",
            "Kalyx.Proofs.Other.u",
            "planned",
        );
        register(&fixture, &[(S, T, "proved"), planned]);
        // The second form that Lean 4.35.0 printed: an unused variable in
        // another declaration of the planned file.
        let unused = "warning: Kalyx/Proofs/Other.lean:10:26: Variable name `h` is not explicitly referenced.";
        let sorry = format!("warning: Kalyx/Proofs/Other.lean:12:15: {SORRY}\n");
        let hint = "\nHint: The binding can be removed (if unused) or named `_` (if used implicitly). \
            Alternatively, prefix the name with `_` to silence this warning:\n  [apply] _h\n\n\
            Note: This linter can be disabled with `set_option linter.unusedVariables false`\n";
        let built = "\u{26a0} [1806/1806] Built Kalyx.Proofs.Other (4.4s)\n";
        let done_line = "Build completed successfully (1806 jobs).\n";
        let output = format!("{built}{unused}\n{hint}{sorry}{done_line}");
        lake_script(&fixture, "planned", &log(&output, 0));
        let done = run(&mut fixture);
        assert_eq!(class(&done, "lake build --no-cache +Kalyx"), Class::Passed);
        let message = "a planned module has a message other than declaration uses `sorry`";
        let problem = format!("{message}: {unused}");
        assert_eq!(
            status(&done, PHASE),
            (Status::Rejected, Some(problem.as_str()))
        );
        assert_eq!(status(&done, &unit(T)).0, Status::Verified);
        // The `sorry` warning alone is allowed.
        lake_script(
            &fixture,
            "planned",
            &log(&format!("{built}{sorry}{done_line}"), 0),
        );
        let done = run(&mut fixture);
        assert_eq!(status(&done, PHASE), (Status::Verified, None));
    }

    #[test]
    fn a_proved_theorem_that_uses_a_planned_one_fails_the_audit() {
        let mut fixture = base("uses-planned");
        let other = "Kalyx/Proofs/Other.lean";
        fixture.write(&format!("verification/{other}"), captured(other));
        let (u, v) = ("Kalyx.Proofs.Other.u", "Kalyx.Proofs.Other.v");
        register(
            &fixture,
            &[
                (S, u, "planned"),
                ("Kalyx.Statements.Counter.W", v, "proved"),
            ],
        );
        axioms(
            &fixture,
            v,
            "propext, sorryAx, Classical.choice, Quot.sound",
        );
        let done = run(&mut fixture);
        let problem = format!("{v} depends on sorryAx");
        assert_eq!(
            status(&done, &unit(v)),
            (Status::Rejected, Some(problem.as_str()))
        );
        let audit = fs::read_to_string(stage(&done).join(lean::AUDIT)).expect("the audit file");
        assert!(
            audit.contains(&format!("let planned : Array Name := #[`{u}]")),
            "{audit}"
        );
        assert!(!done.receipt.units.contains_key(&unit(u)));
        let planned = &record(&done).theorems[u];
        assert_eq!(
            (planned.state, &planned.axioms, planned.status),
            (Some(State::Planned), &None, Status::NotRun)
        );
    }

    #[test]
    fn a_proved_file_that_imports_a_planned_file_fails_the_base_build() {
        let mut fixture = base("imports-planned");
        let other = "Kalyx/Proofs/Other.lean";
        fixture.write(&format!("verification/{other}"), captured(other));
        let uses = "module\n\npublic import Kalyx.Proofs.Other\n\nnamespace Kalyx.Proofs.Uses\n\n\
            public theorem w : Kalyx.Statements.Counter.S := Kalyx.Proofs.Other.u\n\n\
            end Kalyx.Proofs.Uses\n";
        fixture.write("verification/Kalyx/Proofs/Uses.lean", uses);
        let planned = (
            "Kalyx.Statements.Counter.W",
            "Kalyx.Proofs.Other.u",
            "planned",
        );
        register(&fixture, &[(S, T, "proved"), planned]);
        // The replayed `sorry` of the planned file fails `--wfail`.
        let replayed = format!(
            "\u{26a0} [1806/1807] Replaying Kalyx.Proofs.Other\n\
             warning: Kalyx/Proofs/Other.lean:12:15: {SORRY}\n\
             \u{2714} [1807/1807] Built Kalyx.Proofs.Uses (1.7s)\n\
             Some required targets logged failures:\n- Kalyx.Proofs.Other\nerror: build failed\n"
        );
        lake_script(&fixture, "build", &log(&replayed, 1));
        let done = run(&mut fixture);
        let failed = "the base build failed: Kalyx/Proofs/Other.lean:12:15";
        assert_eq!(status(&done, PHASE), (Status::Rejected, Some(failed)));
    }

    #[test]
    fn a_proof_file_that_nothing_imports_is_built_and_audited() {
        let mut fixture = base("lone");
        let lone = "module\n\nnamespace Kalyx.Proofs.Lone\n\npublic theorem lone : True := trivial\n\n\
            end Kalyx.Proofs.Lone\n";
        fixture.write("verification/Kalyx/Proofs/Lone.lean", lone);
        let done = run(&mut fixture);
        assert_eq!(status(&done, PHASE), (Status::Verified, None));
        let root = fs::read_to_string(stage(&done).join("Kalyx.lean")).expect("the root");
        assert!(root.starts_with("module\n\n"), "{root}");
        assert!(
            root.lines()
                .any(|line| line == "public import Kalyx.Proofs.Lone"),
            "{root}"
        );
        assert_eq!(argv(&done)[0], BUILD);
        let audit = fs::read_to_string(stage(&done).join(lean::AUDIT)).expect("the audit file");
        assert!(audit.contains("`Kalyx.Proofs.Lone,"), "{audit}");
        let theorem = &record(&done).theorems["Kalyx.Proofs.Lone.lone"];
        assert_eq!(
            (&theorem.axioms, theorem.status),
            (&Some(Vec::new()), Status::Verified)
        );
    }

    #[test]
    fn a_lean_file_outside_the_namespaces_of_the_project_rejects_the_base_round() {
        let mut fixture = base("outside");
        fixture.write("verification/Other/Foo.lean", "module\n");
        fixture.write(
            "verification/Kalyx.lean",
            "module\nimport Kalyx.Proofs.Main\n",
        );
        let done = run(&mut fixture);
        let outside = "is a Lean file outside verification/Kalyx/ and verification/externals/";
        let problems = [
            format!("verification/Kalyx.lean {outside}"),
            format!("verification/Other/Foo.lean {outside}"),
        ];
        assert_eq!(record(&done).problems, problems);
        assert_eq!(status(&done, PHASE).0, Status::Rejected);
        // The builds still run, on the generated root.
        assert_eq!(class(&done, BUILD), Class::Passed);
        assert!(!stage(&done).join("Other/Foo.lean").exists());
        let root = fs::read_to_string(stage(&done).join("Kalyx.lean")).expect("the root");
        let modules = BTreeSet::from_iter(record(&done).modules.iter().cloned());
        assert_eq!(root, lean::root_source(&modules));
    }

    /// A proof file whose theorem `t` depends on an axiom of the same file.
    const CHEAT: &str = "module\n\nnamespace Kalyx.Proofs.Main\n\npublic axiom cheat : False\n\n\
        public theorem t : 1 = 2 := cheat.elim\n\nend Kalyx.Proofs.Main\n";

    #[test]
    fn a_handwritten_axiom_that_proves_false_fails_the_audit() {
        let mut fixture = base("cheat");
        fixture.write("verification/Kalyx/Proofs/Main.lean", CHEAT);
        let theorem = "Kalyx.Proofs.Main.t";
        let cheat = "Kalyx.Proofs.Main.cheat";
        axioms(
            &fixture,
            theorem,
            &format!("propext, Classical.choice, Quot.sound, {cheat}"),
        );
        let done = run(&mut fixture);
        assert_eq!(class(&done, AUDIT), Class::Passed);
        let found = record(&done);
        let problem = format!("{theorem} depends on {cheat}");
        assert_eq!(
            found.theorems[theorem].problems,
            std::slice::from_ref(&problem)
        );
        assert_eq!(found.theorems[theorem].status, Status::Rejected);
        assert!(found.problems.contains(&problem), "{:?}", found.problems);
        assert_eq!(status(&done, PHASE).0, Status::Rejected);
        // The allowlist decides: with the axiom registered, the theorem
        // passes its audit, and only the source rule rejects the round.
        let registered =
            json!({"schema": 1, "axioms": [{"name": cheat, "source": "x", "reason": "y"}]});
        fixture.write(LAYOUT.axioms, &registered.to_string());
        let done = run(&mut fixture);
        assert_eq!(
            record(&done).theorems[theorem].problems,
            Vec::<String>::new()
        );
        let scan = "verification/Kalyx/Proofs/Main.lean:5: axiom".to_string();
        assert_eq!(record(&done).problems, [scan]);
    }

    #[test]
    fn an_unregistered_library_axiom_fails_the_audit() {
        let mut fixture = base("library-axiom");
        let library = "Aeneas.Std.core.slice.Slice.get_unchecked_SliceIndexUsizeSlice_spec";
        let theorem = "Kalyx.Proofs.Main.m";
        // As Lean wraps a long list.
        axioms(
            &fixture,
            theorem,
            &format!("propext,\n Classical.choice,\n Quot.sound,\n {library}"),
        );
        let done = run(&mut fixture);
        let found = &record(&done).theorems[theorem];
        assert_eq!(found.problems, [format!("{theorem} depends on {library}")]);
        assert_eq!(found.status, Status::Rejected);
        assert_eq!(status(&done, PHASE).0, Status::Rejected);
        let registered = json!({"schema": 1, "axioms": [{"name": library, "source": "Aeneas.Std.Slice", "reason": "y"}]});
        fixture.write(LAYOUT.axioms, &registered.to_string());
        let done = run(&mut fixture);
        assert_eq!(record(&done).theorems[theorem].status, Status::Verified);
        assert_eq!(status(&done, PHASE), (Status::Verified, None));
    }

    #[test]
    fn a_registered_theorem_that_the_audit_does_not_report_fails() {
        let mut fixture = base("unreported");
        axioms(&fixture, T, "none");
        let done = run(&mut fixture);
        let problem = "the audit did not report it in Kalyx.Proofs.Counter";
        assert_eq!(status(&done, &unit(T)), (Status::Rejected, Some(problem)));
        assert_eq!(record(&done).theorems[T].axioms, None);
    }

    #[test]
    fn an_axiom_in_a_private_proof_body_fails_the_audit() {
        let mut fixture = base("private-axiom");
        let hidden = "_private.Kalyx.Proofs.Counter.0.Kalyx.Proofs.Counter.hidden";
        axioms(
            &fixture,
            T,
            &format!("propext,\n Classical.choice,\n Quot.sound,\n {hidden}"),
        );
        let done = run(&mut fixture);
        let problem = format!("{T} depends on {hidden}");
        assert_eq!(
            status(&done, &unit(T)),
            (Status::Rejected, Some(problem.as_str()))
        );
    }

    #[test]
    fn a_handwritten_axiom_that_matches_a_trusted_pattern_fails_the_audit() {
        let mut fixture = base("pattern");
        let prefix = "KalyxGen.Qual.Arithmetic";
        let item = json!({"kind": "axiom-pattern", "prefix": prefix, "reason": "opaque"});
        fixture.write(
            LAYOUT.tcb,
            &json!({"schema": 1, "items": [item]}).to_string(),
        );
        let forged = CHEAT.replace("axiom cheat", &format!("axiom {prefix}.forged"));
        fixture.write(
            "verification/Kalyx/Proofs/Main.lean",
            &forged.replace("cheat.elim", "False.elim (by assumption)"),
        );
        let theorem = "Kalyx.Proofs.Main.t";
        axioms(&fixture, theorem, &format!("propext, {prefix}.forged"));
        // The template of the case declares an axiom with the prefix, which
        // the target theorem may use.
        let template = format!("module\nnamespace {prefix}\naxiom opaque_f : Nat\nend {prefix}\n");
        reshape(&fixture, &[("FunsExternal_Template.lean", &template)]);
        axioms(&fixture, T, &format!("propext, {prefix}.opaque_f"));
        let done = run(&mut fixture);
        let found = &record(&done).theorems[theorem];
        assert_eq!(
            found.problems,
            [format!("{theorem} depends on {prefix}.forged")]
        );
        assert_eq!(status(&done, &unit(T)), (Status::Verified, None));
        let installed = stage(&done).join("KalyxGen/Qual/Arithmetic/FunsExternal.lean");
        assert_eq!(
            fs::read_to_string(installed).expect("the template"),
            template
        );
    }

    #[test]
    fn a_native_decision_item_admits_the_axiom_of_a_proof_in_its_file() {
        let (module, theorem) = ("Kalyx.Proofs.Main", "Kalyx.Proofs.Main.m");
        let axiom = format!("_private.{module}.0.{theorem}._native.native_decide.ax_1_1");
        let depends = format!("{theorem} depends on {axiom}");
        for (file, problems) in [("Main", vec![]), ("Counter", vec![depends])] {
            let mut fixture = base("handwritten-native");
            axioms(&fixture, theorem, &axiom);
            let script = format!("echo 'kalyx-audit native {axiom} {module}'\n");
            lake_script(&fixture, "audit", &script);
            let item = json!({"kind": "native-decision", "reason": "Reviewed.",
                "file": format!("verification/Kalyx/Proofs/{file}.lean"), "declaration": theorem});
            let tcb = json!({"schema": 1, "items": [item]});
            fixture.write(LAYOUT.tcb, &tcb.to_string());
            let done = run(&mut fixture);
            assert_eq!(record(&done).theorems[theorem].problems, problems, "{file}");
        }
    }

    #[test]
    fn a_native_decision_axiom_of_generated_code_fails_the_audit() {
        let mut fixture = base("generated-native");
        let funs = fs::read_to_string(
            fixture::captured("arithmetic").join("KalyxGen/Qual/Arithmetic/Funs.lean"),
        );
        let funs = funs.expect("the generated file");
        let native = funs.replace(
            "end KalyxGen.Qual.Arithmetic",
            "def f : 2 ^ 10 = 1024 := by native_decide\n\nend KalyxGen.Qual.Arithmetic",
        );
        assert_ne!(native, funs);
        reshape(&fixture, &[("Funs.lean", &native)]);
        let proof = "module\n\nnamespace Kalyx.Qualification.Arithmetic\n\n\
            public theorem mul_mod_spec : True := trivial\n\nend Kalyx.Qualification.Arithmetic\n";
        fixture.write("verification/Kalyx/Qualification/Arithmetic.lean", proof);
        let axiom = "_private.KalyxGen.Qual.Arithmetic.Funs.0.KalyxGen.Qual.Arithmetic.f._native.native_decide.ax_1_1";
        axioms(&fixture, MUL_MOD, &format!("propext,\n {axiom}"));
        let done = run(&mut fixture);
        let found = &record(&done).theorems[MUL_MOD];
        assert_eq!(
            (found.kind, found.status),
            (Kind::Qualification, Status::Rejected)
        );
        assert_eq!(found.problems, [format!("{MUL_MOD} depends on {axiom}")]);
        assert_eq!(status(&done, PHASE).0, Status::Rejected);
        let staged = fs::read_to_string(stage(&done).join("KalyxGen/Qual/Arithmetic/Funs.lean"));
        assert_eq!(staged.expect("the generated file"), native);
        // The scan reads only the checkout, which has no native decision.
        let tree = crate::repo::Tree::load(fixture.root()).expect("the checkout");
        assert_eq!(
            crate::check::lean_problems(&tree, &LAYOUT),
            Vec::<String>::new()
        );
    }

    /// The failure that `leanchecker --fresh Kalyx` printed for a
    /// declaration that a metaprogram added without the kernel in `module`,
    /// which the root imports.
    fn kernel_report(module: &str) -> String {
        format!(
            "uncaught exception: while replaying declaration '{module}.bad':\n\
             (kernel) declaration type mismatch, '{module}.bad' has type\n  True\n\
             but it is expected to have type\n  False\n"
        )
    }

    /// The metaprogram that adds the theorem `bad` of `False` without the
    /// kernel, as `leanchecker` caught it.
    fn hack(module: &str, imports: &str) -> String {
        format!(
            "module\n{imports}meta import Lean\nopen Lean Elab Command in\n\
             run_cmd liftCoreM do\n  withOptions (fun o => debug.skipKernelTC.set o true) do\n    \
             addDecl (.thmDecl {{ \u{ab}name\u{bb} := `{module}.bad, levelParams := [],\n    \
             \u{ab}type\u{bb} := mkConst ``False, value := mkConst ``True.intro }})\n"
        )
    }

    #[test]
    fn a_declaration_added_without_the_kernel_in_a_proof_module_fails_leanchecker() {
        let mut fixture = base("hack-proof");
        let module = "Kalyx.Proofs.Hack";
        let text = hack(module, "public import Kalyx.Statements.Counter\n")
            + "namespace Kalyx.Proofs.Hack\nopen Kalyx.Statements.Counter in\n\
               public theorem tb : S := Kalyx.Proofs.Hack.bad.elim\nend Kalyx.Proofs.Hack\n";
        fixture.write("verification/Kalyx/Proofs/Hack.lean", &text);
        // The checker fails only when the stage holds the file and the root
        // imports it.
        let check = format!(
            "if [ -f Kalyx/Proofs/Hack.lean ] && grep -qx 'public import {module}' Kalyx.lean; then\n{}fi\n",
            log(&kernel_report(module), 1)
        );
        lake_script(&fixture, "leanchecker-Kalyx", &check);
        let done = run(&mut fixture);
        assert_eq!(class(&done, BUILD), Class::Passed);
        assert_eq!(class(&done, AUDIT), Class::Passed);
        assert_eq!(class(&done, LEANCHECKER), Class::ProofFailure);
        // No theorem is checked when the kernel rejects a declaration.
        assert_eq!(status(&done, &unit(T)).0, Status::Rejected);
        let tb = &record(&done).theorems["Kalyx.Proofs.Hack.tb"];
        assert_eq!(
            (tb.axioms.as_deref(), tb.status),
            (Some(&[][..]), Status::Rejected)
        );
        let (status, reason) = status(&done, PHASE);
        assert_eq!(status, Status::Rejected);
        let reason = reason.expect("a reason");
        assert!(reason.starts_with(&format!("leanchecker --fresh Kalyx: uncaught exception: while replaying declaration '{module}.bad': (kernel) declaration type mismatch")), "{reason}");
    }

    #[test]
    fn a_declaration_added_without_the_kernel_in_an_external_declaration_fails_leanchecker() {
        let mut fixture = base("hack-external");
        let module = "KalyxGen.Qual.Arithmetic.FunsExternal";
        let mut case = arithmetic();
        case["models"] = json!("verification/externals/Qual/Arithmetic");
        fixture.write(LAYOUT.cases, &fixture::cases_text(&json!([case])));
        let reviewed = hack("KalyxGen.Qual.Arithmetic", "public import Aeneas\n");
        fixture.write(
            "verification/externals/Qual/Arithmetic/FunsExternal.lean",
            &reviewed,
        );
        let template = "module\npublic import Aeneas\nnamespace KalyxGen.Qual.Arithmetic\nend KalyxGen.Qual.Arithmetic\n";
        reshape(&fixture, &[("FunsExternal_Template.lean", template)]);
        let file = lean::module_file(module);
        let check = format!(
            "if [ -f {file} ] && grep -qx 'public import {module}' Kalyx.lean; then\n{}fi\n",
            log(&kernel_report(module), 1)
        );
        lake_script(&fixture, "leanchecker-Kalyx", &check);
        let done = run(&mut fixture);
        assert_eq!(
            status(&done, "qualification/arithmetic"),
            (Status::Verified, None)
        );
        assert!(record(&done).own.contains(&module.to_string()));
        let installed =
            fs::read_to_string(stage(&done).join(file)).expect("the external declarations");
        assert_eq!(installed, reviewed);
        assert_eq!(class(&done, LEANCHECKER), Class::ProofFailure);
        assert_eq!(status(&done, PHASE).0, Status::Rejected);
        assert_eq!(status(&done, &unit(T)).0, Status::Rejected);
    }

    #[test]
    fn a_kernel_rejection_that_leanchecker_fresh_reports_without_a_module_rejects_the_round() {
        // One replay of the root covers kalyx's own modules and the
        // generated ones, and its report names a declaration, not a module.
        let mut fixture = base("fresh-report");
        let report = kernel_report("KalyxGen.Qual.Arithmetic.Funs");
        lake_script(&fixture, "leanchecker-Kalyx", &log(&report, 1));
        let done = run(&mut fixture);
        let replays = (argv(&done).into_iter()).filter(|line| line.contains("leanchecker"));
        assert_eq!(Vec::from_iter(replays), [LEANCHECKER]);
        assert_eq!(class(&done, LEANCHECKER), Class::ProofFailure);
        // A proof failure stops no later command.
        assert_eq!(class(&done, VERSION), Class::Passed);
        let lines = Vec::from_iter(report.lines().map(str::trim));
        let reason = format!("leanchecker --fresh Kalyx: {}", lines.join(" "));
        let rejected = (Status::Rejected, Some(reason.as_str()));
        assert_eq!(status(&done, PHASE), rejected);
        assert_eq!(status(&done, &unit(T)), rejected);
        let record = record(&done);
        assert_eq!(record.problems, [reason.as_str()]);
        assert_eq!(record.leanchecker.mode, "fresh");
        assert_eq!(record.leanchecker.prefixes, ["Kalyx"]);
    }

    #[test]
    fn a_recorded_statement_hash_that_was_not_updated_rejects_the_base_round() {
        let mut fixture = base("stale-hash");
        assert_eq!(status(&run(&mut fixture), PHASE), (Status::Verified, None));
        let recorded = hash(&mut fixture);
        // The definition that `S` uses changes; the statement file and
        // `statements.json` do not.
        let spec = captured("Kalyx/Spec/Counter.lean").replace("n + 1", "n + 2");
        fixture.write("verification/Kalyx/Spec/Counter.lean", &spec);
        fixture.commit_all();
        let computed = hash(&mut fixture);
        assert_ne!(computed, recorded);
        let done = gate(&fixture, &[], phases(&fixture));
        let problem = format!(
            "{} records {recorded}, the statement side of the snapshot is {computed}",
            LAYOUT.statements
        );
        assert_eq!(record(&done).problems, std::slice::from_ref(&problem));
        assert_eq!(
            status(&done, PHASE),
            (Status::Rejected, Some(problem.as_str()))
        );
        assert_eq!(class(&done, BUILD), Class::Passed);
        assert_eq!(class(&done, AUDIT), Class::Passed);
    }

    #[test]
    fn a_theorem_of_a_weaker_proposition_fails_its_statement() {
        // The proofs of the stage `counter` with what its audit printed:
        // `t` proves the weaker `W`, `Missing` is no statement, and `c`
        // proves `T` of the proofs, whose coercion to `W` lets the `example`
        // of `W` check. The registry refuses `P`, defined in a proof module.
        let mut fixture = base("weaker");
        for path in [
            "Kalyx/Proofs/Counter.lean",
            "Kalyx/Proofs/Other.lean",
            "Kalyx/Proofs/Coerced.lean",
        ] {
            fixture.write(&format!("verification/{path}"), captured(path));
        }
        let w = "Kalyx.Statements.Counter.W";
        let statements = [
            (S, T, "proved"),
            (
                "Kalyx.Statements.Counter.Missing",
                "Kalyx.Proofs.Counter.s",
                "proved",
            ),
            (w, "Kalyx.Proofs.Coerced.c", "proved"),
        ];
        register(&fixture, &statements);
        let output = include_str!("fixtures/base/audit/counter.txt").split_once('\n');
        lake_script(&fixture, "audit", &log(output.expect("a capture").1, 1));
        let done = run(&mut fixture);
        assert_eq!(class(&done, AUDIT), Class::ProofFailure);
        let problem = "its type is not the statement Kalyx.Statements.Counter.S";
        assert_eq!(status(&done, &unit(T)), (Status::Rejected, Some(problem)));
        let problem = format!("its type is not the statement {w}");
        assert_eq!(
            status(&done, &unit("Kalyx.Proofs.Coerced.c")),
            (Status::Rejected, Some(problem.as_str()))
        );
        let missing = "Kalyx.Statements.Counter.Missing";
        let problems = [
            format!("its type is not the statement {missing}"),
            format!(
                "the statement {missing} is not defined in a module of kalyx outside Kalyx.Proofs"
            ),
        ];
        let reason = problems.join("; ");
        assert_eq!(
            status(&done, &unit("Kalyx.Proofs.Counter.s")),
            (Status::Rejected, Some(reason.as_str()))
        );
        // Leanchecker does not depend on the audit.
        assert_eq!(class(&done, LEANCHECKER), Class::Passed);
        // The stage `counter` had no `Kalyx.Proofs.Main`, which this one has.
        let problems = &record(&done).problems;
        assert_eq!(problems, &["the audit has no marker of Kalyx.Proofs.Main"]);
    }

    #[test]
    fn a_statement_defined_in_a_proof_module_is_rejected() {
        let mut fixture = base("statement-in-proof");
        let other = "module\n\nnamespace Kalyx.Proofs.Other\n\n\
            @[expose] public def _root_.Kalyx.Statements.Counter.Q : Prop := True\n\n\
            public theorem q : Kalyx.Statements.Counter.Q := trivial\n\nend Kalyx.Proofs.Other\n";
        fixture.write("verification/Kalyx/Proofs/Other.lean", other);
        let q = "Kalyx.Statements.Counter.Q";
        register(
            &fixture,
            &[(S, T, "proved"), (q, "Kalyx.Proofs.Other.q", "proved")],
        );
        fixture.write(
            &format!("artifacts/lake/statements/{q}"),
            "Kalyx.Proofs.Other",
        );
        let done = run(&mut fixture);
        let problem =
            format!("the statement {q} is not defined in a module of kalyx outside Kalyx.Proofs");
        assert_eq!(
            status(&done, &unit("Kalyx.Proofs.Other.q")),
            (Status::Rejected, Some(problem.as_str()))
        );
        assert_eq!(status(&done, &unit(T)), (Status::Verified, None));
        // Nor may a statement lie in a module that kalyx did not write.
        let generated = "KalyxGen.Qual.Arithmetic.Funs";
        fixture.write(&format!("artifacts/lake/statements/{S}"), generated);
        let done = run(&mut fixture);
        let problem =
            format!("the statement {S} is not defined in a module of kalyx outside Kalyx.Proofs");
        assert_eq!(
            status(&done, &unit(T)),
            (Status::Rejected, Some(problem.as_str()))
        );
    }

    #[test]
    fn a_non_module_lean_file_rejects_the_base_round() {
        let mut fixture = base("not-a-module");
        fixture.write(
            "verification/Kalyx/Proofs/Plain.lean",
            "theorem p : True := trivial\n",
        );
        fixture.write("verification/Kalyx/Proofs/foo-bar.lean", MAIN);
        // What the pinned Lake printed for a root that imports either file,
        // which no module of kalyx would explain.
        let build = "if grep -q Plain Kalyx.lean; then\n\
            echo 'error: Kalyx.lean:1:0: cannot import non-`module` Kalyx.Proofs.Plain from `module`'\n\
            echo 'error: build failed'; exit 1\nfi\n\
            if grep -q foo Kalyx.lean; then\n\
            echo \"error: Kalyx.lean: bad import 'Kalyx.Proofs.foo'\"; echo 'error: build failed'; exit 1\nfi\n";
        lake_script(&fixture, "build", build);
        let done = run(&mut fixture);
        let problems = [
            "verification/Kalyx/Proofs/Plain.lean is not a module file: its header has no `module`",
            "verification/Kalyx/Proofs/foo-bar.lean does not name a Lean module",
        ];
        assert_eq!(record(&done).problems, problems);
        assert_eq!(status(&done, PHASE).0, Status::Rejected);
        // Neither reaches the stage or the root, so the build passes.
        assert_eq!(class(&done, BUILD), Class::Passed);
        for file in ["Plain.lean", "foo-bar.lean"] {
            assert!(!stage(&done).join("Kalyx/Proofs").join(file).exists());
        }
    }

    #[test]
    fn a_lean_file_that_is_a_symbolic_link_rejects_the_base_round() {
        let mut fixture = base("linked");
        fixture.symlink("verification/Kalyx/Proofs/Link.lean", "Main.lean");
        let done = run(&mut fixture);
        let problem = "verification/Kalyx/Proofs/Link.lean is a symbolic link";
        assert_eq!(record(&done).problems, [problem]);
        assert!(!stage(&done).join("Kalyx/Proofs/Link.lean").exists());
        assert!(
            !record(&done)
                .modules
                .contains(&"Kalyx.Proofs.Link".to_string())
        );
    }

    #[test]
    fn a_qualification_tool_failure_forces_the_base_round() {
        let mut fixture = base("charon-killed");
        fixture.tool("charon", "kill -9 $$");
        let done = run(&mut fixture);
        assert_eq!(
            status(&done, "qualification/arithmetic").0,
            Status::ToolFailure
        );
        assert_eq!(status(&done, PHASE).0, Status::ToolFailure);
        assert_eq!(status(&done, &unit(T)).0, Status::ToolFailure);
        for command in commands(&done, PHASE) {
            let reason = "not started: qualification/arithmetic did not build its code";
            assert_eq!(
                (command.class, command.reason.as_deref()),
                (Class::NotRun, Some(reason))
            );
        }
        assert_eq!(argv(&done)[..2], [BUILD, AUDIT]);
    }

    #[test]
    fn a_proof_case_that_a_tool_failure_forced_decides_before_a_rejected_one() {
        // `arithmetic` does not build its generated code, as a case may;
        // Charon is killed on `second`, which comes after it.
        let mut fixture = base("two-cases");
        let mut second = fixture::case("second", "Qual.Second", "translated");
        let theorem = "Kalyx.Qualification.Second.s";
        second["proof"] = json!({"module": "Kalyx.Qualification.Second", "theorems": [theorem]});
        fixture.write(
            LAYOUT.cases,
            &fixture::cases_text(&json!([arithmetic(), second])),
        );
        let proof = "module\n\nnamespace Kalyx.Qualification.Second\n\npublic theorem s : True := trivial\n\n\
            end Kalyx.Qualification.Second\n";
        fixture.write("verification/Kalyx/Qualification/Second.lean", proof);
        let module = "KalyxGen.Qual.Arithmetic.Funs";
        let error = "error: KalyxGen/Qual/Arithmetic/Funs.lean:3:8: type mismatch";
        lake_script(&fixture, module, &fixture::failing(module, &[error], 1));
        let charon = "case \"$*\" in *crate::second*) kill -9 $$ ;; esac\n\
            while [ $# -gt 0 ]; do\n  if [ \"$1\" = --dest-file ]; then : > \"$2\"; fi\n  shift\ndone";
        fixture.tool("charon", charon);
        let done = run(&mut fixture);
        assert_eq!(
            status(&done, "qualification/arithmetic").0,
            Status::Rejected
        );
        assert_eq!(status(&done, "qualification/second").0, Status::ToolFailure);
        assert_eq!(status(&done, PHASE).0, Status::ToolFailure);
        assert_eq!(status(&done, &unit(T)).0, Status::ToolFailure);
    }

    #[test]
    fn a_proof_case_whose_generated_code_did_not_build_rejects_the_base_round() {
        let mut fixture = base("case-unbuilt");
        let module = "KalyxGen.Qual.Arithmetic.Funs";
        let error = "error: KalyxGen/Qual/Arithmetic/Funs.lean:3:8: type mismatch";
        lake_script(&fixture, module, &fixture::failing(module, &[error], 1));
        let done = run(&mut fixture);
        assert_eq!(
            status(&done, "qualification/arithmetic").0,
            Status::Rejected
        );
        let reason = "qualification/arithmetic did not build its code";
        assert_eq!(status(&done, PHASE), (Status::Rejected, Some(reason)));
        assert_eq!(status(&done, &unit(T)), (Status::Rejected, Some(reason)));
        assert!(
            commands(&done, PHASE)
                .iter()
                .all(|command| command.class == Class::NotRun)
        );
    }

    #[test]
    fn a_leanchecker_that_reports_no_kernel_problem_is_a_tool_failure() {
        let mut fixture = base("checker-setup");
        for output in [
            "uncaught exception: Could not find any oleans for: Kalyx\n",
            "uncaught exception: while replaying declaration 'Kalyx.Proofs.Main.m':\n\
             (kernel) deep recursion detected\n",
        ] {
            lake_script(&fixture, "leanchecker-Kalyx", &log(output, 1));
            let done = run(&mut fixture);
            assert_eq!(class(&done, LEANCHECKER), Class::ToolFailure, "{output}");
            assert_eq!(status(&done, PHASE).0, Status::ToolFailure, "{output}");
            assert_eq!(class(&done, VERSION), Class::NotRun);
        }
    }

    #[test]
    fn a_failed_version_query_is_a_tool_failure() {
        let mut fixture = base("version");
        for script in ["exit 1", "echo 'Lake version 5.0.0'\nexit 0"] {
            fixture.write("artifacts/lake/lean.sh", script);
            let done = run(&mut fixture);
            assert_eq!(class(&done, VERSION), Class::ToolFailure, "{script}");
            assert_eq!(status(&done, PHASE).0, Status::ToolFailure, "{script}");
            assert_eq!(record(&done).leanchecker.version, None);
        }
    }

    #[test]
    fn the_receipt_holds_the_heartbeats_of_each_declaration() {
        let mut fixture = base("heartbeats");
        let done = run(&mut fixture);
        let heartbeats = &record(&done).heartbeats;
        assert_eq!(heartbeats.method, "count_heartbeats");
        // The stand-in counts ten per line of the inserted command, which
        // comes before the line of each declaration.
        let counts = [(T.to_string(), 90), ("Kalyx.Proofs.Main.m".to_string(), 50)];
        assert_eq!(heartbeats.counts, BTreeMap::from(counts));
        assert!(heartbeats.missing.is_empty());
        let copy = fs::read_to_string(stage(&done).join(".heartbeats/Kalyx/Proofs/Counter.lean"));
        let copy = copy.expect("the heartbeat copy");
        assert_eq!(copy.lines().nth(8), Some("#count_heartbeats in"));
        assert_eq!(copy.replacen("#count_heartbeats in\n", "", 1), COUNTER);
    }

    #[test]
    fn a_failed_heartbeat_pass_does_not_decide_the_base_round() {
        let mut fixture = base("heartbeats-fail");
        let error = "{\"severity\":\"error\",\"data\":\"unknown constant\"}";
        lake_script(&fixture, "heartbeats", &log(&format!("{error}\n"), 1));
        let done = run(&mut fixture);
        assert_eq!(status(&done, PHASE), (Status::Verified, None));
        let missing = &record(&done).heartbeats.missing;
        let files = ["Kalyx/Proofs/Counter.lean", "Kalyx/Proofs/Main.lean"];
        assert_eq!(
            *missing,
            BTreeMap::from(files.map(|file| (file.to_string(), error.to_string())))
        );
        // A heartbeat command that is killed forces the round.
        lake_script(&fixture, "heartbeats", "kill -9 $$");
        let done = run(&mut fixture);
        assert_eq!(status(&done, PHASE).0, Status::ToolFailure);
        assert_eq!(argv(&done).len(), 6);
        assert_eq!(commands(&done, PHASE)[5].class, Class::NotRun);
    }

    #[test]
    fn a_tool_that_writes_the_backend_is_a_tool_failure() {
        let mut fixture = base("backend-write");
        let library = "artifacts/formal/tools/backend/.lake/build/lib/lean/Aeneas.olean";
        fixture.write(library, "olean");
        lake_script(
            &fixture,
            "build",
            "printf x >> ../artifacts/formal/lake/aeneas/.lake/build/lib/lean/Aeneas.olean",
        );
        let done = run(&mut fixture);
        assert_eq!(done.code, ExitCode::FAILURE);
        let receipt = done.written();
        assert_eq!(receipt.status, Status::ToolFailure);
        assert!(!receipt.complete);
        let changed = [library];
        // The run finds the change after its last phase too.
        assert_eq!(
            done.failures(),
            [
                format!(
                    "the phase base stopped: \
                     the tool installation changed during the phase; changed paths (1): {changed:?}"
                ),
                format!(
                    "the tool installation changed during the run; changed paths (1): {changed:?}"
                )
            ]
        );
        assert!(receipt.base.is_some());
    }

    #[test]
    fn the_statements_of_the_snapshot_must_be_those_read_at_the_start() {
        let mut fixture = base("statements-changed");
        run(&mut fixture);
        // Git takes the file for unchanged, so the checkout is clean while
        // the run reads other statements than the snapshot's.
        fixture.git(&["update-index", "--skip-worktree", LAYOUT.statements]);
        let text = fs::read_to_string(fixture.root().join(LAYOUT.statements)).expect("the file");
        fixture.write(
            LAYOUT.statements,
            &text.replace("\"proved\"", "\"planned\""),
        );
        let done = gate(&fixture, &[], phases(&fixture));
        assert_eq!(done.receipt.status, Status::ToolFailure);
        let stopped = format!(
            "the phase base stopped: {} differs from the one read at the start",
            LAYOUT.statements
        );
        assert_eq!(done.failures(), [stopped]);
        assert_eq!(status(&done, PHASE).0, Status::NotRun);
    }

    /// Writes the target registry `targets`, a JSON list, and an empty
    /// registry of models.
    pub(crate) fn targets(fixture: &Fixture, targets: &Value) {
        let file = json!({"schema": 3, "specifications": [], "targets": targets});
        fixture.write(LAYOUT.registry, &format!("{file}\n"));
        fixture.write(LAYOUT.models, "{\"schema\": 1, \"models\": []}\n");
    }

    /// The planned target `p` of the module `P`, and `r` of `R`.
    fn planned(name: &str) -> Value {
        let module = name.to_uppercase();
        json!({"name": name, "state": "planned", "module": module, "start_from": ["crate::f"]})
    }

    /// Makes Aeneas write for the module `P` its definitions and a template
    /// that keeps the declaration `KalyxGen.P.ext`.
    fn shape_with_template(fixture: &Fixture) {
        let shape = fixture.root().join("artifacts/shape-p");
        for (file, text) in [
            ("KalyxGen/P/Types.lean", "module\n"),
            ("KalyxGen/P/Funs.lean", "module\n"),
            (
                "KalyxGen/P/FunsExternal_Template.lean",
                "module\n\naxiom KalyxGen.P.ext : Nat\n",
            ),
            ("translation.json", "{\"functions\": [], \"types\": []}\n"),
        ] {
            fixture.write(&format!("artifacts/shape-p/{file}"), text);
        }
        let from = shape.to_str().expect("a UTF-8 path");
        fixture.write("artifacts/shapes/KalyxGen.P.from", from);
    }

    #[test]
    fn a_whole_run_builds_the_planned_targets_that_hand_written_modules_import() {
        // The generated definitions of the planned target do not type-check,
        // and its kernel workspace is still virtual.
        let mut fixture = base("planned-target");
        targets(&fixture, &json!([planned("p")]));
        let error = "error: KalyxGen/P/Funs.lean:3:8: type mismatch";
        let script = fixture::failing("KalyxGen.P.Funs", &[error], 1);
        lake_script(&fixture, "KalyxGen.P.Funs", &script);
        hashed(&mut fixture);
        let whole =
            |fixture: &Fixture| gate(fixture, &[], run::tests::every_phase(fixture.root(), &[]));
        let done = whole(&fixture);
        assert_eq!(
            done.receipt.status,
            Status::Verified,
            "{:?}",
            done.failures()
        );
        assert!(done.receipt.complete && done.receipt.proof_targets.is_empty());
        assert_eq!(status(&done, PHASE), (Status::Verified, None));
        let extracted = |done: &Done| {
            (done.receipt.commands.iter())
                .any(|c| c.site == Site::Charon && c.unit == Some(PHASE.to_string()))
        };
        assert!(!extracted(&done));
        // A statement module imports them: a whole run extracts the target,
        // from a root package, as commands of `base`, whose definitions that
        // do not type-check reject the round.
        let statement = "verification/Kalyx/Statements/P.lean";
        fixture.write(statement, "module\n\npublic import KalyxGen.P.Funs\n");
        hashed(&mut fixture);
        let done = whole(&fixture);
        assert_eq!(done.receipt.status, Status::Rejected);
        let failure = done.failures().concat();
        assert!(failure.starts_with("the run extracts targets"), "{failure}");
        run::tests::root_package(&fixture, "kalyx-kernel", "");
        hashed(&mut fixture);
        let done = whole(&fixture);
        let lacks = "the target p has no generated definitions that type-check";
        assert_eq!(status(&done, PHASE), (Status::Rejected, Some(lacks)));
        assert!(extracted(&done) && !done.receipt.units.contains_key("target/p"));
        let entry = &done.receipt.proof_targets["p"];
        assert_eq!(
            (&entry.unit, entry.state),
            (&None, registry::State::Planned)
        );
        // Once they type-check, the round builds, audits and replays the
        // statement module with them, and the target has no unit or verdict.
        fs::remove_file(fixture.root().join("artifacts/lake/KalyxGen.P.Funs.sh"))
            .expect("remove the script");
        let done = whole(&fixture);
        assert_eq!(
            done.receipt.status,
            Status::Verified,
            "{:?}",
            done.failures()
        );
        let modules = &record(&done).modules;
        for module in ["Kalyx.Statements.P", "KalyxGen.P.Funs", "KalyxGen.P.Types"] {
            assert!(modules.iter().any(|m| m == module), "{modules:?}");
        }
        assert_eq!(class(&done, LEANCHECKER), Class::Passed);
        assert!(!done.receipt.units.contains_key("target/p"));
        // A statement that names what the generated modules lack fails the
        // base build in its module.
        let unknown = "error: Kalyx/Statements/P.lean:3:7: unknown identifier 'KalyxGen.P.f'";
        let failed = fixture::failing("Kalyx.Statements.P", &[unknown], 1);
        lake_script(&fixture, "build", &failed);
        let done = whole(&fixture);
        let reason = "the base build failed: Kalyx/Statements/P.lean:3:7";
        assert_eq!(status(&done, PHASE), (Status::Rejected, Some(reason)));
        fs::remove_file(fixture.root().join("artifacts/lake/build.sh")).expect("remove the script");
        // The run stops when the export imports other planned targets than
        // the checkout at its start, which Git takes for unchanged.
        fixture.git(&["update-index", "--skip-worktree", statement]);
        fixture.write(statement, "module\n");
        let done = whole(&fixture);
        let other = "the phase extraction stopped: the hand-written modules of the export \
                     import other planned targets than at the start";
        assert_eq!(done.failures(), [other]);
        fixture.git(&["update-index", "--no-skip-worktree", statement]);
        fixture.git(&["checkout", "--", statement]);
        // A run that names it extracts it alone, in its own unit.
        lake_script(&fixture, "KalyxGen.P.Funs", &script);
        let done = gate(
            &fixture,
            &["p"],
            run::tests::every_phase(fixture.root(), &["p"]),
        );
        assert_eq!(status(&done, PHASE), (Status::Rejected, Some(lacks)));
        let reason =
            format!("its generated definitions do not type-check: {error} | error: build failed");
        assert_eq!(
            status(&done, "target/p"),
            (Status::Rejected, Some(reason.as_str()))
        );
    }

    #[test]
    fn a_module_that_reaches_one_planned_target_alone_may_use_what_its_templates_keep() {
        // The proof module reaches the generated modules of `p` through the
        // statement module, and its theorem uses a declaration of the template.
        let mut fixture = base("planned-owner");
        run::tests::root_package(&fixture, "kalyx-kernel", "");
        targets(&fixture, &json!([planned("p"), planned("r")]));
        shape_with_template(&fixture);
        fixture.write(
            "verification/Kalyx/Statements/P.lean",
            "module\n\npublic import KalyxGen.P.Funs\n",
        );
        let proof =
            "module\n\npublic import Kalyx.Statements.P\n\npublic theorem q : True := trivial\n";
        fixture.write("verification/Kalyx/Proofs/P.lean", proof);
        axioms(&fixture, "Kalyx.Proofs.P.q", "KalyxGen.P.ext");
        hashed(&mut fixture);
        let whole =
            |fixture: &Fixture| gate(fixture, &[], run::tests::every_phase(fixture.root(), &[]));
        let done = whole(&fixture);
        assert_eq!(
            done.receipt.status,
            Status::Verified,
            "{:?}",
            done.failures()
        );
        // It extracts `p`, which a module imports, and not `r`.
        assert_eq!(Vec::from_iter(done.receipt.proof_targets.keys()), ["p"]);
        assert_eq!(
            done.receipt.proof_targets["p"].declarations,
            ["KalyxGen.P.ext"]
        );
        let audited = &record(&done).theorems["Kalyx.Proofs.P.q"];
        assert_eq!(
            (audited.kind, audited.status),
            (Kind::Target, Status::Verified)
        );
        // A module that also imports the generated modules of `r` belongs to
        // neither, and its theorem may not use the declaration.
        let both = proof.replace(
            "\n\npublic theorem",
            "\npublic import KalyxGen.R.Funs\n\npublic theorem",
        );
        fixture.write("verification/Kalyx/Proofs/P.lean", &both);
        hashed(&mut fixture);
        let done = whole(&fixture);
        let depends = "Kalyx.Proofs.P.q depends on KalyxGen.P.ext";
        assert_eq!(status(&done, PHASE), (Status::Rejected, Some(depends)));
        assert_eq!(
            Vec::from_iter(done.receipt.proof_targets.keys()),
            ["p", "r"]
        );
    }

    #[test]
    fn the_base_round_admits_the_trusted_axioms_of_a_target_for_its_theorems() {
        // The theorem of the target depends on an axiom that only the target
        // trusts, in the audit of the base round and in that of the target.
        let mut fixture = base("trusted");
        run::tests::root_package(&fixture, "kalyx-kernel", "");
        let theorem = "Kalyx.Proofs.Main.m";
        axioms(&fixture, theorem, "Kalyx.Extra.ax");
        let mut target = json!({
            "name": "t", "module": "T", "start_from": ["crate::f"],
            "proof_modules": ["Kalyx.Proofs.Main"],
            "obligations": [{"id": "m", "theorems": [theorem]}],
        });
        targets(&fixture, &json!([target]));
        hashed(&mut fixture);
        let done = gate(&fixture, &[], run::tests::every_phase(fixture.root(), &[]));
        let depends = format!("{theorem} depends on Kalyx.Extra.ax");
        assert_eq!(record(&done).theorems[theorem].problems, [depends.as_str()]);
        assert_eq!(
            status(&done, "target/t"),
            (Status::Rejected, Some(depends.as_str()))
        );
        target["trusted_axioms"] = json!([{"name": "Kalyx.Extra.ax", "reason": "Reviewed."}]);
        targets(&fixture, &json!([target]));
        hashed(&mut fixture);
        let done = gate(&fixture, &[], run::tests::every_phase(fixture.root(), &[]));
        assert_eq!(done.receipt.status, Status::Verified, "{:?}", done.receipt);
        let audited = &record(&done).theorems[theorem];
        assert_eq!(
            (audited.kind, audited.status),
            (Kind::Target, Status::Verified)
        );
        assert_eq!(status(&done, "target/t"), (Status::Verified, None));
    }

    /// The files below `dir`, by their paths in it, with their contents.
    fn files(dir: &Path) -> BTreeMap<PathBuf, Vec<u8>> {
        let entries = walkdir::WalkDir::new(dir).sort_by_file_name().into_iter();
        let entries = entries.map(|entry| entry.expect("an entry of the stage"));
        let files = entries.filter(|entry| entry.file_type().is_file());
        let file = |path: &Path| {
            let bytes = fs::read(path).expect("a file of the stage");
            (
                path.strip_prefix(dir)
                    .expect("below the stage")
                    .to_path_buf(),
                bytes,
            )
        };
        files.map(|entry| file(entry.path())).collect()
    }

    /// Writes the receipt of `done` as the part `name` of a merge, with the
    /// image of a run in CI.
    pub(crate) fn part(fixture: &Fixture, name: &str, done: &Done) -> PathBuf {
        let mut receipt = done.written();
        let image = format!("ghcr.io/casxi-lab/krepi-formal@sha256:{}", "a".repeat(64));
        receipt.image.get_or_insert_default().reference = Some(image);
        let path = format!("artifacts/parts/{name}.json");
        fixture.write(&path, &receipt::render(&receipt));
        fixture.root().join(path)
    }

    #[test]
    fn the_shards_list_the_hand_written_modules_as_the_base_round_and_merge_into_the_units_of_a_whole_run()
     {
        // A statement proved in the base round, and a formal target whose
        // theorem depends on an axiom that it trusts.
        let mut fixture = base("shards");
        run::tests::root_package(&fixture, "kalyx-kernel", "");
        let theorem = "Kalyx.Proofs.Main.m";
        axioms(&fixture, theorem, "Kalyx.Extra.ax");
        let target = json!({
            "name": "t", "module": "T", "start_from": ["crate::f"],
            "proof_modules": ["Kalyx.Proofs.Main"],
            "obligations": [{"id": "m", "theorems": [theorem]}],
            "trusted_axioms": [{"name": "Kalyx.Extra.ax", "reason": "Reviewed."}],
        });
        targets(&fixture, &json!([target]));
        hashed(&mut fixture);
        let root = fixture.root();
        let whole = gate(&fixture, &[], run::tests::every_phase(root, &[]));
        let job = qualification(&fixture);
        let shard = run::tests::shard_phases(root, "target/t/1");
        let shard = run::tests::gate_shard(&fixture, "target/t/1", shard, run::tests::plenty);
        let compared = lane(&fixture, &self::job(&fixture));
        for done in [&whole, &job, &shard, &compared] {
            let receipt = done.written();
            let conclusion = (receipt.status, receipt.complete);
            assert_eq!(
                conclusion,
                (Status::Verified, true),
                "{:?}",
                done.failures()
            );
        }
        assert!(whole.receipt.units.contains_key(&unit(T)));
        // The stage of the target holds the same hand-written module files.
        let stage = |done: &Done| {
            files(
                &done
                    .run
                    .path
                    .join("work/targets/t/stage/verification/Kalyx"),
            )
        };
        assert!(stage(&shard).contains_key(Path::new("Proofs/Main.lean")));
        assert_eq!(stage(&shard), stage(&whole));
        // The receipts of the parts merge into the units of the whole run,
        // and the units of the lane and of its comparator, which a whole run
        // does not have.
        let parts = [("q", &job), ("t", &shard), ("a", &compared)];
        let parts = parts.map(|(name, done)| part(&fixture, name, done));
        let mut merged = merge::merge(root, &LAYOUT, &parts, Some(Duration::ZERO));
        assert_eq!(merged.problems, Vec::<String>::new());
        assert_eq!((merged.status, merged.complete), (Status::Verified, true));
        for unit in [A, "comparator/lane/a"] {
            let unit = merged.units.remove(unit).map(|unit| unit.status);
            assert_eq!(unit, Some(Status::Verified));
        }
        assert_eq!(merged.units, whole.receipt.units);
    }

    #[test]
    fn the_premises_are_compared_outside_the_lanes() {
        // The premise of the target `q` restates the statement `S` of `t`
        // over nothing generated, so its text is no copy of that of `t`.
        let mut fixture = base("premises");
        run::tests::root_package(&fixture, "kalyx-kernel", "");
        let target = |name: &str, field: &str, theorem: &str| {
            json!({"name": name, "module": name.to_uppercase(), "start_from": ["crate::f"],
                field: ["src/lib.rs#f"], "proof_modules": ["Kalyx.Proofs.Counter"],
                "obligations": [{"id": "s", "theorems": [theorem]}]})
        };
        let (provider, mut consumer) = (target("t", "proves", T), target("q", "unclosed", "Q.q"));
        targets(&fixture, &json!([provider, consumer]));
        let done = run(&mut fixture);
        assert_eq!(
            done.receipt.status,
            Status::Verified,
            "{:?}",
            done.failures()
        );
        assert_eq!(status(&done, premises::UNIT), (Status::Verified, None));
        // The entry breaks a rule of the registry too.
        consumer["premises"] = json!([{"definition": S, "restates": T,
            "function": "src/lib.rs#f", "copies": []}]);
        consumer["unclosed"] = json!([]);
        targets(&fixture, &json!([provider, consumer]));
        let done = run(&mut fixture);
        let reason = [
            "the target does not list src/lib.rs#f in unclosed",
            "its module Kalyx.Statements.Counter does not reach the generated modules of the target alone",
            &format!("no module that reaches the generated modules of the target t alone declares {S}"),
        ]
        .map(|problem| format!("target q: premise {S}: {problem}"))
        .join("; ");
        assert_eq!(
            status(&done, premises::UNIT),
            (Status::Rejected, Some(reason.as_str()))
        );
        assert_eq!(status(&done, PHASE), (Status::Verified, None));
        assert_eq!(done.receipt.status, Status::Rejected);
        // So does the qualification job, and no lane has the unit.
        let job = qualification(&fixture);
        assert_eq!(
            status(&job, premises::UNIT),
            (Status::Rejected, Some(reason.as_str()))
        );
        assert!(
            !self::job(&fixture)
                .receipt
                .units
                .contains_key(premises::UNIT)
        );
    }

    #[test]
    fn a_merge_without_the_conclusion_of_the_premises_is_not_verified() {
        let fixture = merge::tests::checkout("merge-premises", r#"[{"name": "a"}]"#);
        let units = merge::tests::units_of("a");
        let shard = merge::tests::receipt(&fixture, "target/a/1", &units);
        let shard = merge::tests::write(&fixture, "t", &shard);
        let mut job = merge::tests::qualification(&fixture);
        let merged = |job: &receipt::Receipt| {
            let job = merge::tests::write(&fixture, "q", job);
            merge::tests::merge_in(&fixture, &[job, shard.clone()])
        };
        let whole = merged(&job);
        assert_eq!((whole.status, whole.passes), (Status::Verified, true));
        // A rejected text check rejects the gate.
        job.units.get_mut(premises::UNIT).expect("the unit").status = Status::Rejected;
        let rejected = merged(&job);
        assert_eq!(
            (rejected.status, rejected.passes),
            (Status::Rejected, false)
        );
        // Without the check, the gate has no conclusion.
        job.units.remove(premises::UNIT);
        let without = merged(&job);
        assert_eq!(without.problems, ["the unit premises has no conclusion"]);
        assert_eq!(
            (without.status, without.passes),
            (Status::ToolFailure, false)
        );
    }

    /// The unit of the base round of the lane `a`.
    pub(crate) const A: &str = "base/lane/a";

    /// The receipt of the qualification job of `fixture`.
    pub(crate) fn qualification(fixture: &Fixture) -> Done {
        let phases = run::tests::shard_phases(fixture.root(), "qualification");
        run::tests::gate_shard(fixture, "qualification", phases, run::tests::plenty)
    }

    /// The base record of the base run of the lane `a` of `fixture`.
    pub(crate) fn job(fixture: &Fixture) -> Done {
        let phases = run::tests::shard_phases(fixture.root(), "lane/a");
        run::tests::gate_shard(fixture, "lane/a", phases, run::tests::plenty)
    }

    /// The receipt of the lane `a` of `fixture`, from its comparator run after
    /// the base run that `done` gave.
    pub(crate) fn lane(fixture: &Fixture, done: &Done) -> Done {
        assert!(
            done.run.path.join(receipt::BASE_RECORD).is_file(),
            "a base record"
        );
        run::tests::comparator_run(fixture, &LAYOUT, "a", None)
    }

    #[test]
    fn a_waived_target_leaves_its_proof_modules_and_their_statements_out_of_the_base_round() {
        // The target proves the statement `S` in its proof module.
        let mut fixture = base("waived");
        run::tests::root_package(&fixture, "kalyx-kernel", "");
        let target = json!({
            "name": "t", "module": "T", "start_from": ["crate::f"],
            "proof_modules": ["Kalyx.Proofs.Counter"],
            "obligations": [{"id": "s", "theorems": [T]}],
        });
        targets(&fixture, &json!([target]));
        let counter = "Kalyx/Proofs/Counter.lean";
        // An expired waiver leaves nothing out.
        waiver::tests::waive(&fixture, "t", "2000-01-01");
        hashed(&mut fixture);
        let done = job(&fixture);
        assert_eq!(status(&done, &unit(T)), (Status::Verified, None));
        assert!(stage(&done).join(counter).is_file());
        // A waiver that holds leaves the target, its proof module and the
        // statement that it proves out, and the statement is the target's.
        waiver::tests::waive(&fixture, "t", "9999-12-31");
        let done = job(&fixture);
        let receipt = done.written();
        let conclusion = (receipt.status, receipt.complete);
        assert_eq!(
            conclusion,
            (Status::Verified, true),
            "{:?}",
            done.failures()
        );
        assert!(receipt.proof_targets.is_empty());
        assert_eq!(status(&done, A), (Status::Verified, None));
        let reason =
            "its module Kalyx.Proofs.Counter is left out of the base round by the waiver of t";
        assert_eq!(status(&done, &unit(T)), (Status::Scoped, Some(reason)));
        let theorem = &record(&done).theorems[T];
        let module = (
            theorem.module.as_str(),
            theorem.state,
            theorem.axioms.as_ref(),
        );
        assert_eq!(module, ("Kalyx.Proofs.Counter", Some(State::Proved), None));
        assert_eq!(theorem.status, Status::Scoped);
        assert!(!stage(&done).join(counter).exists());
        assert!(stage(&done).join("Kalyx/Proofs/Main.lean").is_file());
        let audit = fs::read_to_string(stage(&done).join(lean::AUDIT)).expect("the audit");
        assert!(!audit.contains("Kalyx.Proofs.Counter"), "{audit}");
        // The source rules still apply to the module, in the qualification
        // job, which checks every Lean file.
        let axiom = format!("{COUNTER}\naxiom bad : False\n");
        fixture.write(&format!("verification/{counter}"), &axiom);
        hashed(&mut fixture);
        let problem = format!("verification/{counter}:16: axiom");
        assert_eq!(status(&job(&fixture), A), (Status::Verified, None));
        let done = qualification(&fixture);
        assert_eq!(
            status(&done, PHASE),
            (Status::Rejected, Some(problem.as_str()))
        );
    }

    #[test]
    fn a_module_that_imports_what_a_waiver_leaves_out_is_left_out_unless_an_extracted_target_lists_it()
     {
        // `t` is waived, `u` is not and lists `Main`, which imports a module
        // that is left out, so the base round fails; a module may import the
        // generated code of `t`.
        let mut fixture = base("waived-importers");
        run::tests::root_package(&fixture, "kalyx-kernel", "");
        let target = |name: &str, module: &str, proofs: &str| json!({"name": name, "module": module, "start_from": ["crate::f"], "proof_modules": [proofs]});
        let (t, u) = (
            target("t", "T", "Kalyx.Proofs.Counter"),
            target("u", "U", "Kalyx.Proofs.Main"),
        );
        targets(&fixture, &json!([t, u]));
        let importing = |import: &str| format!("module\n\npublic import {import}\n");
        for (file, import) in [
            ("Helper", "Kalyx.Proofs.Counter"),
            ("Uses", "KalyxGen.T.Funs"),
            ("Deep", "Kalyx.Proofs.Helper"),
            ("Elsewhere", "KalyxGen.T.Sub.Funs"),
            ("Main", "Kalyx.Proofs.Helper"),
        ] {
            fixture.write(
                &format!("verification/Kalyx/Proofs/{file}.lean"),
                &importing(import),
            );
        }
        let h = "Kalyx.Proofs.Helper.h";
        register(
            &fixture,
            &[
                (S, T, "proved"),
                ("Kalyx.Statements.Counter.R", h, "proved"),
            ],
        );
        // As in a real build, `Main` does not build without `Helper`.
        let error = "error: Kalyx/Proofs/Main.lean:3:0: unknown module prefix Kalyx.Proofs.Helper";
        let failing = fixture::failing("Kalyx.Proofs.Main", &[error], 1);
        let missing = "[ -f Kalyx/Proofs/Main.lean ] && [ ! -f Kalyx/Proofs/Helper.lean ]";
        let build = format!("if {missing}; then\n{failing}fi\n");
        lake_script(&fixture, "build", &build);
        waiver::tests::waive(&fixture, "t", "9999-12-31");
        hashed(&mut fixture);
        let done = job(&fixture);
        let receipt = done.written();
        let conclusion = (receipt.status, receipt.complete);
        assert_eq!(conclusion, (Status::Rejected, true));
        let reason = "the base build failed: Kalyx/Proofs/Main.lean:3:0";
        assert_eq!(status(&done, A), (Status::Rejected, Some(reason)));
        assert_eq!(Vec::from_iter(receipt.proof_targets.keys()), ["u"]);
        let staged = |file: &str| {
            stage(&done)
                .join(format!("Kalyx/Proofs/{file}.lean"))
                .is_file()
        };
        for file in ["Counter", "Helper", "Uses", "Deep"] {
            assert!(!staged(file), "{file}");
        }
        assert!(staged("Main") && staged("Elsewhere"));
        for (theorem, module) in [(T, "Counter"), (h, "Helper")] {
            let reason = format!(
                "its module Kalyx.Proofs.{module} is left out of the base round by the waiver of t"
            );
            assert_eq!(
                status(&done, &unit(theorem)),
                (Status::Scoped, Some(reason.as_str()))
            );
        }
    }

    #[test]
    fn a_waived_target_whose_proofs_fail_passes_the_merge_and_the_hard_gates_with_its_statement_unchecked()
     {
        // The target proves the statement `S` in its proof module, which
        // builds neither in its stage nor in that of the base round.
        let mut fixture = base("waived-merge");
        run::tests::root_package(&fixture, "kalyx-kernel", "");
        let target = json!({
            "name": "t", "module": "T", "start_from": ["crate::f"],
            "proof_modules": ["Kalyx.Proofs.Counter"],
            "obligations": [{"id": "s", "theorems": [T]}],
        });
        targets(&fixture, &json!([target]));
        let error = "error: Kalyx/Proofs/Counter.lean:9:22: unsolved goals";
        let failing = fixture::failing("Kalyx.Proofs.Counter", &[error], 1);
        lake_script(&fixture, "+Kalyx", &failing);
        let build = format!("if [ -f Kalyx/Proofs/Counter.lean ]; then\n{failing}fi\n");
        lake_script(&fixture, "build", &build);
        hashed(&mut fixture);
        // Without a waiver, the base round fails.
        assert_eq!(status(&job(&fixture), A).0, Status::Rejected);
        // With one, the qualification job leaves the target out, and only
        // its shard fails.
        waiver::tests::waive(&fixture, "t", "9999-12-31");
        let (job, root) = (job(&fixture), fixture.root());
        let shard = run::tests::shard_phases(root, "target/t/1");
        let shard = run::tests::gate_shard(&fixture, "target/t/1", shard, run::tests::plenty);
        let (compared, q) = (lane(&fixture, &job), qualification(&fixture));
        let written = [&q, &shard, &compared].map(|done| done.written());
        let conclusions = written
            .each_ref()
            .map(|receipt| (receipt.status, receipt.complete));
        let expected = [
            (Status::Verified, true),
            (Status::Rejected, true),
            (Status::Verified, true),
        ];
        assert_eq!(conclusions, expected, "{:?}", compared.failures());
        assert!(written[2].proof_targets.is_empty());
        assert!(!stage(&job).join("Kalyx/Proofs/Counter.lean").exists());
        // The comparator of the lane does not check the statement either.
        let scoped = "the base round did not audit and verify Kalyx.Proofs.Counter.t: SCOPED";
        let compared_t = fixture::status(&compared, "comparator/t");
        assert_eq!(compared_t, (Status::Scoped, Some(scoped)));
        assert!(commands(&compared, "comparator/t").is_empty());
        // The merge records the units of the target and its statement, does
        // not require them and passes, and so does each hard gate over the
        // audit, the replay of the base round and the comparator; its
        // conclusion stays REJECTED.
        let parts = [("q", &q), ("t", &shard), ("a", &compared)];
        let parts = parts.map(|(name, done)| part(&fixture, name, done));
        let merged = merge::merge(root, &LAYOUT, &parts, Some(Duration::ZERO));
        assert_eq!(merged.problems, Vec::<String>::new());
        let conclusion = (merged.status, merged.complete, merged.passes);
        assert_eq!(conclusion, (Status::Rejected, true, true));
        let gates = merged.gates;
        let gates = [gates.axioms, gates.leanchecker, gates.comparator];
        assert_eq!(gates, [true, true, true]);
        let audits = commands(&job, A)
            .into_iter()
            .filter(|c| c.site == Site::AxiomAudit);
        let audit = Vec::from_iter(audits.map(|c| (c.argv.last().cloned(), c.class)));
        assert_eq!(audit[0], (Some(lean::AUDIT.to_string()), Class::Passed));
        let audit = commands(&shard, "target/t")
            .into_iter()
            .find(|c| c.site == Site::AxiomAudit);
        assert_eq!(audit.map(|c| c.class), Some(Class::NotRun));
        assert!(merged.waivers[0].used);
        assert_eq!(merged.units["target/t"].status, Status::Rejected);
        let reason =
            "its module Kalyx.Proofs.Counter is left out of the base round by the waiver of t";
        let statement = &merged.units[&unit(T)];
        let statement = (statement.status, statement.reason.as_deref());
        assert_eq!(statement, (Status::Scoped, Some(reason)));
        assert_eq!(merged.units["comparator/t"].status, Status::Scoped);
        let exit = merge::tests::exit(&fixture, &[&parts[0], &parts[1], &parts[2]]);
        assert_eq!(exit, ExitCode::SUCCESS);
    }

    /// Writes the lanes `lanes` of `fixture`, each its name and modules.
    fn lanes_of(fixture: &Fixture, lanes: &[(&str, &[&str], &[&str])]) {
        let lane = |(name, components, modules): &(&str, &[&str], &[&str])| json!({"name": name, "components": components, "modules": modules});
        let lanes = json!({"schema": 1, "lanes": Vec::from_iter(lanes.iter().map(lane))});
        fixture.write(LAYOUT.lanes, &format!("{lanes:#}\n"));
    }

    /// The base run of the lane `name` of `fixture`.
    fn lane_run(fixture: &Fixture, name: &str) -> Done {
        let shard = format!("lane/{name}");
        let phases = run::tests::shard_phases(fixture.root(), &shard);
        run::tests::gate_shard(fixture, &shard, phases, run::tests::plenty)
    }

    #[test]
    fn a_lane_builds_audits_and_replays_its_own_modules_from_its_root() {
        // A proof file that nothing imports is built and audited in its
        // lane, whose root imports it with the other own modules.
        let mut fixture = base("lane-own");
        let lone = "module\n\nnamespace Kalyx.Proofs.Lone\n\npublic theorem lone : True := trivial\n\n\
            end Kalyx.Proofs.Lone\n";
        fixture.write("verification/Kalyx/Proofs/Lone.lean", lone);
        let shared = [
            "Kalyx.Spec.Counter",
            "Kalyx.Statements.Counter",
            "Kalyx.Proofs.Counter",
        ];
        lanes_of(
            &fixture,
            &[
                ("a", &[], &shared),
                ("b", &[], &["Kalyx.Proofs.Lone", "Kalyx.Proofs.Main"]),
            ],
        );
        hashed(&mut fixture);
        let done = lane_run(&fixture, "b");
        assert_eq!(
            status(&done, "base/lane/b"),
            (Status::Verified, None),
            "{:?}",
            done.failures()
        );
        let root = fs::read_to_string(stage(&done).join("Kalyx.lean")).expect("the root");
        let imports = Vec::from_iter(
            root.lines()
                .filter_map(|line| line.strip_prefix("public import ")),
        );
        assert_eq!(imports, ["Kalyx.Proofs.Lone", "Kalyx.Proofs.Main"]);
        let lines = Vec::from_iter(
            commands(&done, "base/lane/b")
                .into_iter()
                .map(|c| c.argv.join(" ")),
        );
        assert!(
            lines.contains(&BUILD.to_string()) && lines.contains(&AUDIT.to_string()),
            "{lines:?}"
        );
        assert!(lines.contains(&LEANCHECKER.to_string()), "{lines:?}");
        let audit = fs::read_to_string(stage(&done).join(lean::AUDIT)).expect("the audit file");
        assert!(audit.contains("`Kalyx.Proofs.Lone,"), "{audit}");
        assert!(!audit.contains("`Kalyx.Proofs.Counter"), "{audit}");
        let record = record(&done);
        assert_eq!(
            record.theorems["Kalyx.Proofs.Lone.lone"].status,
            Status::Verified
        );
        // The other modules of the stage are those that its own ones may
        // import; the statement of `S`, of the other lane, is no unit here.
        assert!(stage(&done).join("Kalyx/Proofs/Counter.lean").is_file());
        assert!(!done.receipt.units.contains_key(&unit(T)));
        let held = done.receipt.lane.clone().expect("the lane");
        assert_eq!(held.modules, ["Kalyx.Proofs.Lone", "Kalyx.Proofs.Main"]);
        // Each public constant with its kind and the fingerprint of its type
        // and universe parameters, the same for the same type.
        let split = |c: &String| Vec::from_iter(c.split(' ').map(String::from));
        let constants = Vec::from_iter(held.constants.iter().map(split));
        let named = Vec::from_iter(constants.iter().map(|c| (c[0].as_str(), c[1].as_str())));
        let theorems = [
            ("Kalyx.Proofs.Lone.lone", "theorem"),
            ("Kalyx.Proofs.Main.m", "theorem"),
        ];
        assert_eq!(named, theorems);
        let prints = Vec::from_iter(constants.iter().map(|c| c[2..].join(" ")));
        assert!(
            prints[0].ends_with("[]") && prints[0] == prints[1],
            "{prints:?}"
        );
        // The replay records its module, seconds and an upper bound of its
        // largest process.
        let replay = &record.leanchecker;
        assert_eq!(
            (replay.module.as_str(), replay.mode.as_str()),
            ("Kalyx", "fresh")
        );
        let command = commands(&done, "base/lane/b")
            .into_iter()
            .find(|c| c.site == Site::Leanchecker && c.argv.join(" ") == LEANCHECKER);
        assert_eq!(Some(replay.seconds), command.map(|c| c.seconds));
        assert!(replay.max_rss.is_some_and(|rss| rss > 0));
    }

    #[test]
    fn a_lean_file_outside_the_namespaces_rejects_the_round_of_a_lane() {
        let mut fixture = base("lane-outside");
        fixture.write("verification/Other/Foo.lean", "module\n");
        hashed(&mut fixture);
        let done = job(&fixture);
        let outside = "is a Lean file outside verification/Kalyx/ and verification/externals/";
        let problem = format!("verification/Other/Foo.lean {outside}");
        assert_eq!(record(&done).problems, std::slice::from_ref(&problem));
        assert_eq!(status(&done, A), (Status::Rejected, Some(problem.as_str())));
        assert!(!stage(&done).join("Other/Foo.lean").exists());
    }

    #[test]
    fn a_declaration_added_without_the_kernel_fails_the_replay_of_the_lane_that_holds_it() {
        // In a proof module of the second lane, and in the external
        // declarations of a target of that lane.
        let module = "Kalyx.Proofs.Hack";
        let proof = hack(module, "public import Kalyx.Statements.Counter\n");
        let external = hack("KalyxGen.P", "public import Aeneas\n");
        for (label, file) in [
            ("lane-hack-proof", "Kalyx/Proofs/Hack.lean"),
            ("lane-hack-external", "KalyxGen/P/FunsExternal.lean"),
        ] {
            let mut fixture = base(label);
            run::tests::root_package(&fixture, "kalyx-kernel", "");
            targets(&fixture, &json!([planned("p")]));
            shape_with_template(&fixture);
            let template = fixture
                .root()
                .join("artifacts/shape-p/KalyxGen/P/FunsExternal_Template.lean");
            if file.starts_with("KalyxGen") {
                fs::write(&template, &external).expect("the template");
            }
            fixture.write(
                "verification/Kalyx/Statements/P.lean",
                "module\n\npublic import KalyxGen.P.Funs\n",
            );
            fixture.write("verification/Kalyx/Proofs/Hack.lean", &proof);
            let lanes: [(&str, &[&str], &[&str]); 2] = [
                (
                    "a",
                    &[],
                    &[
                        "Kalyx.Spec.Counter",
                        "Kalyx.Statements.Counter",
                        "Kalyx.Proofs.Counter",
                        "Kalyx.Proofs.Main",
                    ],
                ),
                ("b", &["P"], &["Kalyx.Proofs.Hack", "Kalyx.Statements.P"]),
            ];
            lanes_of(&fixture, &lanes);
            let module = file.trim_end_matches(".lean").replace('/', ".");
            let check = format!(
                "if [ -f {file} ] && grep -qx 'public import {module}' Kalyx.lean; then\n{}fi\n",
                log(&kernel_report(&module), 1)
            );
            lake_script(&fixture, "leanchecker-Kalyx", &check);
            hashed(&mut fixture);
            // The first lane replays its root, which does not import the
            // file, and passes; the second fails, and so does the hard gate.
            let first = lane_run(&fixture, "a");
            assert_eq!(
                status(&first, "base/lane/a"),
                (Status::Verified, None),
                "{label}"
            );
            let compared = run::tests::comparator_run(&fixture, &LAYOUT, "a", None);
            let second = lane_run(&fixture, "b");
            let replayed = commands(&second, "base/lane/b")
                .into_iter()
                .find(|c| c.argv.join(" ") == LEANCHECKER);
            assert_eq!(
                replayed.map(|c| c.class),
                Some(Class::ProofFailure),
                "{label}"
            );
            assert_eq!(
                status(&second, "base/lane/b").0,
                Status::Rejected,
                "{label}"
            );
            let other = run::tests::comparator_run(&fixture, &LAYOUT, "b", None);
            let job = qualification(&fixture);
            let parts = [("q", &job), ("a", &compared), ("b", &other)];
            let parts = parts.map(|(name, done)| part(&fixture, name, done));
            let merged = merge::merge(fixture.root(), &LAYOUT, &parts, Some(Duration::ZERO));
            assert_eq!(merged.problems, Vec::<String>::new(), "{label}");
            assert_eq!(
                (merged.gates.leanchecker, merged.status),
                (false, Status::Rejected),
                "{label}"
            );
        }
    }

    #[test]
    fn the_qualification_job_rejects_a_recorded_statement_hash_that_was_not_updated() {
        let mut fixture = base("job-stale-hash");
        hashed(&mut fixture);
        assert_eq!(
            status(&qualification(&fixture), PHASE),
            (Status::Verified, None)
        );
        let recorded = hash(&mut fixture);
        let spec = captured("Kalyx/Spec/Counter.lean").replace("n + 1", "n + 2");
        fixture.write("verification/Kalyx/Spec/Counter.lean", &spec);
        fixture.commit_all();
        let computed = hash(&mut fixture);
        let done = qualification(&fixture);
        let problem = format!(
            "{} records {recorded}, the statement side of the snapshot is {computed}",
            LAYOUT.statements
        );
        assert_eq!(
            status(&done, PHASE),
            (Status::Rejected, Some(problem.as_str()))
        );
        // A lane does not compute it.
        assert_eq!(
            job(&fixture)
                .written()
                .base
                .expect("a base record")
                .statement_hash,
            Hash::default()
        );
    }

    #[test]
    fn a_module_of_no_lane_is_held_by_no_part_and_the_merge_reports_it() {
        // `Kalyx.Proofs.Main` is in no lane: neither the qualification job
        // nor the lane holds or builds it from its root, and the merge finds
        // it in the list of the job, held by no part.
        let mut fixture = base("no-lane");
        let counter = [
            "Kalyx.Spec.Counter",
            "Kalyx.Statements.Counter",
            "Kalyx.Proofs.Counter",
        ];
        lanes_of(&fixture, &[("a", &[], &counter)]);
        hashed(&mut fixture);
        let main = "Kalyx.Proofs.Main".to_string();
        let job = qualification(&fixture);
        assert_eq!(status(&job, PHASE), (Status::Verified, None));
        let held = job
            .receipt
            .lane
            .clone()
            .expect("the lane record of the job");
        assert_eq!(held.modules, ["Kalyx.Qualification.Arithmetic"]);
        let listed = job
            .receipt
            .handwritten
            .clone()
            .expect("the list of the job");
        assert_eq!(listed.get(&main).map(String::as_str), Some("shared"));
        let compared = lane(&fixture, &self::job(&fixture));
        for done in [&job, &compared] {
            assert!(!record(done).modules.contains(&main), "{:?}", record(done));
        }
        let parts = [("q", &job), ("a", &compared)].map(|(name, done)| part(&fixture, name, done));
        let merged = merge::merge(fixture.root(), &LAYOUT, &parts, Some(Duration::ZERO));
        let problem = format!("the hand-written module {main} is held by no part");
        assert_eq!(merged.problems, [problem]);
        assert!(!merged.checks.coverage && merged.checks.names);
        assert_eq!(
            (merged.status, merged.complete),
            (Status::ToolFailure, false)
        );
    }
}
