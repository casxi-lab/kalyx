//! The Lake project `verification/` as the gate builds it: the stage of a
//! unit, laid out as the repository with links below `artifacts/formal/lake`
//! to the installation, which is read in place, and no artifact cache, so no
//! build reuses an output from outside the run; the arguments of its Lake
//! commands and the reading of their output; the source rules of the
//! hand-written Lean; the registries; and the allowlist of the audits.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};

use serde::Deserialize;
use serde::de::DeserializeOwned;
use walkdir::WalkDir;

use super::Layout;
use super::guard::{self, State, Statement};
use super::outcome::{self, Site};
use super::process::Ran;
use super::qualify;
use super::run::Gate;

/// The axioms that every Lean development may use. Anything else that
/// `#print axioms` reports for a theorem must be allowed for it by name.
pub const STANDARD_AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];

/// The directory of the links to the installation, relative to the root of
/// a stage, as `lakefile.toml` names it.
const LINKS: &str = "artifacts/formal/lake";

/// The project files that a stage copies from the export.
pub const PROJECT_FILES: [&str; 3] = ["lakefile.toml", "lean-toolchain", "lake-manifest.json"];

/// The audit file of a stage, in its project.
pub const AUDIT: &str = "Audit.lean";

/// Creates the stage `stage`, which must not exist, from the Lake project
/// `project` of the export, whose directory name it keeps, with the Lean
/// toolchain and the Lake lock of the project `pins` of the export, the root
/// package of the lock renamed to that of `project` when it is another, and
/// with the links to `backend`, the Aeneas Lean library of the installation,
/// and its packages. Returns the directory of the project in the stage.
pub fn create_stage(
    project: &Path,
    pins: &Path,
    stage: &Path,
    backend: &Path,
) -> Result<PathBuf, String> {
    let at = |path: &Path, error: std::io::Error| format!("{}: {error}", path.display());
    (fs::create_dir(stage))
        .map_err(|error| format!("cannot create the stage {}", at(stage, error)))?;
    let name = (project.file_name()).ok_or(format!("{} names no directory", project.display()))?;
    let staged = stage.join(name);
    fs::create_dir(&staged).map_err(|error| at(&staged, error))?;
    for (index, file) in PROJECT_FILES.into_iter().enumerate() {
        let (from, to) = (
            [project, pins][usize::from(index > 0)].join(file),
            staged.join(file),
        );
        fs::copy(&from, &to).map_err(|error| format!("cannot copy {}", at(&from, error)))?;
    }
    if project != pins {
        let read = |file: &str| fs::read_to_string(staged.join(file)).map_err(|e| at(&staged, e));
        let lakefile: toml::Table =
            (read(PROJECT_FILES[0])?.parse()).map_err(|e| format!("{e}"))?;
        let mut lock: serde_json::Value = (serde_json::from_str(&read(PROJECT_FILES[2])?))
            .map_err(|error| format!("the Lake lock: {error}"))?;
        lock["name"] = lakefile
            .get("name")
            .and_then(toml::Value::as_str)
            .unwrap_or("")
            .into();
        let path = staged.join(PROJECT_FILES[2]);
        let text = serde_json::to_string_pretty(&lock).map_err(|error| error.to_string())?;
        fs::write(&path, text + "\n").map_err(|error| at(&path, error))?;
    }
    let (links, packages) = (stage.join(LINKS), backend.join(".lake/packages"));
    fs::create_dir_all(&links).map_err(|error| at(&links, error))?;
    for (name, target) in [("aeneas", backend), ("packages", &packages)] {
        let link = links.join(name);
        std::os::unix::fs::symlink(target, &link).map_err(|error| at(&link, error))?;
    }
    Ok(staged)
}

/// Copies `file`, relative to `from`, to the same path below `to`, with its
/// directories.
pub fn copy_into(from: &Path, to: &Path, file: &str) -> Result<(), String> {
    let (source, destination) = (from.join(file), to.join(file));
    let parent = destination.parent().unwrap_or(to);
    fs::create_dir_all(parent).map_err(|error| format!("{}: {error}", parent.display()))?;
    let copied = fs::copy(&source, &destination).map(|_| ());
    copied.map_err(|error| format!("cannot copy {}: {error}", source.display()))
}

/// The arguments of `lake` that build `targets` without Lake's cache, with
/// warnings as errors when `wfail`, so that `sorry` fails the build too.
pub fn build_args<T: ToString>(targets: &[T], wfail: bool) -> Vec<String> {
    let options = ["build", "--no-cache", "--wfail"][..2 + usize::from(wfail)].iter();
    let options = options.map(|option| option.to_string());
    options.chain(targets.iter().map(T::to_string)).collect()
}

/// The arguments of `lake` that check the Lean file `file`, relative to the
/// project, in the environment of the project.
pub fn check_args(file: &str) -> Vec<String> {
    ["env", "lean", file].map(str::to_string).into()
}

/// The source file of a project module, relative to the project.
pub fn module_file(module: &str) -> String {
    format!("{}.lean", module.replace('.', "/"))
}

/// Whether `line` of a Lean or Lake log reports an error: `error:` or, for an
/// error that Lean names, the word `error(<name>):`, as `lake env lean`
/// prints it; the log of a Lake build leaves the name out.
pub fn reports_error(line: &str) -> bool {
    let named = |word: &str| word.starts_with("error(") && word.ends_with("):");
    line.contains("error:") || line.split_whitespace().any(named)
}

/// The lines of a Lean or Lake log that report an error, trimmed.
pub fn errors(output: &str) -> Vec<String> {
    let lines = output.lines().filter(|line| reports_error(line));
    lines.map(|line| line.trim().to_string()).collect()
}

/// A Lean message with a position, `<severity>: <file>:<line>:<column>: ...`,
/// as whether it is an error, its file, its line and its column. `info:`
/// messages are not returned.
fn diagnostic(line: &str) -> Option<(bool, &str, usize, usize)> {
    let (error, rest) = match line.strip_prefix("error: ") {
        Some(rest) => (true, rest),
        None => (false, line.strip_prefix("warning: ")?),
    };
    let (position, _) = rest.split_once(": ")?;
    let mut parts = position.rsplitn(3, ':');
    let (column, number, file) = (parts.next()?, parts.next()?, parts.next()?);
    let column = column.parse().ok()?;
    let number = number.parse().ok()?;
    let file = file.trim_start_matches("./");
    file.ends_with(".lean")
        .then_some((error, file, number, column))
}

/// Every error and warning, which fails the build as well, that the log of a
/// `lake build` reports in the source files of `modules`, as module, line and
/// column.
pub fn proof_messages<'a>(output: &str, modules: &'a [String]) -> Vec<(&'a str, usize, usize)> {
    let files: Vec<String> = modules.iter().map(|module| module_file(module)).collect();
    output
        .lines()
        .filter_map(diagnostic)
        .filter_map(|(_, file, number, column)| {
            let index = files.iter().position(|own| own == file)?;
            Some((modules[index].as_str(), number, column))
        })
        .collect()
}

/// The lines of the log of a build without `--wfail` that report an error or
/// a warning other than ``declaration uses `sorry` `` in a `planned` file.
pub fn planned_problems(output: &str, planned: &[String]) -> Vec<String> {
    let allowed = |line: &str| {
        diagnostic(line).is_some_and(|(error, file, number, column)| {
            let sorry = format!("warning: {file}:{number}:{column}: declaration uses `sorry`");
            !error && planned.iter().any(|own| own == file) && line.trim_end() == sorry
        })
    };
    let message = |line: &&str| line.starts_with("error: ") || line.starts_with("warning: ");
    let lines = output.lines().filter(message).filter(|line| !allowed(line));
    lines.map(str::to_string).collect()
}

/// Parses `#print axioms` output, which may wrap long axiom lists.
pub fn parse_axioms(output: &str) -> BTreeMap<String, Vec<String>> {
    const DEPENDS: &str = "' depends on axioms: [";
    const NONE: &str = "' does not depend on any axioms";
    let mut result = BTreeMap::new();
    let joined = output.replace('\n', " ");
    let mut rest = joined.as_str();
    while let Some(start) = rest.find('\'') {
        let after = &rest[start + 1..];
        // A name may itself end with primes, so the entry ends at the first
        // marker rather than at the next quote.
        let none = after.find(NONE);
        let depends = after.find(DEPENDS).filter(|d| none.is_none_or(|n| *d < n));
        let (name, tail, axioms) = if let Some(d) = depends {
            let list = &after[d + DEPENDS.len()..];
            let close = list.find(']').unwrap_or(list.len());
            let axioms = list[..close]
                .split(',')
                .map(|axiom| axiom.trim().to_string())
                .filter(|axiom| !axiom.is_empty())
                .collect();
            (&after[..d], &list[close..], axioms)
        } else if let Some(n) = none {
            (&after[..n], &after[n + NONE.len()..], Vec::new())
        } else {
            break;
        };
        if name.chars().any(char::is_whitespace) {
            rest = after;
            continue;
        }
        result.insert(name.to_string(), axioms);
        rest = tail;
    }
    result
}

/// A token of Lean text: a name or a number as written, a doc comment, a
/// string literal that is not read alike as a plain and as an interpolated
/// string, or any other character.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Token {
    Name(String),
    Doc,
    Unread,
    Symbol(char),
}

/// The tokens of the Lean `text` with their lines. White space, comments,
/// `}` and string, raw string and character literals are skipped, but the `{}`
/// parts of a string, which an interpolated string reads as code, are not.
pub fn tokens(text: &str) -> Vec<(usize, Token)> {
    let (chars, mut tokens) = (Vec::from_iter(text.chars()), Vec::new());
    scan(&chars, 0, false, &mut tokens);
    tokens.sort_by_key(|(start, _)| *start);
    let (mut line, mut counted) = (1, 0);
    let mut line_of = |start: usize| {
        line += chars[counted..start].iter().filter(|c| **c == '\n').count();
        counted = start;
        line
    };
    let lined = tokens.into_iter().map(|(at, token)| (line_of(at), token));
    lined.collect()
}

/// Reads the tokens of `chars` from `at`, each with its start, into
/// `tokens`, to the end or, in a `{}` part of a string (`braced`), to the
/// `}` that ends it, and returns where it stopped.
fn scan(chars: &[char], mut at: usize, braced: bool, tokens: &mut Vec<(usize, Token)>) -> usize {
    // Moves `at` past the next `end`, and in a literal past escapes.
    let ends = |at: &mut usize, end: char| {
        while chars.get(*at).is_some_and(|c| *c != end) {
            *at += 1 + usize::from(chars[*at] == '\\' && "\"'".contains(end));
        }
        *at += 1;
    };
    // The `#`s of a raw string literal `r#..."...` from `at`, after the `r`.
    let raw = |at: usize| {
        let hashes = chars[at..].iter().take_while(|c| **c == '#').count();
        (chars.get(at + hashes) == Some(&'"')).then_some(hashes)
    };
    let mut depth = 0;
    while let Some(&c) = chars.get(at) {
        let (start, next) = (at, chars.get(at + 1).copied());
        at += 1;
        match (c, next) {
            ('-', Some('-')) => ends(&mut at, '\n'),
            ('/', Some('-')) => {
                let (mut depth, doc) = (1, matches!(chars.get(at + 1), Some('-' | '!')));
                at += 1 + usize::from(doc);
                while depth > 0 && at < chars.len() {
                    match (chars[at], chars.get(at + 1)) {
                        ('/', Some('-')) => (depth, at) = (depth + 1, at + 2),
                        ('-', Some('/')) => (depth, at) = (depth - 1, at + 2),
                        _ => at += 1,
                    }
                }
                tokens.extend(doc.then_some((start, Token::Doc)));
            }
            // A string as a plain one, and with each `{}` part read as code.
            ('"', _) => {
                let mut plain = at;
                ends(&mut plain, '"');
                while let Some(&c) = chars.get(at).filter(|c| **c != '"') {
                    let after = at + 1 + usize::from(c == '\\');
                    let braced = (c == '{').then(|| scan(chars, at + 1, true, tokens));
                    at = braced.unwrap_or(after);
                }
                tokens.extend((at + 1 != plain).then_some((start, Token::Unread)));
                at = plain.min(at + 1);
            }
            ('r', _) if raw(at).is_some() => {
                let close = format!("\"{}", "#".repeat(raw(at).unwrap_or(0)));
                let close = Vec::from_iter(close.chars());
                let to = (at + close.len()..=chars.len()).find(|i| chars[*i..].starts_with(&close));
                at = to.map_or(chars.len(), |to| to + close.len());
            }
            ('\'', Some(n)) if n == '\\' || chars.get(at + 1) == Some(&'\'') => ends(&mut at, '\''),
            ('{', _) => {
                depth += 1;
                tokens.push((start, Token::Symbol(c)));
            }
            ('}', _) if braced && depth == 0 => return at,
            ('}', _) => depth -= usize::from(depth > 0),
            _ if c == '«' || c == '_' || c.is_alphanumeric() => {
                at = start;
                let name = |c: &&char| c.is_alphanumeric() || "_'!?.«".contains(**c);
                while let Some(c) = chars.get(at).filter(name) {
                    at += 1;
                    if *c == '«' {
                        ends(&mut at, '»');
                    }
                }
                tokens.push((start, Token::Name(chars[start..at].iter().collect())));
            }
            _ if c.is_whitespace() => {}
            _ => tokens.push((start, Token::Symbol(c))),
        }
    }
    at
}

/// The problems of the source rules in the hand-written Lean file `path`
/// with `text`: outside `Kalyx/` and `externals/`, not a module file, a
/// native decision that no item of `tcb` trusts, `axiom` outside
/// `externals/`, and on the statement side an import of the root or a proof.
pub fn source_problems(path: &str, text: &str, tcb: &[Item], layout: &Layout) -> Vec<String> {
    let own = format!("{}/{}", layout.project, layout.namespace);
    let below = |dir: &str| path.starts_with(&format!("{dir}/"));
    if !below(&own) && !below(layout.externals) {
        let outside = format!("outside {own}/ and {}/", layout.externals);
        return vec![format!("{path} is a Lean file {outside}")];
    }
    let trusted = |item: &Item| matches!(item, Item::NativeDecision { file, .. } if file == path);
    let (native, tokens) = (!tcb.iter().any(trusted), tokens(text));
    let symbol = |at: usize| match tokens.get(at) {
        Some((_, Token::Symbol(symbol))) => Some(*symbol),
        _ => None,
    };
    // The option `native` of `decide` may be set far from it, as in a
    // configuration with a name, so every `native` is reported but one right
    // after `|` on its line, a constructor, and one right after `.` on its
    // line, a constructor or a field that is read, unless `:` follows, as in
    // `{ w with cfgs[0].native := true }` and with a type before the `:=`.
    // On another line, either may end the value of the field before, as in
    // `{ n := |x|` and `{ n := f ..`, since a line break separates fields as
    // a comma does.
    let named = |at: usize| {
        let before = at.checked_sub(1).filter(|i| tokens[*i].0 == tokens[at].0);
        match before.and_then(symbol) {
            Some('|') => true,
            Some('.') => symbol(at + 1) != Some(':'),
            _ => false,
        }
    };
    let mut problems = Vec::new();
    for (at, (line, token)) in tokens.iter().enumerate() {
        let word = match token {
            Token::Name(name) => name.as_str(),
            _ => "",
        };
        let found = match (token, word) {
            (Token::Unread, _) => "a string that reads otherwise as interpolated",
            (_, "axiom") if !below(layout.externals) => word,
            (_, "native_decide" | "bv_decide") if native => word,
            (_, "native" | "«native»") if native && !named(at) => {
                "native, the name of an option of decide"
            }
            _ => continue,
        };
        problems.push(format!("{path}:{line}: {found}"));
    }
    let (module, imports) = guard::header_imports(&tokens);
    let header = format!("{path} is not a module file: its header has no `module`");
    problems.extend((!module).then_some(header));
    if guard::statement_side(path, layout) {
        let forbidden = guard::forbidden_imports(&imports, layout).into_iter();
        problems.extend(forbidden.map(|import| format!("{path} imports {import}")));
    }
    problems
}

/// Reads the JSON `text` of a registry into `T`, whose `schema` must be 1.
pub fn registry<T: DeserializeOwned>(text: &str, schema: fn(&T) -> u32) -> Result<T, String> {
    let read: T = serde_json::from_str(text).map_err(|error| error.to_string())?;
    let found = schema(&read);
    let read = (found == 1).then_some(read);
    read.ok_or(format!("schema {found} where 1 is expected"))
}

/// `verification/axioms.json`: the library axioms that targets may use.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Axioms {
    schema: u32,
    axioms: Vec<LibraryAxiom>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
#[expect(dead_code, reason = "the source and the reason are for the review")]
struct LibraryAxiom {
    name: String,
    source: String,
    reason: String,
}

/// The names in `verification/axioms.json`, `text`, which refuses the axiom
/// of a native decision: only an item of `verification/tcb.json` trusts it.
pub fn load_axioms(text: &str) -> Result<BTreeSet<String>, String> {
    let file: Axioms = registry(text, |file: &Axioms| file.schema)?;
    let names = BTreeSet::from_iter(file.axioms.into_iter().map(|axiom| axiom.name));
    let native = names.iter().find(|name| is_native(name));
    let native = native.map(|name| format!("{name} is the axiom of a native decision"));
    native.map_or(Ok(names.clone()), Err)
}

/// `verification/tcb.json`: the items of the trusted base.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Tcb {
    schema: u32,
    items: Vec<Item>,
}

/// An item of `verification/tcb.json`, by its `kind`, with its reason.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(tag = "kind", rename_all = "kebab-case", deny_unknown_fields)]
pub enum Item {
    /// The native decisions of `declaration`, in the hand-written `file`.
    NativeDecision {
        file: String,
        declaration: String,
        reason: String,
    },
    /// The axioms below `prefix` that a generated or external file declares.
    AxiomPattern { prefix: String, reason: String },
    /// The native decisions of the lemma `declaration` of the module `source`
    /// of the Aeneas Lean library.
    LibraryNativeDecision {
        source: String,
        declaration: String,
        reason: String,
    },
}

/// The items of `verification/tcb.json`, `text`, which refuses a
/// `library-native-decision` item whose source does not start with `Aeneas.`.
pub fn load_tcb(text: &str) -> Result<Vec<Item>, String> {
    let items = registry(text, |file: &Tcb| file.schema)?.items;
    let outside = items.iter().find_map(|item| match item {
        Item::LibraryNativeDecision {
            source,
            declaration,
            ..
        } if !source.starts_with("Aeneas.") => Some(format!(
            "library-native-decision {source} {declaration}: its source is not a module \
             of the Aeneas Lean library"
        )),
        _ => None,
    });
    outside.map_or(Ok(items), Err)
}

/// Whether `axiom` is that of a native decision: Lean 4.35.0 adds one for
/// each, `<declaration>._native.<tactic>.ax_<i>_<j>`, private in a module.
pub fn is_native(axiom: &str) -> bool {
    axiom.split('.').any(|component| component == "_native")
}

/// The kind of an audited theorem: specification, qualification or target.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Deserialize, serde::Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum Kind {
    Specification,
    Qualification,
    #[default]
    Target,
}

/// The allowlist, which every audit reads through [`allows`]: for each kind,
/// in order, which of the [`Sources`] admit an axiom besides the standard
/// ones: the case, `axioms.json`, the `native-decision` and
/// `library-native-decision` items, and the `axiom-pattern` items.
pub const KINDS: [(Kind, [bool; 4]); 3] = [
    (Kind::Specification, [false, false, false, false]),
    (Kind::Qualification, [true, false, false, false]),
    (Kind::Target, [false, true, true, true]),
];

/// The axioms of the case, the registries, the stage's declarations, the
/// module that declares each native-decision axiom that the audit saw, and
/// the layout whose project the files of `native-decision` items lie in.
#[derive(Debug, Clone, Default)]
pub struct Sources {
    pub case: Vec<String>,
    pub registry: BTreeSet<String>,
    pub tcb: Vec<Item>,
    pub declared: BTreeSet<String>,
    pub native: BTreeMap<String, String>,
    pub layout: Option<Layout>,
}

impl Sources {
    /// The sources of the project of `layout`, with the texts `axioms` and
    /// `tcb` of its registries.
    pub fn of(layout: Layout, axioms: &str, tcb: &str) -> Result<Self, String> {
        Ok(Self {
            registry: load_axioms(axioms).map_err(|e| format!("{}: {e}", layout.axioms))?,
            tcb: load_tcb(tcb).map_err(|error| format!("{}: {error}", layout.tcb))?,
            layout: Some(layout),
            ..Self::default()
        })
    }
}

/// Whether a theorem of `kind` may depend on `axiom` with `sources`. Only a
/// `native-decision` item admits the axiom of a native decision, of its
/// declaration and declared in the hand-written module of its file in the
/// project of the layout, and a `library-native-decision` item one of its
/// lemma, private to its source and declared there.
pub fn allows(kind: Kind, axiom: &str, sources: &Sources) -> bool {
    let below = |name: &str, prefix: &str| {
        let rest = name.strip_prefix(prefix);
        rest.is_some_and(|rest| rest.is_empty() || rest.starts_with('.'))
    };
    // The axiom without the prefix `_private.<module>.0.` of a private name.
    let private = axiom.strip_prefix("_private.").unwrap_or_default();
    let public = private.split_once(".0.").map_or(axiom, |(_, name)| name);
    let native = is_native(axiom);
    let own = sources.layout.zip(sources.native.get(axiom));
    let own = own.filter(|(layout, module)| module.starts_with(&format!("{}.", layout.namespace)));
    let own = own.map(|(layout, module)| format!("{}/{}", layout.project, module_file(module)));
    let declared_in = |file: &str| own.as_deref() == Some(file);
    // `<tactic>.ax_<i>_<j>`, the rest of the name of a native decision.
    let number = |n: &str| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit());
    let decided = |rest: &str| {
        let (tactic, rest) = rest.split_once(".ax_").unwrap_or_default();
        let (i, j) = rest.split_once('_').unwrap_or_default();
        ["native_decide", "decide", "bv_decide"].contains(&tactic) && number(i) && number(j)
    };
    let item = |item: &Item| match item {
        Item::NativeDecision { file: f, .. } if !declared_in(f) => false,
        Item::NativeDecision { declaration: d, .. } => below(public, &format!("{d}._native")),
        Item::AxiomPattern { prefix: p, .. } => !native && below(axiom, p),
        Item::LibraryNativeDecision {
            source,
            declaration,
            ..
        } => {
            let rest = axiom.strip_prefix(&format!("_private.{source}.0.{declaration}._native."));
            sources.native.get(axiom) == Some(source) && rest.is_some_and(decided)
        }
    };
    let declared = sources.declared.contains(axiom);
    let admitted = [
        !native && sources.case.iter().any(|name| name == axiom),
        !native && sources.registry.contains(axiom),
        native && sources.tcb.iter().any(item),
        !native && declared && sources.tcb.iter().any(item),
    ];
    let (_, row) = KINDS[kind as usize];
    STANDARD_AXIOMS.contains(&axiom) || row.iter().zip(admitted).any(|(on, ok)| *on && ok)
}

/// The root module of a stage, which imports `modules`, every module below
/// the two namespaces in the stage.
pub fn root_source(modules: &BTreeSet<String>) -> String {
    let imports = modules.iter().map(|m| format!("public import {m}\n"));
    format!("module\n\n{}", imports.collect::<String>())
}

/// The line of the audit file at which the first `example` lies.
pub const FIRST_EXAMPLE: usize = 4;

/// The audit program, with names for `PLANNED` and `OWN` and pairs for
/// `STATEMENTS`: in each own module, a marker, the axioms of each theorem but
/// private, internal and planned ones, with the module of each native one,
/// and the line where each declaration range starts; then for each proved
/// statement its module, and whether its theorem has exactly its type.
const AUDIT_PROGRAM: &str = "open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let moduleOf : Name → Name := fun n =>
    ((env.getModuleIdxFor? n).map (env.header.moduleNames[·.toNat]!)).getD .anonymous
  let planned : Array Name := #[PLANNED]
  let own : Array Name := #[OWN]
  for (module, data) in env.header.moduleNames.zip env.header.moduleData do
    unless own.contains module do continue
    logInfo m!\"kalyx-audit module {module}\"
    for decl in data.constNames do
      let some (.thmInfo _) := env.find? decl | continue
      unless isPrivateName decl || decl.isInternalDetail || planned.contains decl do
        elabCommand (← `(#print axioms $(mkIdent decl)))
        for ax in ← collectAxioms decl do
          if ax.components.contains `_native then
            logInfo m!\"kalyx-audit native {ax} {moduleOf ax}\"
      if let some ranges ← findDeclarationRanges? decl then
        logInfo m!\"kalyx-audit range {decl} {ranges.range.pos.line}\"
  for (statement, thm) in (#[STATEMENTS] : Array (Name × Name)) do
    let exact := (env.find? thm).any fun c => c.isTheorem && c.type == mkConst statement
    logInfo m!\"kalyx-audit statement {statement} {moduleOf statement} {exact}\"
";

/// The audit file, not a module: it imports `Lean` and `root`, checks the
/// type of each proved theorem, and audits `own` modules but planned ones.
pub fn audit_source(root: &str, statements: &[Statement], own: &[String]) -> String {
    let quoted = |names: &mut dyn Iterator<Item = &String>| {
        let names: Vec<String> = names.map(|name| format!("`{name}")).collect();
        names.join(", ")
    };
    let (mut examples, mut planned, mut proved) = (String::new(), Vec::new(), Vec::new());
    for s in statements {
        let (name, theorem) = (&s.name, &s.theorem);
        match s.state {
            State::Proved => examples += &format!("example : {name} := {theorem}\n"),
            State::Planned => planned.push(theorem),
        }
        let pair = format!("(`{name}, `{theorem})");
        proved.extend((s.state == State::Proved).then_some(pair));
    }
    let program = AUDIT_PROGRAM.replace("PLANNED", &quoted(&mut planned.into_iter()));
    let program = program.replace("OWN", &quoted(&mut own.iter()));
    let program = program.replace("STATEMENTS", &proved.join(", "));
    format!("import Lean\nimport {root}\nset_option pp.privateNames true\n{examples}\n{program}")
}

/// What the audit printed: module markers, each theorem's module and axioms,
/// its range line, the module of each native-decision axiom, each statement's
/// module and whether its theorem has exactly its type, and errors by line.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Audit {
    pub modules: BTreeSet<String>,
    pub theorems: BTreeMap<String, (String, Vec<String>)>,
    pub ranges: BTreeMap<String, (String, usize)>,
    pub native: BTreeMap<String, String>,
    pub statements: BTreeMap<String, (Option<String>, bool)>,
    pub errors: BTreeMap<usize, Vec<String>>,
}

/// Reads the output of `lake env lean` on the file of [`audit_source`]: its
/// markers, the axioms that each module part reports, and the errors.
pub fn audit_output(output: &str) -> Audit {
    let (mut audit, mut module) = (Audit::default(), String::new());
    let mut parts: BTreeMap<String, String> = BTreeMap::new();
    for line in output.lines() {
        let (_, marker) = line.split_once("kalyx-audit ").unwrap_or_default();
        let fields = line.strip_prefix(AUDIT).unwrap_or_default();
        let fields: Vec<&str> = fields.splitn(4, ':').collect();
        let error = fields.get(3).is_some_and(|rest| rest.starts_with(" error"));
        let number = fields.get(1).filter(|_| error).and_then(|n| n.parse().ok());
        match (marker.split_once(' '), number) {
            (Some(("module", name)), _) => {
                module = name.to_string();
                audit.modules.insert(module.clone());
            }
            (Some(("range", rest)), _) => {
                let (name, number) = rest.rsplit_once(' ').unwrap_or_default();
                if let Ok(number) = number.parse() {
                    audit.ranges.insert(name.into(), (module.clone(), number));
                }
            }
            (Some(("native", rest)), _) => {
                let (name, found) = rest.split_once(' ').unwrap_or_default();
                audit.native.insert(name.to_string(), found.to_string());
            }
            (Some(("statement", rest)), _) => {
                let (name, rest) = rest.split_once(' ').unwrap_or((rest, ""));
                let (found, exact) = rest.split_once(' ').unwrap_or((rest, ""));
                let found = (found != "[anonymous]").then(|| found.to_string());
                let statement = (found, exact == "true");
                audit.statements.insert(name.to_string(), statement);
            }
            (_, Some(number)) => audit.errors.entry(number).or_default().push(line.into()),
            _ => *parts.entry(module.clone()).or_default() += &format!("{line}\n"),
        }
    }
    for (module, part) in parts.into_iter().filter(|(module, _)| !module.is_empty()) {
        for (name, axioms) in parse_axioms(&part) {
            audit.theorems.insert(name, (module.clone(), axioms));
        }
    }
    audit
}

/// Why the `theorems` of a target do not pass its audit `audit`: each must
/// be reported in one of its proof `modules` and use only axioms that the
/// allowlist admits for a target with `sources`, and the audit file has no
/// error.
pub fn target_problems(
    audit: &Audit,
    theorems: &[&String],
    modules: &[String],
    sources: &Sources,
) -> Vec<String> {
    let mut problems = Vec::from_iter(audit.errors.values().flatten().cloned());
    for theorem in theorems {
        match (audit.theorems.get(*theorem)).filter(|(module, _)| modules.contains(module)) {
            None => problems.push(format!(
                "the audit did not report {theorem} in a proof module"
            )),
            Some((_, axioms)) => {
                let rejected = axioms
                    .iter()
                    .filter(|axiom| !allows(Kind::Target, axiom, sources));
                problems.extend(rejected.map(|axiom| format!("{theorem} depends on {axiom}")));
            }
        }
    }
    problems
}

/// Why the output of `leanchecker --fresh`, `ran`, is not what it writes: an
/// exit other than 0 must report a kernel problem not about a resource.
pub fn leanchecker_read(ran: &Ran) -> Result<(), String> {
    const RESOURCES: &str = "deterministic timeout,excessive memory,deep recursion,interrupted";
    let resource = |text: &str| RESOURCES.split(',').any(|it| text.starts_with(it));
    let mut kernel = (ran.output.lines()).filter_map(|line| line.split_once("(kernel) "));
    let report = kernel.any(|(_, text)| !resource(text));
    match ran.code() {
        Some(c) if c != 0 && !report => Err("it reported no kernel problem".into()),
        _ => Ok(()),
    }
}

/// The version that `lean --version`, `ran`, printed: its line that starts
/// with `Lean (version `, when it exited with 0.
pub fn lean_version(ran: &Ran) -> Result<String, String> {
    let line = ran.output.lines().find(|l| l.starts_with("Lean (version "));
    let line = line.filter(|_| ran.code() == Some(0)).map(str::to_string);
    line.ok_or_else(|| "it did not print the version of Lean".to_string())
}

/// Mathlib's command that counts the heartbeats of the next command.
const COUNT: &str = "#count_heartbeats in";

/// The copy of `text` with [`COUNT`] before each line `at` which a theorem's
/// declaration range starts with a doc comment, an attribute, a modifier or
/// `theorem`, and the theorem of each inserted line; others are left out.
/// A range that starts on a later line of the header of such a command, up
/// to its keyword, starts inside it, as that of a theorem that `@[step]` adds.
pub fn heartbeat_copy(text: &str, at: &[(String, usize)]) -> (String, BTreeMap<usize, String>) {
    const DECLARATION: &str = "theorem lemma public private protected nonrec";
    let (lines, all) = (Vec::from_iter(text.split_inclusive('\n')), tokens(text));
    // The line of the keyword of the command that starts at `line`: its first
    // name outside the brackets of its attributes that is no modifier, which
    // the words of `DECLARATION` after `theorem` and `lemma` are.
    let modifier = |w: &str| DECLARATION.split(' ').skip(2).any(|m| m == w);
    let keyword = |line: usize| {
        let mut depth = 0_usize;
        let mut rest = all.iter().skip_while(|(at, _)| *at < line);
        let found = rest.find(|(_, token)| {
            depth += usize::from(*token == Token::Symbol('['));
            depth -= usize::from(*token == Token::Symbol(']') && depth > 0);
            matches!(token, Token::Name(word) if depth == 0 && !modifier(word))
        });
        found.map_or(line, |(at, _)| *at)
    };
    let mut ordered = Vec::from_iter(at);
    ordered.sort_by_key(|(_, line)| *line);
    let (mut starts, mut header) = (BTreeMap::new(), 0);
    for (theorem, line) in ordered {
        let text = lines.get(line.wrapping_sub(1)).copied().unwrap_or_default();
        let begins = match tokens(text).into_iter().next().map(|(_, token)| token) {
            Some(Token::Name(word)) => DECLARATION.split(' ').any(|start| start == word),
            first => matches!(first, Some(Token::Doc | Token::Symbol('@'))),
        };
        if begins && *line > header {
            starts.insert(*line, theorem.clone());
            header = keyword(*line);
        }
    }
    let (mut copy, mut inserted) = (String::new(), BTreeMap::new());
    for (index, line) in lines.iter().enumerate() {
        if let Some(theorem) = starts.remove(&(index + 1)) {
            inserted.insert(index + 1 + inserted.len(), theorem);
            copy.push_str(&format!("{COUNT}\n"));
        }
        copy.push_str(line);
    }
    (copy, inserted)
}

/// The counts, in units of `maxHeartbeats`, that `lake env lean --json` gave
/// at the inserted lines of a copy of [`heartbeat_copy`], by theorem.
pub fn heartbeats(output: &str, inserted: &BTreeMap<usize, String>) -> BTreeMap<String, u64> {
    let count = |message: serde_json::Value| {
        let data = message["data"].as_str()?.strip_prefix("Used ")?;
        let (count, rest) = data.split_once(" heartbeats, which is ")?;
        let (relation, maximum) = rest.split_once(" than the current maximum of ")?;
        maximum.strip_suffix('.')?.parse::<u64>().ok()?;
        let information = message["severity"] == "information";
        let read = information && ["less", "greater"].contains(&relation);
        let line = usize::try_from(message["pos"]["line"].as_u64()?).ok()?;
        let theorem = inserted.get(&line).filter(|_| read)?;
        Some((theorem.clone(), count.parse().ok()?))
    };
    let messages = output.lines().filter_map(|l| serde_json::from_str(l).ok());
    messages.filter_map(count).collect()
}

/// The line before the list of failed jobs at the end of a failed build.
const FAILURE_SUMMARY: &str = "Some required targets logged failures:";

/// A job line of a build log, `<mark> [<i>/<n>] <verb> <module> (<time>)`, as
/// its mark and module.
pub fn job_line(line: &str) -> Option<(char, &str)> {
    let mut chars = line.chars();
    let mark = (chars.next()).filter(|mark| ['✔', 'ℹ', '⚠', '✖'].contains(mark))?;
    let (counter, rest) = chars.as_str().strip_prefix(" [")?.split_once("] ")?;
    let (done, total) = counter.split_once('/')?;
    let number = |text: &str| !text.is_empty() && text.chars().all(|c| c.is_ascii_digit());
    if !number(done) || !number(total) {
        return None;
    }
    rest.split_whitespace().nth(1).map(|module| (mark, module))
}

/// Reads the log of a failed `lake build` and returns the errors it reports
/// in the source files of `modules`, as module, line and column, when nothing
/// else explains the failure. Otherwise returns what does: Lake ending with a
/// status other than 1, a line `Lean exited with code`, which Lake prints
/// only when Lean ended otherwise than with 1 after an error, output that
/// Lean or another process wrote besides its messages, a message in another
/// file, a job of another module that failed or warned (warnings fail the
/// build), a failed module without an error in its own file after its job
/// line, any other `error:` or `warning:` line, or a failure summary that is
/// missing or names another module or one that neither warned nor failed
/// with an error in its file. Each job's messages follow its job line; lines
/// without a recognized prefix continue a message, or are `trace:` and
/// `info:` lines, and are skipped.
pub fn confined_errors<'a>(
    status: i32,
    output: &str,
    modules: &'a [String],
) -> Result<Vec<(&'a str, usize, usize)>, Vec<String>> {
    let files: Vec<String> = modules.iter().map(|module| module_file(module)).collect();
    let mut problems = Vec::new();
    let mut note = |problem: String| {
        if !problems.contains(&problem) {
            problems.push(problem);
        }
    };
    if status != 1 {
        note(format!("Lake ended with status {status}"));
    }
    // Each job: its mark, its module and whether its messages include an
    // error in its own file.
    let mut jobs: Vec<(char, &str, bool)> = Vec::new();
    let (mut current, mut errors, mut summary, mut listing) = (None, vec![], vec![], false);
    for line in output.lines() {
        if listing {
            if let Some(name) = line.strip_prefix("- ") {
                summary.push(name.trim());
                continue;
            }
            listing = false;
        }
        let stream = (line.trim_end().strip_prefix("info: ")).and_then(|r| r.strip_suffix(':'));
        if line == FAILURE_SUMMARY {
            (listing, current) = (true, None);
        } else if let Some((mark, module)) = job_line(line) {
            jobs.push((mark, module, false));
            current = Some(jobs.len() - 1);
        } else if let Some(code) = line.strip_prefix("error: Lean exited with code ") {
            note(format!("Lean exited with code {}", code.trim()));
        } else if let Some(stream @ ("stdout" | "stderr" | "stdout/stderr")) = stream {
            // Output besides Lean's messages, such as a panic.
            let writer = current.and_then(|at| jobs.get(at));
            note(format!(
                "{} wrote to {stream}",
                writer.map_or("a process", |job| job.1)
            ));
        } else if let Some((error, file, number, column)) = diagnostic(line) {
            match files.iter().position(|own| own == file) {
                None => note(format!("a message outside the proofs: {line}")),
                Some(index) if error => {
                    let module = modules[index].as_str();
                    errors.push((module, number, column));
                    if let Some(job) = current.and_then(|at| jobs.get_mut(at))
                        && job.1 == module
                    {
                        job.2 = true;
                    }
                }
                Some(_) => {}
            }
        } else if (line.starts_with("error:") && line.trim_end() != "error: build failed")
            || line.starts_with("warning:")
        {
            note(format!("Lake reported {line}"));
        }
    }
    let proof = |name: &str| modules.iter().any(|module| module == name);
    for &(mark, module, own_error) in &jobs {
        if !proof(module) && (mark == '⚠' || mark == '✖') {
            note(format!("{module} did not build"));
        } else if proof(module) && mark == '✖' && !own_error {
            note(format!("{module} failed without an error in its file"));
        }
    }
    if summary.is_empty() {
        note("the build failed without a failure summary".to_string());
    }
    for name in summary {
        let failed = |&(mark, module, own): &(char, &str, bool)| {
            module == name && (mark == '⚠' || (mark == '✖' && own))
        };
        if !proof(name) {
            note(format!("{name} did not build"));
        } else if !jobs.iter().any(failed) {
            note(format!(
                "{name} is in the failure summary without a warning or an error in its file"
            ));
        }
    }
    if problems.is_empty() {
        Ok(errors)
    } else {
        Err(problems)
    }
}

/// Reads the log of a failed `lake build` as [`confined_errors`] does, for
/// the generated modules of a target, those whose names start with `prefix`
/// and a dot and whose files lie below its path: when the build failed in
/// them alone, returns the reason of an untranslated mutant, `generated
/// build: ` and the errors in their files, at most three. That holds when
/// Lake exited with 1, no line says how Lean exited, no process wrote
/// output, every message with a position is in their files and one is an
/// error, only they warned or failed and one failed, each failed one has an
/// error in its file after its job line, no other `error:` or `warning:`
/// line appears but the last `error: build failed`, and the failure summary
/// lists failed ones of them alone, each with an error in its file.
pub fn generated_errors(status: i32, output: &str, prefix: &str) -> Option<String> {
    let dir = format!("{}/", prefix.replace('.', "/"));
    let ours = |module: &str| {
        module
            .strip_prefix(prefix)
            .is_some_and(|r| r.starts_with('.'))
    };
    let (mut held, mut errors, mut summary, mut listing) = (status == 1, vec![], vec![], false);
    let (mut jobs, mut current): (Vec<(char, &str, bool)>, _) = (Vec::new(), None);
    for line in output.lines() {
        if listing && let Some(name) = line.strip_prefix("- ") {
            summary.push(name.trim());
            continue;
        }
        listing = false;
        let stream = (line.trim_end().strip_prefix("info: ")).and_then(|r| r.strip_suffix(':'));
        if line == FAILURE_SUMMARY {
            (listing, current) = (true, None);
        } else if let Some((mark, module)) = job_line(line) {
            held &= ours(module) || !matches!(mark, '⚠' | '✖');
            jobs.push((mark, module, false));
            current = Some(jobs.len() - 1);
        } else if let Some((error, file, number, column)) = diagnostic(line) {
            held &= file.starts_with(&dir);
            let message = line.splitn(3, ": ").nth(2).unwrap_or_default();
            errors.extend(error.then(|| format!("{file}:{number}:{column}: {message}")));
            if let Some(job) = current.and_then(|at| jobs.get_mut(at)) {
                job.2 |= error && module_file(job.1) == file;
            }
        } else {
            let other = line.starts_with("warning:")
                || (line.starts_with("error:") && line.trim_end() != "error: build failed");
            held &= !other && !matches!(stream, Some("stdout" | "stderr" | "stdout/stderr"));
        }
    }
    let failed = |name: &str| jobs.iter().any(|j| j.1 == name && j.0 == '✖' && j.2);
    held &= !errors.is_empty() && jobs.iter().any(|j| j.0 == '✖');
    held &= jobs.iter().all(|j| j.0 != '✖' || j.2) && !summary.is_empty();
    held &= summary.iter().all(|name| ours(name) && failed(name));
    let mut shown = Vec::from_iter(errors.iter().take(3).map(String::as_str));
    shown.extend((errors.len() > 3).then_some("…"));
    held.then(|| format!("generated build: {}", shown.join("; ")))
}

/// The file of a stage's project that prints its declaration ranges.
pub const RANGES_FILE: &str = "Ranges.lean";

/// A Lean command that prints, for each module it names, the range that Lean
/// stored for every declaration of that module, as `kalyx-range <module>
/// <line> <column> <end line> <end column> <kind> <name>`, with the kind
/// `theorem`, `definition` or `other` and the name without its private
/// prefix, and then `kalyx-ranges-module <module> <count>`. A module that the
/// file does not import is printed as `kalyx-ranges-missing <module>`. Its
/// identifiers avoid `name`, which the syntax of the Aeneas library makes a
/// keyword.
const RANGES: &str = r##"
namespace KalyxDeclarationRanges

open Lean Elab Command

def declKind (env : Environment) (n : Name) : String :=
  match env.find? n with
  | some (.thmInfo _) => "theorem"
  | some (.defnInfo _) => "definition"
  | _ => "other"

elab "#kalyx_declaration_ranges " modules:ident* : command => do
  let env ← getEnv
  for arg in modules do
    let moduleName := arg.getId
    match env.getModuleIdx? moduleName with
    | none => IO.println s!"kalyx-ranges-missing {moduleName}"
    | some moduleIdx =>
      let mut printed := 0
      for n in env.header.moduleData[moduleIdx.toNat]!.constNames do
        if let some found ← findDeclarationRangesCore? n then
          let (startPos, stopPos) := (found.range.pos, found.range.endPos)
          IO.println s!"kalyx-range {moduleName} {startPos.line} {startPos.column} {stopPos.line} {stopPos.column} {declKind env n} {privateToUserName n}"
          printed := printed + 1
      IO.println s!"kalyx-ranges-module {moduleName} {printed}"

end KalyxDeclarationRanges
"##;

/// The Lean file that prints the declaration ranges of `modules`. It is not
/// a module file, so that its imports bring the private declarations of the
/// modules, whose ranges it prints too.
pub fn ranges_source(modules: &[String]) -> String {
    let imports = modules.iter().map(|module| format!("import {module}\n"));
    let mut source = String::from("import Lean\n") + &imports.collect::<String>();
    source.push_str(RANGES);
    source + &format!("\n#kalyx_declaration_ranges {}\n", modules.join(" "))
}

/// A top-level declaration of a proof module: the range that Lean stored for
/// it, from its first position to its end as line and column, and the names
/// that Lean stored this range for, each with whether it is a theorem.
#[derive(Debug, PartialEq)]
pub struct Declared {
    pub start: (usize, usize),
    pub end: (usize, usize),
    pub names: BTreeMap<String, bool>,
}

/// The top-level declarations of each proof module, in order: those whose
/// range no other range of the module contains.
///
/// Lean records the range of a declaration command, such as `theorem`, `def`
/// or `instance`, from its documentation comment, attributes and modifiers to
/// its last token, so it covers every message of the declaration, including
/// those Lean places at the start of the command, such as a failed `simp`
/// attribute. Other declarations may have narrower ranges: that of a derived
/// instance is the name of the class it derives. A declaration nested in
/// another one, such as a constructor, a structure field or a `where`
/// function, counts as part of the outer one, and declarations that share a
/// range share it here. Lean records no range for `example` or for commands
/// that declare nothing, such as `variable`, `open`, `namespace`, `section`,
/// `end`, module documentation and the prefix of `omit … in`.
#[derive(Debug)]
pub struct Ranges(BTreeMap<String, Vec<Declared>>);

/// One `kalyx-range` line: module, start, end, name and whether it is a
/// theorem.
type Printed<'a> = (&'a str, (usize, usize), (usize, usize), String, bool);

fn range_line(rest: &str) -> Option<Printed<'_>> {
    let mut fields = rest.splitn(7, ' ');
    let module = fields.next()?;
    let mut number = || fields.next()?.parse::<usize>().ok();
    let (start, end) = ((number()?, number()?), (number()?, number()?));
    let theorem = match fields.next()? {
        "theorem" => true,
        "definition" | "other" => false,
        _ => return None,
    };
    let name = fields.next().filter(|name| !name.is_empty())?;
    (start <= end).then(|| (module, start, end, name.to_string(), theorem))
}

impl Ranges {
    /// Reads the output of the file of [`ranges_source`] for `modules`. Fails
    /// when a module is not counted exactly once, when its count differs from
    /// the ranges read for it, when a line is malformed or names another
    /// module, when a module is not imported, or when a range of a module
    /// starts inside one of its top-level ranges and ends after it (see
    /// [`top_level`]).
    pub fn parse(output: &str, modules: &[String]) -> Result<Self, Vec<String>> {
        let mut problems = Vec::new();
        let mut read: BTreeMap<&str, Vec<Printed<'_>>> =
            BTreeMap::from_iter(modules.iter().map(|module| (module.as_str(), Vec::new())));
        let mut counts: BTreeMap<&str, usize> = BTreeMap::new();
        for line in output.lines() {
            if let Some(rest) = line.strip_prefix("kalyx-range ") {
                if let Some(range) = range_line(rest)
                    && let Some(list) = read.get_mut(range.0)
                {
                    list.push(range);
                } else {
                    problems.push(format!("malformed line: {line}"));
                }
            } else if let Some(rest) = line.strip_prefix("kalyx-ranges-module ") {
                let counted = (rest.split_once(' '))
                    .and_then(|(module, count)| Some((module, count.parse::<usize>().ok()?)))
                    .filter(|(module, _)| read.contains_key(module));
                match counted {
                    Some((module, count)) if counts.insert(module, count).is_some() => {
                        problems.push(format!("{module} is counted twice"));
                    }
                    Some(_) => {}
                    None => problems.push(format!("malformed line: {line}")),
                }
            } else if let Some(module) = line.strip_prefix("kalyx-ranges-missing ") {
                problems.push(format!("{module} is not imported"));
            }
        }
        let mut ranges = BTreeMap::new();
        for (module, entries) in read {
            match counts.get(module) {
                None => problems.push(format!("{module} is not counted")),
                Some(&count) if count != entries.len() => {
                    let read = entries.len();
                    problems.push(format!("{module}: {count} ranges counted, {read} read"));
                }
                Some(_) => {}
            }
            match top_level(entries) {
                Ok(declared) => _ = ranges.insert(module.to_string(), declared),
                Err(problem) => problems.push(format!("{module}: {problem}")),
            }
        }
        problems.is_empty().then_some(Self(ranges)).ok_or(problems)
    }

    /// The top-level declaration of `module` whose range contains the
    /// position, both ends included.
    pub fn at(&self, module: &str, line: usize, column: usize) -> Option<&Declared> {
        let (declared, position) = (self.0.get(module)?, (line, column));
        let after = declared.partition_point(|item| item.start <= position);
        let item = declared.get(after.checked_sub(1)?)?;
        (position <= item.end).then_some(item)
    }

    /// Whether `name` is a top-level theorem of one of the modules.
    pub fn theorem(&self, name: &str) -> bool {
        let mut declared = self.0.values().flatten();
        declared.any(|declared| declared.names.get(name) == Some(&true))
    }
}

/// The ranges no other range contains, in order, with the names of identical
/// ranges together; an error when a range starts inside a top-level range and
/// ends after it. Ranges inside the same top-level range are not compared with
/// each other: only the top-level ones take errors.
fn top_level(mut entries: Vec<Printed<'_>>) -> Result<Vec<Declared>, String> {
    entries.sort_by(|a, b| a.1.cmp(&b.1).then(b.2.cmp(&a.2)));
    let mut kept: Vec<Declared> = Vec::new();
    for (_, start, end, name, theorem) in entries {
        if let Some(last) = kept.last_mut()
            && start <= last.end
        {
            if (start, end) == (last.start, last.end) {
                last.names.insert(name, theorem);
            } else if end > last.end {
                let outer = last.names.keys().next().map_or("", String::as_str);
                return Err(format!("the ranges of {outer} and {name} overlap"));
            }
            continue;
        }
        let names = BTreeMap::from([(name, theorem)]);
        kept.push(Declared { start, end, names });
    }
    Ok(kept)
}

/// Prints the declaration ranges of `modules` in the stage project `project`
/// with the file of [`ranges_source`], as a command of `unit`, and reads
/// them; the inner error says why they make no table.
pub fn declaration_ranges(
    gate: &mut Gate,
    unit: &str,
    project: &Path,
    modules: &[String],
) -> Result<Result<Ranges, Vec<String>>, String> {
    let path = project.join(RANGES_FILE);
    let written = fs::write(&path, ranges_source(modules));
    written.map_err(|error| format!("cannot write {}: {error}", path.display()))?;
    let args = check_args(RANGES_FILE);
    let request = qualify::lake(Site::DeclarationRanges, &args, project);
    let (ran, verdict, _) = gate.run(unit, &request, |_| Ok(()));
    let not_run = || Err(vec![verdict.reason.clone().unwrap_or_default()]);
    Ok(ran.map_or_else(not_run, |ran| ranges_of(&ran, modules)))
}

/// The declaration ranges of `modules` that `ran`, the check of the file of
/// [`ranges_source`], printed, or what makes them no table: Lean failed or
/// was killed, and its output is not read, or its output is not a complete
/// table.
pub fn ranges_of(ran: &Ran, modules: &[String]) -> Result<Ranges, Vec<String>> {
    if let Some(reason) = outcome::killed(ran) {
        return Err(vec![reason]);
    }
    match ran.code() {
        Some(0) => Ranges::parse(&ran.output, modules),
        code => {
            let ended = format!("Lean ended with status {}", code.unwrap_or_default());
            Err([ended].into_iter().chain(errors(&ran.output)).collect())
        }
    }
}

/// The mode, size, modification and change times, and link target by path.
pub type Listing = BTreeMap<PathBuf, (u32, u64, [[i64; 2]; 2], Option<PathBuf>)>;

/// The listing of `roots`, parts of the tool installation that no command
/// may write: each entry below each root, without following links below it.
/// With the listing `before`, it fails, naming up to 20 paths, if they differ.
pub fn listing(roots: &[PathBuf], before: Option<&Listing>) -> Result<Listing, String> {
    listing_of("the tool installation", roots, before)
}

/// The listing of `roots`, `what`, as [`listing`] takes it.
pub fn listing_of(
    what: &str,
    roots: &[PathBuf],
    before: Option<&Listing>,
) -> Result<Listing, String> {
    let mut listing = Listing::new();
    for root in roots {
        let at = |error: std::io::Error| format!("{}: {error}", root.display());
        for entry in WalkDir::new(fs::canonicalize(root).map_err(at)?) {
            let entry = entry.map_err(|error| format!("cannot list {what}: {error}"))?;
            let data = entry.metadata().map_err(|error| error.to_string())?;
            let link = entry.path_is_symlink().then(|| fs::read_link(entry.path()));
            let modified = [data.mtime(), data.mtime_nsec()];
            let times = [modified, [data.ctime(), data.ctime_nsec()]];
            let link = link.transpose().map_err(|error| error.to_string())?;
            listing.insert(entry.into_path(), (data.mode(), data.size(), times, link));
        }
    }
    let before = before.unwrap_or(&listing);
    let mut paths = Vec::from_iter(BTreeSet::from_iter(before.keys().chain(listing.keys())));
    paths.retain(|p| before.get(*p) != listing.get(*p));
    let (count, shown) = (paths.len(), &paths[..paths.len().min(20)]);
    let error = format!("{what} changed during the phase; changed paths ({count})");
    let error = format!("{error}: {shown:?}");
    let listing = (count == 0).then_some(listing);
    listing.ok_or(error)
}

#[cfg(test)]
mod tests {
    //! The texts of `fixtures/base/` are what the pinned Lean 4.35.0 printed
    //! on `darwin-arm64` in the environment of the gate, in stages laid out
    //! as the base round lays them out: the qualification proofs with the
    //! generated modules of their cases, and, in the stage `counter`, the
    //! files of `fixtures/base/counter/` besides. The first line of each
    //! names the command; absolute paths are replaced.

    use std::time::Duration;

    use super::*;
    use crate::check::lean_problems;
    use crate::formal::process::{Ended, Limit, LimitBy};
    use crate::repo::{Entry, Tree};
    use crate::scratch::Scratch;

    fn modules(names: &[&str]) -> Vec<String> {
        names.iter().map(|name| name.to_string()).collect()
    }

    /// A captured text without its first line, which names the command.
    fn captured(text: &str) -> &str {
        text.split_once('\n').expect("a header line").1
    }

    /// A command that ended by itself with `code` and printed `output`.
    fn ran(code: i32, output: &str) -> Ran {
        Ran {
            name: "tool".to_string(),
            group: None,
            ended: Ended::Exited(code),
            limit: Limit {
                duration: Duration::from_secs(1),
                by: LimitBy::Cap,
            },
            seconds: Duration::ZERO,
            stdout: None,
            stderr: None,
            output: output.to_string(),
            survivors: false,
        }
    }

    /// The problems of the source rules in the one file `path` with `text`.
    fn scanned(path: &str, text: &str, tcb: &str) -> Vec<String> {
        let tcb = if tcb.is_empty() {
            "{\"schema\": 1, \"items\": []}"
        } else {
            tcb
        };
        let files = [(path, text), ("verification/tcb.json", tcb)];
        lean_problems(&Tree::from_files(&files), &Layout::PRODUCTION)
    }

    #[test]
    fn a_lean_file_or_trusted_base_that_cannot_be_read_fails_the_scan() {
        let mut tree = Tree::from_files(&[("verification/Kalyx/Spec/A.lean", "module\n")]);
        let unread = "it is not a tracked UTF-8 regular file";
        let problems = lean_problems(&tree, &Layout::PRODUCTION);
        assert_eq!(problems, [format!("verification/tcb.json: {unread}")]);
        tree.insert(
            "verification/tcb.json",
            Entry::File(b"{\"schema\": 1, \"items\": []}".to_vec()),
        );
        tree.insert("verification/Kalyx/Spec/B.lean", Entry::File(vec![0xff]));
        tree.insert(
            "verification/Kalyx/Spec/C.lean",
            Entry::Symlink("A.lean".to_string()),
        );
        let problems = lean_problems(&tree, &Layout::PRODUCTION);
        let path = |file: &str| format!("verification/Kalyx/Spec/{file}.lean: {unread}");
        assert_eq!(problems, [path("B"), path("C")]);
    }

    #[test]
    fn axiom_lists_are_parsed_across_lines() {
        let output = "'A.b' depends on axioms: [propext,\n Classical.choice, Quot.sound]\n'C' does not depend on any axioms\n'D.e' depends on axioms: [sorryAx]\n";
        let parsed = parse_axioms(output);
        assert_eq!(parsed["A.b"], ["propext", "Classical.choice", "Quot.sound"]);
        assert!(parsed["C"].is_empty());
        assert_eq!(parsed["D.e"], ["sorryAx"]);
    }

    #[test]
    fn primed_names_are_parsed() {
        let output = "'A.zero_le'' depends on axioms: [propext]\n'B.x'' does not depend on any axioms\n'C.y' depends on axioms: [Quot.sound]\n";
        let parsed = parse_axioms(output);
        assert_eq!(parsed["A.zero_le'"], ["propext"]);
        assert!(parsed["B.x'"].is_empty());
        assert_eq!(parsed["C.y"], ["Quot.sound"]);
        assert_eq!(parsed.len(), 3);
    }

    #[test]
    fn the_messages_of_the_proofs_are_found_anywhere_in_a_log() {
        let proofs = modules(&["Kalyx.Proofs.Base", "Kalyx.Proofs.Main"]);
        let output = "✖ [2/8] Building KalyxGen.M.Types (234ms)\n\
            error: KalyxGen/M/Types.lean:5:31: Type mismatch\n\
            ✖ [8/8] Building Kalyx.Proofs.Main (195ms)\n\
            error: ./Kalyx/Proofs/Main.lean:1:0: unexpected token 'import'; expected command\n\
            info: Kalyx/Proofs/Main.lean:3:0: 4\n\
            warning: Kalyx/Proofs/Base.lean:8:8: declaration uses `sorry`\n\
            error: Kalyx/Proofs/Main.lean: bad import 'Kalyx.Spec.Missing'\n\
            error: Kalyx/Proofs/Base.lean:12:4: unsolved goals\n\
            error: Lean exited with code 1\n\
            error: build failed\n";
        assert_eq!(
            proof_messages(output, &proofs),
            [
                ("Kalyx.Proofs.Main", 1, 0),
                ("Kalyx.Proofs.Base", 8, 8),
                ("Kalyx.Proofs.Base", 12, 4)
            ]
        );
    }

    #[test]
    fn own_messages_of_a_captured_log_are_counted() {
        // An error in a proof, a warning in a statement file and an error in
        // a generated file; the replayed and failed jobs print the absolute
        // path of each file only in their `trace:` lines.
        let output = captured(include_str!("fixtures/base/build.txt"));
        let own = modules(&[
            "Kalyx.Proofs.Main",
            "Kalyx.Qualification.Arithmetic",
            "Kalyx.Qualification.Checked",
            "Kalyx.Qualification.Models.Arc",
            "Kalyx.Qualification.Models.FromStr",
            "Kalyx.Qualification.SingleLoop",
            "Kalyx.Statements.Warn",
        ]);
        assert_eq!(
            proof_messages(output, &own),
            [
                ("Kalyx.Proofs.Main", 6, 8),
                ("Kalyx.Statements.Warn", 5, 21)
            ]
        );
        assert!(output.contains("error: KalyxGen/Qual/Checked/Funs.lean:47:17: Type mismatch"));
    }

    #[test]
    fn only_the_sorry_warning_of_a_planned_file_is_allowed() {
        // The forms that Lean 4.35.0 printed for a planned file.
        let sorry = "warning: Kalyx/Proofs/Other.lean:12:15: declaration uses `sorry`\n";
        let other = "warning: Kalyx/Proofs/Other.lean:10:26: Variable name `h` is not explicitly referenced.\n\
            \n\
            Hint: The binding can be removed (if unused) or named `_` (if used implicitly).\n\
            Note: This linter can be disabled with `set_option linter.unusedVariables false`\n";
        let planned = modules(&["Kalyx/Proofs/Other.lean"]);
        let log = format!(
            "⚠ [1806/1806] Built Kalyx.Proofs.Other (4.4s)\n{sorry}Build completed successfully (1806 jobs).\n"
        );
        assert!(planned_problems(&log, &planned).is_empty());
        assert_eq!(
            planned_problems(&format!("{other}{sorry}"), &planned),
            [
                "warning: Kalyx/Proofs/Other.lean:10:26: Variable name `h` is not explicitly referenced."
            ]
        );
        // The same warning in a file that is not planned, an error and a
        // message without a position are problems too.
        for line in [
            "warning: Kalyx/Proofs/Main.lean:12:15: declaration uses `sorry`",
            "error: Kalyx/Proofs/Other.lean:12:15: declaration uses `sorry`",
            "warning: Kalyx/Proofs/Other.lean:12:15: declaration uses `sorry` twice",
            "error: build failed",
        ] {
            assert_eq!(planned_problems(line, &planned), [line], "{line}");
        }
    }

    #[test]
    fn a_stage_holds_the_project_files_and_links_the_installation() {
        let scratch = Scratch::new("stage");
        let project = scratch.0.join("export/verification");
        for file in PROJECT_FILES {
            scratch.write(&format!("export/verification/{file}"), file);
        }
        scratch.write("export/verification/Kalyx/Proof.lean", "");
        let backend = scratch.0.join("tools/backend");
        let stage = scratch.0.join("stage");
        let staged = create_stage(&project, &project, &stage, &backend).expect("a new stage");
        assert_eq!(staged, stage.join("verification"));
        for file in PROJECT_FILES {
            assert_eq!(
                fs::read_to_string(staged.join(file)).expect("a project file"),
                file
            );
        }
        // Only the project files are copied.
        assert!(!staged.join("Kalyx").exists());
        let link = |name: &str| fs::read_link(stage.join(LINKS).join(name)).expect("a link");
        assert_eq!(link("aeneas"), backend);
        assert_eq!(link("packages"), backend.join(".lake/packages"));
        // A stage is new.
        let error = create_stage(&project, &project, &stage, &backend).expect_err("a used stage");
        assert!(error.starts_with("cannot create the stage "), "{error}");
        copy_into(&project, &staged, "Kalyx/Proof.lean").expect("copy a module");
        assert!(staged.join("Kalyx/Proof.lean").is_file());
    }

    #[test]
    fn the_lake_commands_have_their_arguments() {
        assert_eq!(
            build_args(&["KalyxGen.Qual.F.Funs"], true),
            ["build", "--no-cache", "--wfail", "KalyxGen.Qual.F.Funs"]
        );
        assert_eq!(
            build_args(&["+A", "+B"], false),
            ["build", "--no-cache", "+A", "+B"]
        );
        assert_eq!(check_args("Audit.lean"), ["env", "lean", "Audit.lean"]);
        assert_eq!(
            module_file("Kalyx.Qualification.F"),
            "Kalyx/Qualification/F.lean"
        );
        assert_eq!(
            errors(
                "✖ [2/2] Building X\nerror: X.lean:1:0: bad\n  warning: no\n error: build failed\n"
            ),
            ["error: X.lean:1:0: bad", "error: build failed"]
        );
    }

    #[test]
    fn named_errors_are_errors() {
        // `lake env lean` prints the name of an error that has one.
        let audit = captured(include_str!("fixtures/base/audit/counter.txt"));
        assert_eq!(
            errors(audit),
            [
                "Audit.lean:4:40: error: Type mismatch",
                "Audit.lean:6:10: error(lean.unknownIdentifier): Unknown identifier `Kalyx.Statements.Counter.Missing`",
            ]
        );
        assert!(reports_error("error(lean.unknownIdentifier): x"));
        for text in ["x_error(y): z", "  f error(x + 1): Nat", "error() : T"] {
            assert!(!reports_error(text), "{text}");
        }
        // The log of a Lake build names none.
        assert_eq!(
            errors(captured(include_str!("fixtures/base/build.txt"))),
            [
                "error: Kalyx/Proofs/Main.lean:6:8: Unknown identifier `no_such_lemma`",
                "error: KalyxGen/Qual/Checked/Funs.lean:47:17: Type mismatch",
                "error: build failed",
            ]
        );
    }

    #[test]
    fn the_tokens_of_lean_text_skip_comments_and_strings() {
        let text = "module -- a comment\n\
            /- a /- nested -/ block axiom -/ def\n\
            /-- a doc /- nested -/ -/ /-! a module doc -/\n\
            \"a \\\"string\\\" axiom\" 'a' '\\'' '\\n' h' x.«y z».w get! find? α₁\n\
            Foo.bar+1";
        let found: Vec<(usize, Token)> = tokens(text);
        let name = |line, name: &str| (line, Token::Name(name.to_string()));
        assert_eq!(
            found,
            [
                name(1, "module"),
                name(2, "def"),
                (3, Token::Doc),
                (3, Token::Doc),
                name(4, "h'"),
                name(4, "x.«y z».w"),
                name(4, "get!"),
                name(4, "find?"),
                name(4, "α₁"),
                name(5, "Foo.bar"),
                (5, Token::Symbol('+')),
                name(5, "1"),
            ]
        );
        // A raw string has no escapes, and ends at a quote with its `#`s;
        // the text of a doc comment starts after `/--`; a number is a name.
        let text = "r\"C:\\\" a r#\"x\"y\"# b /--/ c -/ d 0x1F";
        let doc = (1, Token::Doc);
        assert_eq!(
            tokens(text),
            [
                name(1, "a"),
                name(1, "b"),
                doc,
                name(1, "d"),
                name(1, "0x1F")
            ]
        );
        // The `{}` part of a string is read as code, as an interpolated
        // string reads it; a string that the two readings end apart is
        // reported, and read on as a plain one.
        assert_eq!(
            tokens("s!\"{x} y\" e"),
            [name(1, "s!"), name(1, "x"), name(1, "e")]
        );
        let unread = tokens("\"{\" axiom \"}\"");
        assert_eq!(unread, [(1, Token::Unread), name(1, "axiom")]);
        // A comment or a string that does not end runs to the end.
        assert_eq!(tokens("a /- b"), [name(1, "a")]);
        assert_eq!(tokens("a \"b"), [name(1, "a")]);
        // A line comment ends at its line, whatever it ends with.
        assert_eq!(tokens("-- a \\\nb"), [name(2, "b")]);
    }

    /// What the scan reports for the name `native`.
    const NATIVE: &str = "native, the name of an option of decide";

    #[test]
    fn a_constructor_named_native_passes_the_scan() {
        let path = "verification/Kalyx/Proofs/X.lean";
        let names = "module\n\
            inductive Op where\n  | kernel\n  | native\n\
            theorem a : 1 = 1 := by decide\n\
            def f : Op → Nat\n  | .native => 1\n  | .kernel => 0\n\
            def g := [Op.native, .native]\n\
            def h (cs : Array Config) := cs[0].native\n";
        assert_eq!(scanned(path, names, ""), Vec::<String>::new());
        // What can set the option is reported at the name, wherever it is.
        let sets = "module\n\
            theorem a : 1 = 1 := by decide\n\
            def c : Lean.Parser.Tactic.DecideConfig :=\n  { native := true }\n\
            def d := fun | native => { native }\n\
            theorem b : 1 = 1 := by decide +«native»\n\
            def e := { w with cfgs[0].native := true }\n\
            def f := { w with cfgs[0].native : Bool := true }\n\
            def g : Cfg :=\n  { n := |x|\n    native := true }\n\
            def h : Cfg := id <| { native := true }\n\
            def i := fun | native => {\n    n := f ..\n    native }\n";
        let reported = [4, 5, 6, 7, 8, 11, 12, 15].map(|line| format!("{path}:{line}: {NATIVE}"));
        assert_eq!(scanned(path, sets, ""), reported);
    }

    #[test]
    fn a_native_decision_in_a_handwritten_file_fails_the_scan() {
        let path = "verification/Kalyx/Proofs/X.lean";
        let text = "module\n\
            \n\
            theorem a : 2 ^ 10 = 1024 := by native_decide\n\
            theorem b : 3 ^ 5 = 243 := by decide +native\n\
            theorem c : 3 ^ 5 = 243 := by decide  +native\n\
            theorem d : 3 ^ 5 = 243 := by\n  \
              decide\n    \
                +kernel +native\n\
            theorem e (x y : BitVec 8) : x &&& y = y &&& x := by bv_decide\n\
            theorem f : 3 ^ 5 = 243 := by decide +kernel\n\
            -- native_decide in a comment\n\
            /- bv_decide, decide +native -/\n\
            def s := \"decide +native native_decide\"\n\
            def native_decide_count := 1\n\
            theorem g : 3 ^ 5 = 243 := by decide (native := true)\n\
            theorem h : 3 ^ 5 = 243 := by decide -kernel +native\n\
            theorem i : 3 ^ 5 = 243 := by decide (config := { native := true })\n\
            def r := r\"C:\\\"\n\
            theorem j : 2 ^ 10 = 1024 := by native_decide\n\
            def u := s!\"{x}\"\n";
        let problems = |tcb: &str| scanned(path, text, tcb);
        assert_eq!(
            problems(""),
            [
                format!("{path}:3: native_decide"),
                format!("{path}:4: {NATIVE}"),
                format!("{path}:5: {NATIVE}"),
                format!("{path}:8: {NATIVE}"),
                format!("{path}:9: bv_decide"),
                format!("{path}:15: {NATIVE}"),
                format!("{path}:16: {NATIVE}"),
                format!("{path}:17: {NATIVE}"),
                format!("{path}:19: native_decide"),
            ]
        );
        // The file passes with an item of the trusted base for it, and only
        // for it.
        let item = |file: &str| {
            format!(
                "{{\"schema\": 1, \"items\": [{{\"kind\": \"native-decision\", \"file\": \"{file}\", \
                 \"declaration\": \"Kalyx.Proofs.X.a\", \"reason\": \"r\"}}]}}"
            )
        };
        assert!(problems(&item(path)).is_empty());
        assert_eq!(problems(&item("verification/Kalyx/Proofs/Y.lean")).len(), 9);
        // A string that an interpolated string would read on is reported,
        // and the code after it is still read.
        let text =
            "module\ndef v := \"{\" ++ \"}\"\ntheorem k : 2 ^ 10 = 1024 := by native_decide\n";
        let unread = format!("{path}:2: a string that reads otherwise as interpolated");
        assert_eq!(
            scanned(path, text, ""),
            [unread, format!("{path}:3: native_decide")]
        );
        // A trusted base that cannot be read fails the step.
        let error = problems("{\"schema\": 1, \"items\": [{\"kind\": \"other\"}]}");
        assert!(
            error[0].starts_with("verification/tcb.json: unknown variant `other`"),
            "{error:?}"
        );
    }

    #[test]
    fn a_handwritten_axiom_outside_the_externals_fails_the_scan() {
        let text = "module\n\
            \n\
            axiom x1 : False\n\
            public axiom x2 : False\n\
            @[simp] axiom x3 : False\n\
            axiom\n  x4 : False\n\
            open Foo in axiom x5 : False\n\
            set_option pp.all true in axiom x6 : False\n\
            /- c -/ axiom x7 : False\n\
            def y := 1 axiom x8 : False\n\
            -- axiom in a comment\n\
            /-- axiom in a doc comment -/\n\
            def s := \"axiom\"\n\
            def axiom_count := 1\n\
            def z := Foo.axiom\n\
            def «axiom» := 1\n\
            def r := r\"C:\\\"\n\
            axiom x9 : False\n\
            /--/ \" -/ axiom x10 : False -- \"\n";
        for path in [
            "verification/Kalyx/Spec/A.lean",
            "verification/Kalyx/Proofs/B.lean",
        ] {
            let lines = [3, 4, 5, 6, 8, 9, 10, 11, 19, 20];
            let expected: Vec<String> = (lines.iter())
                .map(|line| format!("{path}:{line}: axiom"))
                .collect();
            assert_eq!(scanned(path, text, ""), expected);
        }
        let externals = "verification/externals/Qual/X/FunsExternal.lean";
        assert!(scanned(externals, text, "").is_empty());
    }

    #[test]
    fn hand_written_lean_files_are_module_files_in_the_two_directories() {
        let problems = |path: &str, text: &str| scanned(path, text, "");
        assert_eq!(
            problems("verification/Kalyx/Spec/A.lean", "import Kalyx.Spec.B\n"),
            ["verification/Kalyx/Spec/A.lean is not a module file: its header has no `module`"]
        );
        for path in [
            "verification/Kalyx.lean",
            "verification/Other/Foo.lean",
            "verification/KalyxGen/Qual/A/Funs.lean",
        ] {
            assert_eq!(
                problems(path, "module\n"),
                [format!(
                    "{path} is a Lean file outside verification/Kalyx/ and verification/externals/"
                )]
            );
        }
        // Lean files elsewhere in the repository are not hand-written Lean
        // of the project.
        assert!(problems("xtask/src/formal/fixtures/A.lean", "axiom a : False\n").is_empty());
        // The committed files keep the rules.
        let tree = Tree::load(&crate::repo::root()).expect("the repository is readable");
        assert_eq!(
            lean_problems(&tree, &Layout::PRODUCTION),
            Vec::<String>::new()
        );
    }

    #[test]
    fn native_decision_axioms_are_recognised_by_name() {
        // The forms that `#print axioms` printed for the native decisions
        // of a module file and of a file that is not a module, and the
        // library's own.
        for axiom in [
            "_private.Kalyx.Proofs.Native.0.Kalyx.Proofs.Native.n_native_decide._native.native_decide.ax_1_1",
            "_private.Kalyx.Proofs.Native.0.Kalyx.Proofs.Native.n_decide_native._native.decide.ax_1_1",
            "_private.Kalyx.Proofs.Native.0.Kalyx.Proofs.Native.n_bv_decide._native.bv_decide.ax_1_5",
            "_private.Kalyx.Proofs.Native.0.Kalyx.Proofs.Native.a_rather_long_theorem_name_to_force_the_axiom_list_to_wrap_across_lines'._native.bv_decide.ax_1_6",
            "nm_two._native.native_decide.ax_1_2",
            "_private.Aeneas.Tactic.Solver.BvTac.Lemmas.0.Aeneas.Std.U64.bv_mod_size._native.bv_decide.ax_1_5",
        ] {
            assert!(is_native(axiom), "{axiom}");
        }
        for axiom in [
            "Kalyx.native.ax_1_1",
            "foo_native.decide",
            "Quot.sound",
            "sorryAx",
        ] {
            assert!(!is_native(axiom), "{axiom}");
        }
        // An item of the trusted base names the declaration; its private
        // axioms match without the private prefix, and only its own.
        let tcb = vec![Item::NativeDecision {
            file: "verification/Kalyx/Proofs/Native.lean".to_string(),
            declaration: "Kalyx.Proofs.Native.n_bv_decide".to_string(),
            reason: "measured".to_string(),
        }];
        // The axioms that the audit saw, each declared in that module.
        let mut sources = Sources {
            tcb,
            native: BTreeMap::from([
                "_private.Kalyx.Proofs.Native.0.Kalyx.Proofs.Native.n_bv_decide._native.bv_decide.ax_1_5",
                "Kalyx.Proofs.Native.n_bv_decide._native.native_decide.ax_1_1",
                "_private.Kalyx.Proofs.Native.0.Kalyx.Proofs.Native.n_bv_decide2._native.bv_decide.ax_1_5",
                "_private.Kalyx.Proofs.Native.0.Kalyx.Proofs.Native.n_native_decide._native.native_decide.ax_1_1",
            ].map(|axiom| (axiom.to_string(), "Kalyx.Proofs.Native".to_string()))),
            layout: Some(Layout::PRODUCTION),
            ..Sources::default()
        };
        let allowed = |axiom: &str, sources: &Sources| allows(Kind::Target, axiom, sources);
        let private = "_private.Kalyx.Proofs.Native.0.Kalyx.Proofs.Native.n_bv_decide._native.bv_decide.ax_1_5";
        assert!(allowed(private, &sources));
        assert!(allowed(
            "Kalyx.Proofs.Native.n_bv_decide._native.native_decide.ax_1_1",
            &sources
        ));
        assert!(!allowed(
            "_private.Kalyx.Proofs.Native.0.Kalyx.Proofs.Native.n_bv_decide2._native.bv_decide.ax_1_5",
            &sources
        ));
        assert!(!allowed(
            "_private.Kalyx.Proofs.Native.0.Kalyx.Proofs.Native.n_native_decide._native.native_decide.ax_1_1",
            &sources
        ));
        // An axiom of the name that another module declares, or that the
        // audit did not place, is not the item's.
        sources
            .native
            .insert(private.to_string(), "Kalyx.Proofs.Forged".to_string());
        assert!(!allowed(private, &sources));
        sources.native.remove(private);
        assert!(!allowed(private, &sources));
        // What the audit printed for a native decision, and for an axiom of
        // its name that another module adds without the kernel.
        let audit = audit_output(captured(include_str!("fixtures/base/audit/native.txt")));
        let tcb = vec![Item::NativeDecision {
            file: "verification/Kalyx/Proofs/Native.lean".to_string(),
            declaration: "Kalyx.Proofs.Native.n".to_string(),
            reason: "measured".to_string(),
        }];
        let sources = Sources {
            tcb,
            native: audit.native.clone(),
            layout: Some(Layout::PRODUCTION),
            ..Sources::default()
        };
        let judged = |theorem: &str| {
            let axioms = &audit.theorems[theorem].1;
            Vec::from_iter(axioms.iter().map(|axiom| allowed(axiom, &sources)))
        };
        assert_eq!(judged("Kalyx.Proofs.Native.n"), [true]);
        assert_eq!(judged("Kalyx.Proofs.Forged.f"), [false]);
        assert_eq!(
            audit.native["Kalyx.Proofs.Native.n._native.native_decide.ax_9_9"],
            "Kalyx.Proofs.Forged"
        );
        assert!(!allowed("Kalyx.Proofs.Native.n_bv_decide.helper", &sources));
    }

    #[test]
    fn a_native_decision_item_admits_only_the_module_of_its_own_file() {
        // Whether an item of `file` admits, in `layout`, the native decision
        // of `P.d` that `module` declares.
        let admits = |module: &str, file: &str, layout: Option<Layout>| {
            let axiom = format!("_private.{module}.0.P.d._native.bv_decide.ax_1_5");
            let sources = Sources {
                tcb: vec![Item::NativeDecision {
                    file: file.to_string(),
                    declaration: "P.d".to_string(),
                    reason: "r".to_string(),
                }],
                native: BTreeMap::from([(axiom.clone(), module.to_string())]),
                layout,
                ..Sources::default()
            };
            allows(Kind::Target, &axiom, &sources)
        };
        let production = Some(Layout::PRODUCTION);
        // A module of the library and a generated one are not hand-written,
        // whatever file the item names.
        for (module, file) in [
            ("Aeneas.B", "verification/Kalyx/Aeneas/B.lean"),
            ("Aeneas.B", "verification/Aeneas/B.lean"),
            ("KalyxGen.B", "verification/KalyxGen/B.lean"),
        ] {
            assert!(!admits(module, file, production), "{file}");
        }
        // A hand-written module is that of its path in the project of the
        // layout, and without a layout there is none.
        let own = "verification/Kalyx/Proofs/N.lean";
        let other = "verification/qualification/calibration/Kalyx/Proofs/N.lean";
        let calibration = Some(Layout::CALIBRATION);
        for (file, layout, admitted) in [
            (own, production, true),
            (other, production, false),
            (other, calibration, true),
            (own, calibration, false),
            (own, None, false),
        ] {
            assert_eq!(admits("Kalyx.Proofs.N", file, layout), admitted, "{file}");
        }
    }

    #[test]
    fn a_library_native_decision_item_admits_the_native_decisions_of_its_lemma_alone() {
        // The axioms that the Aeneas Lean library declares for the native
        // decisions of its lemmas, as the audit places them.
        let source = "Aeneas.Tactic.Solver.BvTac.Lemmas";
        let axiom = |lemma: &str| {
            format!("_private.{source}.0.Aeneas.Std.{lemma}._native.bv_decide.ax_1_5")
        };
        let (u8, u16) = (axiom("U8.bv_mod_size"), axiom("U16.bv_mod_size"));
        let mut sources = Sources {
            native: BTreeMap::from([
                (u8.clone(), source.to_string()),
                (u16.clone(), source.to_string()),
            ]),
            ..Sources::default()
        };
        let item = |source: &str| Item::LibraryNativeDecision {
            source: source.to_string(),
            declaration: "Aeneas.Std.U8.bv_mod_size".to_string(),
            reason: "Reviewed.".to_string(),
        };
        // Without an item, the audit rejects it.
        assert!(!allows(Kind::Target, &u8, &sources));
        sources.tcb = vec![item(source)];
        assert!(allows(Kind::Target, &u8, &sources));
        for kind in [Kind::Specification, Kind::Qualification] {
            assert!(!allows(kind, &u8, &sources));
        }
        // Another lemma of the same module is not the item's.
        assert!(!allows(Kind::Target, &u16, &sources));
        // Nor is an axiom of the name that another module declares, an item
        // whose source is not the module that declares it, or another form.
        sources
            .native
            .insert(u8.clone(), "Kalyx.Proofs.Forged".to_string());
        assert!(!allows(Kind::Target, &u8, &sources));
        sources.native.insert(u8.clone(), source.to_string());
        sources.tcb = vec![item("Aeneas.Tactic.Solver.BvTac")];
        assert!(!allows(Kind::Target, &u8, &sources));
        sources.tcb = vec![item(source)];
        for other in [
            "Aeneas.Std.U8.bv_mod_size._native.bv_decide.ax_1_5".to_string(),
            u8.replace("bv_decide", "omega"),
            u8.replace("ax_1_5", "ax_1"),
        ] {
            sources.native.insert(other.clone(), source.to_string());
            assert!(!allows(Kind::Target, &other, &sources), "{other}");
        }
        // The registry reads the kind, with its fields alone and a source
        // that starts with `Aeneas.` alone.
        let text = |source: &str, extra: &str| {
            format!(
                "{{\"schema\": 1, \"items\": [{{\"kind\": \"library-native-decision\", \"source\": \"{source}\", \"declaration\": \"Aeneas.Std.U8.bv_mod_size\", \"reason\": \"Reviewed.\"{extra}}}]}}"
            )
        };
        assert_eq!(load_tcb(&text(source, "")), Ok(vec![item(source)]));
        assert!(load_tcb(&text(source, ", \"file\": \"f\"")).is_err());
        for outside in [
            "Kalyx.Statements.P",
            "KalyxGen.P.Funs",
            "Aeneas",
            "AeneasX.Y",
        ] {
            let refused = format!(
                "library-native-decision {outside} Aeneas.Std.U8.bv_mod_size: its source is not \
                 a module of the Aeneas Lean library"
            );
            assert_eq!(load_tcb(&text(outside, "")), Err(refused));
        }
    }

    #[test]
    fn a_native_decision_axiom_cannot_be_registered_in_axioms_json() {
        let file = |name: &str| {
            format!(
                "{{\"schema\": 1, \"axioms\": [{{\"name\": \"{name}\", \"source\": \"Aeneas.Std.Slice\", \"reason\": \"r\"}}]}}"
            )
        };
        let library = "Aeneas.Std.core.slice.Slice.get_unchecked_SliceIndexUsizeSlice_spec";
        assert_eq!(
            load_axioms(&file(library)),
            Ok(BTreeSet::from([library.to_string()]))
        );
        let native = "_private.Aeneas.Tactic.Solver.BvTac.Lemmas.0.Aeneas.Std.U8.bv_mod_size._native.bv_decide.ax_1_5";
        assert_eq!(
            load_axioms(&file(native)),
            Err(format!("{native} is the axiom of a native decision"))
        );
        assert_eq!(
            load_axioms("{\"schema\": 2, \"axioms\": []}"),
            Err("schema 2 where 1 is expected".to_string())
        );
        for text in [
            "{\"schema\": 1, \"axioms\": [{\"name\": \"a\", \"source\": \"b\"}]}",
            "{\"schema\": 1, \"axioms\": [], \"other\": 1}",
        ] {
            assert!(load_axioms(text).is_err(), "{text}");
        }
        assert!(load_tcb("{\"schema\": 1, \"items\": [{\"kind\": \"axiom-pattern\", \"prefix\": \"P\", \"reason\": \"r\", \"file\": \"f\"}]}").is_err());
    }

    #[test]
    fn the_allowlist_is_one_table_by_kind() {
        let sources = Sources {
            case: vec!["case.declared".to_string()],
            registry: BTreeSet::from(["Aeneas.Std.registered".to_string()]),
            tcb: vec![
                Item::NativeDecision {
                    file: "verification/Kalyx/Proofs/N.lean".to_string(),
                    declaration: "Kalyx.Proofs.N.n".to_string(),
                    reason: "r".to_string(),
                },
                Item::AxiomPattern {
                    prefix: "KalyxGen.Qual.Arithmetic".to_string(),
                    reason: "r".to_string(),
                },
            ],
            declared: BTreeSet::from([
                "KalyxGen.Qual.Arithmetic.f".to_string(),
                "KalyxGen.Qual.ArithmeticX.g".to_string(),
                "Aeneas.Std.registered._native.decide.ax_1_1".to_string(),
                "KalyxGen.Qual.Arithmetic.f._native.decide.ax_1_1".to_string(),
            ]),
            native: BTreeMap::from([
                ("Kalyx.Proofs.N.n._native.decide.ax_1_1", "Kalyx.Proofs.N"),
                (
                    "Kalyx.Proofs.N.n._native.decide.ax_9_9",
                    "Kalyx.Proofs.Forged",
                ),
                ("Aeneas.Std.registered._native.decide.ax_1_1", "Aeneas.Std"),
            ])
            .into_iter()
            .map(|(axiom, module)| (axiom.to_string(), module.to_string()))
            .collect(),
            layout: Some(Layout::PRODUCTION),
        };
        // Each source, and what each kind admits from it.
        let rows = [
            ("propext", [true, true, true]),
            ("Quot.sound", [true, true, true]),
            ("case.declared", [false, true, false]),
            ("Aeneas.Std.registered", [false, false, true]),
            (
                "Kalyx.Proofs.N.n._native.decide.ax_1_1",
                [false, false, true],
            ),
            ("KalyxGen.Qual.Arithmetic.f", [false, false, true]),
            // A prefix matches whole components, of declared axioms only.
            ("KalyxGen.Qual.ArithmeticX.g", [false, false, false]),
            ("KalyxGen.Qual.Arithmetic.forged", [false, false, false]),
            // Only an item for its declaration admits a native decision,
            // declared in the module of the item's file.
            (
                "Kalyx.Proofs.N.n._native.decide.ax_9_9",
                [false, false, false],
            ),
            (
                "Aeneas.Std.registered._native.decide.ax_1_1",
                [false, false, false],
            ),
            // No pattern admits one, even when a generated file declares it.
            (
                "KalyxGen.Qual.Arithmetic.f._native.decide.ax_1_1",
                [false, false, false],
            ),
            ("sorryAx", [false, false, false]),
        ];
        let kinds = [Kind::Specification, Kind::Qualification, Kind::Target];
        for (axiom, admitted) in rows {
            for (kind, admitted) in kinds.into_iter().zip(admitted) {
                assert_eq!(allows(kind, axiom, &sources), admitted, "{kind:?} {axiom}");
            }
        }
        assert_eq!(KINDS.map(|(kind, _)| kind), kinds);
        let native = Sources {
            case: vec!["x._native.decide.ax_1_1".to_string()],
            ..Sources::default()
        };
        assert!(!allows(
            Kind::Qualification,
            "x._native.decide.ax_1_1",
            &native
        ));
    }

    #[test]
    fn a_theorem_of_a_target_must_be_reported_in_a_proof_module_with_admitted_axioms() {
        let modules = ["Kalyx.Proofs.T".to_string()];
        let reported = |module: &str, axioms: &[&str]| {
            let axioms = Vec::from_iter(axioms.iter().map(|axiom| axiom.to_string()));
            (module.to_string(), axioms)
        };
        let audit = Audit {
            theorems: BTreeMap::from([
                ("T.a".to_string(), reported("Kalyx.Proofs.T", &["propext"])),
                (
                    "T.b".to_string(),
                    reported("Kalyx.Proofs.T", &["Kalyx.T.ax"]),
                ),
                ("T.c".to_string(), reported("Kalyx.Proofs.Other", &[])),
            ]),
            errors: BTreeMap::from([(9, vec!["error: in the audit file".to_string()])]),
            ..Audit::default()
        };
        let names = ["T.a", "T.b", "T.c", "T.d"].map(String::from);
        let theorems = Vec::from_iter(&names);
        let problems = target_problems(&audit, &theorems, &modules, &Sources::default());
        assert_eq!(
            problems,
            [
                "error: in the audit file",
                "T.b depends on Kalyx.T.ax",
                "the audit did not report T.c in a proof module",
                "the audit did not report T.d in a proof module",
            ]
        );
        // An axiom of the registry, such as a trusted axiom of the target,
        // is admitted.
        let sources = Sources {
            registry: BTreeSet::from(["Kalyx.T.ax".to_string()]),
            ..Sources::default()
        };
        let problems = target_problems(&audit, &theorems[1..2], &modules, &sources);
        assert_eq!(problems, ["error: in the audit file"]);
    }

    #[test]
    fn the_root_module_imports_every_module_below_both_namespaces() {
        let modules: BTreeSet<String> = [
            "KalyxGen.Qual.SingleLoop.Types",
            "Kalyx.Statements.Counter",
            "KalyxGen.Qual.Arithmetic.Funs",
            "Kalyx.Qualification.Models.FromStr",
            "Kalyx.Proofs.Other",
            "Kalyx.Qualification.Arithmetic",
            "KalyxGen.Qual.Checked.Funs",
            "Kalyx.HB.Fixture",
            "Kalyx.Spec.Counter",
            "KalyxGen.Qual.Checked.Types",
            "Kalyx.Qualification.Models.Arc",
            "Kalyx.Proofs.Counter",
            "KalyxGen.Qual.SingleLoop.Funs",
            "Kalyx.Qualification.SingleLoop",
            "KalyxGen.Qual.Arithmetic.Types",
            "Kalyx.Qualification.Checked",
        ]
        .map(str::to_string)
        .into();
        // The root that the stage `counter` built.
        assert_eq!(
            root_source(&modules),
            include_str!("fixtures/base/root.lean")
        );
        assert_eq!(
            root_source(&BTreeSet::from(["B".to_string(), "A.C".to_string()])),
            "module\n\npublic import A.C\npublic import B\n"
        );
    }

    #[test]
    fn the_audit_file_checks_each_statement_and_lists_the_theorems() {
        let qualification = [
            "Kalyx.Qualification.Arithmetic",
            "Kalyx.Qualification.Checked",
            "Kalyx.Qualification.Models.Arc",
            "Kalyx.Qualification.Models.FromStr",
            "Kalyx.Qualification.SingleLoop",
        ];
        // The audit files that the two stages ran, but for their header.
        assert_eq!(
            audit_source("Kalyx", &[], &modules(&qualification)),
            importing_lean(include_str!("fixtures/base/audit/base.lean"))
        );
        let statement = |name: &str, theorem: &str, state| Statement {
            name: name.to_string(),
            theorem: theorem.to_string(),
            module: "Kalyx.Proofs.Counter".to_string(),
            state,
        };
        // A planned statement has no example, and its theorem is not
        // audited.
        let statements = [
            statement(
                "Kalyx.Statements.Counter.S",
                "Kalyx.Proofs.Counter.t",
                State::Proved,
            ),
            statement(
                "Kalyx.Statements.Counter.Later",
                "Kalyx.Proofs.Other.u",
                State::Planned,
            ),
            statement(
                "Kalyx.Proofs.Other.P",
                "Kalyx.Proofs.Other.v",
                State::Proved,
            ),
            statement(
                "Kalyx.Statements.Counter.Missing",
                "Kalyx.Proofs.Counter.s",
                State::Proved,
            ),
            statement(
                "Kalyx.Statements.Counter.W",
                "Kalyx.Proofs.Coerced.c",
                State::Proved,
            ),
        ];
        let mut own = modules(&[
            "Kalyx.HB.Fixture",
            "Kalyx.Proofs.Coerced",
            "Kalyx.Proofs.Counter",
            "Kalyx.Proofs.Other",
        ]);
        own.extend(modules(&qualification));
        own.extend(modules(&["Kalyx.Spec.Counter", "Kalyx.Statements.Counter"]));
        let source = audit_source("Kalyx", &statements, &own);
        let captured = include_str!("fixtures/base/audit/counter.lean");
        assert_eq!(source, importing_lean(captured));
        let line = source.lines().nth(FIRST_EXAMPLE - 1);
        assert_eq!(
            line,
            Some("example : Kalyx.Statements.Counter.S := Kalyx.Proofs.Counter.t")
        );
        // Each line from the first `example` on is where the capture had it,
        // so that the lines of its errors name the same `example`.
        let from =
            |text: &str| Vec::from_iter(text.lines().skip(FIRST_EXAMPLE - 1).map(String::from));
        assert_eq!(from(&source), from(captured));
    }

    /// The audit file `captured`, as the stages of the captures ran it, with
    /// the header that [`audit_source`] writes now: `import Lean` before the
    /// import of the root, in place of the empty line after the header.
    fn importing_lean(captured: &str) -> String {
        let (header, rest) = captured.split_once("\n\n").expect("a header");
        format!("import Lean\n{header}\n{rest}")
    }

    #[test]
    fn the_audit_file_imports_lean_before_its_root() {
        // Its programs use `Lean.Elab.Command`, which a root that imports no
        // module, as that of the qualification job of the calibration, does
        // not bring; the first `example` stays on its line.
        let statement = Statement {
            name: "Kalyx.Statements.S".to_string(),
            theorem: "Kalyx.Proofs.t".to_string(),
            module: "Kalyx.Proofs".to_string(),
            state: State::Proved,
        };
        let source = audit_source("Kalyx", &[statement], &[]);
        let header = [
            "import Lean",
            "import Kalyx",
            "set_option pp.privateNames true",
            "example : Kalyx.Statements.S := Kalyx.Proofs.t",
        ];
        assert_eq!(Vec::from_iter(source.lines().take(FIRST_EXAMPLE)), header);
        let empty = audit_source("Kalyx", &[], &[]);
        assert!(empty.starts_with(&header[..3].join("\n")), "{empty}");
        assert_eq!(
            empty.lines().nth(FIRST_EXAMPLE),
            Some("open Lean Elab Command in")
        );
    }

    #[test]
    fn the_audit_output_is_read_by_module() {
        let audit = audit_output(captured(include_str!("fixtures/base/audit/counter.txt")));
        assert_eq!(audit.modules.len(), 11);
        assert!(audit.modules.contains("Kalyx.Spec.Counter"));
        let theorem = |name: &str| {
            audit
                .theorems
                .get(name)
                .map(|(module, axioms)| (module.as_str(), axioms.join(", ")))
        };
        assert_eq!(
            theorem("Kalyx.Proofs.Counter.t"),
            Some(("Kalyx.Proofs.Counter", "propext, Quot.sound".to_string()))
        );
        assert_eq!(
            theorem("Kalyx.Proofs.Other.v"),
            Some(("Kalyx.Proofs.Other", String::new()))
        );
        assert_eq!(
            theorem("alloc.sync.Arc.mk.injEq"),
            Some(("Kalyx.Qualification.Models.Arc", "propext".to_string()))
        );
        assert_eq!(
            theorem("Aeneas.Std.U64.checked_add_bv_spec.match_1.congr_eq_1"),
            Some(("Kalyx.Qualification.Checked", String::new()))
        );
        // Planned and private theorems are not audited; the private one has
        // its range.
        assert_eq!(theorem("Kalyx.Proofs.Other.u"), None);
        assert_eq!(audit.theorems.len(), 13);
        let range = |name: &str| {
            audit
                .ranges
                .get(name)
                .map(|(module, line)| (module.as_str(), *line))
        };
        assert_eq!(range("Kalyx.HB.fx"), Some(("Kalyx.HB.Fixture", 7)));
        assert_eq!(
            range("Kalyx.Proofs.Other.u"),
            Some(("Kalyx.Proofs.Other", 12))
        );
        assert_eq!(
            range("_private.Kalyx.Proofs.Counter.0.Kalyx.Proofs.Counter.helper"),
            Some(("Kalyx.Proofs.Counter", 15))
        );
        assert_eq!(audit.ranges.len(), 10);
        // The module of each statement, and whether the theorem has exactly
        // its type: `t` proves the weaker `W`, and `c` proves `T` of the
        // proofs, which their coercion to `W` lets its `example` check.
        let found = |module: &str, exact| (Some(module.to_string()), exact);
        assert_eq!(
            audit.statements,
            BTreeMap::from([
                (
                    "Kalyx.Proofs.Other.P".to_string(),
                    found("Kalyx.Proofs.Other", true)
                ),
                (
                    "Kalyx.Statements.Counter.Missing".to_string(),
                    (None, false)
                ),
                (
                    "Kalyx.Statements.Counter.S".to_string(),
                    found("Kalyx.Statements.Counter", false)
                ),
                (
                    "Kalyx.Statements.Counter.W".to_string(),
                    found("Kalyx.Statements.Counter", false)
                ),
            ])
        );
        assert!(audit.native.is_empty());
        // The errors of the examples at lines 4 and 6, as plain `lean`
        // prints them, with or without the name of the error; the example
        // of `c` at line 7 checks.
        assert_eq!(
            audit.errors,
            BTreeMap::from([
                (4, vec!["Audit.lean:4:40: error: Type mismatch".to_string()]),
                (
                    6,
                    vec!["Audit.lean:6:10: error(lean.unknownIdentifier): Unknown identifier `Kalyx.Statements.Counter.Missing`".to_string()]
                ),
            ])
        );
        // The stage of today's tree.
        let base = audit_output(captured(include_str!("fixtures/base/audit/base.txt")));
        assert_eq!(base.modules.len(), 5);
        assert_eq!(base.theorems.len(), 8);
        assert!(base.errors.is_empty() && base.statements.is_empty());
        // Wrapped lists, primed and private names, as `#print axioms`
        // printed them.
        let output = "kalyx-audit module Kalyx.Proofs.PrivAx\n\
            'Kalyx.Proofs.PrivAx.tp' depends on axioms: [propext,\n \
            Classical.choice,\n \
            Quot.sound,\n \
            _private.Kalyx.Proofs.PrivAx.0.Kalyx.Proofs.PrivAx.hidden]\n\
            kalyx-audit range Kalyx.Proofs.PrivAx.tp 9\n\
            kalyx-audit module Kalyx.Proofs.Native\n\
            'Kalyx.Proofs.Native.long'' depends on axioms: [propext,\n \
            _private.Kalyx.Proofs.Native.0.Kalyx.Proofs.Native.long'._native.bv_decide.ax_1_6]\n\
            kalyx-audit range Kalyx.Proofs.Native.long' 12\n";
        let audit = audit_output(output);
        assert_eq!(
            audit.theorems["Kalyx.Proofs.PrivAx.tp"].1,
            [
                "propext",
                "Classical.choice",
                "Quot.sound",
                "_private.Kalyx.Proofs.PrivAx.0.Kalyx.Proofs.PrivAx.hidden"
            ]
        );
        assert_eq!(
            audit.theorems["Kalyx.Proofs.Native.long'"].0,
            "Kalyx.Proofs.Native"
        );
        assert_eq!(
            audit.ranges["Kalyx.Proofs.Native.long'"],
            ("Kalyx.Proofs.Native".to_string(), 12)
        );
    }

    #[test]
    fn the_heartbeats_of_a_known_fixture_are_read() {
        // The heartbeat copies that the stages ran, what Lean printed for
        // each, and the line of the declaration range of each theorem from
        // the audit of the stage `counter`.
        let captures = [
            (
                include_str!("fixtures/base/heartbeats/Kalyx/HB/Fixture.lean"),
                include_str!("fixtures/base/heartbeats/Kalyx/HB/Fixture.json"),
                "Kalyx.HB.fx",
                253,
            ),
            (
                include_str!("fixtures/base/heartbeats/Kalyx/Qualification/Arithmetic.lean"),
                include_str!("fixtures/base/heartbeats/Kalyx/Qualification/Arithmetic.json"),
                "Kalyx.Qualification.Arithmetic.mul_mod_spec",
                1331,
            ),
            (
                include_str!("fixtures/base/heartbeats/Kalyx/Qualification/Checked.lean"),
                include_str!("fixtures/base/heartbeats/Kalyx/Qualification/Checked.json"),
                "Kalyx.Qualification.Checked.add_within_spec",
                4369,
            ),
            (
                include_str!("fixtures/base/heartbeats/Kalyx/Qualification/SingleLoop.lean"),
                include_str!("fixtures/base/heartbeats/Kalyx/Qualification/SingleLoop.json"),
                "Kalyx.Qualification.SingleLoop.charge_each_spec",
                5500,
            ),
        ];
        let audit = audit_output(captured(include_str!("fixtures/base/audit/counter.txt")));
        for (copy, output, theorem, count) in captures {
            let original = copy.replacen(&format!("{COUNT}\n"), "", 1);
            let line = audit.ranges[theorem].1;
            let (written, inserted) = heartbeat_copy(&original, &[(theorem.to_string(), line)]);
            assert_eq!(written, copy, "{theorem}");
            assert_eq!(inserted, BTreeMap::from([(line, theorem.to_string())]));
            let counts = heartbeats(output, &inserted);
            assert_eq!(counts, BTreeMap::from([(theorem.to_string(), count)]));
            // The known count, which the header records, is the smallest
            // limit with which the declaration elaborates: the count is never
            // below it and at most 2 % plus 50 above it.
            let known: u64 = (output.lines().next())
                .and_then(|header| header.split_once("known count "))
                .and_then(|(_, rest)| rest.split(',').next())
                .and_then(|known| known.parse().ok())
                .expect("the known count");
            assert!(
                known <= count && count <= known + known / 50 + 50,
                "{theorem}: {count} {known}"
            );
        }
        // Two counted theorems in one copy: the line inserted before the
        // first moves the second theorem, and the position of its count, one
        // line down.
        let copy = include_str!("fixtures/base/heartbeats/Kalyx/HB/Pair.lean");
        let output = include_str!("fixtures/base/heartbeats/Kalyx/HB/Pair.json");
        let pair = audit_output(captured(include_str!("fixtures/base/audit/pair.txt")));
        let names = ["Kalyx.HB.pa", "Kalyx.HB.pb"];
        let at = names.map(|theorem| (theorem.to_string(), pair.ranges[theorem].1));
        assert_eq!(at.each_ref().map(|(_, line)| *line), [7, 11]);
        let original = copy.replace(&format!("{COUNT}\n"), "");
        let (written, inserted) = heartbeat_copy(&original, &at);
        assert_eq!(written, copy);
        let names = names.map(str::to_string);
        let lines = BTreeMap::from([(7, names[0].clone()), (12, names[1].clone())]);
        assert_eq!(inserted, lines);
        let counts = heartbeats(output, &inserted);
        let expected = BTreeMap::from([(names[0].clone(), 151), (names[1].clone(), 372)]);
        assert_eq!(counts, expected);
        // Both lie above their known counts, which the header records; the
        // excess of the second, 59 over 313, is more than the 2 % plus 50 of
        // the proofs above, for which alone that relation is written.
        let header = output.lines().next().unwrap_or_default();
        assert!(header.contains("known counts 121 of pa and 313 of pb"));
        assert!(121 <= counts[&names[0]] && 313 <= counts[&names[1]]);
    }

    #[test]
    fn a_theorem_inside_another_command_has_no_heartbeat_count() {
        let text = "module\n\
            set_option maxHeartbeats 400000 in theorem a : True := trivial\n\
            /-- b -/\n\
            theorem b : True := trivial\n\
            @[simp] theorem c : True := trivial\n\
            example : True := by\n  exact d\nwhere d : True := trivial\n";
        // `a` follows another command on its line, `d` is part of another
        // command, and `e` starts on the line of `c`: none is counted.
        let at = [("a", 2), ("b", 3), ("c", 5), ("d", 8), ("e", 5)];
        let at = at.map(|(name, line)| (name.to_string(), line));
        let (copy, inserted) = heartbeat_copy(text, &at);
        assert_eq!(
            inserted,
            BTreeMap::from([(3, "b".to_string()), (6, "c".to_string())])
        );
        assert_eq!(copy.lines().nth(2), Some(COUNT));
        assert_eq!(copy.lines().nth(5), Some(COUNT));
        // Another message, or a count at another line, is not read.
        let output = "{\"severity\":\"information\",\"data\":\"Used 7 heartbeats, which is greater than the current maximum of 5.\",\"pos\":{\"line\":3,\"column\":0}}\n\
            {\"severity\":\"warning\",\"data\":\"Used 8 heartbeats, which is less than the current maximum of 200000.\",\"pos\":{\"line\":6,\"column\":0}}\n\
            {\"severity\":\"information\",\"data\":\"Used 9 heartbeats\",\"pos\":{\"line\":6,\"column\":0}}\n\
            {\"severity\":\"information\",\"data\":\"Used 9 heartbeats, which is less than the current maximum of 200000.\",\"pos\":{\"line\":4,\"column\":0}}\n\
            not json\n";
        assert_eq!(
            heartbeats(output, &inserted),
            BTreeMap::from([("b".to_string(), 7)])
        );
    }

    #[test]
    fn the_theorem_that_step_adds_to_a_theorem_with_a_doc_comment_has_no_heartbeat_count() {
        // A copy that Lean parsed, and what it printed for it. `@[step]` adds
        // the theorem `idU32_spec.mvcgen_spec`, whose range starts at the
        // attribute, inside the command of `idU32_spec`, which starts at its
        // doc comment: a line inserted there too ended that command after the
        // doc comment, and the copy did not parse (see the header).
        let copy = include_str!("fixtures/base/heartbeats/Kalyx/HB/Step.lean");
        let output = include_str!("fixtures/base/heartbeats/Kalyx/HB/Step.json");
        let original = copy.replace(&format!("{COUNT}\n"), "");
        let at = [
            ("idU32_spec", 13),
            ("idU32_spec.mvcgen_spec", 15),
            ("after", 19),
        ];
        let at = at.map(|(name, line)| (format!("Kalyx.HB.{name}"), line));
        // The base round passes the ranges in the order of their names.
        let mut by_name = at.clone();
        by_name.sort();
        let (written, inserted) = heartbeat_copy(&original, &by_name);
        assert_eq!(written, copy);
        let [spec, _, after] = at.map(|(name, _)| name);
        assert_eq!(
            inserted,
            BTreeMap::from([(13, spec.clone()), (20, after.clone())])
        );
        assert_eq!(
            heartbeats(output, &inserted),
            BTreeMap::from([(spec, 84), (after, 32)])
        );
        // The same with an attribute before `@[step]`, a modifier, and
        // `@[step]` on the line of its keyword or on its own line before it,
        // where the range of the added theorem starts on the line of that of
        // its theorem.
        let text = "module\n\
            /-- The first, with a doc comment\n\
            of two lines. -/\n\
            @[step] theorem a_spec : True := trivial\n\
            /-- The second. -/\n\
            @[simp]\n\
            @[step]\n\
            protected theorem b_spec : True := trivial\n\
            @[step]\n\
            theorem c_spec : True := trivial\n\
            theorem d : True := trivial\n";
        let at = [
            ("a_spec", 2),
            ("a_spec.mvcgen_spec", 4),
            ("b_spec", 5),
            ("b_spec.mvcgen_spec", 7),
            ("c_spec", 9),
            ("c_spec.mvcgen_spec", 9),
            ("d", 11),
        ];
        let at = at.map(|(name, line)| (name.to_string(), line));
        let (copy, inserted) = heartbeat_copy(text, &at);
        let counted = [(2, "a_spec"), (6, "b_spec"), (11, "c_spec"), (14, "d")];
        let counted = counted.map(|(line, name)| (line, name.to_string()));
        assert_eq!(inserted, BTreeMap::from(counted.clone()));
        // The copy is the text with a count before the first line of each of
        // these commands alone.
        let mut expected = Vec::from_iter(text.lines());
        for (line, _) in counted {
            expected.insert(line - 1, COUNT);
        }
        assert_eq!(Vec::from_iter(copy.lines()), expected);
    }

    #[test]
    fn leanchecker_read_takes_a_kernel_report_without_the_module_line() {
        // What `leanchecker --fresh Kalyx` printed for a declaration added
        // without the kernel in a module that the root imports: no line names
        // the module, which only a replay by prefix prints.
        let fresh = "uncaught exception: while replaying declaration 'Kalyx.Proofs.Hack.bad':\n\
            (kernel) declaration type mismatch, 'Kalyx.Proofs.Hack.bad' has type\n  True\n\
            but it is expected to have type\n  False\n";
        assert_eq!(leanchecker_read(&ran(1, fresh)), Ok(()));
        let prefix = format!("leanchecker found a problem in Kalyx.Proofs.Hack\n{fresh}");
        assert_eq!(leanchecker_read(&ran(1, &prefix)), Ok(()));
        assert_eq!(leanchecker_read(&ran(0, "")), Ok(()));
    }

    #[test]
    fn leanchecker_and_the_version_query_are_read() {
        // What `leanchecker --fresh` printed without the `.olean` files it
        // was asked for, and for a resource exception of the kernel, with
        // or without the line of a module.
        for output in [
            "uncaught exception: Could not find any oleans for: Kalyx\n",
            "uncaught exception: while replaying declaration 'Kalyx.Proofs.Deep.d':\n\
             (kernel) deep recursion detected\n",
            "leanchecker found a problem in Kalyx.Proofs.Deep\n(kernel) deep recursion detected\n",
            "uncaught exception: (kernel) deterministic timeout\n",
        ] {
            let read = leanchecker_read(&ran(1, output));
            let no_report = Err("it reported no kernel problem".to_string());
            assert_eq!(read, no_report, "{output}");
        }
        let version = captured(include_str!("fixtures/base/lean-version.txt"));
        assert_eq!(
            lean_version(&ran(0, version)),
            Ok(version.trim_end().to_string())
        );
        for (code, output) in [(1, version), (0, ""), (0, "Lake version 5.0.0")] {
            assert!(lean_version(&ran(code, output)).is_err(), "{code} {output}");
        }
    }

    #[test]
    fn a_write_below_the_installation_is_found() {
        let scratch = Scratch::new("listing");
        scratch.write("tools/library/a.olean", "a");
        scratch.write("tools/library/b/c.olean", "c");
        scratch.write("tools/lean/bin/lean", "lean");
        std::os::unix::fs::symlink("b", scratch.0.join("tools/library/link")).expect("a link");
        std::os::unix::fs::symlink("tools/library", scratch.0.join("backend")).expect("a link");
        let roots = [
            scratch.0.join("backend"),
            scratch.0.join("tools/lean/bin/.."),
        ];
        let before = listing(&roots, None).expect("a listing");
        let library = fs::canonicalize(scratch.0.join("tools/library")).expect("a path");
        // The link of a root is resolved, and the links below it are not
        // followed.
        assert!(before.contains_key(&library.join("link")));
        assert!(!before.contains_key(&library.join("link/c.olean")));
        assert_eq!(before.len(), 8);
        assert_eq!(listing(&roots, Some(&before)), Ok(before.clone()));
        scratch.write("tools/library/b/c.olean", "changed");
        scratch.write("tools/lean/bin/new", "");
        let error = listing(&roots, Some(&before)).expect_err("a change");
        let lean = fs::canonicalize(scratch.0.join("tools/lean")).expect("a path");
        // The new file changes its directory too.
        let start = "the tool installation changed during the phase; changed paths (3): [";
        assert!(error.starts_with(start), "{error}");
        for path in [
            library.join("b/c.olean"),
            lean.join("bin"),
            lean.join("bin/new"),
        ] {
            assert!(error.contains(&format!("{path:?}")), "{error}");
        }
        let missing = listing(&[scratch.0.join("absent")], None).expect_err("no root");
        assert!(
            missing.starts_with(&scratch.0.join("absent").display().to_string()),
            "{missing}"
        );
    }

    /// The texts of `fixtures/mutants/`: what the pinned Lean 4.35.0 printed
    /// on `darwin-arm64` in the environment of the gate for a stage with
    /// `Fixture.lean`, as their first lines say.
    mod mutants {
        pub const FAILED: &str = include_str!("fixtures/mutants/failed.txt");
        pub const WARNED: &str = include_str!("fixtures/mutants/warned.txt");
        pub const MUTANT: &str = include_str!("fixtures/mutants/calibration-mutant.txt");
        pub const RANGES: &str = include_str!("fixtures/mutants/ranges.txt");
        pub const FAILED_RANGES: &str = include_str!("fixtures/mutants/ranges-failed.txt");
        pub const CALIBRATION_RANGES: &str =
            include_str!("fixtures/mutants/calibration-ranges.txt");
    }

    const FIXTURE: &str = "Kalyx.Proofs.Fixture";

    const CALIBRATION: &str = "Kalyx.Proofs.Calibration";

    /// The edits of `Fixture.lean` for the build of `failed.txt`, each a line
    /// before and after, so that the lines keep their numbers.
    const EDITS: [(&str, &str); 5] = [
        (
            "@[simp] public theorem documented : 1 + 1 = 2 := rfl",
            "@[simp] public theorem documented : 1 + 1 = 3 := rfl",
        ),
        ("  simp\n\npublic def double", "  rfl\n\npublic def double"),
        ("Nat := n + n", "Nat := n + true"),
        ("m * 2", "m * \"2\""),
        ("omit [Inhabited α] in", "omit [Inhabited Nat] in"),
    ];

    /// `text` with `edits`, each of which must occur once.
    fn edited(text: &str, edits: &[(&str, &str)]) -> String {
        let mut text = text.to_string();
        for (from, to) in edits {
            assert_eq!(text.matches(from).count(), 1, "{from}");
            text = text.replacen(from, to, 1);
        }
        text
    }

    #[test]
    fn the_edits_of_the_failed_build_keep_the_lines_of_the_fixture() {
        let fixture = include_str!("fixtures/mutants/Fixture.lean");
        let edited = edited(fixture, &EDITS);
        assert_eq!(edited.lines().count(), fixture.lines().count());
        // Each error of the log is on an edited line or in the example.
        let lines = Vec::from_iter(edited.lines());
        for (line, expected) in [
            (12, "1 + 1 = 3"),
            (18, "rfl"),
            (20, "n + true"),
            (39, "\"2\""),
        ] {
            assert!(lines[line - 1].contains(expected), "{line}");
        }
        assert!(lines[44].starts_with("omit [Inhabited Nat] in"));
        assert!(lines[47].starts_with("example"));
    }

    #[test]
    fn errors_confined_to_the_proofs_are_returned() {
        // The real log of a build that failed in the proof module alone, with
        // its `trace:` line and the continuations of its messages.
        let log = captured(mutants::FAILED);
        assert!(log.lines().any(|line| line.starts_with("trace: ")));
        let fixture = modules(&[FIXTURE]);
        let errors = confined_errors(1, log, &fixture).expect("confined errors");
        let at = |line, column| (FIXTURE, line, column);
        let expected = [
            at(11, 0),
            at(12, 49),
            at(18, 2),
            at(20, 37),
            at(39, 28),
            at(45, 0),
            at(48, 26),
        ];
        assert_eq!(errors, expected);
        // A build that failed on a warning in the proof module has no error.
        assert_eq!(
            confined_errors(1, captured(mutants::WARNED), &fixture),
            Ok(vec![])
        );
        let calibration = modules(&[CALIBRATION]);
        let found = confined_errors(1, captured(mutants::MUTANT), &calibration);
        assert_eq!(found, Ok(vec![(CALIBRATION, 120, 2)]));
    }

    /// The problems of the real log `log` of the module `modules` with
    /// `edits`, ended with `status`.
    fn unconfined(log: &str, edits: &[(&str, &str)], status: i32, modules: &[&str]) -> Vec<String> {
        let log = edited(captured(log), edits);
        confined_errors(status, &log, &self::modules(modules)).expect_err("not confined")
    }

    /// A case of a rule of the log: the captured log, its edits, the status
    /// of Lake, the proof modules and the problem.
    type LogCase<'a> = (
        &'a str,
        &'a [(&'a str, &'a str)],
        i32,
        &'a [&'a str],
        &'a str,
    );

    /// A case of a rule of the range table: the edits of the captured table,
    /// the modules and a problem.
    type TableCase<'a> = (Vec<(&'a str, &'a str)>, &'a [&'a str], &'a str);

    #[test]
    fn each_rule_of_the_log_of_a_rejected_mutant_is_kept() {
        let (failed, mutant) = (mutants::FAILED, mutants::MUTANT);
        let summary = "Some required targets logged failures:";
        let error = "error: Kalyx/Proofs/Calibration.lean:120:2: unsolved goals";
        let job = "\u{2716} [1806/1806] Building Kalyx.Proofs.Calibration (2.7s)";
        let other = "\u{2714} [1804/1806] Built KalyxGen.Calibration.Funs (1.7s)";
        let warned = "\u{26a0} [1804/1806] Built KalyxGen.Calibration.Funs (1.7s)";
        let cases: [LogCase; 10] = [
            // 1: Lake exits with 1.
            (mutant, &[], 2, &[CALIBRATION], "Lake ended with status 2"),
            // 2: no line says how Lean exited.
            (
                mutant,
                &[(
                    summary,
                    &format!("error: Lean exited with code 1\n{summary}"),
                )],
                1,
                &[CALIBRATION],
                "Lean exited with code 1",
            ),
            // 3: no output besides the messages.
            (
                mutant,
                &[(error, &format!("info: stdout:\n{error}"))],
                1,
                &[CALIBRATION],
                "Kalyx.Proofs.Calibration wrote to stdout",
            ),
            // 4: every message is in a proof module.
            (
                failed,
                &[(
                    "error: Kalyx/Proofs/Fixture.lean:20:37",
                    "error: KalyxGen/Fixture/Funs.lean:20:37",
                )],
                1,
                &[FIXTURE],
                "a message outside the proofs: error: KalyxGen/Fixture/Funs.lean:20:37: failed to synthesize instance of type class",
            ),
            // 5: no other module warns or fails.
            (
                mutant,
                &[(other, warned)],
                1,
                &[CALIBRATION],
                "KalyxGen.Calibration.Funs did not build",
            ),
            // 6: a failed proof module has an error of its file after its job line.
            (
                mutant,
                &[(job, "@"), (error, job), ("@", error)],
                1,
                &[CALIBRATION],
                "Kalyx.Proofs.Calibration failed without an error in its file",
            ),
            // 7: no other line of an error or a warning.
            (
                mutant,
                &[(
                    "error: build failed",
                    "warning: a lock is held\nerror: build failed",
                )],
                1,
                &[CALIBRATION],
                "Lake reported warning: a lock is held",
            ),
            // 8: a failure summary.
            (
                mutant,
                &[(&format!("{summary}\n- {CALIBRATION}\n"), "")],
                1,
                &[CALIBRATION],
                "the build failed without a failure summary",
            ),
            // 9: the summary names proof modules alone.
            (
                mutant,
                &[(
                    &format!("- {CALIBRATION}"),
                    &format!("- {CALIBRATION}\n- KalyxGen.Calibration.Funs"),
                )],
                1,
                &[CALIBRATION],
                "KalyxGen.Calibration.Funs did not build",
            ),
            // 10: each proof module of the summary warned or failed with an error.
            (
                mutant,
                &[(
                    &format!("- {CALIBRATION}"),
                    &format!("- {CALIBRATION}\n- KalyxGen.Calibration.Funs"),
                )],
                1,
                &[CALIBRATION, "KalyxGen.Calibration.Funs"],
                "KalyxGen.Calibration.Funs is in the failure summary without a warning or an error in its file",
            ),
        ];
        for (rule, (log, edits, status, modules, problem)) in cases.into_iter().enumerate() {
            let problems = unconfined(log, edits, status, modules);
            // The rule is the first problem; the summary may name the module again.
            assert_eq!(problems[0], problem, "rule {}: {problems:?}", rule + 1);
        }
    }

    /// The ranges of `fixtures/mutants/ranges.txt` with `edits`, read for
    /// `modules`.
    fn fixture_ranges(edits: &[(&str, &str)], modules: &[&str]) -> Result<Ranges, Vec<String>> {
        let text = edited(captured(mutants::RANGES), edits);
        Ranges::parse(&text, &self::modules(modules))
    }

    /// The names of the declaration of the fixture at the position.
    fn names_at(ranges: &Ranges, line: usize, column: usize) -> Option<Vec<&str>> {
        let declared = ranges.at(FIXTURE, line, column)?;
        Some(
            declared
                .names
                .keys()
                .map(|name| name.strip_prefix("Kalyx.Proofs.Fixture.").unwrap_or(name))
                .collect(),
        )
    }

    #[test]
    fn errors_count_against_the_declaration_whose_range_holds_them() {
        let missing = "kalyx-ranges-missing Kalyx.Proofs.Missing";
        let ranges = fixture_ranges(&[(missing, "")], &[FIXTURE]).expect("a table");
        // 1: the range of a declaration runs from its documentation comment
        // and its attribute, where Lean puts the failure of the attribute, to
        // its last token, both included.
        for (line, column) in [(11, 0), (12, 49), (12, 52)] {
            assert_eq!(names_at(&ranges, line, column), Some(vec!["documented"]));
        }
        assert_eq!(names_at(&ranges, 12, 53), None);
        // 2: a `where` function, the constructor and the fields of a
        // structure and its derived instances count against the declaration
        // around them.
        assert_eq!(names_at(&ranges, 39, 28), Some(vec!["withHelper"]));
        for (line, column) in [(24, 18), (25, 2), (27, 12), (27, 18)] {
            assert_eq!(names_at(&ranges, line, column), Some(vec!["Point"]));
        }
        // 3: the names of one range count together.
        assert_eq!(
            names_at(&ranges, 33, 19),
            Some(vec!["instBEqColor", "instBEqColor.beq"])
        );
        // 4: the prefix `omit … in`, a `variable`, an `example`, the module
        // documentation, the namespace and its end are in no range.
        for (line, column) in [(45, 0), (41, 0), (48, 26), (3, 0), (9, 0), (50, 0)] {
            assert_eq!(names_at(&ranges, line, column), None, "{line}:{column}");
        }
        // 5: only theorems are theorems.
        let theorem = |name: &str| ranges.theorem(&format!("{FIXTURE}.{name}"));
        assert!(theorem("documented") && theorem("plain") && theorem("after_omit"));
        for name in [
            "double",
            "Pair",
            "Point",
            "instInhabitedPoint",
            "withHelper",
            "withHelper.helper",
        ] {
            assert!(!theorem(name), "{name}");
        }
        // A range nested in another that starts where it does counts with it.
        let nested = "kalyx-range Kalyx.Proofs.Fixture 37 0 37 20 definition Kalyx.Proofs.Fixture.withHelper.start";
        let count = (
            "kalyx-ranges-module Kalyx.Proofs.Fixture 23",
            "kalyx-ranges-module Kalyx.Proofs.Fixture 24",
        );
        let more = format!("{nested}\n{}", count.1);
        let ranges =
            fixture_ranges(&[(missing, ""), (count.0, &more)], &[FIXTURE]).expect("a table");
        assert_eq!(names_at(&ranges, 37, 5), Some(vec!["withHelper"]));
    }

    #[test]
    fn a_private_theorem_of_a_module_file_has_its_range_without_its_prefix() {
        // The fixture and the calibration proofs are module files, and the
        // file of the printer is not: it reads their private theorems.
        let ranges = fixture_ranges(&[], &[FIXTURE, "Kalyx.Proofs.Missing"]);
        assert_eq!(
            ranges.expect_err("one is not imported")[0],
            "Kalyx.Proofs.Missing is not imported"
        );
        let ranges = fixture_ranges(
            &[("kalyx-ranges-missing Kalyx.Proofs.Missing", "")],
            &[FIXTURE],
        );
        let ranges = ranges.expect("a table");
        assert_eq!(names_at(&ranges, 18, 2), Some(vec!["hidden"]));
        assert!(ranges.theorem("Kalyx.Proofs.Fixture.hidden"));
        let calibration = Ranges::parse(
            captured(mutants::CALIBRATION_RANGES),
            &modules(&[CALIBRATION]),
        );
        let calibration = calibration.expect("a table");
        for private in ["encode_step", "slot_eq"] {
            assert!(
                calibration.theorem(&format!("{CALIBRATION}.{private}")),
                "{private}"
            );
        }
        assert!(!calibration.theorem(&format!("{CALIBRATION}.encode_step.mvcgen_spec")));
        assert!(
            calibration
                .at(CALIBRATION, 120, 2)
                .is_some_and(|d| d.names.contains_key(&format!("{CALIBRATION}.alloc_spec")))
        );
    }

    #[test]
    fn an_incomplete_or_inconsistent_range_table_is_rejected() {
        let missing = ("kalyx-ranges-missing Kalyx.Proofs.Missing", "");
        let count = "kalyx-ranges-module Kalyx.Proofs.Fixture 23";
        let twice = format!("{count}\n{count}");
        let first = "kalyx-range Kalyx.Proofs.Fixture 27 17 27 20 definition Kalyx.Proofs.Fixture.instBEqPoint\n";
        let cases: [TableCase; 7] = [
            // 6: each module has one count, of the ranges read.
            (
                vec![missing, (count, "")],
                &[FIXTURE],
                "Kalyx.Proofs.Fixture is not counted",
            ),
            (
                vec![missing, (count, &twice)],
                &[FIXTURE],
                "Kalyx.Proofs.Fixture is counted twice",
            ),
            (
                vec![missing, (first, "")],
                &[FIXTURE],
                "Kalyx.Proofs.Fixture: 23 ranges counted, 22 read",
            ),
            // 7: every module is imported.
            (
                vec![],
                &[FIXTURE, "Kalyx.Proofs.Missing"],
                "Kalyx.Proofs.Missing is not imported",
            ),
            // 8: lines that do not parse or name another module.
            (
                vec![
                    missing,
                    (
                        first,
                        "kalyx-range Kalyx.Proofs.Fixture 27 17 27 20 lemma Kalyx.Proofs.Fixture.instBEqPoint\n",
                    ),
                ],
                &[FIXTURE],
                "malformed line: kalyx-range Kalyx.Proofs.Fixture 27 17 27 20 lemma Kalyx.Proofs.Fixture.instBEqPoint",
            ),
            (
                vec![
                    missing,
                    (
                        first,
                        "kalyx-range Kalyx.Proofs.Other 27 17 27 20 definition Kalyx.Proofs.Other.x\n",
                    ),
                ],
                &[FIXTURE],
                "malformed line: kalyx-range Kalyx.Proofs.Other 27 17 27 20 definition Kalyx.Proofs.Other.x",
            ),
            // 9: ranges that overlap without one holding the other.
            (
                vec![
                    missing,
                    (
                        first,
                        "kalyx-range Kalyx.Proofs.Fixture 26 0 28 0 definition Kalyx.Proofs.Fixture.instBEqPoint\n",
                    ),
                ],
                &[FIXTURE],
                "Kalyx.Proofs.Fixture: the ranges of Kalyx.Proofs.Fixture.Point and Kalyx.Proofs.Fixture.instBEqPoint overlap",
            ),
        ];
        for (index, (edits, modules, problem)) in cases.into_iter().enumerate() {
            let problems = fixture_ranges(&edits, modules).expect_err("no table");
            assert!(
                problems.iter().any(|found| found == problem),
                "case {index}: {problems:?}"
            );
        }
    }

    #[test]
    fn ranges_that_a_failed_or_killed_lean_printed_are_not_read() {
        // 10: the real output of a printer that imports an unbuilt module,
        // and a table that a Lean ended by a signal or its limit printed.
        let fixture = modules(&[FIXTURE]);
        let failed =
            ranges_of(&ran(1, captured(mutants::FAILED_RANGES)), &fixture).expect_err("failed");
        assert_eq!(failed[0], "Lean ended with status 1");
        assert!(
            failed[1].contains("Kalyx.Proofs.Absent does not exist"),
            "{failed:?}"
        );
        // An error that Lean names is listed with its name.
        let named = "Ranges.lean:3:0: error(lean.unknownIdentifier): Unknown identifier `x`";
        let failed = ranges_of(&ran(1, named), &fixture).expect_err("failed");
        assert_eq!(failed, ["Lean ended with status 1", named]);
        let table = edited(
            captured(mutants::RANGES),
            &[("kalyx-ranges-missing Kalyx.Proofs.Missing", "")],
        );
        assert!(ranges_of(&ran(0, &table), &fixture).is_ok());
        for ended in [Ended::Signaled(9), Ended::TimedOut, Ended::Exited(137)] {
            let killed = Ran {
                ended,
                ..ran(0, &table)
            };
            let problems = ranges_of(&killed, &fixture).expect_err("killed");
            assert_eq!(problems.len(), 1, "{problems:?}");
        }
    }

    #[test]
    fn the_range_printer_imports_and_names_the_modules() {
        let source = ranges_source(&modules(&["A.B", "C"]));
        assert!(
            source.starts_with("import Lean\nimport A.B\nimport C\n"),
            "{source}"
        );
        assert!(
            source.ends_with("\n#kalyx_declaration_ranges A.B C\n"),
            "{source}"
        );
        // The printer of the captured outputs is this one.
        assert!(!source.contains("\nmodule\n") && source.contains("privateToUserName n"));
        let read = range_line;
        assert_eq!(
            read("M 1 2 3 4 theorem M.a b"),
            Some(("M", (1, 2), (3, 4), "M.a b".to_string(), true))
        );
        assert_eq!(read("M 3 4 1 2 theorem M.a"), None);
        assert_eq!(read("M 1 2 3 4 theorem "), None);
    }
}
