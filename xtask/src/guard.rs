//! The guard step: the kalyx package keeps to the rules of its library code
//! that the compiler and Clippy do not check.
//!
//! The step reads the files that Git tracks and fails with every finding,
//! each with its file and line:
//!
//! - the non-test code of every tracked `.rs` file outside the directories
//!   of [`NOT_PACKAGE`], such as the files below `src/` and a build script,
//!   passes the source scan of [`scan`](crate::scan), which rejects threads,
//!   hash containers, `RandomState`, `SystemTime`, `thread_local!`,
//!   `catch_unwind`, `static mut`, the transcendental functions of the
//!   platform math library (plus `abs_sub`), constructing `Context` outside
//!   the command entry and the program, suppressing `clippy::float_arithmetic`
//!   outside `src/binary64/primitive.rs`, referencing `binary64` or `Binary64`
//!   from the frozen 0.1-0.2 exact-path modules, calling `mul_add` or
//!   suppressing `clippy::disallowed_methods` outside top-level `fn fma` of
//!   `src/binary64/primitive.rs`, referencing `sha2` outside `src/digest.rs`,
//!   declaring a module with `#[path]` or as `main`, `include!`, and `std` or
//!   `f64` primitive paths that [`STD_PATHS`] does not permit. The program,
//!   `src/main.rs`, may also use the paths of [`BIN_STD_PATHS`].
//!   The file of a module that only test code declares, as
//!   `#[cfg(test)] mod name;`, and the files of its submodules are skipped;
//!   a file that a scanned file declares as non-test code is scanned, and so
//!   is the root of a crate of the package, whatever declares it. Such a
//!   `.rs` entry that is a symbolic link, a submodule or not UTF-8 is a
//!   finding, since it cannot be scanned;
//! - `Cargo.lock` holds the package itself and exactly the registry packages
//!   that [`CRATES`] names, and never a package of [`DENIED_CRATES`]; the
//!   lock file of each check crate of [`CHECK_CRATES`] holds only the package,
//!   the check crate itself and packages that [`CRATES`] names (never one of
//!   [`DENIED_CRATES`]), and a manifest or lock file under `checks/` outside
//!   those crates is a finding. In these lock files and that of `repl/`, only
//!   the packages of the repository are without a source, each once, and one
//!   whose packages the guard would read otherwise than Cargo is a finding;
//! - the `license` field of the package in `Cargo.toml` is exactly
//!   [`LICENSE`], and its `[profile.release]` table sets
//!   `overflow-checks = true`;
//! - the crate of the interactive session, in `repl/`, keeps to the rules of
//!   [`repl`], and none of the packages that only it may use is in the
//!   library.
//!
//! # Allow lists
//!
//! An allow list holds one entry per line; blank lines and lines that start
//! with `#` are skipped. An entry of [`STD_PATHS`] is a path such as
//! `std::io::stdin` (at least two segments) or `f64::sqrt` (two segments).
//! A `std::` entry permits a `std` path that equals it or lies below it:
//! `std::fmt` permits `std::fmt::Display`, and `std::io::Write` permits
//! `std::io::Write::flush` but not `std::io::WriteFmt`. An entry may not name,
//! contain or lie below a path of [`DENIED_STD`], and an `f64::` entry may not
//! name a transcendental function of [`scan::LIBM`]. [`BIN_STD_PATHS`] holds
//! only `std::` entries, and none that [`STD_PATHS`] permits in part or whole.
//! An entry of [`CRATES`] and of [`REPL_CRATES`] is a package name.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use crate::check::Facts;
use crate::repo::{Entry, Tree};
use crate::scan;

mod repl;

/// The allow list of `std` paths, relative to the repository root.
pub const STD_PATHS: &str = "guard/std-paths.txt";

/// The allow list of the `std` paths that only [`PROGRAM`] may use besides
/// those of [`STD_PATHS`].
pub const BIN_STD_PATHS: &str = "guard/bin-std-paths.txt";

/// The source file of the command-line program.
pub const PROGRAM: &str = "src/main.rs";

/// The allow list of packages in `Cargo.lock`.
pub const CRATES: &str = "guard/crates.txt";

/// The list of the packages in the lock file of the interactive session.
pub const REPL_CRATES: &str = "guard/repl-crates.txt";

/// The license that the package must state.
pub const LICENSE: &str = "MIT";

/// The directories whose Rust files are not code of the package and are not
/// read: the interactive session in `repl/`, which has rules of its own
/// ([`repl`]), the repository checks, in `xtask/` and the check crate of
/// [`CHECK_CRATES`], the proof tooling in `verification/`, and the
/// integration tests, benchmarks and examples, which are test code. Any
/// other file under `checks/` is read.
pub const NOT_PACKAGE: [&str; 7] = [
    "repl/",
    "xtask/",
    "checks/allocation/",
    "verification/",
    "tests/",
    "benches/",
    "examples/",
];

/// The check crates: workspaces of their own outside the package, each
/// depending on the package by path. The lock file of each may hold only the
/// package, the check crate itself and the packages that [`CRATES`] names.
pub const CHECK_CRATES: [&str; 1] = ["checks/allocation"];

/// `std` paths that no entry of [`STD_PATHS`] or [`BIN_STD_PATHS`] may name,
/// contain or lie below.
pub const DENIED_STD: [&str; 10] = [
    "std::thread",
    "std::thread_local",
    "std::collections::HashMap",
    "std::collections::HashSet",
    "std::collections::hash_map",
    "std::collections::hash_set",
    "std::hash::RandomState",
    "std::time::SystemTime",
    "std::time::UNIX_EPOCH",
    "std::panic::catch_unwind",
];

/// Packages that no lock file that the guard reads may hold, even when
/// [`CRATES`] or [`REPL_CRATES`] names them: each name, and for a family every
/// name that starts with it and `-` or `_`.
pub const DENIED_CRATES: [(&str, bool); 4] = [
    ("getrandom", false),
    ("rand", true),
    ("rayon", true),
    ("crossbeam", true),
];

/// What the guard read and found.
#[derive(Debug, Default)]
pub struct Report {
    /// The source files that the scan read.
    pub files: Vec<String>,
    /// The number of entries of [`STD_PATHS`], [`BIN_STD_PATHS`], [`CRATES`]
    /// and [`REPL_CRATES`].
    pub std_paths: usize,
    pub bin_std_paths: usize,
    pub crates: usize,
    pub repl_crates: usize,
    pub problems: Vec<String>,
}

/// The guard step on the tracked files; what it read becomes facts.
pub fn run(root: &Path, facts: &mut Facts) -> Result<(), String> {
    let report = check(&Tree::load(root)?);
    println!(
        "guard: {} source files, {} entries in {STD_PATHS}, {} in {BIN_STD_PATHS}, {} in {CRATES}, {} in {REPL_CRATES}",
        report.files.len(),
        report.std_paths,
        report.bin_std_paths,
        report.crates,
        report.repl_crates
    );
    facts.push(("files".to_string(), report.files.join(", ")));
    for (name, entries) in [
        ("std_paths", report.std_paths),
        ("bin_std_paths", report.bin_std_paths),
        ("crates", report.crates),
        ("repl_crates", report.repl_crates),
    ] {
        facts.push((name.to_string(), entries.to_string()));
    }
    if report.problems.is_empty() {
        Ok(())
    } else {
        Err(report.problems.join("\n"))
    }
}

/// Every guard problem in `tree`.
pub fn check(tree: &Tree) -> Report {
    let mut report = Report::default();
    let std_paths = read_list(tree, STD_PATHS, std_entries, &mut report.problems);
    report.std_paths = std_paths.len();
    let bin_std_paths = read_list(tree, BIN_STD_PATHS, bin_std_entries, &mut report.problems);
    report.bin_std_paths = bin_std_paths.len();
    check_std_lists(
        tree.text(STD_PATHS).unwrap_or_default(),
        &std_paths,
        &bin_std_paths,
        &mut report.problems,
    );
    let crates = read_list(tree, CRATES, crate_entries, &mut report.problems);
    report.crates = crates.len();
    let manifest = tree.text("Cargo.toml").unwrap_or_default();
    check_license(manifest, &mut report.problems);
    check_release_profile(manifest, &mut report.problems);
    let package = package_field(manifest, "name");
    match tree.text("Cargo.lock") {
        Some(lock) => {
            let own: Vec<&str> = package.iter().map(String::as_str).collect();
            check_lock(
                "Cargo.lock",
                lock,
                &own,
                (CRATES, &crates),
                true,
                &mut report.problems,
            );
        }
        None => report.problems.push("Cargo.lock is missing".to_string()),
    }
    for dir in CHECK_CRATES {
        check_crate_lock(tree, dir, package.as_deref(), &crates, &mut report.problems);
    }
    check_unlisted_crates(tree, &mut report.problems);
    report.repl_crates = repl::check_repl_crate(tree, &mut report.problems);
    check_sources(tree, &std_paths, &bin_std_paths, &mut report);
    report
}

/// The valid entries of the list at `path`, read by `entries`, which adds
/// the problems of the others. A missing list is a problem.
fn read_list(
    tree: &Tree,
    path: &str,
    entries: fn(&str, &str, &mut Vec<String>) -> Vec<String>,
    problems: &mut Vec<String>,
) -> Vec<String> {
    match tree.text(path) {
        Some(text) => entries(path, text, problems),
        None => {
            problems.push(format!("{path} is missing"));
            Vec::new()
        }
    }
}

/// Reports a manifest or a lock file under `checks/` that is not one of a
/// check crate of [`CHECK_CRATES`], whose sources the source scan would
/// skip and whose lock file nothing would check.
fn check_unlisted_crates(tree: &Tree, problems: &mut Vec<String>) {
    for (path, _) in tree.entries() {
        let Some((dir, file)) = path.rsplit_once('/') else {
            continue;
        };
        if path.starts_with("checks/")
            && (file == "Cargo.toml" || file == "Cargo.lock")
            && !CHECK_CRATES.contains(&dir)
        {
            problems.push(format!(
                "{path}: a crate under checks/ that is not a listed check crate"
            ));
        }
    }
}

/// Checks the lock file of the check crate in `dir`, whose own packages are
/// the check crate, by the name in its manifest, and `package`, the package
/// at the root, which it depends on by path.
fn check_crate_lock(
    tree: &Tree,
    dir: &str,
    package: Option<&str>,
    crates: &[String],
    problems: &mut Vec<String>,
) {
    let path = format!("{dir}/Cargo.lock");
    let Some(lock) = tree.text(&path) else {
        problems.push(format!("{path} is missing"));
        return;
    };
    let manifest = tree.text(&format!("{dir}/Cargo.toml")).unwrap_or_default();
    let name = package_field(manifest, "name");
    let own: Vec<&str> = name.as_deref().into_iter().chain(package).collect();
    check_lock(&path, lock, &own, (CRATES, crates), false, problems);
}

/// Whether the allow list `entries` permits the `std` path `path`.
pub fn std_allows(entries: &[String], path: &str) -> bool {
    entries.iter().any(|entry| {
        path.strip_prefix(entry.as_str())
            .is_some_and(|rest| rest.is_empty() || rest.starts_with("::"))
    })
}

/// The entries of an allow list with their line numbers.
fn entries(text: &str) -> Vec<(usize, &str)> {
    text.lines()
        .enumerate()
        .map(|(index, line)| (index + 1, line.trim()))
        .filter(|(_, line)| !line.is_empty() && !line.starts_with('#'))
        .collect()
}

fn is_identifier(text: &str) -> bool {
    let mut chars = text.chars();
    chars
        .next()
        .is_some_and(|first| first == '_' || first.is_ascii_alphabetic())
        && chars.all(|c| c == '_' || c.is_ascii_alphanumeric())
}

/// The valid entries of the std allow list at `list`; the others become
/// problems.
fn std_entries(list: &str, text: &str, problems: &mut Vec<String>) -> Vec<String> {
    path_entries(list, text, true, problems)
}

/// The valid entries of the allow list of the program at `list`: those of a
/// std allow list that start with `std::`.
fn bin_std_entries(list: &str, text: &str, problems: &mut Vec<String>) -> Vec<String> {
    path_entries(list, text, false, problems)
}

/// The valid entries of the std allow list at `list`, which may hold `f64::`
/// entries only when `with_f64` is true; the others become problems.
fn path_entries(list: &str, text: &str, with_f64: bool, problems: &mut Vec<String>) -> Vec<String> {
    let mut valid: Vec<String> = Vec::new();
    for (line, entry) in entries(text) {
        let segments: Vec<&str> = entry.split("::").collect();
        let problem = if !(segments[0] == "std" || (with_f64 && segments[0] == "f64"))
            || segments.len() < 2
            || (segments[0] == "f64" && segments.len() != 2)
            || !segments.iter().all(|segment| is_identifier(segment))
        {
            let or_f64 = if with_f64 {
                " or `f64::...` (two segments)"
            } else {
                ""
            };
            Some(format!(
                "is not a path `std::...` (at least two segments){or_f64}"
            ))
        } else if valid.iter().any(|seen| seen == entry) {
            Some("is listed twice".to_string())
        } else if segments[0] == "f64" && scan::LIBM.contains(&segments[1]) {
            Some(
                "would permit a transcendental function of the platform math library, which is never allowed"
                    .to_string(),
            )
        } else if segments[0] == "f64"
            && (scan::DISALLOWED_F64_METHODS.contains(&segments[1]) || segments[1] == "abs_sub")
        {
            Some("would permit a disallowed `f64` method, which is never allowed".to_string())
        } else if segments[0] == "f64" && !matches!(segments[1], "mul_add" | "sqrt") {
            Some(
                "is not a permitted std-only `f64` primitive method (only `f64::mul_add` and `f64::sqrt` are permitted)"
                    .to_string(),
            )
        } else {
            DENIED_STD
                .iter()
                .find(|denied| {
                    std_allows(&[entry.to_string()], denied)
                        || std_allows(&[denied.to_string()], entry)
                })
                .map(|denied| format!("would permit `{denied}`, which is never allowed"))
        };
        match problem {
            Some(problem) => problems.push(format!("{list}:{line}: `{entry}` {problem}")),
            None => valid.push(entry.to_string()),
        }
    }
    valid
}

/// Reports every entry of the std allow list `text`, of those that are
/// `valid`, that permits a path of the program, one of `program`, to the
/// library, or lies below one.
fn check_std_lists(text: &str, valid: &[String], program: &[String], problems: &mut Vec<String>) {
    for (line, entry) in entries(text) {
        if !valid.iter().any(|path| path == entry) {
            continue;
        }
        for path in program {
            if std_allows(&[entry.to_string()], path)
                || std_allows(std::slice::from_ref(path), entry)
            {
                problems.push(format!(
                    "{STD_PATHS}:{line}: `{entry}` permits a part of `{path}`, which {BIN_STD_PATHS} gives to {PROGRAM} alone"
                ));
            }
        }
    }
}

/// The valid entries of the package list at `list`; the others become
/// problems.
fn crate_entries(list: &str, text: &str, problems: &mut Vec<String>) -> Vec<String> {
    let mut valid: Vec<String> = Vec::new();
    for (line, entry) in entries(text) {
        if !entry
            .chars()
            .all(|c| c == '-' || c == '_' || c.is_ascii_alphanumeric())
        {
            problems.push(format!("{list}:{line}: `{entry}` is not a package name"));
        } else if valid.iter().any(|seen| seen == entry) {
            problems.push(format!("{list}:{line}: `{entry}` is listed twice"));
        } else {
            valid.push(entry.to_string());
        }
    }
    valid
}

/// Whether `name` is a package that `Cargo.lock` may never hold.
pub fn denied_crate(name: &str) -> bool {
    DENIED_CRATES.iter().any(|(denied, family)| {
        name == *denied
            || (*family
                && name
                    .strip_prefix(denied)
                    .is_some_and(|rest| rest.starts_with(['-', '_'])))
    })
}

/// The raw value of `key` in the table `[table]` of a manifest, written as
/// `key = value` on one line of that table.
fn table_value<'a>(manifest: &'a str, table: &str, key: &str) -> Option<&'a str> {
    let header = format!("[{table}]");
    let mut in_table = false;
    for line in manifest.lines() {
        let line = line.trim();
        if line.starts_with('[') {
            in_table = line
                .strip_prefix(header.as_str())
                .is_some_and(|rest| rest.trim().is_empty() || rest.trim().starts_with('#'));
            continue;
        }
        if !in_table {
            continue;
        }
        let Some((name, value)) = line.split_once('=') else {
            continue;
        };
        if name.trim() == key {
            return Some(value.trim());
        }
    }
    None
}

/// The string value of `key` in the `[package]` table of a manifest, when
/// it is a basic or literal string on one line.
fn package_field(manifest: &str, key: &str) -> Option<String> {
    let value = table_value(manifest, "package", key)?;
    let quote = value.chars().next().filter(|c| *c == '"' || *c == '\'')?;
    let rest = &value[1..];
    let end = rest.find(quote)?;
    let tail = rest[end + 1..].trim();
    (tail.is_empty() || tail.starts_with('#')).then(|| rest[..end].to_string())
}

fn check_release_profile(manifest: &str, problems: &mut Vec<String>) {
    let value = table_value(manifest, "profile.release", "overflow-checks").map(|value| {
        value
            .split_once('#')
            .map_or(value, |(value, _)| value)
            .trim()
    });
    if value != Some("true") {
        problems.push(
            "Cargo.toml: the `[profile.release]` table must set `overflow-checks = true`"
                .to_string(),
        );
    }
}

fn check_license(manifest: &str, problems: &mut Vec<String>) {
    match package_field(manifest, "license") {
        Some(license) if license == LICENSE => {}
        Some(license) => problems.push(format!(
            "Cargo.toml: the license of the package is `{license}`, not `{LICENSE}`"
        )),
        None => problems.push(format!(
            "Cargo.toml: the package states no license; it must be `{LICENSE}`"
        )),
    }
}

/// A package of a lock file: its name, its `source` (of a registry or Git
/// package) and the line of its `[[package]]` header.
#[derive(Debug)]
struct Locked {
    name: Option<String>,
    source: Option<String>,
    line: usize,
}

/// The packages of the lock file `lock`, read line by line in the form that
/// Cargo writes.
fn packages_by_line(lock: &str) -> Vec<Locked> {
    let mut packages: Vec<Locked> = Vec::new();
    let mut current = false;
    for (index, line) in lock.lines().enumerate() {
        let line = line.trim();
        if line.starts_with('[') {
            current = line == "[[package]]";
            if current {
                packages.push(Locked {
                    name: None,
                    source: None,
                    line: index + 1,
                });
            }
            continue;
        }
        let Some(package) = packages.last_mut().filter(|_| current) else {
            continue;
        };
        if let Some((key, value)) = line.split_once('=') {
            let value = || Some(value.trim().trim_matches('"').to_string());
            match key.trim() {
                "name" => package.name = value(),
                "source" => package.source = value(),
                _ => {}
            }
        }
    }
    packages
}

/// The packages of the lock file `lock`, or `None` when [`packages_by_line`]
/// does not read each of them as Cargo does, which also reads forms that Cargo
/// itself no longer or never writes, such as a package in a table `[root]`.
fn locked_packages(lock: &str) -> Option<Vec<Locked>> {
    let table = lock.parse::<toml::Table>().ok()?;
    if table.contains_key("root") {
        return None;
    }
    let field = |package: &toml::Value, key: &str| {
        package
            .get(key)
            .and_then(toml::Value::as_str)
            .map(str::to_string)
    };
    let packages = packages_by_line(lock);
    table
        .get("package")
        .and_then(toml::Value::as_array)
        .into_iter()
        .flatten()
        .map(|package| (field(package, "name"), field(package, "source")))
        .eq(packages
            .iter()
            .map(|package| (package.name.clone(), package.source.clone())))
        .then_some(packages)
}

/// Checks the packages of the lock file `lock` at `path` against the list
/// `crates`, given with its path. The packages named in `own`, without a
/// source, are the packages of the repository: the package itself and, in the
/// lock file of another crate, that crate. Each must appear once, and no other
/// package may be without a source, which is what Cargo writes for a package
/// from a directory. When `exact` is true (the root lock file and that of the
/// interactive session), every entry of `crates` must also appear as a
/// registry/sourced package in `lock`.
fn check_lock(
    path: &str,
    lock: &str,
    own: &[&str],
    (list, crates): (&str, &[String]),
    exact: bool,
    problems: &mut Vec<String>,
) {
    let Some(packages) = locked_packages(lock) else {
        problems.push(format!(
            "{path}: not in the form that Cargo writes, so the guard cannot read it"
        ));
        return;
    };
    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut seen_own: BTreeSet<String> = BTreeSet::new();
    for package in packages {
        let Some(name) = package.name else {
            problems.push(format!("{path}:{}: a package without a name", package.line));
            continue;
        };
        if package.source.is_some() {
            seen.insert(name.clone());
        }
        if denied_crate(&name) {
            problems.push(format!(
                "{path}:{}: package `{name}` is never allowed, even when {list} names it",
                package.line
            ));
        } else if package.source.is_none() && own.contains(&name.as_str()) {
            if !seen_own.insert(name.clone()) {
                problems.push(format!(
                    "{path}:{}: package `{name}` of this repository is listed twice",
                    package.line
                ));
            }
        } else if !crates.contains(&name) {
            problems.push(format!(
                "{path}:{}: package `{name}` is not in {list}",
                package.line
            ));
        } else if package.source.is_none() {
            problems.push(format!(
                "{path}:{}: package `{name}` has no source, so it is not the package that {list} names",
                package.line
            ));
        }
    }
    for name in own {
        if !seen_own.contains(*name) {
            problems.push(format!(
                "{path}: package `{name}` of this repository is not in it"
            ));
        }
    }
    if exact {
        for name in crates {
            if !seen.contains(name) {
                problems.push(format!("{list}: package `{name}` is not in {path}"));
            }
        }
    }
}

/// Whether the module `module`, a path without the extension, is held by
/// the file `path` or lies below it.
fn module_holds(module: &str, path: &str) -> bool {
    path.strip_prefix(module)
        .is_some_and(|rest| rest == ".rs" || rest.starts_with('/'))
}

/// Whether Cargo compiles the file `path` of the package as a crate of its
/// own, whatever declares it as a module.
fn is_crate_root(path: &str) -> bool {
    matches!(path, "src/lib.rs" | PROGRAM | "build.rs") || path.starts_with("src/bin/")
}

/// Scans the tracked Rust files of the package, except the files that only
/// test code declares. The paths `bin_std_paths` are permitted in [`PROGRAM`]
/// alone.
fn check_sources(tree: &Tree, std_paths: &[String], bin_std_paths: &[String], report: &mut Report) {
    let mut results = BTreeMap::new();
    let mut test_modules = BTreeSet::new();
    for (path, entry) in tree.entries() {
        if !path.ends_with(".rs") || NOT_PACKAGE.iter().any(|dir| path.starts_with(dir)) {
            continue;
        }
        let text = match entry {
            Entry::File(bytes) => std::str::from_utf8(bytes).ok(),
            Entry::Symlink(_) | Entry::Submodule => None,
        };
        let Some(text) = text else {
            report.problems.push(format!(
                "{path}: a symbolic link, a submodule or not UTF-8, so the guard cannot scan it"
            ));
            continue;
        };
        let allowed = |used: &str| {
            std_allows(std_paths, used) || (path == PROGRAM && std_allows(bin_std_paths, used))
        };
        let result = scan::scan(path, text, &allowed);
        if let Ok(scanned) = &result {
            test_modules.extend(scanned.test_modules.iter().cloned());
        }
        results.insert(path, result);
    }
    // A file is scanned unless a test module holds it. The root of a crate is
    // scanned even then, and so is a file that a scanned file declares as a
    // non-test module, as when the library declares a module only for its
    // tests and the program declares it for itself.
    let mut scanned: BTreeSet<&str> = results
        .keys()
        .copied()
        .filter(|path| {
            is_crate_root(path) || !test_modules.iter().any(|module| module_holds(module, path))
        })
        .collect();
    loop {
        let declared: Vec<&str> = scanned
            .iter()
            .filter_map(|path| results.get(path)?.as_ref().ok())
            .flat_map(|found| &found.modules)
            .flat_map(|module| [format!("{module}.rs"), format!("{module}/mod.rs")])
            .filter_map(|file| results.get_key_value(file.as_str()).map(|(path, _)| *path))
            .filter(|path| !scanned.contains(path))
            .collect();
        if declared.is_empty() {
            break;
        }
        scanned.extend(declared);
    }
    for (path, result) in results {
        if !scanned.contains(path) {
            continue;
        }
        report.files.push(path.to_string());
        let findings = match result {
            Ok(scanned) => scanned.findings,
            Err(finding) => vec![finding],
        };
        for finding in findings {
            report
                .problems
                .push(format!("{path}:{}: {}", finding.line, finding.message));
        }
    }
}

#[cfg(test)]
mod tests {
    use std::fs;

    use super::*;
    use crate::repo;

    pub(super) const MANIFEST: &str = "[package]\nname = \"kalyx\"\nversion = \"0.1.0\"\nlicense = \"MIT\"\nexclude = [\"/repl/\"]\n\n[profile.release]\noverflow-checks = true\n\n[workspace]\nexclude = [\"repl\"]\n";
    pub(super) const LOCK: &str = "version = 4\n\n[[package]]\nname = \"kalyx\"\nversion = \"0.1.0\"\ndependencies = [\n \"num-traits\",\n]\n\n[[package]]\nname = \"num-traits\"\nversion = \"0.2.19\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"\n";
    const CHECK_MANIFEST: &str = "[package]\nname = \"kalyx-allocation-check\"\nversion = \"0.0.0\"\n\n[workspace]\n\n[dependencies]\nkalyx = { path = \"../..\" }\n";
    const CHECK_LOCK_PATH: &str = "checks/allocation/Cargo.lock";
    const CHECK_LOCK: &str = "version = 4\n\n[[package]]\nname = \"kalyx\"\nversion = \"0.1.0\"\ndependencies = [\n \"num-traits\",\n]\n\n[[package]]\nname = \"kalyx-allocation-check\"\nversion = \"0.0.0\"\ndependencies = [\n \"kalyx\",\n]\n\n[[package]]\nname = \"num-traits\"\nversion = \"0.2.19\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"\n";
    const STD: &str = "# The list.\n\nstd::fmt\nstd::io::stdin\nstd::process::ExitCode\n";
    const BIN_STD: &str = "# The list.\nstd::env::current_exe\nstd::process::Command\n";
    const LIB: &str = "use std::fmt;\n\npub fn f() -> fmt::Result {\n    Ok(())\n}\n";

    /// The files of a valid package, with `changes` replacing or adding
    /// files.
    pub(super) fn files<'a>(changes: &[(&'a str, &'a str)]) -> Vec<(&'a str, &'a str)> {
        let mut files = vec![
            ("Cargo.toml", MANIFEST),
            ("Cargo.lock", LOCK),
            (STD_PATHS, STD),
            (BIN_STD_PATHS, BIN_STD),
            (CRATES, "# Packages.\nnum-traits\n"),
            ("src/lib.rs", LIB),
            (
                "src/main.rs",
                "use std::process::ExitCode;\n\nfn main() -> ExitCode {\n    ExitCode::SUCCESS\n}\n",
            ),
            ("checks/allocation/Cargo.toml", CHECK_MANIFEST),
            (CHECK_LOCK_PATH, CHECK_LOCK),
        ];
        files.extend(repl::tests::FILES);
        for (path, text) in changes {
            files.retain(|(existing, _)| existing != path);
            files.push((path, text));
        }
        files
    }

    pub(super) fn tree(changes: &[(&str, &str)]) -> Tree {
        Tree::from_files(&files(changes))
    }

    pub(super) fn problems(changes: &[(&str, &str)]) -> Vec<String> {
        check(&tree(changes)).problems
    }

    #[test]
    fn a_valid_package_passes_and_its_counts_are_reported() {
        let report = check(&tree(&[]));
        assert_eq!(report.problems, Vec::<String>::new());
        assert_eq!(report.files, ["src/lib.rs", "src/main.rs"]);
        assert_eq!((report.std_paths, report.bin_std_paths), (3, 2));
        assert_eq!((report.crates, report.repl_crates), (1, 2));
    }

    #[test]
    fn reports_every_finding_with_its_file_and_line() {
        let found = problems(&[
            (
                "src/lib.rs",
                "pub type Map = HashMap<u8, u8>;\n\npub fn f(x: f64) -> f64 {\n    x.sin()\n}\n",
            ),
            ("src/eval.rs", "use std::fs;\n"),
        ]);
        assert_eq!(
            found,
            [
                "src/eval.rs:1: std path `std::fs` is not in guard/std-paths.txt",
                "src/lib.rs:1: `HashMap` is not allowed in non-test code",
                "src/lib.rs:4: .sin( calls a transcendental function of the platform math library",
            ]
        );
    }

    #[test]
    fn rejects_a_std_path_outside_the_list() {
        assert_eq!(
            problems(&[("src/lib.rs", "use std::io::Read;\n")]),
            ["src/lib.rs:1: std path `std::io::Read` is not in guard/std-paths.txt"]
        );
    }

    #[test]
    fn the_std_list_permits_a_path_and_what_lies_below_it() {
        let entries = ["std::fmt".to_string(), "std::io::Write".to_string()];
        assert!(std_allows(&entries, "std::fmt"));
        assert!(std_allows(&entries, "std::fmt::Display"));
        assert!(std_allows(&entries, "std::io::Write::flush"));
        assert!(!std_allows(&entries, "std::io::WriteFmt"));
        assert!(!std_allows(&entries, "std::io"));
        assert!(!std_allows(&entries, "std::fmtx"));
    }

    #[test]
    fn rejects_invalid_std_list_entries() {
        let list = "std::fmt\nstd::fmt\nstd\ncore::fmt\nstd::io::\nstd::io stdin\nstd::thread::sleep\nstd::collections\nstd::time\nstd::panic\nstd::hash\nstd::thread_local\nstd::process::ExitCode\n";
        let found = problems(&[(STD_PATHS, list)]);
        let expected = [
            "guard/std-paths.txt:2: `std::fmt` is listed twice",
            "guard/std-paths.txt:3: `std` is not a path",
            "guard/std-paths.txt:4: `core::fmt` is not a path",
            "guard/std-paths.txt:5: `std::io::` is not a path",
            "guard/std-paths.txt:6: `std::io stdin` is not a path",
            "guard/std-paths.txt:7: `std::thread::sleep` would permit `std::thread`",
            "guard/std-paths.txt:8: `std::collections` would permit `std::collections::HashMap`",
            "guard/std-paths.txt:9: `std::time` would permit `std::time::SystemTime`",
            "guard/std-paths.txt:10: `std::panic` would permit `std::panic::catch_unwind`",
            "guard/std-paths.txt:11: `std::hash` would permit `std::hash::RandomState`",
            "guard/std-paths.txt:12: `std::thread_local` would permit `std::thread_local`",
        ];
        assert_eq!(found.len(), expected.len(), "{found:?}");
        for (problem, start) in found.iter().zip(expected) {
            assert!(problem.starts_with(start), "{problem} / {start}");
        }
        assert_eq!(check(&tree(&[(STD_PATHS, list)])).std_paths, 2);
    }

    #[test]
    fn the_std_paths_of_the_program_are_allowed_only_in_src_main_rs() {
        let list = format!("{BIN_STD}std::os::unix::process::CommandExt\n");
        let text = "use std::os::unix::process::CommandExt;\nuse std::process::Command;\n\npub fn f() {\n    let _ = std::env::current_exe();\n}\n";
        for path in [PROGRAM, "src/lib.rs", "src/command.rs", "src/main/start.rs"] {
            let expected: Vec<String> = [
                (1, "std::os::unix::process::CommandExt"),
                (2, "std::process::Command"),
                (5, "std::env::current_exe"),
            ]
            .iter()
            .filter(|_| path != PROGRAM)
            .map(|(line, used)| {
                format!("{path}:{line}: std path `{used}` is not in guard/std-paths.txt")
            })
            .collect();
            assert_eq!(
                problems(&[(BIN_STD_PATHS, &list), (path, text)]),
                expected,
                "{path}"
            );
        }
        assert_eq!(
            problems(&[(PROGRAM, "use std::path::PathBuf;\n\nfn main() {}\n")]),
            [
                "src/main.rs:1: std path `std::path::PathBuf` is not in guard/std-paths.txt or guard/bin-std-paths.txt"
            ]
        );
    }

    // The list of the program holds for src/main.rs alone, so no other file
    // may compile it as a module.
    #[test]
    fn the_library_does_not_compile_the_source_of_the_program() {
        let main = "a file module named `main` is not allowed: src/main.rs is the program";
        let path = "`#[path]` is not allowed in non-test code";
        for (text, line, expected) in [
            ("mod main;\n", 1, main),
            ("macro_rules! m {\n    () => { mod main; };\n}\n", 2, main),
            ("#[path = \"main.rs\"]\nmod program;\n", 1, path),
            ("#[r#path = \"main.rs\"]\nmod program;\n", 1, path),
            (
                "#[cfg_attr(unix, path = \"main.rs\")]\nmod program;\n",
                1,
                path,
            ),
            (
                "macro_rules! m {\n    () => {\n        #[path = \"main.rs\"]\n        mod program;\n    };\n}\n",
                3,
                path,
            ),
            (
                "macro_rules! m {\n    ($m:meta) => {\n        #[$m]\n        mod program;\n    };\n}\n",
                3,
                "a macro metavariable in an attribute is not allowed in non-test code",
            ),
            (
                "macro_rules! m {\n    ($name:ident) => { mod $name; };\n}\n",
                2,
                "a file module named by a macro metavariable is not allowed in non-test code",
            ),
            (
                "include!(\"main.rs\");\n",
                1,
                "`include!` is not allowed in non-test code",
            ),
        ] {
            assert_eq!(
                problems(&[("src/lib.rs", text)]),
                [format!("src/lib.rs:{line}: {expected}")],
                "{text}"
            );
        }
        let allowed = "mod main {}\nmod domain;\nmacro_rules! m {\n    ($name:ident) => { mod $name {} };\n}\n#[cfg(test)]\n#[path = \"x.rs\"]\nmod tests;\n#[cfg_attr(test, path = \"x.rs\")]\nmod y;\nfn f(mut path: u8) -> u8 {\n    path = 1;\n    path\n}\n";
        assert_eq!(problems(&[("src/lib.rs", allowed)]), Vec::<String>::new());
    }

    #[test]
    fn rejects_a_library_list_that_permits_a_std_path_of_the_program() {
        for (entry, path) in [
            ("std::process::Command", "std::process::Command"),
            ("std::process::Command::new", "std::process::Command"),
            ("std::env", "std::env::current_exe"),
        ] {
            assert_eq!(
                problems(&[(STD_PATHS, &format!("{STD}{entry}\n"))]),
                [format!(
                    "guard/std-paths.txt:6: `{entry}` permits a part of `{path}`, which guard/bin-std-paths.txt gives to src/main.rs alone"
                )]
            );
        }
        // Everything below `std::process`, the exit code included.
        assert_eq!(
            problems(&[(STD_PATHS, "std::fmt\nstd::process\n")]),
            [
                "guard/std-paths.txt:2: `std::process` permits a part of `std::process::Command`, which guard/bin-std-paths.txt gives to src/main.rs alone"
            ]
        );
    }

    #[test]
    fn rejects_invalid_entries_of_the_program_list() {
        let with = |entry: &str| problems(&[(BIN_STD_PATHS, &format!("{BIN_STD}{entry}\n"))]);
        assert_eq!(
            with("std::thread"),
            [
                "guard/bin-std-paths.txt:4: `std::thread` would permit `std::thread`, which is never allowed"
            ]
        );
        assert_eq!(
            with("f64::sqrt"),
            [
                "guard/bin-std-paths.txt:4: `f64::sqrt` is not a path `std::...` (at least two segments)"
            ]
        );
        assert_eq!(
            with("std::process::Command"),
            ["guard/bin-std-paths.txt:4: `std::process::Command` is listed twice"]
        );
    }

    #[test]
    fn rejects_an_unlisted_package_in_the_lock_file() {
        let lock = format!(
            "{LOCK}\n[[package]]\nname = \"num-bigint\"\nversion = \"0.4.6\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"\n"
        );
        assert_eq!(
            problems(&[("Cargo.lock", &lock)]),
            ["Cargo.lock:15: package `num-bigint` is not in guard/crates.txt"]
        );
        assert_eq!(
            problems(&[("Cargo.lock", &lock), (CRATES, "num-traits\nnum-bigint\n")]),
            Vec::<String>::new()
        );
    }

    #[test]
    fn rejects_an_unused_entry_in_crates_list() {
        assert_eq!(
            problems(&[(CRATES, "num-traits\nnum-bigint\n")]),
            ["guard/crates.txt: package `num-bigint` is not in Cargo.lock"]
        );
    }

    #[test]
    fn rejects_getrandom_in_the_lock_file_even_when_listed() {
        let lock = format!(
            "{LOCK}\n[[package]]\nname = \"getrandom\"\nversion = \"0.3.3\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"\n"
        );
        assert_eq!(
            problems(&[("Cargo.lock", &lock), (CRATES, "num-traits\ngetrandom\n")]),
            [
                "Cargo.lock:15: package `getrandom` is never allowed, even when guard/crates.txt names it"
            ]
        );
    }

    #[test]
    fn denies_the_rand_rayon_and_crossbeam_families() {
        for name in [
            "getrandom",
            "rand",
            "rand_core",
            "rand-chacha",
            "rayon",
            "rayon-core",
            "crossbeam",
            "crossbeam-utils",
            "crossbeam_channel",
        ] {
            assert!(denied_crate(name), "{name}");
        }
        for name in [
            "getrandom2",
            "random",
            "randomize",
            "rayons",
            "num-traits",
            "autocfg",
        ] {
            assert!(!denied_crate(name), "{name}");
        }
    }

    #[test]
    fn only_the_package_itself_needs_no_entry() {
        // A registry package that has the name of the package is not the
        // package itself.
        let lock = format!(
            "{LOCK}\n[[package]]\nname = \"kalyx\"\nversion = \"0.0.1\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"\n"
        );
        assert_eq!(
            problems(&[("Cargo.lock", &lock)]),
            ["Cargo.lock:15: package `kalyx` is not in guard/crates.txt"]
        );
    }

    #[test]
    fn the_lock_file_of_a_check_crate_holds_only_listed_packages() {
        let with = |extra: &str| format!("{CHECK_LOCK}{extra}");
        // The package and the check crate, without a source, need no entry.
        assert_eq!(problems(&[]), Vec::<String>::new());
        let unlisted = with(
            "\n[[package]]\nname = \"num-bigint\"\nversion = \"0.4.8\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"\n",
        );
        assert_eq!(
            problems(&[(CHECK_LOCK_PATH, &unlisted)]),
            ["checks/allocation/Cargo.lock:22: package `num-bigint` is not in guard/crates.txt"]
        );
        let denied = with(
            "\n[[package]]\nname = \"rand_core\"\nversion = \"0.9.0\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"\n",
        );
        assert_eq!(
            problems(&[
                (CHECK_LOCK_PATH, &denied),
                (CRATES, "num-traits\nrand_core\n")
            ]),
            [
                "guard/crates.txt: package `rand_core` is not in Cargo.lock",
                "checks/allocation/Cargo.lock:22: package `rand_core` is never allowed, even when guard/crates.txt names it",
            ]
        );
        // A registry package that has the name of the check crate is not the
        // check crate.
        let impostor = with(
            "\n[[package]]\nname = \"kalyx-allocation-check\"\nversion = \"9.9.9\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"\n",
        );
        assert_eq!(
            problems(&[(CHECK_LOCK_PATH, &impostor)]),
            [
                "checks/allocation/Cargo.lock:22: package `kalyx-allocation-check` is not in guard/crates.txt"
            ]
        );
    }

    #[test]
    fn a_check_crate_without_its_lock_file_is_a_finding() {
        let mut files = files(&[]);
        files.retain(|(path, _)| *path != CHECK_LOCK_PATH);
        assert_eq!(
            check(&Tree::from_files(&files)).problems,
            ["checks/allocation/Cargo.lock is missing"]
        );
    }

    #[test]
    fn rejects_invalid_package_list_entries() {
        assert_eq!(
            problems(&[(CRATES, "num-traits\nnum-traits\nnum traits\n")]),
            [
                "guard/crates.txt:2: `num-traits` is listed twice",
                "guard/crates.txt:3: `num traits` is not a package name",
            ]
        );
    }

    #[test]
    fn rejects_a_license_other_than_mit() {
        let with = |license: &str| MANIFEST.replace("license = \"MIT\"", license);
        assert_eq!(
            problems(&[("Cargo.toml", &with("license = \"MIT OR Apache-2.0\""))]),
            ["Cargo.toml: the license of the package is `MIT OR Apache-2.0`, not `MIT`"]
        );
        assert_eq!(
            problems(&[("Cargo.toml", &with("license = 'MIT' # the license"))]),
            Vec::<String>::new()
        );
        for manifest in [
            with(""),
            with("license.workspace = true"),
            with("license-file = \"LICENSE\""),
            with("") + "\n[package.metadata]\nlicense = \"MIT\"\n",
        ] {
            assert_eq!(
                problems(&[("Cargo.toml", &manifest)]),
                ["Cargo.toml: the package states no license; it must be `MIT`"],
                "{manifest}"
            );
        }
    }

    #[test]
    fn rejects_a_release_profile_without_overflow_checks() {
        let problem =
            ["Cargo.toml: the `[profile.release]` table must set `overflow-checks = true`"];
        let with = |profile: &str| {
            MANIFEST.replace("[profile.release]\noverflow-checks = true\n", profile)
        };
        for profile in [
            "",
            "[profile.release]\n",
            "[profile.release]\noverflow-checks = false\n",
            "[profile.release]\noverflow-checks = \"true\"\n",
            "[profile.dev]\noverflow-checks = true\n",
            "[profile.release.package.kalyx]\noverflow-checks = true\n",
            "[profile.release]\ndebug = true\n[profile.dev]\noverflow-checks = true\n",
        ] {
            assert_eq!(
                problems(&[("Cargo.toml", &with(profile))]),
                problem,
                "{profile}"
            );
        }
        for profile in [
            "[profile.release]\noverflow-checks = true # never wrap\n",
            "[profile.release] # the release build\nlto = true\noverflow-checks=true\n",
        ] {
            assert_eq!(
                problems(&[("Cargo.toml", &with(profile))]),
                Vec::<String>::new(),
                "{profile}"
            );
        }
    }

    #[test]
    fn rejects_missing_lists_and_lock_file() {
        let mut files: Vec<(&str, &str)> = vec![("Cargo.toml", MANIFEST), ("src/lib.rs", "")];
        files.sort();
        let report = check(&Tree::from_files(&files));
        assert_eq!(
            report.problems,
            [
                "guard/std-paths.txt is missing",
                "guard/bin-std-paths.txt is missing",
                "guard/crates.txt is missing",
                "Cargo.lock is missing",
                "checks/allocation/Cargo.lock is missing",
                "repl/Cargo.toml is missing",
                "guard/repl-crates.txt is missing",
                "repl/Cargo.lock is missing",
            ]
        );
    }

    #[test]
    fn skips_the_files_of_test_modules_only() {
        let denied = "pub type Map = HashMap<u8, u8>;\n";
        let report = check(&tree(&[
            (
                "src/lib.rs",
                "#[cfg(test)]\nmod tests;\nmod expr;\n#[cfg(test)]\n#[path = \"moved.rs\"]\nmod moved;\n",
            ),
            ("src/tests.rs", denied),
            ("src/tests/helpers.rs", denied),
            ("src/expr.rs", "#[cfg(test)]\nmod tests;\n"),
            ("src/expr/tests/mod.rs", denied),
            ("src/moved.rs", denied),
            ("src/testsuite.rs", denied),
            ("tests/integration.rs", denied),
        ]));
        assert_eq!(
            report.problems,
            [
                "src/moved.rs:1: `HashMap` is not allowed in non-test code",
                "src/testsuite.rs:1: `HashMap` is not allowed in non-test code",
            ]
        );
        assert_eq!(
            report.files,
            [
                "src/expr.rs",
                "src/lib.rs",
                "src/main.rs",
                "src/moved.rs",
                "src/testsuite.rs"
            ]
        );
    }

    #[test]
    fn scans_a_file_that_non_test_code_also_declares() {
        let denied = "pub type Map = HashMap<u8, u8>;\n";
        let report = check(&tree(&[
            (
                "src/lib.rs",
                "#[cfg(test)]\nmod util;\n#[cfg(test)]\nmod tests;\n",
            ),
            ("src/main.rs", "mod util;\n\nfn main() {}\n"),
            ("src/util.rs", "mod inner;\n#[cfg(test)]\nmod tests;\n"),
            ("src/util/inner.rs", denied),
            ("src/util/tests.rs", denied),
            ("src/tests.rs", "mod helpers;\n"),
            ("src/tests/helpers.rs", denied),
        ]));
        assert_eq!(
            report.problems,
            ["src/util/inner.rs:1: `HashMap` is not allowed in non-test code"]
        );
        assert_eq!(
            report.files,
            [
                "src/lib.rs",
                "src/main.rs",
                "src/util.rs",
                "src/util/inner.rs"
            ]
        );
    }

    // A `cfg` that only looks like test code, on a module that stands for a
    // crate root or for a whole directory, hides no crate root.
    #[test]
    fn scans_the_crate_roots_even_when_test_code_declares_them() {
        let denied = "pub type Map = HashMap<u8, u8>;\n";
        let build = format!("#[cfg(test)]\nmod src;\n#[cfg(test)]\nmod build;\n{denied}");
        let library = format!("#[cfg(all(test, windows))]\nmod lib;\nmod inner;\n{denied}");
        let program = format!("#[cfg(test)]\nmod main;\n#[cfg(test)]\nmod bin;\n{denied}");
        let report = check(&tree(&[
            ("build.rs", &build),
            ("src/lib.rs", &library),
            ("src/inner.rs", denied),
            ("src/main.rs", &program),
            ("src/bin/tool.rs", denied),
        ]));
        assert_eq!(
            report.problems,
            [
                "build.rs:5: `HashMap` is not allowed in non-test code",
                "src/bin/tool.rs:1: `HashMap` is not allowed in non-test code",
                "src/inner.rs:1: `HashMap` is not allowed in non-test code",
                "src/lib.rs:4: `HashMap` is not allowed in non-test code",
                "src/main.rs:5: `HashMap` is not allowed in non-test code",
            ]
        );
    }

    #[test]
    fn scans_the_rust_files_of_the_package_outside_src() {
        let denied = "pub type Map = HashMap<u8, u8>;\n";
        let report = check(&tree(&[
            (
                "src/lib.rs",
                "#[path = \"../extra/outside.rs\"]\nmod outside;\n",
            ),
            ("extra/outside.rs", denied),
            (
                "build.rs",
                "fn main() {\n    let _ = HashSet::<u8>::new();\n}\n",
            ),
            ("xtask/src/main.rs", denied),
            ("checks/allocation/src/main.rs", denied),
            ("verification/qualification/src/lib.rs", denied),
            ("tests/integration.rs", denied),
            ("benches/speed.rs", denied),
            ("examples/demo.rs", denied),
            ("src/notes.txt", denied),
        ]));
        assert_eq!(
            report.problems,
            [
                "build.rs:2: `HashSet` is not allowed in non-test code",
                "extra/outside.rs:1: `HashMap` is not allowed in non-test code",
                "src/lib.rs:1: `#[path]` is not allowed in non-test code",
            ]
        );
        assert_eq!(
            report.files,
            ["build.rs", "extra/outside.rs", "src/lib.rs", "src/main.rs"]
        );
    }

    // Only the listed check crate is exempt from the source scan: another
    // file under `checks/`, such as one that library code includes with
    // `#[path]`, is scanned, and a crate under `checks/` that is not listed
    // is a finding, since its lock file would not be checked.
    #[test]
    fn files_under_checks_outside_the_check_crate_are_scanned() {
        let report = check(&tree(&[
            (
                "src/lib.rs",
                "#[path = \"../checks/shared/inner.rs\"]\nmod inner;\n",
            ),
            (
                "checks/shared/inner.rs",
                "pub type Map = HashMap<u8, u8>;\n",
            ),
            ("checks/other/Cargo.toml", CHECK_MANIFEST),
            ("checks/other/Cargo.lock", CHECK_LOCK),
            (
                "checks/allocation/src/main.rs",
                "pub type Map = HashMap<u8, u8>;\n",
            ),
        ]));
        assert_eq!(
            report.problems,
            [
                "checks/other/Cargo.lock: a crate under checks/ that is not a listed check crate",
                "checks/other/Cargo.toml: a crate under checks/ that is not a listed check crate",
                "checks/shared/inner.rs:1: `HashMap` is not allowed in non-test code",
                "src/lib.rs:1: `#[path]` is not allowed in non-test code",
            ]
        );
        assert_eq!(
            report.files,
            ["checks/shared/inner.rs", "src/lib.rs", "src/main.rs"]
        );
    }

    #[test]
    fn a_rust_file_that_cannot_be_scanned_is_a_finding() {
        let mut tree = tree(&[]);
        tree.insert("src/link.rs", Entry::Symlink("lib.rs".to_string()));
        tree.insert("src/vendor.rs", Entry::Submodule);
        tree.insert("src/latin1.rs", Entry::File(vec![b'/', b'/', 0xe9, b'\n']));
        tree.insert("tests/link.rs", Entry::Symlink("../src/lib.rs".to_string()));
        let report = check(&tree);
        assert_eq!(
            report.problems,
            [
                "src/latin1.rs: a symbolic link, a submodule or not UTF-8, so the guard cannot scan it",
                "src/link.rs: a symbolic link, a submodule or not UTF-8, so the guard cannot scan it",
                "src/vendor.rs: a symbolic link, a submodule or not UTF-8, so the guard cannot scan it",
            ]
        );
        assert_eq!(report.files, ["src/lib.rs", "src/main.rs"]);
    }

    #[test]
    fn the_step_records_what_it_read_whether_it_passes_or_fails() {
        let mut facts = Facts::new();
        let _ = run(&repo::root(), &mut facts);
        let keys: Vec<&str> = facts.iter().map(|(key, _)| key.as_str()).collect();
        assert_eq!(
            keys,
            [
                "files",
                "std_paths",
                "bin_std_paths",
                "crates",
                "repl_crates"
            ]
        );
        assert!(facts[0].1.contains("src/lib.rs"), "{facts:?}");
    }

    #[test]
    fn the_lists_of_the_repository_are_valid() {
        let root = repo::root();
        let mut problems = Vec::new();
        let std = std_entries(
            STD_PATHS,
            &fs::read_to_string(root.join(STD_PATHS)).unwrap(),
            &mut problems,
        );
        let crates = crate_entries(
            CRATES,
            &fs::read_to_string(root.join(CRATES)).unwrap(),
            &mut problems,
        );
        let program = bin_std_entries(
            BIN_STD_PATHS,
            &fs::read_to_string(root.join(BIN_STD_PATHS)).unwrap(),
            &mut problems,
        );
        assert_eq!(problems, Vec::<String>::new());
        assert_eq!(std.len(), 40);
        assert_eq!(
            program,
            [
                "std::env::current_exe",
                "std::os::unix::process::CommandExt",
                "std::process::Command",
            ]
        );
        assert!(std.contains(&"f64::mul_add".to_string()));
        assert!(std.contains(&"f64::sqrt".to_string()));
        assert_eq!(
            std.iter()
                .filter(|entry| entry.starts_with("f64::"))
                .count(),
            2
        );
        assert!(!crates.is_empty());
        assert!(crates.iter().all(|name| !denied_crate(name)));
    }

    #[test]
    fn validates_f64_primitive_entries_in_std_paths() {
        let list = "std::fmt\nf64::mul_add\nf64::sqrt\nf64::sqrt\nf64\nf64::\nf64::a::b\nf32::sqrt\nf64::sin\nf64::floor\nf64::abs_sub\nf64::to_bits\nstd::process::ExitCode\n";
        let found = problems(&[(STD_PATHS, list)]);
        let expected = [
            "guard/std-paths.txt:4: `f64::sqrt` is listed twice",
            "guard/std-paths.txt:5: `f64` is not a path",
            "guard/std-paths.txt:6: `f64::` is not a path",
            "guard/std-paths.txt:7: `f64::a::b` is not a path",
            "guard/std-paths.txt:8: `f32::sqrt` is not a path",
            "guard/std-paths.txt:9: `f64::sin` would permit a transcendental function",
            "guard/std-paths.txt:10: `f64::floor` would permit a disallowed `f64` method",
            "guard/std-paths.txt:11: `f64::abs_sub` would permit a disallowed `f64` method",
            "guard/std-paths.txt:12: `f64::to_bits` is not a permitted std-only `f64` primitive method",
        ];
        assert_eq!(found.len(), expected.len(), "{found:?}");
        for (problem, start) in found.iter().zip(expected) {
            assert!(problem.starts_with(start), "{problem} / {start}");
        }
        assert_eq!(check(&tree(&[(STD_PATHS, list)])).std_paths, 4);
    }

    #[test]
    fn float_allowlist_equals_the_single_primitive_module_and_adds_zero_baseline_entries() {
        assert_eq!(
            scan::FLOAT_ARITHMETIC_ALLOWLIST,
            ["src/binary64/primitive.rs"]
        );
        for root in scan::EXACT_PATH_ROOTS {
            assert!(
                !scan::may_allow_float_arithmetic(root),
                "baseline root {root} must not be on the float allowlist"
            );
        }
        for module in scan::EXACT_PATH_MODULES {
            let file = format!("src/{module}.rs");
            assert!(
                !scan::may_allow_float_arithmetic(&file),
                "baseline module {file} must not be on the float allowlist"
            );
            let prefix = format!("src/{module}/");
            for allowed in scan::FLOAT_ARITHMETIC_ALLOWLIST {
                assert!(
                    !allowed.starts_with(&prefix),
                    "allowlist entry {allowed} must not lie under baseline module {prefix}"
                );
            }
        }
        let tree = Tree::load(&repo::root()).expect("the tracked files");
        for (path, _) in tree.entries() {
            if path.ends_with(".rs") && scan::is_exact_path_module(path) {
                assert!(
                    !scan::may_allow_float_arithmetic(path),
                    "baseline file {path} must not be on the float allowlist"
                );
            }
        }
    }

    #[test]
    fn guard_rejects_binary64_leak_float_allow_and_mul_add_outside_primitive_fma() {
        let found = problems(&[
            ("src/number.rs", "use crate::binary64::Binary64;\n"),
            (
                "src/eval.rs",
                "#[allow(clippy::float_arithmetic, reason = \"unapproved\")]\npub fn f(x: f64) -> f64 { x + 1.0 }\n",
            ),
            (
                "src/binary64/other.rs",
                "pub fn f(a: f64, b: f64, c: f64) -> f64 { a.mul_add(b, c) }\n",
            ),
        ]);
        assert!(
            found.iter().any(|p| p.contains("src/number.rs:1:")
                && p.contains("`binary64` may not be referenced")),
            "{found:?}"
        );
        assert!(
            found.iter().any(|p| p.contains("src/eval.rs:1:")
                && p.contains("`clippy::float_arithmetic` may be allowed only in")),
            "{found:?}"
        );
        assert!(
            found.iter().any(|p| p.contains("src/binary64/other.rs:1:")
                && p.contains(".mul_add( is allowed only inside `fn fma`")),
            "{found:?}"
        );
    }

    #[test]
    fn guard_restricts_sha2_to_digest_wrapper() {
        let ok = problems(&[(
            "src/digest.rs",
            "use sha2::{Digest, Sha256};\npub(crate) fn h(b: &[u8]) -> [u8; 32] { Sha256::digest(b).into() }\n",
        )]);
        assert_eq!(ok, Vec::<String>::new());

        let bad = problems(&[
            ("src/eval.rs", "use sha2::Digest;\n"),
            ("src/lib.rs", "extern crate sha2;\n"),
        ]);
        assert!(
            bad.iter().any(|p| p.contains("src/eval.rs:1:")
                && p.contains("`sha2` may be referenced only in `src/digest.rs`")),
            "{bad:?}"
        );
        assert!(
            bad.iter().any(|p| p.contains("src/lib.rs:1:")
                && p.contains("`sha2` may be referenced only in `src/digest.rs`")),
            "{bad:?}"
        );
    }
}
