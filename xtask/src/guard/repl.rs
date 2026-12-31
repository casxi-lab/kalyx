//! The rules of the crate of the interactive session, `kalyx-repl` in
//! `repl/`: a workspace of its own, so that the library holds none of the
//! packages that handle a signal.
//!
//! - `repl/` holds the manifest, the lock file and, below `repl/src/` and
//!   `repl/tests/`, regular files that are not the manifest or the lock file
//!   of another crate. Cargo would run a `repl/build.rs`, and a symbolic link
//!   could bring in private source files of the library.
//! - The manifest names the package `kalyx-repl`, which is not published, has
//!   the license [`LICENSE`], forbids `unsafe` code and keeps the overflow
//!   checks of the release build, with no exception for a package. It has
//!   only the keys of [`TABLES`] and [`PACKAGE_KEYS`], so that no key names
//!   another source file, replaces a package or leaves out a target.
//! - The session depends on kalyx, by its path, on `signal-hook`, at one
//!   exact version without its default features, and on nothing else.
//! - The lock file holds kalyx, the session and exactly the packages of
//!   [`REPL_CRATES`], all of them from crates.io and none of
//!   [`DENIED_CRATES`](super::DENIED_CRATES).
//! - The sources below `repl/src/` hold no `include!`, no `#[path]` and no
//!   macro metavariable in an attribute, which could stand for one
//!   ([`scan::outside_sources`]). So the session uses kalyx as any other
//!   crate does, and the compiler gives it the public interface alone.
//! - The lock file and the package list of the library name no package of
//!   [`REPL_ONLY`], and the manifest of the library leaves `repl/` out of its
//!   workspace and of the published package.

use toml::{Table, Value};

use super::{
    CRATES, LICENSE, REPL_CRATES, check_lock, crate_entries, entries, locked_packages, read_list,
};
use crate::repo::{Entry, Tree, is_within};
use crate::scan;

/// The package of the interactive session, and the one of the library.
const NAME: &str = "kalyx-repl";
const LIBRARY: &str = "kalyx";

const MANIFEST: &str = "repl/Cargo.toml";
const LOCK: &str = "repl/Cargo.lock";
const SOURCES: &str = "repl/src/";
const TESTS: &str = "repl/tests/";

/// The package whose handler sets the flag of a signal.
const SIGNAL: &str = "signal-hook";

/// The packages that may not be in the library: the session itself, and
/// those that handle a signal.
const REPL_ONLY: [&str; 5] = [NAME, SIGNAL, "signal-hook-registry", "ctrlc", "errno"];

/// The tables that the manifest may have.
const TABLES: [&str; 5] = ["package", "workspace", "dependencies", "lints", "profile"];

/// The keys that its `[package]` table may have.
const PACKAGE_KEYS: [&str; 7] = [
    "name",
    "version",
    "description",
    "edition",
    "license",
    "publish",
    "rust-version",
];

/// The source of a package of crates.io in a lock file.
const CRATES_IO: &str = "registry+https://github.com/rust-lang/crates.io-index";

/// Adds every problem of the crate of the interactive session in `tree`, and
/// of what the library has of it. Returns the number of entries of
/// [`REPL_CRATES`].
pub(super) fn check_repl_crate(tree: &Tree, problems: &mut Vec<String>) -> usize {
    match tree.text(MANIFEST) {
        Some(text) => {
            if let Some(manifest) = parse(MANIFEST, text, problems) {
                check_manifest(&manifest, problems);
            }
        }
        None => problems.push(format!("{MANIFEST} is missing")),
    }
    let list = read_list(tree, REPL_CRATES, crate_entries, problems);
    match tree.text(LOCK) {
        Some(lock) => {
            let own = [LIBRARY, NAME];
            check_lock(LOCK, lock, &own, (REPL_CRATES, &list), true, problems);
            check_origins(lock, problems);
        }
        None => problems.push(format!("{LOCK} is missing")),
    }
    check_library(tree, problems);
    check_files(tree, problems);
    list.len()
}

/// The manifest `text` at `path`, unless it is not TOML, which is a problem.
fn parse(path: &str, text: &str, problems: &mut Vec<String>) -> Option<Table> {
    text.parse()
        .map_err(|error: toml::de::Error| {
            problems.push(format!("{path}: not valid TOML: {}", error.message()));
        })
        .ok()
}

/// The value at `keys` below `table`.
fn value<'a>(table: &'a Table, keys: &[&str]) -> Option<&'a Value> {
    let (first, rest) = keys.split_first()?;
    rest.iter()
        .try_fold(table.get(*first)?, |value, key| value.get(key))
}

/// The keys of the table at `keys` below `table`; none when there is no such
/// table.
fn keys_of<'a>(table: &'a Table, keys: &[&str]) -> impl Iterator<Item = &'a String> {
    value(table, keys)
        .and_then(Value::as_table)
        .into_iter()
        .flat_map(Table::keys)
}

fn check_manifest(manifest: &Table, problems: &mut Vec<String>) {
    let mut problem = |text: String| problems.push(format!("{MANIFEST}: {text}"));
    for key in manifest
        .keys()
        .filter(|key| !TABLES.contains(&key.as_str()))
    {
        problem(format!("the table `{key}` is not allowed"));
    }
    for key in keys_of(manifest, &["package"]).filter(|key| !PACKAGE_KEYS.contains(&key.as_str())) {
        problem(format!("the key `{key}` of `[package]` is not allowed"));
    }
    for (key, expected, shown) in [
        ("name", Value::from(NAME), format!("\"{NAME}\"")),
        ("publish", Value::from(false), "false".to_string()),
        ("license", Value::from(LICENSE), format!("\"{LICENSE}\"")),
    ] {
        if value(manifest, &["package", key]) != Some(&expected) {
            problem(format!("`[package]` must set `{key} = {shown}`"));
        }
    }
    if value(manifest, &["workspace"]) != Some(&Value::Table(Table::new())) {
        problem("the table `[workspace]` must be there and be empty".to_string());
    }
    if value(manifest, &["lints", "rust", "unsafe_code"]) != Some(&"forbid".into()) {
        problem("`[lints.rust]` must set `unsafe_code = \"forbid\"`".to_string());
    }
    let release = value(manifest, &["profile", "release"]).and_then(Value::as_table);
    if keys_of(manifest, &["profile"]).count() != 1
        || release.is_none_or(|release| {
            release.len() != 1 || release.get("overflow-checks") != Some(&Value::Boolean(true))
        })
    {
        problem(
            "the only profile must be `[profile.release]`, with `overflow-checks = true` alone"
                .to_string(),
        );
    }
    for key in keys_of(manifest, &["dependencies"])
        .filter(|key| ![LIBRARY, SIGNAL].contains(&key.as_str()))
    {
        problem(format!("the dependency `{key}` is not allowed"));
    }
    if !value(manifest, &["dependencies", LIBRARY])
        .and_then(Value::as_table)
        .is_some_and(|kalyx| kalyx.len() == 1 && kalyx.get("path") == Some(&"..".into()))
    {
        problem(format!(
            "the dependency `{LIBRARY}` must be `{{ path = \"..\" }}`"
        ));
    }
    if !value(manifest, &["dependencies", SIGNAL])
        .and_then(Value::as_table)
        .is_some_and(|signal| {
            signal.len() == 2
                && signal.get("default-features") == Some(&Value::Boolean(false))
                && signal
                    .get("version")
                    .and_then(Value::as_str)
                    .is_some_and(is_exact)
        })
    {
        problem(format!(
            "the dependency `{SIGNAL}` must be `{{ version = \"=X.Y.Z\", default-features = false }}`"
        ));
    }
}

/// Whether the version requirement `version` names one version, `=X.Y.Z`:
/// `=X.Y` would admit every `X.Y.Z`.
fn is_exact(version: &str) -> bool {
    version.strip_prefix('=').is_some_and(|version| {
        version.split('.').count() == 3
            && version
                .split('.')
                .all(|part| !part.is_empty() && part.bytes().all(|byte| byte.is_ascii_digit()))
    })
}

/// Reports the packages of the lock file `lock` of the session that come
/// from elsewhere than crates.io. [`check_lock`] reports a lock file that
/// cannot be read.
fn check_origins(lock: &str, problems: &mut Vec<String>) {
    for package in locked_packages(lock).into_iter().flatten() {
        if let (Some(name), Some(source)) = (package.name, package.source)
            && source != CRATES_IO
        {
            problems.push(format!(
                "{LOCK}:{}: package `{name}` comes from `{source}`, not from crates.io",
                package.line
            ));
        }
    }
}

/// Reports what the library has of the session: a package of [`REPL_ONLY`]
/// in its lock file or its package list, or `repl/` in its workspace or its
/// published package.
fn check_library(tree: &Tree, problems: &mut Vec<String>) {
    let mut only = |path: &str, line: usize, name: &str| {
        if REPL_ONLY.contains(&name) {
            problems.push(format!(
                "{path}:{line}: package `{name}` is for the interactive session alone, not for the library"
            ));
        }
    };
    let lock = tree.text("Cargo.lock").unwrap_or_default();
    for package in locked_packages(lock).into_iter().flatten() {
        only(
            "Cargo.lock",
            package.line,
            package.name.as_deref().unwrap_or_default(),
        );
    }
    for (line, name) in entries(tree.text(CRATES).unwrap_or_default()) {
        only(CRATES, line, name);
    }
    let text = tree.text("Cargo.toml").unwrap_or_default();
    let Some(manifest) = parse("Cargo.toml", text, problems) else {
        return;
    };
    for (table, dir) in [("workspace", "repl"), ("package", "/repl/")] {
        if !value(&manifest, &[table, "exclude"])
            .and_then(Value::as_array)
            .is_some_and(|exclude| exclude.contains(&dir.into()))
        {
            problems.push(format!(
                "Cargo.toml: `exclude` of `[{table}]` must hold `{dir}`"
            ));
        }
    }
}

/// Reports the entries below `repl/` that the crate may not have, and what
/// its sources could take in from elsewhere.
fn check_files(tree: &Tree, problems: &mut Vec<String>) {
    for (path, entry) in tree.entries().filter(|(path, _)| is_within(path, "repl")) {
        let file = path.rsplit('/').next().unwrap_or_default();
        let below = path.starts_with(SOURCES) || path.starts_with(TESTS);
        if ![MANIFEST, LOCK].contains(&path)
            && (!below || ["Cargo.toml", "Cargo.lock"].contains(&file))
        {
            problems.push(format!("{path}: not a file that repl/ may hold"));
            continue;
        }
        let Entry::File(bytes) = entry else {
            problems.push(format!(
                "{path}: a symbolic link or a submodule, which repl/ may not hold"
            ));
            continue;
        };
        if !path.starts_with(SOURCES) || !path.ends_with(".rs") {
            continue;
        }
        let Ok(text) = std::str::from_utf8(bytes) else {
            problems.push(format!("{path}: not UTF-8, so the guard cannot scan it"));
            continue;
        };
        match scan::outside_sources(text) {
            Ok(findings) => {
                for finding in findings {
                    problems.push(format!(
                        "{path}:{}: {} is not allowed in the sources of the interactive session",
                        finding.line, finding.message
                    ));
                }
            }
            Err(finding) => {
                problems.push(format!("{path}:{}: {}", finding.line, finding.message));
            }
        }
    }
}

#[cfg(test)]
pub(super) mod tests {
    use super::*;
    use crate::guard::tests::{LOCK as ROOT_LOCK, MANIFEST as ROOT_MANIFEST, problems, tree};
    use crate::guard::{BIN_STD_PATHS, check};

    const REPL: &str = "[package]\nname = \"kalyx-repl\"\nversion = \"0.0.0\"\nlicense = \"MIT\"\npublish = false\n\n[workspace]\n\n[dependencies]\nkalyx = { path = \"..\" }\nsignal-hook = { version = \"=0.4.6\", default-features = false }\n\n[lints.rust]\nunsafe_code = \"forbid\"\n\n[profile.release]\noverflow-checks = true\n";
    const REPL_LOCK: &str = "version = 4\n\n[[package]]\nname = \"kalyx\"\nversion = \"0.1.0\"\n\n[[package]]\nname = \"kalyx-repl\"\nversion = \"0.0.0\"\n\n[[package]]\nname = \"num-traits\"\nversion = \"0.2.19\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"\n\n[[package]]\nname = \"signal-hook\"\nversion = \"0.4.6\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"\n";

    /// The files of a valid crate of the session.
    pub(in crate::guard) const FILES: [(&str, &str); 5] = [
        (MANIFEST, REPL),
        (LOCK, REPL_LOCK),
        (REPL_CRATES, "# Packages.\nnum-traits\nsignal-hook\n"),
        ("repl/src/main.rs", "fn main() {}\n"),
        (
            "repl/tests/session.rs",
            "#[path = \"../../tests/support/replay.rs\"]\nmod replay;\n",
        ),
    ];

    /// The entry of a registry package in a lock file.
    fn registry(name: &str) -> String {
        format!("\n[[package]]\nname = \"{name}\"\nversion = \"1.0.0\"\nsource = \"{CRATES_IO}\"\n")
    }

    /// The problems when `from` is replaced by `to` in the manifest of the
    /// session.
    fn with(from: &str, to: &str) -> Vec<String> {
        assert_eq!(REPL.matches(from).count(), 1, "{from}");
        problems(&[(MANIFEST, &REPL.replace(from, to))])
    }

    const NONE: [&str; 0] = [];

    #[test]
    fn a_missing_file_of_the_repl_crate_is_a_finding() {
        for path in [MANIFEST, LOCK, REPL_CRATES, BIN_STD_PATHS] {
            let mut files = crate::guard::tests::files(&[]);
            files.retain(|(file, _)| *file != path);
            let found = check(&Tree::from_files(&files)).problems;
            let mut expected = vec![format!("{path} is missing")];
            if path == REPL_CRATES {
                for (line, name) in [(11, "num-traits"), (16, "signal-hook")] {
                    expected.push(format!(
                        "repl/Cargo.lock:{line}: package `{name}` is not in guard/repl-crates.txt"
                    ));
                }
            }
            assert_eq!(found, expected);
        }
        assert_eq!(
            problems(&[(MANIFEST, "[package\n")]),
            ["repl/Cargo.toml: not valid TOML: unclosed table, expected `]`"]
        );
    }

    #[test]
    fn rejects_a_repl_crate_that_can_be_published() {
        for publish in ["", "publish = true\n", "publish = [\"x\"]\n"] {
            assert_eq!(
                with("publish = false\n", publish),
                ["repl/Cargo.toml: `[package]` must set `publish = false`"]
            );
        }
        assert_eq!(
            with("\"kalyx-repl\"", "\"kalyx\""),
            ["repl/Cargo.toml: `[package]` must set `name = \"kalyx-repl\"`"]
        );
    }

    #[test]
    fn rejects_a_repl_license_other_than_mit() {
        for license in ["", "license = \"MIT OR Apache-2.0\"\n"] {
            assert_eq!(
                with("license = \"MIT\"\n", license),
                ["repl/Cargo.toml: `[package]` must set `license = \"MIT\"`"]
            );
        }
    }

    #[test]
    fn rejects_a_repl_crate_that_may_allow_unsafe_code() {
        for lints in [
            "",
            "[lints.rust]\nunsafe_code = \"deny\"\n",
            "[lints.clippy]\nunsafe_code = \"forbid\"\n",
            "[lints]\nworkspace = true\n",
        ] {
            assert_eq!(
                with("[lints.rust]\nunsafe_code = \"forbid\"\n", lints),
                ["repl/Cargo.toml: `[lints.rust]` must set `unsafe_code = \"forbid\"`"]
            );
        }
    }

    #[test]
    fn rejects_a_repl_release_profile_without_overflow_checks() {
        for profile in [
            "",
            "[profile.release]\n",
            "[profile.release]\noverflow-checks = false\n",
            "[profile.release]\noverflow-checks = \"true\"\n",
            "[profile.release]\noverflow-checks = true\nlto = true\n",
            "[profile.dev]\noverflow-checks = true\n",
            "[profile.release]\noverflow-checks = true\n[profile.dev]\nopt-level = 1\n",
            "[profile.release]\noverflow-checks = true\n[profile.release.package.kalyx]\noverflow-checks = false\n",
        ] {
            assert_eq!(
                with("[profile.release]\noverflow-checks = true\n", profile),
                [
                    "repl/Cargo.toml: the only profile must be `[profile.release]`, with `overflow-checks = true` alone"
                ],
                "{profile}"
            );
        }
    }

    #[test]
    fn rejects_a_signal_hook_without_an_exact_pin() {
        let pinned = "{ version = \"=0.4.6\", default-features = false }";
        for loose in [
            "\"=0.4.6\"",
            "{ version = \"0.4.6\", default-features = false }",
            "{ version = \"^0.4.6\", default-features = false }",
            "{ version = \"=0.4\", default-features = false }",
            "{ version = \"=0.4.*\", default-features = false }",
            "{ version = \"=0.4.6\" }",
            "{ version = \"=0.4.6\", default-features = true }",
            "{ version = \"=0.4.6\", default-features = false, features = [\"iterator\"] }",
            "{ git = \"https://example.org/x\", default-features = false }",
        ] {
            assert_eq!(
                with(pinned, loose),
                [
                    "repl/Cargo.toml: the dependency `signal-hook` must be `{ version = \"=X.Y.Z\", default-features = false }`"
                ],
                "{loose}"
            );
        }
        // Another way to write the same.
        assert_eq!(
            with(
                &format!("signal-hook = {pinned}\n"),
                "[dependencies.signal-hook]\ndefault-features = false\nversion = '=0.4.10'\n"
            ),
            NONE
        );
    }

    #[test]
    fn rejects_another_dependency_of_the_repl_crate() {
        let kalyx = "kalyx = { path = \"..\" }\n";
        assert_eq!(
            with(kalyx, &format!("{kalyx}libc = \"=0.2.191\"\n")),
            ["repl/Cargo.toml: the dependency `libc` is not allowed"]
        );
        for other in [
            "",
            "kalyx = \"=0.3.0\"\n",
            "kalyx = { path = \"../other\" }\n",
            "kalyx = { path = \"..\", features = [\"x\"] }\n",
        ] {
            assert_eq!(
                with(kalyx, other),
                ["repl/Cargo.toml: the dependency `kalyx` must be `{ path = \"..\" }`"],
                "{other}"
            );
        }
    }

    #[test]
    fn rejects_a_repl_manifest_that_moves_targets_or_patches() {
        for (extra, table) in [
            (
                "[[bin]]\nname = \"kalyx-repl\"\npath = \"../src/main.rs\"\n",
                "bin",
            ),
            ("[lib]\npath = \"../src/lib.rs\"\n", "lib"),
            ("[patch.crates-io]\nlibc = { path = \"x\" }\n", "patch"),
            (
                "[target.'cfg(unix)'.dependencies]\nlibc = \"1\"\n",
                "target",
            ),
            ("[build-dependencies]\nlibc = \"1\"\n", "build-dependencies"),
            (
                "[dev-dependencies]\nsignal-hook = \"=0.4.6\"\n",
                "dev-dependencies",
            ),
        ] {
            assert_eq!(
                problems(&[(MANIFEST, &format!("{REPL}\n{extra}"))]),
                [format!(
                    "repl/Cargo.toml: the table `{table}` is not allowed"
                )]
            );
        }
        for (key, value) in [("build", "\"../b.rs\""), ("autotests", "false")] {
            assert_eq!(
                with(
                    "publish = false\n",
                    &format!("publish = false\n{key} = {value}\n")
                ),
                [format!(
                    "repl/Cargo.toml: the key `{key}` of `[package]` is not allowed"
                )]
            );
        }
        for workspace in ["", "[workspace]\nmembers = [\"x\"]\n"] {
            assert_eq!(
                with("[workspace]\n", workspace),
                ["repl/Cargo.toml: the table `[workspace]` must be there and be empty"]
            );
        }
    }

    #[test]
    fn the_lock_file_of_the_repl_crate_holds_exactly_the_listed_packages() {
        assert_eq!(problems(&[]), NONE);
        let lock = |name: &str| format!("{REPL_LOCK}{}", registry(name));
        assert_eq!(
            problems(&[(LOCK, &lock("errno"))]),
            ["repl/Cargo.lock:21: package `errno` is not in guard/repl-crates.txt"]
        );
        assert_eq!(
            problems(&[(REPL_CRATES, "num-traits\nsignal-hook\nerrno\n")]),
            ["guard/repl-crates.txt: package `errno` is not in repl/Cargo.lock"]
        );
        assert_eq!(
            problems(&[
                (LOCK, &lock("rand_core")),
                (REPL_CRATES, "num-traits\nsignal-hook\nrand_core\n")
            ]),
            [
                "repl/Cargo.lock:21: package `rand_core` is never allowed, even when guard/repl-crates.txt names it"
            ]
        );
        // A registry package with the name of the library or of the session is
        // neither.
        for name in ["kalyx", "kalyx-repl"] {
            assert_eq!(
                problems(&[(LOCK, &lock(name))]),
                [format!(
                    "repl/Cargo.lock:21: package `{name}` is not in guard/repl-crates.txt"
                )]
            );
        }
    }

    #[test]
    fn rejects_a_repl_package_from_another_source() {
        let git = "git+https://example.org/signal-hook#0123456789";
        let (before, after) = REPL_LOCK.rsplit_once(CRATES_IO).unwrap();
        assert_eq!(
            problems(&[(LOCK, &format!("{before}{git}{after}"))]),
            [format!(
                "repl/Cargo.lock:16: package `signal-hook` comes from `{git}`, not from crates.io"
            )]
        );
    }

    // Cargo reads each of these lock files, and a reader of lines that knows
    // only the form that Cargo writes misses a package or its source.
    #[test]
    fn rejects_a_lock_file_in_another_form() {
        let entry = registry("ctrlc");
        let source = format!("\"{CRATES_IO}\"");
        for (path, lock) in [(LOCK, REPL_LOCK), ("Cargo.lock", ROOT_LOCK)] {
            for other in [
                entry.replace("[[package]]", "[[ package ]]"),
                entry.replace("[[package]]", "[[package]] # x"),
                entry.replace("[[package]]", "[[\"package\"]]"),
                entry.replace("[[package]]", "[root]"),
                entry
                    .replace("source =", "\"source\" =")
                    .replace("ctrlc", "kalyx"),
                entry.replace(&source, &format!("'{CRATES_IO}'")),
                entry.replace(&source, &format!("{source} # x")),
            ] {
                assert_eq!(
                    problems(&[(path, &format!("{lock}{other}"))]),
                    [format!(
                        "{path}: not in the form that Cargo writes, so the guard cannot read it"
                    )],
                    "{other}"
                );
            }
            assert_eq!(
                problems(&[(path, &format!("{lock}[[package]\n"))]),
                [format!(
                    "{path}: not in the form that Cargo writes, so the guard cannot read it"
                )]
            );
        }
    }

    // Cargo writes no source for a package from a directory, so a package of
    // a list has one, also beside another version of the same name.
    #[test]
    fn rejects_a_listed_package_without_a_source() {
        let local = |name: &str| format!("\n[[package]]\nname = \"{name}\"\nversion = \"9.0.0\"\n");
        for (path, lock, name, list) in [
            (LOCK, REPL_LOCK, "signal-hook", REPL_CRATES),
            ("Cargo.lock", ROOT_LOCK, "num-traits", CRATES),
        ] {
            let line = lock.lines().count() + 2;
            assert_eq!(
                problems(&[(path, &format!("{lock}{}", local(name)))]),
                [format!(
                    "{path}:{line}: package `{name}` has no source, so it is not the package that {list} names"
                )]
            );
            assert_eq!(
                problems(&[(path, &format!("{lock}{}", local("kalyx")))]),
                [format!(
                    "{path}:{line}: package `kalyx` of this repository is listed twice"
                )]
            );
        }
        assert_eq!(
            problems(&[(LOCK, "version = 4\n"), (REPL_CRATES, "")]),
            [
                "repl/Cargo.lock: package `kalyx` of this repository is not in it",
                "repl/Cargo.lock: package `kalyx-repl` of this repository is not in it",
            ]
        );
    }

    #[test]
    fn rejects_a_signal_crate_in_the_library_even_when_listed() {
        for name in REPL_ONLY {
            let reason = "is for the interactive session alone, not for the library";
            assert_eq!(
                problems(&[
                    ("Cargo.lock", &format!("{ROOT_LOCK}{}", registry(name))),
                    (CRATES, &format!("num-traits\n{name}\n")),
                ]),
                [
                    format!("Cargo.lock:15: package `{name}` {reason}"),
                    format!("guard/crates.txt:2: package `{name}` {reason}"),
                ]
            );
        }
    }

    #[test]
    fn rejects_path_attributes_and_includes_in_the_repl_sources() {
        for (text, line, what) in [
            ("fn main() {\n    include!(\"x.rs\");\n}\n", 2, "`include!`"),
            (
                "use std::include as splice;\nsplice!(\"x.rs\");\n",
                1,
                "`include!`",
            ),
            (
                "macro_rules! m {\n    () => { include!(\"x.rs\"); };\n}\n",
                2,
                "`include!`",
            ),
            (
                "#[path = \"../../src/digest.rs\"]\nmod digest;\n",
                1,
                "`#[path]`",
            ),
            (
                "#[cfg(test)]\n#[path = \"x.rs\"]\nmod tests;\n",
                2,
                "`#[path]`",
            ),
            (
                "#[cfg_attr(unix, path = \"x.rs\")]\nmod x;\n",
                1,
                "`#[path]`",
            ),
            ("#[r#path = \"x.rs\"]\nmod x;\n", 1, "`#[path]`"),
            (
                "mod x {\n    #![path = \"../../src\"]\n    mod digest;\n}\n",
                2,
                "`#[path]`",
            ),
            (
                "macro_rules! m {\n    ($m:meta) => {\n        #[$m]\n        mod digest;\n    };\n}\n",
                3,
                "a macro metavariable in an attribute",
            ),
        ] {
            assert_eq!(
                problems(&[("repl/src/main.rs", text)]),
                [format!(
                    "repl/src/main.rs:{line}: {what} is not allowed in the sources of the interactive session"
                )],
                "{text}"
            );
        }
        let allowed = "//! `include!` and #[path = \"x\"] in a comment.\n\n/// #[path = \"x\"] include!\nmod line;\nconst HELP: &str = include_str!(\"help.txt\");\nconst TEXT: &str = \"include!(1) #[path = 2]\";\nfn f(mut path: u8) -> [u8; 1] {\n    path = 1;\n    [path]\n}\n";
        assert_eq!(problems(&[("repl/src/main.rs", allowed)]), NONE);
        assert_eq!(
            problems(&[("repl/src/main.rs", "fn main() {\n")]),
            ["repl/src/main.rs:1: cannot parse: cannot parse string into token stream"]
        );
    }

    #[test]
    fn rejects_other_files_in_the_repl_crate() {
        for path in [
            "repl/build.rs",
            "repl/.cargo/config.toml",
            "repl/examples/x.rs",
            "repl/src/x/Cargo.toml",
            "repl/tests/x/Cargo.lock",
        ] {
            assert_eq!(
                problems(&[(path, "")]),
                [format!("{path}: not a file that repl/ may hold")]
            );
        }
        assert_eq!(problems(&[("repl/src/line/help.txt", "")]), NONE);
    }

    #[test]
    fn a_link_in_the_repl_crate_is_a_finding() {
        for path in ["repl/src/inner", "repl/src/x.rs", "repl/tests/x.rs"] {
            for entry in [Entry::Symlink("../../src".to_string()), Entry::Submodule] {
                let mut tree = tree(&[]);
                tree.insert(path, entry);
                assert_eq!(
                    check(&tree).problems,
                    [format!(
                        "{path}: a symbolic link or a submodule, which repl/ may not hold"
                    )]
                );
            }
        }
        let mut linked = tree(&[]);
        linked.insert("repl", Entry::Symlink("src".to_string()));
        assert_eq!(
            check(&linked).problems,
            ["repl: not a file that repl/ may hold"]
        );
        let mut tree = tree(&[]);
        tree.insert("repl/src/x.rs", Entry::File(vec![b'/', b'/', 0xe9, b'\n']));
        assert_eq!(
            check(&tree).problems,
            ["repl/src/x.rs: not UTF-8, so the guard cannot scan it"]
        );
    }

    #[test]
    fn rejects_a_root_manifest_that_does_not_exclude_the_repl_crate() {
        for (table, dir) in [("package", "/repl/"), ("workspace", "repl")] {
            let key = format!("exclude = [\"{dir}\"]\n");
            assert_eq!(ROOT_MANIFEST.matches(&key).count(), 1);
            // `repl/` would leave docs/components/repl/ out of the package.
            for other in ["", "exclude = [\"xtask\", \"repl/\"]\n"] {
                assert_eq!(
                    problems(&[("Cargo.toml", &ROOT_MANIFEST.replace(&key, other))]),
                    [format!(
                        "Cargo.toml: `exclude` of `[{table}]` must hold `{dir}`"
                    )]
                );
            }
        }
    }

    #[test]
    fn the_repository_keeps_the_rules() {
        let tree = Tree::load(&crate::repo::root()).expect("the tracked files");
        let mut found = check(&tree).problems;
        assert_eq!(found, NONE);
        let list = crate_entries(REPL_CRATES, tree.text(REPL_CRATES).unwrap(), &mut found);
        assert_eq!(list.len(), 19);
        for name in entries(tree.text(CRATES).unwrap()) {
            assert!(list.contains(&name.1.to_string()), "{name:?}");
        }
    }
}
