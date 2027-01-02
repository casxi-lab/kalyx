//! `cargo xtask interfaces`: the interfaces of the standard library that the
//! library and its dependencies use, exported to [`LIST`].
//!
//! The command reads the non-test code of the library, from `src/lib.rs` on,
//! and of every package that it needs outside tests and build scripts, as
//! `cargo metadata` resolves them; a procedural macro and what only it needs
//! run in the compiler and are left out. The program `src/main.rs` and the
//! interactive session are not part of the library and are not read.
//!
//! # Packages without `std`
//!
//! A package is `core` in the list when it is `#![no_std]`, no `extern crate
//! std` of it can be compiled with the features that Cargo resolves, and the
//! same holds for every package that it needs. The compiler then loads no
//! `std` for it, so neither a path of `std` nor a method of `f64` that only
//! `std` has, such as `log2`, can compile in it, and its code is not read
//! further. Where the command cannot decide a condition, such as one on the
//! target, it takes the package to load `std`. A file that a build script
//! generates is not read.
//!
//! # Packages with `std`
//!
//! Every other package is `std` in the list, and the command collects from
//! the files that its modules reach:
//!
//! - the paths that start with `std`, and in the library `f64::mul_add` and
//!   `f64::sqrt`, as the guard step reads them ([`scan`]);
//! - the macros that only `std` has and that need no path ([`MACROS`] and
//!   those that detect features of the processor);
//! - in a dependency, the floating-point methods that only `std` has
//!   ([`METHODS`]), called as `.name` or named as `::name`. They are found by
//!   name, so a method of the same name on another type counts too, and
//!   `f64::name` stands for the method of `f32` as well. In the library they
//!   are not looked for by name, since its exact types have methods of these
//!   names: Clippy's `disallowed-methods` rejects those of `f64` by type,
//!   but for `abs_sub`, which the guard step rejects, and `sqrt`, which it
//!   reads in `src/binary64/primitive.rs`.
//!
//! An interface that neither the library nor a dependency may use fails the
//! command, also with `--write` ([`denied`]): the modules of `std` in
//! [`DENIED`], which reach the process, its streams, files, the network and
//! threads; the names and paths that the guard step denies to the package,
//! a name in a dependency wherever it stands; the macros of [`MACROS`]; in
//! the library, the macros that detect features of the processor; and `std`
//! as a whole, in a glob, under another name or re-exported, since what is
//! used through it cannot be seen. So does a package whose files the command
//! may not all read: one with a file module declared in a macro, and a
//! dependency with `include!` or a `#[path]` attribute, which the guard step
//! rejects in the library.
//!
//! Code behind a feature that is off is read like the rest. A path that the
//! allow list of the guard step permits is listed as the entry that permits
//! it, and any other interface as it is written.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

use proc_macro2::{TokenStream, TokenTree};
use serde_json::Value as Json;
use syn::punctuated::Punctuated;
use syn::visit::{self, Visit};
use syn::{Attribute, ImplItem, Item, Meta, Stmt, TraitItem};

use crate::scan::{impl_item_attrs, is_test_code, item_attrs, plain, trait_item_attrs};
use crate::{check, guard, scan};

/// The exported list.
pub const LIST: &str = "api/std-interfaces.txt";

/// The head of [`LIST`].
const HEAD: &str = "\
# The interfaces of the standard library that the library kalyx and the
# packages that it needs name outside tests and build scripts.
#
# `cargo xtask interfaces` exports the list, and a test of xtask fails when it
# differs, so a change of an interface or of a dependency changes this file in
# the same change; `cargo xtask interfaces --write` writes it. The program
# src/main.rs and the interactive session in repl/ are not read. The list
# covers every target and the code behind features that are off.
#
# It takes for granted that a host has all of `core`, `alloc` and the prelude:
# names used without a path, such as `String` and `format!`, and paths of
# `core` and `alloc` are not in it.
#
# `package <name> core`: neither the package nor one that it needs loads
# `std`, so it uses nothing of the standard library beyond `core` and `alloc`.
# It can still declare functions of the C library, as `libc` does.
# `package <name> std`: the package is read for the lines below.
# `listed <entry> <packages>`: an entry of guard/std-paths.txt, the allow list
# for the code of the library, that covers what the packages use. The entry
# can be wider than the use.
# `unlisted <interface> <packages>`: an interface that only dependencies use
# and that the allow list, which does not bind them, does not hold.
#
# `f64::<name>` stands for the method of `f32` as well. In a dependency it is
# found by its name, so a method of another type with that name counts too.
";

/// The macros that only `std` has and that no code outside the program may
/// use: those that print, and `thread_local!`.
const MACROS: [&str; 6] = [
    "dbg",
    "eprint",
    "eprintln",
    "print",
    "println",
    "thread_local",
];

/// The modules of `std` that no code outside the program may use.
const DENIED: [&str; 7] = ["env", "fs", "io", "net", "os", "process", "thread"];

/// The stable methods of `f64` and `f32` that only `std` has in the pinned
/// toolchain, beside the transcendental functions of [`scan::LIBM`].
const METHODS: [&str; 12] = [
    "abs_sub",
    "ceil",
    "div_euclid",
    "floor",
    "fract",
    "mul_add",
    "powi",
    "rem_euclid",
    "round",
    "round_ties_even",
    "sqrt",
    "trunc",
];

/// A package that the library needs outside tests and build scripts, or the
/// library itself.
#[derive(Debug, Clone, Default)]
struct Package {
    name: String,
    /// Whether it is the library itself.
    library: bool,
    /// The directory of its manifest.
    dir: PathBuf,
    /// The root file of its library, below `dir`.
    root: String,
    features: BTreeSet<String>,
    /// The identifiers of the packages that it needs.
    needs: Vec<String>,
}

/// The exported interfaces.
#[derive(Debug, Default, PartialEq, Eq)]
struct Export {
    /// Each package, with whether it can use `std`.
    packages: BTreeMap<String, bool>,
    /// Each interface, with the packages that use it.
    interfaces: BTreeMap<String, BTreeSet<String>>,
}

/// Runs `cargo xtask interfaces` with the arguments `args`.
pub fn command(root: &Path, args: &[&str]) -> ExitCode {
    let write = match args {
        [] => false,
        ["--write"] => true,
        _ => {
            eprintln!("usage: cargo xtask interfaces [--write]");
            return ExitCode::from(2);
        }
    };
    match run(root, write) {
        Ok(summary) => {
            println!("{summary}");
            ExitCode::SUCCESS
        }
        Err(problem) => {
            eprintln!("{problem}");
            ExitCode::FAILURE
        }
    }
}

/// Exports the list and compares it with [`LIST`], or writes it there.
/// Returns what was found in one line.
fn run(root: &Path, write: bool) -> Result<String, String> {
    let export = export(&packages(&metadata(root)?)?)?;
    let allowed = read(&root.join(guard::STD_PATHS))?;
    let text = render(&export, &entries(&allowed));
    let path = root.join(LIST);
    if write {
        fs::write(&path, &text).map_err(|error| format!("cannot write {LIST}: {error}"))?;
    } else {
        let listed = read(&path)?;
        if listed != text {
            return Err(format!(
                "{LIST} differs from the export; `cargo xtask interfaces --write` writes it:\n{}",
                difference(&listed, &text)
            ));
        }
    }
    let count = |word: &str| text.lines().filter(|line| line.starts_with(word)).count();
    Ok(format!(
        "{LIST}: {} packages, {} of them without std; {} listed and {} unlisted interfaces",
        export.packages.len(),
        export.packages.values().filter(|std| !**std).count(),
        count("listed "),
        count("unlisted "),
    ))
}

/// Fails when `export` holds an interface that no code outside the program
/// may use, or that the library `library` may not use.
fn refuse(export: &Export, library: Option<&str>) -> Result<(), String> {
    let refused: Vec<String> = (export.interfaces.iter())
        .filter(|(interface, users)| {
            // No path names these macros, so the guard step does not see them.
            let detects =
                interface.ends_with('!') && library.is_some_and(|library| users.contains(library));
            denied(interface) || detects
        })
        .map(|(interface, users)| {
            let users: Vec<&str> = users.iter().map(String::as_str).collect();
            let users = users.join(", ");
            format!("`{interface}` may not be used, but is in {users}")
        })
        .collect();
    if refused.is_empty() {
        Ok(())
    } else {
        Err(refused.join("\n"))
    }
}

/// Whether no code outside the program may use `interface`. `std` alone is a
/// glob, another name or a re-export of the whole library.
fn denied(interface: &str) -> bool {
    let parts: Vec<&str> = interface.trim_end_matches('!').split("::").collect();
    parts[..] == ["std"]
        || (parts.iter()).any(|part| MACROS.contains(part) || named(part))
        || matches!(parts[..], ["std", module, ..] if DENIED.contains(&module))
}

/// Whether the identifier `name` may not stand in the code of a dependency:
/// those that the guard step denies to the package, and the last names of the
/// paths in [`guard::DENIED_STD`] that are not among them, but for `thread`.
/// `include` reads another file and is judged by [`Names`].
fn named(name: &str) -> bool {
    name != "include" && scan::NAMES.iter().any(|(denied, _)| *denied == name)
        || ["hash_map", "hash_set", "UNIX_EPOCH"].contains(&name)
}

/// What Cargo resolves for the package at `root`.
fn metadata(root: &Path) -> Result<Json, String> {
    let output = Command::new(check::cargo())
        .args(["metadata", "--format-version", "1", "--locked"])
        .args(["--manifest-path", "Cargo.toml"])
        .current_dir(root)
        .output()
        .map_err(|error| format!("cannot run cargo metadata: {error}"))?;
    if !output.status.success() {
        return Err(format!(
            "cargo metadata failed: {}",
            String::from_utf8_lossy(&output.stderr).trim()
        ));
    }
    serde_json::from_slice(&output.stdout)
        .map_err(|error| format!("cargo metadata printed no valid JSON: {error}"))
}

/// The root package of `metadata` and the packages that it needs outside
/// tests and build scripts, by their identifiers.
fn packages(metadata: &Json) -> Result<BTreeMap<String, Package>, String> {
    let list = |value: &Json| value.as_array().cloned().unwrap_or_default();
    let text = |value: &Json| value.as_str().unwrap_or_default().to_string();
    let find = |array: &Json, id: &str| {
        list(array)
            .into_iter()
            .find(|entry| entry["id"] == id)
            .ok_or(format!("cargo metadata does not describe {id}"))
    };
    let mut found = BTreeMap::new();
    let mut open = vec![text(&metadata["resolve"]["root"])];
    while let Some(id) = open.pop() {
        if found.contains_key(&id) {
            continue;
        }
        let package = find(&metadata["packages"], &id)?;
        let node = find(&metadata["resolve"]["nodes"], &id)?;
        let name = text(&package["name"]);
        let dir = PathBuf::from(text(&package["manifest_path"]))
            .parent()
            .map(Path::to_path_buf)
            .ok_or(format!("{name}: no manifest path"))?;
        let target = |kinds: &[&str]| {
            (list(&package["targets"]).into_iter()).find(|target| {
                (list(&target["kind"]).iter()).any(|one| kinds.iter().any(|kind| one == kind))
            })
        };
        // A procedural macro and what it needs run in the compiler only.
        if target(&["proc-macro"]).is_some() {
            continue;
        }
        let root = target(&["lib", "rlib"])
            .and_then(|target| {
                let path = PathBuf::from(text(&target["src_path"]));
                Some(path.strip_prefix(&dir).ok()?.to_str()?.to_string())
            })
            .ok_or(format!("{name}: no library target"))?;
        let needs: Vec<String> = list(&node["deps"])
            .iter()
            .filter(|dep| {
                list(&dep["dep_kinds"])
                    .iter()
                    .any(|kind| kind["kind"].is_null())
            })
            .map(|dep| text(&dep["pkg"]))
            .collect();
        open.extend(needs.iter().cloned());
        let features = list(&node["features"]).iter().map(text).collect();
        let package = Package {
            name,
            library: found.is_empty(),
            dir,
            root,
            features,
            needs,
        };
        found.insert(id, package);
    }
    Ok(found)
}

/// The interfaces that `packages` use. Fails when one of them may not be used.
fn export(packages: &BTreeMap<String, Package>) -> Result<Export, String> {
    let mut with_std = BTreeSet::new();
    for (id, package) in packages {
        if loads_std(package)? {
            with_std.insert(id);
        }
    }
    // A package also has the methods that `std` adds when one that it needs
    // loads `std`.
    loop {
        let more: Vec<&String> = packages
            .iter()
            .filter(|(id, _)| !with_std.contains(id))
            .filter(|(_, package)| package.needs.iter().any(|need| with_std.contains(need)))
            .map(|(id, _)| id)
            .collect();
        if more.is_empty() {
            break;
        }
        with_std.extend(more);
    }
    let mut export = Export::default();
    for (id, package) in packages {
        let std = with_std.contains(id);
        // Two versions of a package share a line.
        *export.packages.entry(package.name.clone()).or_default() |= std;
        for interface in if std { used(package)? } else { BTreeSet::new() } {
            let users = export.interfaces.entry(interface).or_default();
            users.insert(package.name.clone());
        }
    }
    let library = packages.values().find(|package| package.library);
    refuse(&export, library.map(|package| package.name.as_str()))?;
    Ok(export)
}

/// Whether `package` itself loads `std`: it is not `#![no_std]`, or a file
/// below the directory of its root has an `extern crate std` that its
/// features do not rule out.
fn loads_std(package: &Package) -> Result<bool, String> {
    let root = package.dir.join(&package.root);
    let file = parse(&root)?;
    if !file
        .attrs
        .iter()
        .any(|attr| no_std(attr, &package.features))
    {
        return Ok(true);
    }
    let sources = root.parent().unwrap_or(&package.dir);
    for entry in walkdir::WalkDir::new(sources) {
        let entry = entry.map_err(|error| format!("{}: {error}", package.name))?;
        if entry.path().extension().is_none_or(|end| end != "rs") {
            continue;
        }
        let text = read(entry.path())?;
        if !text.contains("crate std") {
            continue;
        }
        let mut finder = ExternStd {
            features: &package.features,
            found: false,
        };
        finder.visit_file(&parse(entry.path())?);
        if finder.found {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The interfaces of `std` that the files of `package` use: those that the
/// modules declared as non-test code reach from its root.
fn used(package: &Package) -> Result<BTreeSet<String>, String> {
    let found = RefCell::new(BTreeSet::new());
    let record = |path: &str| {
        found.borrow_mut().insert(path.to_string());
        true
    };
    let mut seen = BTreeSet::new();
    let mut open = vec![package.root.clone()];
    while let Some(path) = open.pop() {
        if !seen.insert(path.clone()) {
            continue;
        }
        let shown = format!("{}: {path}", package.name);
        let text = read(&package.dir.join(&path))?;
        let scanned = scan::scan(&path, &text, &record)
            .map_err(|finding| format!("{shown}:{}: {}", finding.line, finding.message))?;
        for module in scanned.modules {
            let files = [format!("{module}.rs"), format!("{module}/mod.rs")];
            let file = files
                .into_iter()
                .find(|file| package.dir.join(file).is_file());
            open.push(file.ok_or(format!("{shown}: no file holds the module {module}"))?);
        }
        let mut names = Names {
            dependency: !package.library,
            ..Names::default()
        };
        names.visit_file(&syn::parse_file(&text).map_err(|error| format!("{shown}: {error}"))?);
        if let Some(what) = names.unread {
            return Err(format!(
                "{shown}: {what} may bring in a file that is not read"
            ));
        }
        found.borrow_mut().append(&mut names.found);
    }
    Ok(found.into_inner())
}

/// Whether the condition `meta` of a `cfg` holds outside tests with the
/// features `features`, or `None` when it depends on something else.
fn holds(meta: &Meta, features: &BTreeSet<String>) -> Option<bool> {
    match meta {
        Meta::Path(path) => path.is_ident("test").then_some(false),
        Meta::NameValue(pair) if pair.path.is_ident("feature") => match &pair.value {
            syn::Expr::Lit(literal) => match &literal.lit {
                syn::Lit::Str(name) => Some(features.contains(&name.value())),
                _ => None,
            },
            _ => None,
        },
        Meta::NameValue(_) => None,
        Meta::List(list) => {
            let members = list
                .parse_args_with(Punctuated::<Meta, syn::Token![,]>::parse_terminated)
                .ok()?;
            let values: Vec<Option<bool>> = members
                .iter()
                .map(|member| holds(member, features))
                .collect();
            let decided = |value: bool| values.contains(&Some(value));
            let all = values.iter().all(Option::is_some);
            if list.path.is_ident("all") {
                (decided(false) || all).then(|| !decided(false))
            } else if list.path.is_ident("any") {
                (decided(true) || all).then(|| decided(true))
            } else if list.path.is_ident("not") {
                values.first().copied().flatten().map(|value| !value)
            } else {
                None
            }
        }
    }
}

/// Whether the crate attribute `attr` is `no_std`, by itself or in a
/// `cfg_attr` whose condition holds.
fn no_std(attr: &Attribute, features: &BTreeSet<String>) -> bool {
    if attr.path().is_ident("no_std") {
        return true;
    }
    attr.path().is_ident("cfg_attr")
        && attr
            .parse_args_with(Punctuated::<Meta, syn::Token![,]>::parse_terminated)
            .is_ok_and(|members| {
                members.first().and_then(|when| holds(when, features)) == Some(true)
                    && members
                        .iter()
                        .skip(1)
                        .any(|member| member.path().is_ident("no_std"))
            })
}

/// Finds an `extern crate std` that `features` do not rule out.
struct ExternStd<'a> {
    features: &'a BTreeSet<String>,
    found: bool,
}

impl<'ast> Visit<'ast> for ExternStd<'_> {
    fn visit_item(&mut self, item: &'ast Item) {
        let ruled_out = item_attrs(item).iter().any(|attr| {
            attr.path().is_ident("cfg")
                && (attr.parse_args::<Meta>())
                    .is_ok_and(|when| holds(&when, self.features) == Some(false))
        });
        if ruled_out || is_test_code(item_attrs(item)) {
            return;
        }
        if let Item::ExternCrate(krate) = item {
            self.found |= plain(&krate.ident) == "std";
        }
        visit::visit_item(self, item);
    }

    /// An `extern crate std` among the tokens of a macro counts as compiled.
    fn visit_macro(&mut self, mac: &'ast syn::Macro) {
        fn walk(tokens: TokenStream) -> bool {
            let tokens: Vec<TokenTree> = tokens.into_iter().collect();
            tokens
                .windows(2)
                .any(|pair| is(&pair[0], "crate") && is(&pair[1], "std"))
                || tokens.into_iter().any(|token| match token {
                    TokenTree::Group(group) => walk(group.stream()),
                    _ => false,
                })
        }
        self.found |= walk(mac.tokens.clone());
    }
}

/// Whether `token` is the identifier `name`.
fn is(token: &TokenTree, name: &str) -> bool {
    matches!(token, TokenTree::Ident(word) if plain(word) == name)
}

/// Collects from non-test code the macros that only `std` has and, in a
/// dependency, the floating-point methods and the denied names.
#[derive(Default)]
struct Names {
    dependency: bool,
    found: BTreeSet<String>,
    /// What in a dependency may bring in a file that is not read.
    unread: Option<&'static str>,
}

impl Names {
    fn mac(&mut self, name: &str) {
        let detects = name.starts_with("is_") && name.ends_with("_feature_detected");
        if MACROS.contains(&name) || detects {
            self.found.insert(format!("std::{name}!"));
        }
        if name == "include" {
            self.unread("`include!`");
        }
    }

    fn method(&mut self, name: &str) {
        if self.dependency && (METHODS.contains(&name) || scan::LIBM.contains(&name)) {
            self.found.insert(format!("f64::{name}"));
        }
    }

    fn name(&mut self, name: &str) {
        if self.dependency && named(name) {
            self.found.insert(name.to_string());
        }
    }

    fn unread(&mut self, what: &'static str) {
        if self.dependency {
            self.unread.get_or_insert(what);
        }
    }

    /// Reads the tokens of a macro: `name!`, `.name`, `::name`,
    /// `$crate::std`, `#[path = ...]`, `mod name;` and `mod $name;`.
    fn tokens(&mut self, tokens: TokenStream) {
        let tokens: Vec<TokenTree> = tokens.into_iter().collect();
        let punct = |at: Option<usize>, c: char| {
            at.and_then(|at| tokens.get(at))
                .is_some_and(|token| matches!(token, TokenTree::Punct(p) if p.as_char() == c))
        };
        let word = |at: Option<usize>, name: &str| {
            at.and_then(|at| tokens.get(at))
                .is_some_and(|token| is(token, name))
        };
        for (at, token) in tokens.iter().enumerate() {
            let name = match token {
                TokenTree::Group(group) => {
                    if scan::is_attribute(&tokens, at) && sets_path(group.stream()) {
                        self.unread("a `#[path]` attribute");
                    }
                    self.tokens(group.stream());
                    continue;
                }
                TokenTree::Ident(name) => plain(name),
                _ => continue,
            };
            let before = at.checked_sub(1);
            self.name(&name);
            if punct(Some(at + 1), '!') {
                self.mac(&name);
            } else if punct(before, '.') || punct(before, ':') {
                self.method(&name);
            }
            let declares =
                word(before, "mod") || punct(before, '$') && word(at.checked_sub(2), "mod");
            if declares && punct(Some(at + 1), ';') {
                // The guard step allows it in the library, where a file that
                // is not read could print.
                (self.unread).get_or_insert("a module declared in a macro");
            }
            let module = at.checked_sub(3).and_then(|at| tokens.get(at));
            let module = ["crate", "self", "super"]
                .iter()
                .any(|name| module.is_some_and(|token| is(token, name)));
            if name == "std" && module && punct(before, ':') {
                // The names that follow, up to a group, a glob or an end.
                let mut path = name;
                let mut next = at + 1;
                while punct(Some(next), ':')
                    && punct(Some(next + 1), ':')
                    && let Some(TokenTree::Ident(name)) = tokens.get(next + 2)
                {
                    path = format!("{path}::{}", plain(name));
                    next += 3;
                }
                self.found.insert(path);
            }
        }
    }
}

/// The path of `std` that `names` reach as a member of a module of their own
/// package, which an `extern crate std` makes it: `crate::std::fs` is
/// `std::fs`.
fn through_module(names: &[String]) -> Option<String> {
    let inner = (names.iter())
        .position(|name| !["crate", "self", "super"].contains(&name.as_str()))
        .filter(|at| *at > 0)?;
    (names[inner] == "std").then(|| names[inner..].join("::"))
}

/// Whether the tokens of an attribute set `path`, also in a `cfg_attr`. The
/// `path` of another attribute is its own.
fn sets_path(tokens: TokenStream) -> bool {
    let tokens: Vec<TokenTree> = tokens.into_iter().collect();
    tokens.iter().enumerate().any(|(at, token)| match token {
        TokenTree::Group(group) => {
            let conditional = at > 0 && is(&tokens[at - 1], "cfg_attr");
            conditional && sets_path(group.stream())
        }
        _ => {
            let next = tokens.get(at + 1);
            is(token, "path")
                && matches!(next, Some(TokenTree::Punct(next)) if next.as_char() == '=')
        }
    })
}

impl<'ast> Visit<'ast> for Names {
    fn visit_item(&mut self, item: &'ast Item) {
        if is_test_code(item_attrs(item)) {
            return;
        }
        match item {
            // Another package then reaches `std` through this one.
            Item::ExternCrate(krate)
                if plain(&krate.ident) == "std"
                    && !matches!(krate.vis, syn::Visibility::Inherited) =>
            {
                self.found.insert("std".to_string());
            }
            Item::Use(item) => {
                let mut paths = Vec::new();
                scan::use_paths(&mut Vec::new(), &item.tree, &mut paths);
                let paths = paths.iter().filter_map(|(path, _)| through_module(path));
                self.found.extend(paths);
            }
            Item::Verbatim(tokens) => self.tokens(tokens.clone()),
            _ => {}
        }
        visit::visit_item(self, item);
    }

    fn visit_ident(&mut self, ident: &'ast proc_macro2::Ident) {
        self.name(&plain(ident));
    }

    fn visit_attribute(&mut self, attr: &'ast Attribute) {
        let moves = match &attr.meta {
            Meta::List(list) => attr.path().is_ident("cfg_attr") && sets_path(list.tokens.clone()),
            _ => attr.path().is_ident("path"),
        };
        if moves {
            self.unread("a `#[path]` attribute");
        }
        visit::visit_attribute(self, attr);
    }

    /// `<f64>::log2` has the type outside its path.
    fn visit_expr_path(&mut self, expr: &'ast syn::ExprPath) {
        if expr.qself.is_some()
            && let Some(last) = expr.path.segments.last()
        {
            self.method(&plain(&last.ident));
        }
        visit::visit_expr_path(self, expr);
    }

    fn visit_impl_item(&mut self, item: &'ast ImplItem) {
        if !is_test_code(impl_item_attrs(item)) {
            visit::visit_impl_item(self, item);
        }
    }

    fn visit_trait_item(&mut self, item: &'ast TraitItem) {
        if !is_test_code(trait_item_attrs(item)) {
            visit::visit_trait_item(self, item);
        }
    }

    fn visit_stmt(&mut self, stmt: &'ast Stmt) {
        let attrs: &[Attribute] = match stmt {
            Stmt::Local(local) => &local.attrs,
            Stmt::Macro(mac) => &mac.attrs,
            _ => &[],
        };
        if !is_test_code(attrs) {
            visit::visit_stmt(self, stmt);
        }
    }

    fn visit_expr_method_call(&mut self, call: &'ast syn::ExprMethodCall) {
        self.method(&plain(&call.method));
        visit::visit_expr_method_call(self, call);
    }

    fn visit_path(&mut self, path: &'ast syn::Path) {
        let names: Vec<String> = (path.segments.iter())
            .map(|segment| plain(&segment.ident))
            .collect();
        if let [_, .., last] = names.as_slice() {
            self.method(last);
        }
        self.found.extend(through_module(&names));
        visit::visit_path(self, path);
    }

    fn visit_macro(&mut self, mac: &'ast syn::Macro) {
        if let Some(last) = mac.path.segments.last() {
            self.mac(&plain(&last.ident));
        }
        self.tokens(mac.tokens.clone());
        visit::visit_macro(self, mac);
    }
}

fn read(path: &Path) -> Result<String, String> {
    fs::read_to_string(path).map_err(|error| format!("cannot read {}: {error}", path.display()))
}

fn parse(path: &Path) -> Result<syn::File, String> {
    syn::parse_file(&read(path)?)
        .map_err(|error| format!("cannot parse {}: {error}", path.display()))
}

/// The entries of the allow list `text`.
fn entries(text: &str) -> Vec<String> {
    text.lines()
        .map(str::trim)
        .filter(|line| !line.is_empty() && !line.starts_with('#'))
        .map(str::to_string)
        .collect()
}

/// The text of [`LIST`] for `export` and the allow list `allowed`.
fn render(export: &Export, allowed: &[String]) -> String {
    let mut listed: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    let mut unlisted: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    for (interface, users) in &export.interfaces {
        let entry = (allowed.iter())
            .find(|entry| guard::std_allows(std::slice::from_ref(*entry), interface));
        let users = users.iter().map(String::as_str);
        match entry {
            Some(entry) => listed.entry(entry).or_default().extend(users),
            None => unlisted.entry(interface).or_default().extend(users),
        }
    }
    let mut text = HEAD.to_string();
    text.push('\n');
    for (name, std) in &export.packages {
        let word = if *std { "std" } else { "core" };
        text.push_str(&format!("package {name} {word}\n"));
    }
    for (word, lines) in [("listed", listed), ("unlisted", unlisted)] {
        for (interface, users) in lines {
            let users: Vec<&str> = users.into_iter().collect();
            text.push_str(&format!("{word} {interface} {}\n", users.join(" ")));
        }
    }
    text
}

/// The lines that only `old` has, after `- `, and those that only `new` has,
/// after `+ `.
fn difference(old: &str, new: &str) -> String {
    let [before, after] = [old, new].map(|text| text.lines().collect::<BTreeSet<_>>());
    let gone = before.difference(&after).map(|line| format!("- {line}"));
    let added = after.difference(&before).map(|line| format!("+ {line}"));
    gone.chain(added).collect::<Vec<_>>().join("\n")
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::*;
    use crate::repo;
    use crate::scratch::Scratch;

    fn set(items: &[&str]) -> BTreeSet<String> {
        items.iter().map(|item| item.to_string()).collect()
    }

    /// The package `name` with the files `files`, which needs `needs`.
    fn package(at: &Scratch, name: &str, files: &[(&str, &str)], needs: &[&str]) -> Package {
        let dir = at.0.join(name);
        for (path, text) in files {
            let path = dir.join(path);
            fs::create_dir_all(path.parent().expect("a parent")).expect("a directory");
            fs::write(path, text).expect("a file");
        }
        Package {
            name: name.to_string(),
            library: false,
            dir,
            root: "src/lib.rs".to_string(),
            features: BTreeSet::new(),
            needs: needs.iter().map(|need| need.to_string()).collect(),
        }
    }

    fn exported(packages: &[Package]) -> Export {
        let by_id = packages.iter().map(|one| (one.name.clone(), one.clone()));
        export(&by_id.collect()).expect("the export")
    }

    #[test]
    fn the_list_is_the_export() {
        run(&repo::root(), false).expect("the list is the export");
    }

    /// The library writes no output by itself, and neither it nor a
    /// dependency uses threads, hash containers, the wall clock,
    /// thread-local state or `catch_unwind`.
    #[test]
    fn output_and_denied_interfaces_fail() {
        for interface in [
            "std::io::Write",
            "std::io",
            "std::env::args_os",
            "std::process::exit",
            "std::fs::read",
            "std::net::TcpStream",
            "std::os::unix",
            "std::thread::spawn",
            "std::println!",
            "std::eprint!",
            "std::thread_local!",
            "std::collections::HashMap",
            "std::collections::HashSet::new",
            "std::collections::hash_map::RandomState",
            "std::time::SystemTime",
            "std::panic::catch_unwind",
            "std::collections::hash_map::DefaultHasher",
            "std::time::UNIX_EPOCH",
            "std",
            "HashMap",
        ] {
            assert!(denied(interface), "{interface}");
        }
        for path in guard::DENIED_STD {
            assert!(denied(path), "{path}");
            // In a dependency, the last name is denied by itself too, but for
            // `thread`, which other items are called.
            let last = path.rsplit("::").next().expect("a name");
            assert_eq!(named(last), last != "thread", "{path}");
        }
        for interface in [
            "std::fmt::Write",
            "std::collections::BTreeMap",
            "std::time::Instant",
            "std::error::Error",
            "std::panic",
            "std::is_x86_feature_detected!",
            "f64::sqrt",
        ] {
            assert!(!denied(interface), "{interface}");
        }
    }

    /// The export of a package that uses what no code outside the program
    /// may use fails, whichever way the package names it.
    #[test]
    fn a_denied_interface_fails_the_export() {
        let at = Scratch::new("interfaces-denied");
        for (case, text, named) in [
            ("print", "fn f() { println!(); }", "std::println!"),
            ("output", "use std::io::stdout;", "std::io::stdout"),
            (
                "glob",
                "use std::collections::*;\ntype M = HashMap<u8, u8>;",
                "HashMap",
            ),
            (
                "module",
                "use std::panic;\nfn f() { let _ = panic::catch_unwind(|| 1); }",
                "catch_unwind",
            ),
            (
                "time",
                "use std::{collections, time};\nfn f() { time::SystemTime::now(); }",
                "SystemTime",
            ),
            (
                "epoch",
                "use std::time;\nfn f() { time::UNIX_EPOCH; }",
                "UNIX_EPOCH",
            ),
            (
                "entry",
                "use std::collections::hash_map::Entry;",
                "hash_map",
            ),
            (
                "renamed",
                "use std as s;\nfn f() { s::thread::yield_now(); }",
                "`std`",
            ),
            ("all", "use std::*;", "`std`"),
            ("extern", "extern crate std as s;", "`std`"),
            ("public", "pub extern crate std;", "`std`"),
            (
                "in-macro",
                "macro_rules! m { () => { $crate::std::thread::yield_now() } }",
                "`std::thread::yield_now`",
            ),
            (
                "crate-use",
                "extern crate std;\nuse crate::std::fs;",
                "`std::fs`",
            ),
            (
                "super-use",
                "mod a { use super::{super::std::fs, b}; }",
                "`std::fs`",
            ),
            (
                "self-path",
                "fn f() { self::std::thread::yield_now(); }",
                "`std::thread::yield_now`",
            ),
        ] {
            let one = package(&at, case, &[("src/lib.rs", text)], &[]);
            let by_id = BTreeMap::from([(case.to_string(), one)]);
            let problem = export(&by_id).expect_err(case);
            assert!(problem.contains(named), "{case}: {problem}");
            assert!(
                problem.contains(&format!("is in {case}")),
                "{case}: {problem}"
            );
        }
    }

    /// The guard step sees none of these in the library: no path that starts
    /// with `std` names the first two, and it allows the third.
    #[test]
    fn what_the_guard_step_does_not_see_fails_in_the_library() {
        let at = Scratch::new("interfaces-library");
        let detects = "fn f() -> bool { is_x86_feature_detected!(\"fma\") }";
        for (case, text, library, fails) in [
            ("macro", detects, true, true),
            ("dependency", detects, false, false),
            ("module", "m! { mod a; }", true, true),
            (
                "member",
                "extern crate std;\nuse crate::std::fs;",
                true,
                true,
            ),
        ] {
            let mut one = package(&at, case, &[("src/lib.rs", text)], &[]);
            one.library = library;
            let by_id = BTreeMap::from([(case.to_string(), one)]);
            assert_eq!(export(&by_id).is_err(), fails, "{case}");
        }
    }

    /// A file that the command may not find is an error and no gap.
    #[test]
    fn a_dependency_whose_files_may_not_all_be_read_fails() {
        let at = Scratch::new("interfaces-unread");
        for (case, text, what) in [
            ("include", "include!(\"a.rs\");", "`include!`"),
            ("path", "#[path = \"a.rs\"]\nmod b;", "`#[path]`"),
            (
                "cfg-path",
                "#[cfg_attr(unix, path = \"a.rs\")]\nmod a;",
                "`#[path]`",
            ),
            (
                "macro-path",
                "m! { #[path = \"a.rs\"] mod b {} }",
                "`#[path]`",
            ),
            (
                "macro",
                "m! { if #[cfg(unix)] { mod a; } }",
                "declared in a macro",
            ),
            (
                "macro-name",
                "macro_rules! mods { ($($m:ident)*) => { $(mod $m;)* } }\nmods! { a }",
                "declared in a macro",
            ),
        ] {
            let files = [("src/lib.rs", text), ("src/a.rs", "use std::fs;\n")];
            let mut one = package(&at, case, &files, &[]);
            let problem = used(&one).expect_err(case);
            assert!(problem.contains(what), "{case}: {problem}");
            // The guard step rejects all but a module of a macro in the library.
            one.library = true;
            let fails = used(&one).is_err_and(|problem| problem.contains(what));
            assert_eq!(fails, what == "declared in a macro", "{case}");
        }
        // `path` can stand for something else, a path can have no name, and
        // `std` can be reached through a module by a path that says what for.
        let other = "extern crate std;\nuse ::*;\nuse crate::std::fmt;\n\
                     fn f(path: u8) { assert!(path == 1); m!(path = 2); }\n\
                     #[cfg_attr(feature = \"path\", other(path = a::b))]\nfn g() {}\n";
        let other = package(&at, "other", &[("src/lib.rs", other)], &[]);
        assert_eq!(used(&other), Ok(set(&["std::fmt"])));
        let test = "#[cfg(test)]\nmod t { include!(\"a.rs\"); }\n";
        let test = package(&at, "test", &[("src/lib.rs", test)], &[]);
        assert_eq!(used(&test), Ok(BTreeSet::new()));
    }

    #[test]
    fn conditions_hold_by_the_features_and_never_in_tests() {
        for (when, expected) in [
            ("test", Some(false)),
            ("feature = \"std\"", Some(true)),
            ("feature = \"other\"", Some(false)),
            ("unix", None),
            ("target_os = \"linux\"", None),
            ("not(feature = \"std\")", Some(false)),
            ("not(unix)", None),
            ("all(unix, test)", Some(false)),
            ("all(unix, feature = \"std\")", None),
            ("all(feature = \"std\", not(test))", Some(true)),
            ("any(unix, feature = \"std\")", Some(true)),
            ("any(unix, test)", None),
            ("any(test, feature = \"other\")", Some(false)),
        ] {
            let meta: Meta = syn::parse_str(when).expect("a condition");
            assert_eq!(holds(&meta, &set(&["std"])), expected, "{when}");
        }
    }

    #[test]
    fn a_feature_that_loads_std_reaches_the_packages_that_need_it() {
        let at = Scratch::new("interfaces-features");
        let root = "#![no_std]\n#[cfg(feature = \"std\")]\nextern crate std;\n\
                    pub fn size(x: f64) -> f64 { x.log2() }\n";
        let above = "#![no_std]\npub fn start(x: f64) -> f64 { f64::cbrt(x) }\n";
        let mut low = package(&at, "low", &[("src/lib.rs", root)], &[]);
        let high = package(&at, "high", &[("src/lib.rs", above)], &["low"]);
        let off = exported(&[low.clone(), high.clone()]);
        assert_eq!(
            off.packages.into_values().collect::<Vec<_>>(),
            [false, false]
        );
        assert_eq!(off.interfaces, BTreeMap::new());
        low.features = set(&["std"]);
        let on = exported(&[low, high]);
        assert_eq!(on.packages.into_values().collect::<Vec<_>>(), [true, true]);
        let expected = [("f64::cbrt", "high"), ("f64::log2", "low")];
        let expected = expected.map(|(name, user)| (name.to_string(), set(&[user])));
        assert_eq!(on.interfaces, BTreeMap::from(expected));
    }

    #[test]
    fn extern_crate_std_counts_wherever_it_can_be_compiled() {
        let at = Scratch::new("interfaces-extern");
        for (case, text, expected) in [
            ("none", "#![no_std]\n", false),
            ("no-attribute", "pub fn f() {}\n", true),
            ("off", "#![cfg_attr(feature = \"x\", no_std)]\n", true),
            ("on", "#![cfg_attr(not(feature = \"x\"), no_std)]\n", false),
            ("unknown", "#![cfg_attr(unix, no_std)]\n", true),
            (
                "target",
                "#![no_std]\n#[cfg(unix)]\nextern crate std;\n",
                true,
            ),
            (
                "test",
                "#![no_std]\n#[cfg(test)]\nextern crate std;\n",
                false,
            ),
            (
                "in-test",
                "#![no_std]\n#[cfg(test)]\nmod t { extern crate std; }\n",
                false,
            ),
            ("in-macro", "#![no_std]\nm! { extern crate std; }\n", true),
            ("renamed", "#![no_std]\nextern crate std as s;\n", true),
        ] {
            let one = package(&at, case, &[("src/lib.rs", text)], &[]);
            assert_eq!(loads_std(&one), Ok(expected), "{case}");
        }
        let files = [
            ("src/lib.rs", "#![no_std]\nmod a;\n"),
            ("src/a.rs", "extern crate std;\n"),
        ];
        assert_eq!(loads_std(&package(&at, "module", &files, &[])), Ok(true));
    }

    #[test]
    fn a_package_with_std_is_read_through_its_modules() {
        let at = Scratch::new("interfaces-modules");
        let root = "use std::{fmt, io::Write};\nmod a;\n#[cfg(test)]\nmod t;\n\
                    macro_rules! m { ($T:ty) => { println!(); 2f64.exp() + <$T>::tan(1.0) } }\n\
                    #[cfg(test)]\nfn g() { dbg!(1f64.sin()); }\n\
                    struct S;\nimpl S { #[cfg(test)] fn h() { eprint!(\"\"); } }\n\
                    fn d(x: f64) -> f64 { is_x86_feature_detected!(\"fma\"); <f64>::log2(x) }\n";
        let files = [
            ("src/lib.rs", root),
            (
                "src/a.rs",
                "mod b;\nfn f(x: f32) -> f32 { x.abs_sub(1.0) }\n",
            ),
            ("src/a/b.rs", "std::thread_local! { static X: u8 = 0; }\n"),
            ("src/t.rs", "use std::fs;\n"),
            ("src/unused.rs", "use std::net;\n"),
        ];
        let mut one = package(&at, "one", &files, &[]);
        let methods = ["f64::abs_sub", "f64::exp", "f64::log2", "f64::tan"];
        let library = [
            "std::fmt",
            "std::io::Write",
            "std::is_x86_feature_detected!",
            "std::println!",
            "std::thread_local",
            "std::thread_local!",
        ];
        let mut expected = set(&library);
        expected.extend(set(&methods));
        expected.insert("thread_local".to_string());
        assert_eq!(used(&one), Ok(expected));
        // Clippy judges the methods of the library by their types, and the
        // guard step the names.
        one.library = true;
        assert_eq!(used(&one), Ok(set(&library)));
        // A name that only the tests of a dependency use, as a function that
        // `num-rational` has, does not count.
        let text = "#[cfg(test)]\nfn hash() { let _ = std::collections::hash_map::RandomState::new(); }\n\
                    #[cfg(test)]\nmod test { use std::collections::HashSet; }\n";
        let tests = package(&at, "tests", &[("src/lib.rs", text)], &[]);
        assert_eq!(used(&tests), Ok(BTreeSet::new()));
        let gone = package(&at, "gone", &[("src/lib.rs", "mod a;\n")], &[]);
        assert!(used(&gone).expect_err("no file").contains("module src/a"));
    }

    #[test]
    fn only_the_dependencies_outside_tests_and_build_scripts_are_read() {
        let one = |name: &str, kind: &str| {
            json!({"id": name, "name": name, "manifest_path": format!("/p/{name}/Cargo.toml"),
            "targets": [
                {"kind": ["custom-build"], "src_path": format!("/p/{name}/build.rs")},
                {"kind": [kind], "src_path": format!("/p/{name}/src/lib.rs")},
            ]})
        };
        let dep = |name: &str, kinds: Json| json!({"pkg": name, "dep_kinds": kinds});
        let node =
            |name: &str, deps: Json| json!({"id": name, "deps": deps, "features": ["default"]});
        let normal = json!([{"kind": null, "target": "cfg(unix)"}, {"kind": "dev"}]);
        let metadata = json!({
            "packages": [
                one("k", "lib"), one("a", "rlib"), one("b", "lib"), one("c", "lib"),
                one("m", "proc-macro"), one("n", "lib"),
            ],
            "resolve": {"root": "k", "nodes": [
                node("k", json!([
                    dep("a", normal.clone()), dep("c", json!([{"kind": "dev"}])), dep("m", normal.clone()),
                ])),
                node("m", json!([dep("n", normal)])),
                node("n", json!([])),
                node("a", json!([dep("b", json!([{"kind": "build"}]))])),
                node("b", json!([])),
                node("c", json!([])),
            ]},
        });
        let found = packages(&metadata).expect("the packages");
        let shown: Vec<(&str, bool)> = (found.values())
            .map(|one| (one.name.as_str(), one.library))
            .collect();
        assert_eq!(shown, [("a", false), ("k", true)]);
        assert_eq!(found["a"].root, "src/lib.rs");
        assert_eq!(found["a"].features, set(&["default"]));
    }

    #[test]
    fn the_list_groups_by_the_entries_of_the_allow_list() {
        let users = |interface: &str, users: &[&str]| (interface.to_string(), set(users));
        let export = Export {
            packages: BTreeMap::from([("a".to_string(), false), ("k".to_string(), true)]),
            interfaces: BTreeMap::from([
                users("std::fmt", &["k"]),
                users("std::fmt::Write", &["b"]),
                users("std::fs::read", &["b", "k"]),
            ]),
        };
        let text = render(&export, &entries("# The list.\n\nstd::fmt\nstd::io\n"));
        let (head, lines) = text.split_once("\n\n").expect("a head");
        assert!(head.lines().all(|line| line.starts_with('#')));
        assert_eq!(
            lines,
            "package a core\npackage k std\nlisted std::fmt b k\nunlisted std::fs::read b k\n"
        );
        let changed = text.replace("package a core", "package a std");
        assert_eq!(
            difference(&text, &changed),
            "- package a core\n+ package a std"
        );
    }
}
