//! The source scan of the guard step: what the non-test code of one Rust
//! source file of the kalyx package uses.
//!
//! # Non-test code
//!
//! The file is parsed with `syn`, so comments, documentation comments and
//! string literals are never read as code. Test code is skipped: an item,
//! module, associated item, `let` statement or macro statement whose
//! attributes include `#[test]`, or a `#[cfg(...)]` whose predicate implies
//! `test` (`test`, an `all(...)` with such a member, or an `any(...)` whose
//! members all imply it). A `#[cfg(test)]` on an expression, a field, a
//! variant or a match arm does not exempt it. A module declared as
//! `#[cfg(test)] mod name;` is reported in [`Scanned::test_modules`] and one
//! declared as non-test code in [`Scanned::modules`], so that the caller
//! skips the file of a module that only test code declares, unless it is the
//! root of a crate.
//!
//! The bodies of macro invocations and definitions, the arguments of
//! attributes and syntax that `syn` keeps as raw tokens are scanned token by
//! token with the same rules.
//!
//! # Rules
//!
//! Non-test code must not contain:
//!
//! - a path below `std::thread`, or an identifier named in [`NAMES`]
//!   (`HashMap`, `HashSet`, `RandomState`, `SystemTime`, `thread_local`,
//!   `catch_unwind`, `include`), or a `static mut` item;
//! - what could compile the program `src/main.rs`, or a file that is not
//!   scanned, as a part of the library: a `#[path]` attribute, also inside a
//!   non-test `cfg_attr` or a macro, a macro metavariable `$` in an
//!   attribute, a file module named `main`, or a macro that names a file
//!   module by a metavariable. `include!` is among the names above for the
//!   same reason;
//! - a method call `.name(` or a path `f32::name` or `f64::name` (also
//!   `<f64>::name`), where `name` is one of the transcendental functions in
//!   [`LIBM`], or `.abs_sub(` / `f32|f64|Float|FloatCore|Real::abs_sub`.
//!   The scan sees names, not types: calls resolving to inherent `f64` methods
//!   through a type alias or generic bound are caught by Clippy's
//!   `disallowed-methods` in `clippy.toml`, while trait-path forms
//!   (`Float::*`, `FloatCore::*`, `Real::*`, `MulAdd::*`, `::mul_add`) are
//!   caught here;
//! - outside `src/main.rs`, `src/command.rs` and `src/command/`, a path
//!   `Context::name` or `<Context as Trait>::name` with any `name`, a struct
//!   expression `Context { .. }`, an import that renames `Context` or a type
//!   alias of it. A value built as `Self` inside the impl blocks of the type,
//!   through an inferred `Default::default()` or through a conversion such
//!   as `From` is not seen;
//! - outside [`FLOAT_ARITHMETIC_ALLOWLIST`] (`src/binary64/primitive.rs`), an
//!   `allow` or `expect` attribute (directly, inside a non-test `cfg_attr`, or
//!   inside a macro) suppressing `clippy::float_arithmetic` or
//!   `float_arithmetic`; anywhere in non-test code, an `allow` or `expect` of
//!   a broad lint group (`clippy::restriction`, `clippy::style`, `clippy::all`,
//!   `warnings`), macro metavariable `$` indirection inside `allow(...)` or
//!   `expect(...)`, or forbidden lint tokens in macro streams outside
//!   `deny`/`warn`/`forbid`;
//! - in the frozen 0.1-0.2 exact-path modules ([`EXACT_PATH_MODULES`] and
//!   [`EXACT_PATH_ROOTS`]), any reference to the `binary64` module or
//!   `Binary64` type (`use` import, qualified path, type reference, macro
//!   token, `#[path = "..."]`, `include!`, or module declaration other than a
//!   plain non-inline `mod binary64;` without `#[path]` in `src/lib.rs`); and
//!   inside `src/binary64.rs` / `src/binary64/`, any inherent `impl` on a type
//!   from outside `binary64`;
//! - outside a direct top-level `fn fma` item of `src/binary64/primitive.rs`,
//!   a call `.mul_add(`, any path ending in `::mul_add` (including
//!   `f32::mul_add`, `f64::mul_add`, `Float::mul_add`, `MulAdd::mul_add`,
//!   `<T as Float>::mul_add`), or an `allow` or `expect` of
//!   `clippy::disallowed_methods`; anywhere inside or nested under that
//!   `fn fma`, any of the other disallowed `f64` methods in
//!   [`DISALLOWED_F64_METHODS`] (as method calls or `<AnyType>::name` paths);
//! - anywhere in non-test code, a path `f64::name`, `Float::name`,
//!   `FloatCore::name`, or `Real::name` (including `<(f64)>::name` and
//!   `<T as Float>::name`) where `name` is in [`DISALLOWED_F64_METHODS`];
//! - a path that starts with `std`, or `f64::sqrt` / `f64::mul_add`, that the
//!   std allow list does not permit. A `use` tree is expanded first, so
//!   `use std::{io, fmt};` names the paths `std::io` and `std::fmt`, and a
//!   glob `use std::fmt::*;` names `std::fmt`. `extern crate std as name;`
//!   names the path `std`;
//! - outside [`DIGEST_WRAPPER_MODULE`] (`src/digest.rs`), any non-test
//!   reference, import, path, macro token, or `extern crate` naming the
//!   `sha2` crate.

use std::collections::BTreeSet;

use proc_macro2::{Delimiter, LexError, Span, TokenStream, TokenTree};
use syn::punctuated::Punctuated;
use syn::visit::{self, Visit};
use syn::{
    Attribute, Expr, ForeignItem, ImplItem, Item, Meta, Pat, Path, StaticMutability, Stmt,
    TraitItem, Type, TypeParamBound, UseTree,
};

use crate::guard;

/// The identifiers that non-test code must not use, with how a finding
/// shows them.
pub const NAMES: [(&str, &str); 7] = [
    ("HashMap", "HashMap"),
    ("HashSet", "HashSet"),
    ("RandomState", "RandomState"),
    ("SystemTime", "SystemTime"),
    ("thread_local", "thread_local!"),
    ("catch_unwind", "catch_unwind"),
    ("include", "include!"),
];

/// The transcendental functions of the platform math library, as methods
/// of `f32` and `f64`.
pub const LIBM: [&str; 25] = [
    "sin", "cos", "tan", "sin_cos", "asin", "acos", "atan", "atan2", "sinh", "cosh", "tanh",
    "asinh", "acosh", "atanh", "exp", "exp2", "exp_m1", "ln", "log", "log2", "log10", "ln_1p",
    "powf", "cbrt", "hypot",
];

/// The type that only the command entry and the program may construct.
/// Every associated function or constant reached through its name counts
/// as constructing it.
pub const CONTEXT: &str = "Context";

/// The sole non-test modules permitted to suppress `clippy::float_arithmetic`.
pub const FLOAT_ARITHMETIC_ALLOWLIST: [&str; 1] = ["src/binary64/primitive.rs"];

/// The primitive module whose top-level `fma` function is the sole non-test
/// caller permitted to call `f64::mul_add` and allow `clippy::disallowed_methods`.
pub const PRIMITIVE_FMA_MODULE: &str = "src/binary64/primitive.rs";

/// The sole function in [`PRIMITIVE_FMA_MODULE`] permitted to call `f64::mul_add`.
pub const PRIMITIVE_FMA_FN: &str = "fma";

/// The `f64` methods disallowed across the reproducible path (in addition to
/// [`LIBM`] and `mul_add`, which is allowed only in `primitive.rs::fma`).
pub const DISALLOWED_F64_METHODS: [&str; 14] = [
    "powi",
    "floor",
    "ceil",
    "round",
    "round_ties_even",
    "trunc",
    "fract",
    "rem_euclid",
    "div_euclid",
    "min",
    "max",
    "minimum",
    "maximum",
    "clamp",
];

/// The isolated machine floating-point module name.
pub const BINARY64_MODULE: &str = "binary64";

/// The isolated machine floating-point scalar type name.
pub const BINARY64_TYPE: &str = "Binary64";

/// The sole non-test module permitted to reference the `sha2` crate.
pub const DIGEST_WRAPPER_MODULE: &str = "src/digest.rs";

/// The external SHA-256 digest crate isolated behind [`DIGEST_WRAPPER_MODULE`].
pub const SHA2_CRATE: &str = "sha2";

/// The frozen 0.1-0.2 exact-path module roots under `src/`. Each entry
/// `<name>` matches `src/<name>.rs` and every file under `src/<name>/`.
pub const EXACT_PATH_MODULES: [&str; 17] = [
    "algebra",
    "assumptions",
    "coefficient",
    "command",
    "context",
    "elimination",
    "error",
    "functions",
    "multivariate",
    "number",
    "polynomial",
    "real_roots",
    "real_sets",
    "registry",
    "shared",
    "syntax",
    "term",
];

/// The frozen 0.1-0.2 baseline crate and binary root files.
pub const EXACT_PATH_ROOTS: [&str; 2] = ["src/lib.rs", "src/main.rs"];

/// A finding: the line and what was found there.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Finding {
    pub line: usize,
    pub message: String,
}

/// What the scan of one file found.
#[derive(Debug, Default)]
pub struct Scanned {
    pub findings: Vec<Finding>,
    /// The modules declared as test code with `mod name;`, as
    /// repository-relative paths without the extension: the module `p` is
    /// the file `p.rs` or `p/mod.rs`, and its submodules are below `p/`.
    pub test_modules: Vec<String>,
    /// The modules declared as non-test code with `mod name;`, in the same
    /// form.
    pub modules: Vec<String>,
}

/// Whether `path` may construct [`CONTEXT`]: the program and the command
/// entry.
pub fn may_construct_context(path: &str) -> bool {
    path == "src/main.rs" || path == "src/command.rs" || path.starts_with("src/command/")
}

/// Whether `path` may suppress `clippy::float_arithmetic` in non-test code.
pub fn may_allow_float_arithmetic(path: &str) -> bool {
    FLOAT_ARITHMETIC_ALLOWLIST.contains(&path)
}

/// Whether `path` belongs to the frozen 0.1-0.2 exact-path baseline, which
/// must remain isolated from `binary64`.
pub fn is_exact_path_module(path: &str) -> bool {
    EXACT_PATH_ROOTS.contains(&path)
        || EXACT_PATH_MODULES.iter().any(|module| {
            path.strip_prefix("src/")
                .and_then(|rest| rest.strip_prefix(module))
                .is_some_and(|tail| tail == ".rs" || tail.starts_with('/'))
        })
}

/// Whether `path` lies inside the `binary64` module tree (`src/binary64.rs` or
/// `src/binary64/...`).
pub fn is_binary64_path(path: &str) -> bool {
    path == "src/binary64.rs" || path.starts_with("src/binary64/")
}

/// Whether `path` may reference [`SHA2_CRATE`] in non-test code.
pub fn may_use_sha2(path: &str) -> bool {
    path == DIGEST_WRAPPER_MODULE
}

/// Scans the source file at the repository-relative `path` with content
/// `text`. `std_allowed` tells whether the std allow list permits a path
/// such as `std::io::stdin`. Fails when the file cannot be parsed.
pub fn scan(
    path: &str,
    text: &str,
    std_allowed: &dyn Fn(&str) -> bool,
) -> Result<Scanned, Finding> {
    let file = syn::parse_file(text).map_err(|error| Finding {
        line: line(error.span()),
        message: format!("cannot parse: {error}"),
    })?;
    let mut scanner = Scanner {
        std_allowed,
        context_allowed: may_construct_context(path),
        float_arithmetic_allowed: may_allow_float_arithmetic(path),
        isolate_binary64: is_exact_path_module(path),
        is_binary64_path: is_binary64_path(path),
        sha2_allowed: may_use_sha2(path),
        is_primitive_module: path == PRIMITIVE_FMA_MODULE,
        is_crate_root: path == "src/lib.rs",
        is_program: path == guard::PROGRAM,
        in_primitive_fma: false,
        under_primitive_fma: false,
        external_imports: BTreeSet::new(),
        module_dir: module_dir(path),
        inline: Vec::new(),
        moved: 0,
        scanned: Scanned::default(),
    };
    scanner.visit_file(&file);
    let mut scanned = scanner.scanned;
    scanned.findings.sort();
    scanned.findings.dedup();
    Ok(scanned)
}

/// Every place in the source `text`, test code included, that could compile a
/// source file from outside the directory of its crate: `include!`, a
/// `#[path]` attribute, also inside `cfg_attr` or a macro, and a macro
/// metavariable in an attribute, which could stand for one. Each finding only
/// names what is there. Fails when the file is not a sequence of tokens.
pub fn outside_sources(text: &str) -> Result<Vec<Finding>, Finding> {
    fn walk(tokens: &TokenStream, found: &mut Vec<Finding>) {
        let tokens: Vec<TokenTree> = tokens.clone().into_iter().collect();
        for (at, token) in tokens.iter().enumerate() {
            match token {
                TokenTree::Group(group) => {
                    if is_attribute(&tokens, at) {
                        moving_attribute(&group.stream(), found);
                    }
                    walk(&group.stream(), found);
                }
                TokenTree::Ident(word) if plain(word) == "include" => found.push(Finding {
                    line: line(word.span()),
                    message: "`include!`".to_string(),
                }),
                _ => {}
            }
        }
    }
    let tokens: TokenStream = text.parse().map_err(|error: LexError| Finding {
        line: line(error.span()),
        message: format!("cannot parse: {error}"),
    })?;
    let mut found = Vec::new();
    walk(&tokens, &mut found);
    found.sort();
    found.dedup();
    Ok(found)
}

/// Whether the token at `at` is the bracketed part of an attribute, `#[...]`
/// or `#![...]`.
pub fn is_attribute(tokens: &[TokenTree], at: usize) -> bool {
    let punct = |at: Option<usize>, c: char| {
        at.is_some_and(
            |at| matches!(tokens.get(at), Some(TokenTree::Punct(punct)) if punct.as_char() == c),
        )
    };
    matches!(&tokens[at], TokenTree::Group(group) if group.delimiter() == Delimiter::Bracket)
        && (punct(at.checked_sub(1), '#')
            || punct(at.checked_sub(1), '!') && punct(at.checked_sub(2), '#'))
}

/// Adds what in `tokens`, a part of an attribute, moves a module to another
/// source file: `path = ...`, or a macro metavariable, which can stand for
/// it.
fn moving_attribute(tokens: &TokenStream, found: &mut Vec<Finding>) {
    let tokens: Vec<TokenTree> = tokens.clone().into_iter().collect();
    for (at, token) in tokens.iter().enumerate() {
        match token {
            TokenTree::Group(group) => moving_attribute(&group.stream(), found),
            TokenTree::Ident(word)
                if plain(word) == "path"
                    && matches!(tokens.get(at + 1), Some(TokenTree::Punct(p)) if p.as_char() == '=') =>
            {
                found.push(Finding {
                    line: line(word.span()),
                    message: "`#[path]`".to_string(),
                });
            }
            TokenTree::Punct(punct) if punct.as_char() == '$' => found.push(Finding {
                line: line(punct.span()),
                message: "a macro metavariable in an attribute".to_string(),
            }),
            _ => {}
        }
    }
}

/// The directory that holds the files of the modules that `path` declares:
/// the directory of a crate root or `mod.rs` file, and otherwise the path
/// without its `.rs` extension.
fn module_dir(path: &str) -> String {
    let (dir, file) = path.rsplit_once('/').unwrap_or(("", path));
    if matches!(file, "lib.rs" | "main.rs" | "mod.rs") || dir == "src/bin" || path == "build.rs" {
        dir.to_string()
    } else {
        path.strip_suffix(".rs").unwrap_or(path).to_string()
    }
}

/// The line, counted from 1, where `span` starts.
fn line(span: Span) -> usize {
    span.start().line
}

/// An identifier as written, without the `r#` of a raw identifier.
pub fn plain(ident: &proc_macro2::Ident) -> String {
    let text = ident.to_string();
    match text.strip_prefix("r#") {
        Some(rest) => rest.to_string(),
        None => text,
    }
}

/// Whether `attrs` mark test code: `#[test]`, or a `#[cfg(...)]` whose
/// predicate implies `test`.
pub fn is_test_code(attrs: &[Attribute]) -> bool {
    attrs.iter().any(|attr| {
        let path = attr.path();
        if path.is_ident("test") {
            return true;
        }
        path.is_ident("cfg")
            && attr
                .parse_args::<Meta>()
                .is_ok_and(|meta| implies_test(&meta))
    })
}

/// Whether the configuration predicate `meta` can hold only in a test
/// build.
fn implies_test(meta: &Meta) -> bool {
    match meta {
        Meta::Path(path) => path.is_ident("test"),
        Meta::List(list) => {
            let Ok(members) =
                list.parse_args_with(Punctuated::<Meta, syn::Token![,]>::parse_terminated)
            else {
                return false;
            };
            if list.path.is_ident("all") {
                members.iter().any(implies_test)
            } else if list.path.is_ident("any") {
                !members.is_empty() && members.iter().all(implies_test)
            } else {
                false
            }
        }
        Meta::NameValue(_) => false,
    }
}

pub fn item_attrs(item: &Item) -> &[Attribute] {
    match item {
        Item::Const(item) => &item.attrs,
        Item::Enum(item) => &item.attrs,
        Item::ExternCrate(item) => &item.attrs,
        Item::Fn(item) => &item.attrs,
        Item::ForeignMod(item) => &item.attrs,
        Item::Impl(item) => &item.attrs,
        Item::Macro(item) => &item.attrs,
        Item::Mod(item) => &item.attrs,
        Item::Static(item) => &item.attrs,
        Item::Struct(item) => &item.attrs,
        Item::Trait(item) => &item.attrs,
        Item::TraitAlias(item) => &item.attrs,
        Item::Type(item) => &item.attrs,
        Item::Union(item) => &item.attrs,
        Item::Use(item) => &item.attrs,
        _ => &[],
    }
}

pub fn impl_item_attrs(item: &ImplItem) -> &[Attribute] {
    match item {
        ImplItem::Const(item) => &item.attrs,
        ImplItem::Fn(item) => &item.attrs,
        ImplItem::Type(item) => &item.attrs,
        ImplItem::Macro(item) => &item.attrs,
        _ => &[],
    }
}

pub fn trait_item_attrs(item: &TraitItem) -> &[Attribute] {
    match item {
        TraitItem::Const(item) => &item.attrs,
        TraitItem::Fn(item) => &item.attrs,
        TraitItem::Type(item) => &item.attrs,
        TraitItem::Macro(item) => &item.attrs,
        _ => &[],
    }
}

fn foreign_item_attrs(item: &ForeignItem) -> &[Attribute] {
    match item {
        ForeignItem::Fn(item) => &item.attrs,
        ForeignItem::Static(item) => &item.attrs,
        ForeignItem::Type(item) => &item.attrs,
        ForeignItem::Macro(item) => &item.attrs,
        _ => &[],
    }
}

/// Whether `attrs` hold a `#[path = ...]` attribute, which moves a module
/// file away from its usual place.
fn has_path_attr(attrs: &[Attribute]) -> bool {
    attrs.iter().any(|attr| attr.path().is_ident("path"))
}

/// The segments of `path`, without a leading `::`, and the line where it
/// starts.
fn segments(path: &Path) -> (Vec<String>, usize) {
    let names = path
        .segments
        .iter()
        .map(|segment| plain(&segment.ident))
        .collect();
    let at = path
        .segments
        .first()
        .map_or(0, |segment| line(segment.ident.span()));
    (names, at)
}

/// The paths that a `use` tree names, each with the line of its last
/// segment. A glob names the path of its parent module.
pub fn use_paths(prefix: &mut Vec<String>, tree: &UseTree, out: &mut Vec<(Vec<String>, usize)>) {
    match tree {
        UseTree::Path(path) => {
            prefix.push(plain(&path.ident));
            use_paths(prefix, &path.tree, out);
            prefix.pop();
        }
        UseTree::Name(name) => {
            let mut full = prefix.clone();
            if name.ident != "self" {
                full.push(plain(&name.ident));
            }
            out.push((full, line(name.ident.span())));
        }
        UseTree::Rename(rename) => {
            let mut full = prefix.clone();
            if rename.ident != "self" {
                full.push(plain(&rename.ident));
            }
            out.push((full, line(rename.ident.span())));
        }
        UseTree::Glob(glob) => out.push((prefix.clone(), line(glob.star_token.span))),
        UseTree::Group(group) => {
            for tree in &group.items {
                use_paths(prefix, tree, out);
            }
        }
    }
}

/// Unwraps any surrounding parentheses or invisible macro groups on a type.
fn unwrap_type_wrappers(mut ty: &Type) -> &Type {
    loop {
        match ty {
            Type::Paren(inner) => ty = &inner.elem,
            Type::Group(inner) => ty = &inner.elem,
            _ => return ty,
        }
    }
}

/// Whether the type `ty` is a path to a type named [`CONTEXT`].
fn aliases_context(ty: &Type) -> bool {
    match unwrap_type_wrappers(ty) {
        Type::Path(ty) => ty
            .path
            .segments
            .last()
            .is_some_and(|segment| segment.ident == CONTEXT),
        _ => false,
    }
}

/// Whether a filesystem path string in `#[path = "..."]` contains a component
/// referencing `binary64` or `binary64.rs`.
fn path_mentions_binary64(value: &str) -> bool {
    value
        .split(['/', '\\'])
        .any(|component| component == BINARY64_MODULE || component == "binary64.rs")
}

/// Collects local names imported from `crate::<non-binary64>::...` inside a
/// `use` tree, so inherent `impl` blocks in `src/binary64*` cannot attach
/// methods to exact-path types via an imported alias.
fn collect_external_imports(prefix: &mut Vec<String>, tree: &UseTree, out: &mut BTreeSet<String>) {
    let external_crate_prefix = |path: &[String]| {
        path.first().is_some_and(|s| s == "crate")
            && path.get(1).is_some_and(|s| s != BINARY64_MODULE)
    };
    match tree {
        UseTree::Path(path) => {
            prefix.push(plain(&path.ident));
            collect_external_imports(prefix, &path.tree, out);
            prefix.pop();
        }
        UseTree::Name(name) => {
            let mut full = prefix.clone();
            if name.ident != "self" {
                full.push(plain(&name.ident));
            }
            if external_crate_prefix(&full)
                && let Some(local) = full.last()
            {
                out.insert(local.clone());
            }
        }
        UseTree::Rename(rename) => {
            let mut full = prefix.clone();
            if rename.ident != "self" {
                full.push(plain(&rename.ident));
            }
            if external_crate_prefix(&full) && rename.rename != "_" {
                out.insert(plain(&rename.rename));
            }
        }
        UseTree::Group(group) => {
            for item in &group.items {
                collect_external_imports(prefix, item, out);
            }
        }
        UseTree::Glob(_) => {}
    }
}

fn collect_file_external_imports(items: &[Item], out: &mut BTreeSet<String>) {
    for item in items {
        if is_test_code(item_attrs(item)) {
            continue;
        }
        match item {
            Item::Use(item_use) => collect_external_imports(&mut Vec::new(), &item_use.tree, out),
            Item::Mod(module) => {
                if let Some((_, inner)) = &module.content {
                    collect_file_external_imports(inner, out);
                }
            }
            _ => {}
        }
    }
}

struct Scanner<'a> {
    std_allowed: &'a dyn Fn(&str) -> bool,
    context_allowed: bool,
    float_arithmetic_allowed: bool,
    isolate_binary64: bool,
    is_binary64_path: bool,
    sha2_allowed: bool,
    is_primitive_module: bool,
    is_crate_root: bool,
    /// Whether the file is the program, which has a std list of its own.
    is_program: bool,
    /// True only directly inside top-level `fn fma` of `src/binary64/primitive.rs`
    /// (reset inside nested `fn`/`impl`/`trait`/`mod`). Gates `mul_add` and
    /// `allow(clippy::disallowed_methods)`.
    in_primitive_fma: bool,
    /// True anywhere inside or nested under top-level `fn fma` of
    /// `src/binary64/primitive.rs` (never reset by nested items). Enforces
    /// `DISALLOWED_F64_METHODS` and `LIBM` under the `fma` allow scope.
    under_primitive_fma: bool,
    /// Local type names imported from outside `crate::binary64` when scanning
    /// files inside `src/binary64*`.
    external_imports: BTreeSet<String>,
    /// The directory of the modules that the file declares at its top
    /// level.
    module_dir: String,
    /// The inline modules around the current item.
    inline: Vec<String>,
    /// How many of the inline modules around the current item have a
    /// `#[path]` attribute; test module files are not resolved below one.
    moved: usize,
    scanned: Scanned,
}

impl Scanner<'_> {
    fn find(&mut self, line: usize, message: String) {
        self.scanned.findings.push(Finding { line, message });
    }

    /// The rule for the arguments `tokens` of an attribute.
    fn check_moving_attribute(&mut self, tokens: &TokenStream) {
        let mut found = Vec::new();
        moving_attribute(tokens, &mut found);
        for Finding { line, message } in found {
            self.find(line, format!("{message} is not allowed in non-test code"));
        }
    }

    /// The rule for a module `name` declared with `mod name;`.
    fn check_file_module(&mut self, name: &str, at: usize) {
        if name == "main" {
            self.find(
                at,
                format!(
                    "a file module named `main` is not allowed: {} is the program",
                    guard::PROGRAM
                ),
            );
        }
    }

    fn check_name(&mut self, name: &str, at: usize) {
        if let Some((_, shown)) = NAMES.iter().find(|(denied, _)| *denied == name) {
            self.find(at, format!("`{shown}` is not allowed in non-test code"));
        }
    }

    /// The rules for a path that starts at the crate root of `std` or
    /// elsewhere; only `std` paths are checked.
    fn check_std(&mut self, segments: &[String], at: usize) {
        if segments.first().is_none_or(|first| first != "std") {
            return;
        }
        let full = segments.join("::");
        if segments.get(1).is_some_and(|second| second == "thread") {
            self.find(
                at,
                format!("`std::thread` is not allowed in non-test code (`{full}`)"),
            );
        }
        if !(self.std_allowed)(&full) {
            let lists = if self.is_program {
                format!("{} or {}", guard::STD_PATHS, guard::BIN_STD_PATHS)
            } else {
                guard::STD_PATHS.to_string()
            };
            self.find(at, format!("std path `{full}` is not in {lists}"));
        }
    }

    /// The rules for a pair of adjacent path segments.
    fn check_pair(&mut self, first: &str, second: &str, at: usize) {
        if matches!(first, "f32" | "f64") && LIBM.contains(&second) {
            self.find(
                at,
                format!(
                    "`{first}::{second}` is a transcendental function of the platform math library"
                ),
            );
        }
        if matches!(first, "f32" | "f64" | "Float" | "FloatCore" | "Real") && second == "abs_sub" {
            self.find(
                at,
                format!("`{first}::abs_sub` calls `fdim` from the platform math library"),
            );
        }
        if second == "mul_add" {
            if first != "f64" || !self.in_primitive_fma {
                self.find(
                    at,
                    format!(
                        "`{first}::mul_add` is allowed only inside `fn {PRIMITIVE_FMA_FN}` of `{PRIMITIVE_FMA_MODULE}`"
                    ),
                );
            }
            if first == "f64" && !(self.std_allowed)("f64::mul_add") {
                self.find(
                    at,
                    format!("std path `f64::mul_add` is not in {}", guard::STD_PATHS),
                );
            }
        }
        if first == "f64" && second == "sqrt" && !(self.std_allowed)("f64::sqrt") {
            self.find(
                at,
                format!("std path `f64::sqrt` is not in {}", guard::STD_PATHS),
            );
        }
        if matches!(first, "f64" | "Float" | "FloatCore" | "Real")
            && DISALLOWED_F64_METHODS.contains(&second)
        {
            self.find(
                at,
                format!(
                    "`{first}::{second}` is disallowed on the reproducible floating-point path"
                ),
            );
        } else if self.under_primitive_fma && DISALLOWED_F64_METHODS.contains(&second) {
            self.find(
                at,
                format!(
                    "`{first}::{second}` is disallowed inside `fn {PRIMITIVE_FMA_FN}` of `{PRIMITIVE_FMA_MODULE}`"
                ),
            );
        }
        if first == CONTEXT {
            self.context(at);
        }
    }

    fn check_binary64_path(&mut self, segments: &[String], at: usize, from_use: bool) {
        if !self.isolate_binary64 {
            return;
        }
        let has_type = segments.iter().any(|segment| segment == BINARY64_TYPE);
        let has_module = (from_use || segments.len() >= 2)
            && segments.iter().any(|segment| segment == BINARY64_MODULE);
        if has_type || has_module {
            self.find(
                at,
                "`binary64` may not be referenced from exact-path modules".into(),
            );
        }
    }

    fn check_sha2_path(&mut self, segments: &[String], at: usize, from_use_or_extern: bool) {
        if self.sha2_allowed {
            return;
        }
        if segments.first().is_some_and(|first| first == SHA2_CRATE)
            && (from_use_or_extern || segments.len() >= 2)
        {
            self.find(
                at,
                format!("`{SHA2_CRATE}` may be referenced only in `{DIGEST_WRAPPER_MODULE}`"),
            );
        }
    }

    fn scan_include_literals(&mut self, tokens: &TokenStream) {
        for token in tokens.clone() {
            match token {
                TokenTree::Group(group) => self.scan_include_literals(&group.stream()),
                TokenTree::Literal(lit) => {
                    if let Ok(syn::Lit::Str(s)) = syn::parse_str::<syn::Lit>(&lit.to_string())
                        && s.value().contains(BINARY64_MODULE)
                    {
                        self.find(
                            line(lit.span()),
                            "`include!` may not reference `binary64` from exact-path modules"
                                .into(),
                        );
                    }
                }
                _ => {}
            }
        }
    }

    fn check_suppressed_lint(&mut self, lint: &str, at: usize) {
        match lint {
            "clippy::float_arithmetic" | "float_arithmetic" => {
                if !self.float_arithmetic_allowed {
                    self.find(
                        at,
                        format!(
                            "`clippy::float_arithmetic` may be allowed only in `{PRIMITIVE_FMA_MODULE}`"
                        ),
                    );
                }
            }
            "clippy::disallowed_methods" | "disallowed_methods" => {
                if !self.in_primitive_fma {
                    self.find(
                        at,
                        format!(
                            "`clippy::disallowed_methods` may be allowed only on `fn {PRIMITIVE_FMA_FN}` of `{PRIMITIVE_FMA_MODULE}`"
                        ),
                    );
                }
            }
            "clippy::restriction" | "clippy::style" | "clippy::all" | "warnings" => {
                self.find(
                    at,
                    format!("broad lint group `{lint}` may not be allowed in non-test code"),
                );
            }
            _ => {}
        }
    }

    fn check_lint_meta(&mut self, meta: &Meta) {
        let Meta::List(list) = meta else {
            return;
        };
        if list.path.is_ident("allow") || list.path.is_ident("expect") {
            match list.parse_args_with(Punctuated::<Meta, syn::Token![,]>::parse_terminated) {
                Ok(entries) => {
                    for entry in &entries {
                        if let Meta::Path(path) = entry {
                            let (names, at) = segments(path);
                            self.check_suppressed_lint(&names.join("::"), at);
                        }
                    }
                }
                Err(_) => self.scan_lint_group_tokens(&list.tokens),
            }
        } else if list.path.is_ident("cfg_attr")
            && let Ok(entries) =
                list.parse_args_with(Punctuated::<Meta, syn::Token![,]>::parse_terminated)
            && entries.len() >= 2
            && !implies_test(&entries[0])
        {
            for entry in entries.iter().skip(1) {
                self.check_lint_meta(entry);
            }
        }
    }

    /// Scans the token stream inside `allow(...)` or `expect(...)` when seen
    /// inside raw macro tokens or unparsed attribute arguments.
    fn scan_lint_group_tokens(&mut self, tokens: &TokenStream) {
        let tokens: Vec<TokenTree> = tokens.clone().into_iter().collect();
        let punct = |at: usize, c: char| matches!(tokens.get(at), Some(TokenTree::Punct(p)) if p.as_char() == c);
        let ident = |at: usize| match tokens.get(at) {
            Some(TokenTree::Ident(word)) => Some((plain(word), line(word.span()))),
            _ => None,
        };
        let colons = |at: usize| punct(at, ':') && punct(at + 1, ':');
        for (at, token) in tokens.iter().enumerate() {
            match token {
                TokenTree::Punct(p) if p.as_char() == '$' => {
                    self.find(
                        line(p.span()),
                        "macro metavariable `$` is not allowed inside `allow(...)` or `expect(...)` in non-test code"
                            .into(),
                    );
                }
                TokenTree::Group(group) => self.scan_lint_group_tokens(&group.stream()),
                TokenTree::Ident(word) => {
                    let word_text = plain(word);
                    let at_line = line(word.span());
                    if colons(at + 1)
                        && let Some((second, _)) = ident(at + 3)
                    {
                        self.check_suppressed_lint(&format!("{word_text}::{second}"), at_line);
                        continue;
                    }
                    let preceded_by_colons = at >= 2 && colons(at - 2);
                    let followed_by_eq = punct(at + 1, '=');
                    if !preceded_by_colons && !followed_by_eq {
                        self.check_suppressed_lint(&word_text, at_line);
                    }
                }
                _ => {}
            }
        }
    }

    fn context_alias(&mut self, at: usize) {
        if !self.context_allowed {
            self.find(
                at,
                format!(
                    "`{CONTEXT}` is renamed or aliased outside src/main.rs, src/command.rs and src/command/"
                ),
            );
        }
    }

    /// The repository-relative path, without the extension, of the module
    /// `name` declared with `mod name;` in the current inline modules.
    fn module_path(&self, name: &proc_macro2::Ident) -> String {
        let mut path = self.module_dir.clone();
        for segment in self.inline.iter().chain([&plain(name)]) {
            if !path.is_empty() {
                path.push('/');
            }
            path.push_str(segment);
        }
        path
    }

    /// Whether a module file declared here is at its usual place: no
    /// `#[path]` on it or on an inline module around it.
    fn usual_place(&self, attrs: &[Attribute]) -> bool {
        self.moved == 0 && !has_path_attr(attrs)
    }

    fn context(&mut self, at: usize) {
        if !self.context_allowed {
            self.find(
                at,
                format!(
                    "`{CONTEXT}` is constructed outside src/main.rs, src/command.rs and src/command/"
                ),
            );
        }
    }

    fn method(&mut self, name: &str, at: usize) {
        if LIBM.contains(&name) {
            self.find(
                at,
                format!(".{name}( calls a transcendental function of the platform math library"),
            );
        }
        if name == "abs_sub" {
            self.find(
                at,
                ".abs_sub( calls `fdim` from the platform math library".into(),
            );
        }
        if name == "mul_add" {
            if !self.in_primitive_fma {
                self.find(
                    at,
                    format!(
                        ".mul_add( is allowed only inside `fn {PRIMITIVE_FMA_FN}` of `{PRIMITIVE_FMA_MODULE}`"
                    ),
                );
            }
            if !(self.std_allowed)("f64::mul_add") {
                self.find(
                    at,
                    format!("std path `f64::mul_add` is not in {}", guard::STD_PATHS),
                );
            }
        }
        if name == "sqrt" && self.is_primitive_module && !(self.std_allowed)("f64::sqrt") {
            self.find(
                at,
                format!("std path `f64::sqrt` is not in {}", guard::STD_PATHS),
            );
        }
        if self.under_primitive_fma && DISALLOWED_F64_METHODS.contains(&name) {
            self.find(
                at,
                format!(
                    ".{name}( is disallowed inside `fn {PRIMITIVE_FMA_FN}` of `{PRIMITIVE_FMA_MODULE}`"
                ),
            );
        }
    }

    /// Scans raw tokens, such as the body of a macro (`in_macro = true`) or an
    /// attribute argument list (`in_macro = false`).
    fn scan_tokens(&mut self, tokens: &TokenStream, in_macro: bool) {
        self.scan_tokens_inner(tokens, in_macro, false);
    }

    fn scan_tokens_inner(&mut self, tokens: &TokenStream, in_macro: bool, skip_lint_tokens: bool) {
        let tokens: Vec<TokenTree> = tokens.clone().into_iter().collect();
        let punct = |at: usize, c: char| matches!(tokens.get(at), Some(TokenTree::Punct(punct)) if punct.as_char() == c);
        let ident = |at: usize| match tokens.get(at) {
            Some(TokenTree::Ident(ident)) => Some(plain(ident)),
            _ => None,
        };
        let colons = |at: usize| punct(at, ':') && punct(at + 1, ':');
        for (at, token) in tokens.iter().enumerate() {
            match token {
                TokenTree::Group(group) => {
                    let is_enforcing_lint_attr = group.delimiter() == Delimiter::Parenthesis
                        && at > 0
                        && ident(at - 1)
                            .as_deref()
                            .is_some_and(|prev| matches!(prev, "deny" | "warn" | "forbid"));
                    if is_attribute(&tokens, at) {
                        self.check_moving_attribute(&group.stream());
                    }
                    self.scan_tokens_inner(
                        &group.stream(),
                        in_macro,
                        skip_lint_tokens || is_enforcing_lint_attr,
                    );
                }
                TokenTree::Punct(punct_token) if punct_token.as_char() == '.' => {
                    let calls = matches!(
                        tokens.get(at + 2),
                        Some(TokenTree::Group(group)) if group.delimiter() == Delimiter::Parenthesis
                    );
                    if let Some(name) =
                        ident(at + 1).filter(|_| calls && !punct(at.wrapping_sub(1), '.'))
                    {
                        self.method(&name, line(token.span()));
                    }
                }
                TokenTree::Ident(word) => {
                    let name = plain(word);
                    let at_line = line(word.span());
                    self.check_name(&name, at_line);
                    if name == "mod" {
                        if let Some(module) = ident(at + 1).filter(|_| punct(at + 2, ';')) {
                            self.check_file_module(&module, at_line);
                        } else if punct(at + 1, '$') && punct(at + 3, ';') {
                            self.find(
                                at_line,
                                "a file module named by a macro metavariable is not allowed in non-test code"
                                    .into(),
                            );
                        }
                    }
                    if name == "static" && ident(at + 1).as_deref() == Some("mut") {
                        self.find(
                            at_line,
                            "`static mut` is not allowed in non-test code".into(),
                        );
                    }
                    if matches!(name.as_str(), "allow" | "expect")
                        && let Some(TokenTree::Group(group)) = tokens.get(at + 1)
                        && group.delimiter() == Delimiter::Parenthesis
                    {
                        self.scan_lint_group_tokens(&group.stream());
                    }
                    if in_macro && !skip_lint_tokens {
                        if name == "clippy"
                            && colons(at + 1)
                            && let Some(second) = ident(at + 3)
                        {
                            self.check_suppressed_lint(&format!("clippy::{second}"), at_line);
                        } else if matches!(
                            name.as_str(),
                            "float_arithmetic" | "disallowed_methods" | "restriction"
                        ) {
                            let lint = if name == "restriction" {
                                "clippy::restriction"
                            } else {
                                name.as_str()
                            };
                            self.check_suppressed_lint(lint, at_line);
                        }
                    }
                    if self.isolate_binary64 {
                        if name == BINARY64_TYPE {
                            self.find(
                                at_line,
                                "`binary64` may not be referenced from exact-path modules".into(),
                            );
                        } else if name == BINARY64_MODULE {
                            let is_field_colon = punct(at + 1, ':') && !punct(at + 2, ':');
                            let is_field_access = at > 0 && punct(at - 1, '.');
                            if !is_field_colon && !is_field_access {
                                self.find(
                                    at_line,
                                    "`binary64` may not be referenced from exact-path modules"
                                        .into(),
                                );
                            }
                        } else if name == "path"
                            && punct(at + 1, '=')
                            && let Some(TokenTree::Literal(lit)) = tokens.get(at + 2)
                            && let Ok(syn::Lit::Str(s)) =
                                syn::parse_str::<syn::Lit>(&lit.to_string())
                            && path_mentions_binary64(&s.value())
                        {
                            self.find(
                                at_line,
                                "`#[path]` may not reference `binary64` from exact-path modules"
                                    .into(),
                            );
                        } else if name == "include"
                            && punct(at + 1, '!')
                            && let Some(TokenTree::Group(group)) = tokens.get(at + 2)
                        {
                            self.scan_include_literals(&group.stream());
                        }
                    }
                    if !self.sha2_allowed && name == SHA2_CRATE {
                        let is_field_colon = punct(at + 1, ':') && !punct(at + 2, ':');
                        let is_field_access = at > 0 && punct(at - 1, '.');
                        if !is_field_colon && !is_field_access {
                            self.find(
                                at_line,
                                format!(
                                    "`{SHA2_CRATE}` may be referenced only in `{DIGEST_WRAPPER_MODULE}`"
                                ),
                            );
                        }
                    }
                    if colons(at + 1)
                        && let Some(next) = ident(at + 3)
                    {
                        self.check_pair(&name, &next, at_line);
                    }
                    if name == CONTEXT
                        && matches!(
                            tokens.get(at + 1),
                            Some(TokenTree::Group(group)) if group.delimiter() == Delimiter::Brace
                        )
                    {
                        let declares = at.checked_sub(1).and_then(ident).is_some_and(|before| {
                            matches!(
                                before.as_str(),
                                "struct" | "enum" | "union" | "impl" | "for" | "trait" | "mod"
                            )
                        }) || (punct(at.wrapping_sub(1), '>')
                            && punct(at.wrapping_sub(2), '-'));
                        if !declares {
                            self.context(at_line);
                        }
                    }
                    // A path that starts at `std`, with or without a leading
                    // `::`, but not a segment `std` inside another path.
                    let nested = at >= 3 && colons(at - 2) && ident(at - 3).is_some();
                    if name == "std" && !nested {
                        let mut path = vec![name];
                        let mut next = at + 1;
                        while colons(next) {
                            let Some(segment) = ident(next + 2) else {
                                break;
                            };
                            path.push(segment);
                            next += 3;
                        }
                        self.check_std(&path, at_line);
                    }
                }
                _ => {}
            }
        }
    }
}

impl<'ast> Visit<'ast> for Scanner<'_> {
    fn visit_file(&mut self, file: &'ast syn::File) {
        if self.is_binary64_path {
            collect_file_external_imports(&file.items, &mut self.external_imports);
        }
        for attr in &file.attrs {
            self.visit_attribute(attr);
        }
        for item in &file.items {
            if self.is_primitive_module
                && let Item::Fn(func) = item
                && !is_test_code(&func.attrs)
                && plain(&func.sig.ident) == PRIMITIVE_FMA_FN
            {
                self.in_primitive_fma = true;
                self.under_primitive_fma = true;
                visit::visit_item_fn(self, func);
                self.in_primitive_fma = false;
                self.under_primitive_fma = false;
            } else {
                self.visit_item(item);
            }
        }
    }

    fn visit_item(&mut self, item: &'ast Item) {
        if is_test_code(item_attrs(item)) {
            if let Item::Mod(module) = item
                && module.content.is_none()
                && self.usual_place(&module.attrs)
            {
                let path = self.module_path(&module.ident);
                self.scanned.test_modules.push(path);
            }
            return;
        }
        match item {
            Item::Verbatim(tokens) => self.scan_tokens(tokens, true),
            Item::ExternCrate(krate) => {
                let name = plain(&krate.ident);
                if name == "std" && krate.rename.is_some() {
                    self.check_std(&["std".to_string()], line(krate.ident.span()));
                }
                if name == SHA2_CRATE {
                    self.check_sha2_path(&[name], line(krate.ident.span()), true);
                }
                visit::visit_item(self, item);
            }
            _ => visit::visit_item(self, item),
        }
    }

    fn visit_attribute(&mut self, attr: &'ast Attribute) {
        if attr.path().is_ident("cfg_attr")
            && let Meta::List(list) = &attr.meta
            && let Ok(entries) =
                list.parse_args_with(Punctuated::<Meta, syn::Token![,]>::parse_terminated)
            && entries.first().is_some_and(implies_test)
        {
            return;
        }
        if self.isolate_binary64
            && attr.path().is_ident("path")
            && let Meta::NameValue(nv) = &attr.meta
            && let Expr::Lit(lit) = &nv.value
            && let syn::Lit::Str(s) = &lit.lit
            && path_mentions_binary64(&s.value())
        {
            self.find(
                line(s.span()),
                "`#[path]` may not reference `binary64` from exact-path modules".into(),
            );
        }
        match &attr.meta {
            Meta::NameValue(value)
                if value.path.get_ident().map(plain).as_deref() == Some("path") =>
            {
                self.find(
                    line(attr.pound_token.span),
                    "`#[path]` is not allowed in non-test code".into(),
                );
            }
            Meta::List(list) => self.check_moving_attribute(&list.tokens),
            _ => {}
        }
        self.check_lint_meta(&attr.meta);
        visit::visit_attribute(self, attr);
    }

    fn visit_item_fn(&mut self, item: &'ast syn::ItemFn) {
        let prev = self.in_primitive_fma;
        self.in_primitive_fma = false;
        visit::visit_item_fn(self, item);
        self.in_primitive_fma = prev;
    }

    fn visit_item_impl(&mut self, item: &'ast syn::ItemImpl) {
        if self.is_binary64_path
            && item.trait_.is_none()
            && let Type::Path(tp) = unwrap_type_wrappers(&item.self_ty)
        {
            let (names, at) = segments(&tp.path);
            let outside_crate_path = names.first().is_some_and(|s| s == "crate")
                && names.get(1).is_some_and(|s| s != BINARY64_MODULE);
            let exact_module_path = names
                .iter()
                .any(|s| EXACT_PATH_MODULES.contains(&s.as_str()));
            let imported_external =
                names.len() == 1 && self.external_imports.contains(names[0].as_str());
            if outside_crate_path || exact_module_path || imported_external {
                self.find(
                    at,
                    "inherent `impl` inside `src/binary64` may not target a type outside `binary64`"
                        .into(),
                );
            }
        }
        let prev = self.in_primitive_fma;
        self.in_primitive_fma = false;
        visit::visit_item_impl(self, item);
        self.in_primitive_fma = prev;
    }

    fn visit_item_trait(&mut self, item: &'ast syn::ItemTrait) {
        let prev = self.in_primitive_fma;
        self.in_primitive_fma = false;
        visit::visit_item_trait(self, item);
        self.in_primitive_fma = prev;
    }

    fn visit_item_mod(&mut self, module: &'ast syn::ItemMod) {
        if plain(&module.ident) == BINARY64_MODULE && self.isolate_binary64 {
            let allowed_root_decl =
                self.is_crate_root && module.content.is_none() && !has_path_attr(&module.attrs);
            if !allowed_root_decl {
                self.find(
                    line(module.ident.span()),
                    "`binary64` may not be referenced from exact-path modules".into(),
                );
            }
        }
        if module.content.is_none() {
            self.check_file_module(&plain(&module.ident), line(module.ident.span()));
            if self.usual_place(&module.attrs) {
                let path = self.module_path(&module.ident);
                self.scanned.modules.push(path);
            }
            visit::visit_item_mod(self, module);
            return;
        }
        let prev = self.in_primitive_fma;
        self.in_primitive_fma = false;
        let moved = has_path_attr(&module.attrs);
        self.inline.push(plain(&module.ident));
        self.moved += usize::from(moved);
        visit::visit_item_mod(self, module);
        self.moved -= usize::from(moved);
        self.inline.pop();
        self.in_primitive_fma = prev;
    }

    fn visit_impl_item(&mut self, item: &'ast ImplItem) {
        match item {
            _ if is_test_code(impl_item_attrs(item)) => {}
            ImplItem::Verbatim(tokens) => self.scan_tokens(tokens, true),
            _ => visit::visit_impl_item(self, item),
        }
    }

    fn visit_trait_item(&mut self, item: &'ast TraitItem) {
        match item {
            _ if is_test_code(trait_item_attrs(item)) => {}
            TraitItem::Verbatim(tokens) => self.scan_tokens(tokens, true),
            _ => visit::visit_trait_item(self, item),
        }
    }

    fn visit_foreign_item(&mut self, item: &'ast ForeignItem) {
        match item {
            _ if is_test_code(foreign_item_attrs(item)) => {}
            ForeignItem::Verbatim(tokens) => self.scan_tokens(tokens, true),
            _ => visit::visit_foreign_item(self, item),
        }
    }

    fn visit_stmt(&mut self, stmt: &'ast Stmt) {
        match stmt {
            Stmt::Local(local) if is_test_code(&local.attrs) => {}
            Stmt::Macro(mac) if is_test_code(&mac.attrs) => {}
            _ => visit::visit_stmt(self, stmt),
        }
    }

    fn visit_expr(&mut self, expr: &'ast Expr) {
        match expr {
            Expr::Verbatim(tokens) => self.scan_tokens(tokens, true),
            _ => visit::visit_expr(self, expr),
        }
    }

    fn visit_type(&mut self, ty: &'ast Type) {
        match ty {
            Type::Verbatim(tokens) => self.scan_tokens(tokens, true),
            _ => visit::visit_type(self, ty),
        }
    }

    fn visit_pat(&mut self, pat: &'ast Pat) {
        match pat {
            Pat::Verbatim(tokens) => self.scan_tokens(tokens, true),
            _ => visit::visit_pat(self, pat),
        }
    }

    fn visit_type_param_bound(&mut self, bound: &'ast TypeParamBound) {
        match bound {
            TypeParamBound::Verbatim(tokens) => self.scan_tokens(tokens, true),
            _ => visit::visit_type_param_bound(self, bound),
        }
    }

    fn visit_ident(&mut self, ident: &'ast proc_macro2::Ident) {
        self.check_name(&plain(ident), line(ident.span()));
    }

    fn visit_item_static(&mut self, item: &'ast syn::ItemStatic) {
        if let StaticMutability::Mut(token) = &item.mutability {
            self.find(
                line(token.span),
                "`static mut` is not allowed in non-test code".into(),
            );
        }
        visit::visit_item_static(self, item);
    }

    fn visit_foreign_item_static(&mut self, item: &'ast syn::ForeignItemStatic) {
        if let StaticMutability::Mut(token) = &item.mutability {
            self.find(
                line(token.span),
                "`static mut` is not allowed in non-test code".into(),
            );
        }
        visit::visit_foreign_item_static(self, item);
    }

    fn visit_expr_method_call(&mut self, call: &'ast syn::ExprMethodCall) {
        self.method(&plain(&call.method), line(call.method.span()));
        visit::visit_expr_method_call(self, call);
    }

    fn visit_path(&mut self, path: &'ast Path) {
        let (names, at) = segments(path);
        self.check_std(&names, at);
        self.check_binary64_path(&names, at, false);
        self.check_sha2_path(&names, at, path.leading_colon.is_some());
        for (pair, segment) in names.windows(2).zip(path.segments.iter().skip(1)) {
            self.check_pair(&pair[0], &pair[1], line(segment.ident.span()));
        }
        visit::visit_path(self, path);
    }

    fn visit_expr_path(&mut self, expr: &'ast syn::ExprPath) {
        if let (Some(qself), Some(last)) = (&expr.qself, expr.path.segments.last()) {
            let last_name = plain(&last.ident);
            let at = line(last.ident.span());
            if let Type::Path(ty) = unwrap_type_wrappers(qself.ty.as_ref())
                && let Some(own) = ty.path.segments.last()
            {
                self.check_pair(&plain(&own.ident), &last_name, at);
            } else if last_name == "mul_add" && !self.in_primitive_fma {
                self.find(
                    at,
                    format!(
                        "`mul_add` is allowed only inside `fn {PRIMITIVE_FMA_FN}` of `{PRIMITIVE_FMA_MODULE}`"
                    ),
                );
            } else if self.under_primitive_fma
                && DISALLOWED_F64_METHODS.contains(&last_name.as_str())
            {
                self.find(
                    at,
                    format!(
                        "`{last_name}` is disallowed inside `fn {PRIMITIVE_FMA_FN}` of `{PRIMITIVE_FMA_MODULE}`"
                    ),
                );
            }
        }
        visit::visit_expr_path(self, expr);
    }

    fn visit_expr_struct(&mut self, expr: &'ast syn::ExprStruct) {
        if let Some(last) = expr.path.segments.last()
            && last.ident == CONTEXT
        {
            self.context(line(last.ident.span()));
        }
        visit::visit_expr_struct(self, expr);
    }

    fn visit_use_rename(&mut self, rename: &'ast syn::UseRename) {
        if rename.ident == CONTEXT && rename.rename != CONTEXT && rename.rename != "_" {
            self.context_alias(line(rename.rename.span()));
        }
        visit::visit_use_rename(self, rename);
    }

    fn visit_item_type(&mut self, item: &'ast syn::ItemType) {
        if item.ident != CONTEXT && aliases_context(&item.ty) {
            self.context_alias(line(item.ident.span()));
        }
        visit::visit_item_type(self, item);
    }

    fn visit_impl_item_type(&mut self, item: &'ast syn::ImplItemType) {
        if item.ident != CONTEXT && aliases_context(&item.ty) {
            self.context_alias(line(item.ident.span()));
        }
        visit::visit_impl_item_type(self, item);
    }

    fn visit_item_use(&mut self, item: &'ast syn::ItemUse) {
        let mut paths = Vec::new();
        use_paths(&mut Vec::new(), &item.tree, &mut paths);
        for (path, at) in paths {
            self.check_std(&path, at);
            self.check_binary64_path(&path, at, true);
            self.check_sha2_path(&path, at, true);
        }
        visit::visit_item_use(self, item);
    }

    fn visit_macro(&mut self, mac: &'ast syn::Macro) {
        if self.isolate_binary64
            && mac
                .path
                .segments
                .last()
                .is_some_and(|segment| plain(&segment.ident) == "include")
        {
            self.scan_include_literals(&mac.tokens);
        }
        self.scan_tokens(&mac.tokens, true);
        visit::visit_macro(self, mac);
    }

    fn visit_meta_list(&mut self, list: &'ast syn::MetaList) {
        self.scan_tokens(&list.tokens, false);
        visit::visit_meta_list(self, list);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The findings in `text` at `path`, as `line: message`, with every
    /// `std` path permitted.
    fn findings_at(path: &str, text: &str) -> Vec<String> {
        let scanned = scan(path, text, &|_| true).expect("the source parses");
        scanned
            .findings
            .iter()
            .map(|finding| format!("{}: {}", finding.line, finding.message))
            .collect()
    }

    fn findings(text: &str) -> Vec<String> {
        findings_at("src/lib.rs", text)
    }

    /// Asserts that `text` gives exactly one finding, and that it starts
    /// with `expected`.
    fn assert_one(text: &str, expected: &str) {
        let found = findings(text);
        assert_eq!(found.len(), 1, "{text}\n{found:?}");
        assert!(found[0].starts_with(expected), "{text}\n{found:?}");
    }

    macro_rules! rejects {
        ($($test:ident: $source:expr => $expected:expr;)*) => {$(
            #[test]
            fn $test() {
                assert_one($source, $expected);
            }
        )*};
    }

    rejects! {
        rejects_std_thread:
            "pub fn pause() {\n    std::thread::yield_now();\n}\n"
            => "2: `std::thread` is not allowed in non-test code (`std::thread::yield_now`)";
        rejects_hash_map: "pub type Map = HashMap<u8, u8>;\n" => "1: `HashMap` is not allowed";
        rejects_hash_set: "pub type Set = HashSet<u8>;\n" => "1: `HashSet` is not allowed";
        rejects_random_state: "pub type State = RandomState;\n" => "1: `RandomState` is not allowed";
        rejects_system_time: "pub type Time = SystemTime;\n" => "1: `SystemTime` is not allowed";
        rejects_thread_local:
            "thread_local! {\n    static DEPTH: u8 = 0;\n}\n"
            => "1: `thread_local!` is not allowed";
        rejects_catch_unwind:
            "pub fn run() {\n    let _ = std::panic::catch_unwind(|| ());\n}\n"
            => "2: `catch_unwind` is not allowed";
        rejects_include: "include!(\"other.rs\");\n" => "1: `include!` is not allowed";
        rejects_static_mut: "pub static mut COUNT: u8 = 0;\n" => "1: `static mut` is not allowed";
        rejects_constructing_context_outside_the_entry:
            "pub fn run() {\n    let _context = Context::new();\n}\n"
            => "2: `Context` is constructed outside src/main.rs, src/command.rs and src/command/";
    }

    /// Asserts that the method call and both paths of `name` are rejected.
    fn assert_libm(name: &str) {
        let shown = format!(".{name}( calls a transcendental function");
        assert_one(
            &format!("pub fn f(x: f64) -> f64 {{\n    x.{name}(x)\n}}\n"),
            &format!("2: {shown}"),
        );
        for ty in ["f32", "f64"] {
            assert_one(
                &format!("pub fn f(x: {ty}) -> {ty} {{\n    {ty}::{name}(x)\n}}\n"),
                &format!("2: `{ty}::{name}` is a transcendental function"),
            );
        }
    }

    macro_rules! rejects_libm {
        ($($test:ident: $name:literal;)*) => {
            /// The functions that the generated tests cover, in order.
            const COVERED: &[&str] = &[$($name),*];
            $(
                #[test]
                fn $test() {
                    assert_libm($name);
                }
            )*
        };
    }

    rejects_libm! {
        rejects_sin: "sin";
        rejects_cos: "cos";
        rejects_tan: "tan";
        rejects_sin_cos: "sin_cos";
        rejects_asin: "asin";
        rejects_acos: "acos";
        rejects_atan: "atan";
        rejects_atan2: "atan2";
        rejects_sinh: "sinh";
        rejects_cosh: "cosh";
        rejects_tanh: "tanh";
        rejects_asinh: "asinh";
        rejects_acosh: "acosh";
        rejects_atanh: "atanh";
        rejects_exp: "exp";
        rejects_exp2: "exp2";
        rejects_exp_m1: "exp_m1";
        rejects_ln: "ln";
        rejects_log: "log";
        rejects_log2: "log2";
        rejects_log10: "log10";
        rejects_ln_1p: "ln_1p";
        rejects_powf: "powf";
        rejects_cbrt: "cbrt";
        rejects_hypot: "hypot";
    }

    #[test]
    fn the_lists_have_their_frozen_size_and_every_item_has_a_test() {
        // std::thread and static mut, and the names.
        assert_eq!(NAMES.len() + 2, 9);
        assert_eq!(LIBM.len(), 25);
        assert_eq!(COVERED, LIBM);
        let mut unique = LIBM.to_vec();
        unique.sort_unstable();
        unique.dedup();
        assert_eq!(unique.len(), LIBM.len());
    }

    #[test]
    fn rejects_every_form_of_a_std_thread_path() {
        for text in [
            "use std::thread;\n",
            "use std::thread::spawn as start;\n",
            "use std::{fmt, thread::JoinHandle};\n",
            "use ::std::thread::*;\n",
            "pub type Handle = ::std::thread::JoinHandle<()>;\n",
            "pub fn f() {\n    let _ = format!(\"{:?}\", std::thread::current());\n}\n",
        ] {
            let found = findings(text);
            assert_eq!(found.len(), 1, "{text}\n{found:?}");
            assert!(
                found[0].contains("`std::thread` is not allowed"),
                "{found:?}"
            );
        }
    }

    #[test]
    fn rejects_denied_items_in_macros_and_their_definitions() {
        for (text, expected) in [
            (
                "pub fn f() {\n    let _ = vec![HashMap::<u8, u8>::new()];\n}\n",
                "2: `HashMap`",
            ),
            (
                "pub fn f(x: f64) {\n    println!(\"{}\", x.sin());\n}\n",
                "2: .sin(",
            ),
            (
                "pub fn f(x: f64) {\n    let _ = [f64::exp(x)];\n    assert!(f32::ln(1.0) == 0.0);\n}\n",
                "3: `f32::ln`",
            ),
            (
                "macro_rules! state {\n    () => {\n        static mut STATE: u8 = 0;\n    };\n}\n",
                "3: `static mut`",
            ),
            (
                "macro_rules! fresh {\n    () => {\n        Context { depth: 0 }\n    };\n}\n",
                "3: `Context` is constructed",
            ),
            (
                "pub fn f() {\n    let _ = vec![Context::default()];\n}\n",
                "2: `Context` is constructed",
            ),
        ] {
            let found = findings(text);
            assert!(
                found.iter().any(|finding| finding.starts_with(expected)),
                "{text}\n{found:?}"
            );
        }
    }

    #[test]
    fn rejects_every_form_of_constructing_context() {
        for text in [
            "pub fn f() -> Context {\n    Context::new(Limits::default())\n}\n",
            "pub fn f() -> Context {\n    Context::default()\n}\n",
            "pub fn f() -> Context {\n    crate::context::Context::default()\n}\n",
            "pub fn f() -> Context {\n    <Context as Default>::default()\n}\n",
            "pub fn f() -> Context {\n    Context { depth: 0 }\n}\n",
            "pub fn f() -> Option<Context> {\n    None.or_else(|| Some(Context::new()))\n}\n",
            "pub fn f() -> Context {\n    Context::with_limits(Limits::default())\n}\n",
            "pub fn f() -> Context {\n    Context::builder().build()\n}\n",
            "pub fn f(limits: Limits) -> Context {\n    Context::from(limits)\n}\n",
            "pub fn f(limits: Limits) -> Context {\n    <Context as From<Limits>>::from(limits)\n}\n",
            "pub fn f() -> Context {\n    Context::<u8>::new()\n}\n",
        ] {
            for path in [
                "src/lib.rs",
                "src/context.rs",
                "src/commands.rs",
                "src/bin/tool.rs",
            ] {
                let found = findings_at(path, text);
                assert_eq!(found.len(), 1, "{path}\n{text}\n{found:?}");
                assert!(
                    found[0].starts_with("2: `Context` is constructed"),
                    "{found:?}"
                );
            }
            for path in ["src/main.rs", "src/command.rs", "src/command/run.rs"] {
                assert_eq!(findings_at(path, text), Vec::<String>::new(), "{path}");
            }
        }
    }

    #[test]
    fn rejects_renaming_or_aliasing_context() {
        for text in [
            "use crate::context::Context as C;\n",
            "use crate::context::{Context as Ctx, Limits};\n",
            "pub type C = crate::context::Context;\n",
            "pub type C = (Context);\n",
            "impl Request for Query {\n    type Ctx = Context;\n}\n",
        ] {
            let at = if text.starts_with("impl") { 2 } else { 1 };
            for path in ["src/lib.rs", "src/context.rs", "src/bin/tool.rs"] {
                let found = findings_at(path, text);
                assert_eq!(
                    found,
                    [format!(
                        "{at}: `Context` is renamed or aliased outside src/main.rs, src/command.rs and src/command/"
                    )],
                    "{path}\n{text}"
                );
            }
            for path in ["src/main.rs", "src/command.rs", "src/command/run.rs"] {
                assert_eq!(findings_at(path, text), Vec::<String>::new(), "{path}");
            }
        }
        for text in [
            "use crate::context::Context;\n",
            "use crate::context::Context as _;\n",
            "use crate::context::Context as Context;\n",
            "pub type Context = crate::context::Context;\n",
            "pub type Limits = crate::context::Limits;\n",
            "pub type Pair = (Context, Context);\n",
        ] {
            assert_eq!(findings(text), Vec::<String>::new(), "{text}");
        }
    }

    #[test]
    fn denied_items_in_test_code_pass() {
        let text = r#"
pub fn library() {}

#[cfg(test)]
mod tests {
    use std::collections::{HashMap, HashSet};
    use std::thread;

    static mut COUNT: u8 = 0;

    thread_local! {
        static DEPTH: u8 = 0;
    }

    #[test]
    fn everything() {
        let _ = std::panic::catch_unwind(|| 1.0_f64.sin());
        let _ = f64::exp(1.0) + 2.0_f64.powf(0.5);
        let _ = (std::time::SystemTime::now(), std::hash::RandomState::new());
        let _ = Context::new();
        thread::spawn(|| ());
    }
}

#[test]
fn a_test_outside_a_test_module() {
    let _ = HashMap::<u8, u8>::new();
}

#[cfg(all(unix, test))]
fn only_in_unix_tests() -> f64 {
    1.0_f64.cos()
}

#[cfg(any(test, all(test, unix)))]
static mut ONLY_IN_TESTS: u8 = 0;

pub struct Value;

impl Value {
    #[cfg(test)]
    fn sample() -> HashSet<u8> {
        HashSet::new()
    }
}

pub fn statements() {
    #[cfg(test)]
    let _ = SystemTime::now();
    #[cfg(test)]
    println!("{}", 2.0_f64.ln());
}
"#;
        assert_eq!(findings(text), Vec::<String>::new());
    }

    #[test]
    fn code_that_is_not_only_test_code_is_scanned() {
        for text in [
            "#[cfg(not(test))]\npub type Map = HashMap<u8, u8>;\n",
            "#[cfg(any(test, unix))]\npub type Map = HashMap<u8, u8>;\n",
            "#[cfg(feature = \"test\")]\npub type Map = HashMap<u8, u8>;\n",
            "#[cfg_attr(test, derive(Debug))]\npub struct Map(HashMap<u8, u8>);\n",
        ] {
            assert_eq!(findings(text).len(), 1, "{text}");
        }
    }

    #[test]
    fn denied_names_in_comments_and_strings_pass() {
        let text = r##"
//! Never `HashMap`, `std::thread::spawn`, `x.sin()` or `Context::new()`.

// A comment that names HashSet, SystemTime and f64::exp(x).
/* A block comment: thread_local! { static mut X: u8 = 0; } */

/// Documentation that names `catch_unwind`, `RandomState` and `x.powf(y)`.
#[doc = "std::thread::sleep and Context { depth: 0 }"]
pub fn text() -> [&'static str; 3] {
    let _ = format!("{} x.sin() {}", "HashMap", "static mut");
    ["std::thread", r#"f64::cos(x) Context::default()"#, concat!("x.ln(", ")")]
}
"##;
        assert_eq!(findings(text), Vec::<String>::new());
    }

    #[test]
    fn names_that_do_not_match_pass() {
        let text = r#"
pub struct HashMapLike;
pub struct Sine {
    pub sin: f64,
}
pub struct MyContext;

pub fn names(x: f64, value: &Sine, context: &Context) -> f64 {
    let _ = (HashMapLike, MyContext::new(), context.limits());
    let _ = (x.sqrt(), f64::sqrt(x), x.sine(), sin(x), value.sin, x.exp_fast());
    let _ = (f64::consts::E, crate::exp::run(), self::cos::run());
    let _ = std_thread::run();
    value.sin
}
"#;
        assert_eq!(findings(text), Vec::<String>::new());
    }

    /// The findings in `text` with the std allow list `entries`.
    fn std_findings(text: &str, entries: &[&str]) -> Vec<String> {
        let entries: Vec<String> = entries.iter().map(|entry| entry.to_string()).collect();
        let allowed = |path: &str| crate::guard::std_allows(&entries, path);
        scan("src/lib.rs", text, &allowed)
            .expect("the source parses")
            .findings
            .iter()
            .map(|finding| format!("{}: {}", finding.line, finding.message))
            .collect()
    }

    #[test]
    fn rejects_a_std_path_outside_the_allow_list() {
        assert_eq!(
            std_findings("use std::fs::read;\n", &["std::fmt", "std::io::stdin"]),
            ["1: std path `std::fs::read` is not in guard/std-paths.txt"]
        );
    }

    #[test]
    fn checks_std_paths_in_every_position() {
        let list = [
            "std::fmt",
            "std::io::stdin",
            "std::io::Write",
            "std::process::ExitCode",
        ];
        let allowed = r#"
use std::fmt::{self, Display};
use std::fmt::*;
use std::io::Write as _;
use std::process::ExitCode;

pub fn f(out: &mut dyn std::io::Write) -> std::process::ExitCode {
    let _ = std::io::stdin();
    let _ = std::io::Write::flush(out);
    let _ = format!("{}", std::fmt::Error);
    ExitCode::SUCCESS
}
"#;
        assert_eq!(std_findings(allowed, &list), Vec::<String>::new());
        for (text, path) in [
            ("use std::io;\n", "std::io"),
            ("use std::{fmt, io::Read};\n", "std::io::Read"),
            ("use std::io::*;\n", "std::io"),
            ("use std::*;\n", "std"),
            ("use std as standard;\n", "std"),
            ("extern crate std as standard;\n", "std"),
            (
                "pub fn f() {\n    let _ = ::std::fs::read(\"x\");\n}\n",
                "std::fs::read",
            ),
            ("pub type R = std::io::WriteFmt;\n", "std::io::WriteFmt"),
            ("pub fn f() {\n    std::println!();\n}\n", "std::println"),
            (
                "pub fn f() {\n    let _ = vec![std::process::id()];\n}\n",
                "std::process::id",
            ),
            (
                "#[derive(std::hash::Hash)]\npub struct S;\n",
                "std::hash::Hash",
            ),
        ] {
            let found = std_findings(text, &list);
            assert!(
                found.iter().any(|finding| finding
                    .ends_with(&format!("std path `{path}` is not in guard/std-paths.txt"))),
                "{text}\n{found:?}"
            );
        }
    }

    #[test]
    fn reports_test_module_files() {
        let scanned = |path: &str, text: &str| scan(path, text, &|_| true).unwrap().test_modules;
        let text = "#[cfg(test)]\nmod tests;\nmod inner {\n    #[cfg(test)]\n    mod tests;\n}\nmod plain;\n#[cfg(test)]\n#[path = \"elsewhere.rs\"]\nmod moved;\n";
        assert_eq!(
            scanned("src/lib.rs", text),
            ["src/tests", "src/inner/tests"]
        );
        assert_eq!(
            scanned("src/expr.rs", text),
            ["src/expr/tests", "src/expr/inner/tests"]
        );
        assert_eq!(
            scanned("src/expr/mod.rs", text),
            ["src/expr/tests", "src/expr/inner/tests"]
        );
        let moved = "#[path = \"other\"]\nmod inner {\n    #[cfg(test)]\n    mod tests;\n}\n";
        assert_eq!(scanned("src/lib.rs", moved), Vec::<String>::new());
    }

    #[test]
    fn reports_modules_declared_as_non_test_code() {
        let modules = |path: &str, text: &str| scan(path, text, &|_| true).unwrap().modules;
        let text = "#[cfg(test)]\nmod tests;\nmod inner {\n    mod deep;\n}\nmod plain;\n#[path = \"x.rs\"]\nmod moved;\n#[cfg(test)]\nmod checks {\n    mod helpers;\n}\n";
        assert_eq!(modules("src/lib.rs", text), ["src/inner/deep", "src/plain"]);
        assert_eq!(
            modules("src/expr.rs", text),
            ["src/expr/inner/deep", "src/expr/plain"]
        );
        assert_eq!(modules("src/bin/tool.rs", "mod util;\n"), ["src/bin/util"]);
        assert_eq!(modules("build.rs", "mod util;\n"), ["util"]);
    }

    #[test]
    fn a_file_that_does_not_parse_is_a_finding() {
        let error = scan("src/lib.rs", "pub fn f( {\n", &|_| true).unwrap_err();
        assert!(error.message.starts_with("cannot parse"), "{error:?}");
    }

    #[test]
    fn exact_path_modules_cannot_reference_binary64() {
        for text in [
            "use crate::binary64;\n",
            "use crate::binary64::Binary64;\n",
            "use crate::binary64::*;\n",
            "use super::binary64 as b64;\n",
            "pub fn f() {\n    let _ = crate::binary64::add();\n}\n",
            "pub fn f(x: Binary64) -> Binary64 {\n    x\n}\n",
            "pub fn f() {\n    let _ = vec![binary64::add()];\n}\n",
            "pub fn f() {\n    let _ = vec![Binary64];\n}\n",
            "mod binary64;\n",
            "macro_rules! m { () => { use crate::{binary64 as b}; }; }\n",
            "macro_rules! m { () => { mod binary64; }; }\n",
        ] {
            for path in ["src/number.rs", "src/polynomial.rs", "src/term/build.rs"] {
                let found = findings_at(path, text);
                assert!(
                    found
                        .iter()
                        .any(|finding| finding.contains("`binary64` may not be referenced")),
                    "{path}\n{text}\n{found:?}"
                );
            }
        }
        // #[path = "..."] and include! pointing into binary64 are rejected in exact-path modules.
        for (text, expected) in [
            (
                "#[path = \"../binary64/primitive.rs\"]\nmod p;\n",
                "`#[path]` may not reference `binary64`",
            ),
            (
                "#[path = \"binary64.rs\"]\nmod p;\n",
                "`#[path]` may not reference `binary64`",
            ),
            (
                "include!(\"../binary64/primitive.rs\");\n",
                "`include!` may not reference `binary64`",
            ),
            (
                "include!(concat!(\"../\", \"binary64\", \"/primitive.rs\"));\n",
                "`include!` may not reference `binary64`",
            ),
        ] {
            let found = findings_at("src/number.rs", text);
            assert!(
                found.iter().any(|finding| finding.contains(expected)),
                "{text}\n{found:?}"
            );
        }
        // Crate root may declare plain non-inline `pub mod binary64;`, but not inline or #[path].
        assert_eq!(
            findings_at("src/lib.rs", "pub mod binary64;\n"),
            Vec::<String>::new()
        );
        for bad_root in [
            "pub mod binary64 {}\n",
            "#[path = \"other.rs\"]\npub mod binary64;\n",
        ] {
            let found = findings_at("src/lib.rs", bad_root);
            assert!(
                found
                    .iter()
                    .any(|finding| finding.contains("`binary64` may not be referenced")),
                "{bad_root}\n{found:?}"
            );
        }
        // Registry struct fields and field accesses named `binary64` do not violate isolation.
        assert_eq!(
            findings_at(
                "src/registry.rs",
                "pub enum FunctionBinary64 { Empty }\npub struct Items { pub binary64: FunctionBinary64 }\npub const I: Items = Items { binary64: FunctionBinary64::Empty };\npub fn check(i: &Items) { let _ = vec![i.binary64]; }\n"
            ),
            Vec::<String>::new()
        );
        // Modules inside the binary64 path and planned 0.3 modules outside the frozen 0.1-0.2
        // baseline (such as value and encoding) are not blocked by exact-path isolation.
        for path in [
            "src/binary64.rs",
            "src/binary64/primitive.rs",
            "src/binary64/error_free.rs",
            "src/value.rs",
            "src/encoding/decode.rs",
        ] {
            assert_eq!(
                findings_at(
                    path,
                    "use crate::binary64::Binary64;\npub fn id(x: Binary64) -> Binary64 { x }\n"
                ),
                Vec::<String>::new(),
                "{path}"
            );
        }
        // Inherent impls inside src/binary64* may not target external exact-path types.
        for text in [
            "impl crate::number::Rational {\n    pub fn f(&self) {}\n}\n",
            "use crate::number::Rational;\nimpl Rational {\n    pub fn f(&self) {}\n}\n",
            "use crate::number::Rational as R;\nimpl R {\n    pub fn f(&self) {}\n}\n",
        ] {
            let found = findings_at("src/binary64/bridge.rs", text);
            assert!(
                found
                    .iter()
                    .any(|finding| finding.contains("inherent `impl` inside `src/binary64`")),
                "{text}\n{found:?}"
            );
        }
        assert_eq!(
            findings_at(
                "src/binary64/bridge.rs",
                "pub struct Binary64(u64);\nimpl Binary64 {\n    pub fn bits(self) -> u64 { self.0 }\n}\n"
            ),
            Vec::<String>::new()
        );
    }

    #[test]
    fn float_arithmetic_allow_and_expect_are_rejected_outside_primitive_module() {
        for text in [
            "#![allow(clippy::float_arithmetic, reason = \"test\")]\n",
            "#![expect(clippy::float_arithmetic, reason = \"test\")]\n",
            "#[allow(clippy::float_arithmetic, reason = \"test\")]\npub fn f(x: f64) -> f64 { x + 1.0 }\n",
            "#[expect(clippy::float_arithmetic, reason = \"test\")]\npub fn f(x: f64) -> f64 { x + 1.0 }\n",
            "#[allow(float_arithmetic, reason = \"test\")]\npub fn f() {}\n",
            "#[cfg_attr(not(test), allow(clippy::float_arithmetic, reason = \"test\"))]\npub fn f() {}\n",
            "macro_rules! m { () => { #[allow(clippy::float_arithmetic, reason = \"test\")] pub fn f() {} }; }\n",
        ] {
            for path in [
                "src/lib.rs",
                "src/number.rs",
                "src/binary64.rs",
                "src/binary64/error_free.rs",
            ] {
                let found = findings_at(path, text);
                assert!(
                    found.iter().any(|finding| finding
                        .contains("`clippy::float_arithmetic` may be allowed only in")),
                    "{path}\n{text}\n{found:?}"
                );
            }
        }
        // Broad lint groups are rejected everywhere, including primitive.rs.
        for text in [
            "#![allow(clippy::restriction, reason = \"test\")]\n",
            "#![allow(warnings, reason = \"test\")]\n",
            "#[allow(clippy::all, reason = \"test\")]\npub fn f() {}\n",
            "#[expect(clippy::style, reason = \"test\")]\npub fn f() {}\n",
        ] {
            for path in ["src/lib.rs", "src/binary64/primitive.rs"] {
                let found = findings_at(path, text);
                assert!(
                    found
                        .iter()
                        .any(|finding| finding.contains("broad lint group")),
                    "{path}\n{text}\n{found:?}"
                );
            }
        }
        // Allowed in src/binary64/primitive.rs and in test code.
        assert_eq!(
            findings_at(
                "src/binary64/primitive.rs",
                "#![allow(clippy::float_arithmetic, reason = \"primitive module\")]\npub fn add(a: f64, b: f64) -> f64 { a + b }\n"
            ),
            Vec::<String>::new()
        );
        assert_eq!(
            findings_at(
                "src/number.rs",
                "#[cfg_attr(test, allow(clippy::float_arithmetic, reason = \"tests\"))]\npub fn g() {}\n#[cfg(test)]\nmod tests {\n    #[allow(clippy::float_arithmetic, reason = \"tests\")]\n    #[test]\n    fn t() {}\n}\n"
            ),
            Vec::<String>::new()
        );
    }

    #[test]
    fn mul_add_and_disallowed_methods_allow_are_restricted_to_primitive_fma() {
        let primitive_valid = r#"
#![allow(clippy::float_arithmetic, reason = "primitive module")]

pub(crate) fn sqrt(x: f64) -> f64 {
    x.sqrt()
}

#[allow(
    clippy::disallowed_methods,
    reason = "the only call of mul_add"
)]
pub(crate) fn fma(a: f64, b: f64, c: f64) -> f64 {
    a.mul_add(b, c)
}
"#;
        assert_eq!(
            findings_at("src/binary64/primitive.rs", primitive_valid),
            Vec::<String>::new()
        );

        // Calling mul_add or allowing disallowed_methods outside primitive.rs::fma fails.
        for (path, text, expected) in [
            (
                "src/lib.rs",
                "pub fn f(a: f64, b: f64, c: f64) -> f64 {\n    a.mul_add(b, c)\n}\n",
                ".mul_add( is allowed only inside `fn fma` of `src/binary64/primitive.rs`",
            ),
            (
                "src/binary64.rs",
                "pub fn fma(a: f64, b: f64, c: f64) -> f64 {\n    f64::mul_add(a, b, c)\n}\n",
                "`f64::mul_add` is allowed only inside `fn fma` of `src/binary64/primitive.rs`",
            ),
            (
                "src/binary64/primitive.rs",
                "pub fn other(a: f64, b: f64, c: f64) -> f64 {\n    a.mul_add(b, c)\n}\n",
                ".mul_add( is allowed only inside `fn fma` of `src/binary64/primitive.rs`",
            ),
            (
                "src/binary64/primitive.rs",
                "pub fn fma(a: f64, b: f64, c: f64) -> f64 {\n    fn inner(a: f64, b: f64, c: f64) -> f64 {\n        a.mul_add(b, c)\n    }\n    inner(a, b, c)\n}\n",
                ".mul_add( is allowed only inside `fn fma` of `src/binary64/primitive.rs`",
            ),
            (
                "src/binary64/primitive.rs",
                "pub fn fma(a: f32, b: f32, c: f32) -> f32 {\n    f32::mul_add(a, b, c)\n}\n",
                "`f32::mul_add` is allowed only inside `fn fma` of `src/binary64/primitive.rs`",
            ),
            (
                "src/binary64/primitive.rs",
                "#![allow(clippy::disallowed_methods, reason = \"too broad\")]\npub fn fma() {}\n",
                "`clippy::disallowed_methods` may be allowed only on `fn fma` of `src/binary64/primitive.rs`",
            ),
            (
                "src/binary64/primitive.rs",
                "#[allow(clippy::disallowed_methods, reason = \"wrong fn\")]\npub fn other() {}\n",
                "`clippy::disallowed_methods` may be allowed only on `fn fma` of `src/binary64/primitive.rs`",
            ),
            (
                "src/binary64/primitive.rs",
                "struct S;\nimpl S {\n    #[allow(clippy::disallowed_methods, reason = \"method\")]\n    fn fma(a: f64, b: f64, c: f64) -> f64 { a.mul_add(b, c) }\n}\n",
                "`clippy::disallowed_methods` may be allowed only on `fn fma` of `src/binary64/primitive.rs`",
            ),
            (
                "src/binary64/primitive.rs",
                "mod sub {\n    #[allow(clippy::disallowed_methods, reason = \"submod\")]\n    fn fma(a: f64, b: f64, c: f64) -> f64 { a.mul_add(b, c) }\n}\n",
                "`clippy::disallowed_methods` may be allowed only on `fn fma` of `src/binary64/primitive.rs`",
            ),
            (
                "src/number.rs",
                "#[expect(clippy::disallowed_methods, reason = \"outside\")]\npub fn f() {}\n",
                "`clippy::disallowed_methods` may be allowed only on `fn fma` of `src/binary64/primitive.rs`",
            ),
            (
                "src/binary64/primitive.rs",
                "#[allow(clippy::disallowed_methods, reason = \"fma\")]\npub fn fma(a: f64) -> f64 { a.floor() }\n",
                ".floor( is disallowed inside `fn fma` of `src/binary64/primitive.rs`",
            ),
        ] {
            let found = findings_at(path, text);
            assert!(
                found.iter().any(|finding| finding.contains(expected)),
                "{path}\n{text}\nexpected: {expected}\nfound: {found:?}"
            );
        }
    }

    #[test]
    fn f64_std_primitive_methods_require_std_paths_entries() {
        let primitive = r#"
#![allow(clippy::float_arithmetic, reason = "primitive module")]
pub(crate) fn sqrt(x: f64) -> f64 { x.sqrt() }
#[allow(clippy::disallowed_methods, reason = "fma")]
pub(crate) fn fma(a: f64, b: f64, c: f64) -> f64 { a.mul_add(b, c) }
"#;
        let without = scan("src/binary64/primitive.rs", primitive, &|_| false)
            .expect("parses")
            .findings;
        assert!(
            without
                .iter()
                .any(|f| f.message.contains("std path `f64::sqrt` is not in")),
            "{without:?}"
        );
        assert!(
            without
                .iter()
                .any(|f| f.message.contains("std path `f64::mul_add` is not in")),
            "{without:?}"
        );
        let with = scan("src/binary64/primitive.rs", primitive, &|p| {
            matches!(p, "f64::sqrt" | "f64::mul_add")
        })
        .expect("parses")
        .findings;
        assert_eq!(with, Vec::new());
    }

    #[test]
    fn nested_items_under_primitive_fma_and_const_blocks_cannot_bypass_rules() {
        for (text, expected) in [
            (
                "#[allow(clippy::disallowed_methods, reason = \"fma\")]\npub fn fma(a: f64, b: f64) -> f64 {\n    fn inner(x: f64, y: f64) -> f64 { x.min(y) }\n    inner(a, b)\n}\n",
                ".min( is disallowed inside `fn fma`",
            ),
            (
                "#[allow(clippy::disallowed_methods, reason = \"fma\")]\npub fn fma(a: f64) -> f64 {\n    mod nested {\n        pub fn g(x: f64) -> f64 { x.floor() }\n    }\n    nested::g(a)\n}\n",
                ".floor( is disallowed inside `fn fma`",
            ),
            (
                "#[allow(clippy::disallowed_methods, reason = \"fma\")]\npub fn fma(a: f64) -> f64 {\n    struct S;\n    impl S { fn g(x: f64) -> f64 { x.floor() } }\n    S::g(a)\n}\n",
                ".floor( is disallowed inside `fn fma`",
            ),
            (
                "#[allow(clippy::disallowed_methods, reason = \"fma\")]\npub fn fma(a: f64) -> f64 {\n    type F = f64;\n    <F>::floor(a)\n}\n",
                "`F::floor` is disallowed inside `fn fma`",
            ),
            (
                "pub fn f(a: f64) -> f64 {\n    <(f64)>::floor(a)\n}\n",
                "`f64::floor` is disallowed on the reproducible floating-point path",
            ),
            (
                "const _: () = {\n    #[allow(clippy::disallowed_methods, reason = \"const fma\")]\n    fn fma(a: f64, b: f64, c: f64) -> f64 { a.mul_add(b, c) }\n};\n",
                "`clippy::disallowed_methods` may be allowed only on `fn fma`",
            ),
        ] {
            let found = findings_at("src/binary64/primitive.rs", text);
            assert!(
                found.iter().any(|finding| finding.contains(expected)),
                "{text}\nexpected: {expected}\nfound: {found:?}"
            );
        }
    }

    #[test]
    fn macro_rules_lint_suppression_indirection_is_rejected() {
        for (text, expected) in [
            (
                "macro_rules! bypass {\n    ($l:path, $i:item) => {\n        #[allow($l, reason = \"x\")]\n        $i\n    };\n}\n",
                "macro metavariable `$` is not allowed inside `allow(...)` or `expect(...)`",
            ),
            (
                "macro_rules! bypass {\n    ($lint:ident, $i:item) => {\n        #[allow(clippy::$lint, reason = \"x\")]\n        $i\n    };\n}\n",
                "macro metavariable `$` is not allowed inside `allow(...)` or `expect(...)`",
            ),
            (
                "bypass!(clippy::float_arithmetic, pub fn f(x: f64) -> f64 { x + 1.0 });\n",
                "`clippy::float_arithmetic` may be allowed only in",
            ),
            (
                "bypass!(disallowed_methods, pub fn f() {});\n",
                "`clippy::disallowed_methods` may be allowed only on `fn fma`",
            ),
        ] {
            let found = findings_at("src/number.rs", text);
            assert!(
                found.iter().any(|finding| finding.contains(expected)),
                "{text}\nexpected: {expected}\nfound: {found:?}"
            );
        }
        // Enforcing deny/warn/forbid inside a macro is still permitted.
        assert_eq!(
            findings_at(
                "src/number.rs",
                "macro_rules! enforce { () => { #[deny(clippy::float_arithmetic)] pub fn f() {} }; }\n"
            ),
            Vec::<String>::new()
        );
    }

    #[test]
    fn trait_path_calls_for_mul_add_disallowed_f64_and_abs_sub_are_rejected() {
        for (text, expected) in [
            (
                "pub fn f(a: f64, b: f64, c: f64) -> f64 {\n    num_traits::Float::mul_add(a, b, c)\n}\n",
                "`Float::mul_add` is allowed only inside `fn fma`",
            ),
            (
                "pub fn f(a: f64, b: f64, c: f64) -> f64 {\n    num_traits::MulAdd::mul_add(a, b, c)\n}\n",
                "`MulAdd::mul_add` is allowed only inside `fn fma`",
            ),
            (
                "pub fn f<T: num_traits::Float>(a: T, b: T, c: T) -> T {\n    <T as num_traits::Float>::mul_add(a, b, c)\n}\n",
                "`Float::mul_add` is allowed only inside `fn fma`",
            ),
            (
                "pub fn f<T: num_traits::Float>(a: T, b: T) -> T {\n    <T as num_traits::Float>::min(a, b)\n}\n",
                "`Float::min` is disallowed on the reproducible floating-point path",
            ),
            (
                "pub fn f(a: f64) -> f64 {\n    Float::floor(a)\n}\n",
                "`Float::floor` is disallowed on the reproducible floating-point path",
            ),
            (
                "pub fn f(a: f64) -> f64 {\n    FloatCore::round(a)\n}\n",
                "`FloatCore::round` is disallowed on the reproducible floating-point path",
            ),
            (
                "pub fn f(a: f64, b: f64) -> f64 {\n    a.abs_sub(b)\n}\n",
                ".abs_sub( calls `fdim` from the platform math library",
            ),
            (
                "pub fn f(a: f64, b: f64) -> f64 {\n    f64::abs_sub(a, b)\n}\n",
                "`f64::abs_sub` calls `fdim` from the platform math library",
            ),
            (
                "pub fn f(a: f32, b: f32) -> f32 {\n    f32::abs_sub(a, b)\n}\n",
                "`f32::abs_sub` calls `fdim` from the platform math library",
            ),
        ] {
            let found = findings_at("src/number.rs", text);
            assert!(
                found.iter().any(|finding| finding.contains(expected)),
                "{text}\nexpected: {expected}\nfound: {found:?}"
            );
        }
    }

    #[test]
    fn renamed_elementary_enclosure_methods_pass_libm_scan() {
        let text = r#"
pub(crate) fn call_enclosures(ball: &RealBall, bits: u32, max: usize, ctx: &mut Context) {
    let _ = ball.enclose_sin(bits, max, ctx);
    let _ = ball.enclose_cos(bits, max, ctx);
    let _ = ball.enclose_tan(bits, max, ctx);
    let _ = ball.enclose_exp(bits, max, ctx);
    let _ = ball.enclose_log(bits, max, ctx);
    let _ = ball.enclose_atan(bits, max, ctx);
    let _ = ball.enclose_asin(bits, max, ctx);
    let _ = ball.enclose_acos(bits, max, ctx);
}
"#;
        assert_eq!(
            findings_at("src/numerical/elementary.rs", text),
            Vec::<String>::new()
        );
    }

    #[test]
    fn platform_libm_method_and_path_calls_remain_flagged() {
        for (text, expected) in [
            (
                "pub fn f(x: f64) -> f64 {\n    x.sin()\n}\n",
                ".sin( calls a transcendental function of the platform math library",
            ),
            (
                "pub fn f(x: f64) -> f64 {\n    f64::sin(x)\n}\n",
                "`f64::sin` is a transcendental function of the platform math library",
            ),
        ] {
            let found = findings_at("src/numerical/elementary.rs", text);
            assert!(
                found.iter().any(|finding| finding.contains(expected)),
                "{text}\nexpected: {expected}\nfound: {found:?}"
            );
        }
    }

    #[test]
    fn sha2_references_are_restricted_to_digest_wrapper() {
        let allowed_wrapper = r#"
use sha2::{Digest, Sha256};

pub(crate) fn sha256(bytes: &[u8]) -> [u8; 32] {
    sha2::Sha256::digest(bytes).into()
}
"#;
        assert_eq!(
            findings_at("src/digest.rs", allowed_wrapper),
            Vec::<String>::new()
        );
        assert_eq!(
            findings_at("src/digest.rs", "extern crate sha2;\n"),
            Vec::<String>::new()
        );

        // Callers outside src/digest.rs may use crate::digest and test-only sha2 references.
        let allowed_caller = r#"
//! Uses `crate::digest::sha256` instead of calling `sha2::Sha256` directly.
use crate::digest::sha256;

pub(crate) fn hash(bytes: &[u8]) -> [u8; 32] {
    sha256(bytes)
}

#[cfg(test)]
mod tests {
    use sha2::Digest;

    #[test]
    fn cross_check() {
        let _ = sha2::Sha256::digest(b"abc");
    }
}
"#;
        assert_eq!(
            findings_at("src/encoding.rs", allowed_caller),
            Vec::<String>::new()
        );

        // Any non-test reference, import, path, macro token, or extern crate to sha2
        // outside src/digest.rs must be rejected.
        for text in [
            "use sha2;\n",
            "use sha2::Digest;\n",
            "use ::sha2::{Digest, Sha256};\n",
            "use sha2 as hasher;\n",
            "use sha2::*;\n",
            "pub fn f() {\n    let _ = sha2::Sha256::new();\n}\n",
            "pub fn f() {\n    let _ = ::sha2::Sha256::digest(b\"\");\n}\n",
            "extern crate sha2;\n",
            "extern crate sha2 as my_sha2;\n",
            "pub fn f() {\n    let _ = vec![sha2::Sha256::new()];\n}\n",
            "macro_rules! m { () => { use sha2::Digest; }; }\n",
            "macro_rules! m { () => { extern crate sha2; }; }\n",
        ] {
            for path in [
                "src/lib.rs",
                "src/number.rs",
                "src/encoding.rs",
                "src/digest/extra.rs",
            ] {
                let found = findings_at(path, text);
                assert!(
                    found.iter().any(|finding| finding
                        .contains("`sha2` may be referenced only in `src/digest.rs`")),
                    "{path}\n{text}\nfound: {found:?}"
                );
            }
        }
    }
}
