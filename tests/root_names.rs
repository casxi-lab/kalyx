//! The public names of the crate root: a scan of `src/lib.rs` derives them,
//! and they must be exactly the names that `api/root-names.txt` lists, so a
//! public name is never added to the crate root, removed or renamed without
//! the list changing with it. The public API conventions state which names
//! belong to the crate root.
//!
//! The scan reads the Rust source of `src/lib.rs` as tokens, skipping
//! comments, string and character literals and attributes, and takes every
//! item at the top level of the file whose visibility is plain `pub`: the
//! name of a module, function, type, trait, constant or static, and the names
//! that a `pub use` declaration brings into the crate root, with their
//! renamings. A glob re-export cannot be listed and fails the scan. A macro
//! exported with `#[macro_export]` lands in the crate root from whichever
//! module defines it, so a second test reads every Rust file under `src/`
//! and fails when one of them exports a macro. A public name that a macro of
//! `src/lib.rs` generates is not seen; the crate root has no such macro.
//!
//! The same scan reads every Rust file under `src/` for its public enums:
//! each `pub enum`, at any depth of the file and without a restricted
//! visibility such as `pub(crate)`, with the attributes before it. The enums
//! and the files that declare them must be exactly those that
//! `api/public-enums.txt` lists, and each must be `#[non_exhaustive]`
//! unless the list marks it as one of the exceptions that the public API
//! conventions name, of which `ZeroTest` is the only one. An enum that a
//! macro generates is not seen; no file under `src/` has such a macro.
//!
//! Two last checks hold the reading of the command-line options in one
//! function of `src/main.rs`. The first reads the same files with their
//! string literals. A literal without white space that is exactly `--`, or
//! starts with `--` and a letter or `{`, is taken for the name of an option,
//! whether or not the program has that option: `--work`, `--work=`, `--wor`, the
//! `--` that a parser strips from an argument or puts before a name, and the
//! format `--{name}`. So is `-h`, alone or before `=`. No other item under
//! `src/` holds such a literal, and the names that the function holds are
//! exactly those that `OPTIONS` lists, so an option is added to both or the
//! check fails. A message or a usage text has white space and does not count.
//!
//! The first check does not see a parser that removes the dashes without a
//! literal `--`, by the character as in `trim_start_matches('-')`, by one dash
//! at a time or by a slice of the bytes from the third on; a name written with
//! escapes, put together from parts without `--` or handed over by the caller;
//! a name inside a text with white space; or a short option other than `-h`.
//!
//! The second looks for `args_os` and `args` of `std::env` by name: only `main`
//! reads the arguments of the process, so another function gets them only when
//! it is handed them. It sees the glob `env::*` but not one in braces or
//! through another name of the module. Neither check follows the arguments
//! from `main` through the program, and a function inside another item counts
//! as part of that item. Both skip the items that only tests compile.
//!
//! The last check holds the pseudo-random sequences that tests draw their
//! inputs from out of the library: no item that a build without tests compiles
//! has one of the constants of [`GENERATOR_CONSTANTS`]. It reads the numbers of
//! the files under `src/`, in any base and with any digit separators, and skips
//! the items marked `#[cfg(test)]` and the files of the modules that such an
//! item declares, with the files below them. A generator with other constants,
//! or with one that is computed, is not seen.

#![allow(
    clippy::expect_used,
    clippy::unwrap_used,
    clippy::panic,
    reason = "the helpers of the tests unwrap their results, as the tests do"
)]

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::PathBuf;

const LIB: &str = include_str!("../src/lib.rs");

const LIST: &str = include_str!("../api/root-names.txt");

const ENUMS: &str = include_str!("../api/public-enums.txt");

/// The public enums that may be exhaustive: the closed case analyses that
/// convention 3 of the public API conventions lists with their reasons.
const EXCEPTIONS: [&str; 1] = ["ZeroTest"];

/// The names of the options of the command-line program, in byte order.
const OPTIONS: [&str; 8] = [
    "--deadline",
    "--help",
    "--limits",
    "--operand",
    "--var",
    "--version",
    "--work",
    "-h",
];

/// A token of Rust source: an identifier, a punctuation character, a number
/// as written, or the text of a string literal, between its quotes and with
/// its escapes as written.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Token {
    Identifier(String),
    Punct(char),
    Number(String),
    Text(String),
}

/// The tokens of `source`, without comments and literals; a literal is
/// left out entirely, since no name of the crate root is one.
fn tokens(source: &str) -> Result<Vec<Token>, String> {
    let mut tokens = tokens_with_text(source)?;
    tokens.retain(|token| !matches!(token, Token::Number(_) | Token::Text(_)));
    Ok(tokens)
}

/// The tokens of `source` with its numbers and its string literals, raw
/// strings and byte strings included, and without comments and the character
/// literals.
fn tokens_with_text(source: &str) -> Result<Vec<Token>, String> {
    let characters: Vec<char> = source.chars().collect();
    let mut tokens = Vec::new();
    let mut index = 0;
    while index < characters.len() {
        let character = characters[index];
        let next = characters.get(index + 1).copied();
        if character.is_whitespace() {
            index += 1;
        } else if character == '/' && next == Some('/') {
            while index < characters.len() && characters[index] != '\n' {
                index += 1;
            }
        } else if character == '/' && next == Some('*') {
            index = block_comment_end(&characters, index)?;
        } else if character == '"' {
            let end = string_end(&characters, index + 1)?;
            tokens.extend(literal_text(&characters[index..end]));
            index = end;
        } else if (character == 'r' || character == 'b')
            && let Some(end) = raw_or_byte_literal_end(&characters, index)?
        {
            tokens.extend(literal_text(&characters[index..end]));
            index = end;
        } else if character == '\'' {
            index = quote_end(&characters, index, &mut tokens);
        } else if character == '_' || character.is_alphabetic() {
            let start = index;
            while index < characters.len()
                && (characters[index] == '_' || characters[index].is_alphanumeric())
            {
                index += 1;
            }
            tokens.push(Token::Identifier(characters[start..index].iter().collect()));
        } else if character.is_ascii_digit() {
            let start = index;
            while index < characters.len()
                && (characters[index] == '_' || characters[index].is_alphanumeric())
            {
                index += 1;
            }
            tokens.push(Token::Number(characters[start..index].iter().collect()));
        } else {
            tokens.push(Token::Punct(character));
            index += 1;
        }
    }
    Ok(tokens)
}

/// The text between the first and the last `"` of `literal`; `None` for a
/// byte character, which is no string.
fn literal_text(literal: &[char]) -> Option<Token> {
    let start = literal.iter().position(|&character| character == '"')?;
    let end = literal.iter().rposition(|&character| character == '"')?;
    (start < end).then(|| Token::Text(literal[start + 1..end].iter().collect()))
}

/// The index after the block comment that starts at `start`; block
/// comments nest.
fn block_comment_end(characters: &[char], start: usize) -> Result<usize, String> {
    let mut depth = 0;
    let mut index = start;
    while index + 1 < characters.len() {
        match (characters[index], characters[index + 1]) {
            ('/', '*') => {
                depth += 1;
                index += 2;
            }
            ('*', '/') => {
                depth -= 1;
                index += 2;
                if depth == 0 {
                    return Ok(index);
                }
            }
            _ => index += 1,
        }
    }
    Err("an unterminated block comment".to_owned())
}

/// The index after the string whose text starts at `start`, after its `"`.
fn string_end(characters: &[char], start: usize) -> Result<usize, String> {
    let mut index = start;
    while index < characters.len() {
        match characters[index] {
            '\\' => index += 2,
            '"' => return Ok(index + 1),
            _ => index += 1,
        }
    }
    Err("an unterminated string".to_owned())
}

/// The index after a raw string, byte string or byte character that starts
/// at `start` with `r` or `b`, or `None` when an identifier starts there.
fn raw_or_byte_literal_end(characters: &[char], start: usize) -> Result<Option<usize>, String> {
    let mut index = start;
    if characters[index] == 'b' {
        index += 1;
        match characters.get(index) {
            Some('"') => return string_end(characters, index + 1).map(Some),
            Some('\'') => return Ok(Some(char_end(characters, index + 1))),
            Some('r') => {}
            _ => return Ok(None),
        }
    }
    // A raw string: `r`, any number of `#`, then `"`.
    index += 1;
    let mut hashes = 0;
    while characters.get(index) == Some(&'#') {
        hashes += 1;
        index += 1;
    }
    if characters.get(index) != Some(&'"') {
        return Ok(None);
    }
    index += 1;
    while index < characters.len() {
        if characters[index] == '"'
            && (1..=hashes).all(|offset| characters.get(index + offset) == Some(&'#'))
        {
            return Ok(Some(index + 1 + hashes));
        }
        index += 1;
    }
    Err("an unterminated raw string".to_owned())
}

/// The index after a character literal whose text starts at `start`, after
/// its `'`.
fn char_end(characters: &[char], start: usize) -> usize {
    let mut index = start;
    if characters.get(index) == Some(&'\\') {
        index += 2;
    } else {
        index += 1;
    }
    while index < characters.len() && characters[index] != '\'' {
        index += 1;
    }
    index + 1
}

/// The index after the `'` at `start`: a character literal is skipped, and a
/// lifetime becomes a `'` and its identifier.
fn quote_end(characters: &[char], start: usize, tokens: &mut Vec<Token>) -> usize {
    let is_literal = matches!(
        (characters.get(start + 1), characters.get(start + 2)),
        (Some('\\'), _) | (Some(_), Some('\''))
    );
    if is_literal {
        char_end(characters, start + 1)
    } else {
        tokens.push(Token::Punct('\''));
        start + 1
    }
}

/// A reader of the tokens of one file.
struct Reader {
    tokens: Vec<Token>,
    index: usize,
}

impl Reader {
    fn peek(&self) -> Option<&Token> {
        self.tokens.get(self.index)
    }

    fn next(&mut self) -> Option<Token> {
        let token = self.tokens.get(self.index).cloned();
        self.index += 1;
        token
    }

    fn is_punct(&self, punct: char) -> bool {
        self.peek() == Some(&Token::Punct(punct))
    }

    fn is_word(&self, word: &str) -> bool {
        matches!(self.peek(), Some(Token::Identifier(name)) if name == word)
    }

    fn identifier(&mut self) -> Result<String, String> {
        match self.next() {
            Some(Token::Identifier(name)) => Ok(name),
            other => Err(format!("expected a name, found {other:?}")),
        }
    }

    fn expect(&mut self, punct: char) -> Result<(), String> {
        match self.next() {
            Some(Token::Punct(found)) if found == punct => Ok(()),
            other => Err(format!("expected `{punct}`, found {other:?}")),
        }
    }

    /// Skips the group that opens with the current token, `(`, `[` or `{`,
    /// to its closing token, and returns its tokens without the delimiters.
    fn group(&mut self) -> Result<Vec<Token>, String> {
        let mut depth = 0_usize;
        let mut inner = Vec::new();
        loop {
            let token = self.next().ok_or("an unclosed group")?;
            match token {
                Token::Punct('(' | '[' | '{') => {
                    depth += 1;
                    if depth == 1 {
                        continue;
                    }
                }
                Token::Punct(')' | ']' | '}') => {
                    depth -= 1;
                    if depth == 0 {
                        return Ok(inner);
                    }
                }
                _ => {}
            }
            inner.push(token);
        }
    }

    /// Skips the rest of an item: to its `;` or to the end of its body, at
    /// the top level of the item.
    fn skip_item(&mut self) -> Result<(), String> {
        loop {
            if self.is_punct('{') {
                self.group()?;
                if self.is_punct(';') {
                    self.next();
                }
                return Ok(());
            }
            if self.is_punct('(') || self.is_punct('[') {
                self.group()?;
                continue;
            }
            match self.next() {
                Some(Token::Punct(';')) => return Ok(()),
                Some(_) => {}
                None => return Err("an item without its end".to_owned()),
            }
        }
    }
}

/// The public names of the crate root that the source of `src/lib.rs`
/// declares.
fn root_names(source: &str) -> Result<BTreeSet<String>, String> {
    let mut reader = Reader {
        tokens: tokens(source)?,
        index: 0,
    };
    let mut names = BTreeSet::new();
    while reader.peek().is_some() {
        let mut exported_macro = false;
        while reader.is_punct('#') {
            reader.next();
            if reader.is_punct('!') {
                reader.next();
            }
            let attribute = reader.group()?;
            exported_macro |= attribute.contains(&Token::Identifier("macro_export".to_owned()));
        }
        if reader.peek().is_none() {
            break;
        }
        if reader.is_word("macro_rules") {
            reader.next();
            reader.expect('!')?;
            let name = reader.identifier()?;
            if exported_macro {
                return Err(format!(
                    "the macro `{name}` is exported into the crate root, which lists no macro"
                ));
            }
            reader.skip_item()?;
            continue;
        }
        if !reader.is_word("pub") {
            reader.skip_item()?;
            continue;
        }
        reader.next();
        if reader.is_punct('(') {
            // A restricted visibility, such as `pub(crate)`: not public.
            reader.group()?;
            reader.skip_item()?;
            continue;
        }
        public_item(&mut reader, &mut names)?;
    }
    Ok(names)
}

/// Reads the public item after its `pub` and adds its names.
fn public_item(reader: &mut Reader, names: &mut BTreeSet<String>) -> Result<(), String> {
    // Qualifiers before the keyword of the item, as in `pub const fn`,
    // `pub unsafe extern "C" fn` and `pub auto trait`; the scan has dropped
    // the string of an ABI.
    while is_qualifier(reader) {
        reader.next();
    }
    let keyword = reader.identifier()?;
    match keyword.as_str() {
        "use" => {
            use_tree(reader, names)?;
            reader.expect(';')
        }
        "extern" => {
            // `pub extern crate name;` or `pub extern crate name as alias;`.
            if reader.identifier()? != "crate" {
                return Err("expected `crate` after `extern`".to_owned());
            }
            let mut name = reader.identifier()?;
            if reader.is_word("as") {
                reader.next();
                name = reader.identifier()?;
            }
            if name != "_" {
                names.insert(name);
            }
            reader.expect(';')
        }
        "mod" | "fn" | "struct" | "enum" | "union" | "trait" | "type" | "const" | "static"
        | "macro" => {
            if keyword == "static" && reader.is_word("mut") {
                reader.next();
            }
            let name = reader.identifier()?;
            if name != "_" {
                names.insert(name);
            }
            reader.skip_item()
        }
        other => Err(format!("an unknown public item `{other}`")),
    }
}

/// Whether the current token qualifies the keyword of an item: `unsafe`,
/// `async`, `safe` and `auto`, and `const` and `extern` when a function or
/// another qualifier follows them, not a name or `crate`.
fn is_qualifier(reader: &Reader) -> bool {
    let Some(Token::Identifier(word)) = reader.peek() else {
        return false;
    };
    match word.as_str() {
        "unsafe" | "async" | "safe" | "auto" => true,
        "const" | "extern" => matches!(
            reader.tokens.get(reader.index + 1),
            Some(Token::Identifier(next)) if ["fn", "unsafe", "async", "extern"].contains(&next.as_str())
        ),
        _ => false,
    }
}

/// Reads one tree of a `use` declaration and adds the names that it brings
/// into scope.
fn use_tree(reader: &mut Reader, names: &mut BTreeSet<String>) -> Result<(), String> {
    if reader.is_punct(':') {
        reader.expect(':')?;
        reader.expect(':')?;
    }
    if reader.is_punct('{') {
        return use_group(reader, names, None);
    }
    if reader.is_punct('*') {
        return Err("a glob re-export, whose names cannot be listed".to_owned());
    }
    let mut last = reader.identifier()?;
    while reader.is_punct(':') {
        reader.expect(':')?;
        reader.expect(':')?;
        if reader.is_punct('{') {
            return use_group(reader, names, Some(last));
        }
        if reader.is_punct('*') {
            return Err("a glob re-export, whose names cannot be listed".to_owned());
        }
        last = reader.identifier()?;
    }
    rename_and_insert(reader, names, last)
}

/// Reads a group `{ ... }` of use trees after the path whose last segment
/// is `parent`, which `self` names.
fn use_group(
    reader: &mut Reader,
    names: &mut BTreeSet<String>,
    parent: Option<String>,
) -> Result<(), String> {
    reader.expect('{')?;
    loop {
        if reader.is_punct('}') {
            reader.next();
            return Ok(());
        }
        if reader.is_word("self") {
            reader.next();
            let parent = parent.clone().ok_or("`self` without a parent path")?;
            rename_and_insert(reader, names, parent)?;
        } else {
            use_tree(reader, names)?;
        }
        if reader.is_punct(',') {
            reader.next();
        }
    }
}

/// Adds `name`, or the name after a following `as`, unless it is `_`.
fn rename_and_insert(
    reader: &mut Reader,
    names: &mut BTreeSet<String>,
    name: String,
) -> Result<(), String> {
    let name = if reader.is_word("as") {
        reader.next();
        reader.identifier()?
    } else {
        name
    };
    if name != "_" {
        names.insert(name);
    }
    Ok(())
}

/// The names of the list: one per line, in byte order and without
/// repetitions, each a Rust identifier.
fn listed_names(list: &str) -> Result<Vec<String>, String> {
    let mut names: Vec<String> = Vec::new();
    for (index, line) in list.lines().enumerate() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let valid = line.starts_with(|c: char| c == '_' || c.is_ascii_alphabetic())
            && line.chars().all(|c| c == '_' || c.is_ascii_alphanumeric());
        if !valid {
            return Err(format!("line {}: `{line}` is not a name", index + 1));
        }
        if let Some(last) = names.last()
            && last.as_str() >= line
        {
            return Err(format!(
                "line {}: `{line}` is not after `{last}` in byte order",
                index + 1
            ));
        }
        names.push(line.to_owned());
    }
    Ok(names)
}

/// The Rust files under `src/`, each by its path from the root of the
/// package, such as `src/number/integer.rs`, with its source, in byte order
/// of the paths.
fn source_files() -> Vec<(String, String)> {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let mut files = Vec::new();
    let mut stack = vec![root.join("src")];
    while let Some(directory) = stack.pop() {
        for entry in fs::read_dir(&directory).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                stack.push(path);
            } else if path.extension().is_some_and(|extension| extension == "rs") {
                let relative: Vec<&str> = path
                    .strip_prefix(&root)
                    .unwrap()
                    .components()
                    .map(|component| component.as_os_str().to_str().unwrap())
                    .collect();
                files.push((relative.join("/"), fs::read_to_string(&path).unwrap()));
            }
        }
    }
    files.sort();
    files
}

/// The public enums that `source` declares, at any depth, each with whether
/// an outer attribute `#[non_exhaustive]` marks it; an enum with a
/// restricted visibility, such as `pub(crate)`, is not public.
fn public_enums(source: &str) -> Result<Vec<(String, bool)>, String> {
    let mut reader = Reader {
        tokens: tokens(source)?,
        index: 0,
    };
    let marker = [Token::Identifier("non_exhaustive".to_owned())];
    let mut enums = Vec::new();
    // Whether an attribute since the end of the last item marks the next.
    let mut non_exhaustive = false;
    while let Some(token) = reader.next() {
        if token == Token::Punct('#') {
            let inner = reader.is_punct('!');
            if inner {
                reader.next();
            }
            if reader.is_punct('[') {
                let attribute = reader.group()?;
                non_exhaustive |= !inner && attribute == marker;
                continue;
            }
        } else if token == Token::Identifier("pub".to_owned()) && reader.is_word("enum") {
            reader.next();
            enums.push((reader.identifier()?, non_exhaustive));
        }
        non_exhaustive = false;
    }
    Ok(enums)
}

/// The entries of the list of public enums, by name and file, each with
/// whether the list marks it as exhaustive: one per line, the name and the
/// file and an optional `exhaustive`, separated by single spaces, in byte
/// order of the name and then of the file and without repetitions.
fn listed_enums(list: &str) -> Result<BTreeMap<(String, String), bool>, String> {
    let mut entries = BTreeMap::new();
    let mut last: Option<(String, String)> = None;
    for (index, line) in list.lines().enumerate() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let fields: Vec<&str> = line.split(' ').collect();
        let (name, file, exhaustive) = match fields.as_slice() {
            [name, file] => (*name, *file, false),
            [name, file, "exhaustive"] => (*name, *file, true),
            _ => {
                return Err(format!(
                    "line {}: `{line}` is not a name and a file with an optional `exhaustive`",
                    index + 1
                ));
            }
        };
        let valid = name.starts_with(|c: char| c.is_ascii_alphabetic())
            && name.chars().all(|c| c == '_' || c.is_ascii_alphanumeric());
        if !valid {
            return Err(format!("line {}: `{name}` is not a name", index + 1));
        }
        if !(file.starts_with("src/") && file.ends_with(".rs")) {
            return Err(format!(
                "line {}: `{file}` is not a Rust file under src/",
                index + 1
            ));
        }
        let key = (name.to_owned(), file.to_owned());
        if let Some(last) = &last
            && *last >= key
        {
            return Err(format!(
                "line {}: `{line}` is not after `{} {}` in byte order",
                index + 1,
                last.0,
                last.1
            ));
        }
        last = Some(key.clone());
        entries.insert(key, exhaustive);
    }
    Ok(entries)
}

/// Compares the public enums of `files` with `list`, names every
/// difference and returns the number of enums: an enum that the list does
/// not name, a listed enum that no file declares, a listed enum that is not
/// `#[non_exhaustive]`, an enum listed as exhaustive that is, and one that
/// is not among the exceptions.
fn compare_enums(files: &[(String, String)], list: &str) -> Result<usize, String> {
    let mut found = BTreeMap::new();
    for (file, source) in files {
        let enums = public_enums(source).map_err(|error| format!("{file}: {error}"))?;
        for (name, non_exhaustive) in enums {
            if found
                .insert((name.clone(), file.clone()), non_exhaustive)
                .is_some()
            {
                return Err(format!("{file} declares two public enums `{name}`"));
            }
        }
    }
    let listed = listed_enums(list)?;
    let unlisted: Vec<&(String, String)> = found
        .keys()
        .filter(|key| !listed.contains_key(*key))
        .collect();
    let missing: Vec<&(String, String)> = listed
        .keys()
        .filter(|key| !found.contains_key(*key))
        .collect();
    if !unlisted.is_empty() || !missing.is_empty() {
        return Err(format!(
            "public enums under src/ but not in api/public-enums.txt: {unlisted:?}; listed but not declared: {missing:?}"
        ));
    }
    let mut problems = Vec::new();
    for ((name, file), &exhaustive) in &listed {
        let non_exhaustive = found[&(name.clone(), file.clone())];
        if !exhaustive && !non_exhaustive {
            problems.push(format!("`{name}` in {file} is not #[non_exhaustive]"));
        }
        if exhaustive && non_exhaustive {
            problems.push(format!(
                "`{name}` in {file} is listed as exhaustive but is #[non_exhaustive]"
            ));
        }
        if exhaustive && !EXCEPTIONS.contains(&name.as_str()) {
            problems.push(format!(
                "`{name}` in {file} is listed as exhaustive but is not an exception"
            ));
        }
    }
    if problems.is_empty() {
        Ok(listed.len())
    } else {
        Err(problems.join("; "))
    }
}

/// The top-level items of `source` with their tokens, numbers and string
/// literals included, each with whether it is marked `#[cfg(test)]`.
fn marked_items(source: &str) -> Result<Vec<(bool, Vec<Token>)>, String> {
    let word = |name: &str| Token::Identifier(name.to_owned());
    let test_only = [
        word("cfg"),
        Token::Punct('('),
        word("test"),
        Token::Punct(')'),
    ];
    let mut reader = Reader {
        tokens: tokens_with_text(source)?,
        index: 0,
    };
    let mut items = Vec::new();
    while reader.peek().is_some() {
        let mut skipped = false;
        while reader.is_punct('#') {
            reader.next();
            if reader.is_punct('!') {
                reader.next();
            }
            skipped |= reader.group()? == test_only;
        }
        if reader.peek().is_none() {
            break;
        }
        let start = reader.index;
        reader.skip_item()?;
        items.push((skipped, reader.tokens[start..reader.index].to_vec()));
    }
    Ok(items)
}

/// The top-level items of `source` with their tokens, string literals
/// included. A function is given by its name and any other item by its first
/// word, such as `const`. Items marked `#[cfg(test)]` are skipped; the file of
/// a module that only tests declare is read as every other file.
fn items(source: &str) -> Result<Vec<(String, Vec<Token>)>, String> {
    let mut items = Vec::new();
    for (skipped, item) in marked_items(source)? {
        if skipped {
            continue;
        }
        let body = item
            .iter()
            .position(|token| *token == Token::Punct('{'))
            .unwrap_or(item.len());
        let function = item[..body].windows(2).find_map(|pair| match pair {
            [Token::Identifier(keyword), Token::Identifier(name)] if keyword == "fn" => {
                Some(format!("fn {name}"))
            }
            _ => None,
        });
        let name = match (function, &item[0]) {
            (Some(function), _) => function,
            (None, Token::Identifier(first)) => first.clone(),
            (None, token) => return Err(format!("an item that starts with {token:?}")),
        };
        items.push((name, item));
    }
    Ok(items)
}

/// The constants by which the generators of the tests are known: the increment
/// and the two multipliers of SplitMix64, and the multiplier and the increment
/// of a linear congruential sequence.
const GENERATOR_CONSTANTS: [u128; 5] = [
    0x9E37_79B9_7F4A_7C15,
    0xBF58_476D_1CE4_E5B9,
    0x94D0_49BB_1331_11EB,
    6_364_136_223_846_793_005,
    1_442_695_040_888_963_407,
];

/// The value of the integer literal `text`, whatever its base, its separators
/// and its type are; `None` for a part of a floating-point literal.
fn number_value(text: &str) -> Option<u128> {
    let digits = text.replace('_', "");
    let (base, digits) = match digits.get(..2) {
        Some("0x") => (16, &digits[2..]),
        Some("0o") => (8, &digits[2..]),
        Some("0b") => (2, &digits[2..]),
        _ => (10, &digits[..]),
    };
    let end = digits.find(|digit: char| !digit.is_digit(base));
    u128::from_str_radix(&digits[..end.unwrap_or(digits.len())], base).ok()
}

/// The start of the paths of the files that a module declared in `file` has:
/// `src/` for the two roots and the directory of its name for any other file.
fn module_directory(file: &str) -> String {
    match file {
        "src/lib.rs" | "src/main.rs" => "src/".to_owned(),
        _ => format!("{}/", file.strip_suffix(".rs").unwrap()),
    }
}

/// The modules that only tests declare, each as the path of its files without
/// the ending: an item `mod name;` marked `#[cfg(test)]`.
fn test_modules(files: &[(String, String)]) -> Result<Vec<String>, String> {
    let mut modules = Vec::new();
    for (file, source) in files {
        for (is_marked, item) in marked_items(source)? {
            if let [
                ..,
                Token::Identifier(keyword),
                Token::Identifier(name),
                Token::Punct(';'),
            ] = &item[..]
                && is_marked
                && keyword == "mod"
            {
                modules.push(format!("{}{name}", module_directory(file)));
            }
        }
    }
    Ok(modules)
}

/// The generator constants in the items of `files` that a build without tests
/// compiles, each as its file and its value, and how many files were read.
fn generators(files: &[(String, String)]) -> Result<(Vec<(String, u128)>, usize), String> {
    let modules = test_modules(files)?;
    let is_test = |file: &str| {
        modules.iter().any(|module| {
            let rest = file.strip_prefix(module.as_str());
            rest.is_some_and(|rest| rest == ".rs" || rest.starts_with('/'))
        })
    };
    let (mut found, mut read) = (Vec::new(), 0);
    for (file, source) in files.iter().filter(|(file, _)| !is_test(file)) {
        read += 1;
        for (is_marked, item) in marked_items(source)? {
            let numbers = item.iter().filter_map(|token| match token {
                Token::Number(text) if !is_marked => number_value(text),
                _ => None,
            });
            let constants = numbers.filter(|number| GENERATOR_CONSTANTS.contains(number));
            found.extend(constants.map(|number| (file.clone(), number)));
        }
    }
    Ok((found, read))
}

/// Whether the string literal `text` names an option, of the program or not,
/// or serves to take a name apart or to build one: it has no white space and
/// is exactly `--` or starts with `--` and a letter or `{`, or it is `-h`, alone
/// or before `=`. A message or a usage text that mentions an option has white
/// space and does not count.
fn names_option(text: &str) -> bool {
    let long = text.strip_prefix("--").is_some_and(|rest| {
        rest.is_empty() || rest.starts_with(|first: char| first == '{' || first.is_alphabetic())
    });
    (long && !text.contains(char::is_whitespace)) || text == "-h" || text.starts_with("-h=")
}

/// Checks that one function of `src/main.rs` holds the option names, that they
/// are exactly those of `OPTIONS`, and that no other item of `files` holds a
/// literal that names an option; returns the name of the function. Of the
/// literals of the function, `--` and those with `=` or `{` are no names of
/// their own and are not compared.
fn option_function(files: &[(String, String)]) -> Result<String, String> {
    let mut places = Vec::new();
    for (file, source) in files {
        for (item, tokens) in items(source).map_err(|error| format!("{file}: {error}"))? {
            let options: BTreeSet<String> = tokens
                .into_iter()
                .filter_map(|token| match token {
                    Token::Text(text) if names_option(&text) => Some(text),
                    _ => None,
                })
                .collect();
            if !options.is_empty() {
                places.push((file.as_str(), item, options));
            }
        }
    }
    let [(file, item, options)] = places.as_slice() else {
        return Err(format!("option names not in exactly one item: {places:?}"));
    };
    let names = options
        .iter()
        .filter(|text| *text != "--" && !text.contains(['=', '{']));
    match item.strip_prefix("fn ") {
        Some(name) if *file == "src/main.rs" && names.eq(OPTIONS) => Ok(name.to_owned()),
        _ => Err(format!("option names in the wrong place: {places:?}")),
    }
}

/// Whether `item` names one of the functions of `std::env` that read the
/// arguments of the process. `args_os` counts wherever it stands. `args` is
/// also a common name of variables and methods, so it counts as the last name
/// of a path, such as `env::args`, in a `use` declaration, and in a call that
/// is not a method call. The glob `env::*` brings both into scope and counts.
fn reads_arguments(item: &[Token]) -> bool {
    let punct =
        |index: usize, punct: char| matches!(item.get(index), Some(Token::Punct(c)) if *c == punct);
    let glob = [':', ':', '*'].map(Token::Punct);
    let mut in_use = false;
    for (index, token) in item.iter().enumerate() {
        match token {
            Token::Punct(';') => in_use = false,
            Token::Identifier(word) => match word.as_str() {
                // `use<...>` in a type is no declaration.
                "use" => in_use = !punct(index + 1, '<'),
                "args_os" => return true,
                "env" if item[index + 1..].starts_with(&glob) => return true,
                "args" => {
                    let path = index >= 2 && punct(index - 1, ':') && punct(index - 2, ':');
                    let method = index >= 1 && punct(index - 1, '.');
                    let definition = index >= 1
                        && matches!(&item[index - 1], Token::Identifier(word) if word == "fn");
                    let module = punct(index + 1, ':');
                    let call = punct(index + 1, '(') && !method && !definition;
                    if ((path || in_use) && !module) || call {
                        return true;
                    }
                }
                _ => {}
            },
            _ => {}
        }
    }
    false
}

/// Checks that `main` of `src/main.rs` reads the arguments of the process and
/// that no other item of `files` does. The one other item that may name such a
/// function is the import `use std::env::args_os;` of `src/main.rs`, without a
/// new name.
fn only_main_reads_the_arguments(files: &[(String, String)]) -> Result<(), String> {
    let import = tokens("use std::env::args_os;")?;
    let mut places = Vec::new();
    for (file, source) in files {
        for (item, tokens) in items(source).map_err(|error| format!("{file}: {error}"))? {
            let imports = file == "src/main.rs" && tokens == import;
            if reads_arguments(&tokens) && !imports {
                places.push(format!("{file}: {item}"));
            }
        }
    }
    if places == ["src/main.rs: fn main"] {
        Ok(())
    } else {
        Err(format!(
            "the arguments of the process are not read in `main` alone: {places:?}"
        ))
    }
}

/// Compares the public names of the crate root in `source` with `list`, and
/// names every difference.
fn compare(source: &str, list: &str) -> Result<(), String> {
    let found = root_names(source)?;
    let listed: BTreeSet<String> = listed_names(list)?.into_iter().collect();
    let unlisted: Vec<&String> = found.difference(&listed).collect();
    let missing: Vec<&String> = listed.difference(&found).collect();
    if unlisted.is_empty() && missing.is_empty() {
        Ok(())
    } else {
        Err(format!(
            "public in the crate root but not in api/root-names.txt: {unlisted:?}; listed but not public: {missing:?}"
        ))
    }
}

// The crate root has exactly the public names of the list.
#[test]
fn the_crate_root_has_exactly_the_listed_public_names() {
    compare(LIB, LIST).unwrap();
    assert_eq!(root_names(LIB).unwrap().len(), 44);
}

// A public name added to the crate root without the list changing fails the
// comparison, and so does a name removed from it.
#[test]
fn a_public_name_added_without_the_list_changing_fails() {
    for addition in [
        "pub use command::Settings;",
        "pub use command::serialize as write_line;",
        "pub use context::{Storage, CancelFlag};",
        "pub fn version() -> u32 { 1 }",
        "pub mod extra;",
        "pub const LIMITS: Limits = Limits::new();",
    ] {
        let source = format!("{LIB}\n{addition}\n");
        let error = compare(&source, LIST).unwrap_err();
        assert!(
            error.contains("public in the crate root but not in"),
            "{addition}: {error}"
        );
        assert!(error.ends_with("listed but not public: []"), "{error}");
    }
    let source = format!("{LIB}\npub use command::Settings;\n");
    let error = compare(&source, LIST).unwrap_err();
    assert!(
        error.contains("not in api/root-names.txt: [\"Settings\"];"),
        "{error}"
    );
    let source = LIB.replace(
        "pub use command::{Outcome, Request, execute};",
        "pub use command::{Outcome, execute};",
    );
    assert_ne!(source, LIB);
    let error = compare(&source, LIST).unwrap_err();
    assert!(
        error.ends_with("listed but not public: [\"Request\"]"),
        "{error}"
    );
}

// A macro exported with `#[macro_export]` from any module lands in the crate
// root, which lists no macro: no Rust file under `src/` exports one.
#[test]
fn no_file_under_src_exports_a_macro() {
    let export = Token::Identifier("macro_export".to_owned());
    let files = source_files();
    for (file, source) in &files {
        assert!(
            !tokens(source).unwrap().contains(&export),
            "{file} exports a macro into the crate root"
        );
    }
    assert!(
        files.len() > 1,
        "the scan reads the files under src/: {}",
        files.len()
    );
    let exported = "mod inner {\n    #[macro_export]\n    macro_rules! shown { () => {}; }\n}\n";
    assert!(tokens(exported).unwrap().contains(&export));
}

// The scan reads every form of public item and of `use` tree, renamings
// included, and skips private and restricted items, comments, literals,
// attributes and item bodies; a glob re-export and an exported macro fail
// the scan.
#[test]
fn the_scan_reads_every_form_of_public_item() {
    let source = r##"
//! pub fn in_a_comment() {}
/* pub mod in_a_block /* nested */ comment; */
#![forbid(unsafe_code)]
const _: () = assert!(true, "pub fn in_a_string() {}");
const RAW: &str = r#"pub fn in_a_raw_string() {}"#;
pub mod one;
pub(crate) mod hidden;
mod private;
#[doc = "pub fn in_an_attribute"]
pub use path::{Two, three::Four as Five, six::{self as Seven, Eight}, _unused as _};
pub use ::absolute::Nine;
pub use path::Ten as Eleven;
pub use {path::TwentyOne, other::TwentyTwo as TwentyThree};
pub fn twelve<'a>(x: &'a str) -> char { let _ = 'c'; 'd' }
pub const fn thirteen() {}
pub unsafe fn fourteen() {}
pub struct Fifteen { pub field: u8 }
pub enum Sixteen { A, B }
pub trait Seventeen { fn method(&self); }
pub type Eighteen = u8;
pub const NINETEEN: u8 = b'x';
pub static TWENTY: &[u8] = b"pub fn in_bytes";
pub const _: () = ();
impl Fifteen { pub fn method(&self) {} }
pub(in crate::one) fn restricted() {}
macro_rules! private_macro { () => {}; }
"##;
    let names: Vec<String> = root_names(source).unwrap().into_iter().collect();
    assert_eq!(
        names,
        [
            "Eight",
            "Eighteen",
            "Eleven",
            "Fifteen",
            "Five",
            "NINETEEN",
            "Nine",
            "Seven",
            "Seventeen",
            "Sixteen",
            "TWENTY",
            "TwentyOne",
            "TwentyThree",
            "Two",
            "fourteen",
            "one",
            "thirteen",
            "twelve",
        ]
    );
    assert!(root_names("pub use path::*;").unwrap_err().contains("glob"));
    assert!(
        root_names("pub use path::{a, b::*};")
            .unwrap_err()
            .contains("glob")
    );
    let exported = "#[macro_export]\nmacro_rules! shown { () => {}; }\n";
    assert!(root_names(exported).unwrap_err().contains("exported"));
}

// The list holds names in byte order without repetitions.
#[test]
fn the_list_holds_names_in_byte_order() {
    assert!(listed_names("# A comment.\n\nA\nB\na\n").is_ok());
    assert!(listed_names("b\na\n").unwrap_err().contains("byte order"));
    assert!(listed_names("a\na\n").unwrap_err().contains("byte order"));
    assert!(listed_names("a b\n").unwrap_err().contains("not a name"));
    assert!(listed_names("1a\n").unwrap_err().contains("not a name"));
}

// Every public enum under `src/` is listed with the file that declares it,
// and each is `#[non_exhaustive]` except the closed case analyses that the
// public API conventions list, which are `ZeroTest` alone.
#[test]
fn every_public_enum_is_listed_and_non_exhaustive_but_the_exceptions() {
    let files = source_files();
    assert!(
        files
            .iter()
            .any(|(file, _)| file == "src/number/integer.rs")
    );
    assert_eq!(compare_enums(&files, ENUMS).unwrap(), 50);
    let exceptions: Vec<String> = listed_enums(ENUMS)
        .unwrap()
        .into_iter()
        .filter(|(_, exhaustive)| *exhaustive)
        .map(|((name, _), _)| name)
        .collect();
    assert_eq!(exceptions, EXCEPTIONS);
}

// A public enum that the list does not name fails the comparison, and so do
// a listed enum that is no longer public, a listed enum without
// `#[non_exhaustive]`, an exception that is marked and an exhaustive enum
// that is not an exception.
#[test]
fn an_unlisted_public_enum_fails_the_comparison() {
    let files = source_files();
    let changed = |file: &str, from: &str, to: &str| -> Vec<(String, String)> {
        let mut changed = files.clone();
        let (_, source) = changed.iter_mut().find(|(path, _)| path == file).unwrap();
        assert_eq!(source.matches(from).count(), 1, "{file}: {from}");
        *source = source.replace(from, to);
        changed
    };
    let truth = "#[non_exhaustive]\npub enum Truth {";

    let added = changed(
        "src/shared.rs",
        truth,
        "#[non_exhaustive]\npub enum Extra {\n    One,\n}\n\n#[non_exhaustive]\npub enum Truth {",
    );
    let error = compare_enums(&added, ENUMS).unwrap_err();
    assert!(
        error.contains("not in api/public-enums.txt: [(\"Extra\", \"src/shared.rs\")];"),
        "{error}"
    );
    assert!(error.ends_with("listed but not declared: []"), "{error}");

    let restricted = changed(
        "src/shared.rs",
        truth,
        "#[non_exhaustive]\npub(crate) enum Truth {",
    );
    let error = compare_enums(&restricted, ENUMS).unwrap_err();
    assert!(
        error.ends_with("listed but not declared: [(\"Truth\", \"src/shared.rs\")]"),
        "{error}"
    );

    let exhaustive = changed("src/shared.rs", truth, "pub enum Truth {");
    let error = compare_enums(&exhaustive, ENUMS).unwrap_err();
    assert_eq!(error, "`Truth` in src/shared.rs is not #[non_exhaustive]");

    let marked = changed(
        "src/coefficient.rs",
        "pub enum ZeroTest<U> {",
        "#[non_exhaustive]\npub enum ZeroTest<U> {",
    );
    let error = compare_enums(&marked, ENUMS).unwrap_err();
    assert_eq!(
        error,
        "`ZeroTest` in src/coefficient.rs is listed as exhaustive but is #[non_exhaustive]"
    );

    let list = ENUMS.replace(
        "\nTruth src/shared.rs\n",
        "\nTruth src/shared.rs exhaustive\n",
    );
    assert_ne!(list, ENUMS);
    let error = compare_enums(&exhaustive, &list).unwrap_err();
    assert_eq!(
        error,
        "`Truth` in src/shared.rs is listed as exhaustive but is not an exception"
    );
}

// The enum scan finds public enums at any depth with the attributes before
// them, and skips restricted enums, inner attributes, other items, comments
// and literals; the list holds entries in byte order without repetitions.
#[test]
fn the_enum_scan_reads_every_public_enum_and_its_attributes() {
    let source = r##"
#![non_exhaustive]
pub enum Open {}
// pub enum InAComment {}
/* pub enum InABlockComment {} */
const TEXT: &str = "pub enum InAString {}";
#[derive(Clone)]
#[non_exhaustive]
#[doc = "pub enum InAnAttribute"]
pub enum Marked<T> { Value(T) }
#[non_exhaustive]
pub struct Record;
pub enum AfterARecord {}
#[cfg_attr(test, non_exhaustive)]
pub enum Conditional {}
#[non_exhaustive]
pub(crate) enum Restricted {}
pub(super) enum Other {}
mod inner {
    #[non_exhaustive]
    pub enum Nested {}
}
fn body() { let r#type = 1; }
"##;
    assert_eq!(
        public_enums(source).unwrap(),
        [
            ("Open".to_owned(), false),
            ("Marked".to_owned(), true),
            ("AfterARecord".to_owned(), false),
            ("Conditional".to_owned(), false),
            ("Nested".to_owned(), true),
        ]
    );
    assert!(
        listed_enums("# A comment.\n\nA src/a.rs\nA src/b.rs\nB src/a.rs exhaustive\n").is_ok()
    );
    assert!(
        listed_enums("B src/a.rs\nA src/a.rs\n")
            .unwrap_err()
            .contains("byte order")
    );
    assert!(
        listed_enums("A src/a.rs\nA src/a.rs\n")
            .unwrap_err()
            .contains("byte order")
    );
    assert!(
        listed_enums("A src/a.rs closed\n")
            .unwrap_err()
            .contains("optional")
    );
    assert!(listed_enums("A\n").unwrap_err().contains("optional"));
    assert!(
        listed_enums("1A src/a.rs\n")
            .unwrap_err()
            .contains("not a name")
    );
    assert!(
        listed_enums("A tests/a.rs\n")
            .unwrap_err()
            .contains("under src/")
    );
}

// The options of the command-line program are read in one function.
#[test]
fn one_function_of_the_program_reads_the_options() {
    assert_eq!(option_function(&source_files()).unwrap(), "invocation");
}

// A second place with an option name fails the check, in the program or in
// the library and whatever item it is in, and so does an option that the
// function no longer names or that `OPTIONS` does not list. A name with `=` after
// it, the prefix of a parser of `--work=5`, counts as the name, and so do an
// option that the program does not have, `--` alone and a format that starts with
// it and a placeholder. Test code, comments and texts with white space, such as
// messages and usage texts, do not count.
#[test]
fn a_second_place_with_an_option_name_fails_the_check() {
    // One file of the program and one of the library stand for all.
    let mut files = source_files();
    files.retain(|(path, _)| path == "src/main.rs" || path == "src/command.rs");
    assert_eq!(option_function(&files).unwrap(), "invocation");
    let with = |file: &str, addition: &str| -> Result<String, String> {
        let mut changed = files.clone();
        let (_, source) = changed.iter_mut().find(|(path, _)| path == file).unwrap();
        source.push_str(addition);
        option_function(&changed)
    };
    for option in OPTIONS {
        for addition in [
            format!("\nfn second(text: &str) -> bool {{ text == \"{option}\" }}\n"),
            format!("\nfn second(text: &str) -> bool {{ text.starts_with(\"{option}=\") }}\n"),
        ] {
            for file in ["src/main.rs", "src/command.rs"] {
                let error = with(file, &addition).unwrap_err();
                assert!(error.contains("fn second"), "{file} {addition}: {error}");
            }
        }
    }
    for addition in [
        "\nfn second(text: &str) -> bool { text.strip_prefix(\"--\") == Some(\"work\") }\n",
        "\nfn second(text: &[u8]) -> bool { text.strip_prefix(b\"--\") == Some(b\"work\") }\n",
        "\nfn second(text: &str) -> bool { text == concat!(\"--\", \"work\") }\n",
        "\nfn second(text: &str, name: &str) -> bool { text == format!(\"--{name}\") }\n",
        "\nfn second(text: &str, name: &str) -> bool { text == format!(\"--{}\", name) }\n",
        "\nfn second(text: &str) -> bool { text == \"--seed\" }\n",
        "\nfn second(text: &str) -> bool { text.starts_with(\"--seed=\") }\n",
        "\nfn second(text: &str) -> bool { text.starts_with(\"--wor\") }\n",
    ] {
        for file in ["src/main.rs", "src/command.rs"] {
            let error = with(file, addition).unwrap_err();
            assert!(error.contains("fn second"), "{file} {addition}: {error}");
        }
    }
    for addition in [
        "\nconst WORK: &str = \"--work\";\n",
        "\nstatic NAMES: [&str; 1] = [r#\"--var\"#];\n",
        "\nimpl Reply { fn is(text: &[u8]) -> bool { text == b\"-h\" } }\n",
        "\npub(crate) const fn second() -> &'static str { \"--limits\" }\n",
        "\n#[cfg(not(test))]\nfn second() -> &'static str { \"--deadline\" }\n",
        "\nconst WORK: &str = \"--limits=work=\";\n",
        "\nstatic NAMES: [&[u8]; 1] = [br#\"--var=\"#];\n",
    ] {
        assert!(with("src/main.rs", addition).is_err(), "{addition}");
    }
    for addition in [
        "\n#[cfg(test)]\nfn second() -> &'static str { \"--work\" }\n",
        "\n// \"--work\"\n/* \"--var\" */\n",
        "\nconst PROBLEM: &str = \"--work needs a value\";\n",
        "\nconst PROBLEM: &str = \"write --work 5, not --work=5\";\n",
        "\nconst USAGE: &str = \"Usage: kalyx --work=N\\n  --work N  a limit\";\n",
        "\n#[cfg(test)]\nfn second() -> &'static str { \"--work=\" }\n",
        "\n#[cfg(test)]\nfn second() -> &'static str { \"--\" }\n",
        "\nfn second(name: &str) -> String { format!(\"write --{name}, not -- alone\") }\n",
        "\nfn second(n: &str) -> String { format!(\"--{n} needs a value\") }\n",
        "\nconst RULES: [&str; 3] = [\"-\", \"---\", \"-- \"];\n",
    ] {
        assert_eq!(
            with("src/main.rs", addition).unwrap(),
            "invocation",
            "{addition}"
        );
    }

    let replaced = |from: &str, to: &str| -> Result<String, String> {
        let mut changed = files.clone();
        let (_, source) = changed
            .iter_mut()
            .find(|(path, _)| path == "src/main.rs")
            .unwrap();
        assert_eq!(source.matches(from).count(), 1, "{from}");
        *source = source.replace(from, to);
        option_function(&changed)
    };
    // The same function may read more forms of an option.
    assert_eq!(
        replaced("\"--work\" =>", "\"--work\" | \"--work=\" =>").unwrap(),
        "invocation"
    );
    // An option that it reads without `OPTIONS` listing it fails the check.
    let error = replaced("\"--work\" =>", "\"--seed\" => {}\n\"--work\" =>").unwrap_err();
    assert!(error.contains("--seed"), "{error}");
    // So does an option that the caller of the function reads.
    let error = replaced(
        "match invocation(arguments) {",
        "if arguments.first().is_some_and(|a| a == \"--seed\") { return 0; }\n\
         match invocation(arguments) {",
    )
    .unwrap_err();
    assert!(error.contains("fn run"), "{error}");

    let mut renamed = files.clone();
    let (_, source) = renamed
        .iter_mut()
        .find(|(path, _)| path == "src/main.rs")
        .unwrap();
    *source = source.replace("\"--deadline\"", "\"--timeout\"");
    assert!(option_function(&renamed).is_err());
}

// Only `main` reads the arguments of the process.
#[test]
fn main_alone_reads_the_arguments_of_the_process() {
    only_main_reads_the_arguments(&source_files()).unwrap();
}

// A second place that reads the arguments of the process fails the check, by
// an import, a renamed import or a full path, and so does a program whose
// `main` no longer reads them; test code, comments, texts and other things
// named `args` do not count.
#[test]
fn a_second_place_that_reads_the_arguments_fails_the_check() {
    let mut files = source_files();
    files.retain(|(path, _)| path == "src/main.rs" || path == "src/command.rs");
    only_main_reads_the_arguments(&files).unwrap();
    let with = |file: &str, addition: &str| -> Result<(), String> {
        let mut changed = files.clone();
        let (_, source) = changed.iter_mut().find(|(path, _)| path == file).unwrap();
        source.push_str(addition);
        only_main_reads_the_arguments(&changed)
    };
    for addition in [
        "\nfn second() -> usize { args_os().count() }\n",
        "\nfn second() -> usize { std::env::args_os().count() }\n",
        "\nfn second() -> usize { ::std::env::args().count() }\n",
        "\nfn second() -> usize { args().count() }\n",
        "\nfn second() -> usize { let read = std::env::args; read().count() }\n",
        "\nfn second() -> usize { use std::env::args as read; read().count() }\n",
        "\nfn second() -> usize { use std::env as e; e::args().count() }\n",
    ] {
        for file in ["src/main.rs", "src/command.rs"] {
            let error = with(file, addition).unwrap_err();
            assert!(
                error.contains(&format!("{file}: fn second")),
                "{file} {addition}: {error}"
            );
        }
    }
    for addition in [
        "\nuse std::env::args;\n",
        "\nuse std::env::args_os as read;\n",
        "\nuse std::{env::{self, args as read}, fmt};\n",
        "\npub(crate) use std::env::{args_os};\n",
        "\nuse std::env::*;\n",
        "\nconst READ: fn() -> std::env::Args = std::env::args;\n",
        "\nmod inner { pub fn main() -> usize { std::env::args_os().count() } }\n",
        "\nimpl Reply { fn read() -> usize { std::env::args().count() } }\n",
        "\nmacro_rules! read { () => { std::env::args_os() }; }\n",
        "\n#[cfg(not(test))]\nfn second() -> usize { std::env::args_os().count() }\n",
    ] {
        for file in ["src/main.rs", "src/command.rs"] {
            assert!(with(file, addition).is_err(), "{file} {addition}");
        }
    }
    // The import that the program has is allowed in the program alone.
    assert!(with("src/command.rs", "\nuse std::env::args_os;\n").is_err());
    for addition in [
        "\n#[cfg(test)]\nfn second() -> usize { std::env::args_os().count() }\n",
        "\n// std::env::args_os()\n/* std::env::args() */\n",
        "\nconst TEXT: &str = \"std::env::args_os()\";\n",
        "\nfn second(args: &[u8]) -> usize { let call = Call { args: args }; call.args().len() }\n",
        "\nuse crate::args::Call;\n",
        "\nimpl Reply { fn args(&self) -> usize { 0 } }\n",
    ] {
        for file in ["src/main.rs", "src/command.rs"] {
            assert_eq!(with(file, addition), Ok(()), "{file} {addition}");
        }
    }

    let mut unread = files.clone();
    let (_, source) = unread
        .iter_mut()
        .find(|(path, _)| path == "src/main.rs")
        .unwrap();
    let read = "args_os().skip(1).collect()";
    assert_eq!(source.matches(read).count(), 1);
    *source = source.replace(read, "Vec::new()");
    assert!(only_main_reads_the_arguments(&unread).is_err());
}

// The sequences that tests draw their inputs from are compiled by tests alone.
#[test]
fn no_generator_of_the_tests_is_in_the_library() {
    let files = source_files();
    let (found, read) = generators(&files).unwrap();
    assert_eq!(found, []);
    // Both files with tests and files without were told apart.
    let modules = test_modules(&files).unwrap();
    for module in [
        "src/random/tests",
        "src/session/tests",
        "src/number/integer_tests",
    ] {
        assert!(modules.iter().any(|name| name == module), "{module}");
    }
    assert!(
        read > 100 && read < files.len(),
        "{read} of {}",
        files.len()
    );
    assert!(files.iter().any(|(file, _)| file == "src/random/chacha.rs"));
}

// Each constant is found in a function, a constant, an inline module and the
// file of a module, in another base and with a type, and a constant in an item
// or a module that only tests compile is not. The quarter round of ChaCha20 has
// none of them.
#[test]
fn a_generator_of_the_tests_in_the_library_fails_the_check() {
    let quarter_round = "fn quarter(mut a: u32, b: u32, mut d: u32) -> u32 {\n\
                         a = a.wrapping_add(b); d = (d ^ a).rotate_left(16); d }\n\
                         const WORD: u32 = 0x6170_7865;\n";
    let file = |name: &str, source: &str| (name.to_owned(), source.to_owned());
    let with = |source: &str| {
        let root = format!("{quarter_round}mod part;\n#[cfg(test)]\nmod tests;\n");
        let files = [
            file("src/lib.rs", &root),
            file("src/part.rs", source),
            file("src/tests.rs", "const M: u64 = 0x9E3779B97F4A7C15;"),
            file("src/tests/inner.rs", "const M: u64 = 0x9E3779B97F4A7C15;"),
        ];
        generators(&files).unwrap()
    };
    assert_eq!(with(quarter_round), (Vec::new(), 2));
    for constant in GENERATOR_CONSTANTS {
        let spellings = [
            format!("{constant}"),
            format!("{constant}_u64"),
            format!("{constant:#x}"),
            format!("{constant:#X}").replace("0X", "0x"),
            format!("{constant:#b}u64"),
            format!(
                "{}_{}",
                constant / 1_000,
                format_args!("{:03}", constant % 1_000)
            ),
        ];
        for text in spellings {
            let declared = format!("const M: u64 = {text};");
            let used = format!("fn next(x: u64) -> u64 {{ x.wrapping_mul({text}) }}");
            for source in [
                declared.clone(),
                used.clone(),
                format!("mod inner {{ {used} }}"),
                format!("#[must_use]\npub {used}"),
            ] {
                let expected = vec![("src/part.rs".to_owned(), constant)];
                assert_eq!(with(&source), (expected, 2), "{source}");
            }
            for source in [
                format!("#[cfg(test)]\n{declared}"),
                format!("#[cfg(test)]\nmod inner {{ {used} }}"),
                format!("// {text}\nconst M: &str = \"{text}\";"),
            ] {
                assert_eq!(with(&source), (Vec::new(), 2), "{source}");
            }
        }
    }
}
