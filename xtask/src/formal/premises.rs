//! The premises of the proof targets and their two checks.
//!
//! A target that reaches a function which another target proves can take what
//! that target proves as a hypothesis: its premise, a proposition of the
//! statement side, restates the statement of the other target's theorem over
//! its own generated types, in a module with copies of the definitions of
//! the other target that the statement reaches. A definition that it cannot
//! state is a parameter of the premise instead.
//!
//! [`problems`] compares each premise with what it restates, from the text of
//! the hand-written modules alone, in `cargo xtask formal check` and in the
//! unit [`UNIT`] of the gate. The type of a theorem is its statement, a
//! constant that `statements.json` names, so the body of the premise must be
//! that of the statement; each copy must be the text of its original, a whole
//! declaration up to the next top-level command; the copies and the
//! parameters must be exactly the definitions of the other target that the
//! statement reaches, directly or through other copies; and no other
//! declaration of a module that only one side imports may carry a name that
//! a name of the premise, the statement, a copy or an original could resolve
//! to. The premise, the statement, the copies and the originals must begin at
//! the first column; the last rule also sees indented declarations.
//!
//! The last rule takes a name for every declaration that ends with it,
//! whatever namespaces are open, so it can refuse a faithful premise. Only
//! what one side imports and the other does not counts, so the module of the
//! premise should import the hand-written modules that the statement reaches
//! outside the other target, no fewer and no more. What the check cannot
//! read, it refuses.
//!
//! The text does not show how Lean resolves a name through `open`, a module
//! that both sides import, a library or generated code, or from a type, as in
//! `x.f` and `.f`; what `variable`, `universe` and the options of a file add
//! to a declaration; notations, also where the token of one ends with a letter
//! right before a name, as in `→oa`, macros, attributes and instances, with a
//! name or without; the constructors and fields of a type, and the names that
//! commands other than declarations add; nor how the parameters are bound,
//! but for their names.
//!
//! The second check reads what Lean made of both. Each of the two targets
//! prints its side in its own stage once its audit passed ([`print()`]), and
//! [`compared`] requires the same terms of both, in the merge of the parts of
//! the gate or in a run that judges both. It finds whatever of these changes
//! a term; an implicit parameter is the same to it as an explicit one. Each
//! stage builds the hand-written modules itself, so also a constant of one
//! that both sides import is compared by its type and its definition, and only
//! one of a library, which all stages share, by its name and its module. Both
//! targets are extracted from one commit, so it takes a name that Aeneas gives
//! in both for one Rust item, and compares generated functions by their types
//! alone.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use serde_json::{Value, json};

use super::guard::{self, State, Statement};
use super::lean::{self, Token};
use super::outcome::{Class, Site, word};
use super::receipt::{PremiseSide, Printed};
use super::registry::{self, Premise, Target};
use super::run::{Gate, Request};
use super::{Layout, base, qualify};

/// The unit of the premises, in the base round of the qualification job and
/// of a run without a part.
pub const UNIT: &str = "premises";

/// The text of each hand-written module, by its name.
pub type Modules = BTreeMap<String, String>;

/// Modifiers that may precede the keyword of a command.
const MODIFIERS: &str =
    "private protected noncomputable partial unsafe nonrec scoped local public meta";

/// Keywords that declare a name.
const DECLARATIONS: &str =
    "def theorem lemma abbrev structure inductive coinductive class instance opaque axiom alias";

/// Further keywords that begin a top-level command and no term.
const COMMANDS: &str = "example namespace section end variable universe attribute mutual notation infix infixl infixr prefix postfix macro macro_rules syntax elab elab_rules initialize builtin_initialize add_decl_doc export import";

/// Keywords that give the declarations after them another namespace.
const SCOPES: &str = "namespace section mutual end with_weak_namespace";

/// Whether `word` is one of `words`, which spaces separate.
fn among(words: &str, word: &str) -> bool {
    words.split(' ').any(|other| other == word)
}

/// Whether Lean counts `c`, which is no ASCII character, to a name. The
/// tokens count every letter and digit of Unicode, which is more, but not a
/// character of these ranges that is neither, such as `™`.
fn letter(c: char) -> bool {
    matches!(c, '\u{391}'..='\u{3fb}' | '\u{1f00}'..='\u{1ffe}' | '\u{2080}'..='\u{2089}'
        | '\u{2090}'..='\u{209c}' | '\u{2100}'..='\u{214f}' | '\u{1d49c}'..='\u{1d59f}')
}

/// Whether Lean may read other tokens in `line` than `lean.rs`: a token that
/// ends with `-`, `/` or `'` before what then looks like a comment or a
/// character, as in `//-1` or `]'a'`; a character that is the end of a line;
/// a raw string beside a number; or a name in guillemets beside another token
/// without a space.
fn misread(line: &str) -> bool {
    let part = |c: char| c.is_alphanumeric() || "_'!?«»".contains(c);
    let other = |c: char| !c.is_ascii() && c != '⟨';
    let ends = |c: char| "]'#".contains(c) || other(c);
    let odd = |four: &[char]| match four {
        ['/' | '\\', '/', '-', _] | ['<', '-', '-', _] => true,
        [before, '\'', '\\', _] | [before, '\'', _, '\''] => ends(*before),
        [before, 'r', '"' | '#', _] => other(*before) || before.is_ascii_digit(),
        [before, '«', ..] => part(*before),
        [_, '»', after, _] => part(*after),
        _ => false,
    };
    let padded = Vec::from_iter(format!(" {line}   ").chars());
    line.starts_with('\'') || padded.windows(4).any(odd)
}

/// Whether `name` ends with a keyword that Lean reads apart from the number,
/// the field or the letter of no name before it, as in `2def` or `x.1end`, or
/// has in guillemets a dot, which [`identifiers`] would take to divide it, or
/// a parenthesis, a brace or [`MARK`], which [`bare`] does not keep.
fn joined(name: &str) -> bool {
    let digit = |c: char| c.is_ascii_hexdigit() || c == '_';
    let numeral = (name.strip_prefix("0x")).is_some_and(|rest| rest.chars().all(digit));
    let mut keywords = DECLARATIONS.split(' ').chain(SCOPES.split(' '));
    let apart = |rest: &str| {
        let part = rest.rsplit('.').next().unwrap_or(rest);
        part.starts_with(|c: char| c.is_ascii_digit())
            || rest.ends_with(|c: char| !c.is_ascii() && !letter(c))
    };
    let lost =
        |part: &str| (part.split('»').next()).is_some_and(|p| p.contains(['.', '(', ')', MARK]));
    let lost = name.split('«').skip(1).any(lost);
    lost || !numeral && keywords.any(|word| name.strip_suffix(word).is_some_and(apart))
}

/// The character that [`read`] puts before each line.
const MARK: char = '\u{1}';

/// `name` without its guillemets, and as [`read`] leaves it.
fn bare(name: &str) -> String {
    let name = name.replace(['«', '»', MARK], "");
    name.replace('{', "(").replace('}', ")")
}

/// The brackets that `token` opens, less those that it closes.
fn opened(token: &Token) -> i32 {
    match token {
        Token::Symbol('(' | '[') => 1,
        Token::Symbol(')' | ']') => -1,
        _ => 0,
    }
}

/// The tokens of the Lean file `text`, with parentheses for its braces and
/// nothing of what its strings hold, and the lines that begin outside its
/// comments and strings.
fn read(text: &str) -> (Vec<(usize, Token)>, BTreeSet<usize>) {
    // Without braces no part of a string is read as code, and the mark of a
    // line is a token only where the line begins outside of both.
    let marked = String::from_iter(text.lines().map(|line| format!("{MARK}{line}\n")));
    let mut tokens = lean::tokens(&marked.replace('{', "(").replace('}', ")"));
    let mark = |(_, token): &(usize, Token)| *token == Token::Symbol(MARK);
    let lines = BTreeSet::from_iter(tokens.iter().filter(|t| mark(t)).map(|(line, _)| *line));
    tokens.retain(|token| !mark(token));
    (tokens, lines)
}

/// A declaration of a Lean file: the namespace that it is written in and its
/// name there, whether it is private, and, when it begins at the first
/// column, its text with its documentation comment, its attributes, its
/// modifiers and the lines `open … in` and `set_option … in` before it, and
/// its code from the line of its keyword on. Both end before the next line
/// at which a command certainly begins, without the blank lines and line
/// comments before that; anything else belongs to the declaration.
#[derive(Debug, Default)]
struct Declaration {
    namespace: String,
    name: String,
    private: bool,
    text: String,
    code: String,
}

impl Declaration {
    /// The full name of `name` in the namespace of the declaration.
    fn full(&self, name: &str) -> String {
        match name.strip_prefix("_root_.") {
            Some(name) => name.to_string(),
            None => [self.namespace.as_str(), name]
                .join(".")
                .trim_start_matches('.')
                .to_string(),
        }
    }

    /// The parameters and the body of the declaration of a proposition,
    /// `def name parameters : Prop := body`, with no comment before the body
    /// and no line `… in` before the declaration.
    fn proposition(&self) -> Option<(Vec<String>, &str)> {
        let before = lean::tokens(self.text.strip_suffix(&self.code)?);
        let within = Token::Name("in".to_string());
        if before.iter().any(|(_, token)| *token == within) {
            return None;
        }
        let rest = self.code.strip_prefix("def ")?.trim_start();
        let (binders, body) = rest.strip_prefix(&self.name)?.split_once(":=")?;
        let comment = binders.contains("--") || binders.contains("/-");
        let binders = binders.trim_end().strip_suffix("Prop")?.trim_end();
        let binders = binders.strip_suffix(':').filter(|_| !comment)?;
        Some((bound(binders), body))
    }
}

/// The declarations of the Lean file `text`, from its `tokens` and `starts`,
/// its lines that begin outside comments and strings ([`read`]), and the
/// first line, if any, with something that could give one another name: what
/// Lean may read as other tokens ([`misread`], [`joined`]), a letter that the
/// tokens leave out of a name, or the beginning or the end of a scope that
/// begins no line, as in a quotation, or closes no open scope.
fn declarations(
    text: &str,
    tokens: &[(usize, Token)],
    starts: &BTreeSet<usize>,
) -> (Vec<Declaration>, Option<usize>) {
    let lines = Vec::from_iter(text.lines());
    let symbol = |i: usize, c: char| tokens.get(i).is_some_and(|t| t.1 == Token::Symbol(c));
    // The name or the keyword `i`, unless it is a field, after one dot.
    let field = |i: usize| i > 0 && symbol(i - 1, '.') && (i < 2 || !symbol(i - 2, '.'));
    let word = |i: usize| match tokens.get(i) {
        Some((_, Token::Name(word))) if !field(i) => word.as_str(),
        _ => "",
    };
    let first = |i: usize| i == 0 || tokens[i - 1].0 < tokens[i].0;
    // The token after the bracket that closes the one at `i`.
    let closed = |i: usize| {
        let mut depth = 0;
        let closes = |(_, token): &(usize, Token)| {
            depth += opened(token);
            depth == 0
        };
        i + 1 + tokens[i..].iter().position(closes).unwrap_or(tokens.len())
    };
    // The token after the documentation comment, the attributes, the
    // modifiers and the lines `open … in` and `set_option … in` from `i` on.
    let head = |mut i: usize| {
        while let Some((line, token)) = tokens.get(i) {
            let next = i + tokens[i..].partition_point(|other| other.0 == *line);
            i = match token {
                Token::Doc if !lines[line - 1].starts_with("/-!") => i + 1,
                Token::Symbol('@') if symbol(i + 1, '[') => closed(i + 1),
                _ if among(MODIFIERS, word(i)) => i + 1,
                _ if among("open set_option", word(i)) && word(next - 1) == "in" => next,
                _ => break,
            };
        }
        i
    };
    // Whether each token is outside all brackets, those of a quotation too.
    let outside = tokens.iter().scan(0, |depth, (_, token)| {
        *depth += opened(token);
        Some(*depth == 0)
    });
    let outside = Vec::from_iter(outside);
    // The first token of each line at which a command certainly begins. A
    // line that a term or a field goes on with may also begin with a comment,
    // a modifier, `open … in`, `#` or any other name.
    let command = |i: &usize| {
        let (line, text) = (tokens[*i].0, lines[tokens[*i].0 - 1]);
        let begins = first(*i) && outside[*i] && starts.contains(&line);
        let begins = begins && !text.starts_with(char::is_whitespace);
        let keyword = |words: &&str| among(words, word(head(*i)));
        begins && (text.starts_with("/-!") || [DECLARATIONS, COMMANDS].iter().any(keyword))
    };
    let commands = Vec::from_iter((0..tokens.len()).filter(command));
    // The text and the code of the declaration whose keyword is the token
    // `i`. The line of the keyword must itself begin the declaration or go on
    // with it, or its start is not known to be code; and no other prefix that
    // ends with `in` may come before it.
    let text_of = |i: usize| {
        let at = commands.partition_point(|command| *command <= i);
        let mine = |at: &usize| head(commands[*at]) == i;
        let last = at.checked_sub(1).filter(mine)?;
        let from = commands[(0..=last).rev().take_while(mine).last()?];
        if tokens[commands[last]].0 != tokens[i].0 || (from > 0 && word(from - 1) == "in") {
            return None;
        }
        let next = (commands.get(at)).map_or(lines.len() + 1, |next| tokens[*next].0);
        let blank = |line: &str| line.is_empty() || line.starts_with("--");
        let holds = |line: &usize| !(starts.contains(line) && blank(lines[line - 1].trim()));
        let end = (tokens[i].0..next).rev().find(holds)?;
        let part = |i: usize| lines[tokens[i].0 - 1..end].join("\n");
        Some((part(from), part(i)))
    };
    // The names of the open scopes, each with whether it is a namespace.
    let (mut scopes, mut found) = (Vec::<(&str, bool)>::new(), Vec::new());
    let mut unread = (lines.iter())
        .position(|line| misread(line))
        .map(|at| at + 1);
    let mut start = 0;
    for (i, (line, token)) in tokens.iter().enumerate() {
        start = if first(i) { i } else { start };
        let other = match token {
            Token::Symbol(c) => letter(*c),
            Token::Name(name) => joined(name),
            _ => false,
        };
        unread = unread.or(other.then_some(*line));
        match word(i) {
            scope if among(SCOPES, scope) => {
                // Its name, on its line but for that of a namespace.
                let on = tokens.get(i + 1).is_some_and(|next| next.0 == *line);
                let named = on || scope == "namespace";
                let name = if named { word(i + 1) } else { "" };
                let names = name.split('.');
                let mut read = head(start) == i && outside[i] && scope != "with_weak_namespace";
                if scope == "end" {
                    let left = scopes.len().saturating_sub(names.clone().count());
                    read &= names.eq(scopes[left..].iter().map(|scope| scope.0));
                    scopes.truncate(left);
                } else {
                    scopes.extend(names.map(|name| (name, scope == "namespace")));
                }
                unread = unread.or((!read).then_some(*line));
            }
            keyword if among(DECLARATIONS, keyword) => {
                let priority = symbol(i + 1, '(') && word(i + 2) == "priority";
                let at = if priority { closed(i + 1) } else { i + 1 };
                let name = word(at).trim_end_matches('.');
                let modifiers = (0..i).rev().take_while(|j| among(MODIFIERS, word(*j)));
                let from = modifiers.last().unwrap_or(i);
                // An attribute, the first word of `class inductive`, an
                // instance without a name and `deriving instance` declare none.
                let digit = name.starts_with(|c: char| c.is_ascii_digit());
                let before = |c: char| from > 0 && symbol(from - 1, c);
                let other = before('[') || before(',') || (i > 0 && word(i - 1) == "deriving");
                if name.is_empty() || digit || other || among(DECLARATIONS, name) {
                    continue;
                }
                let (text, code) = text_of(i).unwrap_or_default();
                let namespace = scopes.iter().filter(|scope| scope.1).map(|scope| scope.0);
                let namespace = Vec::from_iter(namespace).join(".");
                found.push(Declaration {
                    namespace: bare(&namespace),
                    name: bare(name),
                    private: (from..i).any(|i| word(i) == "private"),
                    text,
                    code,
                });
            }
            _ => {}
        }
    }
    (found, unread)
}

/// The names that `binders` bind: those of each bracketed group before its
/// colon, also in `{{a : A}}`, and the bare names outside every group.
fn bound(binders: &str) -> Vec<String> {
    // Lean's tokens leave out `}`, which may end a part of a string.
    let binders = binders.replace(['{', '⦃'], "(").replace(['}', '⦄'], ")");
    let (mut names, mut depth, mut typed) = (Vec::new(), 0, false);
    for (_, token) in lean::tokens(&binders) {
        match token {
            Token::Symbol('(' | '[') => (depth, typed) = (depth + 1, typed && depth > 0),
            Token::Symbol(')' | ']') => depth -= 1,
            Token::Symbol(':') if depth > 0 => typed = true,
            Token::Name(name) if depth == 0 || !typed => names.push(name),
            _ => {}
        }
    }
    names
}

/// `body` with its white space collapsed, unless that could change it: it
/// has a line comment, a string, a character or a name with white space, or
/// a brace, an alternative or a keyword of a term that a line break may end.
fn normalized(body: &str) -> String {
    let collapsed = Vec::from_iter(body.split_whitespace()).join(" ");
    let kept = [
        "--", "\"", "' '", "«", "{", "|", "let", "have", "suffices", "assert!", "dbg", "by ", "do ",
    ];
    match kept.iter().any(|text| collapsed.contains(text)) {
        true => body.trim().to_string(),
        false => collapsed,
    }
}

/// The names in the Lean text `code`, but numerals: a name `.x` that refers
/// to `x` in the namespace of its expected type keeps its dot. A name with a
/// letter that Lean does not count to it, as `sᶜ`, is there with its parts,
/// each also without what may end the token before it, as in `⁻¹'s`.
fn identifiers(code: &str) -> BTreeSet<String> {
    let (mut names, mut dots) = (BTreeSet::new(), 0);
    for (_, token) in lean::tokens(code) {
        if let Token::Name(name) = &token {
            for (at, part) in name.split("..").enumerate() {
                let part = part.trim_matches('.');
                if part.starts_with(|c: char| c.is_ascii_digit()) {
                    continue;
                }
                let part = bare(part);
                let part = part.trim_start_matches("_root_.");
                let parts = part.split(|c: char| !c.is_ascii() && !letter(c));
                let dot = [".", ""][usize::from(at > 0 || dots != 1)];
                let ends = |c: char| matches!(c, '\'' | '!' | '?' | '\u{2080}'..='\u{209c}');
                let named =
                    (parts.chain([part])).flat_map(|part| [part, part.trim_start_matches(ends)]);
                let named = named.filter(|part| !part.is_empty());
                names.extend(named.map(|part| format!("{dot}{part}")));
            }
        }
        dots = if token == Token::Symbol('.') {
            dots + 1
        } else {
            0
        };
    }
    names
}

/// Whether the declaration `full` may be what the name `token`, one of the
/// names `tokens` of one side, refers to. A name `.x` refers to `x` in the
/// namespace of its expected type, so only a declaration `T.x` for a type `T`
/// that another of the names may refer to qualifies.
fn may_refer(full: &str, token: &str, tokens: &BTreeSet<String>) -> bool {
    let Some(field) = token.strip_prefix('.') else {
        return may_name(full, token);
    };
    let namespace = full
        .strip_suffix(field)
        .and_then(|rest| rest.strip_suffix('.'));
    let mut types = tokens.iter().filter(|other| !other.starts_with('.'));
    namespace.is_some_and(|namespace| types.any(|other| may_name(namespace, other)))
}

/// Whether the declaration `full` may be what the name `token` refers to:
/// `token`, or a prefix of it up to a dot, is `full` or a suffix of it after
/// a dot, as Lean resolves a name through the current and the opened
/// namespaces.
fn may_name(full: &str, token: &str) -> bool {
    let prefixes = token.match_indices('.').map(|(at, _)| &token[..at]);
    prefixes.chain([token]).any(|prefix| {
        let rest = full.strip_suffix(prefix);
        rest.is_some_and(|rest| rest.is_empty() || rest.ends_with('.'))
    })
}

/// The declarations of the hand-written modules, each with its module and
/// its full name, the first of each full name, and the imports of each
/// module.
#[derive(Default)]
struct Index<'a> {
    all: Vec<(&'a str, String, Declaration)>,
    first: BTreeMap<String, usize>,
    imports: BTreeMap<String, Vec<String>>,
}

impl<'a> Index<'a> {
    /// The index of `modules`, and a problem for each name declared twice,
    /// but by two private declarations of two modules, since a name does not
    /// tell its module, and for each module that [`declarations`] does not
    /// read.
    fn new(modules: &'a Modules) -> (Self, Vec<String>) {
        let (mut index, mut problems) = (Index::default(), Vec::new());
        for (module, text) in modules {
            let (tokens, starts) = read(text);
            let imports = guard::header_imports(&tokens).1;
            index.imports.insert(module.clone(), imports);
            let (declarations, unread) = declarations(text, &tokens, &starts);
            problems.extend(unread.map(|line| {
                format!("line {line} of {module} may change a name in a way that this check does not read")
            }));
            for declaration in declarations {
                let (at, full) = (index.all.len(), declaration.full(&declaration.name));
                let first = *index.first.entry(full.clone()).or_insert(at);
                index.all.push((module, full, declaration));
                let [(one, full, a), (_, _, b)] = [&index.all[first], &index.all[at]];
                let apart = a.private && b.private && *one != module;
                if first != at && !apart {
                    problems.push(format!(
                        "{full} is declared twice, in {one} and in {module}"
                    ));
                }
            }
        }
        (index, problems)
    }

    /// The module that declares `full`, no private name, and its declaration.
    fn find(&self, full: &str) -> Option<(&'a str, &Declaration)> {
        let (module, _, declaration) = &self.all[*self.first.get(full)?];
        (!declaration.private).then_some((module, declaration))
    }

    /// The hand-written modules among `modules` and those that they import,
    /// directly or indirectly.
    fn closure<'b>(&self, modules: impl IntoIterator<Item = &'b str>) -> BTreeSet<String> {
        let mut pending = Vec::from_iter(modules.into_iter().map(String::from));
        let mut seen = BTreeSet::new();
        while let Some(module) = pending.pop() {
            if let Some(imports) = self
                .imports
                .get(&module)
                .filter(|_| !seen.contains(&module))
            {
                pending.extend(imports.iter().cloned());
                seen.insert(module);
            }
        }
        seen
    }
}

/// One side of a premise: its names, the declarations that they may refer to
/// and the hand-written modules that it imports.
#[derive(Default)]
struct Side {
    tokens: BTreeSet<String>,
    allowed: BTreeSet<String>,
    modules: BTreeSet<String>,
}

impl Side {
    /// Adds the proposition or definition `full`, `declaration`.
    fn add(&mut self, full: &str, declaration: &Declaration) {
        self.tokens.extend(identifiers(&declaration.code));
        self.allowed.insert(full.to_string());
    }

    /// The declarations of the modules that this side imports and `other`
    /// does not, to which a name of this side, those of `what`, may refer.
    fn captures(&self, index: &Index, other: &Side, what: &str) -> Vec<String> {
        let mut problems = Vec::new();
        for (module, full, _) in &index.all {
            let alone = self.modules.contains(*module) && !other.modules.contains(*module);
            if !alone || self.allowed.contains(full) {
                continue;
            }
            let token = (self.tokens.iter()).find(|token| may_refer(full, token, &self.tokens));
            problems.extend(token.map(|token| {
                format!("{full}, declared in {module}, may be what `{token}` of {what} refers to")
            }));
        }
        problems
    }
}

/// The text check of the premises of `targets` against the hand-written
/// `modules` of `layout` and the statements of its registry: its problems,
/// none without a premise. A premise whose theorem no other formal target
/// registers breaks a rule of the registry ([`registry::premise_rules`]) and
/// is not compared.
pub fn problems(
    layout: &Layout,
    modules: &Modules,
    targets: &[Target],
    statements: &[Statement],
) -> Vec<String> {
    if targets.iter().all(|target| target.premises.is_empty()) {
        return Vec::new();
    }
    let (index, mut problems) = Index::new(modules);
    let owners = base::owners(layout, &index.imports, targets);
    for target in targets {
        let imported = index.closure(target.proof_modules.iter().map(String::as_str));
        let mut providers = BTreeMap::new();
        for premise in &target.premises {
            let Some(provider) = registry::provider(targets, target, premise) else {
                continue;
            };
            // What the module of the premise must be.
            let mut found = Vec::new();
            if let Some((module, _)) = index.find(&premise.definition) {
                if !guard::forbidden_imports(&[module.to_string()], layout).is_empty() {
                    found.push(format!(
                        "its module {module} is a proof module, not of the statement side"
                    ));
                }
                if owners.get(module) != Some(&target.name) {
                    found.push(format!(
                        "its module {module} does not reach the generated modules of the target alone"
                    ));
                }
                if !imported.contains(module) {
                    found.push(format!(
                        "no proof module of the target imports its module {module}"
                    ));
                }
                let first = providers.entry(module).or_insert(&provider.name);
                if **first != provider.name {
                    found.push(format!(
                        "its module {module} also holds a premise of the target {first}"
                    ));
                }
            }
            let ours = (owners.iter()).filter(|(_, owner)| **owner == provider.name);
            let ours = BTreeSet::from_iter(ours.map(|(module, _)| module.as_str()));
            let statement = (statements.iter())
                .find(|s| s.theorem == premise.restates && s.state == State::Proved);
            match statement {
                None => found.push(format!(
                    "{} registers no proved statement of {}",
                    layout.statements, premise.restates
                )),
                Some(s) => found.extend(compare(&index, premise, &s.name, &provider.name, &ours)),
            }
            problems.extend(
                found
                    .into_iter()
                    .map(|found| premise.problem(target, &found)),
            );
        }
    }
    problems
}

/// The problems of `premise` beside `statement`, what it restates of the
/// target `provider`, whose modules are `ours`: those that reach the
/// generated modules of that target alone.
fn compare(
    index: &Index,
    premise: &Premise,
    statement: &str,
    provider: &str,
    ours: &BTreeSet<&str>,
) -> Vec<String> {
    let mut problems = Vec::new();
    let original = |name: &str, problems: &mut Vec<String>| {
        let found = index.find(name).filter(|(module, _)| ours.contains(module));
        problems.extend(found.is_none().then(|| {
            format!("no module that reaches the generated modules of the target {provider} alone declares {name}")
        }));
        found
    };
    // The premise and the statement, each a proposition.
    let stated = original(statement, &mut problems);
    let taken = index.find(&premise.definition);
    problems.extend(
        taken
            .is_none()
            .then(|| "no hand-written module declares it".to_string()),
    );
    let (Some((source, stated)), Some((module, taken))) = (stated, taken) else {
        return problems;
    };
    let body = stated
        .proposition()
        .filter(|(binders, _)| binders.is_empty());
    let (Some((_, body)), Some((parameters, restated))) = (body, taken.proposition()) else {
        let form = "a definition `def … : Prop := …`, with parameters only in the premise";
        problems.push(format!("it or the statement {statement} is not {form}"));
        return problems;
    };
    let (mut consumer, mut other) = (Side::default(), Side::default());
    consumer.add(&premise.definition, taken);
    other.add(statement, stated);
    // The copies, each the text of its original, and the parameters, which a
    // copy cannot read, as it is not in the premise.
    let mut names = BTreeSet::new();
    let mut distinct = |name: &str| {
        let taken = !names.insert(name.to_string());
        taken.then(|| format!("two of its copies and parameters are named {name}"))
    };
    for name in &premise.copies {
        let Some((_, first)) = original(name, &mut problems) else {
            continue;
        };
        problems.extend(distinct(&first.name));
        let tokens = identifiers(&first.code);
        let reads = |full: &&String| tokens.iter().any(|token| may_refer(full, token, &tokens));
        problems.extend(premise.parameters.iter().filter(reads).map(|parameter| {
            format!("the copy of {name} may read {parameter}, a parameter of the premise alone")
        }));
        let full = taken.full(&first.name);
        let copy = index.find(&full).filter(|(found, _)| *found == module);
        let Some((_, copy)) = copy else {
            problems.push(format!(
                "its module {module} declares no copy {full} of {name}"
            ));
            continue;
        };
        let same = copy.text == first.text && !copy.text.is_empty();
        problems.extend((!same).then(|| format!("the copy of {name} differs from its original")));
        consumer.add(&full, copy);
        other.add(name, first);
    }
    let mut registered = Vec::new();
    for name in &premise.parameters {
        if let Some((_, first)) = original(name, &mut problems) {
            problems.extend(distinct(&first.name));
            registered.push(first.name.clone());
            other.allowed.insert(name.clone());
        }
    }
    if parameters != registered {
        problems.push(format!(
            "it binds the parameters ({}), not the registered ones ({})",
            parameters.join(" "),
            registered.join(" ")
        ));
    }
    if normalized(restated) != normalized(body) {
        problems.push(format!("its body is not that of the statement {statement}"));
    }
    // The definitions that the statement reaches are the copies and the
    // parameters, whose own code it need not reach.
    let modules = index.closure([source]);
    let definitions = Vec::from_iter((index.all.iter()).filter(|(module, full, _)| {
        ours.contains(module) && modules.contains(*module) && full != statement
    }));
    let mut reached = BTreeSet::new();
    let mut pending = Vec::from_iter(identifiers(body));
    while let Some(token) = pending.pop() {
        for (_, full, declaration) in &definitions {
            let names = !token.starts_with('.') && may_name(full, &token);
            if names && reached.insert(full) && !premise.parameters.contains(full) {
                pending.extend(identifiers(&declaration.code));
            }
        }
    }
    let listed = BTreeSet::from_iter(premise.copies.iter().chain(&premise.parameters));
    problems.extend(reached.difference(&listed).map(|name| {
        format!("the statement reaches {name}, which is neither copied nor a parameter")
    }));
    problems.extend(
        listed
            .difference(&reached)
            .map(|name| format!("{name} is registered, but the statement does not reach it")),
    );
    // No other declaration of a module of one side is what its names mean.
    consumer.modules = index.closure([module]);
    other.modules = modules;
    problems.extend(consumer.captures(index, &other, "the premise or a copy"));
    problems.extend(other.captures(index, &consumer, "the statement or an original"));
    problems
}

/// The program of a target's stage that prints the terms of its premises.
const FILE: &str = "PremiseTerms.lean";

/// What that program reads, beside it.
const DATA: &str = "PremiseTerms.json";

/// A Lean program that prints the elaborated terms of the sides of premises
/// that [`DATA`] lists, those of the `i`th as lines
/// `kalyx-premise <i> <key> = <term>` and at last
/// `kalyx-premise <i> lines = <count>`. It is the same for every target: it
/// imports Lean alone, and reads the names ([`input`]) and the modules of the
/// propositions as data, so no name, declaration, syntax or initializer of
/// theirs has a part in it. The lines of a side are, in this order:
///
/// - `parameter#<j>`, the type of the `j`th parameter: for the target that
///   takes the premise, that of what the premise binds in this place, whatever
///   its module declares, and for the other that of its definition;
/// - `statement`, the body of the proposition below these binders;
/// - by their keys, for each copy and each constant that a term names and a
///   module below `generated` or `handwritten` declares, `type`; `inductive`,
///   the numbers of parameters and indices and the constructors of an
///   inductive type; and `value` of a definition or `opaque` of an `opaque`
///   constant, but of a generated one only if it is a type or a reviewed
///   external declaration; and for each other module, one of a library,
///   `module<name>` with the constants of it that a term names.
///
/// The type of a parameter, the statement and a type come after their universe
/// parameters. What a constant is to both sides comes before its name:
///
/// - `parameter#<j>`, without a name;
/// - `generated`, for what a module below `generated` declares, before its
///   name without the namespace `target`, unless another generated
///   declaration has that name too;
/// - `copy#<j>`, for the `j`th copy, or its original, and what the same module
///   declares below its name, before the rest of the name;
/// - `const`, for any other constant.
///
/// Two terms of a side show alike only if they are the same but for the names
/// of bound variables, annotations and what the next paragraph says. Terms and
/// levels are trees in brackets ([`GRAMMAR`]); a segment of a name follows `.`
/// or, if it is a number, `#`; and each byte of a segment or a string, whether
/// they are UTF-8 or not, but ASCII letters, digits and `_'!?` is its number
/// between `\` and `;`. Lean tells names apart by more than these, so two
/// universe parameters of a line may still show alike: [`entries`] refuses it.
///
/// Lean gives a definition the matchers and proofs of an earlier one of its
/// file where it can, so a term has the value of a matcher or another
/// definition with an internal name, and the type of a theorem with one, in
/// place of its name.
const PRINTER: &str = r##"import Lean

open Lean

structure Side where
  consumer : Bool
  proposition : Array String
  parameters : Array (Array String)
  copies : Array (Array String)
  deriving FromJson

structure Input where
  generated : Array String
  handwritten : Array String
  target : Array String
  modules : Array (Array String)
  sides : Array Side
  deriving FromJson

structure Context where
  env : Environment
  declared : NameMap Name
  generated : Name
  handwritten : Name
  target : Name
  parameters : Array Name
  copies : Array Name

/-- The state holds the constants that the lines name. -/
abbrev Print := ReaderT Context (StateT (Array Name) IO)

def name (segments : Array String) : Name := segments.foldl .str .anonymous

/-- By its bytes, since those that are no UTF-8 have no character of their own. -/
def escaped (s : String) : String :=
  s.toUTF8.foldl (init := "") fun s b =>
    let c := Char.ofNat b.toNat
    if c.isAlphanum || "_'!?".contains c then s.push c else s ++ s!"\\{b.toNat};"

def shown : Name → String
  | .anonymous => ""
  | .str n s => s!"{shown n}.{escaped s}"
  | .num n k => s!"{shown n}#{k}"

def level : Level → String
  | .zero => "0"
  | .succ u => s!"(succ {level u})"
  | .max u v => s!"(max {level u} {level v})"
  | .imax u v => s!"(imax {level u} {level v})"
  | .param n => s!"(param {shown n})"
  | .mvar id => s!"(mvar {shown id.name})"

def list (items : List String) : String := s!"[{", ".intercalate items}]"

/-- The module of each constant that the modules below `roots` declare. `getModuleIdxFor?` also finds
the names that the compiler adds to a library, such as `List.map._redArg`, which these may declare. -/
def declared (env : Environment) (roots : List Name) : NameMap Name := Id.run do
  let mut found := {}
  for (module, data) in env.header.moduleNames.zip env.header.moduleData do
    if roots.any (·.isPrefixOf module) then
      for n in data.constNames do found := found.insert n module
  return found

def origin (c : Context) (n : Name) : Name :=
  let index := c.env.getModuleIdxFor? n
  c.declared.find? n <|> index.bind (c.env.header.moduleNames[·.toNat]?) |>.getD .anonymous

def constant (n : Name) : Print String := do
  let c ← read
  modify (·.push n)
  if let some i := c.parameters.idxOf? n then
    return s!"parameter#{i}"
  let made := fun n => c.generated.isPrefixOf (origin c n)
  if made n then
    let below := c.target.isPrefixOf n
    let short := if below then n.replacePrefix c.target .anonymous else n
    unless made (if below then short else n.replacePrefix .anonymous c.target) do
      return s!"generated{shown short}"
  let copies := c.copies.zipIdx.filter fun (copy, _) =>
    copy.isPrefixOf n && origin c copy == origin c n
  match copies.getMax? fun a b => a.1.isPrefixOf b.1 with
  | some (copy, i) => return s!"copy#{i}{shown (n.replacePrefix copy .anonymous)}"
  | none => return s!"const{shown n}"

def binder : BinderInfo → String
  | .default => "default"
  | .implicit => "implicit"
  | .strictImplicit => "strict"
  | .instImplicit => "instance"

def auxiliary (c : Context) (n : Name) : Option ConstantInfo :=
  (c.env.find? n).filter fun info =>
    n.isInternalDetail && !c.parameters.contains n && (info.isDefinition || info.isTheorem)

partial def text : Expr → Print String
  | .bvar i => return s!"(bvar {i})"
  -- What `side` puts for the parameters.
  | .fvar id => return s!"parameter{shown id.name}[]"
  | .mvar id => return s!"(mvar {shown id.name})"
  | .sort u => return s!"(sort {level u})"
  | .const n us => do
    match auxiliary (← read) n with
    | some (.defnInfo d) =>
      return s!"(value {← text (d.value.instantiateLevelParams d.levelParams us)})"
    | some info => return s!"(proof {← text (info.type.instantiateLevelParams info.levelParams us)})"
    | none => return s!"{← constant n}{list (us.map level)}"
  | .app f a => return s!"(app {← text f} {← text a})"
  | .lam _ t b bi => return s!"(fun {binder bi} {← text t} {← text b})"
  | .forallE _ t b bi => return s!"(forall {binder bi} {← text t} {← text b})"
  | .letE _ t v b _ => return s!"(let {← text t} {← text v} {← text b})"
  | .lit (.natVal k) => return s!"(nat {k})"
  | .lit (.strVal s) => return s!"(string {escaped s})"
  | .mdata _ e => text e
  | .proj s i e => return s!"(proj {← constant s} {i} {← text e})"

/-- A term after its universe parameters. -/
def closed (params : List Name) (e : Expr) : Print String :=
  return s!"{list (params.map (level <| .param ·))} {← text e}"

/-- The lines of the constants that the lines before name, and of those that these name. -/
def described : Print (Array String) := do
  let c ← read
  let mut (lines, modules, seen) := (#[], ({} : NameMap (List String)), NameSet.empty)
  while !(← get).isEmpty do
    let n := (← get).back!
    modify (·.pop)
    if seen.contains n || c.parameters.contains n then
      continue
    seen := seen.insert n
    let some info := c.env.find? n | throw <| .userError s!"there is no constant {n}"
    let (key, module) := (← constant n, origin c n)
    let made := c.generated.isPrefixOf module
    unless made || c.handwritten.isPrefixOf module do
      modules := modules.insert module (key :: (modules.find? module).getD [])
      continue
    lines := lines.push s!"type {key} = {← closed info.levelParams info.type}"
    if let .inductInfo i := info then
      let constructors := list (← i.ctors.mapM constant)
      lines := lines.push s!"inductive {key} = {i.numParams} {i.numIndices} {constructors}"
    let reviewed := !c.target.isPrefixOf n || (shown module).endsWith "External"
    let whole := !made || reviewed || info.type.getForallBody.isSort
    if let some value := (info.value? (allowOpaque := true)).filter fun _ => whole && !info.isTheorem then
      let kind := if info matches .opaqueInfo _ then "opaque" else "value"
      lines := lines.push s!"{kind} {key} = {← text value}"
  for (module, constants) in modules do
    lines := lines.push s!"module{shown module} = {list (constants.toArray.qsort (· < ·)).toList}"
  return lines.qsort (· < ·)

def side (s : Side) : Print (Array String) := do
  let c ← read
  let proposition := name s.proposition
  let some (.defnInfo d) := c.env.find? proposition
    | throw <| .userError s!"{proposition} is no definition"
  let mut (lines, body) := (#[], d.value)
  for i in [0:s.parameters.size] do
    let parameter := name s.parameters[i]!
    let mut (params, type) := ([], body)
    if s.consumer then
      let .lam _ t rest _ := body
        | throw <| .userError s!"{proposition} does not bind {parameter}"
      (type, body) := (t, rest.instantiate1 (.fvar ⟨.num .anonymous i⟩))
    else
      let some info := c.env.find? parameter
        | throw <| .userError s!"there is no constant {parameter}"
      (params, type) := (info.levelParams, info.type)
    lines := lines.push s!"parameter#{i} = {← closed params type}"
  lines := lines.push s!"statement = {← closed d.levelParams body}"
  modify (· ++ c.copies)
  return lines ++ (← described)

def main : IO Unit := do
  let input : Input ← IO.ofExcept <|
    Json.parse (← IO.FS.readFile "PremiseTerms.json") >>= fromJson?
  let env ← importModules (input.modules.map ({ module := name · })) {}
  let (generated, handwritten, target) := (name input.generated, name input.handwritten, name input.target)
  let declared := declared env [generated, handwritten]
  for (s, i) in input.sides.zipIdx do
    let (parameters, copies) := (if s.consumer then #[] else s.parameters.map name, s.copies.map name)
    let (lines, _) ← (side s { env, declared, generated, handwritten, target, parameters, copies }).run #[]
    for line in lines do
      IO.println s!"kalyx-premise {i} {line}"
    IO.println s!"kalyx-premise {i} lines = {lines.size}"
"##;

/// Each premise of `targets`, with the target that takes it and the other
/// formal target that proves what it restates, if any does.
fn links(targets: &[Target]) -> impl Iterator<Item = (&Target, &Premise, Option<&Target>)> {
    let taken = (targets.iter()).flat_map(|t| t.premises.iter().map(move |premise| (t, premise)));
    taken.map(|(target, premise)| {
        let provider = registry::provider(targets, target, premise);
        (target, premise, provider)
    })
}

/// The hand-written modules of the Lean project `project` with the `files`.
pub fn texts(project: &Path, files: &[String]) -> Result<Modules, String> {
    let module = |file: &String| file.trim_end_matches(".lean").replace('/', ".");
    let text = |file| Ok((module(file), base::read(&project.join(file))?));
    files.iter().map(text).collect()
}

/// What [`PRINTER`] reads to print the sides of the premises of `targets`
/// that `target` takes or proves, and the side and the definition of each. It
/// reads the module of each proposition, the premise or the statement that it
/// restates, which imports no proof module.
fn input(
    layout: &Layout,
    modules: &Modules,
    targets: &[Target],
    statements: &[Statement],
    target: &Target,
) -> Result<(Value, Vec<(PremiseSide, String)>), String> {
    let (index, mut read) = (Index::new(modules).0, BTreeSet::new());
    let (mut printed, mut sides) = (Vec::new(), Vec::new());
    // The segments of a name, none of which holds a dot ([`joined`]).
    let name = |name: &str| Vec::from_iter(name.split('.').map(String::from));
    let names = |names: &[String]| Vec::from_iter(names.iter().map(|one| name(one)));
    for (consumer, premise, provider) in links(targets) {
        let find = |name: &str| {
            let missing = format!("no hand-written module declares {name}");
            index
                .find(name)
                .ok_or_else(|| premise.problem(consumer, &missing))
        };
        let mut copies = premise.copies.clone();
        let (side, proposition) = if consumer.name == target.name {
            let (_, taken) = find(&premise.definition)?;
            for copy in &mut copies {
                *copy = taken.full(&find(copy)?.1.name);
            }
            (PremiseSide::Consumer, &premise.definition)
        } else if provider.is_some_and(|provider| provider.name == target.name) {
            let statement = statements.iter().find(|s| s.theorem == premise.restates);
            let name = statement.map_or(&premise.restates, |statement| &statement.name);
            (PremiseSide::Provider, name)
        } else {
            continue;
        };
        read.insert(name(find(proposition)?.0));
        printed.push(json!({
            "consumer": side == PremiseSide::Consumer,
            "proposition": name(proposition),
            "parameters": names(&premise.parameters),
            "copies": names(&copies),
        }));
        sides.push((side, premise.definition.clone()));
    }
    let module = target.module.as_deref().unwrap_or_default();
    let (generated, namespace) = (layout.generated, format!("{}.{module}", layout.generated));
    let input = json!({"generated": [generated], "handwritten": [layout.namespace],
        "target": name(&namespace), "modules": read, "sides": printed});
    Ok((input, sides))
}

/// The terms of `sides` in the `output` of [`PRINTER`], one after another, or
/// why they are not whole.
fn parse(output: &str, sides: &[(PremiseSide, String)]) -> Result<Vec<Printed>, String> {
    let (mut printed, mut lines) = (Vec::new(), output.lines());
    let mut next = || lines.find_map(|line| line.strip_prefix("kalyx-premise "));
    for (i, (side, definition)) in sides.iter().enumerate() {
        let (whole, mut own) = (
            format!("the terms of {definition} are not whole"),
            Vec::new(),
        );
        let count = loop {
            let line = next().and_then(|line| line.strip_prefix(&format!("{i} ")));
            let line = line.ok_or(whole.clone())?;
            match line.strip_prefix("lines = ") {
                Some(count) => break count.parse().ok(),
                None => own.push(line.to_string()),
            }
        };
        let count = count.filter(|count| *count == own.len()).ok_or(whole)?;
        let (side, definition, lines) = (*side, definition.clone(), own);
        printed.push(Printed {
            side,
            definition,
            count,
            lines,
        });
    }
    match next() {
        Some(_) => Err("Lean printed the terms of more premises".to_string()),
        None => Ok(printed),
    }
}

/// Prints the sides of the premises that `target` takes or proves in its
/// stage `project`, where its proofs are built, as a command of its `unit`;
/// the inner error says why it did not.
pub fn print(
    gate: &Gate,
    target: &Target,
    unit: &str,
    project: &Path,
) -> Result<Result<Vec<Printed>, String>, String> {
    let (layout, export) = (*gate.layout(), gate.source());
    let read = |path: &str| base::read(&export.join(path));
    let targets = registry::parse(&read(layout.registry)?)?.targets;
    let ours = |t: &Target| t.name == target.name;
    if !links(&targets).any(|(consumer, _, provider)| ours(consumer) || provider.is_some_and(ours))
    {
        return Ok(Ok(Vec::new()));
    }
    let statements = guard::load_statements(&read(layout.statements)?, &layout)?.statements;
    let modules = texts(&export.join(layout.project), &gate.handwritten)?;
    let (data, sides) = match input(&layout, &modules, &targets, &statements, target) {
        Ok(input) => input,
        Err(problem) => return Ok(Err(problem)),
    };
    base::write(&project.join(FILE), PRINTER)?;
    base::write(&project.join(DATA), &data.to_string())?;
    let args = ["env", "lean", "--run", FILE].map(String::from);
    // The audit's tool: `qualify::lake` takes other sites for builds.
    let request = Request {
        site: Site::PremiseTerms,
        ..qualify::lake(Site::AxiomAudit, &args, project)
    };
    let (_, verdict, printed) = gate.run(unit, &request, |ran| match ran.code() {
        Some(0) => parse(&ran.output, &sides),
        code => {
            let said = |line: &&str| !line.starts_with("kalyx-premise ") && !line.trim().is_empty();
            let why = ran.output.lines().find(said).unwrap_or("it says no more");
            Err(format!(
                "Lean exited with {}: {why}",
                code.unwrap_or_default()
            ))
        }
    });
    let printed = printed.filter(|_| verdict.class == Class::Passed);
    let why = || "it printed no terms of its premises".to_string();
    Ok(printed.ok_or_else(|| verdict.reason.unwrap_or_else(why)))
}

/// What [`PRINTER`] writes: a capital stands for one of its forms, `T` for a
/// term, `U` a level, `B` a kind of binder, `L` levels and `K` constants in
/// brackets, with `M` and `J` for the rest of these, and otherwise for
/// characters, `N` those of a number, `W` those of a name or a string and `C`
/// those of a constant. What comes next tells which form it is, `N`, `W` and
/// `C` end at the first other character, and `N` and `C` have at least one, so
/// a text has one reading and `[]` is the empty list alone.
const GRAMMAR: [(char, &str); 7] = [
    (
        'T',
        "(bvar N)|(nat N)|(string W)|(sort U)|(app T T)|(fun B T T)|(forall B T T)|(let T T T)|(proj C N T)|(value T)|(proof T)|CL",
    ),
    ('B', "default|implicit|strict|instance"),
    ('U', "0|(succ U)|(max U U)|(imax U U)|(param W)"),
    ('L', "[]|[UM"),
    ('M', "]|, UM"),
    ('K', "[]|[CJ"),
    ('J', "]|, CJ"),
];

/// The constants that `text` names, in their order, if it is a whole `form`
/// of [`GRAMMAR`].
fn whole<'a>(mut text: &'a str, form: &str) -> Option<Vec<&'a str>> {
    let (mut pending, mut named) = (Vec::from_iter(form.chars().rev()), Vec::new());
    while let Some(next) = pending.pop() {
        if let Some((_, forms)) = GRAMMAR.iter().find(|(capital, _)| *capital == next) {
            let begins = |form: &&str| {
                let capital = form.find(|c: char| c.is_ascii_uppercase());
                text.starts_with(&form[..capital.unwrap_or(form.len())])
            };
            pending.extend(forms.split('|').find(begins)?.chars().rev());
        } else if "NWC".contains(next) {
            let part = |c: char| match next {
                'N' => c.is_ascii_digit(),
                _ => c.is_ascii_alphanumeric() || r"_'!?\;.#".contains(c),
            };
            let (word, rest) = text.split_at(text.find(|c| !part(c)).unwrap_or(text.len()));
            text = rest;
            match next {
                'N' | 'C' if word.is_empty() => return None,
                'C' => named.push(word),
                _ => {}
            }
        } else {
            text = text.strip_prefix(next)?;
        }
    }
    text.is_empty().then_some(named)
}

/// The printed `lines` of one side of `premise`, each term by its key, with
/// what is wrong in them, whatever the other side has: a line without the
/// next key or a whole term, or with two universe parameters that show alike,
/// a parameter or a statement that is missing, a module of the repository or
/// without constants, a constant that a term names and no line describes, or
/// the reverse, two descriptions or definitions of one, of which its module is
/// one, and a copy without a definition.
fn entries<'a>(
    premise: &Premise,
    lines: &'a [String],
) -> (BTreeMap<&'a str, &'a str>, Vec<String>) {
    let numbered =
        |kind: &str, of: &[String]| Vec::from_iter((0..of.len()).map(|i| format!("{kind}#{i}")));
    let (parameters, copies) = (
        numbered("parameter", &premise.parameters),
        numbered("copy", &premise.copies),
    );
    let first = Vec::from_iter(parameters.iter().map(String::as_str).chain(["statement"]));
    let (mut entries, mut problems, mut last) = (BTreeMap::new(), Vec::new(), "");
    // How often a term names each constant, and how often a line describes or
    // defines it; the registry names the copies.
    let mut counts = BTreeMap::<&str, [usize; 3]>::new();
    for copy in &copies {
        counts.entry(copy).or_default()[0] += 1;
    }
    for (i, line) in lines.iter().enumerate() {
        let (key, term) = line.split_once(" = ").unwrap_or((line, ""));
        let (kind, name) = key.split_once(' ').unwrap_or((key, ""));
        let own = ["copy#", "generated", "const."];
        let own = own.iter().any(|of| name.starts_with(of));
        // Of a module of the repository each constant has lines of its own.
        let ours = [
            "",
            Layout::PRODUCTION.namespace,
            Layout::PRODUCTION.generated,
        ];
        let module = key
            .strip_prefix("module.")
            .filter(|rest| whole(rest, "C").is_some());
        let root = module.and_then(|module| module.split('.').next());
        let module = root.is_some_and(|root| !ours.contains(&root));
        let (form, what) = match (first.get(i), kind) {
            (Some(first), _) => ((key == *first).then_some("L T"), None),
            (None, _) if key <= last => (None, None),
            (None, "type") => (own.then_some("L T"), Some(1)),
            (None, "value" | "opaque") => (own.then_some("T"), Some(2)),
            (None, "inductive") => (own.then_some("N N K"), Some(2)),
            (None, _) => (module.then_some("K"), None),
        };
        let library =
            |names: &Vec<&str>| !names.is_empty() && names.iter().all(|n| n.starts_with("const."));
        let names = form.and_then(|form| whole(term, form));
        // The list before a term holds the universe parameters alone.
        let (levels, mut shown) = (term.split(']').next().unwrap_or_default(), BTreeSet::new());
        let mut levels = levels.trim_start_matches('[').split(", ");
        let alike = form == Some("L T") && !levels.all(|level| shown.insert(level));
        let names = names.filter(|names| !alike && (!module || library(names)));
        let Some(names) = names else {
            let line = i + 1;
            problems.push(format!("printed line {line} not whole or not in its place"));
            continue;
        };
        for name in names {
            // The module of a constant of a library stands for its type and its definition.
            let (counts, at) = (
                counts.entry(name).or_default(),
                if module { 1..3 } else { 0..1 },
            );
            counts[at].iter_mut().for_each(|count| *count += 1);
        }
        if let Some(what) = what {
            counts.entry(name).or_default()[what] += 1;
        }
        last = if i < first.len() { "" } else { key };
        entries.insert(key, term);
    }
    let absent = first.iter().filter(|key| !entries.contains_key(*key));
    problems.extend(absent.map(|key| format!("printed no {key}")));
    for (name, counts) in counts {
        let copy = copies.iter().position(|copy| copy == name);
        problems.extend(match counts {
            _ if parameters.iter().any(|parameter| parameter == name) => None,
            [_, 0, _] => Some(format!("printed no line of {name}")),
            [0, ..] => Some(format!("printed {name}, which no term names")),
            [_, 1, 0] => copy.map(|i| {
                let copy = &premise.copies[i];
                format!("printed no definition of the copy of {copy}")
            }),
            [_, 1, 1] => None,
            _ => Some(format!("printed {name} twice")),
        });
    }
    (entries, problems)
}

/// The most differences of a premise that [`differences`] tells.
const SHOWN: usize = 8;

/// The differences between the terms that the target `consumer` printed of
/// its `premise`, `ours`, and those that `provider` printed, `theirs`: the
/// lines of each side are whole ([`entries`]), and both have the same.
fn differences(
    premise: &Premise,
    (consumer, ours): (&Target, &[String]),
    (provider, theirs): (&Target, &[String]),
) -> Vec<String> {
    let mut found = Vec::new();
    let [ours, theirs] = [(consumer, ours), (provider, theirs)].map(|(target, lines)| {
        let (entries, problems) = entries(premise, lines);
        found.extend(
            problems
                .iter()
                .map(|problem| format!("{} {problem}", target.name)),
        );
        entries
    });
    // The parameters and the statement, then the lines of each constant, which
    // may be there because of these, and at last the modules.
    let mut keys = Vec::from_iter(BTreeSet::from_iter(ours.keys().chain(theirs.keys())));
    keys.sort_by_key(|key| (key.starts_with("module."), key.contains(' ')));
    for key in keys {
        let mut copies = premise.copies.iter().enumerate();
        let copy = copies.find(|(i, _)| key.ends_with(&format!(" copy#{i}")));
        let name = copy.map(|(_, name)| format!(" ({name})"));
        let name = name.unwrap_or_default();
        let alone = |target: &Target| format!("only {} printed {key}{name}", target.name);
        found.extend(match (ours.get(key), theirs.get(key)) {
            (Some(a), Some(b)) => {
                (a != b).then(|| format!("{key}{name} differs: {}", difference(a, b)))
            }
            (Some(_), None) => Some(alone(consumer)),
            _ => Some(alone(provider)),
        });
    }
    let more = found.len().saturating_sub(SHOWN);
    found.truncate(SHOWN);
    found.extend((more > 0).then(|| format!("{more} more differences")));
    found
}

/// Where `a` and `b` begin to differ, each with some of what is around it.
fn difference(a: &str, b: &str) -> String {
    let same = a.chars().zip(b.chars()).take_while(|(a, b)| a == b).count();
    let part = |text: &str| String::from_iter(text.chars().skip(same.saturating_sub(40)).take(120));
    format!("…{}… against …{}…", part(a), part(b))
}

/// The problems of the premises of `targets` in the terms that each target
/// `printed`, and why each other premise was not compared: a target of it is
/// not `verified`, or the target that takes it is `waived`. Where only the
/// one that proves it is waived, the premise has no basis, which is a
/// problem, as are a premise that no other target proves, a side that is
/// missing, not whole or there twice, and one of no premise.
pub fn compared(
    targets: &[Target],
    waived: &BTreeSet<String>,
    verified: &dyn Fn(&str) -> bool,
    printed: &[(&str, &Printed)],
) -> (Vec<String>, BTreeMap<String, String>) {
    let (mut problems, mut left) = (Vec::new(), BTreeMap::new());
    let mut sides = BTreeMap::<_, Vec<&Printed>>::new();
    for (target, side) in printed {
        let of = (side.definition.as_str(), side.side, *target);
        sides.entry(of).or_default().push(side);
    }
    for (consumer, premise, provider) in links(targets) {
        let definition = &premise.definition;
        let Some(provider) = provider else {
            let none = format!("no other formal target proves {}", premise.restates);
            problems.push(premise.problem(consumer, &none));
            continue;
        };
        let given = [
            (consumer, PremiseSide::Consumer),
            (provider, PremiseSide::Provider),
        ];
        let given = given.map(|(target, side)| {
            let of = (definition.as_str(), side, target.name.as_str());
            (target, sides.remove(&of).unwrap_or_default())
        });
        let mut found = Vec::new();
        for (target, sides) in &given {
            let (name, times) = (&target.name, sides.len());
            found.extend((times > 1).then(|| format!("{name} printed its side {times} times")));
            for side in sides.iter().filter(|side| side.count != side.lines.len()) {
                let (count, lines) = (side.count, side.lines.len());
                found.push(format!(
                    "{name} printed {count} lines, and {lines} are left"
                ));
            }
        }
        let unverified = given.iter().find(|(target, _)| !verified(&target.name));
        let [(_, ours), (_, theirs)] = &given;
        if waived.contains(&consumer.name) {
            let why = format!("a waiver covers the target {}", consumer.name);
            left.insert(definition.clone(), why);
        } else if waived.contains(&provider.name) {
            let (taken, proved) = (&consumer.name, &provider.name);
            let both = "a waiver must cover both";
            found.push(format!(
                "a waiver covers the target {proved} that proves it and not {taken}: {both}"
            ));
        } else if let Some((target, _)) = unverified {
            let why = format!("the target {} is not verified", target.name);
            left.insert(definition.clone(), why);
        } else if let ([ours], [theirs]) = (&ours[..], &theirs[..]) {
            if found.is_empty() {
                let (ours, theirs) = ((consumer, &ours.lines[..]), (provider, &theirs.lines[..]));
                found = differences(premise, ours, theirs);
            }
        } else {
            let absent = given.iter().filter(|(_, sides)| sides.is_empty());
            found.extend(absent.map(|(t, _)| format!("{} printed no side of it", t.name)));
        }
        problems.extend(found.iter().map(|found| premise.problem(consumer, found)));
    }
    problems.extend(sides.into_keys().map(|(definition, side, target)| {
        let side = word(&side);
        format!("target {target}: it printed the side {side} of {definition}, which it has not")
    }));
    (problems, left)
}

#[cfg(test)]
pub(crate) mod tests {
    use std::fs;

    use super::*;
    use crate::formal::toolchain::sha256;
    use crate::repo::{self, Tree};

    const LAYOUT: Layout = Layout::PRODUCTION;

    /// The module that both sides import, over no generated definitions.
    const SHARED: &str = "module\n\npublic import Aeneas\n\n@[expose] public section\n
namespace Kalyx.Statements

/-- The width. -/
def Usize64 : Prop := True

/-- The laws. -/
def Laws (abs readings : Nat → Nat) (charge : Nat → Nat → Nat) : Prop := True

/-- The charge. -/
def charge (c amount span : Nat) : Nat := c + amount + span

end Kalyx.Statements
";

    const KIND: &str = "/-- The kind. -/
def kindOf : Nat → Nat
  | 0 => 1
  | _ => 2";

    const ABS: &str = "/-- The abstraction. -/
def abs (c : Nat) : Nat := kindOf c";

    /// The body of the statement.
    const BODY: &str = "Usize64 →
  ∀ span, Laws abs readings
    (fun c amount => charge c amount span)";

    const PARAMETERS: &str = "(readings : Nat → Nat)";

    /// The modules of a target: `Kalyx.Statements.<side>.Terms`, over its
    /// generated definitions, with `definitions`, `Kalyx.Statements.<side>.Main`,
    /// which imports it, with `main`, and the proof module that imports that.
    fn side(modules: &mut Modules, side: &str, definitions: &str, main: &str) {
        let namespace = format!("Kalyx.Statements.{side}");
        let module = |imports: &[&str], text: &str| {
            let imports = imports
                .iter()
                .map(|import| format!("public import {import}\n"));
            let section = "@[expose] public section";
            let imports = String::from_iter(imports);
            format!(
                "module\n\n{imports}\n{section}\n\nnamespace {namespace}\n\n{text}\n\nend {namespace}\n"
            )
        };
        let (terms, statements) = (format!("{namespace}.Terms"), format!("{namespace}.Main"));
        let generated = format!("KalyxGen.{side}.Funs");
        let text = module(&[&generated, "Kalyx.Statements.Basic"], definitions);
        modules.insert(terms.clone(), text);
        modules.insert(statements.clone(), module(&[&terms], main));
        let proof = format!(
            "module\n\nimport {statements}\n\nnamespace Kalyx.Proofs.{side}\n\n\
             public theorem laws : ChargeLaws := trivial\n\nend Kalyx.Proofs.{side}\n"
        );
        modules.insert(format!("Kalyx.Proofs.{side}.Main"), proof);
    }

    /// The modules of the provider `P`, whose statement is `ChargeLaws`, and
    /// of the consumer `Q`, whose premise is `Charge`; `extra` follows the
    /// definitions of each.
    fn modules(provider: [&str; 3], consumer: [&str; 3], parameters: &str, body: &str) -> Modules {
        let mut modules = Modules::from([("Kalyx.Statements.Basic".into(), SHARED.into())]);
        let [kind, abs, extra] = provider;
        let readings = "/-- The readings. -/\ndef readings (c : Nat) : Nat := c";
        let definitions =
            format!("/-! ## Definitions -/\n\n{kind}\n\n{abs}\n\n{readings}\n{extra}");
        let laws =
            "/-- The laws, for every span.\nFeature: `kalyx.f`. -/\ndef ChargeLaws : Prop :=";
        side(
            &mut modules,
            "P",
            &definitions,
            &format!("{laws}\n  {BODY}"),
        );
        let [kind, abs, extra] = consumer;
        let premise = format!("/-- The premise. -/\ndef Charge {parameters} : Prop :=\n  {body}");
        let definitions = format!("{kind}\n\n{abs}\n{extra}\n{premise}");
        side(&mut modules, "Q", &definitions, "");
        modules
    }

    /// The modules of a faithful premise.
    fn faithful() -> Modules {
        modules([KIND, ABS, ""], [KIND, ABS, ""], PARAMETERS, BODY)
    }

    /// The registry of the provider `p` and the consumer `q`.
    fn registry() -> Value {
        let target = |name: &str, module: &str, field: &str| {
            let theorem = format!("Kalyx.Proofs.{module}.laws");
            json!({
                "name": name, "module": module, "start_from": ["crate::charge"],
                field: ["kernel/src/c.rs#charge"],
                "proof_modules": [format!("Kalyx.Proofs.{module}.Main")],
                "obligations": [{"id": "laws", "theorems": [theorem]}],
                "mutants": [{"name": "m", "file": "f", "find": "a", "replace": "b", "fails": [theorem]}]
            })
        };
        let mut consumer = target("q", "Q", "unclosed");
        consumer["premises"] = json!([{
            "definition": "Kalyx.Statements.Q.Charge",
            "restates": "Kalyx.Proofs.P.laws",
            "function": "kernel/src/c.rs#charge",
            "copies": ["Kalyx.Statements.P.kindOf", "Kalyx.Statements.P.abs"],
            "parameters": ["Kalyx.Statements.P.readings"]
        }]);
        json!({"schema": 3, "targets": [target("p", "P", "proves"), consumer]})
    }

    /// The statement registry, whose one statement is that of the provider.
    fn statements(state: State) -> Vec<Statement> {
        let (name, theorem) = ("Kalyx.Statements.P.ChargeLaws", "Kalyx.Proofs.P.laws");
        let module = "Kalyx.Proofs.P.Main".to_string();
        let (name, theorem) = (name.to_string(), theorem.to_string());
        vec![Statement {
            name,
            theorem,
            module,
            state,
        }]
    }

    /// The problems of `registry` and of its premises in `modules`, without
    /// the names of the consumer and of its premise.
    fn found(registry: &Value, modules: &Modules, statements: &[Statement]) -> Vec<String> {
        let registry = registry::parse(&registry.to_string()).expect("a registry");
        let mut found = registry::rules(&registry);
        found.extend(problems(&LAYOUT, modules, &registry.targets, statements));
        let label = "target q: premise Kalyx.Statements.Q.Charge: ";
        let short = |found: String| found.strip_prefix(label).map(String::from).unwrap_or(found);
        found.into_iter().map(short).collect()
    }

    /// The problems of the registry of [`registry`] in `modules`.
    fn compared(modules: &Modules) -> Vec<String> {
        found(&registry(), modules, &statements(State::Proved))
    }

    /// The premise in `registry`.
    fn premise(registry: &mut Value) -> &mut Value {
        &mut registry["targets"][1]["premises"][0]
    }

    /// The hand-written modules of the target `p`, of the target `q`, whose
    /// premises restate the statements of `p`, and of both.
    pub(crate) const LEAN: [(&str, &str); 5] = [
        (
            "Kalyx.Statements.Basic",
            include_str!("fixtures/premises/basic.lean"),
        ),
        (
            "Kalyx.Statements.P.Main",
            include_str!("fixtures/premises/provider.lean"),
        ),
        (
            "Kalyx.Statements.Q.Main",
            include_str!("fixtures/premises/consumer.lean"),
        ),
        (
            "Kalyx.Proofs.P",
            "module\nimport Kalyx.Statements.P.Main\npublic theorem Adds : S := s\n",
        ),
        (
            "Kalyx.Proofs.Q",
            "module\nimport Kalyx.Statements.Q.Main\npublic theorem law : S := s\n",
        ),
    ];

    /// The premises of the target `q`, in their order.
    const PREMISES: [&str; 11] = [
        "Adds", "typed", "opened", "varied", "notated", "expanded", "scaled", "joined", "staged",
        "kept", "odd",
    ];

    /// What the pinned Lean printed with [`PRINTER`] of each side of all
    /// [`PREMISES`], after a line with the hash of what it depends on
    /// ([`made`]). Each stage builds `Kalyx.Statements.Basic` in its directory,
    /// with the generated modules of its target alone. In that of `p`,
    /// `generated.lean` is the module `KalyxGen.P.Funs`, and
    /// `KalyxGen.P.FunsExternal`, which it imports, defines `core.width` as 1.
    /// In that of `q`, whose namespace is `KalyxGen.Q`, `core.width` is 2 and
    /// `charge.add` an axiom beside it.
    const PRINTED: [&str; 2] = [
        include_str!("fixtures/premises/consumer.txt"),
        include_str!("fixtures/premises/provider.txt"),
    ];

    /// What the lines of [`PRINTED`] of the side that reads `input` depend on.
    fn made(input: &Value) -> String {
        let generated = include_str!("fixtures/premises/generated.lean");
        let texts = LEAN.map(|(_, text)| text).concat();
        let all = [PRINTER, generated, &texts, &input.to_string()].concat();
        sha256(all.as_bytes())
    }

    /// The side `side` of the premise `name` as Lean printed it.
    pub(crate) fn printed(side: PremiseSide, name: &str) -> Printed {
        let sides = PREMISES.map(|name| (side, format!("Kalyx.Statements.Q.{name}")));
        let read = parse(PRINTED[side as usize], &sides).expect("whole sides");
        let at = PREMISES.iter().position(|premise| *premise == name);
        read[at.expect("a premise")].clone()
    }

    /// The targets `p` and `q`, `q` with its premises `names`, and the
    /// registry of the statements of `p` that they restate.
    pub(crate) fn linked(names: &[&str]) -> (Value, Value) {
        let targets = include_str!("fixtures/premises/targets.json");
        let mut targets: Value = serde_json::from_str(targets).expect("JSON");
        let premises = targets[1]["premises"].as_array_mut().expect("a list");
        let of = |name: &&str| json!(format!("Kalyx.Statements.Q.{name}"));
        premises.retain(|premise| names.iter().any(|name| premise["definition"] == of(name)));
        let restated = premises
            .iter()
            .filter_map(|premise| premise["restates"].as_str());
        let theorems = BTreeSet::from_iter(restated.map(String::from));
        let statement = |theorem: &String| {
            json!({"name": theorem.replace("Proofs", "Statements"), "theorem": theorem,
                "module": "Kalyx.Proofs.P", "state": "proved"})
        };
        let statements = Vec::from_iter(theorems.iter().map(statement));
        targets[0]["obligations"][0]["theorems"] = json!(theorems);
        let statements = json!({"schema": 1, "hash": "0".repeat(40), "statements": statements});
        (targets, statements)
    }

    /// The modules, the targets and the statements of [`linked`].
    fn stages(names: &[&str]) -> (Modules, Vec<Target>, Vec<Statement>) {
        let (targets, statements) = linked(names);
        let targets = registry::parse(&json!({"schema": 3, "targets": targets}).to_string());
        let statements = guard::load_statements(&statements.to_string(), &LAYOUT);
        let modules = LEAN.map(|(module, text)| (module.to_string(), text.to_string()));
        let statements = statements.expect("statements").statements;
        (
            modules.into(),
            targets.expect("a registry").targets,
            statements,
        )
    }

    #[test]
    fn declarations_include_their_documentation_and_end_at_the_next_command() {
        let declared = |text: &str| {
            let (tokens, starts) = read(text);
            let (declarations, unread) = declarations(text, &tokens, &starts);
            assert_eq!(unread, None);
            declarations
        };
        // The text and the code of the declaration `full`.
        let of = |text: &str, full: &str| {
            let of = |d: &Declaration| d.full(&d.name) == full;
            let found = declared(text).into_iter().find(of);
            found.map(|found| (found.text, found.code))
        };
        let both = |text: &str| Some((text.to_string(), text.to_string()));
        let modules = faithful();
        let text = &modules["Kalyx.Statements.P.Terms"];
        let code = "def abs (c : Nat) : Nat := kindOf c".to_string();
        assert_eq!(
            of(text, "Kalyx.Statements.P.abs"),
            Some((ABS.to_string(), code))
        );
        assert_eq!(of(text, "Kalyx.Statements.Q.abs"), None);
        assert_eq!(of(text, "Kalyx.Statements.P.ab"), None);
        // Blank lines inside a declaration belong to it; blank lines, line
        // comments and the `… in` prefix of the next command at its end do not.
        let text = "namespace N\n\ndef f : Nat → Nat\n  | 0 => 1\n\n  | _ => 2\n\n-- next\nopen Nat in\n@[simp] theorem g : True := trivial\n\ndef h :=\nopen Nat in\nsucc 0\nend N\n";
        assert_eq!(
            of(text, "N.f"),
            both("def f : Nat → Nat\n  | 0 => 1\n\n  | _ => 2")
        );
        let g = "@[simp] theorem g : True := trivial";
        assert_eq!(
            of(text, "N.g"),
            Some((format!("open Nat in\n{g}"), g.to_string()))
        );
        assert_eq!(of(text, "N.h"), both("def h :=\nopen Nat in\nsucc 0"));
        // Attributes and modifiers on lines of their own belong to the
        // declaration, a comment that mentions one and an instance without a
        // name declare nothing, `end` closes as many scopes as it names, and
        // an indented declaration has a name and no text.
        let text = "/-- An example:\ndef a := 0 -/\n@[simp, implemented_by b[0]]\nprivate\ndef a := s \"--\"\n\nnamespace N.M\nsection S\ninstance : X := x\ninstance i : X := x\nend S\nend M\nmutual\n  def b.c := 0\nend\nderiving instance X for Y\nend N\nstructure d where\n";
        let read = declared(text);
        let names = Vec::from_iter(read.iter().map(|d| (d.full(&d.name), d.private)));
        let names = Vec::from_iter(
            names
                .iter()
                .map(|(name, private)| (name.as_str(), *private)),
        );
        assert_eq!(
            names,
            [
                ("a", true),
                ("N.M.i", false),
                ("N.b.c", false),
                ("d", false)
            ]
        );
        let whole = text.split_once("\n\nnamespace").expect("the namespace").0;
        assert_eq!(
            (read[0].text.as_str(), read[0].code.as_str()),
            (whole, "def a := s \"--\"")
        );
        assert_eq!((read[2].text.as_str(), read[2].code.as_str()), ("", ""));
        // What a string holds, a field after a dot and an attribute neither
        // close a scope nor declare; a name in guillemets may be a keyword or
        // begin with a digit.
        let text = "namespace N.«M»\ndef a := \"{end N.M}{private}\"\ndef b := (s).end + (s).section\nattribute [instance low] b\n@[simp, instance low] def «structure» := { x := 0, }\ndef «[» := 0xdef\ninstance (priority := low) «0c» : X := x\ncoinductive d : Prop where\nalias e := a\ndef _root_.R.f := 0\nclass inductive g where\nend N.«M»\nnamespace\n  O\ndef h := 0\n";
        let read = Vec::from_iter(declared(text).iter().map(|d| (d.full(&d.name), d.private)));
        let names = [
            "N.M.a",
            "N.M.b",
            "N.M.structure",
            "N.M.[",
            "N.M.0c",
            "N.M.d",
            "N.M.e",
            "R.f",
            "N.M.g",
            "O.h",
        ];
        assert_eq!(read, names.map(|name| (name.to_string(), false)));
    }

    #[test]
    fn names_keep_the_dot_of_names_resolved_by_their_type() {
        let s = "def f (c : S.T) : U := match c.x with | .a => .B (g c.1) -- h\n/-- d -/ \"s t\"";
        let names = Vec::from_iter(identifiers(s));
        assert_eq!(
            names,
            [
                ".B", ".a", "S.T", "U", "c", "c.1", "c.x", "def", "f", "g", "match", "with"
            ]
        );
        assert_eq!(
            identifiers("[a..«end»] ..b f.{u} 0#u8"),
            ["a", "b", "end", "f", "u", "u8"].map(String::from).into()
        );
        assert_eq!(
            identifiers("_root_.R.f «0{» ᶜ't 0 «'t»"),
            ["'t", "0(", "R.f", "t", "ᶜ't"].map(String::from).into()
        );
        let tokens = identifiers("(k : E.Kind) := .A");
        assert!(may_refer("X.E.Kind.A", ".A", &tokens));
        assert!(!may_refer("X.Other.A", ".A", &tokens));
        assert!(may_refer("X.c", "c.limits", &tokens));
        assert!(!may_refer("X.bc", "c", &tokens));
    }

    #[test]
    fn a_faithful_premise_passes() {
        assert_eq!(compared(&faithful()), Vec::<String>::new());
        // White space alone may differ in the body, but not where it can carry
        // the meaning.
        let body = BODY
            .replace("\n  ∀ span,\n", " ∀ span, ")
            .replace("\n    ", " ");
        assert_ne!(body, BODY);
        let modules = modules([KIND, ABS, ""], [KIND, ABS, ""], PARAMETERS, &body);
        assert_eq!(compared(&modules), Vec::<String>::new());
        for (one, other) in [
            ("a -- b\n  ∧ c", "a -- b ∧ c"),
            ("f \"a  b\"", "f \"a b\""),
            ("«a  b»", "«a b»"),
            ("f '\u{a0}'", "f ' '"),
            ("let a := b\n  c d", "let a := b c\n  d"),
            ("{ a := f\n  b }", "{ a := f\n    b }"),
            ("suffices a from b\n  c d", "suffices a from b c\n  d"),
            ("| a => b\n  c d", "| a => b c\n  d"),
        ] {
            assert_ne!(normalized(one), normalized(other));
        }
        // Without a premise, nothing is read.
        let mut none = registry();
        none["targets"][1]["premises"] = json!([]);
        assert_eq!(found(&none, &Modules::new(), &[]), Vec::<String>::new());
    }

    #[test]
    fn copies_are_compared_as_whole_declarations() {
        let changed = ABS.replace("kindOf c", "kindOf c + 1");
        let differs = |name: &str| {
            [format!(
                "the copy of Kalyx.Statements.P.{name} differs from its original"
            )]
        };
        let modules =
            |provider, kind, abs| modules([provider, ABS, ""], [kind, abs, ""], PARAMETERS, BODY);
        assert_eq!(compared(&modules(KIND, KIND, &changed)), differs("abs"));
        // A change after a blank line inside the declaration is seen.
        let spaced = KIND.replace("\n  | _", "\n\n  | _");
        let other = spaced.replace("_ => 2", "_ => 3");
        assert_eq!(compared(&modules(&other, &spaced, ABS)), differs("kindOf"));
        // Copies that the module of the premise imports and does not declare.
        let mut modules = faithful();
        let [terms, main] = ["Kalyx.Statements.Q.Terms", "Kalyx.Statements.Q.Main"];
        let text = modules.get_mut(terms).expect("the module");
        let premise = text.split_off(text.find("/-- The premise.").expect("the premise"));
        text.push_str("end Kalyx.Statements.Q\n");
        let text = modules[main].replace("end Kalyx.Statements.Q\n", &premise);
        modules.insert(main.to_string(), text);
        let no = |name: &str| {
            format!(
                "its module {main} declares no copy Kalyx.Statements.Q.{name} of Kalyx.Statements.P.{name}"
            )
        };
        assert_eq!(compared(&modules)[..2], ["kindOf", "abs"].map(no));
    }

    #[test]
    fn a_copy_that_the_scan_cannot_follow_differs() {
        // The original and the copy differ where `$` is, after a line that
        // only looks like the next command or like a comment, or their text
        // is not known to begin where it seems to.
        let mut one = registry();
        premise(&mut one)["copies"] = json!(["Kalyx.Statements.P.abs"]);
        for text in [
            "structure abs where\na : Nat\nprivate b : Fin $",
            "inductive abs where\n/-- A. -/\n| a (n : Fin $)",
            "def abs : Nat → Nat :=\nunsafe f $",
            "def abs : Nat → Nat := id <|\nopen Nat in f $",
            "def abs : Nat → Nat := id <|\nopen Nat\nin f $",
            "def abs : Nat → Nat := f <|\n#v[$]",
            "def abs : Nat → Nat := id <|\n@f$\n\n@[simp] theorem t : True := trivial",
            "def abs (c : Nat) : Nat := c /- a\n-- -/ + $",
            "def abs : Nat → Nat := f \"a\n-- $\"",
            "open F$ in\ndef abs : Nat → Nat := f",
            "/-- The \"abs\nof\" c. -/ def abs (c : Nat) : Nat := c",
            "@[deprecated f \"a\nb\"] def abs (c : Nat) : Nat := c",
            "/-- a\n\n-- -/ def abs (c : Nat) : Nat := c",
            "variable (n : Nat) in\ndef abs (c : Nat) : Nat := c",
            "section\n  def abs (c : Nat) : Nat := $\nend",
            "def abs : MacroM Syntax := `(\nattribute [simp] f$)",
        ] {
            let [first, copy] = ["1", "2"].map(|value| text.replace('$', value));
            let modules = modules([KIND, &first, ""], [KIND, &copy, ""], PARAMETERS, BODY);
            assert_eq!(
                found(&one, &modules, &statements(State::Proved)),
                ["the copy of Kalyx.Statements.P.abs differs from its original"],
                "{text}"
            );
        }
    }

    #[test]
    fn premises_restate_the_statement_with_the_registered_parameters() {
        let check = |parameters: &str, body: &str| {
            compared(&modules([KIND, ABS, ""], [KIND, ABS, ""], parameters, body))
        };
        let other = ["its body is not that of the statement Kalyx.Statements.P.ChargeLaws"];
        // Another term, another name that the quantifier binds, a type that
        // the statement leaves out, and a hypothesis less.
        for (from, to) in [
            ("amount span)", "amount 0)"),
            (
                "∀ span, Laws abs readings\n    (fun c amount => charge c amount span)",
                "∀ s, Laws abs readings\n    (fun c amount => charge c amount s)",
            ),
            ("∀ span,", "∀ (span : Int),"),
            ("Usize64 →\n", "\n"),
        ] {
            let body = BODY.replace(from, to);
            assert_ne!(body, BODY);
            assert_eq!(check(PARAMETERS, &body), other, "{body}");
        }
        // A further parameter could stand for a copy without changing the
        // text, and a registered one that is not bound for a name elsewhere.
        assert_eq!(
            check("", BODY),
            ["it binds the parameters (), not the registered ones (readings)"]
        );
        assert_eq!(
            check("(readings abs : Nat → Nat)", BODY),
            ["it binds the parameters (readings abs), not the registered ones (readings)"]
        );
        assert_eq!(
            bound("{a b : f (c : d)} [e : g] «h» (i : (j : k)) {{l : m}}"),
            ["a", "b", "e", "«h»", "i", "l"]
        );
        // A parameter that is not registered is not one the statement may reach.
        let mut unregistered = registry();
        premise(&mut unregistered)["parameters"] = json!([]);
        assert_eq!(
            found(&unregistered, &faithful(), &statements(State::Proved)),
            [
                "it binds the parameters (readings), not the registered ones ()",
                "the statement reaches Kalyx.Statements.P.readings, which is neither copied nor a parameter",
                "Kalyx.Statements.P.readings, declared in Kalyx.Statements.P.Terms, may be what `readings` of the statement or an original refers to",
            ]
        );
        // A premise that is no proposition of its own.
        let opened = modules([KIND, ABS, ""], [KIND, ABS, "open A in"], PARAMETERS, BODY);
        let mut modules = faithful();
        let text = modules
            .get_mut("Kalyx.Statements.Q.Terms")
            .expect("the module");
        *text = text.replace("def Charge", "abbrev Charge");
        let form = [
            "it or the statement Kalyx.Statements.P.ChargeLaws is not a definition `def … : Prop := …`, with parameters only in the premise",
        ];
        assert_eq!(compared(&modules), form);
        assert_eq!(compared(&opened), form);
        // One whose form a comment hides, and a statement with a parameter.
        assert_eq!(check("-- : Prop := a\n", BODY), form);
        let mut modules = faithful();
        let text = modules
            .get_mut("Kalyx.Statements.P.Main")
            .expect("the module");
        *text = text.replace("def ChargeLaws", "def ChargeLaws (n : Nat)");
        assert_eq!(compared(&modules), form);
        // A copy has no parameter of the premise to read.
        let abs = ABS.replace("kindOf c", "kindOf (readings c)");
        assert_eq!(
            compared(&self::modules(
                [KIND, &abs, ""],
                [KIND, &abs, ""],
                PARAMETERS,
                BODY
            )),
            [
                "the copy of Kalyx.Statements.P.abs may read Kalyx.Statements.P.readings, a parameter of the premise alone"
            ]
        );
    }

    #[test]
    fn the_copies_are_exactly_the_definitions_the_statement_reaches() {
        // A copy left out of the registry is no longer compared, so it is
        // reported, even when the copy itself has changed.
        let mut shorter = registry();
        premise(&mut shorter)["copies"] = json!(["Kalyx.Statements.P.abs"]);
        let changed = KIND.replace("0 => 1", "0 => 2");
        let left = modules([KIND, ABS, ""], [&changed, ABS, ""], PARAMETERS, BODY);
        assert_eq!(
            found(&shorter, &left, &statements(State::Proved)),
            [
                "the statement reaches Kalyx.Statements.P.kindOf, which is neither copied nor a parameter",
                "Kalyx.Statements.Q.kindOf, declared in Kalyx.Statements.Q.Terms, may be what `kindOf` of the premise or a copy refers to",
                "Kalyx.Statements.P.kindOf, declared in Kalyx.Statements.P.Terms, may be what `kindOf` of the statement or an original refers to",
            ]
        );
        let unused = "\n/-- Unused. -/\ndef unused : Nat := 0\n";
        let mut longer = registry();
        let copies = premise(&mut longer)["copies"]
            .as_array_mut()
            .expect("the copies");
        copies.push(json!("Kalyx.Statements.P.unused"));
        let more = modules([KIND, ABS, unused], [KIND, ABS, unused], PARAMETERS, BODY);
        assert_eq!(
            found(&longer, &more, &statements(State::Proved)),
            ["Kalyx.Statements.P.unused is registered, but the statement does not reach it"]
        );
        // Two originals of one name have one copy.
        premise(&mut longer)["copies"][2] = json!("Kalyx.Statements.P.abs");
        assert_eq!(
            found(&longer, &faithful(), &statements(State::Proved)),
            ["two of its copies and parameters are named abs"]
        );
        // What both sides import is no original: it has no copy.
        premise(&mut longer)["copies"][2] = json!("Kalyx.Statements.charge");
        assert_eq!(
            found(&longer, &faithful(), &statements(State::Proved)),
            [
                "no module that reaches the generated modules of the target p alone declares Kalyx.Statements.charge",
                "Kalyx.Statements.charge is registered, but the statement does not reach it"
            ]
        );
    }

    #[test]
    fn no_other_declaration_of_one_side_may_carry_a_name_of_the_statement() {
        let consumer = |extra: &str| {
            compared(&modules(
                [KIND, ABS, ""],
                [KIND, ABS, extra],
                PARAMETERS,
                BODY,
            ))
        };
        // A local `Laws` would replace the shared one in the premise alone,
        // also when it is indented, and not when a comment mentions it.
        let local = "\n/-- Not the laws. -/\ndef Laws (abs readings : Nat → Nat) (charge : Nat → Nat → Nat) : Prop := False\n";
        let indented = format!(
            "\nsection\n{}\nend\n",
            local.trim().replace("\n", "\n  ").replace("/--", "  /--")
        );
        for extra in [local, &indented] {
            assert_eq!(
                consumer(extra),
                [
                    "Kalyx.Statements.Q.Laws, declared in Kalyx.Statements.Q.Terms, may be what `Laws` of the premise or a copy refers to"
                ]
            );
        }
        let mentioned =
            "\n/-- An example:\ndef Laws := True\n-/\ntheorem other : True := trivial\n";
        assert_eq!(consumer(mentioned), Vec::<String>::new());
        // So would one in a module that only the consumer imports, in any
        // namespace.
        let mut importing = faithful();
        let charge = "module\n\nnamespace Kalyx.Spec.Q\n\ndef charge (c amount span : Nat) : Nat := 0\n\nend Kalyx.Spec.Q\n";
        importing.insert("Kalyx.Spec.Q.Local".into(), charge.into());
        assert_eq!(compared(&importing), Vec::<String>::new());
        let text = importing
            .get_mut("Kalyx.Statements.Q.Terms")
            .expect("the module");
        *text = text.replacen(
            "public import",
            "public import Kalyx.Spec.Q.Local\npublic import",
            1,
        );
        assert_eq!(
            compared(&importing),
            [
                "Kalyx.Spec.Q.charge, declared in Kalyx.Spec.Q.Local, may be what `charge` of the premise or a copy refers to"
            ]
        );
        // On the provider's side, one in a module that only it imports, and a
        // local definition, which is also one that the statement reaches.
        let mut importing = faithful();
        importing.insert("Kalyx.Spec.P.Local".into(), charge.replace(".Q", ".P"));
        let text = importing
            .get_mut("Kalyx.Statements.P.Terms")
            .expect("the module");
        *text = text.replacen(
            "public import",
            "public import Kalyx.Spec.P.Local\npublic import",
            1,
        );
        assert_eq!(
            compared(&importing),
            [
                "Kalyx.Spec.P.charge, declared in Kalyx.Spec.P.Local, may be what `charge` of the statement or an original refers to"
            ]
        );
        let charge = "\n/-- A local charge. -/\ndef charge (c amount span : Nat) : Nat := 0\n";
        assert_eq!(
            compared(&modules(
                [KIND, ABS, charge],
                [KIND, ABS, ""],
                PARAMETERS,
                BODY
            )),
            [
                "the statement reaches Kalyx.Statements.P.charge, which is neither copied nor a parameter",
                "Kalyx.Statements.P.charge, declared in Kalyx.Statements.P.Terms, may be what `charge` of the statement or an original refers to",
            ]
        );
    }

    #[test]
    fn the_theorem_and_the_module_of_a_premise_are_checked() {
        // The theorem of a planned statement, and of none.
        let unproved =
            ["verification/statements.json registers no proved statement of Kalyx.Proofs.P.laws"];
        for statements in [statements(State::Planned), Vec::new()] {
            assert_eq!(found(&registry(), &faithful(), &statements), unproved);
        }
        // A premise that no module declares.
        let mut nowhere = registry();
        premise(&mut nowhere)["definition"] = json!("Kalyx.Statements.Q.Other");
        let label = "target q: premise Kalyx.Statements.Q.Other: ";
        assert_eq!(
            found(&nowhere, &faithful(), &statements(State::Proved)),
            [format!("{label}no hand-written module declares it")]
        );
        // A premise in a proof module, whose text the statement hash does not
        // cover.
        let (terms, proof) = ("Kalyx.Statements.Q.Terms", "Kalyx.Proofs.Q.Terms");
        let mut proved = faithful();
        let text = proved.remove(terms).expect("the module");
        proved.insert(proof.to_string(), text);
        for module in ["Kalyx.Statements.Q.Main", "Kalyx.Proofs.Q.Main"] {
            let text = proved.get_mut(module).expect("the module");
            *text = text.replace(terms, proof);
        }
        assert_eq!(
            compared(&proved),
            [format!(
                "its module {proof} is a proof module, not of the statement side"
            )]
        );
        // A premise over the generated types of the provider too.
        let mut both = faithful();
        let text = both.get_mut(terms).expect("the module");
        *text = text.replacen(
            "public import",
            "public import KalyxGen.P.Funs\npublic import",
            1,
        );
        assert_eq!(
            compared(&both),
            [format!(
                "its module {terms} does not reach the generated modules of the target alone"
            )]
        );
        // A premise that the stage of the target does not hold.
        let mut unused = faithful();
        let text = unused.get_mut("Kalyx.Proofs.Q.Main").expect("the module");
        *text = text.replace("import Kalyx.Statements.Q.Main\n", "");
        assert_eq!(
            compared(&unused),
            [format!(
                "no proof module of the target imports its module {terms}"
            )]
        );
    }

    #[test]
    fn the_premises_of_two_providers_are_in_two_modules() {
        // The provider `r` proves another function with a statement of its own.
        let mut two = registry();
        let text = two["targets"][0].to_string();
        let text = text
            .replace("Kalyx.Proofs.P", "Kalyx.Proofs.R")
            .replace("#charge", "#pay");
        let mut third: Value = serde_json::from_str(&text).expect("JSON");
        (third["name"], third["module"]) = (json!("r"), json!("R"));
        list(&mut two["targets"]).push(third);
        list(&mut two["targets"][1]["unclosed"]).push(json!("kernel/src/c.rs#pay"));
        let other = json!({"definition": "Kalyx.Statements.Q.Pay", "restates": "Kalyx.Proofs.R.laws",
            "function": "kernel/src/c.rs#pay", "copies": []});
        list(&mut two["targets"][1]["premises"]).push(other);
        let mut modules = faithful();
        side(
            &mut modules,
            "R",
            "",
            "/-- Pay. -/\ndef PayLaws : Prop := Usize64",
        );
        let pay = "\n/-- Pay. -/\ndef Pay : Prop := Usize64\n";
        let mut all = statements(State::Proved);
        let mut paid = all[0].clone();
        paid.name = "Kalyx.Statements.R.PayLaws".into();
        (paid.theorem, paid.module) = ("Kalyx.Proofs.R.laws".into(), "Kalyx.Proofs.R.Main".into());
        all.push(paid);
        let terms = modules
            .get_mut("Kalyx.Statements.Q.Terms")
            .expect("the module");
        let apart = std::mem::replace(
            terms,
            terms.replace("/-- The premise.", &format!("{pay}\n/-- The premise.")),
        );
        assert_eq!(
            found(&two, &modules, &all),
            [
                "target q: premise Kalyx.Statements.Q.Pay: its module Kalyx.Statements.Q.Terms also holds a premise of the target p"
            ]
        );
        let main = modules["Kalyx.Statements.Q.Main"].replace("\n\nend", &format!("{pay}\nend"));
        modules.insert("Kalyx.Statements.Q.Main".into(), main);
        modules.insert("Kalyx.Statements.Q.Terms".into(), apart);
        assert_eq!(found(&two, &modules, &all), Vec::<String>::new());
    }

    /// The list `value`.
    fn list(value: &mut Value) -> &mut Vec<Value> {
        value.as_array_mut().expect("a list")
    }

    #[test]
    fn a_name_that_two_modules_declare_fails() {
        // The problems with two modules of one namespace and these texts.
        let with = |texts: [&str; 2]| {
            let mut modules = faithful();
            for (module, text) in ["Kalyx.Spec.A", "Kalyx.Spec.B"].into_iter().zip(texts) {
                let text = format!("module\n\nnamespace Kalyx.Spec\n\n{text}\n\nend Kalyx.Spec\n");
                modules.insert(module.into(), text);
            }
            compared(&modules)
        };
        let twice = |one: &str, other: &str| {
            vec![format!(
                "Kalyx.Spec.a is declared twice, in Kalyx.Spec.{one} and in Kalyx.Spec.{other}"
            )]
        };
        // The names of two private declarations are not the same.
        assert_eq!(with(["private def a := 0"; 2]), Vec::<String>::new());
        assert_eq!(with(["def a := 0"; 2]), twice("A", "B"));
        assert_eq!(with(["def a := 0", "private def a := 0"]), twice("A", "B"));
        assert_eq!(with(["", "def a := 0\ndef a := 1"]), twice("B", "B"));
        assert_eq!(with(["", "def a := `(\nsection)\nend"]).len(), 1);
        // What may hide a name, a declaration or a scope, or misplaces one.
        for text in [
            "def a™ := 0",
            "macro \"m\" : command => `(end Kalyx.Spec)",
            "namespace A theorem t : True := trivial end A",
            "end A",
            "with_weak_namespace A def b := 0",
            "def a (x : B × C) := x.1def b := 0",
            "def a (x : B) := x⁻¹end Kalyx.Spec",
            "def«a» := 0",
            "def a := if «b»then 1 else 0",
            "def a (x : Int) := x = 1 \\/-1 = x",
            "def a := do let x <--b; pure x",
            "def a := B ×ᵤ'c'",
            "notation:65r\"a\" => 0",
            "def «a..» := 0",
            "def «a{» := 0",
            "def «a)» := 0",
            "def «a\u{1}» := 0",
            "'\"'",
        ] {
            assert_eq!(
                with(["", text]),
                ["line 5 of Kalyx.Spec.B may change a name in a way that this check does not read"],
                "{text}"
            );
        }
    }

    #[test]
    fn each_committed_statement_is_found_by_its_name() {
        let tree = Tree::load(&repo::root()).expect("the repository is readable");
        let below = format!("{}/{}/", LAYOUT.project, LAYOUT.namespace);
        let lean = tree
            .texts()
            .filter(|(path, _)| path.starts_with(&below) && path.ends_with(".lean"));
        let module = |path: &str| {
            let file = path[LAYOUT.project.len() + 1..].trim_end_matches(".lean");
            file.replace('/', ".")
        };
        let modules = Modules::from_iter(lean.map(|(path, text)| (module(path), text.to_string())));
        let (index, problems) = Index::new(&modules);
        assert_eq!(problems, Vec::<String>::new());
        let text =
            fs::read_to_string(repo::root().join(LAYOUT.statements)).expect("the statements");
        let statements = guard::load_statements(&text, &LAYOUT)
            .expect("statements")
            .statements;
        let refinements = "Kalyx.Statements.";
        for statement in &statements {
            let (_, found) = index.find(&statement.name).expect(&statement.name);
            // The text check of a premise reads a statement in this form alone.
            assert!(
                found
                    .proposition()
                    .is_some_and(|(binders, _)| binders.is_empty()),
                "{} is not a line `def … : Prop := …` without an attribute, a modifier or a parameter, in an `@[expose] public section`",
                statement.name
            );
        }
        assert!(
            statements
                .iter()
                .filter(|s| s.name.starts_with(refinements))
                .count()
                > 100
        );
    }

    #[test]
    fn the_elaborated_sides_agree_up_to_the_identified_names() {
        // The text of each is that of its statement, whatever Lean reads in it.
        let (modules, targets, statements) = stages(&PREMISES);
        let text = problems(&LAYOUT, &modules, &targets, &statements);
        assert_eq!(text, Vec::<String>::new());
        let against = |name: &str, ours: &[String], theirs: &[String]| {
            let at = PREMISES.iter().position(|premise| *premise == name);
            let premise = &targets[1].premises[at.expect("a premise")];
            differences(premise, (&targets[1], ours), (&targets[0], theirs))
        };
        let sides = |name: &str| {
            [PremiseSide::Consumer, PremiseSide::Provider].map(|side| printed(side, name).lines)
        };
        // The faithful premise takes its matcher and its proof from no earlier
        // definition, as its statement does, its target cuts the function, its
        // parameter is implicit, and a constant has the name of that.
        let [adds, theirs] = sides("Adds");
        assert_eq!(adds, theirs);
        assert_eq!(against("Adds", &adds, &theirs), Vec::<String>::new());
        // As are the sides of one that reaches a type without constructors, a
        // constant of a module that both build, and two with a name that Lean's
        // compiler gave a library: these have lines of their own.
        let [kept, theirs] = sides("kept");
        assert_eq!(kept, theirs);
        for line in [
            "inductive copy#0 = 0 0 []",
            "inductive const.List.map._redArg = 0 0 []",
            "inductive generated.Option.all._redArg = 0 0 []",
            "value const.Kalyx.Statements.limit = ",
        ] {
            assert!(kept.iter().any(|own| own.starts_with(line)), "{line}");
        }
        // No side has a problem beside itself.
        for name in PREMISES {
            for side in sides(name) {
                assert_eq!(against(name, &side, &side), Vec::<String>::new());
            }
        }
        // A constant of a module that both build may still differ.
        let [ours, theirs] = sides("staged");
        assert_eq!(
            against("staged", &ours, &theirs),
            ["value const.Kalyx.Statements.stage differs: …(nat 2)… against …(nat 1)…"]
        );
        // A copy has the name that the registry gives its original.
        let edited = |line: &String| line.replace("Fin.mk[] ", "Fin.last[] ");
        let found = against("Adds", &Vec::from_iter(adds.iter().map(edited)), &adds);
        let named = "value copy#1 (Kalyx.Statements.P.3\", \") differs: …";
        assert!(
            found.iter().any(|found| found.starts_with(named)),
            "{found:?}"
        );
        // What the text does not show: what a name, a notation, a macro or an
        // instance stands for, a variable and the type of a parameter; the
        // statement and the parameters come before the lines of a constant.
        for (name, constants) in [
            ("opened", ["High.bound[]", "Low.bound[]"]),
            ("notated", ["Nat.mul[]", "HAdd.hAdd["]),
            ("expanded", ["Nat.mul[]", "HAdd.hAdd["]),
            ("scaled", ["Q.instAddNat", "const.instAddNat[]"]),
            ("joined", ["Q.counts[]", "P.counts[]"]),
            ("varied", ["(fun default const.Nat[]", "limit[]"]),
            ("typed", ["const.id[", " const.Nat[])"]),
            ("odd", ["(param .?u)", "(param .?u\\32;"]),
        ] {
            let [ours, theirs] = sides(name);
            let found = &against(name, &ours, &theirs)[0];
            let start = ["statement", "parameter#0"][usize::from(name == "typed")];
            assert!(found.starts_with(&format!("{start} differs: …")), "{found}");
            assert!(constants.iter().all(|name| found.contains(name)), "{found}");
        }
        // What is not the same never shows alike (`odds` of `basic.lean`),
        // nor do the values of an `opaque` copy and of an external declaration,
        // or a definition and an `opaque` constant of one value.
        let [ours, theirs] = sides("odd").map(|lines| {
            let keys = [
                "opaque copy#1",
                "value copy#1",
                "value generated.core.width",
            ];
            let of = |line: &&String| keys.iter().any(|key| line.starts_with(key));
            let parts = lines[0].split("const.And[] ").skip(4).map(String::from);
            Vec::from_iter(parts.chain(lines.iter().filter(of).cloned()))
        });
        assert_eq!((ours.len(), theirs.len()), (16, 16));
        for (one, other) in ours.iter().zip(&theirs) {
            assert_ne!(one, other);
        }
        // A line that is not whole, not in its place, there twice or missing is
        // a problem of each side, also where both have it.
        let adds_edits = r#"statement = |other = |no statement
parameter#0 = |parameter#1 = |line 1 not whole or not in its place
[] (forall|(forall|line 1 not whole or not in its place
(bvar 0)|(bvar )|line 2 not whole or not in its place
(bvar 0)|(bvar 0|line 2 not whole or not in its place
Kind[] const.Nat[])|Kind[] const.Nat[]))|line 7 not whole or not in its place
value copy#3 = |value copy#1 = |line 23 not whole or not in its place
value copy#3 = |value copy#0 = |line 23 not whole or not in its place
type copy#0 = |type copy#0 =|no line of copy#0
type copy#0 = |type copy#0.x = |copy#0.x, which no term names
const.Eq, ||no line of const.Eq
const.Eq, |const.Eq, const.Eq, |const.Eq twice
const.Eq, |const.Eq, const.Ne, |const.Ne, which no term names
value copy#1 = |value copy#0.x = |no definition of the copy of Kalyx.Statements.P.3", "
type copy#0 = |type const.Eq = |const.Eq twice
value copy#0 = |value const.Eq = |const.Eq twice
inductive copy#2 = |inductive copy#0 = |copy#0 twice
type copy#0 = |opaque copy#0 = (bvar 0)¶type copy#0 = |copy#0 twice
type copy#0 = |type parameter#0 = |line 7 not whole or not in its place
(bvar 0)|(bvar x)|line 2 not whole or not in its place
[generated.charge.Kind.Ordinary, |[, |line 4 not whole or not in its place"#;
        // The line of a library, of which more in `Adds` than are told.
        let module_edits = r"module.Init.Prelude = |module.Init.Prelude x = |line 2 not whole or not in its place
module.Init.Prelude = |module. = |line 2 not whole or not in its place
module.Init.Prelude = |module.Kalyx.A = |line 2 not whole or not in its place
module.Init.Prelude = |module.KalyxGen.A = |line 2 not whole or not in its place
module.Init.Prelude = |modules.Init = |line 2 not whole or not in its place
[const.Eq, const.Nat]|[]|line 2 not whole or not in its place
[const.Eq, |[copy#0, |line 2 not whole or not in its place
const.Nat[]|const.N-t[]|line 1 not whole or not in its place";
        let level_edits =
            "(param .b)]|(param .b), (param .a)]|line 7 not whole or not in its place";
        for (name, edits) in [
            ("Adds", adds_edits),
            ("staged", module_edits),
            ("odd", level_edits),
        ] {
            let text = sides(name)[0].join("\n");
            for line in edits.lines() {
                let mut parts = line.split('|');
                let [from, to, problem] = [(); 3].map(|()| parts.next().expect("three parts"));
                assert!(text.contains(from), "{line}");
                let text = text.replacen(from, &to.replace('¶', "\n"), 1);
                let lines = Vec::from_iter(text.lines().map(String::from));
                let found = against(name, &lines, &lines);
                for target in ["q", "p"] {
                    let problem = format!("{target} printed {problem}");
                    assert!(found.contains(&problem), "{line}: {found:?}");
                }
            }
        }
        // So is a line of either side alone.
        let alone = "only q printed value copy#3 (Kalyx.Statements.P.Agrees)".to_string();
        assert!(against("Adds", &adds, &adds[..adds.len() - 1]).contains(&alone));
        // A premise that no other target proves is a problem, not left out.
        let (found, left) = super::compared(&targets[1..], &BTreeSet::new(), &|_| true, &[]);
        assert_eq!((found.len(), left.len()), (PREMISES.len(), 0));
        let more = against("Adds", &adds[..1], &adds);
        assert!(more.len() == SHOWN + 1 && more[SHOWN].ends_with(" more differences"));
    }

    #[test]
    fn each_side_prints_its_terms() {
        let (modules, targets, statements) = stages(&PREMISES);
        for (target, side, tag) in [
            (&targets[1], PremiseSide::Consumer, "Q"),
            (&targets[0], PremiseSide::Provider, "P"),
        ] {
            let read = input(&LAYOUT, &modules, &targets, &statements, target);
            let (input, sides) = read.expect("what the printer reads");
            assert_eq!(
                sides,
                PREMISES.map(|name| (side, format!("Kalyx.Statements.Q.{name}")))
            );
            // The names are data, by their segments, whatever these hold, and
            // it reads the module of the propositions alone, no proof.
            let of = |name: &str| json!(["Kalyx", "Statements", tag, name]);
            let copies = ["levelOf", "3\", \"", "Stands", "Agrees"].map(of);
            let expected = json!({"consumer": tag == "Q", "proposition": of("Adds"),
                "parameters": [["Kalyx", "Statements", "P", "readings"]], "copies": copies});
            assert_eq!(input["sides"][0], expected);
            let rest = json!([input["modules"], input["target"], input["generated"]]);
            assert_eq!(rest, json!([[of("Main")], ["KalyxGen", tag], ["KalyxGen"]]));
            let text = PRINTED[side as usize];
            let hash = text.lines().next();
            assert_eq!(hash, Some(&*made(&input)), "print the fixture again");
            // Lines that end early, are of another side or go on are no terms.
            let of = |name| {
                Err(format!(
                    "the terms of Kalyx.Statements.Q.{name} are not whole"
                ))
            };
            let short = text.split("premise 10 lines").next().expect("a part");
            assert_eq!(parse(short, &sides), of("odd"));
            let other = text.replacen("premise 1 ", "premise 2 ", 1);
            assert_eq!(parse(&other, &sides), of("typed"));
            assert!(parse(text, &sides[..10]).is_err());
        }
        let missing = input(&LAYOUT, &modules, &targets, &[], &targets[0]).expect_err("none");
        assert!(missing.ends_with(": no hand-written module declares Kalyx.Proofs.P.Adds"));
    }
}
