//! The syntax of a line of the session: a request of an operation, with its
//! operands by role, a binding `let NAME = ...`, or a command that starts with
//! `:`. Nothing of it is in the dispatch table of the library.
//!
//! The places of a problem are bytes of the whole line, counted from 0.

use kalyx::Request;
use kalyx::command::{OperationMeta, RolePresence, operation};

use crate::options::{BOTH, DEADLINE, LIMITS, Settings, Startup, WORK, decimal, nanoseconds};

/// The operation whose input a line is that starts with no operation.
const EXPRESSION: &str = "literal";

/// The operations whose input starts with their own name, as the grammar of a
/// definition, `fn f(x) = x + 1`, and of a call, `call f(2)`, asks for.
const NAME_IN_INPUT: [&str; 2] = ["fn", "call"];

/// What a line asks for.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Line {
    /// Nothing: the line is empty or white space.
    Blank,
    /// `:quit` or `:exit`: the end of the session.
    Quit,
    /// `:help`: the whole help, or that of an operation.
    Help(Option<&'static OperationMeta>),
    /// A request.
    Run(Box<Calculation>),
}

/// A request of a line, with its options.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Calculation {
    /// The name that a `let` binds the value to.
    pub name: Option<String>,
    /// What the options before the request change for it alone.
    pub changes: Changes,
    /// The request, whose versions are not set yet.
    pub request: Request,
}

/// What the options of a line change, beside the variable, for its request.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Changes {
    settings: Settings,
    work: Option<u64>,
    deadline: Option<u64>,
}

impl Changes {
    /// The limits and the time of the request, in a session started with
    /// `startup`.
    #[must_use]
    pub fn applied(&self, startup: &Startup) -> Startup {
        let limits = self.settings.applied(startup.limits);
        Startup {
            limits: self
                .work
                .map_or(limits, |units| limits.with_max_work(units)),
            deadline: self.deadline.or(startup.deadline),
        }
    }
}

/// A line that asks for nothing that the session can run, and the place of the
/// problem: the bytes `start..end` of the line.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Usage {
    /// What is wrong.
    pub problem: String,
    /// The first byte of the place.
    pub start: usize,
    /// The byte after the place, `start` for an empty one.
    pub end: usize,
}

impl Usage {
    fn new(problem: impl Into<String>, start: usize, end: usize) -> Self {
        Self {
            problem: problem.into(),
            start,
            end,
        }
    }
}

/// Reads `bytes`, a line without its line feed.
///
/// # Errors
///
/// The first problem of the line, in this order: it is not UTF-8; it is a
/// command that is unknown or does not take what follows it; an option is
/// unknown, is repeated or has no valid value, from left to right; `--work`
/// stands beside a `--limits` that sets the same limit; no calculation follows
/// the options, or a command does; a `let` has no name, no `=` or no
/// calculation; a text or an entry is malformed, from left to right; or the
/// operation lacks its input, or operands that it requires.
pub fn read(bytes: &[u8]) -> Result<Line, Usage> {
    let bytes = bytes.strip_suffix(b"\r").unwrap_or(bytes);
    let line = std::str::from_utf8(bytes).map_err(|error| {
        let start = error.valid_up_to();
        let end = error
            .error_len()
            .map_or(bytes.len(), |length| start + length);
        Usage::new("the line is not UTF-8", start, end)
    })?;
    let start = skip(line, 0);
    if start == line.len() {
        return Ok(Line::Blank);
    }
    if line[start..].starts_with(':') {
        return command(line, start);
    }
    let (variable, changes, at) = options(line, start)?;
    if at == line.len() {
        let end = trimmed(line, start, at);
        return Err(Usage::new("an option needs an operation", start, end));
    }
    if at > start && line[at..].starts_with(':') {
        let problem = "a command that starts with `:` takes no option";
        return Err(Usage::new(problem, at, word_end(line, at)));
    }
    let (name, at) = binding(line, at)?;
    let (operation, input, operands) = calculation(line, at)?;
    let mut request = Request::new(operation, variable, &input);
    for (role, text) in operands {
        request = request.with_operand(role, &text);
    }
    Ok(Line::Run(Box::new(Calculation {
        name: name.map(str::to_string),
        changes,
        request,
    })))
}

/// The first byte of `line` from `at` on that is not ASCII white space, or its
/// end.
fn skip(line: &str, at: usize) -> usize {
    let rest = &line.as_bytes()[at..];
    let space = rest.iter().take_while(|byte| byte.is_ascii_whitespace());
    at + space.count()
}

/// The end of the word that starts at `at`: the first ASCII white space after
/// it, or the end of the line.
fn word_end(line: &str, at: usize) -> usize {
    let rest = &line.as_bytes()[at..];
    let word = rest.iter().take_while(|byte| !byte.is_ascii_whitespace());
    at + word.count()
}

/// `end` without the ASCII white space before it, but not below `start`.
fn trimmed(line: &str, start: usize, end: usize) -> usize {
    start + line[start..end].trim_ascii_end().len()
}

/// The command of `line` at `start`, a `:`.
fn command(line: &str, start: usize) -> Result<Line, Usage> {
    let end = word_end(line, start);
    let name = &line[start..end];
    let from = skip(line, end);
    let to = trimmed(line, from, line.len());
    let rest = &line[from..to];
    let run = |request: Request| {
        Ok(Line::Run(Box::new(Calculation {
            name: None,
            changes: Changes::default(),
            request,
        })))
    };
    match name {
        ":quit" | ":exit" | ":vars" if !rest.is_empty() => {
            let problem = format!("{name} takes nothing after it");
            Err(Usage::new(problem, from, to))
        }
        ":get" if rest.is_empty() => Err(Usage::new(":get needs a name", start, end)),
        ":get" | ":clear" | ":help" if word_end(line, from) < to => {
            Err(Usage::new(format!("{name} takes one name"), from, to))
        }
        ":quit" | ":exit" => Ok(Line::Quit),
        ":vars" => run(Request::new("session-vars", "", "")),
        ":get" => run(Request::new("session-get", "", "").with_operand("name", rest)),
        ":clear" if rest.is_empty() => run(Request::new("session-clear", "", "")),
        ":clear" => run(Request::new("session-clear", "", "").with_operand("name", rest)),
        ":help" if rest.is_empty() => Ok(Line::Help(None)),
        ":help" => match operation(rest) {
            Some(found) => Ok(Line::Help(Some(found))),
            None => Err(Usage::new("no such operation", from, to)),
        },
        _ => Err(Usage::new("unknown command", start, end)),
    }
}

/// The options of `line` from `at` on, each `--` and an ASCII letter to the
/// next white space, with its value in the word after it: the variable, the
/// other changes, and where the options end.
fn options(line: &str, mut at: usize) -> Result<(&str, Changes, usize), Usage> {
    let mut variable = None;
    let mut settings = None;
    let mut changes = Changes::default();
    let mut names: Vec<(&str, usize)> = Vec::new();
    while let [b'-', b'-', letter, ..] = line.as_bytes()[at..]
        && letter.is_ascii_alphabetic()
    {
        let name_end = word_end(line, at);
        let name = &line[at..name_end];
        let from = skip(line, name_end);
        let to = word_end(line, from);
        let value = &line[from..to];
        let problem = match name {
            "--var" => "--var needs a name",
            "--limits" => LIMITS,
            "--work" => WORK,
            "--deadline" => DEADLINE,
            _ => return Err(Usage::new("unknown option", at, name_end)),
        };
        if value.is_empty() {
            return Err(Usage::new(problem, at, name_end));
        }
        let invalid = || Usage::new(problem, from, to);
        match name {
            "--var" => variable = Some(value),
            "--limits" => settings = Some(Settings::read(value).ok_or_else(invalid)?),
            "--work" => changes.work = Some(decimal(value).ok_or_else(invalid)?),
            _ => changes.deadline = Some(nanoseconds(value).ok_or_else(invalid)?),
        }
        if names.iter().any(|(seen, _)| *seen == name) {
            let problem = format!("{name} may not be repeated");
            return Err(Usage::new(problem, at, name_end));
        }
        names.push((name, at));
        at = skip(line, to);
    }
    changes.settings = settings.unwrap_or_default();
    if changes.work.is_some() && changes.settings.sets_work() {
        // The option that comes later is in conflict with the one before it.
        let later = names
            .iter()
            .rev()
            .find(|(name, _)| matches!(*name, "--work" | "--limits"));
        let (name, start) = later.copied().unwrap_or(("", at));
        return Err(Usage::new(BOTH, start, start + name.len()));
    }
    Ok((variable.unwrap_or(""), changes, at))
}

/// The name of the `let` of `line` at `at`, and where its calculation starts;
/// no name and `at` when the word there is not `let`.
fn binding(line: &str, at: usize) -> Result<(Option<&str>, usize), Usage> {
    let end = word_end(line, at);
    if &line[at..end] != "let" {
        return Ok((None, at));
    }
    let from = skip(line, end);
    let found = line[from..].find('=').map(|length| from + length);
    match found {
        Some(equals) if equals > from && skip(line, equals + 1) < line.len() => {
            let name = &line[from..trimmed(line, from, equals)];
            Ok((Some(name), skip(line, equals + 1)))
        }
        _ => {
            let problem = "expected let NAME = CALCULATION";
            Err(Usage::new(problem, at, trimmed(line, at, line.len())))
        }
    }
}

/// An operand of a line: its role and its text.
type Entry<'a> = (&'a str, String);

/// The operation, the input and the operands of `line` from `start` on. A
/// calculation that does not start with the name of an operation is the input
/// of [`EXPRESSION`].
fn calculation(line: &str, start: usize) -> Result<(&str, String, Vec<Entry<'_>>), Usage> {
    let end = trimmed(line, start, line.len());
    let word = word_end(line, start);
    let (found, from) = match operation(&line[start..word]) {
        Some(found) => (Some(found), word),
        None => (operation(EXPRESSION), start),
    };
    let Some(found) = found else {
        return Err(Usage::new("no such operation", start, word));
    };
    let from = skip(line, from);
    let mut input = String::new();
    let mut operands = Vec::new();
    if found.reads_input() {
        let named = NAME_IN_INPUT.contains(&found.name());
        let (read, stop) = text(line, if named { start } else { from })?;
        if stop < line.len() {
            operands = entries(line, stop + 1)?;
        }
        // Nothing after the name is no input, also where the text holds it.
        if stop == from {
            return Err(Usage::new("missing INPUT", start, end));
        }
        input = read;
    } else if from < line.len() {
        operands = entries(line, from)?;
    }
    let missing: Vec<&str> = found
        .roles()
        .iter()
        .filter(|role| {
            matches!(
                role.presence(),
                RolePresence::Required | RolePresence::RequiredRepeatable
            )
        })
        .map(|role| role.name())
        .filter(|name| operands.iter().all(|(role, _)| role != name))
        .collect();
    if missing.is_empty() {
        Ok((found.name(), input, operands))
    } else {
        let problem = format!("missing operand {}", missing.join(", "));
        Err(Usage::new(problem, start, end))
    }
}

/// The entries `ROLE=TEXT` of `line` from `at` on, separated by `;`.
fn entries(line: &str, mut at: usize) -> Result<Vec<Entry<'_>>, Usage> {
    let mut found = Vec::new();
    loop {
        at = skip(line, at);
        let length = line[at..].find(['=', ';', '\\']);
        let stop = length.map_or(line.len(), |length| at + length);
        let end = trimmed(line, at, stop);
        match line.as_bytes().get(stop) {
            Some(b'\\') => {
                let problem = "the role of an operand holds a backslash";
                return Err(Usage::new(problem, stop, stop + 1));
            }
            Some(b'=') if at == end => {
                return Err(Usage::new("an operand has an empty role", stop, stop));
            }
            Some(b'=') => {}
            _ if at == end => return Err(Usage::new("an operand is empty", at, at)),
            _ => return Err(Usage::new("an operand has no `=`", at, end)),
        }
        let (read, next) = text(line, stop + 1)?;
        found.push((&line[at..end], read));
        if next == line.len() {
            return Ok(found);
        }
        // `next` is the byte of the `;` that ends the entry.
        at = next + 1;
    }
}

/// The text of `line` from `at` on, without the white space around it, and
/// where it ends: at a `;` outside every bracket and string, or at the end of
/// the line. A `\` writes the character after it as text; a string from `"` to
/// `"` is copied as it is, for the library to read.
fn text(line: &str, at: usize) -> Result<(String, usize), Usage> {
    let mut read = String::new();
    // The length of `read` without white space that nothing follows.
    let mut kept = 0;
    let mut depth: usize = 0;
    let mut at = skip(line, at);
    while let Some(character) = line[at..].chars().next() {
        let mut next = at + character.len_utf8();
        match character {
            ';' if depth == 0 => break,
            '\\' => {
                let Some(escaped) = line[next..].chars().next() else {
                    return Err(Usage::new("a backslash ends the line", at, next));
                };
                next += escaped.len_utf8();
                read.push(match escaped {
                    't' => '\t',
                    'n' => '\n',
                    'r' => '\r',
                    '\\' | ';' | '"' | '(' | ')' | '[' | ']' | '{' | '}' | ' ' => escaped,
                    _ => return Err(Usage::new("an unknown escape", at, next)),
                });
                kept = read.len();
            }
            '"' => {
                next = string_end(line, next);
                read.push_str(&line[at..next]);
                kept = read.len();
            }
            _ => {
                match character {
                    '(' | '[' | '{' => depth += 1,
                    ')' | ']' | '}' => depth = depth.saturating_sub(1),
                    _ => {}
                }
                read.push(character);
                if !character.is_ascii_whitespace() {
                    kept = read.len();
                }
            }
        }
        at = next;
    }
    read.truncate(kept);
    Ok((read, at))
}

/// The byte after the `"` that ends the string whose content starts at `at`,
/// or the end of the line. A `\` keeps the character after it in the string.
fn string_end(line: &str, at: usize) -> usize {
    let mut characters = line[at..].char_indices();
    while let Some((index, character)) = characters.next() {
        match character {
            '"' => return at + index + 1,
            '\\' => {
                characters.next();
            }
            _ => {}
        }
    }
    line.len()
}
