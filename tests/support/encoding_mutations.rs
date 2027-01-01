//! The seeds and the mutations of encoded values, for the mutation tests in
//! `tests/encoding_mutations.rs` and for the allocation check in
//! `checks/allocation/`.
//!
//! `encoding_seeds.tsv` has one seed in each row: its name; its group; `light`,
//! `heavy` or `malformed`, where decoding a heavy one factors a polynomial or
//! isolates roots again; the result of decoding it under the default limits,
//! `ok` or the kind of the error; and its bytes in hexadecimal, one word for
//! each field. A letter in front of a word says what the field is:
//!
//! | Letter | Field |
//! | --- | --- |
//! | `t` | the tag of a value, of a stage or of a key, or the shape of a term or of a node of syntax: one byte |
//! | `c` | a code, a flag or a sign: one byte |
//! | `n` | an unsigned integer: a count, a length, an index or a magnitude |
//! | `l` | the length of the payload in the braces that follow it |
//! | none | any other bytes |
//!
//! `[ x | y ]` holds the entries of a table. The number in front of the table is
//! its count, and a second table right behind the first one shares it.
//! `( x )` holds a value inside another one, from its tag on. A lone `-` is the
//! empty input.
//!
//! The random choices of mutation `index` depend on the seed of the run plus
//! `index` only. Its operator is `index mod 6`, its seed row `index / 6 mod 140`,
//! and it is decoded under the default or under the tight limits, by the parity of
//! `index / 6 + index / 840`. Every 1,680 mutations in a row thus go through all
//! operators, all seeds and both limits.

use std::fmt;
use std::ops::Range;

use kalyx::context::CancelFlag;
use kalyx::encoding::encode_value;
use kalyx::value::{VALUE_KINDS, Value};
use kalyx::{Context, ErrorKind, FaultKind, Limits};

use crate::support::Sequence;

const TABLE: &str = include_str!("encoding_seeds.tsv");

/// The number of seeds.
pub const SEEDS: usize = 140;

/// The names of the six operators, in the order of their numbers.
pub const OPERATORS: [&str; 6] = [
    "flip a bit or replace a byte",
    "truncate",
    "append bytes",
    "overwrite the version, a tag or a code",
    "overwrite a number",
    "exchange, repeat or splice parts",
];

// ---------------------------------------------------------------------------
// Seeds

/// One row of the seed table.
pub struct Seed {
    pub name: &'static str,
    pub group: &'static str,
    pub class: &'static str,
    pub expected: &'static str,
    /// The bytes with their marks.
    pub fields: &'static str,
}

impl Seed {
    /// The fields after the version byte, which can stand inside another value;
    /// `None` for an input without this version byte or without anything
    /// behind it.
    fn body(&self) -> Option<&'static str> {
        self.fields.strip_prefix("01 ")
    }
}

/// The rows of the seed table.
pub fn seeds() -> Vec<Seed> {
    let rows = TABLE.lines().skip(1).map(|line| {
        let columns: Vec<&str> = line.split('\t').collect();
        let [name, group, class, expected, fields] = columns[..] else {
            panic!("a row without five columns: {line}");
        };
        Seed {
            name,
            group,
            class,
            expected,
            fields,
        }
    });
    rows.collect()
}

/// What a field is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FieldKind {
    Tag,
    Code,
    Number,
    Length,
    Other,
}

/// The entries of a table and the field that counts them.
#[derive(Clone, Debug)]
pub struct Table {
    pub count: Option<Range<usize>>,
    pub entries: Vec<Range<usize>>,
}

/// A payload with a length in front of it.
#[derive(Clone, Debug)]
pub struct Payload {
    pub length: Range<usize>,
    pub content: Range<usize>,
}

/// An input and the places of its parts.
#[derive(Clone, Debug, Default)]
pub struct Spelling {
    pub bytes: Vec<u8>,
    /// All fields in their order, which together are the whole input.
    pub fields: Vec<(FieldKind, Range<usize>)>,
    pub tables: Vec<Table>,
    /// The values inside the input.
    pub bodies: Vec<Range<usize>>,
    pub payloads: Vec<Payload>,
    /// The part between `<` and `>`, which a seed has when a shell stands around
    /// it, and otherwise nothing.
    seed: Option<Range<usize>>,
}

/// A part that is not closed yet.
enum Open {
    Table(Table, usize),
    Body(usize),
    Payload(Range<usize>, usize),
}

impl Spelling {
    /// Reads marked bytes.
    pub fn read(text: &str) -> Self {
        let mut read = Self::default();
        let mut open: Vec<Open> = Vec::new();
        // The number that would count a table which begins here.
        let mut count: Option<Range<usize>> = None;
        for word in text.split_whitespace() {
            let at = read.bytes.len();
            let before = count.take();
            match word {
                "-" => {}
                "<" => read.seed = Some(at..at),
                ">" => read.seed = read.seed.take().map(|seed| seed.start..at),
                "(" => open.push(Open::Body(at)),
                "[" => {
                    let entries = Vec::new();
                    let table = Table {
                        count: before,
                        entries,
                    };
                    open.push(Open::Table(table, at));
                }
                "{" => match read.fields.last() {
                    Some((FieldKind::Length, length)) => {
                        open.push(Open::Payload(length.clone(), at));
                    }
                    _ => panic!("a payload without its length: {text}"),
                },
                "|" => match open.last_mut() {
                    Some(Open::Table(table, start)) => {
                        table.entries.push(*start..at);
                        *start = at;
                    }
                    _ => panic!("an entry outside a table: {text}"),
                },
                ")" | "]" | "}" => match (word, open.pop()) {
                    (")", Some(Open::Body(start))) => read.bodies.push(start..at),
                    ("]", Some(Open::Table(mut table, start))) => {
                        table.entries.push(start..at);
                        count.clone_from(&table.count);
                        read.tables.push(table);
                    }
                    ("}", Some(Open::Payload(length, start))) => {
                        let content = start..at;
                        read.payloads.push(Payload { length, content });
                    }
                    _ => panic!("a part closed where none is open: {text}"),
                },
                _ => {
                    let (kind, digits) = field(word);
                    read.bytes.extend(from_hex(digits));
                    let place = at..read.bytes.len();
                    if kind == FieldKind::Number {
                        count = Some(place.clone());
                    }
                    read.fields.push((kind, place));
                }
            }
        }
        assert!(open.is_empty(), "a part that is not closed: {text}");
        read
    }

    /// The whole input or, half of the time, the part of the seed in it.
    fn region(&self, random: &mut Sequence) -> Range<usize> {
        let whole = 0..self.bytes.len();
        match &self.seed {
            Some(seed) if random.index(2) == 0 => seed.clone(),
            _ => whole,
        }
    }

    /// The input with `with` in place of the bytes at `at`. When `rewrites`
    /// holds and a payload with a length is changed, so is its length.
    fn replaced(&self, at: Range<usize>, with: &[u8], rewrites: bool) -> Vec<u8> {
        let changed = self.payloads.iter().find(|payload| {
            let content = &payload.content;
            let is_appended = at.start == content.end && at.end == content.end;
            content.start <= at.start && (at.start < content.end || is_appended)
        });
        let mut head = self.bytes[..at.start].to_vec();
        if let (true, Some(Payload { length, content })) = (rewrites, changed) {
            let kept = (at.start - content.start) + content.end.saturating_sub(at.end);
            drop(head.splice(length.clone(), number((kept + with.len()) as u128)));
        }
        [&head[..], with, &self.bytes[at.end..]].concat()
    }
}

/// What a word with a letter in front is, and its digits.
fn field(word: &str) -> (FieldKind, &str) {
    let kinds = [
        ('t', FieldKind::Tag),
        ('c', FieldKind::Code),
        ('n', FieldKind::Number),
        ('l', FieldKind::Length),
    ];
    for (letter, kind) in kinds {
        if let Some(digits) = word.strip_prefix(letter) {
            return (kind, digits);
        }
    }
    (FieldKind::Other, word)
}

/// The bytes of an even number of hexadecimal digits.
pub fn from_hex(digits: &str) -> Vec<u8> {
    let value = |digit: u8| match char::from(digit).to_digit(16) {
        Some(value) => value as u8,
        None => panic!("no hexadecimal digits: {digits}"),
    };
    let pairs = digits.as_bytes().chunks(2);
    pairs
        .map(|pair| match pair {
            [high, low] => value(*high) * 16 + value(*low),
            _ => panic!("an odd number of digits: {digits}"),
        })
        .collect()
}

/// The canonical bytes of an unsigned integer: its digits to the base 255, the
/// least one first, and `FF`.
pub fn number(mut value: u128) -> Vec<u8> {
    let mut bytes = Vec::new();
    while value > 0 {
        bytes.push((value % 255) as u8);
        value /= 255;
    }
    bytes.push(0xFF);
    bytes
}

/// The value of the digits in front of an `FF`, at most `u128::MAX`.
pub fn number_value(bytes: &[u8]) -> u128 {
    let digits = bytes.split(|byte| *byte == 0xFF).next().unwrap_or(&[]);
    digits.iter().rev().fold(0, |value: u128, digit| {
        value.saturating_mul(255).saturating_add(u128::from(*digit))
    })
}

// ---------------------------------------------------------------------------
// Shells

/// Values with a place `@` for another one: a list, a tuple, a record, a map
/// with a key of each form, a repeated value, a cursor over a list, a product of
/// one list, a zip in which the value waits, a function that has captured it, and a
/// map by such a function.
pub const SHELLS: [&str; 12] = [
    "t45 n01FF [ ( @ ) ]",
    "t46 n01FF [ ( @ ) ]",
    "t47 n01FF [ n01FF 61 ( @ ) ]",
    "t48 n01FF [ t00 c00 ( @ ) ]",
    "t48 n01FF [ t01 c00 n01FF ( @ ) ]",
    "t48 n01FF [ t02 n01FF 61 ( @ ) ]",
    "t49 n01FF [ t07 ( @ ) ]",
    "t49 n01FF [ t00 ( t45 n01FF [ ( @ ) ] ) nFF ]",
    "t49 n01FF [ t04 c00 n01FF [ ( t45 n01FF [ ( @ ) ] ) ] nFF [ nFF ] c00 ]",
    "t49 n03FF [ t01 c00 nFF c00 n02FF c00 n01FF | t01 c00 nFF c00 n02FF c00 n01FF \
     | t03 nFF n01FF c01 ( @ ) ]",
    "t4A n01FF 66 c00 nFF t00 n01FF n01FF n01FF [ n01FF 61 ( @ ) ]",
    "t49 n02FF [ t02 c00 nFF c00 n01FF \
     | t05 nFF n01FF 66 c00 nFF t00 n01FF n01FF n01FF [ n01FF 61 ( @ ) ] ]",
];

/// The marked fields of `body` inside `shell`.
pub fn wrapped(shell: &str, body: &str) -> String {
    shell.replace('@', body)
}

// ---------------------------------------------------------------------------
// Mutations

/// Tags that belong to no value: unassigned ones, among them those of the
/// classes of stored values and of a snapshot.
const UNASSIGNED_TAGS: [u8; 10] = [0x4D, 0x25, 0x50, 0x60, 0xC4, 0xD0, 0xD1, 0xD2, 0xE0, 0xFF];

/// Numbers at the bounds of the default and the tight limits and of machine
/// integers.
const BOUNDS: [u128; 27] = [
    0,
    1,
    128,
    129,
    256,
    257,
    1_024,
    1_025,
    4_096,
    4_097,
    8_191,
    8_192,
    8_193,
    16_384,
    16_385,
    20_000,
    20_001,
    65_536,
    65_537,
    262_144,
    262_145,
    (1 << 32) - 1,
    1 << 32,
    (1 << 63) - 1,
    1 << 63,
    (1 << 64) - 1,
    1 << 64,
];

/// Numbers of digits: the most that an integer within the default
/// `max_integer_bits` can have, and more.
const LONG_DIGITS: [usize; 3] = [586, 587, 1_000];

/// Which mutation has an index: the numbers of its operator and of its seed row,
/// and whether it is decoded under the tight limits.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Plan {
    pub operator: usize,
    pub seed: usize,
    pub is_tight: bool,
}

impl Plan {
    pub fn new(index: u64) -> Self {
        let rows = SEEDS as u64;
        Self {
            operator: (index % 6) as usize,
            seed: (index / 6 % rows) as usize,
            is_tight: (index / 6 + index / (6 * rows)) % 2 == 1,
        }
    }

    /// The limits under which the mutation is decoded.
    pub fn limits(self) -> Limits {
        if self.is_tight {
            tight_limits()
        } else {
            Limits::new()
        }
    }
}

/// The tight limits of the mutation tests.
pub fn tight_limits() -> Limits {
    Limits::new()
        .with_max_input_bytes(4_096)
        .with_max_nodes(256)
        .with_max_storage_bytes(16_384)
        .with_max_work(20_000)
        .with_max_integer_bits(1_024)
        .with_max_exponent(256)
}

/// Mutation `index` of the run with the seed `run`.
pub fn mutated(seeds: &[Seed], run: u64, index: u64) -> Vec<u8> {
    let plan = Plan::new(index);
    let random = &mut Sequence::new(run + index);
    let seed = &seeds[plan.seed];
    let layers = random.index(2) * (1 + random.index(3));
    // What the last operator does: exchange, repeat, splice or replace.
    let part = random.index(4);
    let mut spelling = shelled(seed, layers, random);
    let lacks = match plan.operator {
        4 => !spelling.fields.iter().any(|(kind, _)| is_number(*kind)),
        5 => match part {
            2 => false,
            3 => spelling.bodies.is_empty(),
            _ => spelling.tables.is_empty(),
        },
        _ => false,
    };
    if lacks {
        spelling = match seed.body() {
            Some(body) => Spelling::read(&format!("01 {}", wrapped(SHELLS[0], &own(body)))),
            None => return replaced_byte(&spelling, random),
        };
    }
    if spelling.bytes.is_empty() {
        // The empty input has nothing to change, so it gets one byte.
        return vec![random_byte(random)];
    }
    match plan.operator {
        0 => replaced_byte(&spelling, random),
        1 => truncated(&spelling, random),
        2 => extended(&spelling, random),
        3 => recoded(&spelling, random),
        4 => recounted(&spelling, random),
        _ => rearranged(seeds, &spelling, part, random),
    }
}

/// `body` marked as the part of the seed.
fn own(body: &str) -> String {
    format!("< {body} >")
}

/// The seed inside `layers` shells, or alone when it cannot stand in one.
fn shelled(seed: &Seed, layers: usize, random: &mut Sequence) -> Spelling {
    match seed.body() {
        Some(body) if layers > 0 => {
            let mut text = own(body);
            for _ in 0..layers {
                text = wrapped(random.pick(&SHELLS), &text);
            }
            Spelling::read(&format!("01 {text}"))
        }
        _ => Spelling::read(seed.fields),
    }
}

const fn is_number(kind: FieldKind) -> bool {
    matches!(kind, FieldKind::Number | FieldKind::Length)
}

fn random_byte(random: &mut Sequence) -> u8 {
    random.index(256) as u8
}

/// One of `places` inside `region`, or one of all when none is there.
fn chosen<'a>(
    places: &'a [Range<usize>],
    region: &Range<usize>,
    random: &mut Sequence,
) -> &'a Range<usize> {
    let is_inside = |place: &&Range<usize>| region.start <= place.start && place.end <= region.end;
    let near: Vec<_> = places.iter().filter(is_inside).collect();
    if near.is_empty() {
        random.pick(places)
    } else {
        near[random.index(near.len())]
    }
}

/// One of the fields in a region that `is_wanted` selects, if there is any.
fn chosen_field(
    spelling: &Spelling,
    is_wanted: impl Fn(FieldKind) -> bool,
    random: &mut Sequence,
) -> Option<Range<usize>> {
    let fields = spelling.fields.iter().filter(|(kind, _)| is_wanted(*kind));
    let places: Vec<_> = fields.map(|(_, place)| place.clone()).collect();
    let region = spelling.region(random);
    (!places.is_empty()).then(|| chosen(&places, &region, random).clone())
}

/// One flipped bit or another byte at some place.
fn replaced_byte(spelling: &Spelling, random: &mut Sequence) -> Vec<u8> {
    let mut bytes = spelling.bytes.clone();
    if bytes.is_empty() {
        return vec![random_byte(random)];
    }
    let region = spelling.region(random);
    let at = region.start + random.index(region.len());
    if random.index(2) == 0 {
        bytes[at] ^= 1 << random.index(8);
    } else {
        // One of the 255 other bytes.
        let other = random.index(255) as u8;
        bytes[at] = if other < bytes[at] { other } else { other + 1 };
    }
    bytes
}

/// A place at which the input is cut: any one, or the start of a field.
fn cut(spelling: &Spelling, random: &mut Sequence) -> usize {
    if random.index(2) == 0
        && let Some(field) = chosen_field(spelling, |_| true, random)
    {
        return field.start;
    }
    let region = spelling.region(random);
    region.start + random.index(region.len())
}

fn truncated(spelling: &Spelling, random: &mut Sequence) -> Vec<u8> {
    let at = cut(spelling, random);
    let rewrites = random.index(2) == 0;
    spelling.replaced(at..spelling.bytes.len(), &[], rewrites)
}

/// One to four more bytes, or the whole input once more.
fn extended(spelling: &Spelling, random: &mut Sequence) -> Vec<u8> {
    let count = 1 + random.index(4);
    let tail = match random.index(4) {
        0 => (0..count).map(|_| random_byte(random)).collect(),
        1 => vec![0x00; count],
        2 => vec![0xFF; count],
        _ => spelling.bytes.clone(),
    };
    let end = spelling.bytes.len();
    let rewrites = random.index(2) == 0;
    spelling.replaced(end..end, &tail, rewrites)
}

/// Another version byte, or another tag or code.
fn recoded(spelling: &Spelling, random: &mut Sequence) -> Vec<u8> {
    let mut bytes = spelling.bytes.clone();
    let is_coded = |kind| matches!(kind, FieldKind::Tag | FieldKind::Code);
    let field = match random.index(4) {
        0 => None,
        _ => chosen_field(spelling, is_coded, random),
    };
    let Some(field) = field else {
        bytes[0] = *random.pick(&[0x00, 0x02, 0xFF]);
        return bytes;
    };
    let at = field.start;
    let is_tag = spelling.fields.contains(&(FieldKind::Tag, field));
    bytes[at] = if is_tag {
        match random.index(3) {
            0 => random.pick(&VALUE_KINDS).tag(),
            1 => 0xC0 + random.index(4) as u8,
            _ => *random.pick(&UNASSIGNED_TAGS),
        }
    } else {
        let code = bytes[at];
        *random.pick(&[code.wrapping_sub(1), code.wrapping_add(1), 0x02, 0x0F, 0xFF])
    };
    bytes
}

/// Another number in place of one, or a spelling that no number has.
fn recounted(spelling: &Spelling, random: &mut Sequence) -> Vec<u8> {
    let Some(at) = chosen_field(spelling, is_number, random) else {
        return replaced_byte(spelling, random);
    };
    let old = &spelling.bytes[at.clone()];
    let (value, digits) = (number_value(old), &old[..old.len() - 1]);
    let choice = random.index(BOUNDS.len() + 7);
    let new = match choice.checked_sub(BOUNDS.len()) {
        None => number(BOUNDS[choice]),
        Some(0) => number(value.saturating_sub(1)),
        Some(1) => number(value.saturating_add(1)),
        // A last digit 0, and no end.
        Some(2) => [digits, &[0x00, 0xFF]].concat(),
        Some(3) => digits.to_vec(),
        Some(more) => {
            let mut long = vec![0xFE; LONG_DIGITS[more - 4]];
            long.push(0xFF);
            long
        }
    };
    let rewrites = random.index(2) == 0;
    spelling.replaced(at, &new, rewrites)
}

/// Exchanged or repeated entries, the end of another seed behind the start of
/// this one, or another seed in place of a value inside.
fn rearranged(seeds: &[Seed], spelling: &Spelling, part: usize, random: &mut Sequence) -> Vec<u8> {
    let rewrites = random.index(2) == 0;
    match part {
        2 => {
            let at = match chosen_field(spelling, |_| true, random) {
                Some(field) => field.start,
                None => 0,
            };
            let other = Spelling::read(random.pick(seeds).fields);
            let tail = match other.fields.len() {
                0 => &[][..],
                fields => &other.bytes[other.fields[random.index(fields)].1.start..],
            };
            spelling.replaced(at..spelling.bytes.len(), tail, rewrites)
        }
        3 => {
            let region = spelling.region(random);
            let place = chosen(&spelling.bodies, &region, random).clone();
            let others: Vec<&str> = seeds.iter().filter_map(Seed::body).collect();
            let other = Spelling::read(random.pick(&others));
            spelling.replaced(place, &other.bytes, rewrites)
        }
        _ => {
            let has_pair = spelling.tables.iter().any(|table| table.entries.len() > 1);
            if part == 0 && has_pair {
                exchanged(spelling, rewrites, random)
            } else {
                repeated(spelling, rewrites, random)
            }
        }
    }
}

/// The input with two neighbours in one table exchanged.
fn exchanged(spelling: &Spelling, rewrites: bool, random: &mut Sequence) -> Vec<u8> {
    let tables = spelling.tables.iter();
    let pairs: Vec<_> = tables.flat_map(|table| table.entries.windows(2)).collect();
    // The second entry stands for its pair: no two pairs have the same one.
    let seconds: Vec<_> = pairs.iter().map(|pair| pair[1].clone()).collect();
    let region = spelling.region(random);
    let second = chosen(&seconds, &region, random);
    let bytes = &spelling.bytes;
    let pair = pairs.iter().find(|pair| pair[1] == *second);
    let first = pair.map_or(second.clone(), |pair| pair[0].clone());
    let with = [&bytes[second.clone()], &bytes[first.clone()]].concat();
    spelling.replaced(first.start..second.end, &with, rewrites)
}

/// The input with one entry of a table twice, and half of the time with one more
/// in its count.
fn repeated(spelling: &Spelling, rewrites: bool, random: &mut Sequence) -> Vec<u8> {
    let tables = &spelling.tables;
    let entries: Vec<_> = tables.iter().flat_map(|t| t.entries.clone()).collect();
    let region = spelling.region(random);
    let entry = chosen(&entries, &region, random);
    let is_counted = random.index(2) == 0;
    let table = tables.iter().find(|table| table.entries.contains(entry));
    let bytes = &spelling.bytes;
    let copy = &bytes[entry.clone()];
    match table.and_then(|table| table.count.clone()) {
        Some(count) if is_counted => {
            let more = number(number_value(&bytes[count.clone()]).saturating_add(1));
            let with = [&more[..], &bytes[count.end..entry.end], copy].concat();
            spelling.replaced(count.start..entry.end, &with, rewrites)
        }
        _ => spelling.replaced(entry.clone(), &[copy, copy].concat(), rewrites),
    }
}

// ---------------------------------------------------------------------------
// Results

/// What decoding an input gave.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    Value,
    ResourceLimit,
    InvalidEncoding,
    VerificationFailure,
    Unsupported,
}

impl Verdict {
    pub const ALL: [Self; 5] = [
        Self::Value,
        Self::ResourceLimit,
        Self::InvalidEncoding,
        Self::VerificationFailure,
        Self::Unsupported,
    ];
}

/// Judges the result of decoding `input`: a value whose encoding is `input`
/// again, or an error of one of the four kinds of the contract, where
/// `Unsupported` needs a byte from `C0` to `C3` in the input.
///
/// # Errors
///
/// What is wrong with any other result.
pub fn judged(input: &[u8], result: &kalyx::Result<Value>) -> Result<Verdict, String> {
    let error = match result {
        Ok(value) => {
            // Encoding can take more work than decoding.
            let limits = Limits::new().with_max_work(10_000_000);
            let mut context = Context::new(limits, CancelFlag::new());
            return match encode_value(value, &mut context) {
                Ok(bytes) if bytes == input => Ok(Verdict::Value),
                Ok(bytes) => Err(format!("the value has the encoding {bytes:02X?}")),
                Err(error) => Err(format!("the value has no encoding: {error}")),
            };
        }
        Err(error) => error,
    };
    match error.kind() {
        ErrorKind::ResourceLimit => Ok(Verdict::ResourceLimit),
        ErrorKind::Fault(FaultKind::InvalidEncoding) => Ok(Verdict::InvalidEncoding),
        ErrorKind::Fault(FaultKind::VerificationFailure) => Ok(Verdict::VerificationFailure),
        ErrorKind::Fault(FaultKind::Unsupported)
            if input.iter().any(|byte| (0xC0..=0xC3).contains(byte)) =>
        {
            Ok(Verdict::Unsupported)
        }
        kind => Err(format!("{kind:?}: {error}")),
    }
}

/// The mutations by operator, limits and result, and the seeds that were used.
pub struct Tally {
    /// For each operator under the default and then the tight limits, the number
    /// of each result in the order of [`Verdict::ALL`].
    pub counts: [[[u64; 5]; 2]; 6],
    pub used: [bool; SEEDS],
}

impl Tally {
    pub const fn new() -> Self {
        Self {
            counts: [[[0; 5]; 2]; 6],
            used: [false; SEEDS],
        }
    }

    pub fn add(&mut self, plan: Plan, verdict: Verdict) {
        let limits = usize::from(plan.is_tight);
        self.counts[plan.operator][limits][verdict as usize] += 1;
        self.used[plan.seed] = true;
    }

    /// How often decoding gave `verdict`.
    pub fn of(&self, verdict: Verdict) -> u64 {
        let results = self.counts.iter().flatten();
        results.map(|results| results[verdict as usize]).sum()
    }

    /// The number of all results.
    pub fn total(&self) -> u64 {
        Verdict::ALL.into_iter().map(|v| self.of(v)).sum()
    }
}

impl fmt::Display for Tally {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(f, "operator\tlimits\t{:?}", Verdict::ALL)?;
        for (name, by_limits) in OPERATORS.iter().zip(&self.counts) {
            for (limits, results) in ["default", "tight"].iter().zip(by_limits) {
                writeln!(f, "{name}\t{limits}\t{results:?}")?;
            }
        }
        Ok(())
    }
}
