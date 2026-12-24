//! Property tests of the parser from fixed seeds, as testing obligation 8 of
//! `docs/components/syntax/contract.md` asks, and a differential check of
//! numeric input against an evaluator written here. The rules are those of
//! `docs/semantics.md` and of that contract; the tests use only the public
//! interface of the library and were written by an author other than the
//! author of the parser.
//!
//! - `restricted_inputs_give_a_term_a_syntax_error_or_a_resource_limit`
//!   parses 10,000 inputs over digits, `.`, `+`, `-`, `*`, parentheses,
//!   whitespace and characters that start no token, ASCII and not, without
//!   `/`, `^` and letters: soups of these characters of 0 to 400 bytes,
//!   expressions of the grammar with and without random edits, deep nesting
//!   of parentheses and unary minus signs of up to 3,000 levels, and chains
//!   of up to 6,000 operands. Every result is a term, a `Syntax` error or a
//!   `ResourceLimit`, and none is a panic.
//! - `full_inputs_give_only_the_listed_errors_with_spans_in_the_input`
//!   parses 10,000 inputs over the full alphabet of the grammar and the same
//!   extra characters: letters, the reserved names, call shapes and command
//!   words, `/` and `^` too, with every kind of whitespace. None panics, and
//!   every error is of a kind that the contract lists, with a span on
//!   character boundaries inside the input or empty at its end.
//! - `display_text_reads_back_as_the_same_term` builds 1,000 random terms
//!   through the constructors of the term core, with negative and fractional
//!   numbers and numbers beyond 64 bits, sums, products, integer powers with
//!   negative exponents, the witness shapes and scaled sums, displays each
//!   and parses the text back: the term read `Term::equals` the term, and its
//!   display is the same text.
//! - `seeded_10000_random_syntax_inputs_never_panic` runs 10,000 random
//!   inputs across all four entry points (`parse`, `parse_condition`,
//!   `parse_binding` and `parse_scope`) over the full alphabet including
//!   `,`, `=`, `==`, `!=`, `<`, `<=`, `>`, `>=`, `!`, `:`, reserved names,
//!   registered, formal and condition heads, whitespace, and stray/non-ASCII
//!   characters, verifying zero panics, contract-listed error kinds, valid
//!   char-boundary spans and limit monotonicity. The scopes have `&` and `!`
//!   in and out of place, and the result, the span and the work of each are
//!   those of the model of `parse_scope`.
//! - `seeded_1000_displayed_terms_and_conditions_parse_back_equal` builds
//!   1,000 random canonical value terms (including `pi`, `i`, all eleven
//!   registered functions and `piecewise`, `derivative`, `substitute`) and
//!   rank-7 conditions (including comparisons with `true`/`false` LHS
//!   parenthesization, all nine `is_<property>`, `defined`, `not`, `and`,
//!   `or`), plus binding and assumption scope round trips, the scopes with
//!   conjunctions and negations, verifying that display text parses back
//!   equal with identical display text.
//! - `scope_examples_have_their_masks_spans_and_work` pins 48 inputs with `&`
//!   and `!` or next to them, and `the_scope_model_reads_the_examples` checks
//!   the model of `parse_scope` against the same rows.
//! - `scopes_of_up_to_three_facts_read_as_their_facts_and_read_back` reads
//!   every list of one to three facts over two symbols, up to an exchange of
//!   the symbols, written with commas or with `&`, and compares it with the
//!   scope that `Assumptions::with` makes; every different scope is written in
//!   its canonical text and read back.
//! - `scopes_without_conjunction_and_negation_are_unchanged` compares the
//!   outcome and the work of `parse_scope` on every input of up to six of
//!   nine pieces, none with `&` or `!`, with digests taken before the grammar
//!   of assumption scopes had the two.
//! - `numeric_input_has_the_value_of_an_independent_evaluator` writes 3,000
//!   random expressions of the grammar over numbers, with `/`, `^`, decimal
//!   literals, unary minus signs, parentheses and every kind of whitespace,
//!   and checks each against the evaluator of the model below: the term is
//!   the number that the evaluator computes, or both fail with the same fault
//!   and the same span.
//!
//! Each input of the first two properties is parsed three times, each time
//! in a fresh context: under limits far above it, under the default limits,
//! and under limits of which one, chosen at random, is small. Every run
//! checks what the contract states for every result:
//!
//! - an error carries a span on character boundaries of the input, which
//!   begins and ends at the boundaries of tokens, except where the table of
//!   spans allows one character of a literal, an empty span or the whole
//!   input; the span of `Unsupported` is a reserved name (`pi`, `i`,
//!   `undefined`) in a symbol-name slot, and that of `NonIntegerExponent` is
//!   an exponent after `^`;
//! - a `ResourceLimit` names a field of `Limits` that the parser or the term
//!   core checks, with the value in force and the scope `Value` exactly for
//!   `max_nodes` and `max_storage_bytes`;
//! - an input longer than `max_input_bytes` fails with that limit and the
//!   span of the whole input, and no other input does;
//! - a run under smaller limits gives the result of the run under the larger
//!   limits and charges the same work, or it fails with a `ResourceLimit`.
//!
//! The runs under limits far above the input are compared with the model,
//! which decides whether the input is in the grammar, which fault comes first
//! when it is not, and, for numeric input, its value, its fault and the span
//! of the fault. Where two rules apply to the same text, the order of
//! failures of the contract decides: an unexpected identifier or call in the
//! place of an operator fails with `Syntax`, and a reserved name in a
//! symbol-name slot fails with `Unsupported` before a malformed literal or a
//! stray character that follows it. For numeric input in the
//! grammar, a small `max_depth` and a small `max_nodes` fail exactly when the
//! syntax depth and the syntax nodes of the model exceed them, a small
//! `max_depth` at the token that opens the first level beyond it. Every term
//! that a run gives reads back from its display text as the same term.
//!
//! **The model.** The input is read by a model of the grammar written here
//! from `docs/semantics.md`: its own lexer, an operator-precedence reader
//! with explicit stacks that keeps the span of every node and of the
//! parentheses around it, the levels of the depth measure of the contract,
//! and an evaluator over exact rationals of `i128` whose every operation is
//! checked for overflow. An input whose value overflows the model is not
//! compared with a value. `the_model_reads_the_examples_of_the_documents`
//! checks the model itself against the examples of the two documents and the
//! depth cases of `vectors/r02.tsv`.
//!
//! Each case draws from its own seed, the next output of a SplitMix64
//! started at the fixed seed of its property. A failing case prints its
//! index, its seed, its input and the small limit of its third run, and
//! `check(&mut Case::new(property, cases, index, seed), &mut Tally::default())`,
//! with the case function of the property as `check`, runs it alone.

#![allow(
    clippy::panic,
    clippy::unwrap_used,
    clippy::expect_used,
    reason = "a failed check panics, and the guard of its case prints the seed and the input"
)]

use std::collections::{BTreeMap, BTreeSet};

use kalyx::assumptions::{Assumptions, Property};
use kalyx::command::serialize;
use kalyx::context::CancelFlag;
use kalyx::number::{Integer, Rational};
use kalyx::syntax::{parse, parse_binding, parse_condition, parse_scope};
use kalyx::term::{Relation, Term, TermKind};
use kalyx::{
    Context, Error, ErrorKind, FaultKind, LimitAmount, LimitField, LimitId, LimitScope, Limits,
    Request, Span, execute,
};
use sha2::{Digest, Sha256};

const VECTORS: &str = include_str!("../vectors/r02.tsv");

/// The inputs of each of the two properties over random text.
const INPUTS: u64 = 10_000;

/// The round trips of display text.
const ROUND_TRIPS: u64 = 1_000;

/// The numeric expressions checked against the evaluator.
const EXPRESSIONS: u64 = 3_000;

/// The draws of one case whose input can be rejected: a term whose
/// construction fails, or an expression whose value overflows the model, is
/// drawn again.
const ATTEMPTS: usize = 100;

const RESTRICTED_SEED: u64 = 0x5EED_0000_0000_0101;
const FULL_SEED: u64 = 0x5EED_0000_0000_0102;
const ROUND_TRIP_SEED: u64 = 0x5EED_0000_0000_0103;
const NUMERIC_SEED: u64 = 0x5EED_0000_0000_0104;
const ALL_ENTRIES_SEED: u64 = 0x5EED_0000_0000_0105;
const EXTENDED_ROUND_TRIP_SEED: u64 = 0x5EED_0000_0000_0106;
const ALGEBRAIC_ROUND_TRIP_SEED: u64 = 0x5EED_0000_0000_0107;
const COMPLEX_ALGEBRAIC_ROUND_TRIP_SEED: u64 = 0x5EED_0000_0000_0108;
const REAL_SET_ROUND_TRIP_SEED: u64 = 0x5EED_0000_0000_0109;
const REAL_SET_RANDOM_SEED: u64 = 0x5EED_0000_0000_010A;
const NUMBER_FIELD_ROUND_TRIP_SEED: u64 = 0x5EED_0000_0000_010B;
const NUMBER_FIELD_RANDOM_SEED: u64 = 0x5EED_0000_0000_010C;

/// The names reserved for constants, which are not symbols.
const RESERVED: [&str; 3] = ["pi", "i", "undefined"];

/// The limits that the third run of a restricted input makes small.
const RESTRICTED_SMALL: [LimitField; 6] = [
    LimitField::InputBytes,
    LimitField::Depth,
    LimitField::Nodes,
    LimitField::Work,
    LimitField::IntegerBits,
    LimitField::StorageBytes,
];

/// The limits that the third run of a full input makes small.
const FULL_SMALL: [LimitField; 7] = [
    LimitField::InputBytes,
    LimitField::Depth,
    LimitField::Nodes,
    LimitField::Work,
    LimitField::IntegerBits,
    LimitField::StorageBytes,
    LimitField::Exponent,
];

// ---------------------------------------------------------------------------
// The random source and the cases

/// SplitMix64, a fixed-seed generator written here; the tests use no
/// external generator.
struct SplitMix64(u64);

impl SplitMix64 {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    /// A value in `0..bound`.
    fn below(&mut self, bound: u64) -> u64 {
        self.next() % bound
    }

    /// An index into a list of `len` items; the lists are short, so the
    /// conversions lose nothing.
    fn index(&mut self, len: usize) -> usize {
        self.below(len as u64) as usize
    }

    /// True with the probability `numerator / denominator`.
    fn chance(&mut self, numerator: u64, denominator: u64) -> bool {
        self.below(denominator) < numerator
    }

    fn pick<T: Copy>(&mut self, items: &[T]) -> T {
        items[self.index(items.len())]
    }
}

/// One case of a property: its seed, its random source and the input it
/// drew. A case that panics prints them when it is dropped.
struct Case {
    property: &'static str,
    cases: u64,
    index: u64,
    seed: u64,
    random: SplitMix64,
    input: String,
    notes: Vec<String>,
}

impl Case {
    fn new(property: &'static str, cases: u64, index: u64, seed: u64) -> Self {
        Self {
            property,
            cases,
            index,
            seed,
            random: SplitMix64(seed),
            input: String::new(),
            notes: Vec::new(),
        }
    }

    /// Records the input under test for the report of a failure.
    fn input(&mut self, text: &str) {
        text.clone_into(&mut self.input);
    }

    /// Records a detail of the case for the report of a failure.
    fn note(&mut self, note: String) {
        self.notes.push(note);
    }
}

impl Drop for Case {
    fn drop(&mut self) {
        if std::thread::panicking() {
            eprintln!(
                "{}: case {} of {} failed; its seed is {:#018x}",
                self.property, self.index, self.cases, self.seed
            );
            eprintln!("  input ({} bytes): {:?}", self.input.len(), self.input);
            for note in &self.notes {
                eprintln!("  {note}");
            }
        }
    }
}

/// Counts of what the cases of a property exercised, printed after the run.
#[derive(Default)]
struct Tally(Vec<(String, u64)>);

impl Tally {
    fn add(&mut self, name: impl Into<String>, amount: u64) {
        let name = name.into();
        match self.0.iter_mut().find(|entry| entry.0 == name) {
            Some(entry) => entry.1 += amount,
            None => self.0.push((name, amount)),
        }
    }

    fn get(&self, name: &str) -> u64 {
        self.0
            .iter()
            .find(|entry| entry.0 == name)
            .map_or(0, |entry| entry.1)
    }

    /// Asserts that the cases exercised each of `names`.
    fn require(&self, property: &str, names: &[&str]) {
        for name in names {
            assert!(self.get(name) > 0, "{property}: no case exercised {name}");
        }
    }

    fn summary(&self) -> String {
        let parts: Vec<String> = self
            .0
            .iter()
            .map(|(name, count)| format!("{name}: {count}"))
            .collect();
        parts.join("; ")
    }
}

/// Runs `cases` cases of a property, each from its own seed: the next output
/// of a SplitMix64 started at `seed`.
fn run(property: &'static str, seed: u64, cases: u64, check: fn(&mut Case, &mut Tally)) -> Tally {
    let mut seeds = SplitMix64(seed);
    let mut tally = Tally::default();
    for index in 0..cases {
        let mut case = Case::new(property, cases, index, seeds.next());
        check(&mut case, &mut tally);
        tally.add("cases", 1);
    }
    assert_eq!(tally.get("cases"), cases);
    println!("{property}: {}", tally.summary());
    tally
}

// ---------------------------------------------------------------------------
// Limits and the checks of every result

fn context(limits: Limits) -> Context {
    Context::new(limits, CancelFlag::new())
}

/// Limits far above every input of the properties. `max_exponent` keeps its
/// default, 4096, and `max_integer_bits` is $2^{16}$, so that no case
/// computes a number of more bits; a numeric input whose value needs more
/// bits fails with a `ResourceLimit` even here.
fn generous() -> Limits {
    Limits::new()
        .with_max_work(u64::MAX)
        .with_max_input_bytes(1 << 20)
        .with_max_output_bytes(u64::MAX)
        .with_max_depth(1 << 16)
        .with_max_nodes(1 << 24)
        .with_max_storage_bytes(1 << 40)
        .with_max_integer_bits(1 << 16)
}

/// The limits under which display text is read back: those of [`generous`]
/// with room for the literals of display text, whose bound is 4 bits per
/// decimal digit, so about 1.2 times the bits of their numbers.
fn reading() -> Limits {
    generous().with_max_integer_bits(1 << 20)
}

/// [`generous`] with one limit, `field`, made small for an input of `length`
/// bytes: around the length for the input bytes, so that both sides of the
/// limit occur, and small for the others.
fn small_limits(
    random: &mut SplitMix64,
    length: usize,
    fields: &[LimitField],
) -> (LimitField, Limits) {
    let field = random.pick(fields);
    let length = length as u64;
    let limits = generous();
    let limits = match field {
        LimitField::InputBytes => {
            let bytes = if random.chance(1, 2) {
                random.below(length + 2)
            } else {
                length.saturating_sub(1) + random.below(3)
            };
            limits.with_max_input_bytes(bytes)
        }
        LimitField::Depth => {
            let bound = if random.chance(3, 4) { 40 } else { 300 };
            limits.with_max_depth(random.below(bound))
        }
        LimitField::Nodes => limits.with_max_nodes(random.below(length + 2)),
        LimitField::Work => limits.with_max_work(random.below(8 * length + 64)),
        LimitField::IntegerBits => limits.with_max_integer_bits(random.below(80)),
        LimitField::StorageBytes => limits.with_max_storage_bytes(random.below(300)),
        _ => limits.with_max_exponent(random.below(17)),
    };
    (field, limits)
}

/// Whether `error` is a `ResourceLimit` that names `field`.
fn is_limit(error: &Error, field: LimitField) -> bool {
    error.kind() == ErrorKind::ResourceLimit
        && error
            .exceeded()
            .is_some_and(|exceeded| *exceeded.id() == LimitId::Field(field))
}

/// Whether `result` is a `ResourceLimit` that names `field`.
fn fails_with_limit(result: &Result<Term, Error>, field: LimitField) -> bool {
    result.as_ref().is_err_and(|error| is_limit(error, field))
}

/// Whether `result` is the fault `fault`.
fn fails_with(result: &Result<Term, Error>, fault: FaultKind) -> bool {
    result
        .as_ref()
        .is_err_and(|error| error.kind() == ErrorKind::Fault(fault))
}

/// A short name of a result, for the tallies and the reports.
fn outcome(result: &Result<Term, Error>) -> String {
    match result {
        Ok(_) => String::from("a term"),
        Err(error) => match (error.kind(), error.exceeded()) {
            (ErrorKind::ResourceLimit, Some(exceeded)) => {
                format!("ResourceLimit {}", exceeded.id().name())
            }
            (ErrorKind::Fault(fault), _) => format!("{fault:?}"),
            (kind, _) => format!("{kind:?}"),
        },
    }
}

/// A report of a result for a failed assertion: the outcome, the span and
/// the message.
fn report(result: &Result<Term, Error>) -> String {
    match result {
        Ok(term) => format!("a term of the kind {:?}", term.kind()),
        Err(error) => format!("{} ({error})", outcome(result)),
    }
}

/// One run of `parse`: its result and the work that it charged.
struct Run {
    result: Result<Term, Error>,
    work: u64,
}

/// Parses `source` under `limits` in a fresh context, and asserts the rules
/// of every result: the rules of [`check_error`], and the limit of the input
/// bytes, which the parser checks before it reads any byte, so an input
/// longer than `max_input_bytes` fails with it and the span of the whole
/// input, and no other input does.
fn parse_checked(source: &str, limits: &Limits) -> Run {
    let c = &mut context(*limits);
    let result = parse(source, c);
    let length = source.len() as u64;
    match &result {
        Err(error) => {
            check_error(source, limits, error);
            if length > limits.max_input_bytes {
                assert!(
                    is_limit(error, LimitField::InputBytes),
                    "an input longer than max_input_bytes fails with that limit first, not with {}",
                    report(&result)
                );
                assert_eq!(error.span(), Span::new(0, source.len()), "{error}");
                assert_eq!(
                    error.exceeded().unwrap().amount(),
                    LimitAmount::Required(length),
                    "{error}"
                );
            } else {
                assert!(
                    !is_limit(error, LimitField::InputBytes),
                    "an input within max_input_bytes fails with that limit: {error}"
                );
            }
        }
        Ok(_) => assert!(
            length <= limits.max_input_bytes,
            "an input longer than max_input_bytes gives a term"
        ),
    }
    Run {
        result,
        work: c.work_used(),
    }
}

/// Asserts the rules that every error of the parser follows: it carries a
/// span, a half-open range of byte offsets on character boundaries of the
/// source; its kind is one that the contract lists; and a `ResourceLimit`
/// names a field of `Limits` that the parser, the term core or the assumption
/// system checks, with the value in force, and the scope `Value` exactly for
/// the retained totals. The contexts of the tests are never cancelled and have
/// no deadline, so `Cancelled` and `DeadlineExceeded` cannot occur; `Internal`
/// is a broken invariant, and `UnknownSymbol` and `NotPolynomial` belong to
/// later stages.
fn check_error(source: &str, limits: &Limits, error: &Error) {
    check_error_for(source, limits, error, false);
}

fn check_error_for(source: &str, limits: &Limits, error: &Error, is_scope: bool) {
    let span = error
        .span()
        .unwrap_or_else(|| panic!("an error without a span: {error}"));
    assert!(
        span.end() <= source.len()
            && source.is_char_boundary(span.start())
            && source.is_char_boundary(span.end()),
        "the span {}..{} is not on character boundaries inside the input of {} bytes: {error}",
        span.start(),
        span.end(),
        source.len()
    );
    match error.kind() {
        ErrorKind::ResourceLimit => {
            let exceeded = error
                .exceeded()
                .unwrap_or_else(|| panic!("a ResourceLimit names no limit: {error}"));
            let LimitId::Field(field) = exceeded.id() else {
                panic!("a ResourceLimit of parse names a parameter: {error}");
            };
            assert!(
                matches!(
                    field,
                    LimitField::InputBytes
                        | LimitField::Depth
                        | LimitField::Nodes
                        | LimitField::StorageBytes
                        | LimitField::IntegerBits
                        | LimitField::Exponent
                        | LimitField::Work
                ),
                "parse exceeds a limit that it does not check: {error}"
            );
            let retained = matches!(field, LimitField::Nodes | LimitField::StorageBytes);
            if retained {
                assert!(
                    matches!(
                        exceeded.scope(),
                        Some(LimitScope::Value | LimitScope::Temporary)
                    ),
                    "{error}"
                );
            } else {
                assert_eq!(exceeded.scope(), None, "{error}");
            }
            let allowed = if *field == LimitField::Exponent {
                let exp_i64 = limits.max_exponent.min(i64::MAX.unsigned_abs());
                let exp_u32 = limits.max_exponent.min(u64::from(u32::MAX));
                if exceeded.allowed() == exp_u32 {
                    exp_u32
                } else {
                    exp_i64
                }
            } else {
                limits.get(*field)
            };
            assert_eq!(exceeded.allowed(), allowed, "{error}");
        }
        ErrorKind::Fault(FaultKind::Syntax | FaultKind::Unsupported) => {}
        ErrorKind::Fault(FaultKind::ContradictoryAssumptions) if is_scope => {}
        ErrorKind::Fault(
            FaultKind::OutsideDomain
            | FaultKind::UnknownSymbol
            | FaultKind::NonIntegerExponent
            | FaultKind::DivisionByZero,
        ) if !is_scope => {}
        kind => panic!(
            "parse returns an error of a kind that the contract does not list: {kind:?} ({error})"
        ),
    }
    check_alignment(source, error);
}

/// Asserts that the span of an error is one that the table of spans of the
/// contract allows: a token or a node, which begin and end at the
/// boundaries of tokens; one character, of a malformed literal, for
/// `Syntax`; an empty span at the end of the input, or after the point of a
/// literal that misses a digit for `Syntax`; and the whole input for the
/// input bytes and the level 1.
fn check_alignment(source: &str, error: &Error) {
    let span = error.span().unwrap();
    let (start, end) = (span.start(), span.end());
    let whole = (start, end) == (0, source.len());
    if whole
        && (is_limit(error, LimitField::InputBytes)
            || (is_limit(error, LimitField::Depth)
                && error.exceeded().unwrap().amount() == LimitAmount::Required(1)))
    {
        return;
    }
    let syntax = error.kind() == ErrorKind::Fault(FaultKind::Syntax);
    if start == end {
        let after_point = source.as_bytes()[..start].last() == Some(&b'.');
        assert!(
            start == source.len() || (syntax && after_point),
            "an empty span at {start} inside the input: {error}"
        );
        return;
    }
    if syntax && source[start..end].chars().count() == 1 {
        return;
    }
    let tokens = lex(source);
    assert!(
        tokens.iter().any(|token| token.start == start)
            && tokens.iter().any(|token| token.end == end),
        "the span {start}..{end}, {:?}, does not begin and end at the boundaries of tokens: {error}",
        &source[start..end]
    );
}

/// Asserts what the text under the span of a fault shows, where the
/// contract says what it is: a reserved name (`pi`, `i`, `undefined`) in a
/// symbol-name slot, starting and ending at token boundaries, for
/// `Unsupported`; an exponent, right after `^` and whitespace, for
/// `NonIntegerExponent`; and only input with `/` or `^`, the operators that
/// introduce a negative power, has a `DivisionByZero`.
fn check_fault_error(source: &str, error: &Error) {
    let Some(span) = error.span() else { return };
    let text = &source[span.start()..span.end()];
    let before = source.as_bytes()[..span.start()].last().copied();
    match error.kind() {
        ErrorKind::Fault(FaultKind::Unsupported) => {
            assert!(
                RESERVED.contains(&text),
                "the span of Unsupported is not a reserved name: {text:?}"
            );
            assert!(
                !before.is_some_and(is_literal_byte),
                "the name of Unsupported does not start a token: {text:?}"
            );
            let after = source.as_bytes().get(span.end()).copied();
            assert!(
                !after.is_some_and(is_name_byte),
                "the reserved name of Unsupported does not end a token: {text:?}"
            );
        }
        ErrorKind::Fault(FaultKind::NonIntegerExponent) => {
            let before = source[..span.start()].trim_end_matches(is_space_char);
            assert!(
                before.ends_with('^') && !text.is_empty() && !text.starts_with(is_space_char),
                "the span of NonIntegerExponent is not an exponent: {text:?}"
            );
        }
        ErrorKind::Fault(FaultKind::DivisionByZero) => assert!(
            source.contains('/') || source.contains('^'),
            "DivisionByZero in input without `/` and `^`"
        ),
        _ => {}
    }
}

fn check_fault_text(source: &str, result: &Result<Term, Error>) {
    if let Err(error) = result {
        check_fault_error(source, error);
    }
}

/// Asserts that `run`, under limits no larger than those of `reference`, has
/// the same result or a `ResourceLimit`, and that a run with the same result
/// charged the same work: the limits add failures and change nothing else,
/// since the steps of the parser and their charges depend only on the input.
fn assert_consistent(run: &Run, reference: &Run) {
    let (result, larger) = (&run.result, &reference.result);
    match (result, larger) {
        (Err(error), _) if error.kind() == ErrorKind::ResourceLimit => return,
        (Ok(term), Ok(expected)) => assert!(
            term.equals(expected, &mut context(reading())).unwrap(),
            "smaller limits give another term"
        ),
        (Err(error), Err(expected)) => assert!(
            error.kind() == expected.kind() && error.span() == expected.span(),
            "smaller limits give {} where larger limits give {}",
            report(result),
            report(larger)
        ),
        _ => panic!(
            "smaller limits give {} where larger limits give {}",
            report(result),
            report(larger)
        ),
    }
    assert_eq!(
        run.work,
        reference.work,
        "the same result under other limits charges other work: {}",
        report(result)
    );
}

/// Displays `term`, parses the text back and asserts that the term read is
/// `term`, with the same display; returns the text.
fn assert_reads_back(term: &Term) -> String {
    let c = &mut context(reading());
    let text = term.display(c).unwrap();
    let read = parse(&text, c).unwrap_or_else(|error| {
        panic!(
            "the display text {text:?} does not read back: {} ({error})",
            outcome(&Err(error.clone()))
        )
    });
    assert!(
        read.equals(term, c).unwrap(),
        "the display text {text:?} reads back as another term, displayed {:?}",
        read.display(c).unwrap()
    );
    assert_eq!(read.display(c).unwrap(), text);
    text
}

/// Asserts the result that the model expects of a numeric input in the
/// grammar: the number, or the fault or the exponent limit with its span.
/// When the integers of the model overflowed first, the result is a number
/// or an error of evaluation, never `Syntax` or `Unsupported`.
fn assert_expected(expected: &Expected, result: &Result<Term, Error>) {
    match (expected, result) {
        (Expected::Number(value), Ok(term)) => {
            let number = term.as_number().unwrap_or_else(|| {
                panic!("numeric input gives a term of the kind {:?}", term.kind())
            });
            assert_eq!(
                (
                    number.numerator().to_string(),
                    number.denominator().to_string()
                ),
                (value.numerator.to_string(), value.denominator.to_string()),
                "the parser and the model give different values"
            );
        }
        (Expected::Fault(fault, (start, end)), Err(error)) => assert!(
            error.kind() == ErrorKind::Fault(*fault) && error.span() == Span::new(*start, *end),
            "the model expects {fault:?} at {start}..{end}, the parser gives {}",
            report(result)
        ),
        (Expected::ExponentLimit((start, end)), Err(error)) => assert!(
            is_limit(error, LimitField::Exponent) && error.span() == Span::new(*start, *end),
            "the model expects the limit max_exponent at {start}..{end}, the parser gives {}",
            report(result)
        ),
        (Expected::Unknown, Ok(term)) => assert_eq!(term.kind(), TermKind::Number),
        (Expected::Unknown, Err(_)) => assert!(
            !fails_with(result, FaultKind::Syntax) && !fails_with(result, FaultKind::Unsupported),
            "input in the grammar gives {}",
            report(result)
        ),
        _ => panic!(
            "the model expects {expected:?}, the parser gives {}",
            report(result)
        ),
    }
}

/// Asserts the limits whose failure the model predicts exactly for a numeric
/// input in the grammar, when `field` is the one small limit: `max_depth`
/// fails exactly when the syntax depth exceeds it, at the token that opens
/// the first level beyond it and with that level as the amount, and
/// `max_nodes` exactly when the count of syntax nodes exceeds it. The term of
/// a numeric input is a number, of depth 1 and one node, so the term core
/// adds no such failure.
fn assert_exact_limits(
    source: &str,
    tree: &ModelTree,
    field: LimitField,
    limits: &Limits,
    result: &Result<Term, Error>,
) {
    match field {
        LimitField::Depth => match tree.depth_failure(source.len(), limits.max_depth) {
            Some(((start, end), level)) => {
                let error = result.as_ref().err().unwrap_or_else(|| {
                    panic!(
                        "an input of the depth {} gives a term under max_depth {}",
                        tree.levels().0,
                        limits.max_depth
                    )
                });
                assert!(
                    is_limit(error, LimitField::Depth)
                        && error.span() == Span::new(start, end)
                        && error.exceeded().unwrap().amount() == LimitAmount::Required(level),
                    "the model expects the limit max_depth at {start}..{end} for the level {level}, the parser gives {}",
                    report(result)
                );
            }
            None => assert!(
                !fails_with_limit(result, LimitField::Depth),
                "an input of the depth {} fails under max_depth {}",
                tree.levels().0,
                limits.max_depth
            ),
        },
        LimitField::Nodes => {
            let nodes = tree.nodes.len() as u64;
            assert_eq!(
                fails_with_limit(result, LimitField::Nodes),
                nodes > limits.max_nodes,
                "an input of {nodes} syntax nodes under max_nodes {} gives {}",
                limits.max_nodes,
                report(result)
            );
        }
        _ => {}
    }
}

/// Asserts that every input fails under `max_depth` 0: the level 1 of the
/// whole input is checked before its first token, with the span of the
/// whole input.
fn assert_level_one(source: &str, limits: &Limits, result: &Result<Term, Error>) {
    if limits.max_depth != 0 || source.len() as u64 > limits.max_input_bytes {
        return;
    }
    let error = result
        .as_ref()
        .err()
        .unwrap_or_else(|| panic!("an input gives a term under max_depth 0"));
    assert!(
        is_limit(error, LimitField::Depth)
            && error.span() == Span::new(0, source.len())
            && error.exceeded().unwrap().amount() == LimitAmount::Required(1),
        "under max_depth 0 the parser gives {}",
        report(result)
    );
}

// ---------------------------------------------------------------------------
// The model of the grammar

/// The lexemes of the model's own lexer, after the lexical rules of
/// `docs/semantics.md`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Lexeme {
    /// A number literal of the form `1` or `1.5`.
    Number,
    /// Any other run of letters, digits, `_` and points that starts with a
    /// digit or a point.
    Malformed,
    /// An identifier.
    Name,
    /// `+`, `-`, `*`, `/` or `^`.
    Operator(u8),
    Open,
    Close,
    Comma,
    Assign,
    Relation,
    /// A character that starts no token of an expression. In an assumption
    /// scope `:`, `&` and `!` are such lexemes, and tokens of one byte.
    Stray,
}

#[derive(Clone, Copy, Debug)]
struct Token {
    lexeme: Lexeme,
    start: usize,
    end: usize,
}

/// The whitespace of the grammar: space, tab, line feed, form feed and
/// carriage return.
fn is_space(byte: u8) -> bool {
    matches!(byte, b' ' | b'\t' | b'\n' | b'\x0c' | b'\r')
}

fn is_space_char(character: char) -> bool {
    matches!(character, ' ' | '\t' | '\n' | '\x0c' | '\r')
}

fn is_name_start(byte: u8) -> bool {
    byte.is_ascii_alphabetic() || byte == b'_'
}

fn is_name_byte(byte: u8) -> bool {
    byte.is_ascii_alphanumeric() || byte == b'_'
}

/// The bytes over which a number literal runs.
fn is_literal_byte(byte: u8) -> bool {
    is_name_byte(byte) || byte == b'.'
}

/// Whether a run of a number literal has the form `digit+ ('.' digit+)?`.
fn is_decimal(run: &[u8]) -> bool {
    let digits = leading_digits(run);
    if digits == 0 {
        return false;
    }
    match run.get(digits) {
        None => true,
        Some(b'.') => {
            let fraction = &run[digits + 1..];
            !fraction.is_empty() && leading_digits(fraction) == fraction.len()
        }
        Some(_) => false,
    }
}

fn leading_digits(bytes: &[u8]) -> usize {
    bytes
        .iter()
        .take_while(|byte| byte.is_ascii_digit())
        .count()
}

/// The tokens of `source`. A number literal starts with a digit or a point
/// and runs over every letter, digit, `_` and point that follows; an
/// identifier starts with a letter or `_`; whitespace separates tokens; and
/// any other character is a stray token of its whole length. An assumption
/// scope has the same boundaries: its own tokens `:`, `&` and `!` are one byte
/// each, and `!=` is one token there as well.
fn lex(source: &str) -> Vec<Token> {
    let bytes = source.as_bytes();
    let mut tokens = Vec::new();
    let mut at = 0;
    while at < bytes.len() {
        let byte = bytes[at];
        let start = at;
        at += 1;
        if is_space(byte) {
            continue;
        }
        let lexeme = if byte.is_ascii_digit() || byte == b'.' {
            while at < bytes.len() && is_literal_byte(bytes[at]) {
                at += 1;
            }
            if is_decimal(&bytes[start..at]) {
                Lexeme::Number
            } else {
                Lexeme::Malformed
            }
        } else if is_name_start(byte) {
            while at < bytes.len() && is_name_byte(bytes[at]) {
                at += 1;
            }
            Lexeme::Name
        } else {
            match byte {
                b'+' | b'-' | b'*' | b'/' | b'^' => Lexeme::Operator(byte),
                b'(' => Lexeme::Open,
                b')' => Lexeme::Close,
                b',' => Lexeme::Comma,
                b'=' => {
                    if bytes.get(at) == Some(&b'=') {
                        at += 1;
                        Lexeme::Relation
                    } else {
                        Lexeme::Assign
                    }
                }
                b'!' if bytes.get(at) == Some(&b'=') => {
                    at += 1;
                    Lexeme::Relation
                }
                b'<' | b'>' => {
                    if bytes.get(at) == Some(&b'=') {
                        at += 1;
                    }
                    Lexeme::Relation
                }
                _ => {
                    while !source.is_char_boundary(at) {
                        at += 1;
                    }
                    Lexeme::Stray
                }
            }
        };
        tokens.push(Token {
            lexeme,
            start,
            end: at,
        });
    }
    tokens
}

/// The shape of a node of the model's syntax tree.
#[derive(Clone, Copy, Debug)]
enum Shape {
    Literal,
    Name,
    /// A unary minus and the index of its operand.
    Negate(usize),
    /// A binary operator, the start of its token and the indices of its
    /// operands. A chain is a left-nested sequence of these.
    Binary {
        operator: u8,
        at: usize,
        left: usize,
        right: usize,
    },
}

/// A node of the model's syntax tree.
#[derive(Clone, Debug)]
struct ModelNode {
    shape: Shape,
    /// The span of the node: its token, or from its sign or the start of
    /// its first operand to the end of its last, without the parentheses
    /// around it.
    span: (usize, usize),
    /// The span with the parentheses around the node.
    outer: (usize, usize),
    /// The starts of the `(` around the node, the innermost first.
    opens: Vec<usize>,
}

/// The syntax tree of an input in the grammar: its nodes in postorder, the
/// operands of each node before it, from left to right, and the root last.
struct ModelTree {
    nodes: Vec<ModelNode>,
}

/// What the model reads in an input.
enum Reading {
    /// The input is in the grammar, with no reserved name in a symbol slot
    /// and no syntax error.
    Tree(ModelTree),
    /// The first fault in reading order is `Syntax`.
    Syntax,
    /// The first fault in reading order is a reserved name in a symbol-name
    /// slot: `Unsupported`.
    Unsupported,
    /// Two rules apply to the same text, and the order of failures of the
    /// contract decides the first fault, for the reason given: an identifier
    /// where an operator is expected is a second operand, `Syntax`, also when
    /// it is a reserved name or a call; and a reserved name in a symbol-name
    /// slot fails before the token after it is read, `Unsupported`, also when
    /// that token is a malformed literal or a stray character.
    Ordered(FaultKind, &'static str),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ModelCallKind {
    Registered(usize),
    Piecewise,
    Derivative,
    Substitute,
    RealRoot,
    Not,
    And,
    Or,
    Defined,
    Predicate,
}

struct ModelCall {
    kind: ModelCallKind,
    head_start: usize,
    count: usize,
    bindings: Vec<String>,
    is_condition: bool,
}

/// An operation waiting on the stack of the reader.
enum Pending {
    /// A `(` and its start.
    Open(usize),
    /// A unary minus and its start.
    Negate(usize),
    /// A binary operator and its start.
    Binary(u8, usize),
    /// An open call.
    Call(ModelCall),
    /// The value expression of a binding inside `substitute`.
    Binding,
    /// The left-hand side of a comparison in condition position.
    ComparisonLeft,
    /// The right-hand side of a comparison in condition position.
    ComparisonRight,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Expect {
    Value,
    ValueFollow,
    Condition,
    CondFollow,
    Variable,
    VariableFollow,
    BindingName,
    BindingEq,
}

/// How tightly a binary operator binds; a unary minus binds with 3, between
/// `*` and `/` and `^`.
fn binding(operator: u8) -> u8 {
    match operator {
        b'+' | b'-' => 1,
        b'*' | b'/' => 2,
        _ => 4,
    }
}

fn model_value_call_kind(name: &str) -> Option<ModelCallKind> {
    match name {
        "sin" | "cos" | "tan" | "asin" | "acos" | "atan" | "exp" | "log" | "sqrt" | "abs" => {
            Some(ModelCallKind::Registered(1))
        }
        "rootn" => Some(ModelCallKind::Registered(2)),
        "piecewise" => Some(ModelCallKind::Piecewise),
        "derivative" => Some(ModelCallKind::Derivative),
        "substitute" => Some(ModelCallKind::Substitute),
        "root" => Some(ModelCallKind::RealRoot),
        _ => None,
    }
}

fn model_cond_call_kind(name: &str) -> Option<ModelCallKind> {
    match name {
        "not" => Some(ModelCallKind::Not),
        "and" => Some(ModelCallKind::And),
        "or" => Some(ModelCallKind::Or),
        "defined" => Some(ModelCallKind::Defined),
        _ => name.strip_prefix("is_").and_then(|suffix| {
            suffix
                .parse::<Property>()
                .ok()
                .map(|_| ModelCallKind::Predicate)
        }),
    }
}

fn model_arg_expect(kind: ModelCallKind, index: usize) -> Expect {
    match kind {
        ModelCallKind::Registered(_)
        | ModelCallKind::RealRoot
        | ModelCallKind::Defined
        | ModelCallKind::Predicate => Expect::Value,
        ModelCallKind::Piecewise => {
            if index == 0 {
                Expect::Condition
            } else {
                Expect::Value
            }
        }
        ModelCallKind::Derivative => {
            if index == 1 {
                Expect::Variable
            } else {
                Expect::Value
            }
        }
        ModelCallKind::Substitute => {
            if index == 0 {
                Expect::Value
            } else {
                Expect::BindingName
            }
        }
        ModelCallKind::Not | ModelCallKind::And | ModelCallKind::Or => Expect::Condition,
    }
}

fn flush_arithmetic(
    pending: &mut Vec<Pending>,
    nodes: &mut Vec<ModelNode>,
    operands: &mut Vec<usize>,
) {
    while matches!(
        pending.last(),
        Some(Pending::Negate(_) | Pending::Binary(_, _))
    ) {
        let operation = pending.pop().unwrap();
        apply(operation, nodes, operands);
    }
}

fn finish_model_call(
    call: ModelCall,
    close_end: usize,
    nodes: &mut Vec<ModelNode>,
    operands: &mut Vec<usize>,
) -> Option<Expect> {
    let valid = match call.kind {
        ModelCallKind::Registered(arity) => call.count == arity,
        ModelCallKind::RealRoot => call.count == 2,
        ModelCallKind::Piecewise | ModelCallKind::Derivative => call.count == 3,
        ModelCallKind::Substitute => {
            if call.count < 2 {
                false
            } else {
                let mut seen = std::collections::BTreeSet::new();
                call.bindings.iter().all(|name| seen.insert(name.as_str()))
            }
        }
        ModelCallKind::Not | ModelCallKind::Defined | ModelCallKind::Predicate => call.count == 1,
        ModelCallKind::And | ModelCallKind::Or => call.count >= 2,
    };
    if !valid {
        return None;
    }
    let span = (call.head_start, close_end);
    operands.push(nodes.len());
    nodes.push(ModelNode {
        shape: Shape::Name,
        span,
        outer: span,
        opens: Vec::new(),
    });
    Some(if call.is_condition {
        Expect::CondFollow
    } else {
        Expect::ValueFollow
    })
}

fn reserved_slot_reading(next: Option<Lexeme>) -> Reading {
    match next {
        Some(Lexeme::Malformed | Lexeme::Stray) => Reading::Ordered(
            FaultKind::Unsupported,
            "a reserved name in a symbol slot before a malformed literal or a stray character",
        ),
        _ => Reading::Unsupported,
    }
}

/// Reads `source` in the grammar with the precedence and associativity of
/// `docs/semantics.md`: `^` binds tightest and is right-associative, a unary
/// minus binds less tightly than `^` and more tightly than `*` and `/`, and
/// `*`, `/`, `+` and `-` are left-associative. A unary minus may start every
/// operand, there is no unary plus, registered and special-form calls parse
/// with their arity and role rules, and `pi`/`i`/`undefined` are accepted as
/// leaves in value position while rejected with `Unsupported` in symbol-name
/// slots.
fn read_model(source: &str) -> Reading {
    let tokens = lex(source);
    let mut nodes: Vec<ModelNode> = Vec::new();
    let mut operands: Vec<usize> = Vec::new();
    let mut pending: Vec<Pending> = Vec::new();
    let mut expect = Expect::Value;
    let mut index = 0;
    while index < tokens.len() {
        let token = tokens[index];
        let next = tokens.get(index + 1).map(|token| token.lexeme);
        let text = &source[token.start..token.end];
        match expect {
            Expect::Value => match token.lexeme {
                Lexeme::Number => {
                    leaf(&mut nodes, &mut operands, Shape::Literal, &token);
                    expect = Expect::ValueFollow;
                    index += 1;
                }
                Lexeme::Name => {
                    if next == Some(Lexeme::Open) {
                        let Some(kind) = model_value_call_kind(text) else {
                            return Reading::Syntax;
                        };
                        pending.push(Pending::Call(ModelCall {
                            kind,
                            head_start: token.start,
                            count: 0,
                            bindings: Vec::new(),
                            is_condition: false,
                        }));
                        index += 2;
                        if tokens.get(index).map(|t| t.lexeme) == Some(Lexeme::Close) {
                            return Reading::Syntax;
                        }
                        expect = model_arg_expect(kind, 0);
                    } else {
                        leaf(&mut nodes, &mut operands, Shape::Name, &token);
                        expect = Expect::ValueFollow;
                        index += 1;
                    }
                }
                Lexeme::Operator(b'-') => {
                    pending.push(Pending::Negate(token.start));
                    index += 1;
                }
                Lexeme::Open => {
                    pending.push(Pending::Open(token.start));
                    index += 1;
                }
                _ => return Reading::Syntax,
            },
            Expect::Condition => match token.lexeme {
                Lexeme::Name => {
                    if text == "true" || text == "false" {
                        if next == Some(Lexeme::Open) {
                            return Reading::Syntax;
                        }
                        leaf(&mut nodes, &mut operands, Shape::Name, &token);
                        expect = Expect::CondFollow;
                        index += 1;
                    } else if next == Some(Lexeme::Open) {
                        if let Some(kind) = model_cond_call_kind(text) {
                            pending.push(Pending::Call(ModelCall {
                                kind,
                                head_start: token.start,
                                count: 0,
                                bindings: Vec::new(),
                                is_condition: true,
                            }));
                            index += 2;
                            if tokens.get(index).map(|t| t.lexeme) == Some(Lexeme::Close) {
                                return Reading::Syntax;
                            }
                            expect = model_arg_expect(kind, 0);
                        } else if text.starts_with("is_") {
                            return Reading::Syntax;
                        } else if let Some(kind) = model_value_call_kind(text) {
                            pending.push(Pending::ComparisonLeft);
                            pending.push(Pending::Call(ModelCall {
                                kind,
                                head_start: token.start,
                                count: 0,
                                bindings: Vec::new(),
                                is_condition: false,
                            }));
                            index += 2;
                            if tokens.get(index).map(|t| t.lexeme) == Some(Lexeme::Close) {
                                return Reading::Syntax;
                            }
                            expect = model_arg_expect(kind, 0);
                        } else {
                            return Reading::Syntax;
                        }
                    } else {
                        pending.push(Pending::ComparisonLeft);
                        leaf(&mut nodes, &mut operands, Shape::Name, &token);
                        expect = Expect::ValueFollow;
                        index += 1;
                    }
                }
                Lexeme::Number | Lexeme::Operator(b'-') | Lexeme::Open => {
                    pending.push(Pending::ComparisonLeft);
                    expect = Expect::Value;
                }
                _ => return Reading::Syntax,
            },
            Expect::Variable => {
                if token.lexeme != Lexeme::Name {
                    return Reading::Syntax;
                }
                if RESERVED.contains(&text) {
                    return reserved_slot_reading(next);
                }
                expect = Expect::VariableFollow;
                index += 1;
            }
            Expect::VariableFollow => match token.lexeme {
                Lexeme::Comma => {
                    let Some(Pending::Call(call)) = pending.last_mut() else {
                        return Reading::Syntax;
                    };
                    call.count += 1;
                    expect = model_arg_expect(call.kind, call.count);
                    index += 1;
                }
                Lexeme::Close => {
                    let Some(Pending::Call(mut call)) = pending.pop() else {
                        return Reading::Syntax;
                    };
                    call.count += 1;
                    let Some(next_expect) =
                        finish_model_call(call, token.end, &mut nodes, &mut operands)
                    else {
                        return Reading::Syntax;
                    };
                    expect = next_expect;
                    index += 1;
                }
                _ => return Reading::Syntax,
            },
            Expect::BindingName => {
                if token.lexeme != Lexeme::Name {
                    return Reading::Syntax;
                }
                if RESERVED.contains(&text) {
                    return reserved_slot_reading(next);
                }
                let Some(Pending::Call(call)) = pending.last_mut() else {
                    return Reading::Syntax;
                };
                call.bindings.push(text.to_owned());
                expect = Expect::BindingEq;
                index += 1;
            }
            Expect::BindingEq => {
                if token.lexeme != Lexeme::Assign {
                    return Reading::Syntax;
                }
                pending.push(Pending::Binding);
                expect = Expect::Value;
                index += 1;
            }
            Expect::ValueFollow => match token.lexeme {
                Lexeme::Operator(operator) => {
                    while let Some(top) = pending.last() {
                        let applies = match *top {
                            Pending::Negate(_) => binding(operator) <= 3,
                            Pending::Binary(previous, _) => {
                                binding(previous) > binding(operator)
                                    || (binding(previous) == binding(operator) && operator != b'^')
                            }
                            _ => false,
                        };
                        if !applies {
                            break;
                        }
                        let operation = pending.pop().unwrap();
                        apply(operation, &mut nodes, &mut operands);
                    }
                    pending.push(Pending::Binary(operator, token.start));
                    expect = Expect::Value;
                    index += 1;
                }
                Lexeme::Relation => {
                    flush_arithmetic(&mut pending, &mut nodes, &mut operands);
                    match pending.pop() {
                        Some(Pending::ComparisonLeft) => {
                            pending.push(Pending::ComparisonRight);
                            expect = Expect::Value;
                            index += 1;
                        }
                        _ => return Reading::Syntax,
                    }
                }
                Lexeme::Comma => {
                    flush_arithmetic(&mut pending, &mut nodes, &mut operands);
                    match pending.pop() {
                        Some(Pending::Call(mut call)) => {
                            let _ = operands.pop();
                            call.count += 1;
                            let next_expect = model_arg_expect(call.kind, call.count);
                            pending.push(Pending::Call(call));
                            expect = next_expect;
                            index += 1;
                        }
                        Some(Pending::Binding) => {
                            let _ = operands.pop();
                            let Some(Pending::Call(mut call)) = pending.pop() else {
                                return Reading::Syntax;
                            };
                            call.count += 1;
                            let next_expect = model_arg_expect(call.kind, call.count);
                            pending.push(Pending::Call(call));
                            expect = next_expect;
                            index += 1;
                        }
                        Some(Pending::ComparisonRight) => {
                            let right = operands.pop().unwrap();
                            let left = operands.pop().unwrap();
                            let span = (nodes[left].outer.0, nodes[right].outer.1);
                            operands.push(nodes.len());
                            nodes.push(ModelNode {
                                shape: Shape::Name,
                                span,
                                outer: span,
                                opens: Vec::new(),
                            });
                            expect = Expect::CondFollow;
                        }
                        _ => return Reading::Syntax,
                    }
                }
                Lexeme::Close => {
                    flush_arithmetic(&mut pending, &mut nodes, &mut operands);
                    match pending.pop() {
                        Some(Pending::Open(start)) => {
                            let node = &mut nodes[*operands.last().unwrap()];
                            node.outer = (start, token.end);
                            node.opens.push(start);
                            index += 1;
                        }
                        Some(Pending::Call(mut call)) => {
                            let _ = operands.pop();
                            call.count += 1;
                            let Some(next_expect) =
                                finish_model_call(call, token.end, &mut nodes, &mut operands)
                            else {
                                return Reading::Syntax;
                            };
                            expect = next_expect;
                            index += 1;
                        }
                        Some(Pending::Binding) => {
                            let _ = operands.pop();
                            let Some(Pending::Call(mut call)) = pending.pop() else {
                                return Reading::Syntax;
                            };
                            call.count += 1;
                            let Some(next_expect) =
                                finish_model_call(call, token.end, &mut nodes, &mut operands)
                            else {
                                return Reading::Syntax;
                            };
                            expect = next_expect;
                            index += 1;
                        }
                        Some(Pending::ComparisonRight) => {
                            let right = operands.pop().unwrap();
                            let left = operands.pop().unwrap();
                            let span = (nodes[left].outer.0, nodes[right].outer.1);
                            operands.push(nodes.len());
                            nodes.push(ModelNode {
                                shape: Shape::Name,
                                span,
                                outer: span,
                                opens: Vec::new(),
                            });
                            expect = Expect::CondFollow;
                        }
                        _ => return Reading::Syntax,
                    }
                }
                Lexeme::Name if RESERVED.contains(&text) || next == Some(Lexeme::Open) => {
                    return Reading::Ordered(
                        FaultKind::Syntax,
                        "a reserved name or a call where an operator is expected",
                    );
                }
                _ => return Reading::Syntax,
            },
            Expect::CondFollow => match token.lexeme {
                Lexeme::Comma => {
                    let Some(Pending::Call(mut call)) = pending.pop() else {
                        return Reading::Syntax;
                    };
                    let _ = operands.pop();
                    call.count += 1;
                    let next_expect = model_arg_expect(call.kind, call.count);
                    pending.push(Pending::Call(call));
                    expect = next_expect;
                    index += 1;
                }
                Lexeme::Close => {
                    let Some(Pending::Call(mut call)) = pending.pop() else {
                        return Reading::Syntax;
                    };
                    let _ = operands.pop();
                    call.count += 1;
                    let Some(next_expect) =
                        finish_model_call(call, token.end, &mut nodes, &mut operands)
                    else {
                        return Reading::Syntax;
                    };
                    expect = next_expect;
                    index += 1;
                }
                _ => return Reading::Syntax,
            },
        }
    }
    if expect != Expect::ValueFollow {
        return Reading::Syntax;
    }
    while let Some(operation) = pending.pop() {
        match operation {
            Pending::Negate(_) | Pending::Binary(_, _) => {
                apply(operation, &mut nodes, &mut operands);
            }
            _ => return Reading::Syntax,
        }
    }
    assert_eq!(operands, [nodes.len() - 1], "the root is the last node");
    Reading::Tree(ModelTree { nodes })
}

fn leaf(nodes: &mut Vec<ModelNode>, operands: &mut Vec<usize>, shape: Shape, token: &Token) {
    let span = (token.start, token.end);
    operands.push(nodes.len());
    nodes.push(ModelNode {
        shape,
        span,
        outer: span,
        opens: Vec::new(),
    });
}

/// Builds the node of a unary minus or a binary operator from its operands
/// on the stack.
fn apply(operation: Pending, nodes: &mut Vec<ModelNode>, operands: &mut Vec<usize>) {
    let (shape, span) = match operation {
        Pending::Negate(at) => {
            let operand = operands.pop().unwrap();
            (Shape::Negate(operand), (at, nodes[operand].outer.1))
        }
        Pending::Binary(operator, at) => {
            let right = operands.pop().unwrap();
            let left = operands.pop().unwrap();
            let shape = Shape::Binary {
                operator,
                at,
                left,
                right,
            };
            (shape, (nodes[left].outer.0, nodes[right].outer.1))
        }
        _ => panic!("not an arithmetic operation"),
    };
    operands.push(nodes.len());
    nodes.push(ModelNode {
        shape,
        span,
        outer: span,
        opens: Vec::new(),
    });
}

impl ModelTree {
    fn has_names(&self) -> bool {
        self.nodes
            .iter()
            .any(|node| matches!(node.shape, Shape::Name))
    }

    /// The depth of the input in the measure of the contract, and the start
    /// of every token that opens a level, with that level. The whole input is
    /// at level 1, and one level deeper than the construct that holds them
    /// are the contents of a pair of parentheses, the operand of a unary
    /// minus, the exponent of a power and every operand of a chain after its
    /// first: the right operand of a binary node, opened by its operator.
    fn levels(&self) -> (u64, Vec<(usize, u64)>) {
        let mut openings = Vec::new();
        let mut depth = 0;
        let mut stack = vec![(self.nodes.len() - 1, 1_u64)];
        while let Some((index, place)) = stack.pop() {
            let node = &self.nodes[index];
            let parentheses = node.opens.len() as u64;
            for (inner, start) in node.opens.iter().enumerate() {
                openings.push((*start, place + parentheses - inner as u64));
            }
            let level = place + parentheses;
            depth = depth.max(level);
            match node.shape {
                Shape::Negate(operand) => {
                    openings.push((node.span.0, level + 1));
                    stack.push((operand, level + 1));
                }
                Shape::Binary {
                    at, left, right, ..
                } => {
                    stack.push((left, level));
                    openings.push((at, level + 1));
                    stack.push((right, level + 1));
                }
                Shape::Literal | Shape::Name => {}
            }
        }
        (depth, openings)
    }

    /// The span and the level of the failure of `max_depth` for an input of
    /// `length` bytes, or `None` when the input is not deeper: the whole
    /// input for the level 1, and otherwise the first token in reading order
    /// that opens a level beyond the limit.
    fn depth_failure(&self, length: usize, max_depth: u64) -> Option<((usize, usize), u64)> {
        let (depth, openings) = self.levels();
        if depth <= max_depth {
            return None;
        }
        if max_depth == 0 {
            return Some(((0, length), 1));
        }
        let (start, level) = openings
            .into_iter()
            .filter(|opening| opening.1 > max_depth)
            .min_by_key(|opening| opening.0)?;
        Some(((start, start + 1), level))
    }
}

/// An exact rational of the model: a numerator and a positive denominator
/// in lowest terms, in `i128`. Every operation returns `None` when a part
/// does not fit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Fraction {
    numerator: i128,
    denominator: i128,
}

fn gcd(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let remainder = a % b;
        a = b;
        b = remainder;
    }
    a
}

impl Fraction {
    const ONE: Self = Self {
        numerator: 1,
        denominator: 1,
    };

    /// `numerator / denominator` in lowest terms; `None` for the denominator
    /// 0, which no caller passes, and when a part does not fit.
    fn new(numerator: i128, denominator: i128) -> Option<Self> {
        if denominator == 0 {
            return None;
        }
        let divisor =
            i128::try_from(gcd(numerator.unsigned_abs(), denominator.unsigned_abs())).ok()?;
        let (numerator, denominator) = (numerator / divisor, denominator / divisor);
        if denominator < 0 {
            Self::new(numerator.checked_neg()?, denominator.checked_neg()?)
        } else {
            Some(Self {
                numerator,
                denominator,
            })
        }
    }

    /// The value of a decimal literal: its digits as an integer over $10^k$
    /// for $k$ digits after the point.
    fn literal(text: &str) -> Option<Self> {
        let mut numerator: i128 = 0;
        let mut denominator: i128 = 1;
        let mut fraction = false;
        for byte in text.bytes() {
            if byte == b'.' {
                fraction = true;
                continue;
            }
            numerator = numerator
                .checked_mul(10)?
                .checked_add(i128::from(byte - b'0'))?;
            if fraction {
                denominator = denominator.checked_mul(10)?;
            }
        }
        Self::new(numerator, denominator)
    }

    fn is_zero(self) -> bool {
        self.numerator == 0
    }

    fn plus(self, other: Self) -> Option<Self> {
        let numerator = self
            .numerator
            .checked_mul(other.denominator)?
            .checked_add(other.numerator.checked_mul(self.denominator)?)?;
        Self::new(numerator, self.denominator.checked_mul(other.denominator)?)
    }

    fn times(self, other: Self) -> Option<Self> {
        let first = i128::try_from(gcd(
            self.numerator.unsigned_abs(),
            other.denominator.unsigned_abs(),
        ))
        .ok()?;
        let second = i128::try_from(gcd(
            other.numerator.unsigned_abs(),
            self.denominator.unsigned_abs(),
        ))
        .ok()?;
        let numerator = (self.numerator / first).checked_mul(other.numerator / second)?;
        let denominator = (self.denominator / second).checked_mul(other.denominator / first)?;
        Self::new(numerator, denominator)
    }

    fn negated(self) -> Option<Self> {
        Some(Self {
            numerator: self.numerator.checked_neg()?,
            denominator: self.denominator,
        })
    }

    /// The reciprocal of a number other than 0.
    fn reciprocal(self) -> Option<Self> {
        Self::new(self.denominator, self.numerator)
    }

    /// The power $k$; a zero base with $k < 0$ is excluded by the caller.
    fn power(self, exponent: i128) -> Option<Self> {
        let base = if exponent < 0 {
            self.reciprocal()?
        } else {
            self
        };
        if exponent == 0 {
            return Some(Self::ONE);
        }
        if base.denominator == 1 && matches!(base.numerator, 0 | 1) {
            return Some(base);
        }
        if base.denominator == 1 && base.numerator == -1 {
            return Some(if exponent % 2 == 0 { Self::ONE } else { base });
        }
        // Any other base overflows within 127 factors.
        let mut result = Self::ONE;
        for _ in 0..exponent.unsigned_abs() {
            result = result.times(base)?;
        }
        Some(result)
    }
}

/// What the model expects of a numeric input in the grammar.
#[derive(Debug)]
enum Expected {
    /// The value.
    Number(Fraction),
    /// A fault with its span.
    Fault(FaultKind, (usize, usize)),
    /// An exponent beyond `max_exponent`, with its span.
    ExponentLimit((usize, usize)),
    /// The integers of the model overflowed before the outcome was known.
    Unknown,
}

/// Evaluates the tree of a numeric input as `docs/semantics.md` maps syntax
/// to terms: the operands of a node before it, from left to right, and the
/// first failure ends the evaluation. The divisor of a `/` is inverted, and
/// the operand of a `-` negated, right after it, which is the order of the
/// left-associative reading of a chain; a division by zero has the span from
/// the start of the chain to the end of the divisor. The exponent of a power
/// must be an integer, else `NonIntegerExponent` with the span of the
/// exponent and its parentheses; then its magnitude is checked against
/// `max_exponent` with the same span; then a negative power of 0 fails with
/// `DivisionByZero` and the span of the power.
fn evaluate(tree: &ModelTree, source: &str, max_exponent: u64) -> Expected {
    let bound = u128::from(max_exponent.min(i64::MAX.unsigned_abs()));
    let mut values: Vec<Fraction> = Vec::with_capacity(tree.nodes.len());
    for node in &tree.nodes {
        let value = match node.shape {
            Shape::Literal => Fraction::literal(&source[node.span.0..node.span.1]),
            Shape::Name => return Expected::Unknown,
            Shape::Negate(operand) => values[operand].negated(),
            Shape::Binary {
                operator,
                left,
                right,
                ..
            } => {
                let (a, b) = (values[left], values[right]);
                match operator {
                    b'+' => a.plus(b),
                    b'-' => b.negated().and_then(|b| a.plus(b)),
                    b'*' => a.times(b),
                    b'/' if b.is_zero() => {
                        return Expected::Fault(FaultKind::DivisionByZero, node.span);
                    }
                    b'/' => b.reciprocal().and_then(|b| a.times(b)),
                    _ => {
                        let exponent = tree.nodes[right].outer;
                        if b.denominator != 1 {
                            return Expected::Fault(FaultKind::NonIntegerExponent, exponent);
                        }
                        if b.numerator.unsigned_abs() > bound {
                            return Expected::ExponentLimit(exponent);
                        }
                        if a.is_zero() && b.numerator < 0 {
                            return Expected::Fault(FaultKind::DivisionByZero, node.span);
                        }
                        a.power(b.numerator)
                    }
                }
            }
        };
        match value {
            Some(value) => values.push(value),
            None => return Expected::Unknown,
        }
    }
    values
        .last()
        .map_or(Expected::Unknown, |value| Expected::Number(*value))
}

// ---------------------------------------------------------------------------
// Pieces of input

const DIGITS: [&str; 10] = ["0", "1", "2", "3", "4", "5", "6", "7", "8", "9"];

/// The whitespace of the grammar.
const SPACES: [&str; 5] = [" ", "\t", "\n", "\r", "\x0c"];

/// ASCII characters that start no token of a numeric expression: the vertical
/// tab, NUL, delete, escape and punctuation, some of which other start symbols
/// read, as `parse_scope` reads `:`, `&` and `!`.
const STRAY_ASCII: [&str; 27] = [
    "\x0b", "\0", "\x7f", "\x1b", "=", ",", ";", "!", "#", "$", "%", "&", "[", "]", "{", "}", "<",
    ">", "?", "@", "~", "`", "|", "\\", "\"", "'", ":",
];

/// Characters outside ASCII, of two, three and four bytes: spaces, signs and
/// digits of other scripts, letters, a combining mark and the last code
/// point. Each starts no token.
const NON_ASCII: [&str; 20] = [
    "\u{a0}",
    "\u{85}",
    "\u{2003}",
    "\u{2028}",
    "\u{feff}",
    "\u{d7}",
    "\u{f7}",
    "\u{2212}",
    "\u{2013}",
    "\u{b2}",
    "\u{661}",
    "\u{2460}",
    "\u{3bb}",
    "\u{3c0}",
    "\u{e9}",
    "\u{131}",
    "\u{212a}",
    "\u{301}",
    "\u{1f600}",
    "\u{10ffff}",
];

/// Identifiers: symbols, names that resemble the reserved ones and command
/// words.
const NAMES: [&str; 20] = [
    "x",
    "y",
    "z",
    "x_1",
    "_",
    "_t",
    "Pi",
    "ii",
    "pi2",
    "I",
    "undefined_",
    "e",
    "diff",
    "expand",
    "eval",
    "sin",
    "f",
    "X9",
    "pii",
    "undefine",
];

/// Function-call syntax, both valid and invalid.
const CALLS: [&str; 15] = [
    "f(",
    "sin (",
    "max(x, y)",
    "pi(",
    "i(2)",
    "diff(x)",
    "g\t(",
    "undefined(",
    "h(x",
    "sin(x)",
    "rootn(x, 3)",
    "piecewise(x > 0, 1, 2)",
    "derivative(x, pi, 1)",
    "derivative(x, pi$)",
    "substitute(x, i = 1)",
];

/// Number literals, valid and malformed.
const NUMBER_PIECES: [&str; 24] = [
    "0",
    "1",
    "2",
    "3",
    "10",
    "1.5",
    "0.25",
    "007",
    "4096",
    "4097",
    "5000",
    "123456789012345678901234567890",
    ".5",
    "1.",
    "1e-3",
    "1e3",
    "2x",
    "1_000",
    "1.2.3",
    "0x10",
    ".",
    "1..2",
    "2.x",
    "0.0",
];

/// Operators and parentheses, alone and in pairs.
const OPERATOR_PIECES: [&str; 14] = [
    "+", "-", "*", "/", "^", "(", ")", "**", "--", "^-", "/-", "-(", ")^", "^(",
];

/// Number literals of the generated expressions.
const LITERALS: [&str; 24] = [
    "0", "1", "2", "3", "4", "5", "7", "9", "10", "12", "100", "007", "0.5", "1.5", "2.25", "0.1",
    "0.125", "3.0", "10.01", "0.0", "00", "1234", "65536", "1.000",
];

/// Divisors whose value is 0.
const ZEROS: [&str; 8] = [
    "0",
    "0.0",
    "00",
    "(1-1)",
    "(2*0)",
    "-0",
    "(3 - 3)",
    "(0.5 - 1/2)",
];

/// Powers of 0, 1 and $-1$ at the bounds of `max_exponent`, and of 0 with
/// negative exponents, within that bound and beyond it, where the exponent
/// is checked first.
const EDGE_POWERS: [&str; 13] = [
    "0^-1",
    "0^(-2)",
    "(1-1)^-3",
    "0^(1-2)",
    "1^4096",
    "(-1)^4097",
    "0^4097",
    "1^-4096",
    "(-1)^(2^12)",
    "0^0",
    "0^-4097",
    "0^(-5000)",
    "(0*7)^-(2^13)",
];

/// Exponents that are small integer literals.
const SMALL_EXPONENTS: [&str; 10] = ["0", "1", "2", "2", "3", "3", "4", "5", "-1", "-2"];

/// Exponents whose value is an integer.
const INTEGER_EXPONENTS: [&str; 10] = [
    "(1+1)",
    "(4/2)",
    "(2*-1)",
    "(-3)",
    "(3-5)",
    "(0)",
    "(2^2)",
    "-(1)",
    "--2",
    "(6/3 - 1)",
];

/// Exponents whose value is not an integer.
const FRACTIONAL_EXPONENTS: [&str; 7] =
    ["(1/2)", "0.5", "(2/3)", "1.5", "(-1/3)", "-(1/2)", "(7/2)"];

/// Exponents beyond the default `max_exponent`, and some at its bound.
const LARGE_EXPONENTS: [&str; 9] = [
    "4096",
    "4097",
    "5000",
    "(2^12)",
    "(2^13)",
    "99999999999999999999",
    "(-4097)",
    "(2^70)",
    "-5000",
];

/// Inputs at the edges of the term core and the limits, with names.
const EDGE_INPUTS: [&str; 26] = [
    "1/(x-x)",
    "(x+y)^4096*(y+x)^4096",
    "9^9^9",
    "x^(1/2)",
    "0^-1",
    "(1/0)^0",
    "0*(1/0)",
    "x^4097",
    "x^(2^70)",
    "2^4096",
    "2^4095*2",
    "pi",
    "i",
    "undefined",
    "f(x)",
    "x/(0*x^(-1))",
    "1/0 + x^y",
    "x^y + 1/0",
    "x^-1 - x^-1",
    "(x^-1)^0 * y",
    "-3/4 + x - 1/2*y",
    "5 + 0*x^(-1)",
    "derivative(x, pi, 1)",
    "derivative(x, pi$)",
    "substitute(x, i = 1)",
    "piecewise(true, 7, undefined)",
];

/// Which productions the expression writer uses.
#[derive(Clone, Copy)]
struct Grammar {
    /// `/` and `^` besides `+`, `-` and `*`.
    divisions_and_powers: bool,
    /// Identifiers among the operands, and now and then a reserved name or a
    /// call.
    names: bool,
}

const RESTRICTED_GRAMMAR: Grammar = Grammar {
    divisions_and_powers: false,
    names: false,
};

const NUMERIC_GRAMMAR: Grammar = Grammar {
    divisions_and_powers: true,
    names: false,
};

const FULL_GRAMMAR: Grammar = Grammar {
    divisions_and_powers: true,
    names: true,
};

/// Writes whitespace between two tokens: often none, often a space, and
/// sometimes any of the five kinds.
fn write_space(random: &mut SplitMix64, text: &mut String) {
    match random.below(8) {
        0..=3 => {}
        4 | 5 => text.push(' '),
        _ => {
            for _ in 0..=random.below(2) {
                text.push_str(random.pick(&SPACES));
            }
        }
    }
}

fn write_digits(random: &mut SplitMix64, count: u64, text: &mut String) {
    for _ in 0..count {
        text.push_str(random.pick(&DIGITS));
    }
}

/// Writes a valid number literal.
fn write_literal(random: &mut SplitMix64, text: &mut String) {
    match random.below(4) {
        0 => text.push_str(random.pick(&LITERALS)),
        1 => {
            let count = 1 + random.below(8);
            write_digits(random, count, text);
        }
        2 => {
            let count = 1 + random.below(4);
            write_digits(random, count, text);
            text.push('.');
            let count = 1 + random.below(4);
            write_digits(random, count, text);
        }
        _ => text.push_str(&random.below(13).to_string()),
    }
}

/// Writes an expression of the grammar: a chain of terms joined by `+` and
/// `-`, with at most `depth` more levels of parentheses.
fn write_expression(random: &mut SplitMix64, grammar: Grammar, depth: u32, text: &mut String) {
    let terms = 1 + random.below(3);
    for index in 0..terms {
        if index > 0 {
            write_space(random, text);
            text.push_str(random.pick(&["+", "-"]));
            write_space(random, text);
        }
        write_term(random, grammar, depth, text);
    }
}

/// Writes a chain of unary operands joined by `*` and, when the grammar has
/// them, `/`, whose divisor is now and then 0.
fn write_term(random: &mut SplitMix64, grammar: Grammar, depth: u32, text: &mut String) {
    let factors = 1 + random.below(3);
    for index in 0..factors {
        if index > 0 {
            write_space(random, text);
            let division = grammar.divisions_and_powers && random.chance(1, 3);
            text.push(if division { '/' } else { '*' });
            write_space(random, text);
            if division && random.chance(1, 8) {
                text.push_str(random.pick(&ZEROS));
                continue;
            }
        }
        write_unary(random, grammar, depth, text);
    }
}

/// Writes a unary operand: a unary minus before a unary operand, or a power.
fn write_unary(random: &mut SplitMix64, grammar: Grammar, depth: u32, text: &mut String) {
    let mut signs = 0;
    while signs < 4 && random.chance(1, 6) {
        text.push('-');
        write_space(random, text);
        signs += 1;
    }
    write_power(random, grammar, depth, text);
}

/// Writes a primary operand, with an exponent when the grammar has powers.
fn write_power(random: &mut SplitMix64, grammar: Grammar, depth: u32, text: &mut String) {
    if grammar.divisions_and_powers && random.chance(1, 50) {
        text.push_str(random.pick(&EDGE_POWERS));
        return;
    }
    write_primary(random, grammar, depth, text);
    if grammar.divisions_and_powers && random.chance(1, 5) {
        write_space(random, text);
        text.push('^');
        write_space(random, text);
        write_exponent(random, grammar, depth, text);
    }
}

/// Writes the exponent of a power: mostly a small integer, sometimes an
/// expression whose value is an integer, a fraction or beyond
/// `max_exponent`, and sometimes any unary operand.
fn write_exponent(random: &mut SplitMix64, grammar: Grammar, depth: u32, text: &mut String) {
    match random.below(20) {
        0..=10 => text.push_str(random.pick(&SMALL_EXPONENTS)),
        11..=13 => text.push_str(random.pick(&INTEGER_EXPONENTS)),
        14 | 15 => text.push_str(random.pick(&FRACTIONAL_EXPONENTS)),
        16 => text.push_str(random.pick(&LARGE_EXPONENTS)),
        _ if depth == 0 => text.push_str(random.pick(&SMALL_EXPONENTS)),
        _ => write_unary(random, grammar, depth - 1, text),
    }
}

/// Writes a number, an identifier, or an expression in parentheses.
fn write_primary(random: &mut SplitMix64, grammar: Grammar, depth: u32, text: &mut String) {
    if depth > 0 && random.chance(1, 4) {
        text.push('(');
        write_space(random, text);
        write_expression(random, grammar, depth - 1, text);
        write_space(random, text);
        text.push(')');
    } else if grammar.names && random.chance(1, 3) {
        match random.below(25) {
            0 => text.push_str(random.pick(&RESERVED)),
            1 => text.push_str(random.pick(&CALLS)),
            _ => text.push_str(random.pick(&NAMES)),
        }
    } else {
        write_literal(random, text);
    }
}

/// A random byte offset of `text` on a character boundary, up to its length.
fn boundary(random: &mut SplitMix64, text: &str) -> usize {
    let mut at = random.index(text.len() + 1);
    while !text.is_char_boundary(at) {
        at -= 1;
    }
    at
}

/// Applies one to three random edits to `text`: inserting, deleting or
/// replacing a character, or repeating a piece of the text; `write` writes
/// the inserted characters.
fn mutate(random: &mut SplitMix64, text: &mut String, write: fn(&mut SplitMix64, &mut String)) {
    let edits = 1 + random.below(3);
    for _ in 0..edits {
        let at = boundary(random, text);
        match random.below(4) {
            0 => {
                let mut piece = String::new();
                write(random, &mut piece);
                text.insert_str(at, &piece);
            }
            1 if at < text.len() => {
                text.remove(at);
            }
            2 if at < text.len() => {
                text.remove(at);
                let mut piece = String::new();
                write(random, &mut piece);
                text.insert_str(at, &piece);
            }
            _ => {
                let end = boundary(random, text);
                let (start, end) = (at.min(end), at.max(end));
                let piece = text[start..end].to_owned();
                text.insert_str(end, &piece);
            }
        }
    }
}

/// Writes a character of the restricted alphabet: digits, `.`, `+`, `-`,
/// `*`, parentheses, whitespace and characters that start no token.
fn write_restricted_character(random: &mut SplitMix64, text: &mut String) {
    match random.below(20) {
        0..=6 => text.push_str(random.pick(&DIGITS)),
        7..=12 => text.push_str(random.pick(&["+", "-", "*", "(", ")", "."])),
        13 | 14 => text.push(' '),
        15 => text.push_str(random.pick(&SPACES)),
        16 | 17 => text.push_str(random.pick(&STRAY_ASCII)),
        _ => text.push_str(random.pick(&NON_ASCII)),
    }
}

/// Writes a character or a word of the full alphabet: the restricted
/// alphabet with letters, `_`, `/` and `^`, and now and then a whole name,
/// reserved name or call.
fn write_full_character(random: &mut SplitMix64, text: &mut String) {
    const LETTERS: &[u8] = b"abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ_";
    match random.below(24) {
        0..=4 => text.push_str(random.pick(&DIGITS)),
        5..=9 => text.push(char::from(random.pick(LETTERS))),
        10..=14 => text.push_str(random.pick(&["+", "-", "*", "/", "^", "(", ")", "."])),
        15 | 16 => text.push(' '),
        17 => text.push_str(random.pick(&SPACES)),
        18 | 19 => text.push_str(random.pick(&STRAY_ASCII)),
        20 | 21 => text.push_str(random.pick(&NON_ASCII)),
        _ => match random.below(3) {
            0 => text.push_str(random.pick(&RESERVED)),
            1 => text.push_str(random.pick(&CALLS)),
            _ => text.push_str(random.pick(&NAMES)),
        },
    }
}

/// A length of a soup: 0 to 9, 10 to 99 or 100 to 400 bytes, or any length
/// up to 400.
fn soup_length(random: &mut SplitMix64) -> u64 {
    match random.below(4) {
        0 => random.below(10),
        1 => 10 + random.below(90),
        2 => 100 + random.below(301),
        _ => random.below(401),
    }
}

/// A number of levels of nesting: around the default `max_depth` of 128,
/// and up to 3,000.
fn levels(random: &mut SplitMix64) -> usize {
    let levels = match random.below(4) {
        0 => 1 + random.below(130),
        1 => 124 + random.below(10),
        2 => 1 + random.below(600),
        _ => 1 + random.below(3_000),
    };
    levels as usize
}

/// Writes deep nesting or a long chain over the restricted alphabet.
fn write_deep_restricted(random: &mut SplitMix64, text: &mut String) {
    let levels = levels(random);
    let mut core = String::new();
    write_expression(random, RESTRICTED_GRAMMAR, 1, &mut core);
    match random.below(8) {
        0 => {
            text.push_str(&"(".repeat(levels));
            text.push_str(&core);
            text.push_str(&")".repeat(levels));
        }
        1 => {
            text.push_str(&"-".repeat(levels));
            text.push_str(&core);
        }
        2 => {
            text.push_str(&"1+(".repeat(levels));
            text.push('1');
            text.push_str(&")".repeat(levels));
        }
        3 => {
            text.push_str(&"(-".repeat(levels));
            text.push_str(&core);
            text.push_str(&")".repeat(levels));
        }
        4 => {
            let closing = (levels + random.index(5)).saturating_sub(2);
            text.push_str(&"(".repeat(levels));
            text.push_str(&core);
            text.push_str(&")".repeat(closing));
        }
        5 => {
            // A long flat chain: past the default `max_nodes` of 8192 from
            // 4097 operands on.
            let operands = 1 + random.below(6_000);
            for index in 0..operands {
                if index > 0 {
                    text.push_str(random.pick(&["+", "-", "+", "*"]));
                }
                text.push_str(random.pick(&DIGITS));
            }
        }
        6 => {
            text.push_str(&"1*(".repeat(levels));
            text.push('2');
            text.push_str(&")".repeat(levels));
        }
        _ => {
            text.push_str(&"( ".repeat(levels));
            text.push_str(&core);
            text.push_str(&" )".repeat(levels));
        }
    }
}

/// Writes deep nesting, towers and long chains over the full alphabet, and
/// the inputs at the edges of the term core and the limits.
fn write_deep_full(random: &mut SplitMix64, text: &mut String) {
    let levels = levels(random);
    match random.below(10) {
        0 => {
            text.push_str(&"x^".repeat(levels));
            text.push('x');
        }
        1 => {
            text.push_str(&"2^".repeat(1 + random.index(8)));
            text.push('1');
        }
        2 => {
            text.push_str(&"(x+".repeat(levels));
            text.push('y');
            text.push_str(&")".repeat(levels));
        }
        3 => text.push_str(&"f(".repeat(levels)),
        4 => {
            text.push_str(&"-x^-".repeat(levels));
            text.push('y');
        }
        5 => {
            text.push_str(&"x/".repeat(levels));
            text.push('x');
        }
        6 => text.push_str(random.pick(&EDGE_INPUTS)),
        7 => {
            text.push_str(&"x + ".repeat(levels));
            text.push('x');
        }
        8 => {
            text.push_str(&"(".repeat(levels));
            text.push_str(random.pick(&["pi", "x", "2", "x^(1/2)", "1/0"]));
            text.push_str(&")".repeat(levels));
        }
        _ => {
            let mut core = String::new();
            write_expression(random, FULL_GRAMMAR, 3, &mut core);
            text.push_str(&"(".repeat(levels));
            text.push_str(&core);
            text.push_str(&")".repeat(levels));
        }
    }
}

/// Writes a restricted input of one of four kinds, counted in `tally`.
fn write_restricted_input(random: &mut SplitMix64, text: &mut String, tally: &mut Tally) {
    match random.below(20) {
        0..=5 => {
            tally.add("soups", 1);
            for _ in 0..soup_length(random) {
                write_restricted_character(random, text);
            }
        }
        6..=10 => {
            tally.add("expressions", 1);
            let depth = random.below(5) as u32;
            write_expression(random, RESTRICTED_GRAMMAR, depth, text);
        }
        11..=15 => {
            tally.add("edited expressions", 1);
            let depth = random.below(5) as u32;
            write_expression(random, RESTRICTED_GRAMMAR, depth, text);
            mutate(random, text, write_restricted_character);
        }
        _ => {
            tally.add("deep nesting and long chains", 1);
            write_deep_restricted(random, text);
            if random.chance(1, 4) {
                mutate(random, text, write_restricted_character);
            }
        }
    }
}

/// Writes a full input of one of four kinds, counted in `tally`.
fn write_full_input(random: &mut SplitMix64, text: &mut String, tally: &mut Tally) {
    match random.below(20) {
        0..=4 => {
            tally.add("soups", 1);
            for _ in 0..soup_length(random) {
                write_full_character(random, text);
            }
        }
        5..=9 => {
            tally.add("token soups", 1);
            for _ in 0..random.below(60) {
                match random.below(10) {
                    0..=2 => text.push_str(random.pick(&NAMES)),
                    3 => text.push_str(random.pick(&RESERVED)),
                    4 => text.push_str(random.pick(&CALLS)),
                    5 | 6 => text.push_str(random.pick(&NUMBER_PIECES)),
                    _ => text.push_str(random.pick(&OPERATOR_PIECES)),
                }
                if random.chance(2, 3) {
                    write_space(random, text);
                }
            }
        }
        10..=14 => {
            tally.add("expressions", 1);
            let depth = random.below(5) as u32;
            write_expression(random, FULL_GRAMMAR, depth, text);
            if random.chance(1, 2) {
                mutate(random, text, write_full_character);
            }
        }
        _ => {
            tally.add("deep nesting, towers and edges", 1);
            write_deep_full(random, text);
            if random.chance(1, 4) {
                mutate(random, text, write_full_character);
            }
        }
    }
}

/// Counts the length and the characters of an input.
fn note_input(source: &str, tally: &mut Tally) {
    let length = match source.len() {
        0 => "inputs of 0 bytes",
        1..=9 => "inputs of 1 to 9 bytes",
        10..=99 => "inputs of 10 to 99 bytes",
        100..=400 => "inputs of 100 to 400 bytes",
        _ => "inputs of more than 400 bytes",
    };
    tally.add(length, 1);
    if !source.is_ascii() {
        tally.add("inputs with characters outside ASCII", 1);
    }
}

// ---------------------------------------------------------------------------
// Random input over the restricted alphabet

#[test]
fn restricted_inputs_give_a_term_a_syntax_error_or_a_resource_limit() {
    let property = "restricted_inputs_give_a_term_a_syntax_error_or_a_resource_limit";
    let tally = run(property, RESTRICTED_SEED, INPUTS, check_restricted);
    tally.require(
        property,
        &[
            "inputs of 0 bytes",
            "inputs of 1 to 9 bytes",
            "inputs of 10 to 99 bytes",
            "inputs of 100 to 400 bytes",
            "inputs of more than 400 bytes",
            "inputs with characters outside ASCII",
            "inputs deeper than the default max_depth",
            "values compared with the model",
            "generous limits: a term",
            "generous limits: Syntax",
            "default limits: a term",
            "default limits: Syntax",
            "default limits: ResourceLimit max_depth",
            "default limits: ResourceLimit max_nodes",
            "a small limit: ResourceLimit max_input_bytes",
            "a small limit: ResourceLimit max_depth",
            "a small limit: ResourceLimit max_nodes",
            "a small limit: ResourceLimit max_work",
            "a small limit: ResourceLimit max_integer_bits",
            "a small limit: ResourceLimit max_storage_bytes",
            "depth failures predicted by the model",
            "node failures predicted by the model",
        ],
    );
}

/// Asserts that a result of a restricted input is a term, a `Syntax` error
/// or a `ResourceLimit`.
fn assert_restricted_kind(result: &Result<Term, Error>) {
    assert!(
        result
            .as_ref()
            .is_ok_and(|term| term.kind() == TermKind::Number)
            || fails_with(result, FaultKind::Syntax)
            || result
                .as_ref()
                .is_err_and(|error| error.kind() == ErrorKind::ResourceLimit),
        "an input without `/`, `^` and letters gives {}",
        report(result)
    );
}

fn check_restricted(case: &mut Case, tally: &mut Tally) {
    let mut source = String::new();
    write_restricted_input(&mut case.random, &mut source, tally);
    case.input(&source);
    note_input(&source, tally);
    assert!(
        !source
            .bytes()
            .any(|byte| byte == b'/' || byte == b'^' || is_name_start(byte)),
        "the restricted alphabet has no `/`, `^`, letters or `_`"
    );
    let tree = match read_model(&source) {
        Reading::Tree(tree) => Some(tree),
        Reading::Syntax => None,
        _ => panic!("the model reads a name in input without letters"),
    };

    // Under limits far above the input, the model decides the result: a
    // term whose number is the value of the model, or `Syntax`.
    let wide = generous();
    let reference = parse_checked(&source, &wide);
    tally.add(
        format!("generous limits: {}", outcome(&reference.result)),
        1,
    );
    assert_restricted_kind(&reference.result);
    match &tree {
        None => assert!(
            fails_with(&reference.result, FaultKind::Syntax),
            "the model reads no expression of the grammar, the parser gives {}",
            report(&reference.result)
        ),
        Some(tree) => {
            if tree.levels().0 > Limits::new().max_depth {
                tally.add("inputs deeper than the default max_depth", 1);
            }
            let expected = evaluate(tree, &source, wide.max_exponent);
            if let Expected::Number(_) = expected {
                tally.add("values compared with the model", 1);
            }
            assert!(
                reference.result.is_ok(),
                "an expression of the grammar gives {} under limits far above it",
                report(&reference.result)
            );
            assert_expected(&expected, &reference.result);
        }
    }
    if let Ok(term) = &reference.result {
        assert_reads_back(term);
    }

    // The default limits.
    let default = parse_checked(&source, &Limits::new());
    tally.add(format!("default limits: {}", outcome(&default.result)), 1);
    assert_restricted_kind(&default.result);
    assert_consistent(&default, &reference);

    // One small limit.
    let (field, limits) = small_limits(&mut case.random, source.len(), &RESTRICTED_SMALL);
    case.note(format!(
        "the third run makes {} small: {}",
        field.name(),
        limits.get(field)
    ));
    let small = parse_checked(&source, &limits);
    tally.add(format!("a small limit: {}", outcome(&small.result)), 1);
    assert_restricted_kind(&small.result);
    assert_consistent(&small, &reference);
    assert_level_one(&source, &limits, &small.result);
    if let Some(tree) = &tree {
        assert_exact_limits(&source, tree, field, &limits, &small.result);
        note_prediction(field, &small.result, tally);
    }
}

/// Counts the failures of the small limit that the model predicted.
fn note_prediction(field: LimitField, result: &Result<Term, Error>, tally: &mut Tally) {
    if field == LimitField::Depth && fails_with_limit(result, LimitField::Depth) {
        tally.add("depth failures predicted by the model", 1);
    }
    if field == LimitField::Nodes && fails_with_limit(result, LimitField::Nodes) {
        tally.add("node failures predicted by the model", 1);
    }
}

// ---------------------------------------------------------------------------
// Random input over the full alphabet

#[test]
fn full_inputs_give_only_the_listed_errors_with_spans_in_the_input() {
    let property = "full_inputs_give_only_the_listed_errors_with_spans_in_the_input";
    let tally = run(property, FULL_SEED, INPUTS, check_full);
    tally.require(
        property,
        &[
            "inputs of 0 bytes",
            "inputs of 100 to 400 bytes",
            "inputs of more than 400 bytes",
            "inputs with characters outside ASCII",
            "read as a tree",
            "read as Syntax",
            "read as Unsupported",
            "read in the order of failures: a reserved name or a call where an operator is expected",
            "read in the order of failures: a reserved name in a symbol slot before a malformed literal or a stray character",
            "values compared with the model",
            "terms read back from their display",
            "generous limits: a term",
            "generous limits: Syntax",
            "generous limits: Unsupported",
            "generous limits: OutsideDomain",
            "generous limits: NonIntegerExponent",
            "generous limits: DivisionByZero",
            "generous limits: ResourceLimit max_exponent",
            "default limits: a term",
            "default limits: ResourceLimit max_depth",
            "default limits: ResourceLimit max_integer_bits",
            "a small limit: ResourceLimit max_input_bytes",
            "a small limit: ResourceLimit max_depth",
            "a small limit: ResourceLimit max_nodes",
            "a small limit: ResourceLimit max_work",
            "a small limit: ResourceLimit max_integer_bits",
            "a small limit: ResourceLimit max_storage_bytes",
            "a small limit: ResourceLimit max_exponent",
            "depth failures predicted by the model",
            "node failures predicted by the model",
        ],
    );
}

fn check_full(case: &mut Case, tally: &mut Tally) {
    let mut source = String::new();
    write_full_input(&mut case.random, &mut source, tally);
    case.input(&source);
    note_input(&source, tally);
    let reading = read_model(&source);

    // Under limits far above the input, the model decides whether the input
    // is in the grammar, and the result of numeric input.
    let wide = generous();
    let reference = parse_checked(&source, &wide);
    let result = &reference.result;
    check_fault_text(&source, result);
    tally.add(format!("generous limits: {}", outcome(result)), 1);
    match &reading {
        Reading::Tree(tree) => {
            tally.add("read as a tree", 1);
            assert!(
                !fails_with(result, FaultKind::Syntax)
                    && !fails_with(result, FaultKind::Unsupported),
                "an expression of the grammar gives {}",
                report(result)
            );
            if !tree.has_names() {
                let expected = evaluate(tree, &source, wide.max_exponent);
                if !matches!(expected, Expected::Unknown) {
                    tally.add("values compared with the model", 1);
                }
                assert_expected(&expected, result);
            }
        }
        Reading::Syntax => {
            tally.add("read as Syntax", 1);
            assert!(
                fails_with(result, FaultKind::Syntax),
                "the model reads a syntax error first, the parser gives {}",
                report(result)
            );
        }
        Reading::Unsupported => {
            tally.add("read as Unsupported", 1);
            assert!(
                fails_with(result, FaultKind::Unsupported),
                "the model reads a reserved name in a symbol-name slot first, the parser gives {}",
                report(result)
            );
        }
        Reading::Ordered(fault, reason) => {
            tally.add(format!("read in the order of failures: {reason}"), 1);
            assert!(
                fails_with(result, *fault),
                "the order of failures gives {fault:?} first ({reason}), the parser gives {}",
                report(result)
            );
        }
    }
    if let Ok(term) = result {
        if !source.bytes().any(is_name_start) {
            assert_eq!(term.kind(), TermKind::Number, "input without names");
        }
        assert_reads_back(term);
        tally.add("terms read back from their display", 1);
    }

    // The default limits.
    let default = parse_checked(&source, &Limits::new());
    check_fault_text(&source, &default.result);
    tally.add(format!("default limits: {}", outcome(&default.result)), 1);
    assert_consistent(&default, &reference);

    // One small limit.
    let (field, limits) = small_limits(&mut case.random, source.len(), &FULL_SMALL);
    case.note(format!(
        "the third run makes {} small: {}",
        field.name(),
        limits.get(field)
    ));
    let small = parse_checked(&source, &limits);
    check_fault_text(&source, &small.result);
    tally.add(format!("a small limit: {}", outcome(&small.result)), 1);
    assert_consistent(&small, &reference);
    assert_level_one(&source, &limits, &small.result);
    if let Reading::Tree(tree) = &reading
        && !tree.has_names()
    {
        assert_exact_limits(&source, tree, field, &limits, &small.result);
        note_prediction(field, &small.result, tally);
    }
}

// ---------------------------------------------------------------------------
// Round trips of display text

/// The symbols of the generated terms, with names that resemble the
/// reserved ones and a command word.
const SYMBOLS: [&str; 14] = [
    "x",
    "y",
    "z",
    "x_1",
    "Pi",
    "ii",
    "pi2",
    "_",
    "_t",
    "I",
    "undefined_",
    "diff",
    "a1b2",
    "a_long_symbol_name",
];

/// The names among [`SYMBOLS`] that resemble a reserved name.
const RESEMBLING: [&str; 5] = ["Pi", "ii", "pi2", "I", "undefined_"];

/// Small numbers of the generated terms, as a numerator and a positive
/// denominator.
const FRACTIONS: [(i64, i64); 16] = [
    (0, 1),
    (1, 1),
    (-1, 1),
    (2, 1),
    (-2, 1),
    (3, 1),
    (1, 2),
    (-1, 2),
    (3, 4),
    (-3, 4),
    (5, 3),
    (-7, 2),
    (10, 1),
    (100, 1),
    (-12, 5),
    (2, 3),
];

/// The exponents of the generated powers.
const TERM_EXPONENTS: [i64; 11] = [-3, -2, -1, -1, 0, 0, 1, 2, 2, 3, 4];

/// Exponents of several digits, up to the default `max_exponent`, for powers
/// of bases that are not numbers.
const LARGE_TERM_EXPONENTS: [i64; 6] = [-4096, -100, -17, 12, 99, 4096];

/// The forms of display text that the round trips must exercise.
const FORMS: [&str; 21] = [
    "a negative fraction",
    "a number beyond 64 bits",
    "a name that resembles a reserved one",
    "a negative exponent",
    "a one (b^(-1))^0",
    "a power of a sum",
    "a power of a power",
    "an exponent of several digits",
    "a product with the coefficient 0",
    "a product with the coefficient -1",
    "a product with a fractional coefficient",
    "a product with a sum among its factors",
    "a product of several factors",
    "a sum with a constant",
    "a sum with a negative fractional constant",
    "a sum with a witness monomial",
    "a sum with a negative coefficient",
    "a sum with a coefficient other than 1 and -1",
    "a sum with a product as a core",
    "a sum whose text starts with a minus",
    "a sum of several monomials",
];

#[test]
fn display_text_reads_back_as_the_same_term() {
    let property = "display_text_reads_back_as_the_same_term";
    let tally = run(property, ROUND_TRIP_SEED, ROUND_TRIPS, check_round_trip);
    tally.require(property, &FORMS);
}

fn check_round_trip(case: &mut Case, tally: &mut Tally) {
    let c = &mut context(generous());
    for _ in 0..ATTEMPTS {
        match random_term(&mut case.random, 4, c) {
            Ok(term) => {
                let text = term.display(c).unwrap();
                case.input(&text);
                if text.len() > 4_000 {
                    tally.add("terms drawn again for a text beyond 4000 bytes", 1);
                    continue;
                }
                assert_reads_back(&term);
                note_forms(&term, tally);
                return;
            }
            Err(error) => tally.add(
                format!("terms drawn again after {}", outcome(&Err(error))),
                1,
            ),
        }
    }
    panic!("no term in {ATTEMPTS} attempts");
}

fn number(value: i64, c: &mut Context) -> Result<Term, Error> {
    Term::number(Rational::from(value), c)
}

fn random_symbol(random: &mut SplitMix64, c: &mut Context) -> Result<Term, Error> {
    Term::symbol(random.pick(&SYMBOLS), c)
}

/// A value in `-magnitude..=magnitude`.
fn signed(random: &mut SplitMix64, magnitude: u64) -> i64 {
    random.below(2 * magnitude + 1) as i64 - magnitude as i64
}

/// A random rational: small fractions, random fractions and decimals, and
/// numbers beyond 64 bits.
fn random_rational(random: &mut SplitMix64, c: &mut Context) -> Result<Rational, Error> {
    match random.below(8) {
        0..=3 => {
            let (numerator, denominator) = random.pick(&FRACTIONS);
            Rational::new(Integer::from(numerator), Integer::from(denominator), c)
        }
        4 => {
            let numerator = signed(random, 1_000_000_000);
            let denominator = 1 + random.below(1_000_000);
            Rational::new(Integer::from(numerator), Integer::from(denominator), c)
        }
        5 => {
            let numerator = signed(random, 10_000_000);
            let denominator = Rational::from(10).power(random.below(7) as i64, c)?;
            Rational::from(numerator).divide(&denominator, c)
        }
        6 => {
            let power = Rational::from(2).power(64 + random.below(137) as i64, c)?;
            let numerator = power.add(&Rational::from(signed(random, 1000)), c)?;
            let denominator = Rational::from(3).power(random.below(41) as i64, c)?;
            numerator.divide(&denominator, c)
        }
        _ => {
            let power = Rational::from(10).power(19 + random.below(42) as i64, c)?;
            let nines = power.subtract(&Rational::from(1), c)?;
            if random.chance(1, 2) {
                nines.negate(c)
            } else {
                Ok(nines)
            }
        }
    }
}

fn random_number(random: &mut SplitMix64, c: &mut Context) -> Result<Term, Error> {
    let value = random_rational(random, c)?;
    Term::number(value, c)
}

/// A random term built through the constructors of the term core, with at
/// most `depth` levels of operations: sums, products, powers, negations,
/// differences and quotients of random terms, the witness shapes, sums
/// scaled by numbers, sums whose content is not 1 as factors and bases, like
/// terms, powers of powers, and scaled copies of one sum among the operands
/// of a sum.
fn random_term(random: &mut SplitMix64, depth: u32, c: &mut Context) -> Result<Term, Error> {
    if depth == 0 || random.chance(1, 4) {
        return if random.chance(11, 20) {
            random_symbol(random, c)
        } else {
            random_number(random, c)
        };
    }
    let below = depth - 1;
    match random.below(15) {
        0 | 1 => {
            let count = 2 + random.below(3);
            let parts = random_terms(random, count, below, c)?;
            Term::sum(&parts, c)
        }
        2 | 3 => {
            let count = 2 + random.below(2);
            let parts = random_terms(random, count, below, c)?;
            Term::product(&parts, c)
        }
        4 => {
            if random.chance(1, 6) {
                let base = if random.chance(1, 2) {
                    random_symbol(random, c)?
                } else {
                    content_sum(random, below, c)?
                };
                base.power(random.pick(&LARGE_TERM_EXPONENTS), c)
            } else {
                random_term(random, below, c)?.power(random.pick(&TERM_EXPONENTS), c)
            }
        }
        5 => random_term(random, below, c)?.negate(c),
        6 => {
            let minuend = random_term(random, below, c)?;
            let subtrahend = random_term(random, below, c)?;
            minuend.subtract(&subtrahend, c)
        }
        7 => {
            let dividend = random_term(random, below, c)?;
            let divisor = random_term(random, below, c)?;
            dividend.divide(&divisor, c)
        }
        8 => witness(random, below, c),
        9 => {
            let count = 2 + random.below(2);
            let parts = random_terms(random, count, below, c)?;
            let sum = Term::sum(&parts, c)?;
            let scale = random_number(random, c)?;
            Term::product(&[scale, sum], c)
        }
        10 => content_sum(random, below, c),
        11 => {
            let term = random_term(random, below, c)?;
            let scale = random_number(random, c)?;
            let scaled = Term::product(&[scale, term.clone()], c)?;
            let negated = term.negate(c)?;
            Term::sum(&[term, scaled, negated], c)
        }
        12 => {
            let term = random_term(random, below, c)?;
            let inner = term.power(random.pick(&TERM_EXPONENTS), c)?;
            inner.power(random.pick(&TERM_EXPONENTS), c)
        }
        13 => {
            let parts = random_terms(random, 2, below, c)?;
            let sum = Term::sum(&parts, c)?;
            let two = number(2, c)?;
            let double = Term::product(&[two, sum.clone()], c)?;
            let negated = sum.negate(c)?;
            let other = random_term(random, below, c)?;
            match random.below(3) {
                0 => Term::sum(&[double, negated.clone(), negated, other], c),
                1 => Term::sum(&[double.clone(), negated.clone(), double, negated], c),
                _ => Term::sum(&[other, double, negated], c),
            }
        }
        _ => {
            let scale = random_number(random, c)?;
            let term = random_term(random, below, c)?;
            Term::product(&[scale, term], c)
        }
    }
}

fn random_terms(
    random: &mut SplitMix64,
    count: u64,
    depth: u32,
    c: &mut Context,
) -> Result<Vec<Term>, Error> {
    let mut terms = Vec::new();
    for _ in 0..count {
        terms.push(random_term(random, depth, c)?);
    }
    Ok(terms)
}

/// The witness shapes of the term core: $b^2 \cdot b^{-1}$, $b \cdot b^{-1}$,
/// $0 \cdot b^{-1}$, $(b^{-1})^0$, a sum whose monomials $b^{-1}$ cancel,
/// beside another term or a constant, a product with a one, and a product of
/// ones.
fn witness(random: &mut SplitMix64, depth: u32, c: &mut Context) -> Result<Term, Error> {
    let base = if random.chance(1, 2) {
        random_symbol(random, c)?
    } else {
        random_term(random, depth, c)?
    };
    let inverse = base.power(-1, c)?;
    match random.below(8) {
        0 => {
            let square = base.power(2, c)?;
            Term::product(&[square, inverse], c)
        }
        1 => Term::product(&[base, inverse], c),
        2 => {
            let zero = number(0, c)?;
            Term::product(&[zero, inverse], c)
        }
        3 => inverse.power(0, c),
        4 => {
            let other = random_term(random, depth, c)?;
            let negated = inverse.negate(c)?;
            Term::sum(&[other, inverse, negated], c)
        }
        5 => {
            let five = number(5, c)?;
            let negated = inverse.negate(c)?;
            Term::sum(&[five, inverse, negated], c)
        }
        6 => {
            let other = random_symbol(random, c)?;
            let one = inverse.power(0, c)?;
            Term::product(&[other, one], c)
        }
        _ => {
            let other = random_symbol(random, c)?;
            let product = Term::product(&[base, other], c)?;
            product.power(-1, c)?.power(0, c)
        }
    }
}

/// A sum whose content is not 1, $c a + c b$, as a factor of a product or the
/// base of a power, or a power of $1 - s$ for a symbol $s$.
fn content_sum(random: &mut SplitMix64, depth: u32, c: &mut Context) -> Result<Term, Error> {
    let scale = random_number(random, c)?;
    let first = random_symbol(random, c)?;
    let second = random_term(random, depth, c)?;
    let scaled_first = Term::product(&[scale.clone(), first], c)?;
    let scaled_second = Term::product(&[scale, second], c)?;
    let sum = Term::sum(&[scaled_first, scaled_second], c)?;
    match random.below(3) {
        0 => {
            let other = random_term(random, depth, c)?;
            Term::product(&[sum, other], c)
        }
        1 => sum.power(random.pick(&TERM_EXPONENTS), c),
        _ => {
            let one = number(1, c)?;
            let symbol = random_symbol(random, c)?;
            one.subtract(&symbol, c)?
                .power(random.pick(&[-2, -1, 2, 3]), c)
        }
    }
}

/// Whether `value` is 1 or $-1$.
fn is_unit(value: &Rational) -> bool {
    *value == Rational::from(1) || *value == Rational::from(-1)
}

fn is_wide(value: &Rational) -> bool {
    value.numerator().bits() > 64 || value.denominator().bits() > 64
}

/// Counts the forms of display text that `term` holds, walking it through
/// the accessors.
fn note_forms(term: &Term, tally: &mut Tally) {
    let mut stack = vec![term.clone()];
    while let Some(node) = stack.pop() {
        match node.kind() {
            TermKind::Number => {
                let value = node.as_number().unwrap();
                if value.is_negative() && !value.is_integer() {
                    tally.add("a negative fraction", 1);
                }
                if is_wide(value) {
                    tally.add("a number beyond 64 bits", 1);
                }
            }
            TermKind::Symbol => {
                if RESEMBLING.contains(&node.as_symbol().unwrap()) {
                    tally.add("a name that resembles a reserved one", 1);
                }
            }
            TermKind::Power => {
                let (base, exponent) = node.as_power().unwrap();
                if exponent < 0 {
                    tally.add("a negative exponent", 1);
                }
                if exponent == 0 {
                    tally.add("a one (b^(-1))^0", 1);
                }
                if exponent.unsigned_abs() >= 10 {
                    tally.add("an exponent of several digits", 1);
                }
                match base.kind() {
                    TermKind::Sum => tally.add("a power of a sum", 1),
                    TermKind::Power => tally.add("a power of a power", 1),
                    _ => {}
                }
            }
            TermKind::Product => {
                let (coefficient, factors) = node.as_product().unwrap();
                if coefficient.is_zero() {
                    tally.add("a product with the coefficient 0", 1);
                }
                if *coefficient == Rational::from(-1) {
                    tally.add("a product with the coefficient -1", 1);
                }
                if !coefficient.is_integer() {
                    tally.add("a product with a fractional coefficient", 1);
                }
                if is_wide(coefficient) {
                    tally.add("a number beyond 64 bits", 1);
                }
                if factors.iter().any(|factor| factor.kind() == TermKind::Sum) {
                    tally.add("a product with a sum among its factors", 1);
                }
                if factors.len() > 1 {
                    tally.add("a product of several factors", 1);
                }
            }
            TermKind::Sum => {
                let (constant, coefficients, cores) = node.as_sum().unwrap();
                if !constant.is_zero() {
                    tally.add("a sum with a constant", 1);
                }
                if constant.is_negative() && !constant.is_integer() {
                    tally.add("a sum with a negative fractional constant", 1);
                }
                if is_wide(constant) || coefficients.iter().any(is_wide) {
                    tally.add("a number beyond 64 bits", 1);
                }
                if coefficients.iter().any(Rational::is_zero) {
                    tally.add("a sum with a witness monomial", 1);
                }
                if coefficients.iter().any(Rational::is_negative) {
                    tally.add("a sum with a negative coefficient", 1);
                }
                if coefficients
                    .iter()
                    .any(|value| !value.is_zero() && !is_unit(value))
                {
                    tally.add("a sum with a coefficient other than 1 and -1", 1);
                }
                if cores.iter().any(|core| core.kind() == TermKind::Product) {
                    tally.add("a sum with a product as a core", 1);
                }
                if constant.is_zero() && coefficients.first().is_some_and(Rational::is_negative) {
                    tally.add("a sum whose text starts with a minus", 1);
                }
                if cores.len() > 1 {
                    tally.add("a sum of several monomials", 1);
                }
            }
            _ => {}
        }
        stack.extend(node.children().iter().cloned());
    }
}

// ---------------------------------------------------------------------------
// Numeric input against the evaluator

#[test]
fn numeric_input_has_the_value_of_an_independent_evaluator() {
    let property = "numeric_input_has_the_value_of_an_independent_evaluator";
    let tally = run(property, NUMERIC_SEED, EXPRESSIONS, check_numeric);
    assert!(
        tally.get("cases compared") >= 2_000,
        "{property}: fewer than 2,000 expressions compared"
    );
    tally.require(
        property,
        &[
            "numbers",
            "fractions",
            "DivisionByZero",
            "NonIntegerExponent",
            "ResourceLimit max_exponent",
        ],
    );
}

fn check_numeric(case: &mut Case, tally: &mut Tally) {
    let limits = generous();
    for _ in 0..ATTEMPTS {
        let mut source = String::new();
        write_expression(&mut case.random, NUMERIC_GRAMMAR, 3, &mut source);
        case.input(&source);
        let Reading::Tree(tree) = read_model(&source) else {
            panic!("the writer of expressions wrote input outside the grammar");
        };
        let expected = evaluate(&tree, &source, limits.max_exponent);
        match &expected {
            Expected::Unknown => {
                tally.add("expressions drawn again after an overflow of the model", 1);
                continue;
            }
            Expected::Number(value) => {
                tally.add("numbers", 1);
                if value.denominator != 1 {
                    tally.add("fractions", 1);
                }
            }
            Expected::Fault(fault, _) => tally.add(format!("{fault:?}"), 1),
            Expected::ExponentLimit(_) => tally.add("ResourceLimit max_exponent", 1),
        }
        let run = parse_checked(&source, &limits);
        assert_expected(&expected, &run.result);
        tally.add("cases compared", 1);
        return;
    }
    panic!("no expression in {ATTEMPTS} attempts");
}

// ---------------------------------------------------------------------------
// The model against the documents

/// The input of the case `id` of `vectors/r02.tsv`.
fn vector(id: &str) -> &'static str {
    VECTORS
        .lines()
        .find_map(|line| {
            let mut columns = line.split('\t');
            (columns.next() == Some(id)).then(|| columns.nth(2).unwrap())
        })
        .unwrap_or_else(|| panic!("no vector {id}"))
}

fn model_tree(source: &str) -> ModelTree {
    match read_model(source) {
        Reading::Tree(tree) => tree,
        _ => panic!("the model reads no expression in {source:?}"),
    }
}

// The model agrees with every example of `docs/semantics.md` and of the
// contract that it can decide without the term core, and with the depth
// cases of `vectors/r02.tsv`.
#[test]
fn the_model_reads_the_examples_of_the_documents() {
    for (source, numerator, denominator) in [
        ("(1+2)*3", 9, 1),
        ("2^3^2", 512, 1),
        ("(2^3)^2", 64, 1),
        ("-2^2", -4, 1),
        ("(-2)^2", 4, 1),
        ("-3^2*2", -18, 1),
        ("8/4/2", 1, 1),
        ("2/3*3", 2, 1),
        ("5-2-1", 2, 1),
        ("-2^2 + 2^3^2", 508, 1),
        ("2*-3+4", -2, 1),
        ("1--1", 2, 1),
        ("--2", 2, 1),
        ("2^-2", 1, 4),
        ("-2^-2", -1, 4),
        ("2^-1^2", 1, 2),
        ("1.5", 3, 2),
        ("0.1 + 0.2", 3, 10),
        ("001.2500", 5, 4),
        ("0^0", 1, 1),
        ("x^(1+1)", 0, 0),
        ("\t1 +\r\n2\x0c", 3, 1),
    ] {
        let tree = model_tree(source);
        match evaluate(&tree, source, 4096) {
            Expected::Number(value) => {
                assert_eq!(
                    (value.numerator, value.denominator),
                    (numerator, denominator),
                    "{source}"
                );
            }
            Expected::Unknown => assert!(tree.has_names(), "{source}"),
            other => panic!("{source}: {other:?}"),
        }
    }
    for source in [
        "",
        "   ",
        "+1",
        "1++2",
        ".5",
        "1.",
        "1e-3",
        "1e3",
        "2x",
        "2.5x",
        "0x10",
        "1_000",
        "1.2.3",
        ".",
        "()",
        "1+",
        "(1+2",
        "1+2)",
        "1 2",
        "x y",
        "x.5",
        "(1)(2)",
        "2(x + 1)",
        "1+\u{3bb}",
        "\u{3bb}",
        "x=1",
        "1/**2",
        "2^",
        "2^*3",
        "x,y",
        "1\u{d7}2",
        "1\u{b}+2",
        "2 x",
        "expand x",
        "1 2x",
    ] {
        assert!(matches!(read_model(source), Reading::Syntax), "{source:?}");
    }
    for source in [
        "pi(2)",
        "pi(x)",
        "pi (x)",
        "i(2)",
        "undefined(x)",
        "f(x)",
        "f (x)",
        "max(x, y)",
        "2*g(x)",
        "diff(x^2)",
        "f(",
        "pi$",
        "pi 1.",
        "sin()",
        "sin(x, y)",
        "rootn(x)",
        "rootn(x, 2, 3)",
        "piecewise(x > 0, 1)",
        "piecewise(x > 0, 1, 2, 3)",
        "derivative(x, x)",
        "derivative(x, x, 1, 2)",
        "substitute(x)",
        "substitute(x, x = 1, x = 2)",
        "sin(x,)",
    ] {
        assert!(matches!(read_model(source), Reading::Syntax), "{source:?}");
    }
    for source in [
        "derivative(x, pi, 1)",
        "derivative(x, i, 1)",
        "derivative(x, undefined, 1)",
        "substitute(x, pi = 1)",
        "substitute(x, i = 1)",
        "substitute(x, undefined = 1)",
    ] {
        assert!(
            matches!(read_model(source), Reading::Unsupported),
            "{source:?}"
        );
    }
    for (source, fault) in [
        ("1 pi", FaultKind::Syntax),
        ("1 f(x)", FaultKind::Syntax),
        ("x f(1)", FaultKind::Syntax),
        ("derivative(x, pi$)", FaultKind::Unsupported),
    ] {
        assert!(
            matches!(read_model(source), Reading::Ordered(found, _) if found == fault),
            "{source:?}"
        );
    }
    for source in [
        "pi",
        "i",
        "undefined",
        "2*pi",
        "x + i*y",
        "sin(1)",
        "cos(x)",
        "tan(x)",
        "asin(x)",
        "acos(x)",
        "atan(x)",
        "exp(x)",
        "log(x)",
        "sqrt(x)",
        "rootn(x, 3)",
        "abs(x)",
        "piecewise(x > 0, 1, 2)",
        "piecewise(true, 7, undefined)",
        "derivative(x^2, x, 1)",
        "substitute(x + y, x = 1, y = 2)",
        "Pi",
        "ii",
        "pi2",
        "_pi",
        "I",
        "undefined_",
        "diff",
        "expand + diff*eval",
    ] {
        assert!(matches!(read_model(source), Reading::Tree(_)), "{source:?}");
    }
    // `undefined` parses during reading and fails with `OutsideDomain` on build.
    let err = parse("undefined", &mut context(generous())).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
    assert_eq!(err.span(), Span::new(0, 9));
    for (source, fault, start, end) in [
        ("0*(1/0)", FaultKind::DivisionByZero, 3, 6),
        ("(1)/0", FaultKind::DivisionByZero, 0, 5),
        ("(1/0)^0", FaultKind::DivisionByZero, 1, 4),
        ("(1/0)^(1/0)", FaultKind::DivisionByZero, 1, 4),
        ("0^(-1)", FaultKind::DivisionByZero, 0, 6),
        ("0^-1", FaultKind::DivisionByZero, 0, 4),
        ("2*3/(1-1)*4", FaultKind::DivisionByZero, 0, 9),
        ("1/0 + 2^(1/2)", FaultKind::DivisionByZero, 0, 3),
        ("2 - 1/0*3", FaultKind::DivisionByZero, 4, 7),
        ("2^(1/2)", FaultKind::NonIntegerExponent, 2, 7),
        ("2^(1/2) + 1/0", FaultKind::NonIntegerExponent, 2, 7),
        ("2^0.5", FaultKind::NonIntegerExponent, 2, 5),
        ("2^(1/2)^1", FaultKind::NonIntegerExponent, 2, 9),
        ("2^(2/2)^(1/2)", FaultKind::NonIntegerExponent, 8, 13),
        ("2^-(1/2)", FaultKind::NonIntegerExponent, 2, 8),
    ] {
        let tree = model_tree(source);
        match evaluate(&tree, source, 4096) {
            Expected::Fault(found, span) => {
                assert_eq!((found, span), (fault, (start, end)), "{source}")
            }
            other => panic!("{source}: {other:?}"),
        }
    }
    let tree = model_tree("x^5000");
    assert!(matches!(
        evaluate(&model_tree("2^5000"), "2^5000", 4096),
        Expected::ExponentLimit((2, 6))
    ));
    assert!(matches!(evaluate(&tree, "x^5000", 4096), Expected::Unknown));
    for (source, depth, nodes) in [
        ("1", 1, 1),
        ("(1)", 2, 1),
        ("((x))", 3, 1),
        ("-1", 2, 2),
        ("-x", 2, 2),
        ("1+2+3", 2, 5),
        ("1+2+3+4", 2, 7),
        ("1+1+1+1", 2, 7),
        ("1*2+3", 2, 5),
        ("1+2*3", 3, 5),
        ("2^3^2", 3, 5),
        ("2^3^4", 3, 5),
        ("-2^2", 3, 4),
        ("2^-1", 3, 4),
        ("2^-3", 3, 4),
        ("((((1))))", 5, 1),
        ("2*(3+4)", 4, 5),
        ("1+(1+(1))", 5, 5),
        ("(1 + 2) * x", 3, 5),
        ("0*(1/0)", 4, 5),
        ("x/y + 1", 2, 5),
    ] {
        let tree = model_tree(source);
        assert_eq!(
            (tree.levels().0, tree.nodes.len()),
            (depth, nodes),
            "{source}"
        );
    }
    let nested = |levels: usize| format!("{}1{}", "(".repeat(levels), ")".repeat(levels));
    assert_eq!(model_tree(&nested(127)).levels().0, 128);
    assert_eq!(model_tree(&nested(127)).depth_failure(255, 128), None);
    let source = nested(128);
    assert_eq!(
        model_tree(&source).depth_failure(source.len(), 128),
        Some(((127, 128), 129))
    );
    assert_eq!(model_tree("1+-2").depth_failure(4, 2), Some(((2, 3), 3)));
    assert_eq!(model_tree("x^y^z").depth_failure(5, 2), Some(((3, 4), 3)));
    assert_eq!(model_tree("x").depth_failure(1, 0), Some(((0, 1), 1)));
    // The depth cases of the answer vectors: 63 right-nested sums reach the
    // depth 127, 64 fail at `max_depth` 32 at their 16th `(`, and 192 nested
    // parentheses fail at `max_depth` 128 at their 128th `(`.
    assert_eq!(model_tree(vector("right_nested_63")).levels().0, 127);
    let source = vector("right_depth_limit_1");
    assert_eq!(
        model_tree(source).depth_failure(source.len(), 32),
        Some(((47, 48), 33))
    );
    let source = vector("depth_limit_1");
    assert_eq!(
        model_tree(source).depth_failure(source.len(), 128),
        Some(((127, 128), 129))
    );
}

// ---------------------------------------------------------------------------
// All four entry points over the full single-grammar alphabet

const REGISTERED_UNARY: [&str; 10] = [
    "sin", "cos", "tan", "asin", "acos", "atan", "exp", "log", "sqrt", "abs",
];

const REGISTERED_ALL: [&str; 11] = [
    "sin", "cos", "tan", "asin", "acos", "atan", "exp", "log", "sqrt", "rootn", "abs",
];

const FORMAL_HEADS: [&str; 3] = ["piecewise", "derivative", "substitute"];

const CONDITION_HEADS: [&str; 16] = [
    "true",
    "false",
    "not",
    "and",
    "or",
    "defined",
    "is_complex",
    "is_real",
    "is_integer",
    "is_positive",
    "is_negative",
    "is_nonnegative",
    "is_nonpositive",
    "is_zero",
    "is_nonzero",
    "is_bogus",
];

const PROPERTY_NAMES: [&str; 9] = [
    "complex",
    "real",
    "integer",
    "positive",
    "negative",
    "nonnegative",
    "nonpositive",
    "zero",
    "nonzero",
];

const RELATIONS: [Relation; 6] = [
    Relation::Eq,
    Relation::Ne,
    Relation::Lt,
    Relation::Le,
    Relation::Gt,
    Relation::Ge,
];

const RELATION_TOKENS: [&str; 6] = ["==", "!=", "<", "<=", ">", ">="];

const EXTENDED_OP_PIECES: [&str; 22] = [
    "+", "-", "*", "/", "^", "(", ")", ",", "=", "==", "!=", "<", "<=", ">", ">=", "!", ":", "**",
    "--", "^-", "/-", "-(",
];

const EXTENDED_SYMBOLS: [&str; 18] = [
    "x",
    "y",
    "z",
    "n",
    "x_1",
    "_",
    "Pi",
    "I",
    "undefined_",
    "e",
    "true",
    "false",
    "not",
    "and",
    "or",
    "defined",
    "is_real",
    "sin",
];

#[derive(Clone, Copy)]
enum EntryPoint {
    Value,
    Condition,
    Binding,
    Scope,
}

impl EntryPoint {
    const ALL: [Self; 4] = [Self::Value, Self::Condition, Self::Binding, Self::Scope];

    const fn name(self) -> &'static str {
        match self {
            Self::Value => "parse",
            Self::Condition => "parse_condition",
            Self::Binding => "parse_binding",
            Self::Scope => "parse_scope",
        }
    }

    const fn is_scope(self) -> bool {
        matches!(self, Self::Scope)
    }
}

enum EntryOutput {
    Value(Term),
    Binding(String, Term),
    Scope(Assumptions),
}

struct EntryRun {
    result: Result<EntryOutput, Error>,
    work: u64,
}

fn entry_outcome(result: &Result<EntryOutput, Error>) -> String {
    match result {
        Ok(_) => String::from("ok"),
        Err(error) => match (error.kind(), error.exceeded()) {
            (ErrorKind::ResourceLimit, Some(exceeded)) => {
                format!("ResourceLimit {}", exceeded.id().name())
            }
            (ErrorKind::Fault(fault), _) => format!("{fault:?}"),
            (kind, _) => format!("{kind:?}"),
        },
    }
}

fn run_entry_checked(entry: EntryPoint, source: &str, limits: &Limits) -> EntryRun {
    let c = &mut context(*limits);
    let result = match entry {
        EntryPoint::Value => parse(source, c).map(EntryOutput::Value),
        EntryPoint::Condition => parse_condition(source, c).map(EntryOutput::Value),
        EntryPoint::Binding => parse_binding(source, c).map(|(k, v)| EntryOutput::Binding(k, v)),
        EntryPoint::Scope => parse_scope(source, c).map(EntryOutput::Scope),
    };
    let length = source.len() as u64;
    match &result {
        Err(error) => {
            check_error_for(source, limits, error, entry.is_scope());
            check_fault_error(source, error);
            if length > limits.max_input_bytes {
                assert!(
                    is_limit(error, LimitField::InputBytes),
                    "{}: input longer than max_input_bytes failed with {}",
                    entry.name(),
                    entry_outcome(&result)
                );
                assert_eq!(error.span(), Span::new(0, source.len()), "{error}");
                assert_eq!(
                    error.exceeded().unwrap().amount(),
                    LimitAmount::Required(length),
                    "{error}"
                );
            } else {
                assert!(
                    !is_limit(error, LimitField::InputBytes),
                    "{}: input within max_input_bytes failed with InputBytes: {error}",
                    entry.name()
                );
                if limits.max_depth == 0 {
                    assert!(
                        is_limit(error, LimitField::Depth)
                            && error.span() == Span::new(0, source.len())
                            && error.exceeded().unwrap().amount() == LimitAmount::Required(1),
                        "{}: under max_depth 0 gave {error}",
                        entry.name()
                    );
                }
            }
        }
        Ok(output) => {
            assert!(
                length <= limits.max_input_bytes,
                "{}: input longer than max_input_bytes succeeded",
                entry.name()
            );
            assert!(
                limits.max_depth >= 1,
                "{}: input succeeded under max_depth 0",
                entry.name()
            );
            if matches!(entry, EntryPoint::Condition)
                && let EntryOutput::Value(term) = output
            {
                assert_eq!(
                    term.kind(),
                    TermKind::Condition,
                    "parse_condition returned a non-condition term"
                );
            }
        }
    }
    EntryRun {
        result,
        work: c.work_used(),
    }
}

fn assert_entry_consistent(entry: EntryPoint, run: &EntryRun, reference: &EntryRun) {
    match (&run.result, &reference.result) {
        (Err(error), _) if error.kind() == ErrorKind::ResourceLimit => return,
        (Ok(EntryOutput::Value(a)), Ok(EntryOutput::Value(b))) => assert!(
            a.equals(b, &mut context(reading())).unwrap(),
            "{}: smaller limits returned a different term",
            entry.name()
        ),
        (Ok(EntryOutput::Binding(na, a)), Ok(EntryOutput::Binding(nb, b))) => {
            assert_eq!(
                na,
                nb,
                "{}: smaller limits changed binding name",
                entry.name()
            );
            assert!(
                a.equals(b, &mut context(reading())).unwrap(),
                "{}: smaller limits returned a different binding value",
                entry.name()
            );
        }
        (Ok(EntryOutput::Scope(a)), Ok(EntryOutput::Scope(b))) => assert_eq!(
            a,
            b,
            "{}: smaller limits returned a different scope",
            entry.name()
        ),
        (Err(error), Err(expected)) => assert!(
            error.kind() == expected.kind() && error.span() == expected.span(),
            "{}: smaller limits gave {} ({error}) where larger limits gave {} ({expected})",
            entry.name(),
            entry_outcome(&run.result),
            entry_outcome(&reference.result)
        ),
        _ => panic!(
            "{}: smaller limits gave {} where larger limits gave {}",
            entry.name(),
            entry_outcome(&run.result),
            entry_outcome(&reference.result)
        ),
    }
    assert_eq!(
        run.work,
        reference.work,
        "{}: identical outcome under smaller limits charged different work ({} vs {})",
        entry.name(),
        run.work,
        reference.work
    );
}

fn write_extended_char(random: &mut SplitMix64, text: &mut String) {
    const LETTERS: &[u8] = b"abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ_";
    match random.below(28) {
        0..=4 => text.push_str(random.pick(&DIGITS)),
        5..=8 => text.push(char::from(random.pick(LETTERS))),
        9..=15 => text.push_str(random.pick(&EXTENDED_OP_PIECES)),
        16 | 17 => text.push(' '),
        18 => text.push_str(random.pick(&SPACES)),
        19 | 20 => text.push_str(random.pick(&STRAY_ASCII)),
        21 | 22 => text.push_str(random.pick(&NON_ASCII)),
        23 => text.push_str(random.pick(&RESERVED)),
        24 => text.push_str(random.pick(&REGISTERED_ALL)),
        25 => text.push_str(random.pick(&FORMAL_HEADS)),
        26 => text.push_str(random.pick(&CONDITION_HEADS)),
        _ => text.push_str(random.pick(&PROPERTY_NAMES)),
    }
}

fn write_extended_token_soup(random: &mut SplitMix64, text: &mut String) {
    let count = random.below(50);
    for _ in 0..count {
        match random.below(12) {
            0 | 1 => text.push_str(random.pick(&EXTENDED_SYMBOLS)),
            2 => text.push_str(random.pick(&RESERVED)),
            3 => text.push_str(random.pick(&REGISTERED_ALL)),
            4 => text.push_str(random.pick(&FORMAL_HEADS)),
            5 => text.push_str(random.pick(&CONDITION_HEADS)),
            6 => text.push_str(random.pick(&PROPERTY_NAMES)),
            7 | 8 => text.push_str(random.pick(&NUMBER_PIECES)),
            9 | 10 => text.push_str(random.pick(&EXTENDED_OP_PIECES)),
            _ => {
                if random.chance(1, 2) {
                    text.push_str(random.pick(&STRAY_ASCII));
                } else {
                    text.push_str(random.pick(&NON_ASCII));
                }
            }
        }
        if random.chance(2, 3) {
            write_space(random, text);
        }
    }
}

fn write_extended_value(random: &mut SplitMix64, depth: u32, text: &mut String) {
    if depth == 0 {
        match random.below(5) {
            0 => write_literal(random, text),
            1 => text.push_str(random.pick(&RESERVED)),
            _ => text.push_str(random.pick(&EXTENDED_SYMBOLS)),
        }
        return;
    }
    match random.below(10) {
        0 => write_expression(random, FULL_GRAMMAR, depth - 1, text),
        1 => {
            text.push_str(random.pick(&REGISTERED_UNARY));
            text.push('(');
            write_space(random, text);
            write_extended_value(random, depth - 1, text);
            write_space(random, text);
            text.push(')');
        }
        2 => {
            text.push_str("rootn(");
            write_extended_value(random, depth - 1, text);
            text.push_str(", ");
            if random.chance(1, 2) {
                text.push_str(random.pick(&["0", "1", "2", "3", "4", "-1", "n"]));
            } else {
                write_extended_value(random, depth - 1, text);
            }
            text.push(')');
        }
        3 => {
            text.push_str("piecewise(");
            write_extended_condition(random, depth - 1, text);
            text.push_str(", ");
            write_extended_value(random, depth - 1, text);
            text.push_str(", ");
            write_extended_value(random, depth - 1, text);
            text.push(')');
        }
        4 => {
            text.push_str("derivative(");
            write_extended_value(random, depth - 1, text);
            text.push_str(", ");
            if random.chance(1, 5) {
                text.push_str(random.pick(&RESERVED));
            } else {
                text.push_str(random.pick(&EXTENDED_SYMBOLS));
            }
            text.push_str(", ");
            text.push_str(random.pick(&["0", "1", "2", "-1", "1/2", "x"]));
            text.push(')');
        }
        5 => {
            text.push_str("substitute(");
            write_extended_value(random, depth - 1, text);
            let bindings = 1 + random.below(3);
            for _ in 0..bindings {
                text.push_str(", ");
                if random.chance(1, 5) {
                    text.push_str(random.pick(&RESERVED));
                } else {
                    text.push_str(random.pick(&EXTENDED_SYMBOLS));
                }
                text.push_str(" = ");
                write_extended_value(random, depth - 1, text);
            }
            text.push(')');
        }
        6 => {
            write_extended_value(random, depth - 1, text);
            write_space(random, text);
            text.push_str(random.pick(&["+", "-", "*", "/"]));
            write_space(random, text);
            write_extended_value(random, depth - 1, text);
        }
        7 => {
            text.push('-');
            write_extended_value(random, depth - 1, text);
        }
        8 => {
            text.push('(');
            write_extended_value(random, depth - 1, text);
            text.push(')');
        }
        _ => text.push_str(random.pick(&RESERVED)),
    }
}

fn write_extended_condition(random: &mut SplitMix64, depth: u32, text: &mut String) {
    if depth == 0 {
        match random.below(4) {
            0 => text.push_str("true"),
            1 => text.push_str("false"),
            2 => {
                text.push_str(random.pick(&["x", "y", "(true)", "(false)", "sin(x)", "not"]));
                write_space(random, text);
                text.push_str(random.pick(&RELATION_TOKENS));
                write_space(random, text);
                text.push_str(random.pick(&["0", "1", "x", "pi", "true"]));
            }
            _ => {
                text.push_str("is_");
                text.push_str(random.pick(&PROPERTY_NAMES));
                text.push('(');
                text.push_str(random.pick(&["x", "y", "pi", "true"]));
                text.push(')');
            }
        }
        return;
    }
    match random.below(8) {
        0 => text.push_str(random.pick(&["true", "false"])),
        1 | 2 => {
            write_extended_value(random, depth - 1, text);
            write_space(random, text);
            text.push_str(random.pick(&RELATION_TOKENS));
            write_space(random, text);
            write_extended_value(random, depth - 1, text);
        }
        3 => {
            text.push_str("is_");
            if random.chance(1, 8) {
                text.push_str(random.pick(&["bogus", "", "Real"]));
            } else {
                text.push_str(random.pick(&PROPERTY_NAMES));
            }
            text.push('(');
            write_extended_value(random, depth - 1, text);
            text.push(')');
        }
        4 => {
            text.push_str("defined(");
            write_extended_value(random, depth - 1, text);
            text.push(')');
        }
        5 => {
            text.push_str("not(");
            write_extended_condition(random, depth - 1, text);
            text.push(')');
        }
        6 => {
            text.push_str("and(");
            let count = 2 + random.below(3);
            for i in 0..count {
                if i > 0 {
                    text.push_str(", ");
                }
                write_extended_condition(random, depth - 1, text);
            }
            text.push(')');
        }
        _ => {
            text.push_str("or(");
            let count = 2 + random.below(3);
            for i in 0..count {
                if i > 0 {
                    text.push_str(", ");
                }
                write_extended_condition(random, depth - 1, text);
            }
            text.push(')');
        }
    }
}

fn write_extended_binding(random: &mut SplitMix64, depth: u32, text: &mut String) {
    if random.chance(1, 5) {
        text.push_str(random.pick(&RESERVED));
    } else {
        text.push_str(random.pick(&EXTENDED_SYMBOLS));
    }
    write_space(random, text);
    text.push_str(random.pick(&["=", "=", "=", "=", "==", ":"]));
    write_space(random, text);
    write_extended_value(random, depth, text);
}

fn write_extended_scope(random: &mut SplitMix64, text: &mut String) {
    let count = 1 + random.below(6);
    for i in 0..count {
        if i > 0 {
            write_space(random, text);
            text.push(',');
            write_space(random, text);
        }
        if random.chance(1, 7) {
            text.push_str(random.pick(&RESERVED));
        } else {
            text.push_str(random.pick(&["x", "y", "z", "true", "n", "Pi"]));
        }
        write_space(random, text);
        text.push(':');
        write_space(random, text);
        write_scope_conjunction(random, text);
    }
}

/// Writes the properties of a fact: mostly one to three of them, each now and
/// then negated, joined by `&`, with whitespace between the tokens; sometimes
/// with a `&` at the start or the end, `&&`, two negations, or a `!` before a
/// `=`, with and without whitespace between the two.
fn write_scope_conjunction(random: &mut SplitMix64, text: &mut String) {
    if random.chance(1, 32) {
        text.push('&');
        write_space(random, text);
    }
    let count = if random.chance(1, 2) {
        1
    } else {
        1 + random.below(3)
    };
    for i in 0..count {
        if i > 0 {
            write_space(random, text);
            text.push_str(if random.chance(1, 16) { "&&" } else { "&" });
            write_space(random, text);
        }
        if random.chance(1, 3) {
            text.push_str(if random.chance(1, 8) {
                random.pick(&["!!", "! !", "!=", "! ="])
            } else {
                "!"
            });
            write_space(random, text);
        }
        if random.chance(1, 12) {
            text.push_str(random.pick(&["Positive", "unknown", "real_"]));
        } else {
            text.push_str(random.pick(&PROPERTY_NAMES));
        }
    }
    if random.chance(1, 32) {
        write_space(random, text);
        text.push('&');
    }
}

fn write_all_entries_input(
    entry: EntryPoint,
    random: &mut SplitMix64,
    text: &mut String,
    tally: &mut Tally,
) {
    match random.below(10) {
        0 | 1 => {
            tally.add("char soups", 1);
            for _ in 0..soup_length(random) {
                write_extended_char(random, text);
            }
        }
        2 | 3 => {
            tally.add("token soups", 1);
            write_extended_token_soup(random, text);
        }
        4..=7 => {
            tally.add("structured inputs", 1);
            let depth = 1 + random.below(3) as u32;
            match entry {
                EntryPoint::Value => write_extended_value(random, depth, text),
                EntryPoint::Condition => write_extended_condition(random, depth, text),
                EntryPoint::Binding => write_extended_binding(random, depth, text),
                EntryPoint::Scope => write_extended_scope(random, text),
            }
            if random.chance(2, 5) {
                mutate(random, text, write_extended_char);
            }
        }
        _ => {
            tally.add("edge and deep inputs", 1);
            let depth = 1 + random.below(200) as usize;
            match entry {
                EntryPoint::Value => match random.below(4) {
                    0 => {
                        text.push_str(&"sin(".repeat(depth));
                        text.push('x');
                        text.push_str(&")".repeat(depth));
                    }
                    1 => text.push_str(random.pick(&EDGE_INPUTS)),
                    2 => text.push_str(random.pick(&[
                        "piecewise(true, 7, undefined)",
                        "piecewise(x > 0, 1, (undefined))",
                        "substitute(1/0, x = 1, x = 2)",
                        "rootn(x, 0) + foo(y)",
                        "sin(x,)",
                        "pi(2)",
                        "x: real",
                        "!x",
                    ])),
                    _ => write_deep_full(random, text),
                },
                EntryPoint::Condition => match random.below(3) {
                    0 => {
                        text.push_str(&"not(".repeat(depth));
                        text.push_str("true");
                        text.push_str(&")".repeat(depth));
                    }
                    1 => {
                        text.push_str("and(");
                        for i in 0..depth.max(2) {
                            if i > 0 {
                                text.push_str(", ");
                            }
                            text.push_str("true");
                        }
                        text.push(')');
                    }
                    _ => text.push_str(random.pick(&[
                        "true == x",
                        "(true) == x",
                        "(true + x) == y",
                        "0 < x < 1",
                        "(x > 0)",
                        "is_bogus(x)",
                        "is_(x)",
                        "not(x)",
                        "defined(x > 0)",
                        "x: real",
                    ])),
                },
                EntryPoint::Binding => {
                    if random.chance(1, 2) {
                        text.push_str("x = ");
                        text.push_str(&"(".repeat(depth));
                        text.push_str("pi");
                        text.push_str(&")".repeat(depth));
                    } else {
                        text.push_str(random.pick(&[
                            "pi = 1",
                            "i = 1",
                            "undefined = 1",
                            "true = 1",
                            "x == 1",
                            "x: 1",
                            "x = 1/0",
                            "x =",
                        ]));
                    }
                }
                EntryPoint::Scope => match random.below(4) {
                    0 => {
                        for i in 0..depth.min(80) {
                            if i > 0 {
                                text.push_str(", ");
                            }
                            text.push_str(&format!("x_{i}: real"));
                        }
                    }
                    1 => {
                        text.push_str("x: real");
                        text.push_str(&"&!zero".repeat(depth));
                    }
                    _ => {
                        text.push_str(random.pick(&[
                            "",
                            "x",
                            "x:",
                            "x: positive,",
                            "x: positive, x: negative",
                            "x: positive, x: integer",
                            "pi: real",
                            "i: real",
                            "undefined: real",
                            "x: Positive",
                            "x: positive, x: negative, bad!",
                            "x: !real",
                            "x: positive&!integer, y: ! real",
                            "x: real&!real",
                            "x: real&!real, bad!",
                            "x: !!real",
                            "x: ! !real",
                            "x: !",
                            "x: !=real",
                            "x: ! =real",
                            "x: &real",
                            "x: real&",
                            "x: real&&zero",
                        ]));
                    }
                },
            }
            if random.chance(1, 4) {
                mutate(random, text, write_extended_char);
            }
        }
    }
}

#[test]
fn seeded_10000_random_syntax_inputs_never_panic() {
    let property = "seeded_10000_random_syntax_inputs_never_panic";
    let tally = run(property, ALL_ENTRIES_SEED, INPUTS, check_all_entries);
    tally.require(
        property,
        &[
            "inputs with characters outside ASCII",
            "parse: ok",
            "parse: Syntax",
            "parse: Unsupported",
            "parse: OutsideDomain",
            "parse: DivisionByZero",
            "parse_condition: ok",
            "parse_condition: Syntax",
            "parse_binding: ok",
            "parse_binding: Syntax",
            "parse_binding: Unsupported",
            "parse_scope: ok",
            "parse_scope: Syntax",
            "parse_scope: Unsupported",
            "parse_scope: ContradictoryAssumptions",
            "scopes with `&`",
            "scopes with `!`",
            "contradictions with `&` or `!`",
            "scopes that fail after `:` at `&`",
            "scopes that fail after `&` at `&`",
            "scopes that fail after `!` at `!`",
            "scopes that fail after `!` at `=`",
            "scopes that fail after `:` at `!=`",
            "scopes that fail after `&` at the end",
            "scopes that fail after `!` at the end",
            "small limit: ResourceLimit max_input_bytes",
            "small limit: ResourceLimit max_depth",
            "small limit: ResourceLimit max_nodes",
            "small limit: ResourceLimit max_work",
        ],
    );
}

/// Counts the scopes and contradictions with `&` and `!`, and the pairs of
/// tokens of the grammar of scopes at the second of which an input fails.
fn note_scope(source: &str, reading: &ScopeReading, tally: &mut Tally) {
    let (conjunction, negation) = (source.contains('&'), source.contains('!'));
    match reading.result {
        Ok(_) => {
            tally.add("scopes with `&`", u64::from(conjunction));
            tally.add("scopes with `!`", u64::from(negation));
        }
        Err((FaultKind::ContradictoryAssumptions, _)) => tally.add(
            "contradictions with `&` or `!`",
            u64::from(conjunction || negation),
        ),
        Err((_, (start, end))) => {
            let before = source[..start].trim_end_matches(is_space_char);
            let Some(before) = [":", "&", "!"].iter().find(|text| before.ends_with(**text)) else {
                return;
            };
            let at = match &source[start..end] {
                "" => "the end",
                "&" => "`&`",
                "!" => "`!`",
                "=" => "`=`",
                "!=" => "`!=`",
                _ => return,
            };
            tally.add(format!("scopes that fail after `{before}` at {at}"), 1);
        }
    }
}

fn check_all_entries(case: &mut Case, tally: &mut Tally) {
    let entry = EntryPoint::ALL[(case.index as usize) % EntryPoint::ALL.len()];
    let mut source = String::new();
    write_all_entries_input(entry, &mut case.random, &mut source, tally);
    case.input(&source);
    case.note(format!("entry point: {}", entry.name()));
    note_input(&source, tally);

    let wide = generous();
    let reference = run_entry_checked(entry, &source, &wide);
    tally.add(
        format!("{}: {}", entry.name(), entry_outcome(&reference.result)),
        1,
    );
    if entry.is_scope() {
        let reading = read_scope_model(&source);
        note_scope(&source, &reading, tally);
        let result = match &reference.result {
            Ok(EntryOutput::Scope(scope)) => Ok(scope),
            Ok(_) => panic!("parse_scope gives no scope"),
            Err(error) => Err(error),
        };
        assert_scope_as_modelled(&source, &reading, result, reference.work);
    }

    let default = run_entry_checked(entry, &source, &Limits::new());
    assert_entry_consistent(entry, &default, &reference);

    let (field, limits) = small_limits(&mut case.random, source.len(), &FULL_SMALL);
    case.note(format!(
        "small limit: {} = {}",
        field.name(),
        limits.get(field)
    ));
    let small = run_entry_checked(entry, &source, &limits);
    tally.add(format!("small limit: {}", entry_outcome(&small.result)), 1);
    assert_entry_consistent(entry, &small, &reference);
}

// ---------------------------------------------------------------------------
// Extended display round trips: values, conditions, bindings and scopes

fn assert_condition_reads_back(term: &Term) -> String {
    let c = &mut context(reading());
    let text = term.display(c).unwrap();
    let read = parse_condition(&text, c).unwrap_or_else(|error| {
        panic!(
            "condition display text {text:?} did not parse back: {} ({error})",
            outcome(&Err(error.clone()))
        )
    });
    assert!(
        read.equals(term, c).unwrap(),
        "condition display text {text:?} parsed back as {:?}",
        read.display(c).unwrap()
    );
    assert_eq!(read.display(c).unwrap(), text);
    text
}

fn random_extended_value(
    random: &mut SplitMix64,
    depth: u32,
    c: &mut Context,
) -> Result<Term, Error> {
    if depth == 0 || random.chance(1, 5) {
        return match random.below(8) {
            0 => Term::constant("pi", c),
            1 => Term::constant("i", c),
            2 | 3 => random_number(random, c),
            _ => Term::symbol(random.pick(&EXTENDED_SYMBOLS), c),
        };
    }
    let below = depth - 1;
    match random.below(14) {
        0 => Term::constant("pi", c),
        1 => Term::constant("i", c),
        2..=4 => {
            let func = random.pick(&REGISTERED_UNARY);
            let arg = if random.chance(2, 3) {
                random_extended_value(random, below, c)?
            } else {
                Term::symbol(random.pick(&["x", "y", "z"]), c)?
            };
            Term::call(func, &[arg], c)
        }
        5 => {
            let radicand = random_extended_value(random, below, c)?;
            let degree = match random.below(4) {
                0 => number(2, c)?,
                1 => number(3, c)?,
                2 => number(4 + random.below(4) as i64, c)?,
                _ => Term::symbol(random.pick(&["n", "y"]), c)?,
            };
            Term::call("rootn", &[radicand, degree], c)
        }
        6 => {
            let cond = random_extended_condition(random, below, c)?;
            let then_branch = random_extended_value(random, below, c)?;
            let else_branch = random_extended_value(random, below, c)?;
            Term::piecewise(&cond, &then_branch, &else_branch, c)
        }
        7 => {
            let expr = random_extended_value(random, below, c)?;
            let var = random.pick(&["x", "y", "z", "true"]);
            let order = number(random.below(4) as i64, c)?;
            Term::derivative(&expr, var, &order, c)
        }
        8 => {
            let target = random_extended_value(random, below, c)?;
            let vars = ["x", "y", "z"];
            let count = 1 + random.index(vars.len());
            let mut bindings = Vec::with_capacity(count);
            for var in &vars[..count] {
                bindings.push((*var, random_extended_value(random, below, c)?));
            }
            Term::substitute(&target, &bindings, c)
        }
        9 => {
            let a = random_extended_value(random, below, c)?;
            let b = random_extended_value(random, below, c)?;
            Term::sum(&[a, b], c)
        }
        10 => {
            let a = random_extended_value(random, below, c)?;
            let b = random_extended_value(random, below, c)?;
            Term::product(&[a, b], c)
        }
        11 => random_extended_value(random, below, c)?.power(random.pick(&TERM_EXPONENTS), c),
        12 => random_extended_value(random, below, c)?.negate(c),
        _ => {
            let a = random_extended_value(random, below, c)?;
            let b = random_extended_value(random, below, c)?;
            if random.chance(1, 2) {
                a.subtract(&b, c)
            } else {
                a.divide(&b, c)
            }
        }
    }
}

fn random_truth_lhs(random: &mut SplitMix64, c: &mut Context) -> Result<Term, Error> {
    let x = Term::symbol("x", c)?;
    let truth_sym = Term::symbol(if random.chance(1, 2) { "true" } else { "false" }, c)?;
    match random.below(4) {
        0 => Ok(truth_sym),
        1 => Term::sum(&[truth_sym, x], c),
        2 => Term::product(&[truth_sym, x], c),
        _ => truth_sym.power(2, c),
    }
}

fn random_extended_condition(
    random: &mut SplitMix64,
    depth: u32,
    c: &mut Context,
) -> Result<Term, Error> {
    if depth == 0 {
        return match random.below(5) {
            0 => Term::truth(random.chance(1, 2), c),
            1 => {
                let rel = random.pick(&RELATIONS);
                let lhs = if random.chance(1, 2) {
                    random_truth_lhs(random, c)?
                } else {
                    random_extended_value(random, 1, c)?
                };
                let rhs = random_extended_value(random, 1, c)?;
                Term::comparison(rel, &lhs, &rhs, c)
            }
            2 => {
                let prop = random.pick(&PROPERTY_NAMES);
                let operand = random_extended_value(random, 1, c)?;
                Term::property(prop, &operand, c)
            }
            3 => {
                let operand = random_extended_value(random, 1, c)?;
                Term::defined(&operand, c)
            }
            _ => {
                let rel = random.pick(&RELATIONS);
                let lhs = random_truth_lhs(random, c)?;
                let rhs = Term::symbol("y", c)?;
                Term::comparison(rel, &lhs, &rhs, c)
            }
        };
    }
    let below = depth - 1;
    match random.below(7) {
        0 => Term::truth(random.chance(1, 2), c),
        1 | 2 => {
            let rel = random.pick(&RELATIONS);
            let lhs = if random.chance(1, 3) {
                random_truth_lhs(random, c)?
            } else {
                random_extended_value(random, below, c)?
            };
            let rhs = random_extended_value(random, below, c)?;
            Term::comparison(rel, &lhs, &rhs, c)
        }
        3 => {
            let prop = random.pick(&PROPERTY_NAMES);
            let operand = random_extended_value(random, below, c)?;
            Term::property(prop, &operand, c)
        }
        4 => {
            let operand = random_extended_value(random, below, c)?;
            Term::defined(&operand, c)
        }
        5 => {
            let inner = random_extended_condition(random, below, c)?;
            Term::not(&inner, c)
        }
        _ => {
            let count = 2 + random.below(3);
            let mut parts = Vec::with_capacity(count as usize);
            for _ in 0..count {
                parts.push(random_extended_condition(random, below, c)?);
            }
            if random.chance(1, 2) {
                Term::and(&parts, c)
            } else {
                Term::or(&parts, c)
            }
        }
    }
}

fn note_extended_forms(term: &Term, display_text: &str, tally: &mut Tally) {
    if display_text.contains("(true)") {
        tally.add("lhs (true)", 1);
    }
    if display_text.contains("(true + ") {
        tally.add("lhs (true + ...)", 1);
    }
    if display_text.contains("(false)") {
        tally.add("lhs (false)", 1);
    }
    if display_text.contains("(false*") {
        tally.add("lhs (false*...)", 1);
    }
    let mut stack = vec![term.clone()];
    while let Some(node) = stack.pop() {
        match node.kind() {
            TermKind::Constant => {
                tally.add(format!("const {}", node.as_constant().unwrap()), 1);
            }
            TermKind::Call => {
                tally.add(format!("call {}", node.as_call().unwrap()), 1);
            }
            TermKind::Condition => match node.as_condition().unwrap().0 {
                kalyx::term::CondShape::Truth(v) => tally.add(format!("truth {v}"), 1),
                kalyx::term::CondShape::Comparison(rel) => {
                    tally.add(format!("rel {}", rel.symbol()), 1);
                }
                kalyx::term::CondShape::Predicate(prop) => {
                    tally.add(format!("pred is_{prop}"), 1);
                }
                kalyx::term::CondShape::Defined => tally.add("pred defined", 1),
                kalyx::term::CondShape::Not => tally.add("conn not", 1),
                kalyx::term::CondShape::And => tally.add("conn and", 1),
                kalyx::term::CondShape::Or => tally.add("conn or", 1),
                _ => {}
            },
            _ => {}
        }
        stack.extend(node.children().iter().cloned());
    }
}

fn check_binding_and_scope_round_trip(random: &mut SplitMix64, value: &Term, tally: &mut Tally) {
    let c = &mut context(reading());
    let name = random.pick(&EXTENDED_SYMBOLS);
    let value_text = value.display(c).unwrap();
    let binding_source = format!("{name} = {value_text}");
    let (parsed_name, parsed_value) = parse_binding(&binding_source, c).unwrap_or_else(|error| {
        panic!("binding {binding_source:?} failed to parse back: {error}");
    });
    assert_eq!(parsed_name, name);
    assert!(parsed_value.equals(value, c).unwrap());
    assert_eq!(parsed_value.display(c).unwrap(), value_text);
    tally.add("binding round trips", 1);

    let mut scope = Assumptions::new();
    let mut source = String::new();
    let mut last = "";
    let names = ["x", "y", "z", "true", "n"];
    let count = 1 + random.below(6);
    for _ in 0..count {
        let sym = random.pick(&names);
        let prop = random.pick(&Property::ALL);
        let holds = random.chance(1, 2);
        let Ok(next) = scope.with(sym, prop, holds, c) else {
            continue;
        };
        scope = next;
        if sym == last {
            write_space(random, &mut source);
            source.push('&');
        } else {
            if !source.is_empty() {
                source.push(',');
            }
            write_space(random, &mut source);
            source.push_str(sym);
            source.push(':');
        }
        last = sym;
        write_space(random, &mut source);
        if !holds {
            source.push('!');
            write_space(random, &mut source);
        }
        source.push_str(&prop.to_string());
    }
    if !source.is_empty() {
        let parsed_scope = parse_scope(&source, c).unwrap_or_else(|error| {
            panic!("scope {source:?} failed to parse back: {error}");
        });
        assert_eq!(parsed_scope, scope, "{source:?}");
        let masks = read_scope_model(&source).result.unwrap();
        assert_scope_reads_back(&source, &scope, &masks);
        tally.add("scope round trips", 1);
        for sign in ['&', '!'] {
            if source.contains(sign) {
                tally.add(format!("scope round trips with `{sign}`"), 1);
            }
        }
    }
}

#[test]
fn seeded_1000_displayed_terms_and_conditions_parse_back_equal() {
    let property = "seeded_1000_displayed_terms_and_conditions_parse_back_equal";
    let tally = run(
        property,
        EXTENDED_ROUND_TRIP_SEED,
        ROUND_TRIPS,
        check_extended_round_trip,
    );
    tally.require(
        property,
        &[
            "const pi",
            "const i",
            "call sin",
            "call cos",
            "call tan",
            "call asin",
            "call acos",
            "call atan",
            "call exp",
            "call log",
            "call sqrt",
            "call rootn",
            "call abs",
            "call piecewise",
            "call derivative",
            "call substitute",
            "truth true",
            "truth false",
            "rel ==",
            "rel !=",
            "rel <",
            "rel <=",
            "rel >",
            "rel >=",
            "lhs (true)",
            "lhs (true + ...)",
            "lhs (false)",
            "lhs (false*...)",
            "pred is_complex",
            "pred is_real",
            "pred is_integer",
            "pred is_positive",
            "pred is_negative",
            "pred is_nonnegative",
            "pred is_nonpositive",
            "pred is_zero",
            "pred is_nonzero",
            "pred defined",
            "conn not",
            "conn and",
            "conn or",
            "binding round trips",
            "scope round trips",
            "scope round trips with `&`",
            "scope round trips with `!`",
        ],
    );
}

fn check_extended_round_trip(case: &mut Case, tally: &mut Tally) {
    let c = &mut context(generous());
    let is_condition = case.index % 2 == 1;
    for _ in 0..ATTEMPTS {
        let built = if is_condition {
            random_extended_condition(&mut case.random, 3, c)
        } else {
            random_extended_value(&mut case.random, 3, c)
        };
        match built {
            Ok(term) => {
                let text = term.display(c).unwrap();
                case.input(&text);
                if text.len() > 4_000 {
                    tally.add("skipped text beyond 4000 bytes", 1);
                    continue;
                }
                let round_tripped = if is_condition {
                    assert_condition_reads_back(&term)
                } else {
                    let display = assert_reads_back(&term);
                    if case.index.is_multiple_of(4) {
                        check_binding_and_scope_round_trip(&mut case.random, &term, tally);
                    }
                    display
                };
                note_extended_forms(&term, &round_tripped, tally);
                return;
            }
            Err(error) => tally.add(format!("redrawn after {}", outcome(&Err(error))), 1),
        }
    }
    panic!("no extended term in {ATTEMPTS} attempts");
}

#[test]
fn seeded_1000_real_algebraic_and_term_constants_display_parse_roundtrip() {
    use kalyx::coefficient::Rationals;
    use kalyx::polynomial::PolynomialRing;
    use kalyx::real_roots::{RealAlgebraic, evaluate_algebraic_term};

    let property = "seeded_1000_real_algebraic_and_term_constants_display_parse_roundtrip";
    let mut setup_ctx = context(generous());
    let ring = PolynomialRing::new(Rationals, "x", &mut setup_ctx).unwrap();

    // Pool of RealAlgebraic values covering rationals (deg 1), quadratics (deg 2),
    // binomials (deg >= 3), and non-binomial degree >= 3 constants (including
    // fractional monic minimal-polynomial coefficients).
    let specs: [(&str, u64); 20] = [
        ("x", 0),
        ("3*x - 7", 0),
        ("5*x + 2", 0),
        ("x^2 - 2", 0),
        ("x^2 - 2", 1),
        ("x^2 - 2*x - 1", 0),
        ("x^2 - 2*x - 1", 1),
        ("x^2 - x - 1", 1),
        ("x^3 - 2", 0),
        ("x^3 + 2", 0),
        ("x^4 - 2", 0),
        ("x^4 - 2", 1),
        ("x^3 - 3*x + 1", 0),
        ("x^3 - 3*x + 1", 1),
        ("x^3 - 3*x + 1", 2),
        ("x^3 + x - 1", 0),
        ("2*x^3 - 3*x - 1", 0),
        ("2*x^3 + 2*x - 1", 0),
        ("x^4 - 10*x^2 + 1", 3),
        ("x^5 - x - 1", 0),
    ];
    let mut alg_pool: Vec<(RealAlgebraic, Term)> = Vec::with_capacity(specs.len());
    let mut const_pool: Vec<Term> = Vec::new();
    for (poly_src, idx) in specs {
        let poly_term = parse(poly_src, &mut setup_ctx).unwrap();
        let poly = ring.expand(&poly_term, &mut setup_ctx).unwrap();
        let alg = RealAlgebraic::from_root(&poly, idx, &mut setup_ctx).unwrap();
        let term = Term::from_real_algebraic(&alg, &mut setup_ctx).unwrap();
        if term.kind() == TermKind::Constant && term.as_real_algebraic().is_some() {
            const_pool.push(term.clone());
        }
        alg_pool.push((alg, term));
    }
    assert!(const_pool.len() >= 6);

    let mut seeds = SplitMix64(ALGEBRAIC_ROUND_TRIP_SEED);
    let mut tally = Tally::default();
    let relations = [
        Relation::Eq,
        Relation::Ne,
        Relation::Lt,
        Relation::Le,
        Relation::Gt,
        Relation::Ge,
    ];

    for index in 0..ROUND_TRIPS {
        let mut rng = SplitMix64(seeds.next());
        let mut c = context(generous());
        match index % 3 {
            0 => {
                // Direct RealAlgebraic display -> parse -> embed/evaluate round-trip.
                let (alg, embedded) = &alg_pool[rng.below(alg_pool.len() as u64) as usize];
                let text = alg.format_display(&mut c).unwrap();
                let parsed = parse(&text, &mut c).unwrap_or_else(|e| {
                    panic!("{property} case {index}: parse({text:?}) failed: {e}");
                });
                assert!(
                    parsed.equals(embedded, &mut c).unwrap(),
                    "{property} case {index}: {text:?} parsed differently from embedded term"
                );
                let re_eval = evaluate_algebraic_term(&parsed, &mut c).unwrap();
                assert!(
                    re_eval.equals(alg, &mut c).unwrap(),
                    "{property} case {index}: {text:?} evaluated differently"
                );
                tally.add("real algebraic round trips", 1);
            }
            1 => {
                // Composite canonical value Term containing rank-1 real algebraic constants.
                let c1 = const_pool[rng.below(const_pool.len() as u64) as usize].clone();
                let c2 = const_pool[rng.below(const_pool.len() as u64) as usize].clone();
                let x = Term::symbol("x", &mut c).unwrap();
                let pi = Term::constant("pi", &mut c).unwrap();
                let coeff = Rational::new(
                    Integer::from((rng.below(7) as i64) - 3),
                    Integer::from((rng.below(3) as i64) + 1),
                    &mut c,
                )
                .unwrap();
                let exp1 = [-2_i64, -1, 1, 2, 3][rng.below(5) as usize];
                let exp2 = [-1_i64, 1, 2][rng.below(3) as usize];
                let p1 = c1.power(exp1, &mut c).unwrap();
                let p2 = c2.power(exp2, &mut c).unwrap();
                let num = Term::number(coeff, &mut c).unwrap();
                let term = match rng.below(4) {
                    0 => Term::sum(&[num, p1, Term::product(&[p2, x], &mut c).unwrap()], &mut c)
                        .unwrap(),
                    1 => Term::product(&[num, pi, p1, p2], &mut c).unwrap(),
                    2 => {
                        Term::call("sin", &[Term::sum(&[p1, pi], &mut c).unwrap()], &mut c).unwrap()
                    }
                    _ => Term::sum(&[p1, x.power(-1, &mut c).unwrap(), p2], &mut c).unwrap(),
                };
                let text = term.display(&mut c).unwrap();
                let parsed = parse(&text, &mut c).unwrap_or_else(|e| {
                    panic!("{property} case {index}: parse({text:?}) failed: {e}");
                });
                assert!(
                    parsed.equals(&term, &mut c).unwrap(),
                    "{property} case {index}: value round-trip mismatch for {text:?}"
                );
                assert_eq!(parsed.display(&mut c).unwrap(), text);
                tally.add("term constant round trips", 1);
            }
            _ => {
                // Condition with rank-1 real algebraic constant on comparison LHS.
                let c1 = const_pool[rng.below(const_pool.len() as u64) as usize].clone();
                let c2 = const_pool[rng.below(const_pool.len() as u64) as usize].clone();
                let rel = relations[rng.below(relations.len() as u64) as usize];
                let rhs = if rng.below(2) == 0 {
                    Term::number(Rational::from(0_i64), &mut c).unwrap()
                } else {
                    c2
                };
                let cond = Term::comparison(rel, &c1, &rhs, &mut c).unwrap();
                let text = cond.display(&mut c).unwrap();
                let parsed = parse_condition(&text, &mut c).unwrap_or_else(|e| {
                    panic!("{property} case {index}: parse_condition({text:?}) failed: {e}");
                });
                assert!(
                    parsed.equals(&cond, &mut c).unwrap(),
                    "{property} case {index}: condition round-trip mismatch for {text:?}"
                );
                assert_eq!(parsed.display(&mut c).unwrap(), text);
                tally.add("condition constant round trips", 1);
            }
        }
        tally.add("cases", 1);
    }
    assert_eq!(tally.get("cases"), ROUND_TRIPS);
    tally.require(
        property,
        &[
            "real algebraic round trips",
            "term constant round trips",
            "condition constant round trips",
        ],
    );
}

#[test]
fn seeded_1000_complex_algebraic_and_term_constants_display_parse_roundtrip() {
    use kalyx::Evidence;
    use kalyx::coefficient::Rationals;
    use kalyx::polynomial::PolynomialRing;
    use kalyx::real_roots::{ComplexAlgebraic, RealAlgebraic, evaluate_complex_term};

    let property = "seeded_1000_complex_algebraic_and_term_constants_display_parse_roundtrip";
    let mut setup_ctx = context(generous());
    let ring = PolynomialRing::new(Rationals, "x", &mut setup_ctx).unwrap();

    // Pool of ComplexAlgebraic values covering rationals (deg 1), real/non-real
    // quadratics (deg 2), principal negative binomials (deg >= 3), and non-closed
    // degree >= 3 complex algebraic constants (including fractional monic coeffs).
    let specs: [(&str, u64); 20] = [
        ("x", 0),
        ("5*x - 3", 0),
        ("x^2 - 2", 0),
        ("x^2 - 2", 1),
        ("x^2 + 1", 0),
        ("x^2 + 1", 1),
        ("x^2 - 2*x + 4", 0),
        ("x^2 - 2*x + 4", 1),
        ("x^2 + 4", 0),
        ("x^2 + 12", 1),
        ("x^4 + 1", 3),
        ("x^4 + 1", 0),
        ("x^4 + 1", 1),
        ("x^4 + 1", 2),
        ("x^3 - 2", 0),
        ("x^3 - 2", 1),
        ("x^3 + 2", 1),
        ("x^3 + 2", 2),
        ("2*x^3 + 2*x - 1", 0),
        ("x^4 + 4*x^2 + 2", 1),
    ];
    let mut alg_pool: Vec<(ComplexAlgebraic, Term)> = Vec::with_capacity(specs.len());
    let mut const_pool: Vec<Term> = Vec::new();
    for (poly_src, idx) in specs {
        let poly_term = parse(poly_src, &mut setup_ctx).unwrap();
        let poly = ring.expand(&poly_term, &mut setup_ctx).unwrap();
        let alg = ComplexAlgebraic::from_root(&poly, idx, &mut setup_ctx).unwrap();
        let term = Term::from_complex_algebraic(&alg, &mut setup_ctx).unwrap();
        if term.kind() == TermKind::Constant && term.as_complex_algebraic().is_some() {
            const_pool.push(term.clone());
        }
        alg_pool.push((alg, term));
    }
    assert!(const_pool.len() >= 6);

    // Also include one real algebraic constant to test mixed rank-1 constant ordering.
    let real_poly_term = parse("x^3 - 3*x + 1", &mut setup_ctx).unwrap();
    let real_poly = ring.expand(&real_poly_term, &mut setup_ctx).unwrap();
    let real_const = Term::from_real_algebraic(
        &RealAlgebraic::from_root(&real_poly, 1, &mut setup_ctx).unwrap(),
        &mut setup_ctx,
    )
    .unwrap();

    let mut seeds = SplitMix64(COMPLEX_ALGEBRAIC_ROUND_TRIP_SEED);
    let mut tally = Tally::default();
    let relations = [
        Relation::Eq,
        Relation::Ne,
        Relation::Lt,
        Relation::Le,
        Relation::Gt,
        Relation::Ge,
    ];

    for index in 0..ROUND_TRIPS {
        let mut rng = SplitMix64(seeds.next());
        let mut c = context(generous());
        match index % 3 {
            0 => {
                // Direct ComplexAlgebraic display -> parse -> embed/evaluate round-trip.
                let (alg, embedded) = &alg_pool[rng.below(alg_pool.len() as u64) as usize];
                let text = alg.format_display(&mut c).unwrap();
                let parsed = parse(&text, &mut c).unwrap_or_else(|e| {
                    panic!("{property} case {index}: parse({text:?}) failed: {e}");
                });
                assert!(
                    parsed.equals(embedded, &mut c).unwrap(),
                    "{property} case {index}: {text:?} parsed differently from embedded term"
                );
                let re_eval = evaluate_complex_term(&parsed, &mut c).unwrap();
                assert_eq!(
                    re_eval.equals(alg, &mut c).unwrap(),
                    Evidence::Proved,
                    "{property} case {index}: {text:?} evaluated differently"
                );
                tally.add("complex algebraic round trips", 1);
            }
            1 => {
                // Composite canonical value Term containing rank-1 complex (and real) constants.
                let c1 = const_pool[rng.below(const_pool.len() as u64) as usize].clone();
                let c2 = const_pool[rng.below(const_pool.len() as u64) as usize].clone();
                let x = Term::symbol("x", &mut c).unwrap();
                let imag = Term::constant("i", &mut c).unwrap();
                let coeff = Rational::new(
                    Integer::from((rng.below(7) as i64) - 3),
                    Integer::from((rng.below(3) as i64) + 1),
                    &mut c,
                )
                .unwrap();
                let exp1 = [-2_i64, -1, 1, 2, 3][rng.below(5) as usize];
                let exp2 = [-1_i64, 1, 2][rng.below(3) as usize];
                let p1 = c1.power(exp1, &mut c).unwrap();
                let p2 = c2.power(exp2, &mut c).unwrap();
                let num = Term::number(coeff, &mut c).unwrap();
                let term = match rng.below(4) {
                    0 => Term::sum(
                        &[
                            num,
                            p1,
                            real_const.clone(),
                            Term::product(&[p2, x], &mut c).unwrap(),
                        ],
                        &mut c,
                    )
                    .unwrap(),
                    1 => Term::product(&[num, imag, p1, p2], &mut c).unwrap(),
                    2 => Term::call("sin", &[Term::sum(&[p1, imag], &mut c).unwrap()], &mut c)
                        .unwrap(),
                    _ => Term::sum(&[p1, x.power(-1, &mut c).unwrap(), p2], &mut c).unwrap(),
                };
                let text = term.display(&mut c).unwrap();
                let parsed = parse(&text, &mut c).unwrap_or_else(|e| {
                    panic!("{property} case {index}: parse({text:?}) failed: {e}");
                });
                assert!(
                    parsed.equals(&term, &mut c).unwrap(),
                    "{property} case {index}: value round-trip mismatch for {text:?}"
                );
                assert_eq!(parsed.display(&mut c).unwrap(), text);
                tally.add("complex term constant round trips", 1);
            }
            _ => {
                // Condition with rank-1 complex algebraic constant on comparison LHS.
                let c1 = const_pool[rng.below(const_pool.len() as u64) as usize].clone();
                let c2 = const_pool[rng.below(const_pool.len() as u64) as usize].clone();
                let rel = relations[rng.below(relations.len() as u64) as usize];
                let rhs = if rng.below(2) == 0 {
                    Term::number(Rational::from(0_i64), &mut c).unwrap()
                } else {
                    c2
                };
                let cond = Term::comparison(rel, &c1, &rhs, &mut c).unwrap();
                let text = cond.display(&mut c).unwrap();
                let parsed = parse_condition(&text, &mut c).unwrap_or_else(|e| {
                    panic!("{property} case {index}: parse_condition({text:?}) failed: {e}");
                });
                assert!(
                    parsed.equals(&cond, &mut c).unwrap(),
                    "{property} case {index}: condition round-trip mismatch for {text:?}"
                );
                assert_eq!(parsed.display(&mut c).unwrap(), text);
                tally.add("complex condition constant round trips", 1);
            }
        }
        tally.add("cases", 1);
    }
    assert_eq!(tally.get("cases"), ROUND_TRIPS);
    tally.require(
        property,
        &[
            "complex algebraic round trips",
            "complex term constant round trips",
            "complex condition constant round trips",
        ],
    );
}

#[test]
fn seeded_1000_real_set_display_parse_roundtrip() {
    use kalyx::coefficient::Rationals;
    use kalyx::polynomial::PolynomialRing;
    use kalyx::real_roots::RealAlgebraic;
    use kalyx::real_sets::{Endpoint, RealSet};
    use kalyx::syntax::parse_real_set;
    use std::cmp::Ordering;

    let property = "seeded_1000_real_set_display_parse_roundtrip";
    let mut setup_ctx = context(generous());
    let ring = PolynomialRing::new(Rationals, "x", &mut setup_ctx).unwrap();

    // Pool of exact RealAlgebraic endpoints covering integers, rationals,
    // quadratic, cubic, and quartic irrationals.
    let specs: [(&str, u64); 18] = [
        ("x + 5", 0),
        ("3*x + 7", 0),
        ("x^2 - 3", 0),
        ("x^2 - 2", 0),
        ("x + 1", 0),
        ("2*x + 1", 0),
        ("x", 0),
        ("x^3 - 3*x + 1", 1),
        ("5*x - 3", 0),
        ("x - 1", 0),
        ("x^4 - 2", 1),
        ("x^3 - 2", 0),
        ("x^2 - 2", 1),
        ("x^3 - 3*x + 1", 2),
        ("x^2 - 3", 1),
        ("x - 2", 0),
        ("x^2 - 2*x - 4", 1),
        ("x - 5", 0),
    ];
    let mut points: Vec<RealAlgebraic> = Vec::with_capacity(specs.len());
    for (poly_src, idx) in specs {
        let poly_term = parse(poly_src, &mut setup_ctx).unwrap();
        let poly = ring.expand(&poly_term, &mut setup_ctx).unwrap();
        let alg = RealAlgebraic::from_root(&poly, idx, &mut setup_ctx).unwrap();
        points.push(alg);
    }

    let mut seeds = SplitMix64(REAL_SET_ROUND_TRIP_SEED);
    let mut tally = Tally::default();

    for index in 0..ROUND_TRIPS {
        let mut rng = SplitMix64(seeds.next());
        let mut c = context(generous());
        let (set, bucket) = match index % 6 {
            0 => (RealSet::empty(&mut c).unwrap(), "empty"),
            1 => (RealSet::reals(&mut c).unwrap(), "reals"),
            2 => {
                let p = points[rng.below(points.len() as u64) as usize].clone();
                (RealSet::point(p, &mut c).unwrap(), "singleton")
            }
            3 => {
                let p = points[rng.below(points.len() as u64) as usize].clone();
                let closed = rng.below(2) == 0;
                let ray = if rng.below(2) == 0 {
                    RealSet::interval(
                        Endpoint::Finite(p),
                        Endpoint::PositiveInfinity,
                        closed,
                        false,
                        &mut c,
                    )
                    .unwrap()
                } else {
                    RealSet::interval(
                        Endpoint::NegativeInfinity,
                        Endpoint::Finite(p),
                        false,
                        closed,
                        &mut c,
                    )
                    .unwrap()
                };
                (ray, "ray")
            }
            4 => {
                let a = points[rng.below(points.len() as u64) as usize].clone();
                let b = points[rng.below(points.len() as u64) as usize].clone();
                let (lo, hi) = if a.compare(&b, &mut c).unwrap() == Ordering::Greater {
                    (b, a)
                } else {
                    (a, b)
                };
                let lc = rng.below(2) == 0;
                let uc = rng.below(2) == 0;
                let piece =
                    RealSet::interval(Endpoint::Finite(lo), Endpoint::Finite(hi), lc, uc, &mut c)
                        .unwrap();
                (piece, "finite")
            }
            _ => {
                let count = 2 + (rng.below(4) as usize);
                let mut acc = RealSet::empty(&mut c).unwrap();
                for _ in 0..count {
                    let piece = match rng.below(4) {
                        0 => {
                            let p = points[rng.below(points.len() as u64) as usize].clone();
                            RealSet::point(p, &mut c).unwrap()
                        }
                        1 => {
                            let p = points[rng.below(points.len() as u64) as usize].clone();
                            let closed = rng.below(2) == 0;
                            if rng.below(2) == 0 {
                                RealSet::interval(
                                    Endpoint::Finite(p),
                                    Endpoint::PositiveInfinity,
                                    closed,
                                    false,
                                    &mut c,
                                )
                                .unwrap()
                            } else {
                                RealSet::interval(
                                    Endpoint::NegativeInfinity,
                                    Endpoint::Finite(p),
                                    false,
                                    closed,
                                    &mut c,
                                )
                                .unwrap()
                            }
                        }
                        _ => {
                            let a = points[rng.below(points.len() as u64) as usize].clone();
                            let b = points[rng.below(points.len() as u64) as usize].clone();
                            let (lo, hi) = if a.compare(&b, &mut c).unwrap() == Ordering::Greater {
                                (b, a)
                            } else {
                                (a, b)
                            };
                            let lc = rng.below(2) == 0;
                            let uc = rng.below(2) == 0;
                            RealSet::interval(
                                Endpoint::Finite(lo),
                                Endpoint::Finite(hi),
                                lc,
                                uc,
                                &mut c,
                            )
                            .unwrap()
                        }
                    };
                    acc = acc.union(&piece, &mut c).unwrap();
                }
                (acc, "union")
            }
        };

        let text = set.format_display(&mut c).unwrap();
        let parsed = parse_real_set(&text, &mut c).unwrap_or_else(|e| {
            panic!("{property} case {index}: parse_real_set({text:?}) failed: {e}");
        });
        assert!(
            parsed.equals(&set, &mut c).unwrap(),
            "{property} case {index}: round-trip mismatch for {text:?} -> {:?}",
            parsed.format_display(&mut c).unwrap()
        );
        assert_eq!(parsed.format_display(&mut c).unwrap(), text);
        tally.add(bucket, 1);
        tally.add("cases", 1);
    }

    assert_eq!(tally.get("cases"), ROUND_TRIPS);
    tally.require(
        property,
        &["empty", "reals", "singleton", "ray", "finite", "union"],
    );
}

#[test]
fn seeded_2000_random_real_set_inputs_never_panic() {
    use kalyx::syntax::parse_real_set;

    let property = "seeded_2000_random_real_set_inputs_never_panic";
    let tokens = [
        "reals", "union", "Icc", "Ico", "Ioc", "Ioo", "Ici", "Iic", "Ioi", "Iio", "inf", "empty",
        "root", "sqrt", "(", ")", ",", "[", "]", "+", "-", "*", "/", "^", "0", "1", "2", "x", "pi",
        " ", "\t", "\n", "λ",
    ];
    let binary_heads = ["Icc", "Ico", "Ioc", "Ioo"];
    let unary_heads = ["Ici", "Iic", "Ioi", "Iio"];
    let good_endpoints = [
        "-3",
        "-1/2",
        "0",
        "1/3",
        "1",
        "sqrt(2)",
        "root(x^2 - 2, 1)",
        "2",
        "5/2",
    ];
    let bad_endpoints = ["x", "pi", "1/0", "sqrt(-1)", "2^(1/2)", "sin(1)"];

    let mut seeds = SplitMix64(REAL_SET_RANDOM_SEED);
    let mut tally = Tally::default();

    for index in 0..2_000_u64 {
        let mut rng = SplitMix64(seeds.next());
        let src = if index < 1_000 {
            // Raw token soup over valid/invalid/non-ASCII tokens.
            let len = rng.below(18) as usize;
            let mut s = String::new();
            for _ in 0..len {
                s.push_str(tokens[rng.below(tokens.len() as u64) as usize]);
            }
            s
        } else {
            // Grammar-biased set inputs exercising Stage 1, Stage 2, union loops,
            // reversed endpoints, endpoint faults, and mutated syntax.
            let gen_interval = |r: &mut SplitMix64, allow_bad_ep: bool| -> String {
                let pick_ep = |r: &mut SplitMix64, bad: bool| -> &'static str {
                    if bad && r.below(3) == 0 {
                        bad_endpoints[r.below(bad_endpoints.len() as u64) as usize]
                    } else {
                        good_endpoints[r.below(good_endpoints.len() as u64) as usize]
                    }
                };
                if r.below(2) == 0 {
                    let h = binary_heads[r.below(binary_heads.len() as u64) as usize];
                    let a = pick_ep(r, allow_bad_ep);
                    let b = pick_ep(r, allow_bad_ep);
                    format!("{h}({a}, {b})")
                } else {
                    let h = unary_heads[r.below(unary_heads.len() as u64) as usize];
                    let a = pick_ep(r, allow_bad_ep);
                    format!("{h}({a})")
                }
            };
            match index % 5 {
                0 => match rng.below(4) {
                    0 => String::from("reals()"),
                    1 => String::from("union()"),
                    _ => gen_interval(&mut rng, false),
                },
                1 => {
                    let n = 2 + (rng.below(3) as usize);
                    let mut items = Vec::with_capacity(n);
                    for _ in 0..n {
                        items.push(gen_interval(&mut rng, false));
                    }
                    format!("union({})", items.join(", "))
                }
                2 => {
                    let h = binary_heads[rng.below(binary_heads.len() as u64) as usize];
                    let bad = bad_endpoints[rng.below(bad_endpoints.len() as u64) as usize];
                    let good = good_endpoints[rng.below(good_endpoints.len() as u64) as usize];
                    if rng.below(2) == 0 {
                        format!("union({h}({good}, {bad}), Ioi(0))")
                    } else {
                        format!("{h}({bad}, {good})")
                    }
                }
                3 => {
                    let base = gen_interval(&mut rng, true);
                    match rng.below(5) {
                        0 => format!("union({base},)"),
                        1 => format!("union({base}, reals())"),
                        2 => format!("union({base}, union())"),
                        3 => format!("{base} + 1"),
                        _ => format!("Icc({base})"),
                    }
                }
                _ => {
                    let mut s = format!(
                        "union({}, {})",
                        gen_interval(&mut rng, false),
                        gen_interval(&mut rng, false)
                    );
                    let char_count = s.chars().count();
                    let pos = rng.below(char_count as u64) as usize;
                    let inject = tokens[rng.below(tokens.len() as u64) as usize];
                    let byte_idx = s.char_indices().nth(pos).map_or(s.len(), |(i, _)| i);
                    s.insert_str(byte_idx, inject);
                    s
                }
            }
        };

        let mut c = context(Limits::new().with_max_work(50_000));
        match parse_real_set(&src, &mut c) {
            Ok(_) => tally.add("ok", 1),
            Err(err) => {
                match err.kind() {
                    ErrorKind::Fault(FaultKind::Syntax) => tally.add("syntax", 1),
                    ErrorKind::Fault(FaultKind::InvalidInterval) => {
                        tally.add("invalid_interval", 1)
                    }
                    ErrorKind::Fault(
                        FaultKind::Unsupported
                        | FaultKind::UnknownSymbol
                        | FaultKind::OutsideDomain
                        | FaultKind::NonIntegerExponent
                        | FaultKind::DivisionByZero,
                    ) => tally.add("endpoint_fault", 1),
                    ErrorKind::ResourceLimit => tally.add("limit", 1),
                    other => panic!(
                        "{property} case {index}: unexpected error kind {other:?} for {src:?}"
                    ),
                }
                let sp = err.span().unwrap_or_else(|| {
                    panic!("{property} case {index}: missing span for {src:?} ({err})")
                });
                assert!(
                    sp.end() <= src.len()
                        && src.is_char_boundary(sp.start())
                        && src.is_char_boundary(sp.end()),
                    "{property} case {index}: invalid span {sp:?} for {src:?}"
                );
            }
        }
        tally.add("cases", 1);
    }
    assert_eq!(tally.get("cases"), 2_000);
    tally.require(
        property,
        &["ok", "syntax", "invalid_interval", "endpoint_fault"],
    );
}

#[test]
fn seeded_1000_number_field_and_field_element_display_parse_roundtrip() {
    use kalyx::Evidence;
    use kalyx::coefficient::{CoefficientRing, NumberField, Rationals};
    use kalyx::polynomial::PolynomialRing;
    use kalyx::real_roots::{
        FieldElement, format_number_field, number_field_embedding, number_field_from_polynomial,
    };
    use kalyx::syntax::{parse_field_element, parse_number_field};

    let property = "seeded_1000_number_field_and_field_element_display_parse_roundtrip";
    let specs: [(&str, u64, &str); 21] = [
        ("x - 1/2", 0, "deg1"),
        ("x + 3", 0, "deg1"),
        ("x^2 + 1", 0, "deg2"),
        ("x^2 + 1", 1, "deg2"),
        ("x^2 + x + 1", 0, "deg2"),
        ("x^2 - 2", 0, "deg2"),
        ("x^2 - 2", 1, "deg2"),
        ("x^2 - 3", 1, "deg2"),
        ("x^3 - 2", 0, "deg3"),
        ("x^3 - 2", 1, "deg3"),
        ("x^3 - 2", 2, "deg3"),
        ("x^3 + x + 1", 0, "deg3"),
        ("x^3 + x + 1", 1, "deg3"),
        ("x^4 + 1", 0, "deg4"),
        ("x^4 - 2", 0, "deg4"),
        ("x^4 - 2", 1, "deg4"),
        ("x^4 + x + 1", 2, "deg4"),
        ("x^5 - 2", 0, "deg5"),
        ("x^5 - 2", 4, "deg5"),
        ("x^6 + x^3 + 1", 3, "deg6"),
        ("x^6 - 2", 0, "deg6"),
    ];

    let mut setup_ctx = context(Limits::new().with_max_work(5_000_000));
    let ring = PolynomialRing::new(Rationals, "x", &mut setup_ctx).unwrap();
    let mut fields: Vec<(NumberField, &'static str, &'static str)> =
        Vec::with_capacity(specs.len());
    for (poly_src, emb, deg_bucket) in specs {
        let term = parse(poly_src, &mut setup_ctx).unwrap();
        let poly = ring.expand(&term, &mut setup_ctx).unwrap();
        let field = number_field_from_polynomial(&poly, emb, &mut setup_ctx).unwrap();
        let root = number_field_embedding(&field, &mut setup_ctx).unwrap();
        let emb_bucket = if root.as_real().is_some() {
            "real"
        } else {
            "non_real"
        };
        fields.push((field, deg_bucket, emb_bucket));
    }

    let mut seeds = SplitMix64(NUMBER_FIELD_ROUND_TRIP_SEED);
    let mut tally = Tally::default();

    for index in 0..ROUND_TRIPS {
        let mut rng = SplitMix64(seeds.next());
        let mut c = context(Limits::new().with_max_work(2_000_000));
        let (field, deg_bucket, emb_bucket) = &fields[rng.index(fields.len())];

        // 1. Round-trip `format_number_field -> parse_number_field`.
        let field_text = format_number_field(field, &mut c).unwrap();
        let parsed_field = parse_number_field(&field_text, &mut c).unwrap_or_else(|e| {
            panic!("{property} case {index}: parse_number_field({field_text:?}) failed: {e}");
        });
        assert!(
            field.same_parent(&parsed_field, &mut c).unwrap(),
            "{property} case {index}: field round-trip mismatch for {field_text:?}"
        );
        assert_eq!(
            format_number_field(&parsed_field, &mut c).unwrap(),
            field_text
        );

        // 2. Build a random `FieldElement` (rational / negative / inverted / general).
        let rand_coeff = |r: &mut SplitMix64, ctx: &mut Context| -> Rational {
            let num = (r.below(11) as i64) - 5;
            let den = 1 + (r.below(4) as i64);
            Rational::new(Integer::from(num), Integer::from(den), ctx).unwrap()
        };
        let build_from_coeffs =
            |f: &NumberField, coeffs: &[(u64, Rational)], ctx: &mut Context| -> FieldElement {
                let mut sum_terms = Vec::with_capacity(coeffs.len());
                let generator = Term::symbol("a", ctx).unwrap();
                for (power, q) in coeffs {
                    let c_term = Term::number(q.clone(), ctx).unwrap();
                    if *power == 0 {
                        sum_terms.push(c_term);
                    } else {
                        let p_term = generator.power(*power as i64, ctx).unwrap();
                        sum_terms.push(Term::product(&[c_term, p_term], ctx).unwrap());
                    }
                }
                let expr = if sum_terms.is_empty() {
                    Term::number(Rational::from(0_i64), ctx).unwrap()
                } else {
                    Term::sum(&sum_terms, ctx).unwrap()
                };
                FieldElement::from_term(f.clone(), &expr, ctx).unwrap()
            };
        let deg = field.degree() as usize;
        let (elem, kind_bucket) = match index % 4 {
            0 => {
                // Rational (including zero and negative fractions).
                let q = if rng.below(5) == 0 {
                    Rational::from(0_i64)
                } else {
                    rand_coeff(&mut rng, &mut c)
                };
                let term = Term::number(q, &mut c).unwrap();
                (
                    FieldElement::from_term(field.clone(), &term, &mut c).unwrap(),
                    "rational",
                )
            }
            1 => {
                // Negative element (explicit negation of random non-zero polynomial in `a`).
                let mut terms = Vec::with_capacity(deg);
                for power in 0..deg {
                    let q = rand_coeff(&mut rng, &mut c);
                    if !q.is_zero() {
                        terms.push((power as u64, q));
                    }
                }
                if terms.is_empty() {
                    terms.push((0, Rational::from(1_i64)));
                }
                let el = build_from_coeffs(field, &terms, &mut c);
                (el.negate(&mut c).unwrap(), "negative")
            }
            2 => {
                // Inverted non-zero element.
                let mut terms = Vec::with_capacity(deg);
                for power in 0..deg {
                    let q = rand_coeff(&mut rng, &mut c);
                    if !q.is_zero() {
                        terms.push((power as u64, q));
                    }
                }
                if terms.is_empty() {
                    terms.push((0, Rational::from(1_i64)));
                    if deg > 1 {
                        terms.push((1, Rational::from(1_i64)));
                    }
                }
                let el = build_from_coeffs(field, &terms, &mut c);
                (el.inverse(&mut c).unwrap(), "inverted")
            }
            _ => {
                // General element in `a`.
                let mut terms = Vec::with_capacity(deg);
                for power in 0..deg {
                    let q = rand_coeff(&mut rng, &mut c);
                    if !q.is_zero() {
                        terms.push((power as u64, q));
                    }
                }
                (build_from_coeffs(field, &terms, &mut c), "general")
            }
        };

        // 3. Round-trip `FieldElement::format_display -> parse_field_element`.
        let elem_text = elem.format_display(&mut c).unwrap();
        let parsed_elem = parse_field_element(&elem_text, &mut c).unwrap_or_else(|e| {
            panic!("{property} case {index}: parse_field_element({elem_text:?}) failed: {e}");
        });
        assert!(
            parsed_elem
                .field()
                .same_parent(elem.field(), &mut c)
                .unwrap(),
            "{property} case {index}: element field mismatch for {elem_text:?}"
        );
        assert_eq!(
            parsed_elem.equals(&elem, &mut c).unwrap(),
            Evidence::Proved,
            "{property} case {index}: element value mismatch for {elem_text:?}"
        );
        assert_eq!(parsed_elem.format_display(&mut c).unwrap(), elem_text);

        tally.add(*deg_bucket, 1);
        tally.add(*emb_bucket, 1);
        tally.add(kind_bucket, 1);
        tally.add("cases", 1);
    }

    assert_eq!(tally.get("cases"), ROUND_TRIPS);
    tally.require(
        property,
        &[
            "deg1", "deg2", "deg3", "deg4", "deg5", "deg6", "real", "non_real", "rational",
            "negative", "inverted", "general",
        ],
    );
}

#[test]
fn seeded_2000_random_number_field_inputs_never_panic() {
    use kalyx::context::Storage;
    use kalyx::syntax::{parse_field_element, parse_number_field};

    let property = "seeded_2000_random_number_field_inputs_never_panic";
    let tokens = [
        "field",
        "field_element",
        "x",
        "t",
        "a",
        "b",
        "pi",
        "i",
        "sin",
        "(",
        ")",
        ",",
        "+",
        "-",
        "*",
        "/",
        "^",
        "0",
        "1",
        "2",
        "3",
        " ",
        "\t",
        ":",
        "λ",
    ];
    let good_fields = [
        "field(x - 1, 0)",
        "field(x^2 + 1, 0)",
        "field(x^2 + 1, 1)",
        "field(t^2 - 2, 1)",
        "field(x^3 - 2, 2)",
    ];
    let bad_fields = [
        "field(x^2 - 1, 0)",
        "field(5, 0)",
        "field(x + y, 0)",
        "field(sin(x), 0)",
        "field(x^2 + 1, 5)",
        "field(x^2 + 1, -1)",
        "field(x^2 + 1)",
    ];
    let exprs = [
        "0",
        "-1/2",
        "a",
        "a^2 + 1",
        "a^(-1)",
        "(a + 1)^(-1)",
        "1/(a^2 + 1)",
        "x + a",
        "pi",
        "sin(a)",
        "1/0",
        "a^(1/2)",
    ];

    let mut seeds = SplitMix64(NUMBER_FIELD_RANDOM_SEED);
    let mut tally = Tally::default();

    for index in 0..2_000_u64 {
        let mut rng = SplitMix64(seeds.next());
        let is_elem = index >= 1_000;
        let local = index % 1_000;
        let src = if local < 500 {
            let len = rng.below(18) as usize;
            let mut s = String::new();
            for _ in 0..len {
                s.push_str(tokens[rng.index(tokens.len())]);
            }
            s
        } else if !is_elem {
            match local % 4 {
                0 => String::from(good_fields[rng.index(good_fields.len())]),
                1 => String::from(bad_fields[rng.index(bad_fields.len())]),
                2 => format!("field({}, {})", exprs[rng.index(exprs.len())], rng.below(4)),
                _ => {
                    let mut s = String::from(good_fields[rng.index(good_fields.len())]);
                    let char_count = s.chars().count();
                    let pos = rng.below(char_count as u64) as usize;
                    let inject = tokens[rng.index(tokens.len())];
                    let byte_idx = s.char_indices().nth(pos).map_or(s.len(), |(i, _)| i);
                    s.insert_str(byte_idx, inject);
                    s
                }
            }
        } else {
            match local % 4 {
                0 => format!(
                    "field_element({}, {})",
                    good_fields[rng.index(good_fields.len())],
                    exprs[rng.index(exprs.len())]
                ),
                1 => format!(
                    "field_element({}, {})",
                    bad_fields[rng.index(bad_fields.len())],
                    exprs[rng.index(exprs.len())]
                ),
                2 => format!(
                    "field_element({}, {}, a)",
                    good_fields[rng.index(good_fields.len())],
                    exprs[rng.index(exprs.len())]
                ),
                _ => {
                    let mut s = format!(
                        "field_element({}, {})",
                        good_fields[rng.index(good_fields.len())],
                        exprs[rng.index(exprs.len())]
                    );
                    let char_count = s.chars().count();
                    let pos = rng.below(char_count as u64) as usize;
                    let inject = tokens[rng.index(tokens.len())];
                    let byte_idx = s.char_indices().nth(pos).map_or(s.len(), |(i, _)| i);
                    s.insert_str(byte_idx, inject);
                    s
                }
            }
        };

        let mut c = context(Limits::new().with_max_work(100_000));
        let res = if is_elem {
            parse_field_element(&src, &mut c).map(|_| ())
        } else {
            parse_number_field(&src, &mut c).map(|_| ())
        };
        assert_eq!(
            c.retained(),
            Storage::ZERO,
            "{property} case {index}: retained leak for {src:?}"
        );
        match res {
            Ok(()) => tally.add("ok", 1),
            Err(err) => {
                match err.kind() {
                    ErrorKind::Fault(FaultKind::Syntax) => tally.add("syntax", 1),
                    ErrorKind::Fault(FaultKind::UnknownSymbol) => tally.add("unknown_symbol", 1),
                    ErrorKind::Fault(FaultKind::NotPolynomial) => tally.add("not_polynomial", 1),
                    ErrorKind::Fault(FaultKind::OutsideDomain) => tally.add("outside_domain", 1),
                    ErrorKind::Fault(FaultKind::DivisionByZero) => tally.add("div_by_zero", 1),
                    ErrorKind::Fault(FaultKind::Unsupported | FaultKind::NonIntegerExponent) => {
                        tally.add("other_fault", 1)
                    }
                    ErrorKind::ResourceLimit => tally.add("limit", 1),
                    other => panic!(
                        "{property} case {index}: unexpected error kind {other:?} for {src:?}"
                    ),
                }
                let sp = err.span().unwrap_or_else(|| {
                    panic!("{property} case {index}: missing span for {src:?} ({err})")
                });
                assert!(
                    sp.end() <= src.len()
                        && src.is_char_boundary(sp.start())
                        && src.is_char_boundary(sp.end()),
                    "{property} case {index}: invalid span {sp:?} for {src:?}"
                );
            }
        }
        tally.add("cases", 1);
    }

    assert_eq!(tally.get("cases"), 2_000);
    tally.require(
        property,
        &[
            "ok",
            "syntax",
            "unknown_symbol",
            "not_polynomial",
            "outside_domain",
            "div_by_zero",
        ],
    );
}

// ---------------------------------------------------------------------------
// Assumption scopes

/// Conjunctions of assumptions that each leave one of the six classes of
/// complex numbers of `docs/components/assumptions/contract.md`, in the order
/// of their bits.
const CLASSES: [&[(Property, bool)]; 6] = [
    &[(Property::Zero, true)],
    &[(Property::Integer, true), (Property::Positive, true)],
    &[(Property::Integer, true), (Property::Negative, true)],
    &[(Property::Positive, true), (Property::Integer, false)],
    &[(Property::Negative, true), (Property::Integer, false)],
    &[(Property::Real, false)],
];

/// The mask of the classes that `scope` leaves to the symbol `name`: a class
/// is left when the assumptions of that class do not contradict the scope.
fn scope_mask(scope: &Assumptions, name: &str) -> u8 {
    let c = &mut context(generous());
    let mut mask = 0;
    for (bit, class) in CLASSES.iter().enumerate() {
        let narrowed = class.iter().try_fold(scope.clone(), |narrowed, fact| {
            narrowed.with(name, fact.0, fact.1, c)
        });
        match narrowed {
            Ok(_) => mask |= 1 << bit,
            Err(error) => assert_eq!(
                error.kind(),
                ErrorKind::Fault(FaultKind::ContradictoryAssumptions),
                "{name}: {error}"
            ),
        }
    }
    mask
}

/// The pieces of the exhaustive inputs of `parse_scope`: two symbols, two
/// properties, the tokens `:`, `,`, `=` and `(`, and a space.
const SCOPE_PIECES: [&str; 9] = ["x", "y", "real", "positive", ":", ",", " ", "=", "("];

/// The outcomes of every input of one number of pieces.
struct ScopeOutcomes {
    pieces: u32,
    inputs: u64,
    admitted: u64,
    digest: &'static str,
}

/// The outcomes of the inputs read so far, in one context: those that are not
/// hashed yet, the hash of the others, and the counts.
struct ScopeRecorder {
    context: Context,
    record: Vec<u8>,
    hasher: Sha256,
    inputs: u64,
    admitted: u64,
}

impl ScopeRecorder {
    /// Reads `text` followed by every sequence of `pieces` pieces, the last
    /// piece changing fastest.
    fn read_all(&mut self, text: &mut String, pieces: u32) {
        if pieces == 0 {
            self.read(text);
            return;
        }
        let end = text.len();
        for piece in SCOPE_PIECES {
            text.push_str(piece);
            self.read_all(text, pieces - 1);
            text.truncate(end);
        }
    }

    /// Records the outcome of `parse_scope` on `text`: a tag, then the number
    /// of symbols and the name and mask of every fact of a scope, or the span
    /// of an error; and the work. Every number of these short inputs takes one
    /// byte.
    fn read(&mut self, text: &str) {
        let byte = |value: usize| u8::try_from(value).unwrap();
        let before = self.context.work_used();
        let result = parse_scope(text, &mut self.context);
        let work = self.context.work_used() - before;
        self.inputs += 1;
        match &result {
            Ok(scope) => {
                self.admitted += 1;
                self.record.extend([b'S', byte(scope.len())]);
                for fact in text.split(',') {
                    let name = fact.split(':').next().unwrap().trim();
                    self.record.push(byte(name.len()));
                    self.record.extend(name.bytes());
                    self.record.push(scope_mask(scope, name));
                }
            }
            Err(error) => {
                assert_eq!(
                    error.kind(),
                    ErrorKind::Fault(FaultKind::Syntax),
                    "{text:?}"
                );
                let span = error.span().unwrap();
                self.record
                    .extend([b'E', byte(span.start()), byte(span.end())]);
            }
        }
        self.record.push(u8::try_from(work).unwrap());
        if self.record.len() > 4_096 {
            self.hasher.update(&self.record);
            self.record.clear();
        }
    }
}

/// Compares the outcomes of every sequence of `expected.pieces` pieces with
/// the digest of `expected`.
fn compare_scope_outcomes(expected: &ScopeOutcomes) {
    let mut recorder = ScopeRecorder {
        context: context(generous()),
        record: Vec::new(),
        hasher: Sha256::new(),
        inputs: 0,
        admitted: 0,
    };
    recorder.read_all(&mut String::new(), expected.pieces);
    recorder.hasher.update(&recorder.record);
    let digest: String = recorder
        .hasher
        .finalize()
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect();
    assert_eq!(
        (recorder.inputs, recorder.admitted, digest.as_str()),
        (expected.inputs, expected.admitted, expected.digest),
        "the inputs of {} pieces",
        expected.pieces
    );
}

/// The outcomes of the 597,871 inputs of up to six pieces, taken before the
/// grammar of assumption scopes had `&` and `!`.
const SCOPE_OUTCOMES: [ScopeOutcomes; 7] = [
    ScopeOutcomes {
        pieces: 0,
        inputs: 1,
        admitted: 0,
        digest: "2b8fba42855d2b98355d9948fc40e7f84db62daa0a4cbb095fdd6755bd3b10b3",
    },
    ScopeOutcomes {
        pieces: 1,
        inputs: 9,
        admitted: 0,
        digest: "2db9707398c9602699f2e33e99d35c9add0cda8cd53616dd272b7f60d3ff6a25",
    },
    ScopeOutcomes {
        pieces: 2,
        inputs: 81,
        admitted: 0,
        digest: "56373e5f24fc091224b16959f282ce80233182a20414117d83ef076982ae39a6",
    },
    ScopeOutcomes {
        pieces: 3,
        inputs: 729,
        admitted: 8,
        digest: "f558a18e2a2ddddd6fdc7702559d2fd9620f2269321e3fadac03a9186685c806",
    },
    ScopeOutcomes {
        pieces: 4,
        inputs: 6_561,
        admitted: 64,
        digest: "dcf5cc6b48cbb3e406e7601c29a95af9879acffa2974aaadf20da32f6d16fdd2",
    },
    ScopeOutcomes {
        pieces: 5,
        inputs: 59_049,
        admitted: 336,
        digest: "0d5438e7e69dbb93f571d90f13d266167a1cf5a81a3e36bb7c4265c57503baa0",
    },
    ScopeOutcomes {
        pieces: 6,
        inputs: 531_441,
        admitted: 1_504,
        digest: "183fc77674ad3df734a421bce100f631e5792c9a88c9ddf72ca3355246cfab49",
    },
];

/// No input here has a `&` or a `!`. The grammar of assumption scopes grows
/// by these two tokens alone, so an input without them keeps its scope, or
/// its error with its span, and its work. The digests are not to be updated
/// for an extension of the grammar.
#[test]
fn scopes_without_conjunction_and_negation_are_unchanged() {
    for expected in &SCOPE_OUTCOMES {
        compare_scope_outcomes(expected);
    }
}

/// The masks of the properties of `PROPERTY_NAMES`, from the table of
/// `docs/components/assumptions/contract.md`.
const PROPERTY_MASKS: [u8; 9] = [63, 31, 7, 10, 20, 11, 21, 1, 62];

/// The mask of all six classes, of a symbol without an assumption.
const ALL_CLASSES: u8 = 63;

/// The symbols of a scope with their masks, those of all classes left out.
type Masks<'a> = BTreeMap<&'a str, u8>;

/// A fault and its span.
type ScopeFault = (FaultKind, (usize, usize));

/// What the contract of the syntax states for an input of `parse_scope`
/// under limits that admit it.
struct ScopeReading<'a> {
    result: Result<Masks<'a>, ScopeFault>,
    work: u64,
}

/// A token of an assumption scope: its text, which is empty at the end of the
/// input, and its span.
type ScopeToken<'a> = (&'a str, (usize, usize));

/// A property of a scope: its symbol, its mask, and the span from the symbol to
/// the property.
type ScopeLiteral<'a> = (&'a str, u8, (usize, usize));

/// The reader of the model: the tokens, the index of the next one, the end of
/// the last one and the charges so far.
struct ScopeReader<'a> {
    source: &'a str,
    tokens: Vec<Token>,
    next: usize,
    end: usize,
    work: u64,
}

impl<'a> ScopeReader<'a> {
    /// Reads the next token, which charges its bytes and those of the
    /// whitespace before it, and the end of the input one unit more. A
    /// character that starts no token charges nothing.
    fn token(&mut self) -> Result<ScopeToken<'a>, ScopeFault> {
        let Some(token) = self.tokens.get(self.next) else {
            let end = self.source.len();
            self.work += (end - self.end) as u64 + 1;
            return Ok(("", (end, end)));
        };
        let span = (token.start, token.end);
        let text = &self.source[token.start..token.end];
        if token.lexeme == Lexeme::Stray && !matches!(text, ":" | "&" | "!") {
            return Err((FaultKind::Syntax, span));
        }
        self.work += (token.end - self.end) as u64;
        self.end = token.end;
        self.next += 1;
        Ok((text, span))
    }

    /// Reads the whole scope: its literals in order.
    fn literals(&mut self) -> Result<Vec<ScopeLiteral<'a>>, ScopeFault> {
        let mut literals = Vec::new();
        loop {
            let (name, (start, end)) = self.token()?;
            if !name.bytes().next().is_some_and(is_name_start) {
                return Err((FaultKind::Syntax, (start, end)));
            }
            if RESERVED.contains(&name) {
                return Err((FaultKind::Unsupported, (start, end)));
            }
            let (colon, span) = self.token()?;
            if colon != ":" {
                return Err((FaultKind::Syntax, span));
            }
            loop {
                let (mut text, mut span) = self.token()?;
                let holds = text != "!";
                if !holds {
                    (text, span) = self.token()?;
                }
                let Some(index) = PROPERTY_NAMES.iter().position(|name| *name == text) else {
                    return Err((FaultKind::Syntax, span));
                };
                self.work += 1;
                literals.push((name, literal_mask(index, holds), (start, span.1)));
                let (separator, span) = self.token()?;
                match separator {
                    "&" => {}
                    "," => break,
                    "" => return Ok(literals),
                    _ => return Err((FaultKind::Syntax, span)),
                }
            }
        }
    }
}

/// The mask of the property at `index` of `PROPERTY_NAMES`, or of its
/// negation.
fn literal_mask(index: usize, holds: bool) -> u8 {
    if holds {
        PROPERTY_MASKS[index]
    } else {
        ALL_CLASSES ^ PROPERTY_MASKS[index]
    }
}

/// The model of `parse_scope`: reads the whole input, then takes its literals
/// from left to right, each for the charge of building it and that of
/// `Assumptions::with`, up to the first that leaves its symbol no class.
fn read_scope_model(source: &str) -> ScopeReading<'_> {
    let mut reader = ScopeReader {
        source,
        tokens: lex(source),
        next: 0,
        end: 0,
        work: 0,
    };
    let literals = reader.literals();
    let mut work = reader.work;
    let result = literals.and_then(|literals| {
        let mut masks = Masks::new();
        for (name, selected, span) in literals {
            work += 2 + name.len() as u64;
            let mask = masks.entry(name).or_insert(ALL_CLASSES);
            *mask &= selected;
            if *mask == 0 {
                return Err((FaultKind::ContradictoryAssumptions, span));
            }
        }
        masks.retain(|_, mask| *mask != ALL_CLASSES);
        Ok(masks)
    });
    ScopeReading { result, work }
}

/// The canonical literals of `mask`: of the shortest conjunctions of one or
/// two literals with that mask the first one, where the properties come
/// before the negated ones and each in the order of `Property::ALL`.
fn canonical_literals(mask: u8) -> Vec<(Property, bool)> {
    let literals: Vec<(Property, bool, u8)> = [true, false]
        .iter()
        .flat_map(|&holds| {
            Property::ALL
                .iter()
                .enumerate()
                .map(move |(index, &property)| (property, holds, literal_mask(index, holds)))
        })
        .collect();
    if let Some(&(property, holds, _)) = literals.iter().find(|literal| literal.2 == mask) {
        return vec![(property, holds)];
    }
    for (index, &(first, first_holds, first_mask)) in literals.iter().enumerate() {
        for &(second, second_holds, second_mask) in &literals[index + 1..] {
            if first_mask & second_mask == mask {
                return vec![(first, first_holds), (second, second_holds)];
            }
        }
    }
    panic!("no conjunction of two literals has the mask {mask}");
}

/// The scope with `masks`, made by the constructor of the assumption system.
fn scope_of_masks(masks: &Masks) -> Assumptions {
    let c = &mut context(generous());
    let mut scope = Assumptions::new();
    for (name, &mask) in masks {
        for (property, holds) in canonical_literals(mask) {
            scope = scope.with(name, property, holds, c).unwrap();
        }
    }
    scope
}

fn write_scope_literal(text: &mut String, property: Property, holds: bool) {
    if !holds {
        text.push('!');
    }
    text.push_str(&property.to_string());
}

/// The canonical text of the scope with `masks`: the symbols in the order of
/// their bytes, each repeated before every one of its canonical literals.
fn canonical_scope_text(masks: &Masks) -> String {
    let mut text = String::new();
    for (name, &mask) in masks {
        for (property, holds) in canonical_literals(mask) {
            if !text.is_empty() {
                text.push_str(", ");
            }
            text.push_str(name);
            text.push_str(": ");
            write_scope_literal(&mut text, property, holds);
        }
    }
    text
}

/// The canonical text that the library writes for the scope of `source`, as
/// the last field of the answer line of a function value; `-` for a scope
/// without facts.
fn written_scope(source: &str) -> String {
    let c = &mut context(Limits::new());
    let request = Request::new("fexpr", "", "x").with_operand("scope", source);
    let line = serialize(&execute(&request, c), c).unwrap();
    let line = String::from_utf8(line).unwrap();
    let fields: Vec<&str> = line.trim_end_matches('\n').split('\t').collect();
    assert_eq!(
        (fields.len(), fields[0]),
        (8, "answer"),
        "{source:?} gives {line:?}"
    );
    fields[7].to_owned()
}

/// Asserts that the library writes the scope of `source`, whose masks are
/// `masks`, as its canonical text, and that this text reads back as the scope.
fn assert_scope_reads_back(source: &str, scope: &Assumptions, masks: &Masks) {
    let text = written_scope(source);
    if scope.is_empty() {
        assert_eq!(text, "-", "{source:?}");
        return;
    }
    assert_eq!(text, canonical_scope_text(masks), "{source:?}");
    let read = parse_scope(&text, &mut context(Limits::new()))
        .unwrap_or_else(|error| panic!("{text:?} of {source:?} does not read back: {error}"));
    assert_eq!(&read, scope, "{text:?} of {source:?}");
}

/// Asserts that `result` and `work` are those that the model expects.
fn assert_scope_as_modelled(
    source: &str,
    reading: &ScopeReading,
    result: Result<&Assumptions, &Error>,
    work: u64,
) {
    match (result, &reading.result) {
        (Ok(scope), Ok(masks)) => assert_eq!(scope, &scope_of_masks(masks), "{source:?}"),
        (Err(error), Err((fault, (start, end)))) => assert!(
            error.kind() == ErrorKind::Fault(*fault) && error.span() == Span::new(*start, *end),
            "{source:?}: the model expects {fault:?} at {start}..{end}, not {error}"
        ),
        (result, expected) => {
            panic!("{source:?}: the model expects {expected:?}, not {result:?}")
        }
    }
    assert_eq!(work, reading.work, "{source:?}: the work");
}

/// An input of `parse_scope`, the masks of the symbols of its scope or its
/// fault, and its work.
type ScopeExample = (
    &'static str,
    Result<&'static [(&'static str, u8)], ScopeFault>,
    u64,
);

/// Inputs with `&` and `!`, admitted and rejected, and inputs next to them
/// that have neither or fail before either.
const SCOPE_EXAMPLES: [ScopeExample; 48] = [
    ("x: real&positive", Ok(&[("x", 10)]), 25),
    ("x: real & positive", Ok(&[("x", 10)]), 27),
    ("x: real&!integer", Ok(&[("x", 24)]), 25),
    ("x: complex&!real", Ok(&[("x", 32)]), 25),
    ("x: !real", Ok(&[("x", 32)]), 13),
    ("x: ! real", Ok(&[("x", 32)]), 14),
    ("x: real&real", Ok(&[("x", 31)]), 21),
    ("x: !real&!real", Ok(&[("x", 32)]), 23),
    (
        "x: real&!real",
        Err((FaultKind::ContradictoryAssumptions, (0, 13))),
        22,
    ),
    (
        "x: real&!real&positive",
        Err((FaultKind::ContradictoryAssumptions, (0, 13))),
        32,
    ),
    (
        "x: real, x: !real",
        Err((FaultKind::ContradictoryAssumptions, (9, 17))),
        26,
    ),
    (
        "x: !complex",
        Err((FaultKind::ContradictoryAssumptions, (0, 11))),
        16,
    ),
    ("x: !zero", Ok(&[("x", 62)]), 13),
    ("x: !nonzero", Ok(&[("x", 1)]), 16),
    ("x: !real, x: complex", Ok(&[("x", 32)]), 29),
    ("x: real, y: !integer", Ok(&[("x", 31), ("y", 56)]), 29),
    ("x: !!real", Err((FaultKind::Syntax, (4, 5))), 5),
    ("x: ! !real", Err((FaultKind::Syntax, (5, 6))), 6),
    ("x: !", Err((FaultKind::Syntax, (4, 4))), 5),
    ("x: !prime", Err((FaultKind::Syntax, (4, 9))), 9),
    ("x: &real", Err((FaultKind::Syntax, (3, 4))), 4),
    ("x: real&", Err((FaultKind::Syntax, (8, 8))), 10),
    ("x: real&!", Err((FaultKind::Syntax, (9, 9))), 11),
    ("x: real&&positive", Err((FaultKind::Syntax, (8, 9))), 10),
    ("x: !&real", Err((FaultKind::Syntax, (4, 5))), 5),
    ("x: real&,y: real", Err((FaultKind::Syntax, (8, 9))), 10),
    ("x: real&y: real", Err((FaultKind::Syntax, (8, 9))), 10),
    ("x: real&prime", Err((FaultKind::Syntax, (8, 13))), 14),
    ("x: real!", Err((FaultKind::Syntax, (7, 8))), 9),
    ("x: real!positive", Err((FaultKind::Syntax, (7, 8))), 9),
    ("!x: real", Err((FaultKind::Syntax, (0, 1))), 1),
    ("  !", Err((FaultKind::Syntax, (2, 3))), 3),
    ("x !: real", Err((FaultKind::Syntax, (2, 3))), 3),
    ("&", Err((FaultKind::Syntax, (0, 1))), 1),
    ("x&: real", Err((FaultKind::Syntax, (1, 2))), 2),
    ("x: !(real)", Err((FaultKind::Syntax, (4, 5))), 5),
    ("x: real&(positive)", Err((FaultKind::Syntax, (8, 9))), 10),
    ("x: !=real", Err((FaultKind::Syntax, (3, 5))), 5),
    ("x: real!=positive", Err((FaultKind::Syntax, (7, 9))), 10),
    ("x: real&!=integer", Err((FaultKind::Syntax, (8, 10))), 11),
    ("x: real|positive", Err((FaultKind::Syntax, (7, 8))), 8),
    ("x: real; y: positive", Err((FaultKind::Syntax, (7, 8))), 8),
    ("x: real,", Err((FaultKind::Syntax, (8, 8))), 10),
    ("x: real: positive", Err((FaultKind::Syntax, (7, 8))), 9),
    ("pi: !real", Err((FaultKind::Unsupported, (0, 2))), 2),
    (
        "x: positive, x: negative, bad!",
        Err((FaultKind::Syntax, (29, 30))),
        32,
    ),
    (
        "x: real&!real, bad!",
        Err((FaultKind::Syntax, (18, 19))),
        21,
    ),
    ("x: !real, ;", Err((FaultKind::Syntax, (10, 11))), 10),
];

#[test]
fn the_scope_model_reads_the_examples() {
    for (source, expected, work) in SCOPE_EXAMPLES {
        let reading = read_scope_model(source);
        let expected = expected.map(|masks| masks.iter().copied().collect::<Masks>());
        assert_eq!(reading.result, expected, "{source:?}");
        assert_eq!(reading.work, work, "{source:?}: the work");
    }
}

#[test]
fn scope_examples_have_their_masks_spans_and_work() {
    for (source, expected, work) in SCOPE_EXAMPLES {
        let c = &mut context(Limits::new());
        match (parse_scope(source, c), expected) {
            (Ok(scope), Ok(masks)) => {
                assert_eq!(scope.len(), masks.len(), "{source:?}");
                for &(name, mask) in masks {
                    assert_eq!(scope_mask(&scope, name), mask, "{source:?}: {name}");
                }
            }
            (Err(error), Err((fault, (start, end)))) => {
                assert_eq!(error.kind(), ErrorKind::Fault(fault), "{source:?}");
                assert_eq!(error.span(), Span::new(start, end), "{source:?}");
            }
            (result, expected) => panic!("{source:?} gives {result:?}, not {expected:?}"),
        }
        assert_eq!(c.work_used(), work, "{source:?}: the work");
    }
}

/// An assumption of an enumerated scope: a symbol, a property, whether it
/// holds, and the text of the last two.
struct ScopeFact {
    name: &'static str,
    property: Property,
    holds: bool,
    literal: String,
}

/// Writes `facts` to `text` with the symbol before every one, separated by
/// commas.
fn write_separate_facts(facts: &[&ScopeFact], text: &mut String) {
    text.clear();
    for (index, fact) in facts.iter().enumerate() {
        text.push_str(if index > 0 { ", " } else { "" });
        text.push_str(fact.name);
        text.push_str(": ");
        text.push_str(&fact.literal);
    }
}

/// Writes `facts` to `text` with every symbol once, in the order in which they
/// first occur, before the conjunction of its literals.
fn write_joined_facts(facts: &[&ScopeFact], text: &mut String) {
    text.clear();
    for (index, first) in facts.iter().enumerate() {
        if facts[..index].iter().any(|fact| fact.name == first.name) {
            continue;
        }
        text.push_str(if index > 0 { ", " } else { "" });
        text.push_str(first.name);
        text.push_str(": ");
        text.push_str(&first.literal);
        for fact in facts[index + 1..]
            .iter()
            .filter(|fact| fact.name == first.name)
        {
            text.push('&');
            text.push_str(&fact.literal);
        }
    }
}

/// The enumeration of scopes: its context, the text in use, the number of
/// lists and of those without a contradiction, and the masks of `x` and `y` in
/// the different scopes.
struct Enumeration {
    context: Context,
    text: String,
    lists: u64,
    consistent: u64,
    different: BTreeSet<[u8; 2]>,
}

/// The scope of a list of facts, or nothing for a contradiction.
type Made = Option<Assumptions>;

impl Enumeration {
    /// The scope that `Assumptions::with` makes of `made` and `fact`.
    fn with(&mut self, made: &Made, fact: &ScopeFact) -> Made {
        let next = made
            .as_ref()?
            .with(fact.name, fact.property, fact.holds, &mut self.context);
        if let Err(error) = &next {
            assert_eq!(
                error.kind(),
                ErrorKind::Fault(FaultKind::ContradictoryAssumptions)
            );
        }
        next.ok()
    }

    /// Reads `facts` in the ways of writing them that `write` lists: each
    /// gives the scope `made`, or fails with a contradiction when there is
    /// none, with the span and the work of the model. The first text of every
    /// different scope is written by the library and read back.
    fn check(
        &mut self,
        facts: &[&ScopeFact],
        made: &Made,
        write: &[fn(&[&ScopeFact], &mut String)],
    ) {
        self.lists += 1;
        self.consistent += u64::from(made.is_some());
        for write in write {
            write(facts, &mut self.text);
            let source = self.text.as_str();
            let before = self.context.work_used();
            let result = parse_scope(source, &mut self.context);
            let work = self.context.work_used() - before;
            let reading = read_scope_model(source);
            match (&result, made, &reading.result) {
                (Ok(scope), Some(made), Ok(masks)) => {
                    assert_eq!(scope, made, "{source:?}");
                    let mask = |name: &str| masks.get(name).copied().unwrap_or(ALL_CLASSES);
                    if self.different.insert([mask("x"), mask("y")]) {
                        assert_scope_reads_back(source, scope, masks);
                    }
                }
                (Err(error), None, Err((fault, (start, end)))) => {
                    assert_eq!(*fault, FaultKind::ContradictoryAssumptions, "{source:?}");
                    assert_eq!(error.kind(), ErrorKind::Fault(*fault), "{source:?}");
                    assert_eq!(error.span(), Span::new(*start, *end), "{source:?}");
                }
                (result, made, expected) => panic!(
                    "{source:?} gives {result:?}, its facts {made:?}, the model {expected:?}"
                ),
            }
            assert_eq!(work, reading.work, "{source:?}: the work");
        }
    }
}

/// Every list of one to three facts over the symbols `x` and `y` and the nine
/// properties, each with and without `!`. A list of three is read as it is
/// when its third fact is about `x`; the others are those lists with the two
/// symbols exchanged. So there are $36 + 36^2 + 36^2 \cdot 18$ lists. Those of
/// one and two facts are read with commas and with `&`, and those of three in
/// one of the two ways, which alternate with the second and the third fact.
#[test]
fn scopes_of_up_to_three_facts_read_as_their_facts_and_read_back() {
    let mut facts = Vec::new();
    for name in ["x", "y"] {
        for holds in [true, false] {
            facts.extend(Property::ALL.map(|property| {
                let mut literal = String::new();
                write_scope_literal(&mut literal, property, holds);
                ScopeFact {
                    name,
                    property,
                    holds,
                    literal,
                }
            }));
        }
    }
    let both: [fn(&[&ScopeFact], &mut String); 2] = [write_separate_facts, write_joined_facts];
    let mut enumeration = Enumeration {
        context: context(generous()),
        text: String::new(),
        lists: 0,
        consistent: 0,
        different: BTreeSet::new(),
    };
    for first in &facts {
        let one = enumeration.with(&Some(Assumptions::new()), first);
        enumeration.check(&[first], &one, &both);
        for (index, second) in facts.iter().enumerate() {
            let two = enumeration.with(&one, second);
            enumeration.check(&[first, second], &two, &both);
            for (last, third) in facts.iter().filter(|fact| fact.name == "x").enumerate() {
                let three = enumeration.with(&two, third);
                let way = (index + last) % 2;
                enumeration.check(&[first, second, third], &three, &both[way..=way]);
            }
        }
    }
    assert_eq!(
        (
            enumeration.lists,
            enumeration.consistent,
            enumeration.different.len()
        ),
        (24_660, 15_098, 585)
    );
}
