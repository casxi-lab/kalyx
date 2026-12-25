//! The parser: the single grammar with its precedence and associativity, the
//! decimal literals, the three limits of the parser with their spans, deep
//! input on a small stack, function-call syntax, the reserved names and the
//! command words, the vectors of `vectors/r02.tsv` that the parser decides,
//! strict evaluation through the term core, the spans of errors and the order
//! of failures, the display text read back, the charges and the signs of an
//! assumption scope. The rules are those of `docs/semantics.md` and
//! `docs/components/syntax/contract.md`.

#![allow(
    clippy::expect_used,
    clippy::unwrap_used,
    reason = "the helpers of the tests unwrap their results, as the tests do"
)]

use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering as AtomicOrdering};

use kalyx::assumptions::{Assumptions, Property};
use kalyx::context::{CancelFlag, CancelProbe, Clock, Storage};
use kalyx::number::{Integer, Rational};
use kalyx::syntax::{parse, parse_binding, parse_condition, parse_scope};
use kalyx::term::{Term, TermKind};
use kalyx::{
    Context, Error, ErrorKind, FaultKind, LimitAmount, LimitField, LimitId, LimitScope, Limits,
    Span,
};

const VECTORS: &str = include_str!("../vectors/r02.tsv");

// ---------------------------------------------------------------------------
// Helpers

fn context(limits: Limits) -> Context {
    Context::new(limits, CancelFlag::new())
}

fn default_context() -> Context {
    context(Limits::new())
}

/// The display text of the term of `source` under the default limits.
fn shown(source: &str) -> String {
    let c = &mut default_context();
    let term = parse(source, c).expect(source);
    term.display(c).unwrap()
}

/// The error of `source` under `limits`.
fn failure(source: &str, limits: Limits) -> Error {
    parse(source, &mut context(limits)).expect_err(source)
}

/// The error of `source` under the default limits.
fn default_failure(source: &str) -> Error {
    failure(source, Limits::new())
}

fn span(start: usize, end: usize) -> Option<Span> {
    Some(Span::new(start, end).unwrap())
}

fn assert_fault(error: &Error, fault: FaultKind, start: usize, end: usize) {
    assert_eq!(error.kind(), ErrorKind::Fault(fault), "{error}");
    assert_eq!(error.span(), span(start, end), "{error}");
}

fn assert_limit(error: &Error, field: LimitField, start: usize, end: usize) {
    assert_eq!(error.kind(), ErrorKind::ResourceLimit, "{error}");
    assert_eq!(
        error.exceeded().unwrap().id(),
        &LimitId::Field(field),
        "{error}"
    );
    assert_eq!(error.span(), span(start, end), "{error}");
}

/// Runs `test` on a thread with a stack of 2 MiB.
fn on_small_stack(test: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(2 << 20)
        .spawn(test)
        .unwrap()
        .join()
        .unwrap();
}

/// `levels` pairs of parentheses around the literal `1`.
fn nested(levels: usize) -> String {
    format!("{}1{}", "(".repeat(levels), ")".repeat(levels))
}

/// One case of the vector file: its seven columns.
struct Case<'a> {
    id: &'a str,
    operation: &'a str,
    input: &'a str,
    result: &'a str,
    answer: &'a str,
    limits: &'a str,
}

/// The cases of `vectors/r02.tsv`, in their order, after the header row.
fn cases() -> Vec<Case<'static>> {
    VECTORS
        .lines()
        .skip(1)
        .map(|line| {
            let columns: Vec<&str> = line.split('\t').collect();
            let columns: [&str; 7] = columns.try_into().expect(line);
            let [id, operation, _variable, input, result, answer, limits] = columns;
            Case {
                id,
                operation,
                input,
                result,
                answer,
                limits,
            }
        })
        .collect()
}

/// The case `id` of the vector file.
fn case(id: &str) -> Case<'static> {
    cases().into_iter().find(|case| case.id == id).expect(id)
}

/// The limits of a case: the defaults, with the `field=value` settings of its
/// `limits` column.
fn case_limits(case: &Case<'_>) -> Limits {
    let mut limits = Limits::new();
    if case.limits == "-" {
        return limits;
    }
    for setting in case.limits.split(';') {
        let (field, value) = setting.split_once('=').unwrap();
        let value: u64 = value.parse().unwrap();
        limits = match field {
            "max_depth" => limits.with_max_depth(value),
            "max_exponent" => limits.with_max_exponent(value),
            _ => {
                assert_eq!(field, "max_integer_bits", "a limit these tests set");
                limits.with_max_integer_bits(value)
            }
        };
    }
    limits
}

/// The work that `step` charges to a fresh context under the default limits.
fn work_of(step: impl FnOnce(&mut Context)) -> u64 {
    let c = &mut default_context();
    step(c);
    c.work_used()
}

/// The work that parsing `source` charges under the default limits.
fn parse_work(source: &str) -> u64 {
    work_of(|c| drop(parse(source, c).unwrap()))
}

fn number(value: i64, c: &mut Context) -> Term {
    Term::number(Rational::from(value), c).unwrap()
}

fn symbol(name: &str, c: &mut Context) -> Term {
    Term::symbol(name, c).unwrap()
}

// ---------------------------------------------------------------------------
// The grammar

// The first five cases of `vectors/r02.tsv` are the five evaluations of the
// workloads fixture; each parses, under its limits, into the number of its
// answer column, and the answer itself parses into the same term.
#[test]
fn the_first_five_eval_vectors_parse_to_their_answers() {
    let all = cases();
    let ids: Vec<&str> = all[..5].iter().map(|case| case.id).collect();
    assert_eq!(
        ids,
        [
            "rational_sum",
            "exact_decimal",
            "wide_integer",
            "negative_power",
            "precedence"
        ]
    );
    for case in &all[..5] {
        assert_eq!((case.operation, case.result), ("eval", "ok"), "{}", case.id);
        let c = &mut context(case_limits(case));
        let term = parse(case.input, c).unwrap();
        assert_eq!(term.kind(), TermKind::Number, "{}", case.id);
        assert_eq!(term.display(c).unwrap(), case.answer, "{}", case.id);
        let answer = parse(case.answer, c).unwrap();
        assert!(term.equals(&answer, c).unwrap(), "{}", case.id);
    }
    assert_eq!(shown("-2^2 + 2^3^2"), "508");
}

// `^` binds tightest and is right-associative; a unary minus binds less
// tightly than `^` and more tightly than `*` and `/`; `*`, `/`, `+` and `-`
// are left-associative.
#[test]
fn precedence_and_associativity_follow_the_grammar() {
    for (source, expected) in [
        ("(1+2)*3", "9"),
        ("2^3^2", "512"),
        ("(2^3)^2", "64"),
        ("-2^2", "-4"),
        ("(-2)^2", "4"),
        ("8/4/2", "1"),
        ("8/(4/2)", "4"),
        ("5-2-1", "2"),
        ("5-(2-1)", "4"),
        ("2+3*4", "14"),
        ("(2+3)*4", "20"),
        ("2*3^2", "18"),
        ("-3^2*2", "-18"),
        ("2/3*3", "2"),
        ("1/2/2", "1/4"),
        ("10-(2-(7-3))", "12"),
        ("(1/2)/(3/4)", "2/3"),
        ("-(2+3)*(-7+1)", "30"),
    ] {
        assert_eq!(shown(source), expected, "{source}");
    }
}

// A unary minus may start every operand: after a binary operator, after `(`,
// after another unary minus and after `^`, whose exponent is a unary
// expression, so `2^-2` is $2^{-2}$ and `2^-1^2` is $2^{-(1^2)}$.
#[test]
fn a_unary_minus_may_start_every_operand() {
    for (source, expected) in [
        ("2*-3+4", "-2"),
        ("1--1", "2"),
        ("--2", "2"),
        ("2^-2", "1/4"),
        ("-2^-2", "-1/4"),
        ("2^-1^2", "1/2"),
        ("2^--1", "2"),
        ("-x*y", "-x*y"),
        ("x*-y", "-x*y"),
        ("x/-y", "-x*y^(-1)"),
        ("x^-1", "x^(-1)"),
        ("-(x + y)", "-x - y"),
        (" 001.2500 / -0.50 ", "-5/2"),
    ] {
        assert_eq!(shown(source), expected, "{source}");
    }
}

// Whitespace is space, tab, line feed, form feed and carriage return; it
// separates tokens and means nothing else.
#[test]
fn whitespace_separates_tokens() {
    assert_eq!(shown("\t1 +\r\n2\x0c"), "3");
    assert_eq!(shown(" x_1  *  y "), "x_1*y");
    assert_fault(&default_failure("1\x0b+2"), FaultKind::Syntax, 1, 2);
}

// ---------------------------------------------------------------------------
// Number literals

// `1.5` is read exactly by the decimal literal function of the exact
// numbers: the same value as `Rational::parse_decimal`, the same bound of 4
// bits per digit against `max_integer_bits`, with the span of the literal.
#[test]
fn decimal_literals_are_read_by_the_literal_function() {
    let c = &mut default_context();
    let term = parse("1.5", c).unwrap();
    assert_eq!(term.display(c).unwrap(), "3/2");
    assert_eq!(
        term.as_number(),
        Some(&Rational::parse_decimal("1.5", c).unwrap())
    );
    let term = parse("001.2500", c).unwrap();
    assert_eq!(term.as_number().unwrap().to_string(), "5/4");
    assert_eq!(shown("0.1 + 0.2"), "3/10");
    // Two digits need 8 bits, one more than 7.
    let narrow = Limits::new().with_max_integer_bits(7);
    let error = failure("x + 1.5", narrow);
    assert_limit(&error, LimitField::IntegerBits, 4, 7);
    assert_eq!(error.exceeded().unwrap().amount(), LimitAmount::Required(8));
    let literal = Rational::parse_decimal("1.5", &mut context(narrow)).unwrap_err();
    assert_eq!(literal.exceeded(), error.exceeded());
}

// `.5`, `1.` and `1e-3` are syntax errors with the span of the offending
// character, or an empty span at the end of the literal; a number literal is
// the whole run of letters, digits, `_` and points that follows a digit, so
// `2x` and `1e3` are one invalid literal, never two operands.
#[test]
fn incomplete_and_scientific_literals_are_syntax_errors() {
    assert_fault(&default_failure(".5"), FaultKind::Syntax, 0, 1);
    assert_fault(&default_failure("1."), FaultKind::Syntax, 2, 2);
    assert_fault(&default_failure("1e-3"), FaultKind::Syntax, 1, 2);
    for (source, start, end) in [
        ("x + .5", 4, 5),
        ("1. + x", 2, 2),
        ("1e3", 1, 2),
        ("2x", 1, 2),
        ("2.5x", 3, 4),
        ("0x10", 1, 2),
        ("1_000", 1, 2),
        ("1.2.3", 3, 4),
        (".", 0, 1),
    ] {
        assert_fault(&default_failure(source), FaultKind::Syntax, start, end);
    }
}

// ---------------------------------------------------------------------------
// The limits of the parser

// The length of the source is checked against `max_input_bytes` before any
// byte is read: the error has the span of the whole source, and nothing is
// charged.
#[test]
fn input_bytes_are_checked_before_any_byte_is_read() {
    let limits = Limits::new().with_max_input_bytes(3);
    assert_eq!(
        parse("123", &mut context(limits))
            .unwrap()
            .display(&mut default_context())
            .unwrap(),
        "123"
    );
    let c = &mut context(limits);
    let error = parse("1234", c).unwrap_err();
    assert_limit(&error, LimitField::InputBytes, 0, 4);
    let exceeded = error.exceeded().unwrap();
    assert_eq!(exceeded.allowed(), 3);
    assert_eq!(exceeded.amount(), LimitAmount::Required(4));
    assert_eq!(exceeded.scope(), None);
    assert_eq!(c.work_used(), 0);
    // The limit comes before every syntax error.
    assert_limit(&failure("1+$$", limits), LimitField::InputBytes, 0, 4);
}

// Each syntax node, a number, an identifier, a unary minus, a power and each
// binary operator, is checked with `check_storage` at scope `Value` as the
// count of nodes so far; parentheses add none, and the open frames and the
// reserved temporaries count as well.
#[test]
fn syntax_nodes_are_checked_against_max_nodes() {
    let fits = Limits::new().with_max_nodes(3);
    assert_eq!(shown_under("1+2", fits), "3");
    let error = failure("1+2", Limits::new().with_max_nodes(2));
    assert_limit(&error, LimitField::Nodes, 0, 3);
    let exceeded = error.exceeded().unwrap();
    assert_eq!(exceeded.scope(), Some(LimitScope::Value));
    assert_eq!(exceeded.allowed(), 2);
    assert_eq!(exceeded.amount(), LimitAmount::Required(3));
    // The rejected node is not charged: the four tokens 4, the two digits 2
    // and the two nodes that fit 2.
    let c = &mut context(Limits::new().with_max_nodes(2));
    assert!(parse("1+2", c).is_err());
    assert_eq!(c.work_used(), 4 + 2 + 2);
    // A syntax node costs no logical bytes: eleven syntax nodes fit under the
    // least `max_storage_bytes` that admits the number 1.
    let least = (0..)
        .find(|&k| parse("1", &mut context(Limits::new().with_max_storage_bytes(k))).is_ok())
        .unwrap();
    let limits = Limits::new().with_max_storage_bytes(least);
    assert!(parse("1*1*1*1*1*1", &mut context(limits)).is_ok());
    // A temporary of one node leaves room for two syntax nodes.
    let c = &mut context(fits);
    let reserved = c.reserve(Storage::new(1, 0)).unwrap();
    assert_limit(&parse("1+2", c).unwrap_err(), LimitField::Nodes, 0, 3);
    c.release(reserved);
    assert!(parse("1+2", c).is_ok());
    // The term of `1+1+1+1` has one node and its syntax tree seven, so the
    // parser rejects it; parentheses and spaces add no node.
    let error = failure("1+1+1+1", Limits::new().with_max_nodes(6));
    assert_limit(&error, LimitField::Nodes, 0, 7);
    for (source, nodes) in [
        ("((x))", 1),
        ("-x", 2),
        ("(1 + 2) * x", 5),
        ("0*(1/0)", 5),
        ("2^-3", 4),
        ("1+1+1+1", 7),
    ] {
        let limits = Limits::new().with_max_nodes(nodes);
        let tight = Limits::new().with_max_nodes(nodes - 1);
        assert!(
            !matches!(parse(source, &mut context(limits)), Err(ref e) if e.kind() == ErrorKind::ResourceLimit),
            "{source}"
        );
        assert_eq!(
            failure(source, tight).exceeded().unwrap().id(),
            &LimitId::Field(LimitField::Nodes),
            "{source}"
        );
    }
}

/// The display text of the term of `source` under `limits`.
fn shown_under(source: &str, limits: Limits) -> String {
    let c = &mut context(limits);
    let term = parse(source, c).unwrap();
    term.display(&mut default_context()).unwrap()
}

// The level of every operand is compared with `max_depth` before it is read:
// the whole input is at level 1, and the contents of parentheses, the
// operand of a unary minus, the exponent of a power and every operand of a
// chain after its first are one level deeper. The error has the span of the
// token that opens the level beyond the limit. The terms of these inputs are
// numbers, so only the parser limits their depth.
#[test]
fn the_syntax_depth_is_checked_against_max_depth() {
    for (source, depth) in [
        ("1", 1),
        ("(1)", 2),
        ("-1", 2),
        ("1+2+3+4", 2),
        ("1*2+3", 2),
        ("1+2*3", 3),
        ("2^3^2", 3),
        ("-2^2", 3),
        ("2^-1", 3),
        ("((((1))))", 5),
        ("2*(3+4)", 4),
        ("1+(1+(1))", 5),
    ] {
        let limits = Limits::new().with_max_depth(depth);
        assert!(parse(source, &mut context(limits)).is_ok(), "{source}");
        let error = failure(source, Limits::new().with_max_depth(depth - 1));
        assert_eq!(error.kind(), ErrorKind::ResourceLimit, "{source}: {error}");
        let exceeded = error.exceeded().unwrap();
        assert_eq!(
            exceeded.id(),
            &LimitId::Field(LimitField::Depth),
            "{source}"
        );
        assert_eq!(exceeded.allowed(), depth - 1, "{source}");
        assert_eq!(exceeded.amount(), LimitAmount::Required(depth), "{source}");
    }
    // 127 pairs of parentheses fit the default limit of 128; the 128th `(`
    // opens level 129.
    assert!(parse(&nested(127), &mut default_context()).is_ok());
    let error = default_failure(&nested(128));
    assert_limit(&error, LimitField::Depth, 127, 128);
    assert_limit(
        &failure("x", Limits::new().with_max_depth(0)),
        LimitField::Depth,
        0,
        1,
    );
    assert_limit(
        &failure("1+-2", Limits::new().with_max_depth(2)),
        LimitField::Depth,
        2,
        3,
    );
    assert_limit(
        &failure("x^y^z", Limits::new().with_max_depth(2)),
        LimitField::Depth,
        3,
        4,
    );
}

// 20,000 nested parentheses parse on a thread with a stack of 2 MiB: with
// `max_depth` raised above their depth they give the number 1, and under the
// default limits they fail with `ResourceLimit` at the 128th `(`. The parser
// and the builder keep their state on the heap, so the builder also hands a
// deep term to the term core on that stack.
#[test]
fn twenty_thousand_nested_parentheses_on_a_2_mib_stack() {
    on_small_stack(|| {
        let source = nested(20_000);
        let c = &mut context(Limits::new().with_max_depth(20_001));
        let term = parse(&source, c).unwrap();
        assert_eq!(term.display(c).unwrap(), "1");
        let error = default_failure(&source);
        assert_limit(&error, LimitField::Depth, 127, 128);
        // Unary minus signs nest as deeply, with one node each.
        let minus = format!("{}1", "-".repeat(20_000));
        let wide = Limits::new()
            .with_max_depth(20_001)
            .with_max_nodes(20_001)
            .with_max_work(u64::MAX);
        let c = &mut context(wide);
        assert_eq!(parse(&minus, c).unwrap().display(c).unwrap(), "1");
        // `x*(y+x*(y+...x...))` with 10,000 products nested in sums has the
        // syntax depth 30,001 and builds a term of depth 20,001.
        let deep = format!("{}x{}", "x*(y+".repeat(10_000), ")".repeat(10_000));
        let limits = Limits::new()
            .with_max_depth(30_001)
            .with_max_nodes(1 << 20)
            .with_max_storage_bytes(1 << 30)
            .with_max_work(u64::MAX);
        let c = &mut context(limits);
        let term = parse(&deep, c).unwrap();
        assert_eq!((term.depth(), term.size()), (20_001, 40_001));
        let error = failure(&deep, limits.with_max_depth(30_000));
        assert_limit(&error, LimitField::Depth, 49_999, 50_000);
    });
}

// ---------------------------------------------------------------------------
// Function-call syntax, reserved names and command words

// An unknown identifier followed by `(`, with or without whitespace between
// them, fails with `Syntax` and the span of the head name alone; registered
// functions such as `sin` parse as calls.
#[test]
fn function_call_syntax_is_unsupported() {
    for (source, start, end) in [
        ("f(x)", 0, 1),
        ("f (x)", 0, 1),
        ("max(x, y)", 0, 3),
        ("2*g(x)", 2, 3),
        ("diff(x^2)", 0, 4),
        ("f(", 0, 1),
    ] {
        assert_fault(&default_failure(source), FaultKind::Syntax, start, end);
    }
    assert_eq!(shown("sin(1)"), "sin(1)");
    // A number or a parenthesis before `(` is juxtaposition, not a call.
    assert_fault(&default_failure("2(x)"), FaultKind::Syntax, 1, 2);
    assert_fault(&default_failure("(f)(x)"), FaultKind::Syntax, 3, 4);
}

// `pi` and `i` are named constants, `undefined` fails with `OutsideDomain`
// when evaluated, calling any of them fails with `Syntax` at the head name,
// and using any of them in a symbol-name slot fails with `Unsupported`. Names
// that only resemble them are symbols.
#[test]
fn reserved_names_are_unsupported() {
    for (source, expected) in [
        ("pi", "pi"),
        ("i", "i"),
        ("2*pi", "2*pi"),
        ("x + i*y", "x + i*y"),
    ] {
        assert_eq!(shown(source), expected, "{source}");
    }
    assert_fault(
        &default_failure("undefined"),
        FaultKind::OutsideDomain,
        0,
        9,
    );
    assert_fault(&default_failure("pi(2)"), FaultKind::Syntax, 0, 2);
    for (source, start, end) in [
        ("derivative(x, pi, 1)", 14, 16),
        ("derivative(x, i, 1)", 14, 15),
        ("derivative(x, undefined, 1)", 14, 23),
    ] {
        assert_fault(&default_failure(source), FaultKind::Unsupported, start, end);
    }
    for name in ["Pi", "ii", "pi2", "_pi", "I", "undefined_"] {
        assert_eq!(shown(name), name);
    }
}

// The grammar has no command words: a word such as `eval`, `expand` or
// `diff` inside an expression is an identifier like any other.
#[test]
fn command_words_are_ordinary_names() {
    for word in ["eval", "expand", "diff", "simplify", "solve"] {
        let c = &mut default_context();
        let term = parse(word, c).unwrap();
        assert_eq!(term.as_symbol(), Some(word));
    }
    assert_eq!(shown("expand + diff*eval"), "expand + diff*eval");
    assert_fault(&default_failure("expand x"), FaultKind::Syntax, 7, 8);
}

// The three depth cases of `vectors/r02.tsv`, under their limits: 63
// right-nested sums parse under the default limits, 64 fail at
// `max_depth=32`, and 192 nested parentheses fail at `max_depth=128`.
#[test]
fn the_depth_vectors_of_r02() {
    let fits = case("right_nested_63");
    assert_eq!(fits.result, "ok");
    let c = &mut context(case_limits(&fits));
    let term = parse(fits.input, c).unwrap();
    assert_eq!(term.display(c).unwrap(), fits.answer);
    for id in ["right_depth_limit_1", "depth_limit_1"] {
        let deep = case(id);
        assert_eq!(deep.result, "ResourceLimit", "{id}");
        let error = failure(deep.input, case_limits(&deep));
        assert_eq!(error.kind(), ErrorKind::ResourceLimit, "{id}");
        assert_eq!(
            error.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::Depth),
            "{id}"
        );
        assert!(error.span().is_some(), "{id}");
    }
    // The first `(` whose contents exceed the limit: the 16th of the right
    // nesting, at byte 47, where the levels grow by two per `(`, and the
    // 128th of the parentheses alone.
    let error = failure(
        case("right_depth_limit_1").input,
        Limits::new().with_max_depth(32),
    );
    assert_limit(&error, LimitField::Depth, 47, 48);
    let error = failure(
        case("depth_limit_1").input,
        Limits::new().with_max_depth(128),
    );
    assert_limit(&error, LimitField::Depth, 127, 128);
}

// The error cases of `vectors/r02.tsv` that the parser decides, besides the
// depth cases, with the span of the offending text: a malformed literal, the
// division of `0*(1/0)`, the exponent of `2^(1/2)`, the 4097 bits of
// $2^{4096}$, and the exponent 257 of the expansion `degree_limit_1`, which
// fails as its input is read.
#[test]
fn the_error_vectors_of_r02() {
    for (id, fault, start, end) in [
        ("invalid_syntax_1", FaultKind::Syntax, 3, 4),
        ("zero_division_1", FaultKind::DivisionByZero, 3, 6),
        ("fractional_power_1", FaultKind::NonIntegerExponent, 2, 7),
    ] {
        let case = case(id);
        assert_eq!(
            case.result,
            format!("{fault:?}"),
            "{id}: the result kind of the vector"
        );
        assert_fault(&failure(case.input, case_limits(&case)), fault, start, end);
    }
    for (id, field, start, end) in [
        ("bit_limit_1", LimitField::IntegerBits, 0, 6),
        ("degree_limit_1", LimitField::Exponent, 2, 5),
    ] {
        let case = case(id);
        assert_eq!(case.result, "ResourceLimit", "{id}");
        assert_limit(&failure(case.input, case_limits(&case)), field, start, end);
    }
}

// Every evaluation of `vectors/r02.tsv` is decided by the parser alone:
// under its limits, an `ok` case parses into the number of its answer, and
// every other case fails with the kind of its result column.
#[test]
fn every_evaluation_of_r02_is_decided_by_the_parser() {
    let evaluations: Vec<Case<'static>> = cases()
        .into_iter()
        .filter(|case| case.operation == "eval")
        .collect();
    assert_eq!(evaluations.len(), 31);
    for case in &evaluations {
        let c = &mut context(case_limits(case));
        match parse(case.input, c) {
            Ok(term) => {
                assert_eq!(case.result, "ok", "{}", case.id);
                assert_eq!(term.kind(), TermKind::Number, "{}", case.id);
                assert_eq!(term.display(c).unwrap(), case.answer, "{}", case.id);
            }
            Err(error) => {
                let kind = match error.kind() {
                    ErrorKind::Fault(fault) => format!("{fault:?}"),
                    other => format!("{other:?}"),
                };
                assert_eq!(kind, case.result, "{}: {error}", case.id);
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Spans

// Syntax errors carry the span of the offending token, and an empty span at
// the end when the input ends too early; a character outside the syntax is
// spanned whole.
#[test]
fn syntax_errors_carry_the_span_of_their_text() {
    for (source, start, end) in [
        ("", 0, 0),
        ("   ", 3, 3),
        ("()", 1, 2),
        ("1+", 2, 2),
        ("(1+2", 4, 4),
        ("1+2)", 3, 4),
        ("1 2", 2, 3),
        ("2 x", 2, 3),
        ("x y", 2, 3),
        ("x.5", 1, 3),
        ("(1)(2)", 3, 4),
        ("1+λ", 2, 4),
        ("λ", 0, 2),
        ("x=1", 1, 2),
        ("1/**2", 2, 3),
        ("+1", 0, 1),
        ("1++2", 2, 3),
        ("2^", 2, 2),
        ("2^*3", 2, 3),
        ("x,y", 1, 2),
        ("1×2", 1, 3),
    ] {
        let error = default_failure(source);
        assert_fault(&error, FaultKind::Syntax, start, end);
        assert!(source.is_char_boundary(start) && source.is_char_boundary(end));
    }
}

// An input that breaks two rules fails with the first failure in reading
// order: an identifier in value position reads the token after it to detect a
// call before its node is checked; a reserved name in a symbol-name slot fails
// before the token after it is read; and a token that starts an operand right
// after a complete operand fails at once with `Syntax`.
#[test]
fn failures_come_in_reading_order() {
    for (source, start, end) in [
        ("pi(x)", 0, 2),
        ("pi (x)", 0, 2),
        ("pi$", 2, 3),
        ("pi 1.", 3, 5),
        ("f(", 0, 1),
    ] {
        assert_fault(&default_failure(source), FaultKind::Syntax, start, end);
    }
    assert_fault(
        &default_failure("derivative(x, pi$)"),
        FaultKind::Unsupported,
        14,
        16,
    );
    for (source, start, end) in [
        ("1 pi", 2, 4),
        ("1 f(x)", 2, 3),
        ("x f(1)", 2, 3),
        ("1 2x", 2, 4),
    ] {
        assert_fault(&default_failure(source), FaultKind::Syntax, start, end);
    }
    let none = Limits::new().with_max_nodes(0);
    assert_fault(&failure("x$", none), FaultKind::Syntax, 1, 2);
    assert_fault(&failure("x(", none), FaultKind::Syntax, 0, 1);
    assert_limit(&failure("1$", none), LimitField::Nodes, 0, 1);
}

// An error of the term core gets the span of the syntax node whose term
// failed; an error of an exponent the span of the exponent with its
// parentheses.
#[test]
fn errors_of_the_term_core_carry_the_span_of_their_node() {
    // The exponent beyond `max_exponent`, and beyond the width of a `u64`.
    let error = default_failure("x^5000");
    assert_limit(&error, LimitField::Exponent, 2, 6);
    assert_eq!(
        error.exceeded().unwrap().amount(),
        LimitAmount::Required(5000)
    );
    let error = default_failure("x^(2^70)");
    assert_limit(&error, LimitField::Exponent, 2, 8);
    assert_eq!(
        error.exceeded().unwrap().amount(),
        LimitAmount::Bound(u64::MAX)
    );
    // The product of two exponents, and the bits of a power of a number.
    assert_limit(&default_failure("(x^2)^3000"), LimitField::Exponent, 0, 10);
    assert_limit(
        &default_failure("1 + 2^4096"),
        LimitField::IntegerBits,
        4,
        10,
    );
    // A product that the term core builds larger and deeper than its syntax:
    // $x y^{-1}$ has four nodes and the depth 3, and its chain the span of
    // `x/y`, not that of the whole sum.
    let limits = Limits::new().with_max_nodes(3);
    assert_limit(&failure("x/y", limits), LimitField::Nodes, 0, 3);
    let limits = Limits::new().with_max_depth(2);
    assert_limit(&failure("x/y + 1", limits), LimitField::Depth, 0, 3);
    assert_limit(&failure("x*y + z", limits), LimitField::Depth, 0, 7);
    // An exhausted budget, at the charge where it runs out.
    let error = failure("x + y", Limits::new().with_max_work(10));
    assert_eq!(error.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        error.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::Work)
    );
    assert!(error.span().is_some());
}

// The exponent of a power is built after its base and must be a number that
// is an integer; it is then an `i64` under the exponent rules of the term
// core.
#[test]
fn exponents_are_integer_constants() {
    for (source, expected) in [
        ("x^(1+1)", "x^2"),
        ("x^-2", "x^(-2)"),
        ("x^(2*3-6)", "1"),
        ("x^(x-x)", "1"),
        ("2^(3^2)", "512"),
        ("(x+y)^2", "(x + y)^2"),
    ] {
        assert_eq!(shown(source), expected, "{source}");
    }
    for (source, start, end) in [
        ("x^y", 2, 3),
        ("x^(1/2)", 2, 7),
        ("x^0.5", 2, 5),
        ("x^(x/x)", 2, 7),
        ("2^(y)^2", 2, 7),
    ] {
        assert_fault(
            &default_failure(source),
            FaultKind::NonIntegerExponent,
            start,
            end,
        );
    }
    // The base is built first, so its division by zero comes before that of
    // the exponent.
    assert_fault(
        &default_failure("(1/0)^(1/0)"),
        FaultKind::DivisionByZero,
        1,
        4,
    );
}

// Numbers are evaluated strictly when their term is built, so an invalid
// numeric subterm fails at once, with the span of its operation.
#[test]
fn numbers_are_evaluated_strictly() {
    for (source, start, end) in [
        ("0*(1/0)", 3, 6),
        ("(1/0)^0", 1, 4),
        ("0^(-1)", 0, 6),
        ("0^-1", 0, 4),
        ("x/0", 0, 3),
        ("x/(x-x)", 0, 7),
        ("x/(0*x^(-1))", 0, 12),
        ("2*x/(1-1)*y", 0, 9),
    ] {
        assert_fault(
            &default_failure(source),
            FaultKind::DivisionByZero,
            start,
            end,
        );
    }
    assert_eq!(shown("0^0"), "1");
    assert_eq!(shown("0^3"), "0");
    assert_eq!(shown("x/x"), "x*x^(-1)");
    assert_eq!(shown("x - x"), "0");
    assert_eq!(shown("0*x^(-1)"), "0*x^(-1)");
    // The operands are built from left to right, each before its operation,
    // and a divisor is inverted before the next operand is built, as in a
    // left-associative reading of the chain.
    for (source, fault, start, end) in [
        ("1/0 + x^y", FaultKind::DivisionByZero, 0, 3),
        ("x^y + 1/0", FaultKind::NonIntegerExponent, 2, 3),
        ("1/0*x^y", FaultKind::DivisionByZero, 0, 3),
        ("x^y*1/0", FaultKind::NonIntegerExponent, 2, 3),
        ("2 - 1/0*x^y", FaultKind::DivisionByZero, 4, 7),
        ("x/(1-1) - y^(1/2)", FaultKind::DivisionByZero, 0, 7),
    ] {
        assert_fault(&default_failure(source), fault, start, end);
    }
    // Every syntax error comes before any term is built.
    assert_fault(&default_failure("1/0 + 1.2.3"), FaultKind::Syntax, 9, 10);
}

// ---------------------------------------------------------------------------
// The display text read back

// Every form of the display grammar of the term core reads back as the same
// term: canonical display text parses into a term whose display is that
// text, byte for byte.
#[test]
fn the_display_of_a_term_reads_back() {
    for text in [
        "-3/4",
        "5",
        "0",
        "x",
        "x^2",
        "x^(-1)",
        "(x + y)^(-2)",
        "(x^(-1))^0",
        "(x^(-1))^(-1)",
        "(-1 + x)^(-1)",
        "x*y",
        "-x*y",
        "-2*x",
        "1/2*x^(-1)*y^(-1)",
        "-z*(x + y)",
        "2*z*(x + y)",
        "3*z*(x + 2/3*y)",
        "4*(x + y)^2",
        "0*x^(-1)",
        "0*x^(-1)*y^(-1)",
        "-(-1 + x)^(-1)",
        "-3/4*x",
        "2 + x + y",
        "1 - x",
        "-x + y",
        "-2*x - y",
        "2*x + 2*y",
        "x - z*(x + y)",
        "5 + 0*x^(-1)",
        "-3/4 + x - 1/2*y",
        "y + 0*x^(-1)",
        "x*x^(-1)",
        "y*(x^(-1))^0",
    ] {
        assert_eq!(shown(text), text, "{text}");
    }
    // Terms built through the constructors read back as equal terms.
    let c = &mut default_context();
    let x = symbol("x", c);
    let y = symbol("y", c);
    let two = number(2, c);
    let sum = Term::sum(&[x.clone(), y.clone(), two.clone()], c).unwrap();
    let inverse = sum.power(-3, c).unwrap();
    let half = Term::number(
        Rational::new(Integer::from(1_i64), Integer::from(2_i64), c).unwrap(),
        c,
    )
    .unwrap();
    let product = Term::product(
        &[half, x.clone(), inverse.clone(), y.power(5, c).unwrap()],
        c,
    )
    .unwrap();
    let witness = inverse.power(0, c).unwrap();
    let difference = Term::sum(&[product.clone(), witness, x.negate(c).unwrap()], c).unwrap();
    for term in [sum, inverse, product, difference] {
        let text = term.display(c).unwrap();
        let read = parse(&text, c).unwrap();
        assert!(read.equals(&term, c).unwrap(), "{text}");
    }
}

// ---------------------------------------------------------------------------
// Charges

// The parser charges each token its bytes and the end of the input one unit
// more, each decimal literal its digits, and each syntax node one unit when
// it is read and one more when its term is built, besides the charges of the
// term core.
#[test]
fn charges_follow_the_charge_table() {
    // `x`: the token 1 and the end 1; one node 1; its term 1 and the symbol 2.
    assert_eq!(parse_work("x"), 6);
    // `12`: the token 2 and the end 1; the digits 2; one node 1; its term 1
    // and the number 1.
    assert_eq!(parse_work("12"), 8);
    // `1.5`: the token 3 and the end 1; the digits 2; one node 1; its term 1
    // and the number 1.
    assert_eq!(parse_work("1.5"), 9);
    // ` x + y `: the bytes 7 and the end 1; three nodes 3; three terms 3; the
    // two symbols 4 and the sum of the term core.
    let sum = work_of(|c| {
        let x = symbol("x", c);
        let y = symbol("y", c);
        let before = c.work_used();
        drop(Term::sum(&[x, y], c).unwrap());
        assert_eq!(c.work_used() - before, 17);
    });
    assert_eq!(sum, 4 + 17);
    assert_eq!(parse_work(" x + y "), 8 + 3 + 3 + 4 + 17);
    // `x/2`: the bytes 3 and the end 1; the digit 1; three nodes 3; three
    // terms 3; the symbol 2, the number 1, the power $2^{-1}$ and the product.
    let quotient = work_of(|c| {
        let x = symbol("x", c);
        let two = number(2, c);
        let inverse = two.power(-1, c).unwrap();
        drop(Term::product(&[x, inverse], c).unwrap());
    });
    assert_eq!(parse_work("x/2"), 4 + 1 + 3 + 3 + quotient);
    // `-x`: the bytes 2 and the end 1; two nodes 2; two terms 2; the symbol 2
    // and its negation.
    let negation = work_of(|c| drop(symbol("x", c).negate(c).unwrap()));
    assert_eq!(parse_work("-x"), 3 + 2 + 2 + negation);
    // `x^2`: the bytes 3 and the end 1; the digit 1; three nodes 3; three
    // terms 3; the symbol 2, the number 1 and the power.
    let square = work_of(|c| {
        let x = symbol("x", c);
        drop(number(2, c));
        drop(x.power(2, c).unwrap());
    });
    assert_eq!(parse_work("x^2"), 4 + 1 + 3 + 3 + square);
    // `2*x`: the bytes 3 and the end 1; the digit 1; three nodes 3; three
    // terms 3; the number 1, the symbol 2 and the product.
    let double = work_of(|c| {
        let two = number(2, c);
        let x = symbol("x", c);
        drop(Term::product(&[two, x], c).unwrap());
    });
    assert_eq!(parse_work("2*x"), 4 + 1 + 3 + 3 + double);
    // A rejected unknown call head charges its name and `(`, and a reserved
    // name in a symbol-name slot charges only its own token.
    let c = &mut default_context();
    assert!(parse("foo(", c).is_err());
    assert_eq!(c.work_used(), 4);
    let c = &mut default_context();
    assert!(parse_binding("pi = 1", c).is_err());
    assert_eq!(c.work_used(), 2);
    // A token is charged when it is read, also the `(` that opens a level
    // beyond `max_depth` and a literal beyond `max_integer_bits`, whose
    // digits are not charged: `x + 1.5` under 7 bits charges `x` 1, ` +` 2,
    // the node of `x` 1 and ` 1.5` 4. A node that its check rejects is not
    // charged, and neither is a character that starts no token, nor the
    // whitespace before it.
    for (source, limits, work) in [
        ("(1)", Limits::new().with_max_depth(1), 1),
        ("x + 1.5", Limits::new().with_max_integer_bits(7), 8),
        ("x", Limits::new().with_max_nodes(0), 2),
        ("  $", Limits::new(), 0),
    ] {
        let c = &mut context(limits);
        assert!(parse(source, c).is_err(), "{source}");
        assert_eq!(c.work_used(), work, "{source}");
    }
    // The charges do not depend on the limits.
    let wide = Limits::new()
        .with_max_work(u64::MAX)
        .with_max_depth(1 << 20);
    for source in ["-2^2 + 2^3^2", "(x + y)^2 / 2", "0.1 + 0.2"] {
        let c = &mut context(wide);
        parse(source, c).unwrap();
        assert_eq!(c.work_used(), parse_work(source), "{source}");
    }
}

// A request failure of a charge carries the span of the step that charged:
// a cancelled request fails at its first token.
#[test]
fn request_failures_carry_the_span_of_their_step() {
    let flag = CancelFlag::new();
    let c = &mut Context::new(Limits::new(), flag.clone());
    flag.cancel();
    let error = parse("  12 + 3", c).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::Cancelled);
    assert_eq!(error.span(), span(2, 4));
    // The work runs out at the token `+`: `12` charges 2, its digits 2 and
    // its node 1; the ` +` needs 2 more.
    let error = failure("12 + 3", Limits::new().with_max_work(6));
    assert_eq!(error.kind(), ErrorKind::ResourceLimit);
    assert_eq!(error.span(), span(3, 4));
}

// `parse` is also reachable at the crate root.
#[test]
fn parse_is_re_exported_at_the_root() {
    let c = &mut default_context();
    let term = kalyx::parse("2*x", c).unwrap();
    assert_eq!(term.display(c).unwrap(), "2*x");
}

// ---------------------------------------------------------------------------
// Extended single grammar: calls, constants, conditions, bindings and scopes

fn shown_condition(source: &str) -> String {
    let c = &mut default_context();
    let term = parse_condition(source, c).expect(source);
    assert_eq!(term.kind(), TermKind::Condition, "{source}");
    term.display(c).unwrap()
}

fn condition_failure(source: &str) -> Error {
    parse_condition(source, &mut default_context()).expect_err(source)
}

fn binding_failure(source: &str) -> Error {
    parse_binding(source, &mut default_context()).expect_err(source)
}

fn scope_failure(source: &str) -> Error {
    parse_scope(source, &mut default_context()).expect_err(source)
}

// All eleven registered functions, special forms (`piecewise`, `derivative`,
// `substitute`), named constants, lazy `piecewise` and `undefined`, reading
// order, call arity spans, trailing commas, `parse_condition`, `parse_binding`,
// `parse_scope`, colon/bang rejection and `sin(-i)` equivalence.
#[test]
fn multi_argument_calls_constants_conditions_and_bindings_parse() {
    // All 11 registered functions, including binary `rootn`, plus ternary
    // `piecewise`/`derivative` and variadic `substitute`.
    for (source, expected) in [
        ("sin(x)", "sin(x)"),
        ("cos(x)", "cos(x)"),
        ("tan(x)", "tan(x)"),
        ("asin(x)", "asin(x)"),
        ("acos(x)", "acos(x)"),
        ("atan(x)", "atan(x)"),
        ("exp(x)", "exp(x)"),
        ("log(x)", "log(x)"),
        ("sqrt(x)", "sqrt(x)"),
        ("abs(x)", "abs(x)"),
        ("rootn(x, 3)", "rootn(x, 3)"),
        ("rootn(x, 1 + 2)", "rootn(x, 3)"),
        ("rootn(x, n)", "rootn(x, n)"),
        ("piecewise(x > 0, 1, 2)", "piecewise(x > 0, 1, 2)"),
        ("derivative(x^2, x, 1)", "derivative(x^2, x, 1)"),
        ("derivative(sin(x), x, 2)", "derivative(sin(x), x, 2)"),
        ("substitute(x + 1, x = 2)", "substitute(1 + x, x = 2)"),
        (
            "substitute(x + y, x = 1, y = 2)",
            "substitute(x + y, x = 1, y = 2)",
        ),
        (
            "substitute(x + y + z, x = 1, y = sin(pi/2), z = 3)",
            "substitute(x + y + z, x = 1, y = 1, z = 3)",
        ),
    ] {
        assert_eq!(shown(source), expected, "{source}");
    }

    // Constants `pi`, `i`, `i^3`, `2*pi`, and ordinary symbols `Pi`, `I`,
    // `undefined_`, `e`.
    for (source, expected) in [("pi", "pi"), ("i", "i"), ("i^3", "-i"), ("2*pi", "2*pi")] {
        assert_eq!(shown(source), expected, "{source}");
    }
    let c = &mut default_context();
    assert_eq!(parse("pi", c).unwrap().kind(), TermKind::Constant);
    assert_eq!(parse("i", c).unwrap().kind(), TermKind::Constant);
    for name in ["Pi", "I", "undefined_", "e"] {
        let term = parse(name, c).unwrap();
        assert_eq!(term.kind(), TermKind::Symbol, "{name}");
        assert_eq!(term.as_symbol(), Some(name), "{name}");
    }

    // Lazy `piecewise` skips the unselected branch without building or charging
    // it; selected, symbolic, or standalone `undefined` fails with
    // `OutsideDomain` at `undefined`'s span (excluding enclosing parentheses).
    for (source, expected) in [
        ("piecewise(true, 7, undefined)", "7"),
        ("piecewise(true, 7, (undefined))", "7"),
        ("piecewise(true, 1, -undefined)", "1"),
        ("piecewise(false, 1/0, 7)", "7"),
        ("piecewise(false, log(0), 2)", "2"),
        ("piecewise(not(not(true)), 7, 1/0)", "7"),
    ] {
        assert_eq!(shown(source), expected, "{source}");
    }
    // Replacing the skipped `else` branch `x` with `x + y` adds only reading
    // work (4 extra bytes + 2 extra syntax nodes = 6) and zero building work.
    assert_eq!(
        parse_work("piecewise(true, 1, x + y)") - parse_work("piecewise(true, 1, x)"),
        6
    );
    for (source, start, end) in [
        ("undefined", 0, 9),
        ("-undefined", 1, 10),
        ("(undefined)", 1, 10),
        ("piecewise(true, undefined, 1)", 16, 25),
        ("piecewise(false, 1, (undefined))", 21, 30),
        ("piecewise(x > 0, 1, (undefined))", 21, 30),
    ] {
        assert_fault(
            &default_failure(source),
            FaultKind::OutsideDomain,
            start,
            end,
        );
    }

    // Reading order: reading-stage syntax errors come before any building-stage
    // domain, division-by-zero, or node-limit error.
    for (source, start, end) in [
        ("rootn(x, 0) + foo(y)", 14, 17),
        ("1 + undefined + foo(y)", 16, 19),
        ("piecewise(x > 0, 1, undefined) + foo(y)", 33, 36),
        ("substitute(1/0, x = 1, x = 2)", 23, 24),
        ("pi(2)", 0, 2),
        ("pi$", 2, 3),
        ("pi 1.", 3, 5),
        ("derivative(x, (x), 1)", 14, 15),
        ("derivative(x, x + 1, 1)", 16, 17),
    ] {
        assert_fault(&default_failure(source), FaultKind::Syntax, start, end);
    }
    assert_fault(
        &failure("x(", Limits::new().with_max_nodes(0)),
        FaultKind::Syntax,
        0,
        1,
    );

    // Arity mismatches and empty argument lists span the entire call.
    for source in [
        "sin()",
        "sin(x, y)",
        "rootn(x)",
        "rootn(x, 2, 3)",
        "piecewise(x > 0, 1)",
        "piecewise(x > 0, 1, 2, 3)",
        "derivative(x, x)",
        "derivative(x, x, 1, 2)",
        "substitute(x)",
    ] {
        assert_fault(&default_failure(source), FaultKind::Syntax, 0, source.len());
    }
    for source in [
        "not()",
        "not(true, false)",
        "and()",
        "and(true)",
        "or()",
        "or(false)",
        "defined()",
        "defined(x, y)",
        "is_real()",
        "is_real(x, y)",
    ] {
        assert_fault(
            &condition_failure(source),
            FaultKind::Syntax,
            0,
            source.len(),
        );
    }
    // Trailing commas fail at `)`.
    for (source, start, end) in [
        ("sin(x,)", 6, 7),
        ("derivative(x,)", 13, 14),
        ("substitute(x, x = 1,)", 20, 21),
    ] {
        assert_fault(&default_failure(source), FaultKind::Syntax, start, end);
    }

    // `parse_condition`: truth literals, all 6 relations, all 9 property
    // predicates, `defined`, connectives, lookahead disambiguation and
    // parenthesized `true`/`false` comparison left-hand sides.
    for (source, expected) in [
        ("true", "true"),
        ("false", "false"),
        ("x == y", "x == y"),
        ("x != y", "x != y"),
        ("x < y", "x < y"),
        ("x <= y", "x <= y"),
        ("x > y", "x > y"),
        ("x >= y", "x >= y"),
        ("is_complex(x)", "is_complex(x)"),
        ("is_real(x)", "is_real(x)"),
        ("is_integer(x)", "is_integer(x)"),
        ("is_positive(x)", "is_positive(x)"),
        ("is_negative(x)", "is_negative(x)"),
        ("is_nonnegative(x)", "is_nonnegative(x)"),
        ("is_nonpositive(x)", "is_nonpositive(x)"),
        ("is_zero(x)", "is_zero(x)"),
        ("is_nonzero(x)", "is_nonzero(x)"),
        ("defined(1/x)", "defined(x^(-1))"),
        ("not(x > 0)", "not(x > 0)"),
        ("and(x > 0, y < 1)", "and(y < 1, x > 0)"),
        ("and(x > 0, y > 0)", "and(x > 0, y > 0)"),
        ("or(x == 0, y != 0)", "or(x == 0, y != 0)"),
        ("sin(x) > 0", "sin(x) > 0"),
        ("not == 1", "not == 1"),
        ("defined + 1 >= 0", "1 + defined >= 0"),
        ("is_foo == 1", "is_foo == 1"),
        ("is_real(true)", "is_real(true)"),
        ("(true) == x", "(true) == x"),
        ("(true + x) == y", "(true + x) == y"),
        ("x == true", "x == true"),
        ("piecewise(x > 0, 1, 2) == 1", "piecewise(x > 0, 1, 2) == 1"),
    ] {
        assert_eq!(shown_condition(source), expected, "{source}");
    }
    for (source, start, end) in [
        ("true == x", 5, 7),
        ("true + 1 == 2", 5, 6),
        ("false == x", 6, 8),
        ("true(x)", 0, 4),
        ("0 < x < 1", 6, 7),
        ("(x > 0)", 3, 4),
        ("stable(x)", 0, 6),
        ("is_bogus(x)", 0, 8),
        ("is_(x)", 0, 3),
        ("not(x)", 5, 6),
        ("defined(x > 0)", 10, 11),
    ] {
        assert_fault(&condition_failure(source), FaultKind::Syntax, start, end);
    }
    // `x: real` in `parse_condition` fails at `:` (1..2) with 0 work charged
    // for `:` or whitespace before it (`x` charges 1 byte, `:` charges 0).
    let c = &mut default_context();
    assert_fault(
        &parse_condition("x: real", c).unwrap_err(),
        FaultKind::Syntax,
        1,
        2,
    );
    assert_eq!(c.work_used(), 1);
    let c = &mut default_context();
    assert_fault(
        &parse_condition("x   : real", c).unwrap_err(),
        FaultKind::Syntax,
        4,
        5,
    );
    assert_eq!(c.work_used(), 1);
    // The `:` of `:=` starts no token here either, so it fails alone.
    assert_fault(&condition_failure("x := 1"), FaultKind::Syntax, 2, 3);

    // `parse_binding`: positives and negatives.
    for (source, expected_name, expected_value) in [
        ("x = 1 + 2", "x", "3"),
        ("x = sin(pi/2)", "x", "1"),
        ("true = 1", "true", "1"),
        ("x = substitute(y, y = 1)", "x", "substitute(y, y = 1)"),
    ] {
        let c = &mut default_context();
        let (name, value) = parse_binding(source, c).expect(source);
        assert_eq!(name, expected_name, "{source}");
        assert_eq!(value.display(c).unwrap(), expected_value, "{source}");
    }
    for (source, fault, start, end) in [
        ("x == 1", FaultKind::Syntax, 2, 4),
        ("1 = 2", FaultKind::Syntax, 0, 1),
        ("pi = 1", FaultKind::Unsupported, 0, 2),
        ("i = 1", FaultKind::Unsupported, 0, 1),
        ("undefined = 1", FaultKind::Unsupported, 0, 9),
        ("x =", FaultKind::Syntax, 3, 3),
        ("x: 1", FaultKind::Syntax, 1, 2),
        ("x = 1/0", FaultKind::DivisionByZero, 4, 7),
    ] {
        assert_fault(&binding_failure(source), fault, start, end);
    }

    // `parse_scope`: positives and negatives.
    let c = &mut default_context();
    let scope = parse_scope("x: positive, y: real", c).unwrap();
    let expected = Assumptions::new()
        .with("x", Property::Positive, true, c)
        .unwrap()
        .with("y", Property::Real, true, c)
        .unwrap();
    assert_eq!(scope, expected);

    let tightened = parse_scope("x: positive, x: integer", c).unwrap();
    let expected_tightened = Assumptions::new()
        .with("x", Property::Positive, true, c)
        .unwrap()
        .with("x", Property::Integer, true, c)
        .unwrap();
    assert_eq!(tightened, expected_tightened);

    assert_eq!(parse_scope("x: complex", c).unwrap(), Assumptions::new());
    assert_eq!(
        parse_scope("true: real", c).unwrap(),
        Assumptions::new()
            .with("true", Property::Real, true, c)
            .unwrap()
    );

    for (source, fault, start, end) in [
        ("", FaultKind::Syntax, 0, 0),
        ("x", FaultKind::Syntax, 1, 1),
        ("x:", FaultKind::Syntax, 2, 2),
        ("x: positive,", FaultKind::Syntax, 12, 12),
        ("x: Positive", FaultKind::Syntax, 3, 11),
        ("x: unknown", FaultKind::Syntax, 3, 10),
        ("pi: real", FaultKind::Unsupported, 0, 2),
        ("i: real", FaultKind::Unsupported, 0, 1),
        ("undefined: real", FaultKind::Unsupported, 0, 9),
        (
            "x: positive, x: negative",
            FaultKind::ContradictoryAssumptions,
            13,
            24,
        ),
        ("x: positive, x: negative, bad!", FaultKind::Syntax, 29, 30),
    ] {
        assert_fault(&scope_failure(source), fault, start, end);
    }

    // `:`, `&` and a bare `!` are rejected in `parse`, `parse_condition`, and
    // `parse_binding` with 0 work charged when first; `!` and `&` are tokens
    // of a scope and charged there; top-level `=` and `,` are syntax errors in
    // `parse`.
    {
        let c = &mut default_context();
        assert_fault(&parse("  :", c).unwrap_err(), FaultKind::Syntax, 2, 3);
        assert_eq!(c.work_used(), 0);
        let c = &mut default_context();
        assert_fault(
            &parse_condition("  :", c).unwrap_err(),
            FaultKind::Syntax,
            2,
            3,
        );
        assert_eq!(c.work_used(), 0);
        let c = &mut default_context();
        assert_fault(
            &parse_binding("  :", c).unwrap_err(),
            FaultKind::Syntax,
            2,
            3,
        );
        assert_eq!(c.work_used(), 0);

        let c = &mut default_context();
        assert_fault(&parse("  !", c).unwrap_err(), FaultKind::Syntax, 2, 3);
        assert_eq!(c.work_used(), 0);
        let c = &mut default_context();
        assert_fault(
            &parse_condition("  !", c).unwrap_err(),
            FaultKind::Syntax,
            2,
            3,
        );
        assert_eq!(c.work_used(), 0);
        let c = &mut default_context();
        assert_fault(
            &parse_binding("  !", c).unwrap_err(),
            FaultKind::Syntax,
            2,
            3,
        );
        assert_eq!(c.work_used(), 0);
        for source in ["  !", "  &"] {
            let c = &mut default_context();
            assert_fault(
                &parse_scope(source, c).unwrap_err(),
                FaultKind::Syntax,
                2,
                3,
            );
            assert_eq!(c.work_used(), 3, "{source}");
        }
        for run in [
            |c: &mut Context| parse("  &", c).map(|_| ()),
            |c: &mut Context| parse_condition("  &", c).map(|_| ()),
            |c: &mut Context| parse_binding("  &", c).map(|_| ()),
        ] {
            let c = &mut default_context();
            assert_fault(&run(c).unwrap_err(), FaultKind::Syntax, 2, 3);
            assert_eq!(c.work_used(), 0);
        }

        assert_fault(&default_failure("x=1"), FaultKind::Syntax, 1, 2);
        assert_fault(&default_failure("1, 2"), FaultKind::Syntax, 1, 2);
    }

    // `parse("sin(-i)")` equals `Term::call("sin", &[Term::constant("i").negate()])`
    // and both display `-sin(i)`.
    let c = &mut default_context();
    let parsed_sin = parse("sin(-i)", c).unwrap();
    let neg_i = Term::constant("i", c).unwrap().negate(c).unwrap();
    let built_sin = Term::call("sin", &[neg_i], c).unwrap();
    assert!(parsed_sin.equals(&built_sin, c).unwrap());
    assert_eq!(parsed_sin.display(c).unwrap(), "-sin(i)");
    assert_eq!(built_sin.display(c).unwrap(), "-sin(i)");
}

// ---------------------------------------------------------------------------
// Assumption scopes with `&` and `!`

/// The scope with each `(name, property, holds)` of `facts` in order.
fn scope_of(facts: &[(&str, Property, bool)]) -> Assumptions {
    let c = &mut default_context();
    let mut scope = Assumptions::new();
    for &(name, property, holds) in facts {
        scope = scope.with(name, property, holds, c).unwrap();
    }
    scope
}

// The examples of the contract for the productions of a scope. Those of
// `prop_conj` and `prop_lit` stand after `x: `, which is no part of them.
#[test]
fn the_examples_of_the_scope_productions_read_as_the_contract_states() {
    use Property::{Complex, Integer, Nonnegative, Positive, Real};
    for (production, source, facts) in [
        (
            "scope_input",
            "x: complex&!real",
            &[("x", Complex, true), ("x", Real, false)][..],
        ),
        (
            "scope_input",
            "x: real, y: !integer",
            &[("x", Real, true), ("y", Integer, false)],
        ),
        (
            "fact",
            "x: positive&!integer",
            &[("x", Positive, true), ("x", Integer, false)],
        ),
        ("fact", "z: !real", &[("z", Real, false)]),
        ("prop_conj", "x: complex&!real", &[("x", Real, false)]),
        (
            "prop_conj",
            "x: integer&positive",
            &[("x", Integer, true), ("x", Positive, true)],
        ),
        ("prop_lit", "x: !real", &[("x", Real, false)]),
        ("prop_lit", "x: nonnegative", &[("x", Nonnegative, true)]),
    ] {
        let scope = parse_scope(source, &mut default_context()).expect(source);
        assert_eq!(scope, scope_of(facts), "{production}: {source}");
    }
    for (production, source, fault, start, end) in [
        ("scope_input", "x: real,", FaultKind::Syntax, 8, 8),
        (
            "scope_input",
            "x: real; y: positive",
            FaultKind::Syntax,
            7,
            8,
        ),
        ("fact", "pi: real", FaultKind::Unsupported, 0, 2),
        ("fact", "x: real: positive", FaultKind::Syntax, 7, 8),
        ("prop_conj", "x: real&", FaultKind::Syntax, 8, 8),
        ("prop_conj", "x: &real", FaultKind::Syntax, 3, 4),
        ("prop_lit", "x: !!real", FaultKind::Syntax, 4, 5),
        ("prop_lit", "x: !", FaultKind::Syntax, 4, 4),
        ("prop_lit", "x: !prime", FaultKind::Syntax, 4, 9),
    ] {
        let error = scope_failure(source);
        assert_eq!(error.kind(), ErrorKind::Fault(fault), "{production}");
        assert_eq!(error.span(), span(start, end), "{production}: {source}");
    }
}

// Whitespace may stand around `&` and after `!`, and costs its bytes.
#[test]
fn whitespace_separates_the_signs_of_a_scope() {
    let scope = |source: &str| {
        let c = &mut default_context();
        let scope = parse_scope(source, c).expect(source);
        (scope, c.work_used())
    };
    for (dense, spaced) in [
        ("x:real&positive", "x: real & positive"),
        ("x:!real", "x: ! real"),
        ("x:real&!integer", "\tx :\n real\r\n&\x0C ! \t integer \n"),
    ] {
        let (expected, work) = scope(dense);
        let (found, more) = scope(spaced);
        assert_eq!(found, expected, "{spaced:?}");
        assert_eq!(more - work, (spaced.len() - dense.len()) as u64);
    }
}

// A contradiction is found when the scope is built, at the property that
// leaves nothing, and spans its fact from the name to that property. A syntax
// error after it comes first.
#[test]
fn a_contradiction_spans_its_fact_up_to_the_property_that_makes_it() {
    let contradiction = FaultKind::ContradictoryAssumptions;
    for (source, fault, start, end) in [
        ("x: real&!real", contradiction, 0, 13),
        ("x: real, x: !real", contradiction, 9, 17),
        ("x: !complex", contradiction, 0, 11),
        ("x: real&!real&positive", contradiction, 0, 13),
        ("y: real, x: zero & positive & real", contradiction, 9, 27),
        ("x: real&!real, bad!", FaultKind::Syntax, 18, 19),
        ("x: real&!real&", FaultKind::Syntax, 14, 14),
    ] {
        assert_fault(&scope_failure(source), fault, start, end);
    }
}

// `&` and `!` that nothing follows, or that follow each other, fail at the
// token found in the place of a property, and `!=` is one such token.
#[test]
fn misplaced_signs_of_a_scope_are_syntax_errors() {
    for (source, start, end) in [
        ("&", 0, 1),
        ("!x: real", 0, 1),
        ("x&: real", 1, 2),
        ("x: real&&positive", 8, 9),
        ("x: ! !real", 5, 6),
        ("x: !&real", 4, 5),
        ("x: real&!", 9, 9),
        ("x: real!", 7, 8),
        ("x: real&, y: real", 8, 9),
        ("x: real&y: real", 8, 9),
        ("x: !(real)", 4, 5),
        ("x: !=real", 3, 5),
        ("x: real!=positive", 7, 9),
        ("x: real&! =integer", 10, 11),
        ("{x: !real}", 0, 1),
    ] {
        assert_fault(&scope_failure(source), FaultKind::Syntax, start, end);
    }
}

// A sign that no scope starts with is charged as a token before it is refused.
// So the limit of work, cancellation and the deadline come before the syntax
// error, at the same place.
#[test]
fn a_request_failure_at_a_sign_comes_before_the_syntax_error() {
    let source = "  !";
    for work in 0..3 {
        let c = &mut context(Limits::new().with_max_work(work));
        let error = parse_scope(source, c).unwrap_err();
        assert_limit(&error, LimitField::Work, 2, 3);
    }
    let c = &mut context(Limits::new().with_max_work(3));
    assert_fault(
        &parse_scope(source, c).unwrap_err(),
        FaultKind::Syntax,
        2,
        3,
    );
    let probe = CountingProbe::after(0);
    let c = &mut observed_context(Limits::new(), &probe);
    let error = parse_scope(source, c).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::Cancelled);
    assert_eq!(error.span(), span(2, 3));
    let probe = CountingProbe::never();
    let c = &mut observed_context(Limits::new(), &probe).with_deadline(0);
    let error = parse_scope(source, c).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::DeadlineExceeded);
    assert_eq!(error.span(), span(2, 3));
}

// `&` opens no level, so a scope of any length has depth 1, and 10,000
// properties of one fact are read and built on a stack of 2 MiB.
#[test]
fn a_long_conjunction_has_depth_one_and_needs_a_small_stack() {
    let flat = Limits::new().with_max_depth(1);
    let scope = parse_scope("x: real&!integer&!zero", &mut context(flat)).unwrap();
    let expected = [("x", Property::Real, true), ("x", Property::Integer, false)];
    assert_eq!(scope, scope_of(&expected));
    on_small_stack(move || {
        let count = 10_000;
        let source = format!("x: {}", vec!["real&!integer"; count / 2].join("&"));
        let limits = flat
            .with_max_input_bytes(1 << 20)
            .with_max_nodes(count as u64)
            .with_max_work(u64::MAX);
        let scope = parse_scope(&source, &mut context(limits)).unwrap();
        assert_eq!(scope, scope_of(&expected));
        // Every property is a node, and the last one is too many.
        let limits = limits.with_max_nodes(count as u64 - 1);
        let error = parse_scope(&source, &mut context(limits)).unwrap_err();
        assert_limit(&error, LimitField::Nodes, 0, source.len());
    });
}

// ---------------------------------------------------------------------------
// Resource bounds, cancellation and deep stacks for extended entry points

// Exact-fit and one-below checks for `InputBytes`, `Depth`, `Nodes`, and `Work`
// across all four entry points, verifying limit metadata, spans, and retained
// storage rollback on failure.
#[test]
fn extended_entry_points_enforce_exact_resource_bounds() {
    #[derive(Clone, Copy)]
    enum Entry {
        Parse,
        Condition,
        Binding,
        Scope,
    }

    let run = |entry: Entry, source: &str, c: &mut Context| -> Result<(), Error> {
        match entry {
            Entry::Parse => parse(source, c).map(|_| ()),
            Entry::Condition => parse_condition(source, c).map(|_| ()),
            Entry::Binding => parse_binding(source, c).map(|_| ()),
            Entry::Scope => parse_scope(source, c).map(|_| ()),
        }
    };

    let cases = [
        (
            Entry::Parse,
            "sin(x) + rootn(y, 3) + piecewise(x > 0, 1, 2) + derivative(x^2, x, 1) + substitute(x, x = 1)",
        ),
        (
            Entry::Condition,
            "not(and(x + 1 <= 2*y, is_positive(x), defined(1/x), or(true, false)))",
        ),
        (Entry::Binding, "x = sin(pi/2) + rootn(y, 3)"),
        (Entry::Scope, "x: positive, y: integer, z: real"),
        (Entry::Scope, "x: positive&!integer, y: !real"),
    ];

    for (entry, source) in cases {
        let len = source.len() as u64;

        // InputBytes: exact fit vs one below.
        let c = &mut context(Limits::new().with_max_input_bytes(len));
        run(entry, source, c).expect(source);
        let c = &mut context(Limits::new().with_max_input_bytes(len - 1));
        let err = run(entry, source, c).unwrap_err();
        assert_limit(&err, LimitField::InputBytes, 0, source.len());
        assert_eq!(err.exceeded().unwrap().amount(), LimitAmount::Required(len));
        assert_eq!(c.work_used(), 0);
        assert_eq!(c.retained(), Storage::ZERO);

        // Work: exact fit vs one below.
        let c = &mut default_context();
        run(entry, source, c).expect(source);
        let exact_work = c.work_used();
        assert!(exact_work > 0, "{source}");
        let c = &mut context(Limits::new().with_max_work(exact_work));
        run(entry, source, c).expect(source);
        let c = &mut context(Limits::new().with_max_work(exact_work - 1));
        let err = run(entry, source, c).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::ResourceLimit, "{source}: {err}");
        assert_eq!(
            err.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::Work)
        );
        assert!(err.span().is_some(), "{source}");
        assert_eq!(c.retained(), Storage::ZERO);

        // Depth: find least admitted `max_depth`, verify exact fit vs one below.
        let min_depth = (1..=64)
            .find(|&d| run(entry, source, &mut context(Limits::new().with_max_depth(d))).is_ok())
            .expect(source);
        let c = &mut context(Limits::new().with_max_depth(min_depth));
        run(entry, source, c).expect(source);
        let c = &mut context(Limits::new().with_max_depth(min_depth - 1));
        let err = run(entry, source, c).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::ResourceLimit, "{source}: {err}");
        assert_eq!(
            err.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::Depth)
        );
        assert_eq!(err.exceeded().unwrap().scope(), None);
        assert!(err.span().is_some(), "{source}");
        assert_eq!(c.retained(), Storage::ZERO);

        // Nodes: find least admitted `max_nodes`, verify exact fit vs one below.
        let min_nodes = (1..=256)
            .find(|&n| run(entry, source, &mut context(Limits::new().with_max_nodes(n))).is_ok())
            .expect(source);
        let c = &mut context(Limits::new().with_max_nodes(min_nodes));
        run(entry, source, c).expect(source);
        let c = &mut context(Limits::new().with_max_nodes(min_nodes - 1));
        let err = run(entry, source, c).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::ResourceLimit, "{source}: {err}");
        assert_eq!(
            err.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::Nodes)
        );
        assert_eq!(err.exceeded().unwrap().scope(), Some(LimitScope::Value));
        assert!(err.span().is_some(), "{source}");
        assert_eq!(c.retained(), Storage::ZERO);
    }

    // Exact syntax depth pinning for call, condition, binding and scope shapes.
    assert!(parse("sin(cos(x))", &mut context(Limits::new().with_max_depth(3))).is_ok());
    assert_limit(
        &failure("sin(cos(x))", Limits::new().with_max_depth(2)),
        LimitField::Depth,
        7,
        8,
    );
    assert!(
        parse_condition(
            "and(x > 0, y > 0)",
            &mut context(Limits::new().with_max_depth(3))
        )
        .is_ok()
    );
    assert_limit(
        &parse_condition(
            "and(x > 0, y > 0)",
            &mut context(Limits::new().with_max_depth(2)),
        )
        .unwrap_err(),
        LimitField::Depth,
        6,
        7,
    );
    assert!(parse_binding("x = 1", &mut context(Limits::new().with_max_depth(2))).is_ok());
    assert_limit(
        &parse_binding("x = 1", &mut context(Limits::new().with_max_depth(1))).unwrap_err(),
        LimitField::Depth,
        2,
        3,
    );
    assert!(
        parse_scope(
            "x: real, y: positive",
            &mut context(Limits::new().with_max_depth(1))
        )
        .is_ok()
    );
    assert_limit(
        &parse_scope(
            "x: real, y: positive",
            &mut context(Limits::new().with_max_depth(0)),
        )
        .unwrap_err(),
        LimitField::Depth,
        0,
        20,
    );
}

#[derive(Clone, Copy)]
struct FixedClock(u64);

impl Clock for FixedClock {
    fn now(&mut self) -> u64 {
        self.0
    }

    fn fork(&self) -> Box<dyn Clock> {
        Box::new(FixedClock(self.0))
    }
}

#[derive(Clone)]
struct CountingProbe {
    polls: Arc<AtomicU64>,
    cancel_after: u64,
}

impl CountingProbe {
    fn after(cancel_after: u64) -> Self {
        Self {
            polls: Arc::new(AtomicU64::new(0)),
            cancel_after,
        }
    }

    fn never() -> Self {
        Self::after(u64::MAX)
    }

    fn polls(&self) -> u64 {
        self.polls.load(AtomicOrdering::SeqCst)
    }
}

impl CancelProbe for CountingProbe {
    fn is_cancelled(&mut self) -> bool {
        let poll = self.polls.fetch_add(1, AtomicOrdering::SeqCst) + 1;
        poll > self.cancel_after
    }

    fn fork(&self) -> Box<dyn CancelProbe> {
        Box::new(self.clone())
    }
}

fn observed_context(limits: Limits, probe: &CountingProbe) -> Context {
    Context::with_observers(limits, Box::new(FixedClock(0)), Box::new(probe.clone()))
}

// Every charge point `1..=K` across all four entry points stops immediately
// with `ErrorKind::Cancelled`, carries a valid span, and leaves `retained()`
// unchanged.
#[test]
fn cancellation_at_every_charge_point_across_entry_points() {
    #[derive(Clone, Copy)]
    enum Entry {
        Parse,
        Condition,
        Binding,
        Scope,
    }

    let run = |entry: Entry, source: &str, c: &mut Context| -> Result<(), Error> {
        match entry {
            Entry::Parse => parse(source, c).map(|_| ()),
            Entry::Condition => parse_condition(source, c).map(|_| ()),
            Entry::Binding => parse_binding(source, c).map(|_| ()),
            Entry::Scope => parse_scope(source, c).map(|_| ()),
        }
    };

    let held = Storage::new(1, 8);
    let cases = [
        (
            Entry::Parse,
            "sin(pi*x) + rootn(y, 3) + piecewise(x > 0, 1, 2) + derivative(x^2, x, 1) + substitute(x, x = 1)",
        ),
        (
            Entry::Condition,
            "not(and(x + 1 <= 2*y, is_positive(x), defined(1/x), or(true, false)))",
        ),
        (Entry::Binding, "x = sin(y) + 2*pi"),
        (Entry::Scope, "x: positive, y: integer, z: real"),
        (Entry::Scope, "x: positive&!integer, y: !real"),
    ];

    for (entry, source) in cases {
        let probe = CountingProbe::never();
        let c = &mut observed_context(Limits::new(), &probe);
        run(entry, source, c).expect(source);
        let total_polls = probe.polls();
        assert!(total_polls > 0, "{source}");

        for k in 1..=total_polls {
            let probe = CountingProbe::after(k - 1);
            let c = &mut observed_context(Limits::new(), &probe);
            let reserved = c.reserve(held).unwrap();
            let err = run(entry, source, c).unwrap_err();
            assert_eq!(err.kind(), ErrorKind::Cancelled, "{source} at poll {k}");
            let sp = err
                .span()
                .expect("cancelled parser error must carry a span");
            assert!(
                sp.end() <= source.len()
                    && source.is_char_boundary(sp.start())
                    && source.is_char_boundary(sp.end()),
                "{source} at poll {k}: invalid span {sp:?}"
            );
            assert_eq!(probe.polls(), k, "{source} at poll {k}");
            assert_eq!(c.retained(), held, "{source} at poll {k}");
            c.release(reserved);
            assert_eq!(c.retained(), Storage::ZERO);
        }
    }
}

// Deeply nested calls, conditions, piecewise trees, and wide flat `and(...)`
// calls parse, build, and drop on a 2 MiB thread stack without overflowing it.
#[test]
fn deep_calls_conditions_and_long_and_on_a_2_mib_stack() {
    on_small_stack(|| {
        let wide = Limits::new()
            .with_max_input_bytes(1 << 20)
            .with_max_depth(10_000)
            .with_max_nodes(1 << 20)
            .with_max_storage_bytes(1 << 30)
            .with_max_work(u64::MAX);

        // 1. `not(not(...true...))` nested 2,000 levels.
        let deep_not = format!("{}true{}", "not(".repeat(2_000), ")".repeat(2_000));
        let c = &mut context(wide);
        let term = parse_condition(&deep_not, c).unwrap();
        assert_eq!(term.display(c).unwrap(), "true");
        let err = parse_condition(&deep_not, &mut default_context()).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::ResourceLimit);
        assert_eq!(
            err.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::Depth)
        );

        // 2. `sin(sin(...x...))` nested 2,000 levels (builds term of depth 2,001).
        let deep_sin = format!("{}x{}", "sin(".repeat(2_000), ")".repeat(2_000));
        let c = &mut context(wide);
        let term = parse(&deep_sin, c).unwrap();
        assert_eq!(term.depth(), 2_001);
        drop(term);
        let err = default_failure(&deep_sin);
        assert_eq!(err.kind(), ErrorKind::ResourceLimit);
        assert_eq!(
            err.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::Depth)
        );

        // 3. `piecewise` nested 1,000 levels.
        let deep_pw = format!(
            "{}1{}",
            "piecewise(x > 0, ".repeat(1_000),
            ", 0)".repeat(1_000)
        );
        let c = &mut context(wide);
        let term = parse(&deep_pw, c).unwrap();
        assert!(term.depth() >= 1_001);
        drop(term);
        let err = default_failure(&deep_pw);
        assert_eq!(err.kind(), ErrorKind::ResourceLimit);
        assert_eq!(
            err.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::Depth)
        );

        // 4. Long `and(...)` with 1,000 arguments at exact syntax depth 2.
        let long_and_truth = format!("and({})", vec!["true"; 1_000].join(", "));
        let depth_two = wide.with_max_depth(2);
        let c = &mut context(depth_two);
        let term = parse_condition(&long_and_truth, c).unwrap();
        assert_eq!(term.display(c).unwrap(), "true");
        let err =
            parse_condition(&long_and_truth, &mut context(wide.with_max_depth(1))).unwrap_err();
        assert_limit(&err, LimitField::Depth, 3, 4);

        // And 1,000 distinct symbolic comparisons in `and(...)` at depth 3.
        let long_and_sym = format!(
            "and({})",
            (0..1_000)
                .map(|i| format!("x_{i} > 0"))
                .collect::<Vec<_>>()
                .join(", ")
        );
        let c = &mut context(wide.with_max_depth(3));
        let term = parse_condition(&long_and_sym, c).unwrap();
        assert_eq!(term.depth(), 3);
        assert_eq!(term.children().len(), 1_000);
        drop(term);
    });
}

#[test]
fn algebraic_literal_grammar_is_additive_and_accepts_root_p_k() {
    let parsed_text = |src: &str| -> String {
        let mut ctx = default_context();
        parse(src, &mut ctx).unwrap().display(&mut ctx).unwrap()
    };
    let c = &mut default_context();

    // Closed-form embeddings (rules 1, 2, 3) match canonical terms directly.
    assert_eq!(parsed_text("root(x - 3/5, 0)"), "3/5");
    assert_eq!(parsed_text("root(x^2 - 2, 0)"), "-sqrt(2)");
    assert_eq!(parsed_text("root(x^2 - 2, 1)"), "sqrt(2)");
    assert_eq!(parsed_text("root (x^2 - 2, 1)"), "sqrt(2)");
    assert_eq!(parsed_text("root(x^2 - 2*x - 1, 1)"), "1 + sqrt(2)");
    assert_eq!(parsed_text("root(x^3 - 2, 0)"), "rootn(2, 3)");
    assert_eq!(parsed_text("root(x^3 + 2, 0)"), "-rootn(2, 3)");
    assert_eq!(parsed_text("root(x^4 - 2, 0)"), "-rootn(2, 4)");
    assert_eq!(parsed_text("root(x^4 - 2, 1)"), "rootn(2, 4)");

    // Structural equality between parsed root(...) and direct sqrt/rootn.
    let via_root = parse("root(x^2 - 2, 1)", c).unwrap();
    let via_sqrt = parse("sqrt(2)", c).unwrap();
    assert!(via_root.equals(&via_sqrt, c).unwrap());

    // Local unique variable supports any non-reserved symbol name and normalizes display to `x`.
    let via_t = parse("root(t^2 - 2, 1)", c).unwrap();
    assert!(via_t.equals(&via_sqrt, c).unwrap());

    let cubic_u = parse("root(u^3 - 3*u + 1, 1)", c).unwrap();
    let cubic_x = parse("root(1 - 3*x + x^3, 1)", c).unwrap();
    assert!(cubic_u.equals(&cubic_x, c).unwrap());
    assert_eq!(cubic_u.kind(), TermKind::Constant);
    assert_eq!(cubic_u.display(c).unwrap(), "root(1 - 3*x + x^3, 1)");

    // Reducible, non-monic, and computed index expressions normalize cleanly.
    assert_eq!(parsed_text("root(2*x^2 - 4, 1)"), "sqrt(2)");
    assert_eq!(parsed_text("root((x^2 - 2)*(x^2 - 3), 2)"), "sqrt(2)");
    assert_eq!(parsed_text("root(x^2 - 2, 2 - 1)"), "sqrt(2)");
    assert_eq!(parsed_text("root(x^2 - 2, root(t - 1, 0))"), "sqrt(2)");

    // Algebraic constants work in arithmetic and never enter N(t).
    assert_eq!(
        parsed_text("root(x^3 - 3*x + 1, 1) / root(x^3 - 3*x + 1, 1)"),
        "1"
    );
    assert_eq!(
        parsed_text("root(x^3 - 3*x + 1, 1)^2"),
        "root(1 - 3*x + x^3, 1)^2"
    );

    // Condition position: comparison LHS and predicates accept `root(p, k)`.
    let cmp = parse_condition("root(x^3 - 3*x + 1, 0) < 0", c).unwrap();
    assert_eq!(cmp.display(c).unwrap(), "root(1 - 3*x + x^3, 0) < 0");
    let conj = parse_condition(
        "and(root(x^3 - 3*x + 1, 1) > 0, is_real(root(x^3 - 3*x + 1, 1)))",
        c,
    )
    .unwrap();
    assert_eq!(
        conj.display(c).unwrap(),
        "and(root(1 - 3*x + x^3, 1) > 0, is_real(root(1 - 3*x + x^3, 1)))"
    );

    // Additive guarantee: bare `root` stays an ordinary symbol everywhere.
    let bare = parse("root", c).unwrap();
    assert_eq!(bare.as_symbol(), Some("root"));
    assert_eq!(parsed_text("root + 1"), "1 + root");
    assert_eq!(
        parsed_text("derivative(root^2, root, 1)"),
        "derivative(root^2, root, 1)"
    );
    let (bname, bval) = parse_binding("root = 2", c).unwrap();
    assert_eq!(bname, "root");
    assert_eq!(bval.display(c).unwrap(), "2");
    let scope = parse_scope("root: real", c).unwrap();
    assert_eq!(scope.len(), 1);
    let cmp_bare = parse_condition("root == 1", c).unwrap();
    assert_eq!(cmp_bare.display(c).unwrap(), "root == 1");
}

#[test]
fn algebraic_literal_grammar_rejects_bad_arity_poly_and_index() {
    // Wrong arity fails during reading with Syntax spanning the entire call.
    for source in ["root()", "root(x^2 - 2)", "root(x^2 - 2, 0, 1)"] {
        assert_fault(&default_failure(source), FaultKind::Syntax, 0, source.len());
    }

    // Constant, 0-symbol, zero, or non-polynomial first argument -> OutsideDomain.
    for source in [
        "root(2, 0)",
        "root(0, 0)",
        "root(x - x, 0)",
        "root(pi, 0)",
        "root(sin(x), 0)",
        "root(1/x, 0)",
        "root(x + pi, 0)",
        "root(sqrt(x), 0)",
        "root(0*x^(-1), 0)",
    ] {
        assert_fault(
            &default_failure(source),
            FaultKind::OutsideDomain,
            0,
            source.len(),
        );
    }

    // Multi-variable polynomial -> UnknownSymbol.
    for source in ["root(x^2 + y^2 - 1, 0)", "root(x*y - 1, 0)"] {
        assert_fault(
            &default_failure(source),
            FaultKind::UnknownSymbol,
            0,
            source.len(),
        );
    }

    // Negative, non-integer, symbolic, constant, or out-of-range index -> OutsideDomain.
    for source in [
        "root(x^2 - 2, -1)",
        "root(x^2 - 2, 1/2)",
        "root(x^2 - 2, y)",
        "root(x^2 - 2, pi)",
        "root(x^2 - 2, 2)",
        "root(x^2 + 1, 0)",
    ] {
        assert_fault(
            &default_failure(source),
            FaultKind::OutsideDomain,
            0,
            source.len(),
        );
    }

    // Index above max_exponent -> ResourceLimit(Exponent).
    let over = "root(x^2 - 2, 4097)";
    assert_limit(&default_failure(over), LimitField::Exponent, 0, over.len());

    // Polynomial collapsing to degree 0 after expansion fails OutsideDomain before index limit.
    let collapsed = "root((x + 1)*(x - 1) - x^2, 4097)";
    assert_fault(
        &default_failure(collapsed),
        FaultKind::OutsideDomain,
        0,
        collapsed.len(),
    );

    // Index width cap is uniformly u32::MAX (matching RealAlgebraic::from_root) for all large k.
    for huge_src in [
        "root(x^2 - 2, 4294967296)",
        "root(x^2 - 2, 9223372036854775808)",
    ] {
        let mut wide = context(Limits::new().with_max_exponent(u64::MAX));
        let err = parse(huge_src, &mut wide).unwrap_err();
        assert_limit(&err, LimitField::Exponent, 0, huge_src.len());
        assert_eq!(err.exceeded().unwrap().allowed(), u64::from(u32::MAX));
    }

    // FunctionValue::parse: valid root(p, k) (including domain-clean log/atan on algebraic constants)
    // and rejection of non-polynomial piecewise or leaked local-variable domain conditions.
    {
        use kalyx::assumptions::Assumptions;
        use kalyx::functions::FunctionValue;

        let c = &mut default_context();
        let fv_sqrt2 = FunctionValue::parse("root(x^2 - 2, 1)", Assumptions::new(), c).unwrap();
        assert_eq!(fv_sqrt2.term().display(c).unwrap(), "sqrt(2)");
        assert_eq!(fv_sqrt2.condition().display(c).unwrap(), "true");

        let fv_log =
            FunctionValue::parse("log(root(x^3 - 3*x + 1, 1))", Assumptions::new(), c).unwrap();
        assert_eq!(
            fv_log.term().display(c).unwrap(),
            "log(root(1 - 3*x + x^3, 1))"
        );
        assert_eq!(fv_log.condition().display(c).unwrap(), "true");

        let fv_atan =
            FunctionValue::parse("atan(2*root(x^3 - 3*x + 1, 1))", Assumptions::new(), c).unwrap();
        assert_eq!(
            fv_atan.term().display(c).unwrap(),
            "atan(2*root(1 - 3*x + x^3, 1))"
        );
        assert_eq!(fv_atan.condition().display(c).unwrap(), "true");

        for bad_fv in [
            "root(piecewise(1/t > 0, t^2 - 2, t^2 - 2), 1)",
            "root(piecewise(t > 0, t^2 - 2, undefined), 1)",
            "root(t^2 - 2 + 0*log(t), 1)",
            "x + root(x^2 - 2 + 0*log(x), 1)",
            "rootn(x, root(x^3 - 3*x + 1, 1))",
        ] {
            let err = FunctionValue::parse(bad_fv, Assumptions::new(), c).unwrap_err();
            assert_eq!(
                err.kind(),
                ErrorKind::Fault(FaultKind::OutsideDomain),
                "{bad_fv}: {err}"
            );
        }
    }

    // Reading order: syntax errors later in the input report before build-stage OutsideDomain.
    assert_fault(
        &default_failure("root(2, 0) + foo(y)"),
        FaultKind::Syntax,
        13,
        16,
    );

    // Exact work limit & cancellation on `root(x^3 - 3*x + 1, 1)` preserve retained storage.
    let src = "root(x^3 - 3*x + 1, 1)";
    let c = &mut default_context();
    let expected = parse(src, c).unwrap();
    assert_eq!(expected.display(c).unwrap(), "root(1 - 3*x + x^3, 1)");
    let exact_work = {
        let mut measure = default_context();
        let _ = parse(src, &mut measure).unwrap();
        measure.work_used()
    };
    let mut exact = context(Limits::new().with_max_work(exact_work));
    assert!(parse(src, &mut exact).is_ok());
    let mut short = context(Limits::new().with_max_work(exact_work - 1));
    let err = parse(src, &mut short).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        err.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::Work)
    );
    assert_eq!(short.retained(), Storage::ZERO);
}

#[test]
fn complex_algebraic_literal_grammar_is_additive_and_accepts_croot_p_k() {
    let parsed_text = |src: &str| -> String {
        let mut ctx = default_context();
        parse(src, &mut ctx).unwrap().display(&mut ctx).unwrap()
    };
    let c = &mut default_context();

    // Closed-form embeddings (rules 1, 2, 3) match canonical terms directly.
    assert_eq!(parsed_text("croot(x - 3/5, 0)"), "3/5");
    assert_eq!(parsed_text("croot(x^2 - 2, 1)"), "sqrt(2)");
    assert_eq!(parsed_text("croot (x^2 + 1, 0)"), "-i");
    assert_eq!(parsed_text("croot(x^2 + 1, 1)"), "i");
    assert_eq!(parsed_text("croot(x^2 - 2*x + 4, 0)"), "1 - i*sqrt(3)");
    assert_eq!(parsed_text("croot(x^2 - 2*x + 4, 1)"), "1 + i*sqrt(3)");
    assert_eq!(parsed_text("croot(x^4 + 1, 3)"), "rootn(-1, 4)");
    assert_eq!(parsed_text("croot(x^3 + 2, 0)"), "-rootn(2, 3)");
    assert_eq!(parsed_text("croot(x^3 + 2, 2)"), "rootn(-2, 3)");
    assert_eq!(parsed_text("croot(x^3 - 2, 2)"), "rootn(2, 3)");

    // Structural equality between parsed `croot(...)` and direct canonical terms.
    let via_croot_sqrt2 = parse("croot(x^2 - 2, 1)", c).unwrap();
    let via_sqrt2 = parse("sqrt(2)", c).unwrap();
    assert!(via_croot_sqrt2.equals(&via_sqrt2, c).unwrap());

    let sin_via_croot = parse("sin(croot(x^2 + 1, 0))", c).unwrap();
    let sin_direct = parse("sin(-i)", c).unwrap();
    assert!(sin_via_croot.equals(&sin_direct, c).unwrap());
    assert_eq!(sin_via_croot.display(c).unwrap(), "-sin(i)");

    let via_croot_r4 = parse("croot(x^4 + 1, 3)", c).unwrap();
    let via_rootn = parse("rootn(-1, 4)", c).unwrap();
    assert!(via_croot_r4.equals(&via_rootn, c).unwrap());

    // Local unique variable supports any non-reserved symbol name and normalizes display to `x`.
    let cubic_u = parse("croot(u^3 - 2, 0)", c).unwrap();
    let cubic_x = parse("croot(-2 + x^3, 0)", c).unwrap();
    assert!(cubic_u.equals(&cubic_x, c).unwrap());
    assert_eq!(cubic_u.kind(), TermKind::Constant);
    assert_eq!(cubic_u.display(c).unwrap(), "croot(-2 + x^3, 0)");

    // Reducible, non-monic, and computed index expressions normalize cleanly.
    assert_eq!(parsed_text("croot(2*x^2 + 2, 0)"), "-i");
    assert_eq!(parsed_text("croot((x^2 + 1)*(x - 5), 0)"), "-i");
    assert_eq!(parsed_text("croot(x^3 - 2, 1 - 1)"), "croot(-2 + x^3, 0)");
    assert_eq!(
        parsed_text("croot(x^4 + 1, croot(t - 3, 0))"),
        "rootn(-1, 4)"
    );

    // Complex algebraic constants work in arithmetic and never enter N(t).
    assert_eq!(parsed_text("croot(x^3 - 2, 0) / croot(x^3 - 2, 0)"), "1");
    assert_eq!(parsed_text("croot(x^3 - 2, 0)^2"), "croot(-2 + x^3, 0)^2");

    // Condition position: comparison LHS and predicates accept `croot(p, k)`.
    let cmp = parse_condition("croot(x^3 - 2, 0) == croot(x^3 - 2, 0)", c).unwrap();
    assert_eq!(
        cmp.display(c).unwrap(),
        "croot(-2 + x^3, 0) == croot(-2 + x^3, 0)"
    );
    let pred = parse_condition("is_complex(croot(x^4 + 1, 0))", c).unwrap();
    assert_eq!(pred.display(c).unwrap(), "is_complex(croot(1 + x^4, 0))");

    // Additive guarantee: bare `croot` stays an ordinary symbol everywhere.
    let bare = parse("croot", c).unwrap();
    assert_eq!(bare.as_symbol(), Some("croot"));
    assert_eq!(parsed_text("croot + 1"), "1 + croot");
    assert_eq!(
        parsed_text("derivative(croot^2, croot, 1)"),
        "derivative(croot^2, croot, 1)"
    );
    let (bname, bval) = parse_binding("croot = 2", c).unwrap();
    assert_eq!(bname, "croot");
    assert_eq!(bval.display(c).unwrap(), "2");
    let scope = parse_scope("croot: real", c).unwrap();
    assert_eq!(scope.len(), 1);
    let cmp_bare = parse_condition("croot == 1", c).unwrap();
    assert_eq!(cmp_bare.display(c).unwrap(), "croot == 1");
}

#[test]
fn complex_algebraic_literal_grammar_rejects_bad_arity_poly_and_index() {
    // Wrong arity fails during reading with Syntax spanning the entire call.
    for source in ["croot()", "croot(x^2 + 1)", "croot(x^2 + 1, 0, 1)"] {
        assert_fault(&default_failure(source), FaultKind::Syntax, 0, source.len());
    }

    // Constant, 0-symbol, zero, or non-polynomial first argument -> OutsideDomain.
    for source in [
        "croot(2, 0)",
        "croot(0, 0)",
        "croot(x - x, 0)",
        "croot(pi, 0)",
        "croot(sin(x), 0)",
        "croot(1/x, 0)",
        "croot(x + i, 0)",
        "croot(sqrt(x), 0)",
        "croot(0*x^(-1), 0)",
    ] {
        assert_fault(
            &default_failure(source),
            FaultKind::OutsideDomain,
            0,
            source.len(),
        );
    }

    // Multi-variable polynomial -> UnknownSymbol.
    for source in ["croot(x^2 + y^2 + 1, 0)", "croot(x*y - 1, 0)"] {
        assert_fault(
            &default_failure(source),
            FaultKind::UnknownSymbol,
            0,
            source.len(),
        );
    }

    // Negative, non-integer, symbolic, constant, or out-of-range index -> OutsideDomain.
    for source in [
        "croot(x^2 + 1, -1)",
        "croot(x^2 + 1, 1/2)",
        "croot(x^2 + 1, y)",
        "croot(x^2 + 1, pi)",
        "croot(x^2 + 1, 2)",
    ] {
        assert_fault(
            &default_failure(source),
            FaultKind::OutsideDomain,
            0,
            source.len(),
        );
    }

    // Index above max_exponent -> ResourceLimit(Exponent).
    let over = "croot(x^2 + 1, 4097)";
    assert_limit(&default_failure(over), LimitField::Exponent, 0, over.len());

    // Index width cap is uniformly u32::MAX (matching ComplexAlgebraic::from_root).
    for huge_src in [
        "croot(x^2 + 1, 4294967296)",
        "croot(x^2 + 1, 9223372036854775808)",
    ] {
        let mut wide = context(Limits::new().with_max_exponent(u64::MAX));
        let err = parse(huge_src, &mut wide).unwrap_err();
        assert_limit(&err, LimitField::Exponent, 0, huge_src.len());
        assert_eq!(err.exceeded().unwrap().allowed(), u64::from(u32::MAX));
    }

    // FunctionValue::parse: domain-clean `log(croot(...))` succeeds, while real-domain
    // functions (`atan`, `asin`, `acos`, `rootn` degree) reject non-real complex constants.
    {
        use kalyx::assumptions::Assumptions;
        use kalyx::functions::FunctionValue;

        let c = &mut default_context();
        let fv_log = FunctionValue::parse("log(croot(x^3 - 2, 0))", Assumptions::new(), c).unwrap();
        assert_eq!(fv_log.term().display(c).unwrap(), "log(croot(-2 + x^3, 0))");
        assert_eq!(fv_log.condition().display(c).unwrap(), "true");

        for bad_fv in [
            "atan(croot(x^3 - 2, 0))",
            "asin(croot(x^3 - 2, 0))",
            "acos(croot(x^3 - 2, 0))",
            "rootn(x, croot(x^3 - 2, 0))",
            "croot(piecewise(1/t > 0, t^2 + 1, t^2 + 1), 0)",
            "croot(t^2 + 1 + 0*log(t), 0)",
        ] {
            let err = FunctionValue::parse(bad_fv, Assumptions::new(), c).unwrap_err();
            assert_eq!(
                err.kind(),
                ErrorKind::Fault(FaultKind::OutsideDomain),
                "{bad_fv}: {err}"
            );
        }
    }

    // Reading order: syntax errors later in the input report before build-stage OutsideDomain.
    assert_fault(
        &default_failure("croot(2, 0) + foo(y)"),
        FaultKind::Syntax,
        14,
        17,
    );

    // Exact/-1 resource bounds (`Work`, `Nodes`, `StorageBytes`) and exhaustive
    // 1..=K cancellation rollback with non-zero retained sentinel.
    let src = "croot(x^3 - 2, 0)";
    let sentinel = Storage::new(7, 42);
    let exact_work = {
        let mut measure = default_context();
        let reserved = measure.reserve(sentinel).unwrap();
        let term = parse(src, &mut measure).unwrap();
        let work = measure.work_used();
        assert_eq!(term.display(&mut measure).unwrap(), "croot(-2 + x^3, 0)");
        measure.release(reserved);
        work
    };
    let find_min_limit = |mut lo: u64, mut hi: u64, mk: &dyn Fn(u64) -> Limits| -> u64 {
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let mut ctx = context(mk(mid));
            let ok = match ctx.reserve(sentinel) {
                Ok(r) => {
                    let res = parse(src, &mut ctx).is_ok();
                    ctx.release(r);
                    res
                }
                Err(_) => false,
            };
            if ok {
                hi = mid;
            } else {
                lo = mid + 1;
            }
        }
        lo
    };
    let peak_nodes = find_min_limit(sentinel.nodes, 4096, &|n| Limits::new().with_max_nodes(n));
    let peak_bytes = find_min_limit(sentinel.bytes, 1 << 20, &|b| {
        Limits::new().with_max_storage_bytes(b)
    });

    let mut exact_w = context(Limits::new().with_max_work(exact_work));
    let r = exact_w.reserve(sentinel).unwrap();
    assert!(parse(src, &mut exact_w).is_ok());
    assert_eq!(exact_w.retained(), sentinel);
    exact_w.release(r);

    let mut short_w = context(Limits::new().with_max_work(exact_work - 1));
    let r = short_w.reserve(sentinel).unwrap();
    let err = parse(src, &mut short_w).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        err.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::Work)
    );
    assert_eq!(short_w.retained(), sentinel);
    short_w.release(r);

    let mut exact_n = context(Limits::new().with_max_nodes(peak_nodes));
    let r = exact_n.reserve(sentinel).unwrap();
    assert!(parse(src, &mut exact_n).is_ok());
    assert_eq!(exact_n.retained(), sentinel);
    exact_n.release(r);

    let mut short_n = context(Limits::new().with_max_nodes(peak_nodes - 1));
    let r = short_n.reserve(sentinel).unwrap();
    let err = parse(src, &mut short_n).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        err.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::Nodes)
    );
    assert_eq!(short_n.retained(), sentinel);
    short_n.release(r);

    let mut exact_b = context(Limits::new().with_max_storage_bytes(peak_bytes));
    let r = exact_b.reserve(sentinel).unwrap();
    assert!(parse(src, &mut exact_b).is_ok());
    assert_eq!(exact_b.retained(), sentinel);
    exact_b.release(r);

    let mut short_b = context(Limits::new().with_max_storage_bytes(peak_bytes - 1));
    let r = short_b.reserve(sentinel).unwrap();
    let err = parse(src, &mut short_b).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        err.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::StorageBytes)
    );
    assert_eq!(short_b.retained(), sentinel);
    short_b.release(r);

    // Exhaustive 1..=K cancellation rollback on `croot(x^2 + 1, 0)` with non-zero sentinel.
    let cancel_src = "croot(x^2 + 1, 0)";
    let probe = CountingProbe::never();
    let c = &mut observed_context(Limits::new(), &probe);
    let _ = parse(cancel_src, c).unwrap();
    let total_polls = probe.polls();
    assert!(total_polls > 0);
    for k in 1..=total_polls {
        let probe = CountingProbe::after(k - 1);
        let c = &mut observed_context(Limits::new(), &probe);
        let reserved = c.reserve(sentinel).unwrap();
        let err = parse(cancel_src, c).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::Cancelled, "croot cancel at poll {k}");
        let sp = err
            .span()
            .expect("cancelled parser error must carry a span");
        assert!(
            sp.end() <= cancel_src.len()
                && cancel_src.is_char_boundary(sp.start())
                && cancel_src.is_char_boundary(sp.end()),
            "invalid span {sp:?} at poll {k}"
        );
        assert_eq!(probe.polls(), k);
        assert_eq!(c.retained(), sentinel, "retained drift at poll {k}");
        c.release(reserved);
        assert_eq!(c.retained(), Storage::ZERO);
    }

    // 2 MiB thread stack depth test with nested parentheses wrapping `croot(x^3 - 2, 0)`.
    on_small_stack(|| {
        let depth = 500_usize;
        let deep = format!(
            "{}croot(x^3 - 2, 0){}",
            "(".repeat(depth),
            ")".repeat(depth)
        );
        let mut ctx = Context::new(
            Limits::new()
                .with_max_depth((depth as u64) + 32)
                .with_max_work(10_000_000),
            CancelFlag::new(),
        );
        let t = parse(&deep, &mut ctx).unwrap();
        assert_eq!(t.display(&mut ctx).unwrap(), "croot(-2 + x^3, 0)");
    });
}

#[test]
fn real_set_grammar_is_additive_and_accepts_all_constructors() {
    use kalyx::syntax::parse_real_set;

    let display_set = |src: &str| -> String {
        let mut c = default_context();
        parse_real_set(src, &mut c)
            .unwrap_or_else(|e| panic!("parse_real_set({src:?}) failed: {e}"))
            .format_display(&mut c)
            .unwrap()
    };

    // All 10 constructors in canonical and whitespace-padded forms.
    assert_eq!(display_set("reals()"), "reals()");
    assert_eq!(display_set("  reals ( \t ) \n "), "reals()");
    assert_eq!(display_set("union()"), "union()");
    assert_eq!(display_set("union ( )"), "union()");
    assert_eq!(display_set("Icc(0, 1)"), "Icc(0, 1)");
    assert_eq!(display_set("Ico(-3/2, 1.5)"), "Ico(-3/2, 3/2)");
    assert_eq!(display_set("Ioc(-2, 5)"), "Ioc(-2, 5)");
    assert_eq!(display_set("Ioo(0, 1)"), "Ioo(0, 1)");
    assert_eq!(display_set("Ici(-1)"), "Ici(-1)");
    assert_eq!(display_set("Iic(2/3)"), "Iic(2/3)");
    assert_eq!(display_set("Ioi(0)"), "Ioi(0)");
    assert_eq!(display_set("Iio(-5)"), "Iio(-5)");

    // Exact algebraic endpoints (sqrt, rootn, root(p, k), arithmetic).
    assert_eq!(
        display_set("Ioo(root(x^2 - 2, 0), sqrt(2))"),
        "Ioo(root(-2 + x^2, 0), root(-2 + x^2, 1))"
    );
    assert_eq!(
        display_set("Icc(1 + rootn(2, 3), 3)"),
        "Icc(root(-3 + 3*x - 3*x^2 + x^3, 0), 3)"
    );
    assert_eq!(
        display_set("union(Iic(-1), Ioo(0, root(x^2 - 2, 1)))"),
        "union(Iic(-1), Ioo(0, root(-2 + x^2, 1)))"
    );

    // Degenerate equal finite endpoints: [a, a] is a singleton, others normalize to union().
    assert_eq!(display_set("Icc(2, 2)"), "Icc(2, 2)");
    assert_eq!(
        display_set("Icc(sqrt(2), root(x^2 - 2, 1))"),
        "Icc(root(-2 + x^2, 1), root(-2 + x^2, 1))"
    );
    assert_eq!(display_set("Ico(2, 2)"), "union()");
    assert_eq!(display_set("Ioc(2, 2)"), "union()");
    assert_eq!(display_set("Ioo(2, 2)"), "union()");
    assert_eq!(display_set("Ioo(sqrt(2), root(x^2 - 2, 1))"), "union()");

    // Canonical union normalization: sorting, merging touching/overlapping, preserving open-open holes.
    assert_eq!(display_set("union(Icc(2, 5), Icc(0, 3))"), "Icc(0, 5)");
    assert_eq!(
        display_set("union(Ioo(0, 1), Ioo(1, 2))"),
        "union(Ioo(0, 1), Ioo(1, 2))"
    );
    assert_eq!(display_set("union(Ico(0, 1), Icc(1, 2))"), "Icc(0, 2)");
    assert_eq!(display_set("union(Iic(0), Ici(0))"), "reals()");
    assert_eq!(
        display_set("union(Ioi(2), Icc(-3, -1), Iio(-5))"),
        "union(Iio(-5), Icc(-3, -1), Ioi(2))"
    );

    // Strict additivity: all 10 set/interval names plus `inf` and `empty` remain
    // ordinary symbols in value, condition, binding, and scope positions, and
    // calling any of them in value position remains Fault(Syntax) at the head name.
    let c = &mut default_context();
    for name in [
        "Icc", "Ico", "Ioc", "Ioo", "Ici", "Iic", "Ioi", "Iio", "reals", "union", "inf", "empty",
    ] {
        let sym = parse(name, c).unwrap();
        assert_eq!(
            sym.as_symbol(),
            Some(name),
            "bare {name} must stay a symbol"
        );
        let (bname, bval) = parse_binding(&format!("{name} = 1"), c).unwrap();
        assert_eq!(bname, name);
        assert_eq!(bval.display(c).unwrap(), "1");
        let scope = parse_scope(&format!("{name}: real"), c).unwrap();
        assert_eq!(scope.len(), 1);
        let cond = parse_condition(&format!("{name} == 0"), c).unwrap();
        assert_eq!(cond.display(c).unwrap(), format!("{name} == 0"));

        let call_src = format!("{name}(0)");
        let err = parse(&call_src, c).unwrap_err();
        assert_fault(&err, FaultKind::Syntax, 0, name.len());
    }
    let sum_syms = parse("Icc + union + reals + inf + empty", c).unwrap();
    assert_eq!(
        sum_syms.display(c).unwrap(),
        "Icc + empty + inf + reals + union"
    );
}

#[test]
fn real_set_grammar_rejects_invalid_syntax_and_endpoints() {
    use kalyx::syntax::parse_real_set;

    let fail_set = |src: &str| -> Error {
        let mut c = default_context();
        parse_real_set(src, &mut c).unwrap_err()
    };

    // Bracket notation, bare `inf` / `empty`, empty/non-constructor inputs -> Syntax.
    assert_fault(&fail_set("[0, 1)"), FaultKind::Syntax, 0, 1);
    assert_fault(&fail_set("[0, 1]"), FaultKind::Syntax, 0, 1);
    assert_fault(&fail_set("(0, 1)"), FaultKind::Syntax, 0, 1);
    assert_fault(&fail_set("inf"), FaultKind::Syntax, 0, 3);
    assert_fault(&fail_set("-inf"), FaultKind::Syntax, 0, 1);
    assert_fault(&fail_set("empty"), FaultKind::Syntax, 0, 5);
    assert_fault(&fail_set(""), FaultKind::Syntax, 0, 0);
    assert_fault(&fail_set("   "), FaultKind::Syntax, 3, 3);
    assert_fault(&fail_set("1"), FaultKind::Syntax, 0, 1);
    assert_fault(&fail_set("x"), FaultKind::Syntax, 0, 1);
    assert_fault(&fail_set("foo(1, 2)"), FaultKind::Syntax, 0, 3);

    // Missing `(`.
    assert_fault(&fail_set("reals"), FaultKind::Syntax, 5, 5);
    assert_fault(&fail_set("union"), FaultKind::Syntax, 5, 5);
    assert_fault(&fail_set("Icc"), FaultKind::Syntax, 3, 3);
    assert_fault(&fail_set("Ici"), FaultKind::Syntax, 3, 3);

    // `reals` errors (including parse-before-build).
    assert_fault(&fail_set("reals(1)"), FaultKind::Syntax, 6, 7);
    assert_fault(&fail_set("reals(1/0)"), FaultKind::Syntax, 6, 7);
    assert_fault(&fail_set("reals("), FaultKind::Syntax, 6, 6);
    assert_fault(&fail_set("reals() + 1"), FaultKind::Syntax, 8, 9);

    // `union` errors: unclosed, empty item, trailing comma, missing comma, nested union/reals, trailing tokens.
    assert_fault(&fail_set("union("), FaultKind::Syntax, 6, 6);
    assert_fault(&fail_set("union(,)"), FaultKind::Syntax, 6, 7);
    assert_fault(&fail_set("union(Icc(0, 1),)"), FaultKind::Syntax, 16, 17);
    assert_fault(&fail_set("union(Icc(0, 1)"), FaultKind::Syntax, 15, 15);
    assert_fault(
        &fail_set("union(Icc(0, 1) Ioo(2, 3))"),
        FaultKind::Syntax,
        16,
        19,
    );
    assert_fault(&fail_set("union(union())"), FaultKind::Syntax, 6, 11);
    assert_fault(&fail_set("union(reals())"), FaultKind::Syntax, 6, 11);
    assert_fault(&fail_set("union(inf)"), FaultKind::Syntax, 6, 9);
    assert_fault(&fail_set("union() extra"), FaultKind::Syntax, 8, 13);
    assert_fault(
        &fail_set("union(Icc(0, 1)) extra"),
        FaultKind::Syntax,
        17,
        22,
    );

    // Wrong arity on interval constructors spans the whole call; trailing comma spans `)`.
    assert_fault(&fail_set("Icc()"), FaultKind::Syntax, 0, 5);
    assert_fault(&fail_set("Icc(1)"), FaultKind::Syntax, 0, 6);
    assert_fault(&fail_set("Icc(1, 2, 3)"), FaultKind::Syntax, 0, 12);
    assert_fault(&fail_set("Ico(1)"), FaultKind::Syntax, 0, 6);
    assert_fault(&fail_set("Ioc(1)"), FaultKind::Syntax, 0, 6);
    assert_fault(&fail_set("Ioo(1)"), FaultKind::Syntax, 0, 6);
    assert_fault(&fail_set("Ici()"), FaultKind::Syntax, 0, 5);
    assert_fault(&fail_set("Ici(1, 2)"), FaultKind::Syntax, 0, 9);
    assert_fault(&fail_set("Iic(1, 2)"), FaultKind::Syntax, 0, 9);
    assert_fault(&fail_set("Ioi(1, 2)"), FaultKind::Syntax, 0, 9);
    assert_fault(&fail_set("Iio(1, 2)"), FaultKind::Syntax, 0, 9);
    assert_fault(&fail_set("Icc(0, 1,)"), FaultKind::Syntax, 9, 10);
    assert_fault(&fail_set("Ici(0,)"), FaultKind::Syntax, 6, 7);
    assert_fault(&fail_set("Icc(Icc(0, 1), 2)"), FaultKind::Syntax, 4, 7);
    assert_fault(&fail_set("Icc(0, 1) + 2"), FaultKind::Syntax, 10, 11);

    // Parse-before-build ordering: Stage 1 syntax errors fire BEFORE Stage 2 evaluation or InvalidInterval.
    assert_fault(&fail_set("Icc(1/0)"), FaultKind::Syntax, 0, 8);
    assert_fault(&fail_set("Ici(1, 1/0)"), FaultKind::Syntax, 0, 11);
    assert_fault(
        &fail_set("union(Icc(1/0, 2), reals())"),
        FaultKind::Syntax,
        19,
        24,
    );
    assert_fault(
        &fail_set("union(Icc(2, 1), foo(1))"),
        FaultKind::Syntax,
        17,
        20,
    );

    // Stage 2 faults with exact spans.
    assert_fault(&fail_set("Icc(2, 1)"), FaultKind::InvalidInterval, 0, 9);
    assert_fault(
        &fail_set("Ioo(root(x^2 - 2, 1), 1)"),
        FaultKind::InvalidInterval,
        0,
        24,
    );
    assert_fault(
        &fail_set("union(Icc(0, 1), Icc(3, 2))"),
        FaultKind::InvalidInterval,
        17,
        26,
    );
    assert_fault(
        &fail_set("union(Icc(2, 1), Icc(0, x))"),
        FaultKind::InvalidInterval,
        6,
        15,
    );
    assert_fault(&fail_set("Icc(0, x)"), FaultKind::UnknownSymbol, 7, 8);
    assert_fault(&fail_set("Ici((y))"), FaultKind::UnknownSymbol, 4, 7);
    assert_fault(&fail_set("Icc(0, pi)"), FaultKind::OutsideDomain, 7, 9);
    assert_fault(&fail_set("Icc(0, sin(1))"), FaultKind::OutsideDomain, 7, 13);
    assert_fault(
        &fail_set("Icc(0, sqrt(-1))"),
        FaultKind::OutsideDomain,
        7,
        15,
    );
    assert_fault(
        &fail_set("Icc(0, croot(x^2 + 1, 0))"),
        FaultKind::OutsideDomain,
        7,
        24,
    );
    assert_fault(
        &fail_set("Icc(0, undefined)"),
        FaultKind::OutsideDomain,
        7,
        16,
    );
    assert_fault(&fail_set("Icc(0, 1/0)"), FaultKind::DivisionByZero, 7, 10);
    assert_fault(
        &fail_set("Icc(0, 2^(1/2))"),
        FaultKind::NonIntegerExponent,
        9,
        14,
    );
    assert_fault(
        &fail_set("Icc(0, derivative(x, pi, 1))"),
        FaultKind::Unsupported,
        21,
        23,
    );
}

#[test]
fn real_set_parser_enforces_limits_cancellation_and_2mib_stack() {
    use kalyx::syntax::parse_real_set;

    let src = "union(Iic(-1), Ioo(0, root(x^2 - 2, 1)))";
    let sentinel = Storage::new(7, 42);

    // 1. Exact / -1 InputBytes.
    let mut exact_bytes = context(Limits::new().with_max_input_bytes(src.len() as u64));
    assert!(parse_real_set(src, &mut exact_bytes).is_ok());
    let mut short_bytes = context(Limits::new().with_max_input_bytes((src.len() - 1) as u64));
    let err = parse_real_set(src, &mut short_bytes).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        err.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::InputBytes)
    );
    assert_eq!(err.span(), Span::new(0, src.len()));

    // 2. Exact / -1 Depth across set_input shapes.
    for (input, exact_depth, fail_span) in [
        ("reals()", 2_u64, Span::new(5, 6)),
        ("union()", 2_u64, Span::new(5, 6)),
        ("Icc(0, 1)", 2_u64, Span::new(3, 4)),
        ("union(Icc(0, 1))", 3_u64, Span::new(9, 10)),
        ("union(Icc(0, (1)))", 4_u64, Span::new(13, 14)),
    ] {
        let mut ok_ctx = context(Limits::new().with_max_depth(exact_depth));
        assert!(
            parse_real_set(input, &mut ok_ctx).is_ok(),
            "{input} should pass at max_depth={exact_depth}"
        );
        let mut fail_ctx = context(Limits::new().with_max_depth(exact_depth - 1));
        let err = parse_real_set(input, &mut fail_ctx).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::ResourceLimit);
        assert_eq!(
            err.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::Depth)
        );
        assert_eq!(
            err.exceeded().unwrap().amount(),
            LimitAmount::Required(exact_depth)
        );
        assert_eq!(err.span(), fail_span);
    }

    // 3. Stage 1 syntax max_nodes boundary (0 fails on reals(), 2 fails on Icc(0, 1), 3 fails on union(Icc(0, 1))),
    // plus Stage-1 resource limits firing BEFORE Stage-2 faults (DivisionByZero / InvalidInterval).
    for (input, fail_nodes, expected_span) in [
        ("reals()", 0_u64, Span::new(0, 7)),
        ("Icc(0, 1)", 2_u64, Span::new(0, 9)),
        ("union(Icc(0, 1))", 3_u64, Span::new(0, 16)),
    ] {
        let mut fail_ctx = context(Limits::new().with_max_nodes(fail_nodes));
        let err = parse_real_set(input, &mut fail_ctx).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::ResourceLimit);
        assert_eq!(
            err.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::Nodes)
        );
        assert_eq!(err.exceeded().unwrap().scope(), Some(LimitScope::Value));
        assert_eq!(err.span(), expected_span);
    }

    // Stage 1 limits win over Stage 2 DivisionByZero and InvalidInterval.
    let mut limit_before_div0_nodes = context(Limits::new().with_max_nodes(4));
    let err = parse_real_set("Icc(1/0, 2)", &mut limit_before_div0_nodes).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        err.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::Nodes)
    );
    let mut limit_before_div0_depth = context(Limits::new().with_max_depth(2));
    let err = parse_real_set("Icc(1/0, 2)", &mut limit_before_div0_depth).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        err.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::Depth)
    );
    let mut limit_before_invalid_iv = context(Limits::new().with_max_nodes(2));
    let err = parse_real_set("Icc(2, 1)", &mut limit_before_invalid_iv).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        err.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::Nodes)
    );

    // 4. Exact / -1 Work, Nodes, and StorageBytes with non-zero retained storage sentinel.
    let exact_work = {
        let mut m = default_context();
        let _ = parse_real_set(src, &mut m).unwrap();
        m.work_used()
    };
    let mut big_work = context(Limits::new().with_max_work(exact_work + 10_000));
    assert!(parse_real_set(src, &mut big_work).is_ok());
    assert_eq!(big_work.work_used(), exact_work);

    let find_min_limit = |mut lo: u64, mut hi: u64, mk: &dyn Fn(u64) -> Limits| -> u64 {
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let mut ctx = context(mk(mid));
            let ok = match ctx.reserve(sentinel) {
                Ok(r) => {
                    let res = parse_real_set(src, &mut ctx).is_ok();
                    ctx.release(r);
                    res
                }
                Err(_) => false,
            };
            if ok {
                hi = mid;
            } else {
                lo = mid + 1;
            }
        }
        lo
    };
    let peak_nodes = find_min_limit(sentinel.nodes, 4096, &|n| Limits::new().with_max_nodes(n));
    let peak_bytes = find_min_limit(sentinel.bytes, 1 << 20, &|b| {
        Limits::new().with_max_storage_bytes(b)
    });

    let mut exact_ctx = context(Limits::new().with_max_work(exact_work));
    let reserved = exact_ctx.reserve(sentinel).unwrap();
    assert!(parse_real_set(src, &mut exact_ctx).is_ok());
    assert_eq!(exact_ctx.retained(), sentinel);
    exact_ctx.release(reserved);

    let mut short_work = context(Limits::new().with_max_work(exact_work - 1));
    let reserved = short_work.reserve(sentinel).unwrap();
    let err = parse_real_set(src, &mut short_work).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        err.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::Work)
    );
    assert!(err.span().is_some());
    assert_eq!(short_work.retained(), sentinel);
    short_work.release(reserved);

    let mut exact_nodes = context(Limits::new().with_max_nodes(peak_nodes));
    let reserved = exact_nodes.reserve(sentinel).unwrap();
    assert!(parse_real_set(src, &mut exact_nodes).is_ok());
    assert_eq!(exact_nodes.retained(), sentinel);
    exact_nodes.release(reserved);

    let mut short_nodes = context(Limits::new().with_max_nodes(peak_nodes - 1));
    let reserved = short_nodes.reserve(sentinel).unwrap();
    let err = parse_real_set(src, &mut short_nodes).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        err.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::Nodes)
    );
    assert!(err.span().is_some());
    assert_eq!(short_nodes.retained(), sentinel);
    short_nodes.release(reserved);

    let mut exact_storage = context(Limits::new().with_max_storage_bytes(peak_bytes));
    let reserved = exact_storage.reserve(sentinel).unwrap();
    assert!(parse_real_set(src, &mut exact_storage).is_ok());
    assert_eq!(exact_storage.retained(), sentinel);
    exact_storage.release(reserved);

    let mut short_storage = context(Limits::new().with_max_storage_bytes(peak_bytes - 1));
    let reserved = short_storage.reserve(sentinel).unwrap();
    let err = parse_real_set(src, &mut short_storage).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::ResourceLimit);
    assert_eq!(
        err.exceeded().unwrap().id(),
        &LimitId::Field(LimitField::StorageBytes)
    );
    assert!(err.span().is_some());
    assert_eq!(short_storage.retained(), sentinel);
    short_storage.release(reserved);

    // 6. Exhaustive 1..=K cancellation rollback preserving non-zero retained sentinel.
    let cancel_src = "union(Iic(-1), Ioo(0, root(x^2 - 2, 1)))";
    let total_polls = {
        let probe = CountingProbe::never();
        let c = &mut observed_context(Limits::new(), &probe);
        let _ = parse_real_set(cancel_src, c).unwrap();
        probe.polls()
    };
    assert!(total_polls > 20);
    for k in 1..=total_polls {
        let probe = CountingProbe::after(k - 1);
        let c = &mut observed_context(Limits::new(), &probe);
        let reserved = c.reserve(sentinel).unwrap();
        let err = parse_real_set(cancel_src, c).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::Cancelled, "set cancel at poll {k}");
        let sp = err
            .span()
            .expect("cancelled parse_real_set error must carry a span");
        assert!(
            sp.end() <= cancel_src.len()
                && cancel_src.is_char_boundary(sp.start())
                && cancel_src.is_char_boundary(sp.end()),
            "invalid span {sp:?} at poll {k}"
        );
        assert_eq!(probe.polls(), k);
        assert_eq!(c.retained(), sentinel, "retained drift at poll {k}");
        c.release(reserved);
        assert_eq!(c.retained(), Storage::ZERO);
    }

    // 7. 2 MiB explicit thread stack: deep nested endpoint expression + wide multi-interval union.
    on_small_stack(|| {
        let depth = 500_usize;
        let deep = format!("Icc(0, {}1{})", "(".repeat(depth), ")".repeat(depth));
        let mut ctx = Context::new(
            Limits::new()
                .with_max_depth((depth as u64) + 32)
                .with_max_work(10_000_000),
            CancelFlag::new(),
        );
        let set = parse_real_set(&deep, &mut ctx).unwrap();
        assert_eq!(set.format_display(&mut ctx).unwrap(), "Icc(0, 1)");

        let mut pieces = Vec::with_capacity(200);
        for i in 0..200_i64 {
            pieces.push(format!("Icc({}, {})", 2 * i, 2 * i + 1));
        }
        let wide = format!("union({})", pieces.join(", "));
        let mut wide_ctx = Context::new(
            Limits::new()
                .with_max_input_bytes((wide.len() as u64) + 64)
                .with_max_nodes(50_000)
                .with_max_storage_bytes(10_000_000)
                .with_max_work(50_000_000),
            CancelFlag::new(),
        );
        let wide_set = parse_real_set(&wide, &mut wide_ctx).unwrap();
        assert_eq!(wide_set.intervals().len(), 200);
    });
}

#[test]
fn parse_number_field_and_parse_field_element_accept_valid_inputs() {
    use kalyx::coefficient::CoefficientRing;
    use kalyx::real_roots::{format_number_field, number_field_embedding};
    use kalyx::syntax::{parse_field_element, parse_number_field};

    // 1. Additive grammar: `field` and `field_element` remain ordinary symbols
    // in `input`, `condition_input`, `binding_input`, and `scope_input`.
    let c = &mut default_context();
    assert_eq!(parse("field", c).unwrap().display(c).unwrap(), "field");
    assert_eq!(
        parse("field_element", c).unwrap().display(c).unwrap(),
        "field_element"
    );
    assert_eq!(
        parse("field + field_element", c)
            .unwrap()
            .display(c)
            .unwrap(),
        "field + field_element"
    );
    assert_eq!(
        parse_condition("field == field_element", c)
            .unwrap()
            .display(c)
            .unwrap(),
        "field == field_element"
    );
    let (bound_name, bound_val) = parse_binding("field = field_element + 1", c).unwrap();
    assert_eq!(bound_name, "field");
    assert_eq!(bound_val.display(c).unwrap(), "1 + field_element");
    assert_eq!(
        parse_scope("field: real, field_element: nonzero", c)
            .unwrap()
            .len(),
        2
    );

    // 2. Valid `field_input` across degrees 1..=6 (real and non-real embeddings),
    // alternative local variable names, non-monic polynomials, whitespace, and
    // parenthesized subexpressions.
    let field_cases = [
        ("field(x - 3/2, 0)", 1_u64, 0_u64, "field(-3/2 + x, 0)"),
        ("field(x^2 + 1, 0)", 2, 0, "field(1 + x^2, 0)"),
        ("field(x^2 + 1, 1)", 2, 1, "field(1 + x^2, 1)"),
        ("field(2*t^2 + 2, 1)", 2, 1, "field(1 + x^2, 1)"),
        ("field(a^2 - 2, 0)", 2, 0, "field(-2 + x^2, 0)"),
        ("field(field^2 - 2, 1)", 2, 1, "field(-2 + x^2, 1)"),
        (
            "  field( (x^3 - 2) , (1 + 1) )  ",
            3,
            2,
            "field(-2 + x^3, 2)",
        ),
        ("field(x^3 - 2, 0)", 3, 0, "field(-2 + x^3, 0)"),
        ("field(x^4 + x + 1, 2)", 4, 2, "field(1 + x + x^4, 2)"),
        ("field(x^5 - 2, 4)", 5, 4, "field(-2 + x^5, 4)"),
        ("field(x^6 + x^3 + 1, 3)", 6, 3, "field(1 + x^3 + x^6, 3)"),
    ];
    for (src, deg, emb, expected) in field_cases {
        let mut fc = context(Limits::new().with_max_work(1_000_000));
        let f = parse_number_field(src, &mut fc).expect(src);
        assert_eq!(f.degree(), deg, "{src}");
        assert_eq!(f.embedding(), Some(emb), "{src}");
        assert_eq!(format_number_field(&f, &mut fc).unwrap(), expected, "{src}");
        let reparsed = parse_number_field(expected, &mut fc).unwrap();
        assert!(f.same_parent(&reparsed, &mut fc).unwrap(), "{src}");
    }

    // Distinct embeddings of the same minimal polynomial do not share a parent.
    let mut fc = default_context();
    let f0 = parse_number_field("field(x^2 + 1, 0)", &mut fc).unwrap();
    let f1 = parse_number_field("field(x^2 + 1, 1)", &mut fc).unwrap();
    assert!(!f0.same_parent(&f1, &mut fc).unwrap());
    assert_eq!(
        number_field_embedding(&f0, &mut fc)
            .unwrap()
            .format_display(&mut fc)
            .unwrap(),
        "croot(1 + x^2, 0)"
    );
    assert_eq!(
        number_field_embedding(&f1, &mut fc)
            .unwrap()
            .format_display(&mut fc)
            .unwrap(),
        "croot(1 + x^2, 1)"
    );

    // 3. Valid `element_input`: rationals, reductions, negatives, and inversions.
    let element_cases = [
        (
            "field_element(field(x^2 + 1, 1), a^(-1))",
            "field_element(field(1 + x^2, 1), -a)",
        ),
        (
            "field_element(field(t^2 + 1, 1), a^2)",
            "field_element(field(1 + x^2, 1), -1)",
        ),
        (
            "field_element(field(x^2 - 2, 1), (1 + a)^(-1))",
            "field_element(field(-2 + x^2, 1), -1 + a)",
        ),
        (
            "  field_element( field( x^3 - 2 , 2 ) , (a^2 + a + 1)^(-1) )  ",
            "field_element(field(-2 + x^3, 2), -1 + a)",
        ),
        (
            "field_element(field(x - 5/3, 0), 3*a - 5)",
            "field_element(field(-5/3 + x, 0), 0)",
        ),
        (
            "field_element(field(x^4 + x + 1, 2), a^4 + 2*a - 1/2)",
            "field_element(field(1 + x + x^4, 2), -3/2 + a)",
        ),
        // Canonical-term symbol parity: foreign symbols eliminated during
        // `Term` canonicalization or skipped in lazy `piecewise` reduce cleanly.
        (
            "field_element(field(x^2 + 1, 0), a + b - b)",
            "field_element(field(1 + x^2, 0), a)",
        ),
        (
            "field_element(field(x^2 + 1, 0), 0*b)",
            "field_element(field(1 + x^2, 0), 0)",
        ),
        (
            "field_element(field(x^2 + 1, 0), b^0)",
            "field_element(field(1 + x^2, 0), 1)",
        ),
        (
            "field_element(field(x^2 + 1, 0), piecewise(true, a, b))",
            "field_element(field(1 + x^2, 0), a)",
        ),
    ];
    for (src, expected) in element_cases {
        let mut ec = context(Limits::new().with_max_work(1_000_000));
        let elem = parse_field_element(src, &mut ec).expect(src);
        assert_eq!(elem.format_display(&mut ec).unwrap(), expected, "{src}");
        let reparsed = parse_field_element(expected, &mut ec).unwrap();
        assert_eq!(
            elem.equals(&reparsed, &mut ec).unwrap(),
            kalyx::Evidence::Proved
        );
        assert_eq!(ec.retained(), Storage::ZERO);
    }

    // 4. Input bytes, depth, Stage-1 & Stage-2 nodes, storage bytes, exponent,
    // work, and exhaustive 1..=K cancellation boundaries.
    let mut ib_ok = context(Limits::new().with_max_input_bytes(11));
    assert!(parse_number_field("field(x, 0)", &mut ib_ok).is_ok());
    let mut ib_fail = context(Limits::new().with_max_input_bytes(10));
    assert_limit(
        &parse_number_field("field(x, 0)", &mut ib_fail).unwrap_err(),
        LimitField::InputBytes,
        0,
        11,
    );
    assert_eq!(ib_fail.work_used(), 0);

    let mut eib_ok = context(Limits::new().with_max_input_bytes(29));
    assert!(parse_field_element("field_element(field(x, 0), a)", &mut eib_ok).is_ok());
    let mut eib_fail = context(Limits::new().with_max_input_bytes(28));
    assert_limit(
        &parse_field_element("field_element(field(x, 0), a)", &mut eib_fail).unwrap_err(),
        LimitField::InputBytes,
        0,
        29,
    );
    assert_eq!(eib_fail.work_used(), 0);

    // Stage-1 syntax node counts (`field(x, 0)` = 3, `field_element(field(x, 0), a)` = 5)
    // and Stage-1 limits firing before Stage-2 faults.
    assert_fault(
        &parse_number_field(
            "field(x, 0) 1",
            &mut context(Limits::new().with_max_nodes(3)),
        )
        .unwrap_err(),
        FaultKind::Syntax,
        12,
        13,
    );
    let err_n2 = parse_number_field(
        "field(x, 0) 1",
        &mut context(Limits::new().with_max_nodes(2)),
    )
    .unwrap_err();
    assert_limit(&err_n2, LimitField::Nodes, 0, 11);
    assert_eq!(err_n2.exceeded().unwrap().scope(), Some(LimitScope::Value));

    assert_fault(
        &parse_field_element(
            "field_element(field(x, 0), a) 1",
            &mut context(Limits::new().with_max_nodes(5)),
        )
        .unwrap_err(),
        FaultKind::Syntax,
        30,
        31,
    );
    let err_n4 = parse_field_element(
        "field_element(field(x, 0), a) 1",
        &mut context(Limits::new().with_max_nodes(4)),
    )
    .unwrap_err();
    assert_limit(&err_n4, LimitField::Nodes, 0, 29);
    assert_eq!(err_n4.exceeded().unwrap().scope(), Some(LimitScope::Value));

    assert_limit(
        &parse_number_field(
            "field(1/0, 0)",
            &mut context(Limits::new().with_max_nodes(2)),
        )
        .unwrap_err(),
        LimitField::Nodes,
        6,
        9,
    );
    assert_limit(
        &parse_number_field(
            "field(x^2 - 1, 0)",
            &mut context(Limits::new().with_max_depth(1)),
        )
        .unwrap_err(),
        LimitField::Depth,
        5,
        6,
    );

    // Exact `max_exponent` boundary and `u32::MAX` width cap on `k`.
    assert_fault(
        &parse_number_field(
            "field(x^2 + 1, 3)",
            &mut context(Limits::new().with_max_exponent(3)),
        )
        .unwrap_err(),
        FaultKind::OutsideDomain,
        0,
        17,
    );
    assert_limit(
        &parse_number_field(
            "field(x^2 + 1, 3)",
            &mut context(Limits::new().with_max_exponent(2)),
        )
        .unwrap_err(),
        LimitField::Exponent,
        15,
        16,
    );
    let u32_cap_err = parse_number_field(
        "field(x^2 + 1, 4294967296)",
        &mut context(Limits::new().with_max_exponent(u64::MAX)),
    )
    .unwrap_err();
    assert_limit(&u32_cap_err, LimitField::Exponent, 15, 25);
    assert_eq!(u32_cap_err.exceeded().unwrap().allowed(), u32::MAX as u64);

    assert!(
        parse_number_field("field(x, 0)", &mut context(Limits::new().with_max_depth(2))).is_ok()
    );
    assert_limit(
        &parse_number_field("field(x, 0)", &mut context(Limits::new().with_max_depth(1)))
            .unwrap_err(),
        LimitField::Depth,
        5,
        6,
    );
    assert!(
        parse_field_element(
            "field_element(field(x, 0), a)",
            &mut context(Limits::new().with_max_depth(3)),
        )
        .is_ok()
    );
    assert_limit(
        &parse_field_element(
            "field_element(field(x, 0), a)",
            &mut context(Limits::new().with_max_depth(2)),
        )
        .unwrap_err(),
        LimitField::Depth,
        19,
        20,
    );

    let sentinel = Storage::new(2, 16);
    let cancel_cases: [(&str, bool); 2] = [
        ("field(x^2 + 1, 1)", false),
        ("field_element(field(x^2 + 1, 1), (1 + a)^(-1))", true),
    ];
    for (src, is_elem) in cancel_cases {
        let run_entry = |limits: Limits| -> Result<(), Error> {
            let mut c = context(limits);
            let reserved = c.reserve(sentinel).unwrap();
            let res = if is_elem {
                parse_field_element(src, &mut c).map(|_| ())
            } else {
                parse_number_field(src, &mut c).map(|_| ())
            };
            assert_eq!(c.retained(), sentinel, "{src}: retained drift");
            c.release(reserved);
            res
        };
        let find_min = |mut lo: u64, mut hi: u64, make: &dyn Fn(u64) -> Limits| -> u64 {
            while lo < hi {
                let mid = lo + (hi - lo) / 2;
                if run_entry(make(mid)).is_ok() {
                    hi = mid;
                } else {
                    lo = mid + 1;
                }
            }
            lo
        };

        let peak_nodes = find_min(sentinel.nodes, 4_096, &|n| Limits::new().with_max_nodes(n));
        assert!(run_entry(Limits::new().with_max_nodes(peak_nodes)).is_ok());
        let err_nodes = run_entry(Limits::new().with_max_nodes(peak_nodes - 1)).unwrap_err();
        assert_eq!(err_nodes.kind(), ErrorKind::ResourceLimit);
        assert_eq!(
            err_nodes.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::Nodes)
        );
        assert!(err_nodes.span().is_some());

        let peak_bytes = find_min(sentinel.bytes, 1 << 20, &|b| {
            Limits::new().with_max_storage_bytes(b)
        });
        assert!(run_entry(Limits::new().with_max_storage_bytes(peak_bytes)).is_ok());
        let err_bytes =
            run_entry(Limits::new().with_max_storage_bytes(peak_bytes - 1)).unwrap_err();
        assert_eq!(err_bytes.kind(), ErrorKind::ResourceLimit);
        assert_eq!(
            err_bytes.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::StorageBytes)
        );
        assert!(err_bytes.span().is_some());
        let exact_work = {
            let mut c = default_context();
            if is_elem {
                let _ = parse_field_element(src, &mut c).unwrap();
            } else {
                let _ = parse_number_field(src, &mut c).unwrap();
            }
            c.work_used()
        };
        assert!(exact_work > 0);
        let mut ok_ctx = context(Limits::new().with_max_work(exact_work));
        let reserved = ok_ctx.reserve(sentinel).unwrap();
        if is_elem {
            assert!(parse_field_element(src, &mut ok_ctx).is_ok());
        } else {
            assert!(parse_number_field(src, &mut ok_ctx).is_ok());
        }
        assert_eq!(ok_ctx.retained(), sentinel);
        ok_ctx.release(reserved);

        let mut short_ctx = context(Limits::new().with_max_work(exact_work - 1));
        let reserved = short_ctx.reserve(sentinel).unwrap();
        let err = if is_elem {
            parse_field_element(src, &mut short_ctx).unwrap_err()
        } else {
            parse_number_field(src, &mut short_ctx).unwrap_err()
        };
        assert_eq!(err.kind(), ErrorKind::ResourceLimit);
        assert_eq!(
            err.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::Work)
        );
        assert!(err.span().is_some());
        assert_eq!(short_ctx.retained(), sentinel);
        short_ctx.release(reserved);

        let total_polls = {
            let probe = CountingProbe::never();
            let c = &mut observed_context(Limits::new(), &probe);
            if is_elem {
                let _ = parse_field_element(src, c).unwrap();
            } else {
                let _ = parse_number_field(src, c).unwrap();
            }
            probe.polls()
        };
        assert!(total_polls > 10);
        for k in 1..=total_polls {
            let probe = CountingProbe::after(k - 1);
            let c = &mut observed_context(Limits::new(), &probe);
            let reserved = c.reserve(sentinel).unwrap();
            let err = if is_elem {
                parse_field_element(src, c).unwrap_err()
            } else {
                parse_number_field(src, c).unwrap_err()
            };
            assert_eq!(err.kind(), ErrorKind::Cancelled, "{src} at poll {k}");
            let sp = err
                .span()
                .expect("cancelled parser error must carry a span");
            assert!(
                sp.end() <= src.len()
                    && src.is_char_boundary(sp.start())
                    && src.is_char_boundary(sp.end()),
                "{src} at poll {k}: invalid span {sp:?}"
            );
            assert_eq!(probe.polls(), k);
            assert_eq!(c.retained(), sentinel, "{src} retained drift at poll {k}");
            c.release(reserved);
            assert_eq!(c.retained(), Storage::ZERO);
        }
    }
}

#[test]
fn parse_number_field_and_parse_field_element_reject_invalid_inputs() {
    use kalyx::syntax::{parse_field_element, parse_number_field};

    // 1. Calling `field(...)` or `field_element(...)` in `input` value position
    // fails with `Fault(Syntax)` at the head name alone.
    let c = &mut default_context();
    assert_fault(
        &parse("field(x^2 + 1, 0)", c).unwrap_err(),
        FaultKind::Syntax,
        0,
        5,
    );
    assert_fault(
        &parse("field_element(field(x^2 + 1, 0), a)", c).unwrap_err(),
        FaultKind::Syntax,
        0,
        13,
    );
    assert_fault(
        &parse_condition("field(x^2 + 1, 0) == 0", c).unwrap_err(),
        FaultKind::Syntax,
        0,
        5,
    );

    // 2. Stage-1 syntax errors for `field_input` (exact spans, and Stage 1
    // rejects malformed syntax before Stage 2 factoring or evaluation).
    let bad_field_syntax: [(&str, FaultKind, usize, usize); 15] = [
        ("", FaultKind::Syntax, 0, 0),
        ("foo(x^2 + 1, 0)", FaultKind::Syntax, 0, 3),
        ("field", FaultKind::Syntax, 5, 5),
        ("(field(x^2 + 1, 0))", FaultKind::Syntax, 0, 1),
        ("field()", FaultKind::Syntax, 0, 7),
        ("field(x^2 + 1)", FaultKind::Syntax, 0, 14),
        ("field(x^2 + 1, 0, 1)", FaultKind::Syntax, 0, 20),
        ("field(x^2 + 1, )", FaultKind::Syntax, 15, 16),
        ("field(x^2 + 1, 0) + 1", FaultKind::Syntax, 18, 19),
        ("field(field(x^2 + 1, 0), 0)", FaultKind::Syntax, 6, 11),
        ("field(x^2 - 1, )", FaultKind::Syntax, 15, 16),
        ("field(1/0, )", FaultKind::Syntax, 11, 12),
        ("field(x^2 + 1, 0", FaultKind::Syntax, 16, 16),
        ("field(x^2 + 1: 0)", FaultKind::Syntax, 13, 14),
        (
            "field(derivative(x^2, pi, 1), 0)",
            FaultKind::Unsupported,
            22,
            24,
        ),
    ];
    for (src, kind, start, end) in bad_field_syntax {
        let mut fc = default_context();
        assert_fault(
            &parse_number_field(src, &mut fc).unwrap_err(),
            kind,
            start,
            end,
        );
        assert_eq!(fc.retained(), Storage::ZERO);
    }

    // 3. Stage-2 domain and polynomial errors for `field_input`.
    let bad_field_semantic: [(&str, FaultKind, usize, usize); 14] = [
        ("field(5, 0)", FaultKind::OutsideDomain, 6, 7),
        ("field(x - x, 0)", FaultKind::OutsideDomain, 6, 11),
        ("field(x + y, 0)", FaultKind::OutsideDomain, 6, 11),
        ("field(sin(x), 0)", FaultKind::NotPolynomial, 6, 12),
        ("field(1/x, 0)", FaultKind::NotPolynomial, 6, 9),
        ("field(x^2 + i, 0)", FaultKind::NotPolynomial, 6, 13),
        ("field(x^2 - 1, 0)", FaultKind::OutsideDomain, 0, 17),
        ("field((x - 1)^2, 0)", FaultKind::OutsideDomain, 0, 19),
        ("field(x^2 + 1, 2)", FaultKind::OutsideDomain, 0, 17),
        ("field(x^2 + 1, -1)", FaultKind::OutsideDomain, 15, 17),
        ("field(x^2 + 1, 1/2)", FaultKind::OutsideDomain, 15, 18),
        ("field(x^2 + 1, k)", FaultKind::OutsideDomain, 15, 16),
        ("field(1/0, 0)", FaultKind::DivisionByZero, 6, 9),
        (
            "field(x^(1/2) + 1, 0)",
            FaultKind::NonIntegerExponent,
            8,
            13,
        ),
    ];
    for (src, kind, start, end) in bad_field_semantic {
        let mut fc = default_context();
        assert_fault(
            &parse_number_field(src, &mut fc).unwrap_err(),
            kind,
            start,
            end,
        );
        assert_eq!(fc.retained(), Storage::ZERO);
    }
    assert_limit(
        &parse_number_field("field(x^2 + 1, 9999999999)", &mut default_context()).unwrap_err(),
        LimitField::Exponent,
        15,
        25,
    );

    // 4. Stage-1 syntax errors for `element_input` (including two-stage guarantee
    // that syntax errors in `e` fail before factoring a reducible `field`).
    let bad_elem_syntax: [(&str, FaultKind, usize, usize); 14] = [
        ("", FaultKind::Syntax, 0, 0),
        ("field(x^2 + 1, 0)", FaultKind::Syntax, 0, 5),
        ("field_element", FaultKind::Syntax, 13, 13),
        ("field_element()", FaultKind::Syntax, 0, 15),
        ("field_element(field(x^2 + 1, 0))", FaultKind::Syntax, 0, 32),
        (
            "field_element(field(x^2 + 1, 0), a, b)",
            FaultKind::Syntax,
            0,
            38,
        ),
        (
            "field_element(field(x^2 + 1, 0), )",
            FaultKind::Syntax,
            33,
            34,
        ),
        ("field_element(x^2 + 1, a)", FaultKind::Syntax, 14, 15),
        (
            "field_element((field(x^2 + 1, 0)), a)",
            FaultKind::Syntax,
            14,
            15,
        ),
        ("field_element(field, a)", FaultKind::Syntax, 19, 20),
        (
            "field_element(field(x^2 + 1, 0) + 1, a)",
            FaultKind::Syntax,
            32,
            33,
        ),
        (
            "field_element(field(x^2 + 1, 0), a) + 1",
            FaultKind::Syntax,
            36,
            37,
        ),
        (
            "field_element(field(x^2 - 1, 0), 1 + )",
            FaultKind::Syntax,
            37,
            38,
        ),
        (
            "field_element(field(x^2 + 1, 0), field(x^2 + 1, 0))",
            FaultKind::Syntax,
            33,
            38,
        ),
    ];
    for (src, kind, start, end) in bad_elem_syntax {
        let mut ec = default_context();
        assert_fault(
            &parse_field_element(src, &mut ec).unwrap_err(),
            kind,
            start,
            end,
        );
        assert_eq!(ec.retained(), Storage::ZERO);
    }

    // 5. Stage-2 errors for `element_input`: non-`a` symbols -> `UnknownSymbol`
    // (including negative-power witnesses such as `0*b^(-1)`), division by
    // zero -> `DivisionByZero`, non-integer exponent -> `NonIntegerExponent`,
    // constants/calls/reducible field -> `OutsideDomain`.
    let bad_elem_semantic: [(&str, FaultKind, usize, usize); 12] = [
        (
            "field_element(field(x^2 + 1, 0), x)",
            FaultKind::UnknownSymbol,
            33,
            34,
        ),
        (
            "field_element(field(x^2 + 1, 0), a + b)",
            FaultKind::UnknownSymbol,
            33,
            38,
        ),
        (
            "field_element(field(x^2 + 1, 0), 0*b^(-1))",
            FaultKind::UnknownSymbol,
            33,
            41,
        ),
        (
            "field_element(field(x^2 + 1, 0), field)",
            FaultKind::UnknownSymbol,
            33,
            38,
        ),
        (
            "field_element(field(x^2 + 1, 0), 1/(a^2 + 1))",
            FaultKind::DivisionByZero,
            33,
            44,
        ),
        (
            "field_element(field(x^2 + 1, 0), 1/0)",
            FaultKind::DivisionByZero,
            33,
            36,
        ),
        (
            "field_element(field(x^2 + 1, 0), a^(1/2))",
            FaultKind::NonIntegerExponent,
            35,
            40,
        ),
        (
            "field_element(field(x^2 + 1, 0), pi)",
            FaultKind::OutsideDomain,
            33,
            35,
        ),
        (
            "field_element(field(x^2 + 1, 0), i)",
            FaultKind::OutsideDomain,
            33,
            34,
        ),
        (
            "field_element(field(x^2 + 1, 0), sin(a))",
            FaultKind::OutsideDomain,
            33,
            39,
        ),
        (
            "field_element(field(x^2 - 1, 0), a)",
            FaultKind::OutsideDomain,
            14,
            31,
        ),
        (
            "field_element(field(sin(x), 0), a)",
            FaultKind::NotPolynomial,
            20,
            26,
        ),
    ];
    for (src, kind, start, end) in bad_elem_semantic {
        let mut ec = default_context();
        assert_fault(
            &parse_field_element(src, &mut ec).unwrap_err(),
            kind,
            start,
            end,
        );
        assert_eq!(ec.retained(), Storage::ZERO);
    }

    // 6. 2 MiB thread stack: deeply nested polynomial and element expressions
    // parse and build strictly iteratively without stack overflow.
    on_small_stack(|| {
        let depth = 500_usize;
        let deep_field = format!(
            "field({}x^2 + 1{}, 1)",
            "(".repeat(depth),
            ")".repeat(depth)
        );
        let mut fc = Context::new(
            Limits::new()
                .with_max_depth((depth as u64) + 32)
                .with_max_work(10_000_000),
            CancelFlag::new(),
        );
        let f = parse_number_field(&deep_field, &mut fc).unwrap();
        assert_eq!(f.degree(), 2);
        assert_eq!(f.embedding(), Some(1));

        let deep_elem = format!(
            "field_element(field(x^2 + 1, 1), {}a + 1{})",
            "(".repeat(depth),
            ")".repeat(depth)
        );
        let mut ec = Context::new(
            Limits::new()
                .with_max_depth((depth as u64) + 32)
                .with_max_work(10_000_000),
            CancelFlag::new(),
        );
        let e = parse_field_element(&deep_elem, &mut ec).unwrap();
        assert_eq!(
            e.format_display(&mut ec).unwrap(),
            "field_element(field(1 + x^2, 1), 1 + a)"
        );

        // Also stress Stage-2 (`run_build_into` + `FieldElement::from_term`)
        // with a deeply nested arithmetic chain on the same 2 MiB stack.
        let chain_depth = 200_usize;
        let mut chain = String::from("1");
        for _ in 0..chain_depth {
            chain = format!("1 + a*({chain})");
        }
        let deep_stage2 = format!("field_element(field(x^2 + 1, 1), {chain})");
        let mut s2c = Context::new(
            Limits::new()
                .with_max_input_bytes((deep_stage2.len() as u64) + 64)
                .with_max_depth((chain_depth as u64) * 4 + 64)
                .with_max_nodes(50_000)
                .with_max_storage_bytes(10_000_000)
                .with_max_work(50_000_000),
            CancelFlag::new(),
        );
        let s2e = parse_field_element(&deep_stage2, &mut s2c).unwrap();
        // Sum_{k=0}^{200} i^k = (1 + i - 1 - i) * 50 + i^200 = 1.
        assert_eq!(
            s2e.format_display(&mut s2c).unwrap(),
            "field_element(field(1 + x^2, 1), 1)"
        );
    });
}
