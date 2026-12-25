//! 10,000 random requests from a fixed seed, each run through `execute` and
//! written with `serialize`: none panics, every outcome is a value, a state
//! or an error of a kind that a request without a deadline or a cancellation
//! may end with, and every error has its fallback line, with at most the
//! nested frames that the contract bounds.
//!
//! The requests fall into four categories with fixed counts: 4,000 general
//! requests, with random operations, variables, inputs and limits, some of
//! them with an entry of the operand table; 2,000 with exponents near
//! $2^{32}$, near $2^{63}$ and near the `u64` bound; 2,000 under limits with
//! fields at their largest value, `u64::MAX`, all of them or one at a time;
//! and 2,000 with deeply nested inputs, up to 20,000 levels, under the
//! default `max_depth` and under raised ones.
//! Request `i` is generated from the seed `SEED + i` alone, so a failing
//! request is reproduced from the index and the seed that the failure
//! prints.
//!
//! `max_integer_bits` is the limit that bounds a power of numbers before it
//! is computed, and the work of a power is charged before it is computed,
//! by the machine words of the operands of its squarings and
//! multiplications. With `max_exponent` and `max_integer_bits` both at
//! `u64::MAX`, a power such as $3^{4294967023}$ therefore fails at once
//! under the default `max_work`; with `max_work` raised far enough as well,
//! it is computed in full, for minutes, before any limit can stop it: a
//! primitive operation is not interrupted, and real memory and CPU time are
//! bounded by the host, as the command contract states. So that the test
//! ends in bounded time, the exponent category still keeps
//! `max_integer_bits` at most $2^{20}$, and the inputs of the category of
//! largest limits, where `max_work` can be `u64::MAX`, keep their size and
//! the degrees of their powers small.

#![allow(
    clippy::expect_used,
    clippy::unwrap_used,
    clippy::panic,
    reason = "the test panics with the seed and the index of a failing request"
)]

use std::collections::BTreeMap;
use std::panic::{AssertUnwindSafe, catch_unwind};

use kalyx::command::{Answer, serialize};
use kalyx::context::{CancelFlag, Storage};
use kalyx::{
    Context, ErrorKind, FaultKind, LimitField, LimitId, Limits, Outcome, Request, Settled, execute,
};

/// The seed of the requests.
const SEED: u64 = 0x5EED_0000_0000_0203;

/// The categories, in the order of the requests, with their counts.
const CATEGORIES: [(Category, u64); 4] = [
    (Category::General, 4_000),
    (Category::Exponents, 2_000),
    (Category::LargestLimits, 2_000),
    (Category::Deep, 2_000),
];

/// The deepest nesting of the deep category.
const DEEPEST: u64 = 20_000;

/// The contract of the command entry, which states the bound $d$ of the
/// nested frames of an error.
const CONTRACT: &str = include_str!("../docs/components/command/contract.md");

/// The most nested frames of an error, the bound $d$ as the contract of the
/// command entry states it, `$d = <n>$`, the same wherever it does; a unit
/// test of the command entry checks that this is the constant of the
/// library.
fn nested_frames() -> usize {
    let stated: Vec<usize> = CONTRACT
        .split("$d = ")
        .skip(1)
        .map(|rest| rest.split_once('$').unwrap().0.parse().unwrap())
        .collect();
    assert!(!stated.is_empty(), "the contract states d");
    assert!(
        stated.windows(2).all(|pair| pair[0] == pair[1]),
        "{stated:?}"
    );
    stated[0]
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Category {
    General,
    Exponents,
    LargestLimits,
    Deep,
}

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

    fn below(&mut self, bound: u64) -> u64 {
        self.next() % bound
    }

    fn pick<T: Copy>(&mut self, items: &[T]) -> T {
        items[self.below(items.len() as u64) as usize]
    }
}

// ---------------------------------------------------------------------------
// The generators

/// An operation: mostly those of the dispatch table, including `alg-at`,
/// `rel-and`, `rel-or`, `rel-not`, `contains`, and `field-value` which enter
/// nested categories, and sometimes another.
fn operation(random: &mut SplitMix64) -> &'static str {
    random.pick(&[
        "eval",
        "expand",
        "diff",
        "eval",
        "expand",
        "diff",
        "eval",
        "expand",
        "diff",
        "alg-at",
        "rel-and",
        "rel-or",
        "rel-not",
        "contains",
        "field-value",
        "solve",
        "",
        "EVAL",
    ])
}

/// One of three operations that read a polynomial and require no role, for the
/// categories that test the boundaries of the operations: a sample, not the
/// dispatch table. Another list would change the cases of the seeds.
fn polynomial_operation(random: &mut SplitMix64) -> &'static str {
    random.pick(&["eval", "expand", "diff"])
}

/// A variable: mostly valid, sometimes empty, reserved or malformed.
fn variable(random: &mut SplitMix64) -> &'static str {
    random.pick(&[
        "x", "x", "x", "t", "y", "X", "x_1", "", "pi", "1x", "x y", "\u{e9}",
    ])
}

/// A leaf of an expression: symbols, small and large numbers, decimals and
/// now and then a stray character.
fn leaf(random: &mut SplitMix64) -> String {
    match random.below(12) {
        0 => random.next().to_string(),
        1 => format!("{}.{}", random.below(1000), random.below(1000)),
        2 => format!("{}/{}", random.below(100), random.below(100)),
        3 => random
            .pick(&[
                "#", "1.2.3", ")", "(", "^", "\t", "\u{3be}", "sin(x)", "x y", "",
            ])
            .to_owned(),
        _ => random
            .pick(&[
                "x", "t", "y", "X", "1", "2", "3", "1/2", "0.5", "12", "0", "x_1", "-1",
            ])
            .to_owned(),
    }
}

/// A random expression of the grammar, with every operator and
/// parentheses, and faults: divisions by zero, exponents that are not
/// integers and stray characters.
fn expression(random: &mut SplitMix64, depth: u32) -> String {
    if depth == 0 || random.below(4) == 0 {
        return leaf(random);
    }
    let left = expression(random, depth - 1);
    match random.below(10) {
        0 => format!("-{left}"),
        1 => format!("({left})"),
        2 => format!(
            "{left}^{}",
            random.pick(&["2", "3", "0", "(-1)", "5", "17"])
        ),
        3 => format!(
            "{left}^{}",
            random.pick(&["x", "(1/2)", "300", "0.5", "(2^3)"])
        ),
        4 => format!("{left}/{}", random.pick(&["0", "2", "(x-x)", "x", "(1-1)"])),
        5 => format!("({left})*({})", expression(random, depth - 1)),
        6 => format!(" {left} "),
        _ => {
            let operator = random.pick(&[" + ", "-", "*", " - ", "+", "/"]);
            format!("{left}{operator}{}", expression(random, depth - 1))
        }
    }
}

/// Limits of a general request: the defaults, or the defaults with one
/// field set to a small value, to 0 or to any value.
fn general_limits(random: &mut SplitMix64) -> Limits {
    let value = match random.below(3) {
        0 => random.below(64),
        1 => random.below(100_000),
        _ => random.next(),
    };
    with_field(Limits::new(), random.below(12), value)
}

/// `limits` with field `field`, from 0 to 8 in the order of `Limits`, set
/// to `value`; any other number leaves them as they are.
fn with_field(limits: Limits, field: u64, value: u64) -> Limits {
    match field {
        0 => limits.with_max_work(value),
        1 => limits.with_max_input_bytes(value),
        2 => limits.with_max_output_bytes(value),
        3 => limits.with_max_depth(value),
        4 => limits.with_max_nodes(value),
        5 => limits.with_max_storage_bytes(value),
        6 => limits.with_max_integer_bits(value),
        7 => limits.with_max_exponent(value),
        8 => limits.with_max_frames(value),
        _ => limits,
    }
}

/// A general request.
fn general(random: &mut SplitMix64) -> (Request, Limits) {
    let op = operation(random);
    if op == "alg-at" {
        let var = random.pick(&["x", "x", "x", "t", "", "pi", "1x"]);
        let input = match random.below(8) {
            0 => "0/(x^2 - 2)".to_owned(),
            1 => "1/(x^2 - 2)".to_owned(),
            2 => "(x^2 + 1)/(x - 1)".to_owned(),
            3 => "(t^2 + 1)/(t - 1)".to_owned(),
            4 => "x^2 + 1".to_owned(),
            5 => "sin(x)".to_owned(),
            6 => String::new(),
            _ => bounded_expression(random),
        };
        let point = random.pick(&[
            "root(x^2 - 2, 1)",
            "root(t^2 - 2, 1)",
            "root(x^3 - 3*x + 1, 1)",
            "1/2",
            "0",
            "1/0",
            "x",
            "root(x^2 + 1, 0)",
        ]);
        let mut request = Request::new(op, var, &input)
            .with_input_version(random.next())
            .with_context_version(random.below(10))
            .with_settings_version(random.next());
        if random.below(10) != 0 {
            request = request.with_operand("point", point);
        }
        let limits = general_limits(random);
        return (request, limits);
    }
    if matches!(op, "rel-and" | "rel-or" | "rel-not") {
        let var = random.pick(&["x", "x", "x", "t", "", "pi", "1x"]);
        let cond_pool = [
            "1/x > 0",
            "x <= 2",
            "1/0 > 0",
            "x < y",
            "t^2 < 1",
            "t >= 1",
            "sin(x) > 0",
            "x",
            "",
        ];
        let input = random.pick(&cond_pool);
        let mut request = Request::new(op, var, input)
            .with_input_version(random.next())
            .with_context_version(random.below(10))
            .with_settings_version(random.next());
        if op != "rel-not" && random.below(10) != 0 {
            request = request.with_operand("right", random.pick(&cond_pool));
        }
        let limits = general_limits(random);
        return (request, limits);
    }
    if op == "contains" {
        let set_pool = [
            "Icc(0, root(x^2 - 2, 1))",
            "Ico(0, 1)",
            "union(Iio(-1), Icc(0, 2), Ioi(3))",
            "reals()",
            "union()",
            "Icc(2, 1)",
            "[0, 1)",
            "",
        ];
        let point_pool = [
            "root(x^2 - 2, 1)",
            "rootn(2, 2)",
            "1/2",
            "1",
            "0",
            "1/0",
            "x",
            "",
        ];
        let mut request = Request::new(op, "", random.pick(&set_pool))
            .with_input_version(random.next())
            .with_context_version(random.below(10))
            .with_settings_version(random.next());
        if random.below(10) != 0 {
            request = request.with_operand("point", random.pick(&point_pool));
        }
        let limits = if random.below(2) == 0 {
            Limits::new().with_max_work(40 + random.below(460))
        } else {
            general_limits(random)
        };
        return (request, limits);
    }
    if op == "field-value" {
        let field_pool = [
            "field(x^2 + 1, 1)",
            "field(x^2 - 2, 1)",
            "field(x^3 - 2, 2)",
            "field(t^2 + 1, 0)",
            "field(x^2 - 1, 0)",
            "field(x^2 + 1, 5)",
            "field(x^2 + 1)",
            "",
        ];
        let elem_pool = [
            "a",
            "a^2",
            "1 + 2*a",
            "a^(-1)",
            "(a^2 + a + 1)^(-1)",
            "1/(a^2 + 1)",
            "x + a",
            "pi",
            "",
        ];
        let mut request = Request::new(op, "", random.pick(&elem_pool))
            .with_input_version(random.next())
            .with_context_version(random.below(10))
            .with_settings_version(random.next());
        if random.below(10) != 0 {
            request = request.with_operand("field", random.pick(&field_pool));
        }
        let limits = if random.below(2) == 0 {
            Limits::new().with_max_work(500 + random.below(4_500))
        } else {
            general_limits(random)
        };
        return (request, limits);
    }
    let input = match random.below(25) {
        0 => String::new(),
        1 => "   ".to_owned(),
        _ => expression(random, 5),
    };
    let request = Request::new(op, variable(random), &input)
        .with_input_version(random.next())
        .with_context_version(random.below(10))
        .with_settings_version(random.next());
    let limits = general_limits(random);
    // Drawn after the rest, so the other fields stay those of a request
    // without a table.
    let request = match random.below(10) {
        0 => {
            let role = random.pick(&["scope", "order", "input", "", "x"]);
            request.with_operand(role, &expression(random, 2))
        }
        _ => request,
    };
    (request, limits)
}

/// An exponent near $2^{32}$, $2^{63}$ or the `u64` bound, written as a
/// literal or as an expression; some of them are beyond `u64`.
fn large_exponent(random: &mut SplitMix64) -> String {
    let near = |random: &mut SplitMix64, at: u128| {
        let offset = u128::from(random.below(2_001));
        (at + offset).saturating_sub(1_000).to_string()
    };
    match random.below(8) {
        0 | 1 => near(random, 1 << 32),
        2 => near(random, 1 << 63),
        3 => near(random, u128::from(u64::MAX)),
        4 => random
            .pick(&[
                "4294967295",
                "4294967296",
                "4294967297",
                "18446744073709551615",
                "18446744073709551616",
                "9223372036854775807",
                "9223372036854775808",
            ])
            .to_owned(),
        5 => random
            .pick(&[
                "(2^32)", "(2^32-1)", "(2^64-1)", "(2^64)", "(2^63)", "(4^16)",
            ])
            .to_owned(),
        _ => (u64::MAX - random.below(4)).to_string(),
    }
}

/// The largest `max_integer_bits` of the exponent category: $2^{20}$.
const WIDEST: u64 = 1 << 20;

/// A request with exponents near the bounds, on bases of every kind, under
/// the default limits, with `max_exponent` at `u64::MAX`, or with random
/// limits, `max_integer_bits` at most `WIDEST` in each case.
fn exponents(random: &mut SplitMix64) -> (Request, Limits) {
    let base = random.pick(&[
        "x", "2", "(-1)", "1", "0", "(1/2)", "(x+1)", "(-2)", "(3/7)", "x^2", "(1-x)", "t", "y",
    ]);
    let e = large_exponent(random);
    let f = large_exponent(random);
    let input = match random.below(9) {
        0 => format!("{base}^{e}"),
        1 => format!("{base}^(-{e})"),
        2 => format!("({base}^{e})^{f}"),
        3 => format!("{base}^{e}*{base}^(-{e})"),
        4 => format!("{base}^{e} - {base}^{e}"),
        5 => format!("{base}^{e}*{base}^{f}"),
        6 => format!("({base})^{e}/({base})^{e}"),
        7 => format!("{base}^{e} + {}", expression(random, 2)),
        _ => format!("x^{e}*x^{f}*x^{e}"),
    };
    let limits = match random.below(5) {
        0 => Limits::new(),
        1 => Limits::new().with_max_exponent(u64::MAX),
        2 => Limits::new().with_max_integer_bits(WIDEST),
        3 => Limits::new()
            .with_max_exponent(u64::MAX)
            .with_max_integer_bits(WIDEST),
        _ => {
            let limits = general_limits(random);
            limits.with_max_integer_bits(limits.max_integer_bits.min(WIDEST))
        }
    };
    (
        Request::new(polynomial_operation(random), "x", &input),
        limits,
    )
}

/// A leaf whose powers stay small: a symbol or a small number.
fn small_leaf(random: &mut SplitMix64) -> &'static str {
    random.pick(&[
        "x", "x", "t", "1", "2", "3", "1/2", "0.25", "0", "-1", "7/3", "(x+1)", "(1-x)",
    ])
}

/// An expression of bounded size and degree: sums and products of at most
/// four factors each, whose factors are leaves raised at most to the power
/// 12, now and then with a division or a fault.
fn bounded_expression(random: &mut SplitMix64) -> String {
    let terms = 1 + random.below(4);
    let mut text = String::new();
    for index in 0..terms {
        if index > 0 {
            text.push_str(random.pick(&[" + ", " - ", "+", "-"]));
        }
        let factors = 1 + random.below(4);
        for factor in 0..factors {
            if factor > 0 {
                text.push_str(random.pick(&["*", "*", "/"]));
            }
            text.push_str(small_leaf(random));
            match random.below(4) {
                0 => text.push_str(&format!("^{}", random.below(13))),
                1 => text.push_str(&format!("^(-{})", random.below(4))),
                2 if random.below(8) == 0 => text.push_str(random.pick(&["^(1/2)", "^x", "/0"])),
                _ => {}
            }
        }
    }
    text
}

/// A request under limits with fields at `u64::MAX`: every field, or one
/// field at a time, in turn.
fn largest_limits(random: &mut SplitMix64, index: u64) -> (Request, Limits) {
    let limits = if index.is_multiple_of(2) {
        (0..9).fold(Limits::new(), |limits, field| {
            with_field(limits, field, u64::MAX)
        })
    } else {
        with_field(Limits::new(), (index / 2) % 9, u64::MAX)
    };
    let input = bounded_expression(random);
    let variable = random.pick(&["x", "x", "x", "t"]);
    (
        Request::new(polynomial_operation(random), variable, &input),
        limits,
    )
}

/// A deeply nested input of up to `DEEPEST` levels, in one of seven
/// shapes, under the default limits, a `max_depth` just above or below its
/// depth, or `max_depth` at `u64::MAX`.
fn deep(random: &mut SplitMix64) -> (Request, Limits) {
    let levels = match random.below(3) {
        0 => 100 + random.below(1_000),
        1 => 1_000 + random.below(5_000),
        _ => 1 + random.below(DEEPEST),
    };
    let n = levels as usize;
    let leaf = random.pick(&["1", "x", "1/2", "t"]);
    let input = match random.below(7) {
        0 => format!("{}{leaf}{}", "(".repeat(n), ")".repeat(n)),
        1 => format!("{}{leaf}{}", "1+(".repeat(n), ")".repeat(n)),
        2 => format!("{}{leaf}{}", "(".repeat(n), "+1)".repeat(n)),
        3 => format!("{}{leaf}", "-".repeat(n)),
        4 => format!("{leaf}{}", "^1".repeat(n)),
        5 => format!("{}{leaf}{}", "x*(".repeat(n), ")".repeat(n)),
        _ => format!("{}{leaf}{}", "-(".repeat(n), ")".repeat(n)),
    };
    let limits = match random.below(4) {
        0 => Limits::new(),
        1 => Limits::new().with_max_depth(2 * levels + 2),
        2 => Limits::new().with_max_depth(levels / 2),
        _ => Limits::new().with_max_depth(u64::MAX),
    }
    .with_max_input_bytes(1 << 20);
    (
        Request::new(polynomial_operation(random), "x", &input),
        limits,
    )
}

/// Request `index` of `category`, generated from its own seed.
fn request(category: Category, index: u64) -> (Request, Limits) {
    let random = &mut SplitMix64(SEED.wrapping_add(index));
    match category {
        Category::General => general(random),
        Category::Exponents => exponents(random),
        Category::LargestLimits => largest_limits(random, index),
        Category::Deep => deep(random),
    }
}

/// Every request of the test, as its category and its index, in order:
/// the counts of `CATEGORIES`, with indices from 0 to 9,999.
fn schedule() -> Vec<(Category, u64)> {
    let mut all = Vec::new();
    let mut index = 0;
    for (category, count) in CATEGORIES {
        for _ in 0..count {
            all.push((category, index));
            index += 1;
        }
    }
    all
}

/// The levels of nesting of an input of the deep category: the most
/// parentheses, minus signs or powers `^1` that it holds.
fn levels(input: &str) -> u64 {
    let parentheses = input.matches('(').count();
    let minus = input.matches('-').count();
    let powers = input.matches("^1").count();
    parentheses.max(minus).max(powers) as u64
}

/// The decimal literals of `input`.
fn literals(input: &str) -> Vec<u128> {
    input
        .split(|character: char| !character.is_ascii_digit())
        .filter_map(|digits| digits.parse().ok())
        .collect()
}

/// Whether `input` holds an exponent near $2^{32}$: a literal within 1,000
/// of it, or `(2^32)` or `(2^32-1)`.
fn near_two_to_the_32(input: &str) -> bool {
    literals(input)
        .iter()
        .any(|value| value.abs_diff(1 << 32) <= 1_000)
        || input.contains("(2^32)")
        || input.contains("(2^32-1)")
}

/// Whether `input` holds an exponent near the `u64` bound: a literal within
/// 1,000 of `u64::MAX`, or `(2^64-1)` or `(2^64)`.
fn near_the_u64_bound(input: &str) -> bool {
    literals(input)
        .iter()
        .any(|value| value.abs_diff(u128::from(u64::MAX)) <= 1_000)
        || input.contains("(2^64-1)")
        || input.contains("(2^64)")
}

// ---------------------------------------------------------------------------
// The property

/// Whether `kind` may end a request that has no deadline and no
/// cancellation: a `ResourceLimit` or a fault of the input. `Internal`, a
/// defect of the library, may not, and neither may `VariableMismatch`, a
/// fault of the input that no operation of these categories reaches.
fn is_listed(kind: ErrorKind) -> bool {
    matches!(
        kind,
        ErrorKind::ResourceLimit
            | ErrorKind::Fault(
                FaultKind::Syntax
                    | FaultKind::UnknownSymbol
                    | FaultKind::DivisionByZero
                    | FaultKind::NonIntegerExponent
                    | FaultKind::NotPolynomial
                    | FaultKind::Unsupported
                    | FaultKind::OutsideDomain
                    | FaultKind::InvalidInterval
            )
    )
}

/// Runs one request and its line, and returns the name of its result:
/// `value`, `state` or the kind of its error, with the limit for a
/// `ResourceLimit`. Fails when the outcome or the error of `serialize` is
/// not listed, a line is not one whole line, or an error has more nested
/// frames than the bound or no fallback line under
/// `Context::new(Limits::new(), CancelFlag::new())`.
fn check(request: &Request, limits: Limits, nested: usize) -> Result<String, String> {
    let mut own = Context::new(limits, CancelFlag::new());
    let outcome = execute(request, &mut own);
    let name = match outcome.result() {
        Ok(Settled::Value(_)) => "value".to_owned(),
        Ok(Settled::State(state)) => format!("state {state:?}"),
        Ok(other) => return Err(format!("an unknown result: {other:?}")),
        Err(error) if !is_listed(error.kind()) => {
            return Err(format!("an error of a kind not listed: {error:?}"));
        }
        Err(error) => match error.exceeded().map(|exceeded| exceeded.id()) {
            Some(LimitId::Field(field)) => format!("ResourceLimit {}", field.name()),
            Some(other) => format!("ResourceLimit {other:?}"),
            None => format!("{:?}", error.kind()),
        },
    };
    if let Err(error) = outcome.result() {
        if error.frames().len().saturating_sub(1) > nested {
            return Err(format!("more nested frames than the bound: {error:?}"));
        }
        let fresh = &mut Context::new(Limits::new(), CancelFlag::new());
        match serialize(&outcome, fresh) {
            Ok(line) if line.last() == Some(&b'\n') => {}
            Ok(line) => return Err(format!("not one whole fallback line: {line:?}")),
            Err(error) => return Err(format!("the fallback line failed: {error:?}")),
        }
    }
    let line = match serialize(&outcome, &mut own) {
        Ok(line) => Some(line),
        Err(error) if error.kind() != ErrorKind::ResourceLimit => {
            return Err(format!("serialize failed with {error:?}"));
        }
        Err(_) if outcome.result().is_err() => {
            let fresh = &mut Context::new(Limits::new(), CancelFlag::new());
            match serialize(&outcome, fresh) {
                Ok(line) => Some(line),
                Err(error) => return Err(format!("the fallback line failed: {error:?}")),
            }
        }
        Err(_) => None,
    };
    if let Some(line) = line {
        let newlines = line.iter().filter(|byte| **byte == b'\n').count();
        if newlines != 1 || line.last() != Some(&b'\n') {
            return Err(format!("not one whole line: {line:?}"));
        }
    }
    Ok(name)
}

// 10,000 requests from the fixed seed `SEED`, in four categories of exactly
// 4,000, 2,000, 2,000 and 2,000 requests, counted as they run, never panic,
// and every outcome and every line is listed; every error is written under a
// fresh context with the default limits and has at most $d = 1$ nested
// frame, and some general requests have an operand table. A failing or
// panicking request is reported with its category, its index and the seed,
// from which `request` generates it again. Each category reaches values and
// the errors of its boundaries: exponents and depths beyond their limits
// fail with `ResourceLimit` naming `max_exponent`, `max_integer_bits` or
// `max_depth`, and the same inputs under raised limits give values; at least
// 100 deep inputs nested beyond the default `max_depth` give values.
#[test]
fn ten_thousand_random_requests_never_panic() {
    assert_eq!(
        CATEGORIES,
        [
            (Category::General, 4_000),
            (Category::Exponents, 2_000),
            (Category::LargestLimits, 2_000),
            (Category::Deep, 2_000),
        ]
    );
    let mut seen: BTreeMap<Category, BTreeMap<String, u64>> = BTreeMap::new();
    let mut ran = 0;
    let mut deep_values_beyond_default = 0;
    let mut tables = 0;
    let nested = nested_frames();
    for (category, index) in schedule() {
        assert_eq!(index, ran, "the requests run in the order of their indices");
        let (request, limits) = request(category, index);
        let found = catch_unwind(AssertUnwindSafe(|| check(&request, limits, nested)));
        let reproduce = || {
            format!(
                "request {index} of {category:?}, seed {SEED:#x} + {index}: {request:?} under {limits:?}"
            )
        };
        let name = match found {
            Ok(Ok(name)) => name,
            Ok(Err(message)) => panic!("{}: {message}", reproduce()),
            Err(_) => panic!("{}: panicked", reproduce()),
        };
        if !request.operands.is_empty() {
            tables += 1;
        }
        if category == Category::Deep
            && name == "value"
            && levels(&request.input) > Limits::new().max_depth
        {
            deep_values_beyond_default += 1;
        }
        *seen.entry(category).or_default().entry(name).or_default() += 1;
        ran += 1;
    }
    for (category, names) in &seen {
        println!("{category:?}: {names:?}");
    }
    assert_eq!(ran, 10_000);
    for (category, count) in CATEGORIES {
        assert_eq!(seen[&category].values().sum::<u64>(), count, "{category:?}");
    }
    println!("Deep: {deep_values_beyond_default} values beyond the default max_depth");
    assert!(deep_values_beyond_default >= 100);
    println!("General: {tables} requests with an operand table");
    assert!(tables >= 200, "{tables}");
    let has = |category: Category, name: &str| seen[&category].get(name).copied().unwrap_or(0) > 0;
    for category in [
        Category::General,
        Category::Exponents,
        Category::LargestLimits,
    ] {
        assert!(
            has(category, "value"),
            "{category:?}: {:?}",
            seen[&category]
        );
    }
    for name in [
        "Fault(Syntax)",
        "Fault(Unsupported)",
        "Fault(DivisionByZero)",
        "Fault(NonIntegerExponent)",
        "Fault(UnknownSymbol)",
        "Fault(NotPolynomial)",
        "Fault(OutsideDomain)",
        "ResourceLimit max_work",
    ] {
        assert!(
            has(Category::General, name),
            "{name}: {:?}",
            seen[&Category::General]
        );
    }
    for name in [
        "ResourceLimit max_exponent",
        "ResourceLimit max_integer_bits",
    ] {
        assert!(
            has(Category::Exponents, name),
            "{name}: {:?}",
            seen[&Category::Exponents]
        );
    }
    for name in ["value", "ResourceLimit max_depth"] {
        assert!(
            has(Category::Deep, name),
            "{name}: {:?}",
            seen[&Category::Deep]
        );
    }
}

// Each category generates its boundaries, checked on the requests alone,
// without running them: every request of the category of largest limits
// has a field at `u64::MAX`, the 1,000 of even index all nine and the
// others each field in turn; hundreds of exponent requests hold an exponent
// near $2^{32}$ and hundreds one near the `u64` bound, all under
// `max_integer_bits` of at most $2^{20}$; and every deep input is nested,
// most of them 100 levels or more, the deepest beyond 10,000 levels, with
// hundreds beyond the default `max_depth` under a `max_depth` that accepts
// them.
#[test]
fn the_categories_generate_their_boundaries() {
    let all = schedule();
    assert_eq!(all.len(), 10_000);
    let mut every_field = 0;
    let mut alone = [0_u64; 9];
    let mut near_32 = 0;
    let mut near_64 = 0;
    let mut hundred_levels = 0;
    let mut deepest = 0;
    let mut accepted_beyond_default = 0;
    let mut counts: BTreeMap<Category, u64> = BTreeMap::new();
    for (category, index) in all {
        *counts.entry(category).or_default() += 1;
        let (request, limits) = request(category, index);
        let at_max: Vec<usize> = LimitField::ALL
            .iter()
            .enumerate()
            .filter(|(_, field)| limits.get(**field) == u64::MAX)
            .map(|(position, _)| position)
            .collect();
        match category {
            Category::General => {}
            Category::Exponents => {
                assert!(limits.max_integer_bits <= WIDEST, "{index}: {limits:?}");
                near_32 += u64::from(near_two_to_the_32(&request.input));
                near_64 += u64::from(near_the_u64_bound(&request.input));
            }
            Category::LargestLimits => {
                match at_max.as_slice() {
                    [field] => alone[*field] += 1,
                    fields if fields.len() == 9 => every_field += 1,
                    fields => panic!("{index}: fields {fields:?} at u64::MAX in {limits:?}"),
                }
                assert_eq!(index % 2 == 0, at_max.len() == 9, "{index}");
            }
            Category::Deep => {
                let found = levels(&request.input);
                assert!(found >= 1, "{index}: {}", request.input);
                hundred_levels += u64::from(found >= 100);
                deepest = deepest.max(found);
                if found > Limits::new().max_depth && limits.max_depth >= 2 * found + 2 {
                    accepted_beyond_default += 1;
                }
            }
        }
    }
    println!(
        "every field {every_field}, one field {alone:?}, near 2^32 {near_32}, near the u64 bound {near_64}, 100 levels {hundred_levels}, deepest {deepest}, beyond the default and accepted {accepted_beyond_default}"
    );
    assert_eq!(counts.into_iter().collect::<Vec<_>>(), CATEGORIES.to_vec());
    assert_eq!(every_field, 1_000);
    assert_eq!(alone.iter().sum::<u64>(), 1_000);
    assert!(alone.iter().all(|count| *count >= 100), "{alone:?}");
    assert!(near_32 >= 600, "{near_32}");
    assert!(near_64 >= 800, "{near_64}");
    assert!(hundred_levels >= 1_500, "{hundred_levels}");
    assert!(deepest > 10_000, "{deepest}");
    assert!(accepted_beyond_default >= 600, "{accepted_beyond_default}");
}

// The requests are a function of their index and the seed alone: generated
// twice, request 7,321 is the same request under the same limits.
#[test]
fn a_request_is_generated_again_from_its_index() {
    assert_eq!(
        request(Category::LargestLimits, 7_321),
        request(Category::LargestLimits, 7_321)
    );
    assert_ne!(request(Category::General, 1), request(Category::General, 2));
}

// ---------------------------------------------------------------------------
// 1,000 random requests across the rational univariate algebra commands

/// The dedicated seed for rational algebra random requests.
const RATIONAL_ALGEBRA_SEED: u64 = 0x5EED_0000_0000_0400;

/// The number of random rational algebra requests.
const RATIONAL_ALGEBRA_CASES: u64 = 1_000;

/// All seven rational univariate algebra commands.
const RATIONAL_ALGEBRA_OPERATIONS: [&str; 7] = [
    "divrem",
    "gcd",
    "gcdex",
    "resultant",
    "discriminant",
    "compose",
    "squarefree",
];

fn algebra_role(operation: &str) -> Option<&'static str> {
    match operation {
        "divrem" => Some("divisor"),
        "gcd" | "gcdex" | "resultant" => Some("right"),
        "compose" => Some("inner"),
        _ => None,
    }
}

fn algebra_variable(random: &mut SplitMix64) -> &'static str {
    random.pick(&["x", "x", "x", "t", "t", "u", "1x", "pi", ""])
}

fn algebra_poly_term(random: &mut SplitMix64, var: &str) -> String {
    let coeff = random.pick(&[
        "0", "1", "-1", "2", "-3", "1/2", "-2/3", "3/5", "7/4", "11", "-13",
    ]);
    let exp = random.below(4);
    match exp {
        0 => coeff.to_owned(),
        1 => format!("{coeff}*{var}"),
        _ => format!("{coeff}*{var}^{exp}"),
    }
}

fn algebra_valid_poly(random: &mut SplitMix64, var: &str) -> String {
    let terms = 1 + random.below(3);
    let mut expr = algebra_poly_term(random, var);
    for _ in 1..terms {
        let op = random.pick(&[" + ", " - "]);
        expr.push_str(op);
        expr.push_str(&algebra_poly_term(random, var));
    }
    if random.below(5) == 0 {
        format!("({expr})*({var} + 1)")
    } else {
        expr
    }
}

fn algebra_operand_text(random: &mut SplitMix64, active_var: &str) -> String {
    let valid_var = match active_var {
        "t" | "u" => active_var,
        _ => "x",
    };
    match random.below(12) {
        0..=6 => algebra_valid_poly(random, valid_var),
        7 => random.pick(&["0", "1", "-5/3", "2^10"]).to_owned(),
        8 => random
            .pick(&["1/x", "x^(-1)", "x^(1/2)", "y + 1", "1/0", "(", ""])
            .to_owned(),
        9 => {
            let depth = 40 + random.below(140) as usize;
            format!(
                "{}({valid_var} + 1){}",
                "(".repeat(depth),
                ")".repeat(depth)
            )
        }
        10 => random
            .pick(&["x^5000", "x^4294967296", "2^200*x + 1"])
            .to_owned(),
        _ => format!("({valid_var} + 1/2)^2*({valid_var} - 1/3)"),
    }
}

fn algebra_limits(random: &mut SplitMix64) -> Limits {
    let base = if random.below(4) == 0 {
        Limits::new().with_max_depth(512)
    } else {
        Limits::new()
    };
    match random.below(10) {
        0 => base.with_max_work(1 + random.below(600)),
        1 => base.with_max_nodes(1 + random.below(24)),
        2 => base.with_max_storage_bytes(1 + random.below(120)),
        3 => base.with_max_integer_bits(1 + random.below(48)),
        4 => base.with_max_output_bytes(1 + random.below(48)),
        5 => base.with_max_depth(1 + random.below(64)),
        6 => base.with_max_frames(random.below(2)),
        _ => base,
    }
}

fn wide_algebra_limits() -> Limits {
    Limits::new()
        .with_max_work(u64::MAX)
        .with_max_input_bytes(1 << 20)
        .with_max_output_bytes(u64::MAX)
        .with_max_depth(1 << 20)
        .with_max_nodes(1 << 40)
        .with_max_storage_bytes(1 << 40)
        .with_max_integer_bits(1 << 16)
        .with_max_exponent(1 << 20)
        .with_max_frames(1 << 10)
}

fn rational_algebra_request(index: u64) -> (Request, Limits) {
    let mut random = SplitMix64(RATIONAL_ALGEBRA_SEED.wrapping_add(index));
    let op_idx = usize::try_from(index % (RATIONAL_ALGEBRA_OPERATIONS.len() as u64)).unwrap();
    let operation = RATIONAL_ALGEBRA_OPERATIONS[op_idx];
    let variable = algebra_variable(&mut random);
    let input = algebra_operand_text(&mut random, variable);
    let mut request = Request::new(operation, variable, &input)
        .with_input_version(random.below(100))
        .with_context_version(random.below(10))
        .with_settings_version(random.below(100));

    match algebra_role(operation) {
        Some(role) => match random.below(10) {
            0 => {}
            1 => {
                let rhs1 = algebra_operand_text(&mut random, variable);
                let rhs2 = algebra_operand_text(&mut random, variable);
                request = request.with_operand(role, &rhs1).with_operand(role, &rhs2);
            }
            2 => {
                let rhs = algebra_operand_text(&mut random, variable);
                let extra = algebra_operand_text(&mut random, variable);
                request = request
                    .with_operand(role, &rhs)
                    .with_operand("extra", &extra);
            }
            _ => {
                let rhs = algebra_operand_text(&mut random, variable);
                request = request.with_operand(role, &rhs);
            }
        },
        None => {
            if random.below(8) == 0 {
                let extra = algebra_operand_text(&mut random, variable);
                request = request.with_operand("right", &extra);
            }
        }
    }
    let limits = algebra_limits(&mut random);
    (request, limits)
}

fn outcome_status_tag(outcome: &kalyx::Outcome) -> String {
    match outcome.result() {
        Ok(Settled::Value(_)) => "value".to_owned(),
        Ok(Settled::State(state)) => format!("state:{state:?}"),
        Ok(other) => format!("other:{other:?}"),
        Err(err) => format!(
            "err:{:?}:{:?}:{}",
            err.kind(),
            err.exceeded()
                .map(|e| (e.id().clone(), e.allowed(), e.amount())),
            err.frames().len()
        ),
    }
}

/// Reads the fallback line byte bound `$B = <n>$` from the command contract.
fn fallback_bound() -> usize {
    let bounds: Vec<usize> = CONTRACT
        .split("$B = ")
        .skip(1)
        .filter_map(|after| {
            let (token, _) = after.split_once('$')?;
            token.parse().ok()
        })
        .collect();
    assert!(!bounds.is_empty(), "command contract states numeric $B");
    assert!(
        bounds.windows(2).all(|pair| pair[0] == pair[1]),
        "{bounds:?}"
    );
    bounds[0]
}

/// Verifies serialized output line kind (`value`, `answer`, `error`, `error-at`) and tab field count.
fn verify_line_format(line: &[u8]) -> Result<&'static str, String> {
    if line.last() != Some(&b'\n') {
        return Err(format!("serialized line lacks trailing newline: {line:?}"));
    }
    let body = &line[..line.len() - 1];
    if body.contains(&b'\n') {
        return Err(format!(
            "serialized line contains embedded newline: {line:?}"
        ));
    }
    let fields: Vec<&[u8]> = body.split(|b| *b == b'\t').collect();
    match fields.first().copied() {
        Some(b"value") if fields.len() == 5 => Ok("value"),
        Some(b"state") if fields.len() == 5 => Ok("state"),
        Some(b"answer")
            if fields.len() == 8
                && !matches!(fields.get(4).copied(), Some(b"real-ball" | b"complex-ball")) =>
        {
            Ok("answer")
        }
        Some(b"answer")
            if fields.len() == 9
                && matches!(fields.get(4).copied(), Some(b"real-ball" | b"complex-ball")) =>
        {
            Ok("answer")
        }
        Some(b"error") if fields.len() == 11 => Ok("error"),
        Some(b"error-at") if fields.len() == 12 => Ok("error-at"),
        _ => Err(format!(
            "unexpected serialized line tag or field count ({}): {line:?}",
            fields.len()
        )),
    }
}

fn verify_random_request_case(
    request: &Request,
    limits: Limits,
    nested: usize,
    max_fallback_bytes: usize,
    wide_limits: Limits,
    classify: impl FnOnce(&Outcome) -> Result<String, String>,
) -> Result<(String, String), String> {
    // Run twice to verify deterministic work, output, status, and retained cleanup.
    let mut ctx1 = Context::new(limits, CancelFlag::new());
    let out1 = execute(request, &mut ctx1);
    let name = classify(&out1)?;
    let ser1 = serialize(&out1, &mut ctx1);
    if ctx1.retained() != Storage::ZERO || ctx1.open_frames() != 0 {
        return Err(format!(
            "retained or frames changed on first run: {request:?}"
        ));
    }

    let mut ctx2 = Context::new(limits, CancelFlag::new());
    let out2 = execute(request, &mut ctx2);
    let ser2 = serialize(&out2, &mut ctx2);
    if ctx2.retained() != Storage::ZERO || ctx2.open_frames() != 0 {
        return Err(format!("retained or frames changed on rerun: {request:?}"));
    }

    if ctx1.work_used() != ctx2.work_used() || ctx1.output_used() != ctx2.output_used() {
        return Err(format!(
            "nondeterministic metering: ({}, {}) vs ({}, {})",
            ctx1.work_used(),
            ctx1.output_used(),
            ctx2.work_used(),
            ctx2.output_used()
        ));
    }
    if outcome_status_tag(&out1) != outcome_status_tag(&out2) {
        return Err(format!(
            "nondeterministic outcome: {} vs {}",
            outcome_status_tag(&out1),
            outcome_status_tag(&out2)
        ));
    }
    match (&ser1, &ser2) {
        (Ok(b1), Ok(b2)) if b1 == b2 => {
            verify_line_format(b1)?;
        }
        (Err(e1), Err(e2)) if e1.kind() == e2.kind() => {}
        _ => return Err("nondeterministic serialization outcome".to_owned()),
    }

    if let Err(error) = out1.result() {
        if error.frames().len().saturating_sub(1) > nested {
            return Err(format!("more nested frames than the bound: {error:?}"));
        }
        let mut fresh = Context::new(Limits::new(), CancelFlag::new());
        let fallback = serialize(&out1, &mut fresh)
            .map_err(|err| format!("fallback error serialization failed: {err:?}"))?;
        let tag = verify_line_format(&fallback)?;
        if tag != "error" && tag != "error-at" {
            return Err(format!("unexpected fallback tag {tag} for error outcome"));
        }
        if fallback.len() > max_fallback_bytes {
            return Err(format!(
                "fallback line length {} exceeded bound {max_fallback_bytes}",
                fallback.len()
            ));
        }
    }

    // Accepted outputs must also succeed identically under wide limits.
    if out1.result().is_ok() {
        let mut wide_ctx = Context::new(wide_limits, CancelFlag::new());
        let wide_out = execute(request, &mut wide_ctx);
        if outcome_status_tag(&wide_out) != outcome_status_tag(&out1) {
            return Err(format!(
                "accepted request changed outcome under wide limits: {} vs {}",
                outcome_status_tag(&out1),
                outcome_status_tag(&wide_out)
            ));
        }
        let wide_line = serialize(&wide_out, &mut wide_ctx).map_err(|err| {
            format!("accepted request failed serialization under wide limits: {err:?}")
        })?;
        verify_line_format(&wide_line)?;
        if let Ok(line1) = &ser1
            && line1 != &wide_line
        {
            return Err("accepted request line differed under wide limits".to_owned());
        }
    }

    Ok((request.operation.clone(), name))
}

fn verify_rational_algebra_case(
    request: &Request,
    limits: Limits,
    nested: usize,
    max_fallback_bytes: usize,
) -> Result<(String, String), String> {
    let name = check(request, limits, nested)?;
    verify_random_request_case(
        request,
        limits,
        nested,
        max_fallback_bytes,
        wide_algebra_limits(),
        |_| Ok(name),
    )
}

#[test]
fn seeded_random_rational_algebra_requests_never_panic() {
    let nested = nested_frames();
    let max_fallback_bytes = fallback_bound();
    let mut successes: BTreeMap<String, u64> = BTreeMap::new();
    let mut errors: BTreeMap<String, u64> = BTreeMap::new();
    let mut seen_fault = false;
    let mut seen_limit = false;

    for index in 0..RATIONAL_ALGEBRA_CASES {
        let (request, limits) = rational_algebra_request(index);
        let found = catch_unwind(AssertUnwindSafe(|| {
            verify_rational_algebra_case(&request, limits, nested, max_fallback_bytes)
        }));
        let (op, name) = match found {
            Ok(Ok(pair)) => pair,
            Ok(Err(message)) => panic!(
                "request {index} (seed {RATIONAL_ALGEBRA_SEED:#x}): {message}; {request:?} under {limits:?}"
            ),
            Err(_) => panic!(
                "request {index} (seed {RATIONAL_ALGEBRA_SEED:#x}) panicked: {request:?} under {limits:?}"
            ),
        };
        if name == "value" {
            *successes.entry(op).or_default() += 1;
        } else {
            if name.starts_with("Fault(") {
                seen_fault = true;
            } else if name.starts_with("ResourceLimit ") {
                seen_limit = true;
            }
            *errors.entry(op).or_default() += 1;
        }
    }

    println!("rational algebra successes: {successes:?}");
    println!("rational algebra errors: {errors:?}");
    assert!(seen_fault, "expected Fault errors across random batch");
    assert!(
        seen_limit,
        "expected ResourceLimit errors across random batch"
    );
    for op in RATIONAL_ALGEBRA_OPERATIONS {
        assert!(
            successes.get(op).copied().unwrap_or(0) > 0,
            "{op} had no successes: {successes:?}"
        );
        assert!(
            errors.get(op).copied().unwrap_or(0) > 0,
            "{op} had no errors: {errors:?}"
        );
    }
    let total_successes: u64 = successes.values().sum();
    let total_errors: u64 = errors.values().sum();
    assert_eq!(total_successes + total_errors, RATIONAL_ALGEBRA_CASES);
}

// ---------------------------------------------------------------------------
// 1,000 random requests across the real-root isolation, counting, and
// refinement commands

/// The dedicated seed for real-root random requests.
const REAL_ROOTS_SEED: u64 = 0x5EED_0000_0000_0206;

/// The number of random real-root requests.
const REAL_ROOTS_CASES: u64 = 1_000;

/// All three real-root commands.
const REAL_ROOTS_OPERATIONS: [&str; 3] = ["roots", "count-roots", "refine"];

fn real_roots_bound_text(random: &mut SplitMix64) -> String {
    random
        .pick(&[
            "-5", "-2", "-1", "-1/2", "0", "1/3", "1", "2", "5", "1 - 1", "x", "1/0", "(", "",
        ])
        .to_owned()
}

fn real_roots_width_text(random: &mut SplitMix64) -> String {
    random
        .pick(&[
            "1", "1/2", "1/16", "1/1000", "10", "0", "1 - 1", "-1/2", "-3", "x", "1/0", "(", "",
        ])
        .to_owned()
}

fn real_roots_input_text(random: &mut SplitMix64, active_var: &str) -> String {
    let valid_var = match active_var {
        "t" | "u" => active_var,
        _ => "x",
    };
    match random.below(12) {
        0..=5 => algebra_valid_poly(random, valid_var),
        6 => format!("({valid_var}^2 - 2)*({valid_var} - 1)^2"),
        7 => random.pick(&["0", "1", "-7/3", "2^10"]).to_owned(),
        8 => random
            .pick(&["1/x", "x^(-1)", "x^(1/2)", "y + 1", "1/0", "(", ""])
            .to_owned(),
        9 => {
            let depth = 40 + random.below(140) as usize;
            format!(
                "{}({valid_var} + 1){}",
                "(".repeat(depth),
                ")".repeat(depth)
            )
        }
        10 => random
            .pick(&["x^5000", "x^4294967296", "2^200*x + 1"])
            .to_owned(),
        _ => format!("({valid_var}^2 - 2)^2*({valid_var}^2 - 3)"),
    }
}

fn real_roots_request(index: u64) -> (Request, Limits) {
    let mut random = SplitMix64(REAL_ROOTS_SEED.wrapping_add(index));
    let op_idx = usize::try_from(index % (REAL_ROOTS_OPERATIONS.len() as u64)).unwrap();
    let operation = REAL_ROOTS_OPERATIONS[op_idx];
    let variable = algebra_variable(&mut random);
    let input = real_roots_input_text(&mut random, variable);
    let mut request = Request::new(operation, variable, &input)
        .with_input_version(random.below(100))
        .with_context_version(random.below(10))
        .with_settings_version(random.below(100));

    match operation {
        "roots" => {
            if random.below(8) == 0 {
                let role = random.pick(&["lower", "width", "extra"]);
                let text = real_roots_bound_text(&mut random);
                request = request.with_operand(role, &text);
            }
        }
        "count-roots" => match random.below(10) {
            0 => {}
            1 => {
                let lo = real_roots_bound_text(&mut random);
                request = request.with_operand("lower", &lo);
            }
            2 => {
                let hi = real_roots_bound_text(&mut random);
                request = request.with_operand("upper", &hi);
            }
            3 => {
                let role = random.pick(&["lower", "upper"]);
                let first = real_roots_bound_text(&mut random);
                let second = real_roots_bound_text(&mut random);
                request = request
                    .with_operand(role, &first)
                    .with_operand(role, &second);
            }
            4 => {
                let lo = real_roots_bound_text(&mut random);
                let hi = real_roots_bound_text(&mut random);
                let extra = real_roots_bound_text(&mut random);
                request = request
                    .with_operand("lower", &lo)
                    .with_operand("upper", &hi)
                    .with_operand("extra", &extra);
            }
            5 => {
                let lo = real_roots_bound_text(&mut random);
                let hi = real_roots_bound_text(&mut random);
                request = request
                    .with_operand("upper", &hi)
                    .with_operand("lower", &lo);
            }
            _ => {
                let lo = real_roots_bound_text(&mut random);
                let hi = real_roots_bound_text(&mut random);
                request = request
                    .with_operand("lower", &lo)
                    .with_operand("upper", &hi);
            }
        },
        "refine" => match random.below(10) {
            0 => {}
            1 => {
                let w1 = real_roots_width_text(&mut random);
                let w2 = real_roots_width_text(&mut random);
                request = request
                    .with_operand("width", &w1)
                    .with_operand("width", &w2);
            }
            2 => {
                let w = real_roots_width_text(&mut random);
                let extra = real_roots_bound_text(&mut random);
                request = request
                    .with_operand("width", &w)
                    .with_operand("extra", &extra);
            }
            _ => {
                let w = real_roots_width_text(&mut random);
                request = request.with_operand("width", &w);
            }
        },
        other => panic!("unexpected real-roots operation {other}"),
    }

    let limits = algebra_limits(&mut random);
    (request, limits)
}

fn is_listed_real_roots(kind: ErrorKind) -> bool {
    is_listed(kind)
        || matches!(
            kind,
            ErrorKind::Fault(FaultKind::OutsideDomain | FaultKind::InvalidInterval)
        )
}

fn verify_real_roots_case(
    request: &Request,
    limits: Limits,
    nested: usize,
    max_fallback_bytes: usize,
) -> Result<(String, String), String> {
    verify_random_request_case(
        request,
        limits,
        nested,
        max_fallback_bytes,
        wide_algebra_limits(),
        |outcome| match outcome.result() {
            Ok(Settled::Value(Answer::Roots(_) | Answer::RootCount(_))) => Ok("value".to_owned()),
            Ok(other) => Err(format!("an unexpected real-roots result: {other:?}")),
            Err(error) if !is_listed_real_roots(error.kind()) => {
                Err(format!("an error of a kind not listed: {error:?}"))
            }
            Err(error) => match error.exceeded().map(|exceeded| exceeded.id()) {
                Some(LimitId::Field(field)) => Ok(format!("ResourceLimit {}", field.name())),
                Some(other) => Ok(format!("ResourceLimit {other:?}")),
                None => Ok(format!("{:?}", error.kind())),
            },
        },
    )
}

#[test]
fn seeded_random_real_roots_requests_never_panic() {
    let nested = nested_frames();
    let max_fallback_bytes = fallback_bound();
    let mut successes: BTreeMap<String, u64> = BTreeMap::new();
    let mut errors: BTreeMap<String, u64> = BTreeMap::new();
    let mut seen_outside_domain = false;
    let mut seen_invalid_interval = false;
    let mut seen_limit = false;

    for index in 0..REAL_ROOTS_CASES {
        let (request, limits) = real_roots_request(index);
        let found = catch_unwind(AssertUnwindSafe(|| {
            verify_real_roots_case(&request, limits, nested, max_fallback_bytes)
        }));
        let (op, name) = match found {
            Ok(Ok(pair)) => pair,
            Ok(Err(message)) => panic!(
                "request {index} (seed {REAL_ROOTS_SEED:#x}): {message}; {request:?} under {limits:?}"
            ),
            Err(_) => panic!(
                "request {index} (seed {REAL_ROOTS_SEED:#x}) panicked: {request:?} under {limits:?}"
            ),
        };
        if name == "value" {
            *successes.entry(op).or_default() += 1;
        } else {
            if name == "Fault(OutsideDomain)" {
                seen_outside_domain = true;
            } else if name == "Fault(InvalidInterval)" {
                seen_invalid_interval = true;
            } else if name.starts_with("ResourceLimit ") {
                seen_limit = true;
            }
            *errors.entry(op).or_default() += 1;
        }
    }

    println!("real roots successes: {successes:?}");
    println!("real roots errors: {errors:?}");
    assert!(
        seen_outside_domain,
        "expected Fault(OutsideDomain) across random batch"
    );
    assert!(
        seen_invalid_interval,
        "expected Fault(InvalidInterval) across random batch"
    );
    assert!(
        seen_limit,
        "expected ResourceLimit errors across random batch"
    );
    for op in REAL_ROOTS_OPERATIONS {
        assert!(
            successes.get(op).copied().unwrap_or(0) > 0,
            "{op} had no successes: {successes:?}"
        );
        assert!(
            errors.get(op).copied().unwrap_or(0) > 0,
            "{op} had no errors: {errors:?}"
        );
    }
    let total_successes: u64 = successes.values().sum();
    let total_errors: u64 = errors.values().sum();
    assert_eq!(total_successes + total_errors, REAL_ROOTS_CASES);
}

// ---------------------------------------------------------------------------
// 2 MiB deep stack + 10,000 seeded random requests across `fexpr`, `simplify`, `eval`

const FUNCTIONS_RANDOM_SEED: u64 = 0x5EED_0000_0000_0200;
const FUNCTIONS_RANDOM_CASES: u64 = 10_000;
const FUNCTIONS_OPERATIONS: [&str; 3] = ["fexpr", "simplify", "eval"];

fn functions_random_cond(random: &mut SplitMix64, depth: u8) -> String {
    if depth == 0 {
        return random
            .pick(&[
                "true",
                "false",
                "x > 0",
                "x != 0",
                "x <= 1",
                "pi > 0",
                "1/x > 0",
                "is_real(x)",
                "is_integer(n)",
                "defined(log(x))",
            ])
            .to_owned();
    }
    match random.below(4) {
        0 => format!("not({})", functions_random_cond(random, depth - 1)),
        1 => format!(
            "and({}, {})",
            functions_random_cond(random, depth - 1),
            functions_random_cond(random, depth - 1)
        ),
        2 => format!(
            "or({}, {})",
            functions_random_cond(random, depth - 1),
            functions_random_cond(random, depth - 1)
        ),
        _ => functions_random_cond(random, 0),
    }
}

fn functions_random_expr(random: &mut SplitMix64, depth: u8) -> String {
    if depth == 0 {
        return random
            .pick(&[
                "0",
                "1",
                "-1",
                "2",
                "1/2",
                "pi",
                "i",
                "x",
                "y",
                "n",
                "x/x",
                "1/0",
                "undefined",
                "(",
                "",
            ])
            .to_owned();
    }
    match random.below(10) {
        0 => {
            let f = random.pick(&[
                "sin", "cos", "tan", "asin", "acos", "atan", "exp", "log", "sqrt", "abs",
            ]);
            format!("{f}({})", functions_random_expr(random, depth - 1))
        }
        1 => {
            let arg = functions_random_expr(random, depth - 1);
            let deg = random.pick(&["1", "2", "3", "n", "0", "-1", "1/2", "pi", "i", "4097"]);
            format!("rootn({arg}, {deg})")
        }
        2 => {
            let cond = functions_random_cond(random, 1);
            let a = functions_random_expr(random, depth - 1);
            let b = if random.below(4) == 0 {
                "undefined".to_owned()
            } else {
                functions_random_expr(random, depth - 1)
            };
            format!("piecewise({cond}, {a}, {b})")
        }
        3 => {
            let body = functions_random_expr(random, depth - 1);
            let ord = random.pick(&["0", "1", "2"]);
            format!("derivative({body}, x, {ord})")
        }
        4 => {
            let target = functions_random_expr(random, depth - 1);
            let rhs = functions_random_expr(random, depth - 1);
            format!("substitute({target}, x = {rhs})")
        }
        5 => {
            let a = functions_random_expr(random, depth - 1);
            let b = functions_random_expr(random, depth - 1);
            let op = random.pick(&[" + ", " - ", " * ", " / "]);
            format!("({a}){op}({b})")
        }
        6 => {
            let base = functions_random_expr(random, depth - 1);
            let exp = random.pick(&["-2", "-1", "0", "1", "2", "3", "1/2", "x"]);
            format!("({base})^({exp})")
        }
        7 => random
            .pick(&[
                "sin(pi/6) + cos(0)",
                "i^3 + pi",
                "piecewise(true, 7, 1/0)",
                "substitute(x^2, x = 2)",
                "derivative(pi, x, 1)",
                "log(0)",
                "tan(pi/2)",
                "asin(pi)",
                "atan(i)",
                "true",
            ])
            .to_owned(),
        _ => functions_random_expr(random, 0),
    }
}

fn functions_random_request(index: u64) -> (Request, Limits) {
    let mut random = SplitMix64(FUNCTIONS_RANDOM_SEED.wrapping_add(index));
    let operation = FUNCTIONS_OPERATIONS[(index % 3) as usize];
    let variable = random.pick(&["x", "", "y", "pi", "1x"]);
    let input = functions_random_expr(&mut random, 2);
    let mut request = Request::new(operation, variable, &input)
        .with_input_version(random.below(100))
        .with_context_version(random.below(10))
        .with_settings_version(random.below(100));

    match operation {
        "fexpr" => match random.below(10) {
            0..=3 => {}
            4 => {
                let s = random.pick(&[
                    "x: real",
                    "x: positive",
                    "x: integer, x: positive",
                    "y: real, x: nonzero",
                ]);
                request = request.with_operand("scope", s);
            }
            5 => {
                let bad = random.pick(&[
                    "",
                    "x: bogus",
                    "pi: real",
                    "x: positive, x: negative",
                    "x: zero, x: nonzero",
                ]);
                request = request.with_operand("scope", bad);
            }
            6 => {
                request = request
                    .with_operand("scope", "x: real")
                    .with_operand("scope", "x: positive");
            }
            7 => {
                request = request.with_operand("extra", "1");
            }
            _ => {
                request = request.with_operand("scope", "x: real");
            }
        },
        "simplify" | "eval" => {
            if random.below(12) == 0 {
                request = request.with_operand("scope", "x: real");
            }
        }
        other => panic!("unexpected operation {other}"),
    }

    let limits = match random.below(12) {
        0 => Limits::new().with_max_work(1 + random.below(200)),
        1 => Limits::new().with_max_nodes(1 + random.below(24)),
        2 => Limits::new().with_max_storage_bytes(1 + random.below(96)),
        3 => Limits::new().with_max_depth(1 + random.below(16)),
        4 => Limits::new().with_max_output_bytes(1 + random.below(40)),
        5 => Limits::new().with_max_exponent(1 + random.below(16)),
        _ => Limits::new(),
    };
    (request, limits)
}

fn is_listed_functions(kind: ErrorKind) -> bool {
    is_listed(kind)
        || matches!(
            kind,
            ErrorKind::Fault(FaultKind::OutsideDomain | FaultKind::ContradictoryAssumptions)
        )
}

fn check_functions_request(
    request: &Request,
    limits: Limits,
    nested: usize,
    max_fallback_bytes: usize,
    check_determinism: bool,
) -> Result<(String, String), String> {
    let mut ctx = Context::new(limits, CancelFlag::new());
    let outcome = execute(request, &mut ctx);
    let name = match outcome.result() {
        Ok(Settled::Value(Answer::FunctionValue(_))) if request.operation == "fexpr" => {
            "value".to_owned()
        }
        Ok(Settled::Value(Answer::Term(_)))
            if request.operation == "simplify" || request.operation == "eval" =>
        {
            "value".to_owned()
        }
        Ok(other) => {
            return Err(format!(
                "unexpected result for {}: {other:?}",
                request.operation
            ));
        }
        Err(error) if !is_listed_functions(error.kind()) => {
            return Err(format!("unlisted error kind: {error:?}"));
        }
        Err(error) => {
            if error.frames().len().saturating_sub(1) > nested {
                return Err(format!("more nested frames than {nested}: {error:?}"));
            }
            let fb_ctx = &mut Context::new(Limits::new(), CancelFlag::new());
            match serialize(&outcome, fb_ctx) {
                Ok(fb) => {
                    let kind = verify_line_format(&fb)?;
                    if kind != "error" && kind != "error-at" {
                        return Err(format!("expected error fallback line, got {kind}"));
                    }
                    if fb.len() > max_fallback_bytes {
                        return Err(format!(
                            "fallback line {} bytes > {max_fallback_bytes}",
                            fb.len()
                        ));
                    }
                }
                Err(err) => return Err(format!("fallback serialize failed: {err:?}")),
            }
            match error.exceeded().map(|e| e.id()) {
                Some(LimitId::Field(field)) => format!("ResourceLimit {}", field.name()),
                Some(other) => format!("ResourceLimit {other:?}"),
                None => format!("{:?}", error.kind()),
            }
        }
    };

    let ser = serialize(&outcome, &mut ctx);
    if ctx.retained() != Storage::ZERO || ctx.open_frames() != 0 {
        return Err(format!(
            "leaked retained/frames: retained={:?} frames={}",
            ctx.retained(),
            ctx.open_frames()
        ));
    }
    match &ser {
        Ok(bytes) => {
            verify_line_format(bytes)?;
        }
        Err(err) if err.kind() == ErrorKind::ResourceLimit => {}
        Err(err) => return Err(format!("unexpected serialize error: {err:?}")),
    }

    if check_determinism {
        let mut ctx2 = Context::new(limits, CancelFlag::new());
        let out2 = execute(request, &mut ctx2);
        let ser2 = serialize(&out2, &mut ctx2);
        if outcome_status_tag(&outcome) != outcome_status_tag(&out2) {
            return Err("non-deterministic outcome".to_owned());
        }
        match (&ser, &ser2) {
            (Ok(b1), Ok(b2)) if b1 == b2 => {}
            (Err(e1), Err(e2)) if e1.kind() == e2.kind() => {}
            _ => return Err("non-deterministic serialize".to_owned()),
        }
    }

    Ok((request.operation.clone(), name))
}

#[test]
fn deep_2mib_stack_and_seeded_10000_random_requests_never_panic() {
    let nested = nested_frames();
    let max_fallback_bytes = fallback_bound();

    // Part 1: 2 MiB thread stack deep calls, deep conditions, and deep `piecewise`
    // under raised and default `max_depth`, via `execute` + `serialize`.
    std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(move || {
            let raised = Limits::new()
                .with_max_depth(2_048)
                .with_max_work(50_000_000)
                .with_max_nodes(500_000)
                .with_max_storage_bytes(64 << 20)
                .with_max_input_bytes(1 << 20)
                .with_max_output_bytes(1 << 20);

            let deep_call = format!("{}x{}", "sin(".repeat(500), ")".repeat(500));
            let deep_cond = format!(
                "piecewise({}x > 0{}, 1, 2)",
                "not(".repeat(1_000),
                ")".repeat(1_000)
            );
            let mut deep_pw = String::from("0");
            for _ in 0..400_usize {
                deep_pw = format!("piecewise(x > 0, {deep_pw}, 1)");
            }

            for src in [&deep_call, &deep_cond, &deep_pw] {
                let req = Request::new("fexpr", "", src);
                let mut ok_ctx = Context::new(raised, CancelFlag::new());
                let out = execute(&req, &mut ok_ctx);
                assert!(
                    out.result().is_ok(),
                    "raised deep failed: {:?}",
                    out.result()
                );
                let line = serialize(&out, &mut Context::new(raised, CancelFlag::new())).unwrap();
                verify_line_format(&line).unwrap();

                let mut def_ctx = Context::new(Limits::new(), CancelFlag::new());
                let def_out = execute(&req, &mut def_ctx);
                let err = def_out.result().as_ref().unwrap_err();
                assert_eq!(err.kind(), ErrorKind::ResourceLimit);
                assert_eq!(
                    err.exceeded().unwrap().id(),
                    &LimitId::Field(LimitField::Depth)
                );
                assert!(err.frames().len().saturating_sub(1) <= nested);
                let fb = serialize(
                    &def_out,
                    &mut Context::new(Limits::new(), CancelFlag::new()),
                )
                .unwrap();
                verify_line_format(&fb).unwrap();
                assert!(fb.len() <= max_fallback_bytes);
            }
        })
        .unwrap()
        .join()
        .unwrap();

    // Part 2: 10,000 fixed-seed random requests across `fexpr`, `simplify`, `eval`.
    let mut successes: BTreeMap<String, u64> = BTreeMap::new();
    let mut errors: BTreeMap<String, u64> = BTreeMap::new();
    let mut seen_kinds: BTreeMap<String, u64> = BTreeMap::new();

    for index in 0..FUNCTIONS_RANDOM_CASES {
        let (request, limits) = functions_random_request(index);
        let check_det = index.is_multiple_of(10);
        let found = catch_unwind(AssertUnwindSafe(|| {
            check_functions_request(&request, limits, nested, max_fallback_bytes, check_det)
        }));
        let (op, name) = match found {
            Ok(Ok(pair)) => pair,
            Ok(Err(message)) => panic!(
                "request {index} (seed {FUNCTIONS_RANDOM_SEED:#x}): {message}; {request:?} under {limits:?}"
            ),
            Err(_) => panic!(
                "request {index} (seed {FUNCTIONS_RANDOM_SEED:#x}) panicked: {request:?} under {limits:?}"
            ),
        };
        if name == "value" {
            *successes.entry(op).or_default() += 1;
        } else {
            *errors.entry(op).or_default() += 1;
            *seen_kinds.entry(name).or_default() += 1;
        }
    }

    for op in FUNCTIONS_OPERATIONS {
        assert!(
            successes.get(op).copied().unwrap_or(0) > 0,
            "{op} had no successes: {successes:?}"
        );
        assert!(
            errors.get(op).copied().unwrap_or(0) > 0,
            "{op} had no errors: {errors:?}"
        );
    }
    for required_err in [
        "Fault(OutsideDomain)",
        "Fault(ContradictoryAssumptions)",
        "Fault(DivisionByZero)",
        "Fault(Syntax)",
        "Fault(UnknownSymbol)",
        "Fault(Unsupported)",
    ] {
        assert!(
            seen_kinds.get(required_err).copied().unwrap_or(0) > 0,
            "missing {required_err} in {seen_kinds:?}"
        );
    }
    assert!(
        seen_kinds.keys().any(|k| k.starts_with("ResourceLimit ")),
        "missing ResourceLimit in {seen_kinds:?}"
    );
    let total = successes.values().sum::<u64>() + errors.values().sum::<u64>();
    assert_eq!(total, FUNCTIONS_RANDOM_CASES);
}

// ---------------------------------------------------------------------------
// 1,000 random requests across `f-refine`, `ask`, and `f-ask`

const QUERY_AND_REFINE_SEED: u64 = 0x5EED_0000_0000_0600;
const QUERY_AND_REFINE_CASES: u64 = 1_000;
const QUERY_AND_REFINE_OPERATIONS: [&str; 3] = ["f-refine", "ask", "f-ask"];

fn query_refine_random_request(index: u64) -> (Request, Limits, bool) {
    let mut random = SplitMix64(QUERY_AND_REFINE_SEED.wrapping_add(index));
    let operation = QUERY_AND_REFINE_OPERATIONS[(index % 3) as usize];
    let variable = random.pick(&["x", "", "y", "pi", "1x"]);
    let input = match random.below(10) {
        0 => String::new(),
        1 => "   ".to_owned(),
        2 => random
            .pick(&[
                "sqrt(x^2)",
                "sin(2*pi + exp(log(x)))",
                "piecewise(x > 0, sqrt(x^2), abs(x))",
                "exp(x) + 1",
                "log(x)",
                "log(exp(x))",
                "tan(x + pi)",
                "abs(x)",
                "sin(asin(x))",
                "cos(acos(x))",
                "tan(atan(x))",
                "log(0)",
                "1/0",
            ])
            .to_owned(),
        _ => functions_random_expr(&mut random, 2),
    };
    let mut request = Request::new(operation, variable, &input)
        .with_input_version(random.below(100))
        .with_context_version(random.below(10))
        .with_settings_version(random.below(100));

    let valid_props = [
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
    let valid_scopes = [
        "x: real",
        "x: positive",
        "x: negative",
        "x: nonnegative",
        "x: zero",
        "x: integer, x: positive",
        "y: real, x: nonzero",
    ];
    let bad_scopes = [
        "",
        "   ",
        "stored_scope",
        "x: bogus",
        "pi: real",
        "x: positive, x: negative",
        "x: zero, x: nonzero",
    ];

    match operation {
        "f-refine" => match random.below(10) {
            0..=3 => {}
            4..=6 => {
                request = request.with_operand("scope", random.pick(&valid_scopes));
            }
            7 => {
                request = request.with_operand("scope", random.pick(&bad_scopes));
            }
            8 => {
                request = request
                    .with_operand("scope", "x: real")
                    .with_operand("scope", "x: positive");
            }
            _ => {
                request = request.with_operand("property", "real");
            }
        },
        "ask" | "f-ask" => {
            match random.below(12) {
                0 => {
                    // Omit required `property`.
                }
                1 => {
                    let bad_prop = random.pick(&["", "   ", "bogus", "POSITIVE", "real, x"]);
                    request = request.with_operand("property", bad_prop);
                }
                2 => {
                    request = request
                        .with_operand("property", "real")
                        .with_operand("property", "positive");
                }
                _ => {
                    request = request.with_operand("property", random.pick(&valid_props));
                }
            }
            match random.below(10) {
                0..=3 => {}
                4..=6 => {
                    request = request.with_operand("scope", random.pick(&valid_scopes));
                }
                7 => {
                    request = request.with_operand("scope", random.pick(&bad_scopes));
                }
                8 => {
                    request = request
                        .with_operand("scope", "x: real")
                        .with_operand("scope", "x: positive");
                }
                _ => {
                    request = request.with_operand("extra", "1");
                }
            }
        }
        _ => panic!("unexpected operation index"),
    }

    let limits = match random.below(12) {
        0 => Limits::new().with_max_work(1 + random.below(120)),
        1 => Limits::new().with_max_nodes(1 + random.below(24)),
        2 => Limits::new().with_max_storage_bytes(1 + random.below(96)),
        3 => Limits::new().with_max_depth(1 + random.below(16)),
        4 => Limits::new().with_max_output_bytes(1 + random.below(40)),
        5 => Limits::new().with_max_exponent(1 + random.below(16)),
        _ => Limits::new(),
    };
    let cancel_before = random.below(16) == 0;
    (request, limits, cancel_before)
}

fn verify_line_format_safe(line: &[u8]) -> Result<&'static str, String> {
    if line.last() != Some(&b'\n') {
        return Err(format!(
            "serialized line lacks trailing newline (len={})",
            line.len()
        ));
    }
    let body = &line[..line.len() - 1];
    if body.contains(&b'\n') {
        return Err(format!(
            "serialized line contains embedded newline (len={})",
            line.len()
        ));
    }
    let fields: Vec<&[u8]> = body.split(|b| *b == b'\t').collect();
    match fields.first().copied() {
        Some(b"value") if fields.len() == 5 => Ok("value"),
        Some(b"state") if fields.len() == 5 => Ok("state"),
        Some(b"answer")
            if fields.len() == 8
                && !matches!(fields.get(4).copied(), Some(b"real-ball" | b"complex-ball")) =>
        {
            Ok("answer")
        }
        Some(b"answer")
            if fields.len() == 9
                && matches!(fields.get(4).copied(), Some(b"real-ball" | b"complex-ball")) =>
        {
            Ok("answer")
        }
        Some(b"error") if fields.len() == 11 => Ok("error"),
        Some(b"error-at") if fields.len() == 12 => Ok("error-at"),
        _ => Err(format!(
            "unexpected serialized line tag or field count (fields={}, len={})",
            fields.len(),
            line.len()
        )),
    }
}

fn is_listed_query_refine(kind: ErrorKind) -> bool {
    is_listed_functions(kind) || kind == ErrorKind::Cancelled
}

fn check_query_refine_request(
    request: &Request,
    limits: Limits,
    cancel_before: bool,
    nested: usize,
    max_fallback_bytes: usize,
    check_determinism: bool,
) -> Result<(usize, String), String> {
    let op_idx = match request.operation.as_str() {
        "f-refine" => 0,
        "ask" => 1,
        "f-ask" => 2,
        _ => return Err("unexpected operation index".to_owned()),
    };
    let held = Storage::new(2, 16);
    let flag = CancelFlag::new();
    if cancel_before {
        flag.cancel();
    }
    let mut ctx = Context::new(limits, flag);
    let guard = ctx.reserve(held).ok();
    let expected_retained = ctx.retained();

    let outcome = execute(request, &mut ctx);
    if ctx.retained() != expected_retained || ctx.open_frames() != 0 {
        return Err(format!(
            "leaked retained/frames after execute: frames={}",
            ctx.open_frames()
        ));
    }

    let tag = match outcome.result() {
        Ok(Settled::Value(Answer::FunctionValue(_))) if op_idx == 0 => "value".to_owned(),
        Ok(Settled::Value(Answer::Query(q))) if op_idx == 1 || op_idx == 2 => {
            if q.evidence().truth() != q.truth() {
                return Err("QueryAnswer invariant evidence.truth() == truth violated".to_owned());
            }
            if op_idx == 1 && q.condition().is_some() {
                return Err("ask returned Some(condition)".to_owned());
            }
            if op_idx == 2 && q.condition().is_none() {
                return Err("f-ask returned None condition".to_owned());
            }
            "value".to_owned()
        }
        Ok(_) => return Err(format!("unexpected answer variant for op_idx={op_idx}")),
        Err(error) if !is_listed_query_refine(error.kind()) => {
            return Err(format!("unlisted error kind: {:?}", error.kind()));
        }
        Err(error) => {
            if error.frames().len().saturating_sub(1) > nested {
                return Err(format!(
                    "nested frames {} exceeds {nested}",
                    error.frames().len().saturating_sub(1)
                ));
            }
            let fb_ctx = &mut Context::new(Limits::new(), CancelFlag::new());
            match serialize(&outcome, fb_ctx) {
                Ok(fb) => {
                    let kind = verify_line_format_safe(&fb)?;
                    if kind != "error" && kind != "error-at" {
                        return Err(format!("expected error fallback line, got {kind}"));
                    }
                    if fb.len() > max_fallback_bytes {
                        return Err(format!(
                            "fallback line {} bytes > {max_fallback_bytes}",
                            fb.len()
                        ));
                    }
                }
                Err(err) => return Err(format!("fallback serialize failed: {:?}", err.kind())),
            }
            match error.exceeded().map(|e| e.id()) {
                Some(LimitId::Field(field)) => format!("ResourceLimit {}", field.name()),
                Some(_) => "ResourceLimit parameter".to_owned(),
                None => format!("{:?}", error.kind()),
            }
        }
    };

    let ser = serialize(&outcome, &mut ctx);
    if ctx.retained() != expected_retained || ctx.open_frames() != 0 {
        return Err(format!(
            "leaked retained/frames after serialize: frames={}",
            ctx.open_frames()
        ));
    }
    if let Some(g) = guard {
        ctx.release(g);
    }
    match &ser {
        Ok(bytes) => {
            let line_kind = verify_line_format_safe(bytes)?;
            if outcome.result().is_ok() && line_kind != "answer" {
                return Err(format!("expected answer line, got {line_kind}"));
            }
        }
        Err(err)
            if err.kind() == ErrorKind::ResourceLimit
                || (cancel_before && err.kind() == ErrorKind::Cancelled) => {}
        Err(err) => return Err(format!("unexpected serialize error: {:?}", err.kind())),
    }

    if check_determinism {
        let flag2 = CancelFlag::new();
        if cancel_before {
            flag2.cancel();
        }
        let mut ctx2 = Context::new(limits, flag2);
        let guard2 = ctx2.reserve(held).ok();
        let out2 = execute(request, &mut ctx2);
        let ser2 = serialize(&out2, &mut ctx2);
        if let Some(g) = guard2 {
            ctx2.release(g);
        }
        if outcome_status_tag(&outcome) != outcome_status_tag(&out2) {
            return Err("non-deterministic outcome".to_owned());
        }
        match (&ser, &ser2) {
            (Ok(b1), Ok(b2)) if b1 == b2 => {}
            (Err(e1), Err(e2)) if e1.kind() == e2.kind() => {}
            _ => return Err("non-deterministic serialize".to_owned()),
        }
    }

    Ok((op_idx, tag))
}

#[test]
fn seeded_1000_random_f_refine_ask_and_f_ask_requests_never_panic() {
    let nested = nested_frames();
    let max_fallback_bytes = fallback_bound();
    let mut successes = [0_u64; 3];
    let mut errors = [0_u64; 3];
    let mut seen_kinds: BTreeMap<String, u64> = BTreeMap::new();

    for index in 0..QUERY_AND_REFINE_CASES {
        let (request, limits, cancel_before) = query_refine_random_request(index);
        let check_det = index.is_multiple_of(5);
        let found = catch_unwind(AssertUnwindSafe(|| {
            check_query_refine_request(
                &request,
                limits,
                cancel_before,
                nested,
                max_fallback_bytes,
                check_det,
            )
        }));
        let (op_idx, tag) = match found {
            Ok(Ok(pair)) => pair,
            Ok(Err(message)) => {
                panic!("request {index} (seed {QUERY_AND_REFINE_SEED:#x}): {message}")
            }
            Err(_) => {
                panic!("request {index} (seed {QUERY_AND_REFINE_SEED:#x}) panicked")
            }
        };
        if tag == "value" {
            successes[op_idx] += 1;
        } else {
            errors[op_idx] += 1;
            *seen_kinds.entry(tag).or_default() += 1;
        }
    }

    for op_idx in 0..3 {
        assert!(
            successes[op_idx] > 0,
            "op_idx={op_idx} had no successes (count={})",
            successes[op_idx]
        );
        assert!(
            errors[op_idx] > 0,
            "op_idx={op_idx} had no errors (count={})",
            errors[op_idx]
        );
    }
    for required_err in [
        "Fault(Syntax)",
        "Fault(Unsupported)",
        "Fault(ContradictoryAssumptions)",
        "Fault(OutsideDomain)",
        "Cancelled",
    ] {
        assert!(
            seen_kinds.get(required_err).copied().unwrap_or(0) > 0,
            "missing required error kind {required_err}"
        );
    }
    assert!(
        seen_kinds.keys().any(|k| k.starts_with("ResourceLimit ")),
        "missing ResourceLimit among {} error kinds",
        seen_kinds.len()
    );
    let total: u64 = successes.iter().sum::<u64>() + errors.iter().sum::<u64>();
    assert_eq!(total, QUERY_AND_REFINE_CASES);
}

// ---------------------------------------------------------------------------
// 1,000 random requests across the eight multivariate polynomial commands and
// 4-variable recursive stack-depth checks on a 2 MiB stack thread

const MULTIVARIATE_RANDOM_SEED: u64 = 0x5EED_0000_0000_0800;
const MULTIVARIATE_RANDOM_CASES: u64 = 1_000;
const MULTIVARIATE_OPERATIONS: [&str; 8] = [
    "poly-ring",
    "mpoly",
    "mdiv",
    "mgcd",
    "mfactor",
    "mp-at",
    "msubs",
    "mdiff",
];

fn mv_poly_expr(random: &mut SplitMix64, vars: &[&str]) -> String {
    if vars.is_empty() {
        return random
            .pick(&["0", "1", "-2", "3/2", "-5/4", "7"])
            .to_owned();
    }
    let terms = 1 + random.below(3);
    let mut expr = String::new();
    for idx in 0..terms {
        if idx > 0 {
            expr.push_str(random.pick(&[" + ", " - "]));
        }
        let coeff = random.pick(&["1", "2", "3", "1/2", "-1", "-2/3", "5"]);
        expr.push_str(coeff);
        let factors = random.below(3);
        for _ in 0..factors {
            let v = random.pick(vars);
            let exp = 1 + random.below(2);
            if exp == 1 {
                expr.push_str(&format!("*{v}"));
            } else {
                expr.push_str(&format!("*{v}^{exp}"));
            }
        }
    }
    if random.below(4) == 0 && vars.len() >= 2 {
        format!("({expr})*({} + {})", vars[0], vars[1])
    } else {
        expr
    }
}

fn multivariate_random_request(index: u64) -> (Request, Limits, bool) {
    let mut random = SplitMix64(MULTIVARIATE_RANDOM_SEED.wrapping_add(index));
    let op_idx = (index % 8) as usize;
    let operation = MULTIVARIATE_OPERATIONS[op_idx];

    let valid_rings: [(&str, &[&str]); 5] = [
        ("", &[]),
        ("x", &["x"]),
        ("x, y", &["x", "y"]),
        ("x,y", &["x", "y"]),
        ("x, y, z", &["x", "y", "z"]),
    ];
    let bad_rings = ["x,x", "2x", "x,", ",x", "x,,y", "pi", "i", "undefined"];
    let valid_orders = ["lex", "grlex", "grevlex", " lex "];
    let bad_orders = ["bogus", "", "   ", "block"];

    // ~75% valid ring/order so every command reaches both Ok and Err outcomes.
    let (ring_text, ring_vars, ring_ok) = if random.below(8) == 0 {
        (random.pick(&bad_rings), &[][..], false)
    } else {
        let (txt, vs) = valid_rings[random.below(valid_rings.len() as u64) as usize];
        (txt, vs, true)
    };
    let order_text = if random.below(10) == 0 {
        random.pick(&bad_orders)
    } else {
        random.pick(&valid_orders)
    };

    let input = if operation == "poly-ring" {
        random.pick(&["", "x + 1", "ignored"]).to_owned()
    } else {
        match random.below(10) {
            0 => random
                .pick(&["1/x", "x^(-1)", "w + 1", "1/0", "x +", ""])
                .to_owned(),
            1 => "0".to_owned(),
            _ => mv_poly_expr(&mut random, ring_vars),
        }
    };

    let variable = if operation == "mdiff" {
        match random.below(10) {
            0 => random.pick(&["", "1x", "pi", "i", "undefined", "w"]),
            _ => {
                if ring_vars.is_empty() {
                    "x"
                } else {
                    random.pick(ring_vars)
                }
            }
        }
    } else {
        random.pick(&["", "x", "pi", "1bad"])
    };

    let mut request = Request::new(operation, variable, &input)
        .with_input_version(random.below(100))
        .with_context_version(random.below(10))
        .with_settings_version(random.below(100));

    // Attach required `variables` and `monomial_order` (occasionally omit/duplicate/add unknown).
    match random.below(20) {
        0 => {
            request = request.with_operand("monomial_order", order_text);
        }
        1 => {
            request = request.with_operand("variables", ring_text);
        }
        2 => {
            request = request
                .with_operand("variables", ring_text)
                .with_operand("monomial_order", order_text)
                .with_operand("extra", "1");
        }
        3 => {
            request = request
                .with_operand("variables", ring_text)
                .with_operand("monomial_order", order_text)
                .with_operand("variables", "x");
        }
        _ => {
            request = request
                .with_operand("variables", ring_text)
                .with_operand("monomial_order", order_text);
        }
    }

    // Attach command-specific roles.
    match operation {
        "mdiv" => {
            let count = random.below(4);
            for _ in 0..count {
                let d = match random.below(8) {
                    0 => "0".to_owned(),
                    1 => random.pick(&["1/x", "w + 1", "x +"]).to_owned(),
                    _ => {
                        let p = mv_poly_expr(&mut random, ring_vars);
                        if p == "0" { "1".to_owned() } else { p }
                    }
                };
                request = request.with_operand("divisor", &d);
            }
        }
        "mgcd" => {
            if random.below(12) != 0 {
                let r = match random.below(8) {
                    0 => random.pick(&["1/y", "w + 1", "1/0", ""]).to_owned(),
                    _ => mv_poly_expr(&mut random, ring_vars),
                };
                request = request.with_operand("right", &r);
            }
        }
        "mp-at" => {
            let target_len = if ring_ok && random.below(4) != 0 {
                ring_vars.len()
            } else {
                random.below(4) as usize
            };
            for _ in 0..target_len {
                let v = match random.below(10) {
                    0 => random.pick(&["x", "1/0", "1 +"]),
                    _ => random.pick(&["0", "1", "-1", "1/2", "-2/3", "3/5"]),
                };
                request = request.with_operand("value", v);
            }
        }
        "msubs" => {
            let count = random.below(3) as usize;
            if count > 0 {
                match random.below(6) {
                    0 => {
                        let bad = random.pick(&[
                            "x",
                            "2x=1",
                            "pi=1",
                            "i=1",
                            "undefined=1",
                            "x=",
                            "x==1",
                            "x!=1",
                            "x<=1",
                            "x>=1",
                            "x = 1/0",
                            "x = 1 +",
                            "x = y^(-1)",
                            "w = 1",
                        ]);
                        request = request.with_operand("binding", bad);
                    }
                    1 if !ring_vars.is_empty() => {
                        let v = ring_vars[0];
                        request = request
                            .with_operand("binding", &format!("{v} = 1"))
                            .with_operand("binding", &format!("{v} = 2"));
                    }
                    _ => {
                        for &v in ring_vars.iter().take(count) {
                            let rhs = mv_poly_expr(&mut random, ring_vars);
                            request = request.with_operand("binding", &format!("{v} = {rhs}"));
                        }
                    }
                }
            }
        }
        _ => {}
    }

    let limits = match random.below(14) {
        0 => Limits::new().with_max_work(1 + random.below(80)),
        1 => Limits::new().with_max_nodes(1 + random.below(32)),
        2 => Limits::new().with_max_storage_bytes(1 + random.below(256)),
        3 => Limits::new().with_max_output_bytes(1 + random.below(40)),
        4 => Limits::new().with_max_depth(1 + random.below(12)),
        _ => Limits::new(),
    };
    let cancel_before = random.below(20) == 0;
    (request, limits, cancel_before)
}

fn is_listed_multivariate(kind: ErrorKind) -> bool {
    matches!(
        kind,
        ErrorKind::ResourceLimit
            | ErrorKind::Cancelled
            | ErrorKind::Fault(
                FaultKind::Syntax
                    | FaultKind::UnknownSymbol
                    | FaultKind::DivisionByZero
                    | FaultKind::NonIntegerExponent
                    | FaultKind::NotPolynomial
                    | FaultKind::Unsupported
                    | FaultKind::OutsideDomain
                    | FaultKind::InvalidBinding
            )
    )
}

fn check_multivariate_random_request(
    request: &Request,
    limits: Limits,
    cancel_before: bool,
    nested: usize,
    max_fallback_bytes: usize,
) -> Result<(usize, String), String> {
    let op_idx = MULTIVARIATE_OPERATIONS
        .iter()
        .position(|&op| op == request.operation)
        .ok_or_else(|| format!("unexpected operation {}", request.operation))?;

    let flag = CancelFlag::new();
    if cancel_before {
        flag.cancel();
    }
    let mut ctx = Context::new(limits, flag);
    let outcome = execute(request, &mut ctx);
    if ctx.retained() != Storage::ZERO || ctx.open_frames() != 0 {
        return Err(format!(
            "leaked retained/frames after execute: frames={}",
            ctx.open_frames()
        ));
    }

    let tag = match outcome.result() {
        Ok(Settled::Value(Answer::MultivariateRing(_))) if op_idx == 0 => "value".to_owned(),
        Ok(Settled::Value(Answer::MultivariatePolynomial(_)))
            if matches!(op_idx, 1 | 3 | 6 | 7) =>
        {
            "value".to_owned()
        }
        Ok(Settled::Value(Answer::MultivariateDivision(_))) if op_idx == 2 => "value".to_owned(),
        Ok(Settled::Value(Answer::MultivariateFactorization(_))) if op_idx == 4 => {
            "value".to_owned()
        }
        Ok(Settled::Value(Answer::Term(_))) if op_idx == 5 => "value".to_owned(),
        Ok(_) => return Err(format!("unexpected answer variant for op_idx={op_idx}")),
        Err(error) if !is_listed_multivariate(error.kind()) => {
            return Err(format!("unlisted error kind: {:?}", error.kind()));
        }
        Err(error) => {
            if error.frames().len().saturating_sub(1) > nested {
                return Err(format!(
                    "nested frames {} exceeds {nested}",
                    error.frames().len().saturating_sub(1)
                ));
            }
            let fb_ctx = &mut Context::new(Limits::new(), CancelFlag::new());
            match serialize(&outcome, fb_ctx) {
                Ok(fb) => {
                    let kind = verify_line_format_safe(&fb)?;
                    if kind != "error" && kind != "error-at" {
                        return Err(format!("expected error fallback line, got {kind}"));
                    }
                    if fb.len() > max_fallback_bytes {
                        return Err(format!(
                            "fallback line {} bytes > {max_fallback_bytes}",
                            fb.len()
                        ));
                    }
                }
                Err(err) => return Err(format!("fallback serialize failed: {:?}", err.kind())),
            }
            match error.exceeded().map(|e| e.id()) {
                Some(LimitId::Field(field)) => format!("ResourceLimit {}", field.name()),
                Some(_) => "ResourceLimit parameter".to_owned(),
                None => format!("{:?}", error.kind()),
            }
        }
    };

    let ser = serialize(&outcome, &mut ctx);
    if ctx.retained() != Storage::ZERO || ctx.open_frames() != 0 {
        return Err(format!(
            "leaked retained/frames after serialize: frames={}",
            ctx.open_frames()
        ));
    }
    match &ser {
        Ok(bytes) => {
            let line_kind = verify_line_format_safe(bytes)?;
            if outcome.result().is_ok() {
                let want = if op_idx == 5 { "value" } else { "answer" };
                if line_kind != want {
                    return Err(format!("expected {want} line, got {line_kind}"));
                }
            }
        }
        Err(err)
            if err.kind() == ErrorKind::ResourceLimit
                || (cancel_before && err.kind() == ErrorKind::Cancelled) => {}
        Err(err) => return Err(format!("unexpected serialize error: {:?}", err.kind())),
    }

    Ok((op_idx, tag))
}

#[test]
fn multivariate_stack_depth_and_1000_seeded_random_requests_never_panic() {
    let handle = std::thread::Builder::new()
        .name("mv-2mib-stack".to_owned())
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            let nested = nested_frames();
            let max_fallback_bytes = fallback_bound();

            // 1. 4-variable recursive `mgcd` and `mfactor` requests on the 2 MiB stack thread.
            let mgcd_4var = Request::new("mgcd", "", "(w + x + y + z)*(w - x + 2*y - z)")
                .with_operand("variables", "w, x, y, z")
                .with_operand("monomial_order", "lex")
                .with_operand("right", "(w + x + y + z)*(2*w + x - y + 3*z)");
            let mut ctx = Context::new(Limits::new(), CancelFlag::new());
            let gcd_out = execute(&mgcd_4var, &mut ctx);
            assert!(gcd_out.result().is_ok(), "4-var mgcd failed on 2 MiB stack");
            let gcd_line = String::from_utf8(serialize(&gcd_out, &mut ctx).unwrap()).unwrap();
            assert_eq!(
                gcd_line,
                "answer\t0\t0\t0\tmultivariate-polynomial\tw + x + y + z\t-\t-\n"
            );

            let mfactor_4var = Request::new("mfactor", "", "(w + x)*(y + z)*(w + y - z)")
                .with_operand("variables", "w, x, y, z")
                .with_operand("monomial_order", "grevlex");
            let mut ctx = Context::new(Limits::new(), CancelFlag::new());
            let fac_out = execute(&mfactor_4var, &mut ctx);
            assert!(
                fac_out.result().is_ok(),
                "4-var mfactor failed on 2 MiB stack"
            );
            let Settled::Value(Answer::MultivariateFactorization(fac)) =
                fac_out.result().as_ref().unwrap()
            else {
                panic!("expected MultivariateFactorization");
            };
            assert_eq!(fac.factors().len(), 3);
            let fac_line = serialize(&fac_out, &mut ctx).unwrap();
            assert_eq!(verify_line_format_safe(&fac_line).unwrap(), "answer");

            // 2. 1,000 fixed-seed random requests cycling across all 8 multivariate commands.
            let mut successes = [0_u64; 8];
            let mut errors = [0_u64; 8];
            let mut seen_kinds: BTreeMap<String, u64> = BTreeMap::new();

            for index in 0..MULTIVARIATE_RANDOM_CASES {
                let (request, limits, cancel_before) = multivariate_random_request(index);
                let found = catch_unwind(AssertUnwindSafe(|| {
                    check_multivariate_random_request(
                        &request,
                        limits,
                        cancel_before,
                        nested,
                        max_fallback_bytes,
                    )
                }));
                let (op_idx, tag) = match found {
                    Ok(Ok(pair)) => pair,
                    Ok(Err(message)) => panic!(
                        "multivariate random request {index} (seed {MULTIVARIATE_RANDOM_SEED:#x}): {message}"
                    ),
                    Err(_) => panic!(
                        "multivariate random request {index} (seed {MULTIVARIATE_RANDOM_SEED:#x}) panicked"
                    ),
                };
                if tag == "value" {
                    successes[op_idx] += 1;
                } else {
                    errors[op_idx] += 1;
                    *seen_kinds.entry(tag).or_default() += 1;
                }
            }

            for (op_idx, op_name) in MULTIVARIATE_OPERATIONS.iter().enumerate() {
                assert!(
                    successes[op_idx] > 0,
                    "{op_name} had no successes across {MULTIVARIATE_RANDOM_CASES} cases"
                );
                assert!(
                    errors[op_idx] > 0,
                    "{op_name} had no errors across {MULTIVARIATE_RANDOM_CASES} cases"
                );
            }
            for required_err in [
                "Fault(Syntax)",
                "Fault(Unsupported)",
                "Fault(InvalidBinding)",
                "Fault(OutsideDomain)",
            ] {
                assert!(
                    seen_kinds.get(required_err).copied().unwrap_or(0) > 0,
                    "missing required error kind {required_err} in {seen_kinds:?}"
                );
            }
            assert!(
                seen_kinds.keys().any(|k| k.starts_with("ResourceLimit ")),
                "missing ResourceLimit in {seen_kinds:?}"
            );
            let total: u64 = successes.iter().sum::<u64>() + errors.iter().sum::<u64>();
            assert_eq!(total, MULTIVARIATE_RANDOM_CASES);
        })
        .expect("spawn 2 MiB stack thread");

    handle.join().expect("2 MiB stack thread panicked");
}

// ---------------------------------------------------------------------------
// Seeded 1,000 random requests for `f-diff` and `rat-diff`

const DIFF_RANDOM_SEED: u64 = 0x5EED_0000_0000_0900;
const DIFF_RANDOM_CASES: u64 = 1_000;
const DIFF_OPERATIONS: [&str; 2] = ["f-diff", "rat-diff"];
const DIFF_ELEVEN_FUNCTIONS: [&str; 11] = [
    "sin", "cos", "tan", "asin", "acos", "atan", "exp", "log", "sqrt", "rootn", "abs",
];

fn diff_random_var(random: &mut SplitMix64) -> &'static str {
    match random.below(20) {
        0 => "",
        1 => "1x",
        2 => "x y",
        3 => "pi",
        4 => "i",
        5 => "undefined",
        6..=8 => "t",
        9..=11 => "y",
        _ => "x",
    }
}

fn diff_random_rational_expr(random: &mut SplitMix64, var: &str) -> String {
    let v = if matches!(var, "x" | "t" | "y") {
        var
    } else {
        "x"
    };
    match random.below(12) {
        0 => format!("({v}^2 - 1)/({v} - 1)"),
        1 => format!("{v}/{v}"),
        2 => format!("1/({v}^2 + 1) + {v}/({v} + 2)"),
        3 => format!("({v}^3 - 2*{v} + 1)/({v}^2 + 3*{v} + 2)"),
        4 => format!("3*{v}^4 - 5*{v}^2 + 7/2"),
        5 => "1/0".to_owned(),
        6 => format!("1/({v} - {v})"),
        7 => format!("sin({v})"),
        8 => format!("{v} + z"),
        9 => format!("({v}^2 - 4)/({v} - 2) + 1/({v} + 1)^2"),
        10 => format!("{v}^(1/2)"),
        _ => format!("({v} + 1)/({v} - 3)"),
    }
}

fn diff_random_function_expr(random: &mut SplitMix64, var: &str, depth: u8) -> String {
    let v = if matches!(var, "x" | "t" | "y") {
        var
    } else {
        "x"
    };
    if depth == 0 {
        return match random.below(10) {
            0 => v.to_owned(),
            1 => format!("{v}^2 + 1"),
            2 => format!("{v}^2 - 1"),
            3 => format!("2*{v} + 3"),
            4 => format!("{v}*y"),
            5 => "1/0".to_owned(),
            6 => format!("({v} + 1)^(-1)"),
            7 => format!("{v}^(1/3)"),
            8 => "0".to_owned(),
            _ => format!("1 + {v}"),
        };
    }
    match random.below(14) {
        0..=5 => {
            let f = random.pick(&DIFF_ELEVEN_FUNCTIONS);
            let arg = diff_random_function_expr(random, v, depth - 1);
            if f == "rootn" {
                let deg = random.pick(&["0", "1", "2", "3", "4", "y"]);
                format!("rootn({arg}, {deg})")
            } else {
                format!("{f}({arg})")
            }
        }
        6 => {
            let a = diff_random_function_expr(random, v, depth - 1);
            let b = diff_random_function_expr(random, v, depth - 1);
            let op = random.pick(&[" + ", " - ", " * "]);
            format!("({a}){op}({b})")
        }
        7 => {
            let a = diff_random_function_expr(random, v, depth - 1);
            let b = diff_random_function_expr(random, v, depth - 1);
            format!("({a})/({b})")
        }
        8 => {
            let a = diff_random_function_expr(random, v, depth - 1);
            let b = diff_random_function_expr(random, v, depth - 1);
            format!("piecewise({v} > 0, {a}, {b})")
        }
        9 => {
            let a = diff_random_function_expr(random, v, depth - 1);
            let p = random.pick(&["0", "1", "2", "3", "(-1)"]);
            format!("({a})^{p}")
        }
        10 => format!("0*log({v})"),
        11 => format!("y*log({v})"),
        12 => random.pick(&["", "1 +", "sin()", "foo(x)"]).to_owned(),
        _ => functions_random_expr(random, 2),
    }
}

fn diff_random_request(index: u64) -> (Request, Limits, bool) {
    let mut random = SplitMix64(DIFF_RANDOM_SEED.wrapping_add(index));
    let op_idx = (index % 2) as usize;
    let operation = DIFF_OPERATIONS[op_idx];
    let var = diff_random_var(&mut random);

    // Ensure every built-in function is directly hit across the 1,000 cases.
    let input = if operation == "f-diff" {
        if (index / 2) < 11 {
            let f = DIFF_ELEVEN_FUNCTIONS[(index / 2) as usize];
            if f == "rootn" {
                "rootn(x^2 + 1, 3)".to_owned()
            } else {
                format!("{f}(x)")
            }
        } else {
            diff_random_function_expr(&mut random, var, 2)
        }
    } else {
        diff_random_rational_expr(&mut random, var)
    };

    let mut request = Request::new(operation, var, &input);

    if operation == "f-diff" {
        // Attach optional `scope` role (valid, empty, contradictory, syntax-error, duplicate).
        match random.below(10) {
            0 => {}
            1 => request = request.with_operand("scope", ""),
            2 => request = request.with_operand("scope", "x: positive, x: negative"),
            3 => request = request.with_operand("scope", "x: bogus"),
            4 => {
                request = request
                    .with_operand("scope", "x: real")
                    .with_operand("scope", "y: real");
            }
            5 => request = request.with_operand("scope", "x: positive"),
            6 => request = request.with_operand("scope", "x: real, y: real"),
            7 => request = request.with_operand("scope", "t: real"),
            _ => request = request.with_operand("scope", "x: real"),
        }

        // Attach optional `order` role (omitted, 0, 1..5, negative, fractional, symbolic, huge, condition, duplicate).
        match random.below(18) {
            0..=3 => {}
            4 => request = request.with_operand("order", "0"),
            5..=8 => request = request.with_operand("order", "1"),
            9 => request = request.with_operand("order", "2"),
            10 => {
                let ord = random.pick(&["3", "4", "5"]);
                request = request.with_operand("order", ord);
            }
            11 => request = request.with_operand("order", "-1"),
            12 => request = request.with_operand("order", "1/2"),
            13 => {
                let bad = random.pick(&["x", "pi", "sin(1)", "piecewise(x > 0, 1, 2)"]);
                request = request.with_operand("order", bad);
            }
            14 => request = request.with_operand("order", "2^100"),
            15 => request = request.with_operand("order", "x > 0"),
            16 => {
                request = request
                    .with_operand("order", "1")
                    .with_operand("order", "2");
            }
            _ => request = request.with_operand("unknown_role", "1"),
        }
    } else if random.below(12) == 0 {
        let extra = random.pick(&["scope", "order", "extra"]);
        request = request.with_operand(extra, "1");
    }

    let limits = match random.below(12) {
        0 => Limits::new().with_max_work(1 + random.below(150)),
        1 => Limits::new().with_max_nodes(1 + random.below(40)),
        2 => Limits::new().with_max_storage_bytes(1 + random.below(300)),
        3 => Limits::new().with_max_output_bytes(1 + random.below(50)),
        4 => Limits::new().with_max_depth(1 + random.below(10)),
        5 => Limits::new().with_max_exponent(1 + random.below(3)),
        _ => Limits::new().with_max_work(50_000),
    };
    let cancel_before = random.below(25) == 0;
    (request, limits, cancel_before)
}

fn is_listed_diff(kind: ErrorKind) -> bool {
    matches!(
        kind,
        ErrorKind::ResourceLimit
            | ErrorKind::Cancelled
            | ErrorKind::Fault(
                FaultKind::Syntax
                    | FaultKind::UnknownSymbol
                    | FaultKind::DivisionByZero
                    | FaultKind::NonIntegerExponent
                    | FaultKind::NotPolynomial
                    | FaultKind::Unsupported
                    | FaultKind::OutsideDomain
                    | FaultKind::ContradictoryAssumptions
            )
    )
}

fn check_diff_random_request(
    request: &Request,
    limits: Limits,
    cancel_before: bool,
    nested: usize,
    max_fallback_bytes: usize,
) -> Result<(usize, String), String> {
    let op_idx = DIFF_OPERATIONS
        .iter()
        .position(|&op| op == request.operation)
        .ok_or_else(|| format!("unexpected operation {}", request.operation))?;

    let flag = CancelFlag::new();
    if cancel_before {
        flag.cancel();
    }
    let mut ctx = Context::new(limits, flag);
    let outcome = execute(request, &mut ctx);
    if ctx.retained() != Storage::ZERO || ctx.open_frames() != 0 {
        return Err(format!(
            "leaked retained/frames after execute: frames={}",
            ctx.open_frames()
        ));
    }

    let tag = match outcome.result() {
        Ok(Settled::Value(Answer::FunctionValue(_))) if op_idx == 0 => "value".to_owned(),
        Ok(Settled::Value(Answer::RationalFunction(_))) if op_idx == 1 => "value".to_owned(),
        Ok(_) => return Err(format!("unexpected answer variant for op_idx={op_idx}")),
        Err(error) if !is_listed_diff(error.kind()) => {
            return Err(format!("unlisted error kind: {:?}", error.kind()));
        }
        Err(error) => {
            if error.frames().len().saturating_sub(1) > nested {
                return Err(format!(
                    "nested frames {} exceeds {nested}",
                    error.frames().len().saturating_sub(1)
                ));
            }
            let fb_ctx = &mut Context::new(Limits::new(), CancelFlag::new());
            match serialize(&outcome, fb_ctx) {
                Ok(fb) => {
                    let kind = verify_line_format_safe(&fb)?;
                    if kind != "error" && kind != "error-at" {
                        return Err(format!("expected error fallback line, got {kind}"));
                    }
                    if fb.len() > max_fallback_bytes {
                        return Err(format!(
                            "fallback line {} bytes > {max_fallback_bytes}",
                            fb.len()
                        ));
                    }
                }
                Err(err) => return Err(format!("fallback serialize failed: {:?}", err.kind())),
            }
            match error.exceeded().map(|e| e.id()) {
                Some(LimitId::Field(field)) => format!("ResourceLimit {}", field.name()),
                Some(_) => "ResourceLimit parameter".to_owned(),
                None => format!("{:?}", error.kind()),
            }
        }
    };

    let ser = serialize(&outcome, &mut ctx);
    if ctx.retained() != Storage::ZERO || ctx.open_frames() != 0 {
        return Err(format!(
            "leaked retained/frames after serialize: frames={}",
            ctx.open_frames()
        ));
    }
    match &ser {
        Ok(bytes) => {
            let line_kind = verify_line_format_safe(bytes)?;
            if outcome.result().is_ok() && line_kind != "answer" {
                return Err(format!("expected answer line, got {line_kind}"));
            }
        }
        Err(err)
            if err.kind() == ErrorKind::ResourceLimit
                || (cancel_before && err.kind() == ErrorKind::Cancelled) => {}
        Err(err) => return Err(format!("unexpected serialize error: {:?}", err.kind())),
    }

    Ok((op_idx, tag))
}

#[test]
fn function_diff_and_rat_diff_1000_seeded_random_requests_never_panic() {
    let handle = std::thread::Builder::new()
        .name("diff-random-2mib-stack".to_owned())
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            let nested = nested_frames();
            let max_fallback_bytes = fallback_bound();
            assert_eq!(max_fallback_bytes, 1_097);

            let mut successes = [0_u64; 2];
            let mut errors = [0_u64; 2];
            let mut seen_kinds: BTreeMap<String, u64> = BTreeMap::new();

            for index in 0..DIFF_RANDOM_CASES {
                let (request, limits, cancel_before) = diff_random_request(index);
                let found = catch_unwind(AssertUnwindSafe(|| {
                    check_diff_random_request(
                        &request,
                        limits,
                        cancel_before,
                        nested,
                        max_fallback_bytes,
                    )
                }));
                let (op_idx, tag) = match found {
                    Ok(Ok(pair)) => pair,
                    Ok(Err(message)) => panic!(
                        "diff random request {index} (seed {DIFF_RANDOM_SEED:#x}): {message}"
                    ),
                    Err(_) => {
                        panic!("diff random request {index} (seed {DIFF_RANDOM_SEED:#x}) panicked")
                    }
                };
                if tag == "value" {
                    successes[op_idx] += 1;
                } else {
                    errors[op_idx] += 1;
                    *seen_kinds.entry(tag).or_default() += 1;
                }
            }

            for (op_idx, op_name) in DIFF_OPERATIONS.iter().enumerate() {
                assert!(
                    successes[op_idx] > 0,
                    "{op_name} had no successes across {DIFF_RANDOM_CASES} cases"
                );
                assert!(
                    errors[op_idx] > 0,
                    "{op_name} had no errors across {DIFF_RANDOM_CASES} cases"
                );
            }
            for required_err in [
                "Fault(Syntax)",
                "Fault(Unsupported)",
                "Fault(OutsideDomain)",
                "Fault(DivisionByZero)",
                "Fault(NotPolynomial)",
            ] {
                assert!(
                    seen_kinds.get(required_err).copied().unwrap_or(0) > 0,
                    "missing required error kind {required_err} in {seen_kinds:?}"
                );
            }
            assert!(
                seen_kinds.keys().any(|k| k.starts_with("ResourceLimit ")),
                "missing ResourceLimit in {seen_kinds:?}"
            );
            let total: u64 = successes.iter().sum::<u64>() + errors.iter().sum::<u64>();
            assert_eq!(total, DIFF_RANDOM_CASES);
        })
        .expect("spawn 2 MiB stack thread");

    handle
        .join()
        .expect("diff random 2 MiB stack thread panicked");
}

// ---------------------------------------------------------------------------
// Seeded 1,000 random requests for `f-series`

const SERIES_RANDOM_SEED: u64 = 0x5EED_0000_0000_0A00;
const SERIES_RANDOM_CASES: u64 = 1_000;
const SERIES_ELEVEN_FUNCTIONS: [&str; 11] = [
    "sin", "cos", "tan", "asin", "acos", "atan", "exp", "log", "sqrt", "rootn", "abs",
];

fn series_random_var(random: &mut SplitMix64) -> &'static str {
    match random.below(24) {
        0 => "",
        1 => "1x",
        2 => "x y",
        3 => "pi",
        4 => "i",
        5 => "undefined",
        6..=8 => "t",
        9..=11 => "y",
        _ => "x",
    }
}

fn series_random_expr(random: &mut SplitMix64, var: &str, depth: u8) -> String {
    let v = if matches!(var, "x" | "t" | "y") {
        var
    } else {
        "x"
    };
    if depth == 0 {
        return match random.below(12) {
            0 => v.to_owned(),
            1 => format!("{v} + 1"),
            2 => format!("{v}^2 + 1"),
            3 => format!("{v}/2"),
            4 => format!("1/{v}"),
            5 => "1/0".to_owned(),
            6 => format!("1/({v} - {v})"),
            7 => format!("{v}^(1/3)"),
            8 => format!("2*{v} + 1"),
            9 => "0".to_owned(),
            10 => format!("1 - {v}^2"),
            _ => format!("1 + {v}"),
        };
    }
    match random.below(16) {
        0..=5 => {
            let f = random.pick(&SERIES_ELEVEN_FUNCTIONS);
            let arg = series_random_expr(random, v, depth - 1);
            if f == "rootn" {
                let deg = random.pick(&["0", "1", "2", "3", "4", "y"]);
                format!("rootn({arg}, {deg})")
            } else {
                format!("{f}({arg})")
            }
        }
        6 => {
            let a = series_random_expr(random, v, depth - 1);
            let b = series_random_expr(random, v, depth - 1);
            let op = random.pick(&[" + ", " - ", " * "]);
            format!("({a}){op}({b})")
        }
        7 => {
            let a = series_random_expr(random, v, depth - 1);
            let b = series_random_expr(random, v, depth - 1);
            format!("({a})/({b})")
        }
        8 => format!("1/sin({v})"),
        9 => format!("log({v}) + sqrt({v})"),
        10 => {
            let a = series_random_expr(random, v, depth - 1);
            let b = series_random_expr(random, v, depth - 1);
            format!("piecewise({v} > 0, {a}, {b})")
        }
        11 => format!("derivative(sin({v}), {v}, 1)"),
        12 => format!("substitute(sin({v}), {v} = 1)"),
        13 => {
            let a = series_random_expr(random, v, depth - 1);
            let p = random.pick(&["0", "1", "2", "3", "(-1)"]);
            format!("({a})^{p}")
        }
        14 => random
            .pick(&["", "1 +", "sin()", "foo(x)", "1/0"])
            .to_owned(),
        _ => format!("exp({v}) * sin({v})"),
    }
}

fn series_random_request(index: u64) -> (Request, Limits, bool) {
    let mut random = SplitMix64(SERIES_RANDOM_SEED.wrapping_add(index));

    // Direct hits for all 11 registered functions at regular points so every
    // function slot is exercised on valid inputs first.
    if index < 11 {
        let (input, center, order, scope) = match index {
            0 => ("sin(x)", "0", "4", None),
            1 => ("cos(x)", "0", "4", None),
            2 => ("tan(x)", "pi/2", "3", None),
            3 => ("asin(x)", "0", "4", Some("x: real")),
            4 => ("acos(x/2)", "0", "4", Some("x: real")),
            5 => ("atan(x)", "0", "4", Some("x: real")),
            6 => ("exp(x)", "0", "4", None),
            7 => ("log(x)", "1", "4", None),
            8 => ("sqrt(x)", "1", "4", None),
            9 => ("rootn(x, 3)", "1", "4", None),
            _ => ("abs(x)", "1", "3", Some("x: real")),
        };
        let mut req = Request::new("f-series", "x", input);
        if let Some(s) = scope {
            req = req.with_operand("scope", s);
        }
        req = req
            .with_operand("center", center)
            .with_operand("order", order);
        return (req, Limits::new().with_max_work(50_000), false);
    }

    let var = series_random_var(&mut random);
    let input = series_random_expr(&mut random, var, 2);
    let mut request = Request::new("f-series", var, &input);

    // Optional `scope` role: omitted, valid, empty, contradictory, malformed, duplicate.
    match random.below(12) {
        0..=2 => {}
        3 => request = request.with_operand("scope", ""),
        4 => request = request.with_operand("scope", "x: positive, x: negative"),
        5 => request = request.with_operand("scope", "x: bogus"),
        6 => {
            request = request
                .with_operand("scope", "x: real")
                .with_operand("scope", "y: real");
        }
        7 => request = request.with_operand("scope", "x: positive"),
        8 => request = request.with_operand("scope", "t: real"),
        9 => request = request.with_operand("scope", "x: real, y: real"),
        _ => request = request.with_operand("scope", "x: real"),
    }

    // Required `center` role: valid closed, free-symbol, condition, malformed, missing, duplicate.
    match random.below(18) {
        0..=4 => request = request.with_operand("center", "0"),
        5..=7 => request = request.with_operand("center", "1"),
        8 => request = request.with_operand("center", "pi/2"),
        9 => request = request.with_operand("center", "-2"),
        10 => request = request.with_operand("center", "1/2"),
        11 => {
            let free = random.pick(&["x", "y + 1", "substitute(x, x = y)"]);
            request = request.with_operand("center", free);
        }
        12 => request = request.with_operand("center", "x > 0"),
        13 => request = request.with_operand("center", "1 +"),
        14 => {} // missing center
        15 => {
            request = request
                .with_operand("center", "0")
                .with_operand("center", "1");
        }
        16 => request = request.with_operand("center", "substitute(x, x = 1)"),
        _ => request = request.with_operand("center", "i"),
    }

    // Required `order` role: valid 0..5, negative, fractional, symbolic, huge, condition, missing, duplicate.
    match random.below(20) {
        0 => request = request.with_operand("order", "0"),
        1..=4 => request = request.with_operand("order", "3"),
        5..=7 => request = request.with_operand("order", "4"),
        8..=9 => {
            let ord = random.pick(&["1", "2", "5"]);
            request = request.with_operand("order", ord);
        }
        10 => request = request.with_operand("order", "-1"),
        11 => request = request.with_operand("order", "1/2"),
        12 => {
            let bad = random.pick(&["x", "pi", "i", "sin(1)", "piecewise(x > 0, 1, 2)"]);
            request = request.with_operand("order", bad);
        }
        13 => request = request.with_operand("order", "2^100"),
        14 => request = request.with_operand("order", "x > 0"),
        15 => {} // missing order
        16 => {
            request = request
                .with_operand("order", "3")
                .with_operand("order", "4");
        }
        17 => request = request.with_operand("order", "1 +"),
        18 => {
            request = request
                .with_operand("order", "3")
                .with_operand("unknown_role", "1");
        }
        _ => request = request.with_operand("order", "2"),
    }

    let limits = match random.below(12) {
        0 => Limits::new().with_max_work(1 + random.below(150)),
        1 => Limits::new().with_max_nodes(1 + random.below(40)),
        2 => Limits::new().with_max_storage_bytes(1 + random.below(400)),
        3 => Limits::new().with_max_output_bytes(1 + random.below(60)),
        4 => Limits::new().with_max_depth(1 + random.below(10)),
        5 => Limits::new().with_max_exponent(1 + random.below(3)),
        _ => Limits::new().with_max_work(50_000),
    };
    let cancel_before = random.below(25) == 0;
    (request, limits, cancel_before)
}

fn is_listed_series(kind: ErrorKind) -> bool {
    matches!(
        kind,
        ErrorKind::ResourceLimit
            | ErrorKind::Cancelled
            | ErrorKind::Fault(
                FaultKind::Syntax
                    | FaultKind::UnknownSymbol
                    | FaultKind::DivisionByZero
                    | FaultKind::NonIntegerExponent
                    | FaultKind::Unsupported
                    | FaultKind::OutsideDomain
                    | FaultKind::ContradictoryAssumptions
            )
    )
}

fn check_series_random_request(
    request: &Request,
    limits: Limits,
    cancel_before: bool,
    nested: usize,
    max_fallback_bytes: usize,
) -> Result<String, String> {
    let flag = CancelFlag::new();
    if cancel_before {
        flag.cancel();
    }
    let mut ctx = Context::new(limits, flag);
    let outcome = execute(request, &mut ctx);
    if ctx.retained() != Storage::ZERO || ctx.open_frames() != 0 {
        return Err(format!(
            "leaked retained/frames after execute: frames={}",
            ctx.open_frames()
        ));
    }

    let tag = match outcome.result() {
        Ok(Settled::Value(Answer::Series(se))) => {
            if se.is_evaluated() {
                "evaluated".to_owned()
            } else {
                "unevaluated".to_owned()
            }
        }
        Ok(_) => return Err("unexpected answer variant for f-series".to_owned()),
        Err(error) if !is_listed_series(error.kind()) => {
            return Err(format!("unlisted error kind: {:?}", error.kind()));
        }
        Err(error) => {
            if error.frames().len().saturating_sub(1) > nested {
                return Err(format!(
                    "nested frames {} exceeds {nested}",
                    error.frames().len().saturating_sub(1)
                ));
            }
            let fb_ctx = &mut Context::new(Limits::new(), CancelFlag::new());
            match serialize(&outcome, fb_ctx) {
                Ok(fb) => {
                    let kind = verify_line_format_safe(&fb)?;
                    if kind != "error" && kind != "error-at" {
                        return Err(format!("expected error fallback line, got {kind}"));
                    }
                    if fb.len() > max_fallback_bytes {
                        return Err(format!(
                            "fallback line {} bytes > {max_fallback_bytes}",
                            fb.len()
                        ));
                    }
                }
                Err(err) => return Err(format!("fallback serialize failed: {:?}", err.kind())),
            }
            match error.exceeded().map(|e| e.id()) {
                Some(LimitId::Field(field)) => format!("ResourceLimit {}", field.name()),
                Some(_) => "ResourceLimit parameter".to_owned(),
                None => format!("{:?}", error.kind()),
            }
        }
    };

    let ser = serialize(&outcome, &mut ctx);
    if ctx.retained() != Storage::ZERO || ctx.open_frames() != 0 {
        return Err(format!(
            "leaked retained/frames after serialize: frames={}",
            ctx.open_frames()
        ));
    }
    match &ser {
        Ok(bytes) => {
            let line_kind = verify_line_format_safe(bytes)?;
            if outcome.result().is_ok() && line_kind != "answer" {
                return Err(format!("expected answer line, got {line_kind}"));
            }
        }
        Err(err)
            if err.kind() == ErrorKind::ResourceLimit
                || (cancel_before && err.kind() == ErrorKind::Cancelled) => {}
        Err(err) => return Err(format!("unexpected serialize error: {:?}", err.kind())),
    }

    Ok(tag)
}

#[test]
fn f_series_1000_seeded_random_requests_never_panic() {
    let handle = std::thread::Builder::new()
        .name("series-random-2mib-stack".to_owned())
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            let nested = nested_frames();
            let max_fallback_bytes = fallback_bound();
            assert_eq!(max_fallback_bytes, 1_097);

            let mut evaluated = 0_u64;
            let mut unevaluated = 0_u64;
            let mut errors = 0_u64;
            let mut seen_kinds: BTreeMap<String, u64> = BTreeMap::new();

            for index in 0..SERIES_RANDOM_CASES {
                let (request, limits, cancel_before) = series_random_request(index);
                let found = catch_unwind(AssertUnwindSafe(|| {
                    check_series_random_request(
                        &request,
                        limits,
                        cancel_before,
                        nested,
                        max_fallback_bytes,
                    )
                }));
                let tag = match found {
                    Ok(Ok(tag)) => tag,
                    Ok(Err(message)) => panic!(
                        "series random request {index} (seed {SERIES_RANDOM_SEED:#x}): {message}"
                    ),
                    Err(_) => {
                        panic!(
                            "series random request {index} (seed {SERIES_RANDOM_SEED:#x}) panicked"
                        )
                    }
                };
                match tag.as_str() {
                    "evaluated" => evaluated += 1,
                    "unevaluated" => unevaluated += 1,
                    _ => {
                        errors += 1;
                        *seen_kinds.entry(tag).or_default() += 1;
                    }
                }
            }

            assert!(
                evaluated > 0,
                "f-series had no evaluated values across {SERIES_RANDOM_CASES} cases"
            );
            assert!(
                unevaluated > 0,
                "f-series had no unevaluated values across {SERIES_RANDOM_CASES} cases"
            );
            assert!(
                errors > 0,
                "f-series had no errors across {SERIES_RANDOM_CASES} cases"
            );
            for required_err in [
                "Fault(Syntax)",
                "Fault(Unsupported)",
                "Fault(UnknownSymbol)",
                "Fault(OutsideDomain)",
                "Fault(DivisionByZero)",
            ] {
                assert!(
                    seen_kinds.get(required_err).copied().unwrap_or(0) > 0,
                    "missing required error kind {required_err} in {seen_kinds:?}"
                );
            }
            assert!(
                seen_kinds.keys().any(|k| k.starts_with("ResourceLimit ")),
                "missing ResourceLimit in {seen_kinds:?}"
            );
            assert_eq!(evaluated + unevaluated + errors, SERIES_RANDOM_CASES);
        })
        .expect("spawn 2 MiB stack thread");

    handle
        .join()
        .expect("series random 2 MiB stack thread panicked");
}

// ---------------------------------------------------------------------------
// Real algebraic numbers: `alg-at` nested-frame coverage in the main random
// generator and 1,000 fixed-seed random requests across all six commands.

#[test]
fn random_requests_include_alg_at_with_bounded_nested_frames() {
    let nested = nested_frames();
    assert_eq!(nested, 1);
    let max_fallback_bytes = fallback_bound();
    assert_eq!(max_fallback_bytes, 1_097);

    let mut alg_at_total = 0_u64;
    let mut alg_at_nested = 0_u64;
    for (category, index) in schedule() {
        if category != Category::General {
            continue;
        }
        let (req, limits) = request(category, index);
        if req.operation != "alg-at" {
            continue;
        }
        alg_at_total += 1;
        let mut own = Context::new(limits, CancelFlag::new());
        let outcome = execute(&req, &mut own);
        if let Err(err) = outcome.result() {
            let depth = err.frames().len().saturating_sub(1);
            assert!(
                depth <= nested,
                "alg-at request {index} exceeded nested bound {nested}: {err:?}"
            );
            if depth == nested {
                assert_eq!(err.frames()[1].name(), "algebraic-evaluation");
                alg_at_nested += 1;
            }
            let fb = serialize(
                &outcome,
                &mut Context::new(Limits::new(), CancelFlag::new()),
            )
            .expect("fallback line for alg-at error");
            assert!(fb.len() <= max_fallback_bytes);
            assert_eq!(fb.last(), Some(&b'\n'));
        }
    }
    assert!(
        alg_at_total >= 100,
        "expected >=100 alg-at requests, got {alg_at_total}"
    );
    assert!(
        alg_at_nested > 0,
        "expected >=1 alg-at request hitting nested algebraic-evaluation frame"
    );
}

const REAL_ALG_RANDOM_SEED: u64 = 0x5EED_0000_0000_0601;
const REAL_ALG_RANDOM_CASES: u64 = 1_000;

fn real_alg_random_atom(random: &mut SplitMix64) -> &'static str {
    random.pick(&[
        "0",
        "1",
        "-2",
        "3/2",
        "-8",
        "root(x^2 - 2, 1)",
        "root(x^2 - 2, 0)",
        "root(x^2 - 3, 1)",
        "root(t^2 - 2, 1)",
        "root(x^3 - 3*x + 1, 1)",
        "root(x^3 - 2, 0)",
        "root(x^2 + 1, 0)",
        "root(x^2 - 2, -1)",
        "root(x + y, 0)",
        "sqrt(2)",
        "x",
        "1/0",
    ])
}

fn real_alg_random_expr(random: &mut SplitMix64) -> String {
    let a = real_alg_random_atom(random);
    match random.below(5) {
        0 => a.to_owned(),
        1 => format!("{a} + {}", real_alg_random_atom(random)),
        2 => format!("{a} * {}", real_alg_random_atom(random)),
        3 => format!("({a}) / ({})", real_alg_random_atom(random)),
        _ => format!("({a})^{}", random.pick(&["0", "1", "2", "-1", "3"])),
    }
}

fn real_alg_random_request(index: u64) -> (Request, Limits, bool) {
    let random = &mut SplitMix64(REAL_ALG_RANDOM_SEED.wrapping_add(index));
    let op = random.pick(&[
        "alg",
        "alg-root",
        "radical",
        "alg-compare",
        "minpoly",
        "alg-at",
    ]);
    let var = random.pick(&["x", "x", "t", "", "1x", "pi"]);
    let mut request = match op {
        "alg" | "minpoly" => {
            let input = if random.below(15) == 0 {
                String::new()
            } else {
                real_alg_random_expr(random)
            };
            Request::new(op, var, &input)
        }
        "alg-root" => {
            let poly = random.pick(&[
                "x^2 - 2",
                "t^2 - 2",
                "x^3 - 3*x + 1",
                "(x - 1)^2*(x + 2)",
                "x^2 + 1",
                "0",
                "5",
                "1/x",
                "x + y",
                "",
            ]);
            let idx = random.pick(&["0", "1", "2", "3", "-1", "1/2", "x", "10000"]);
            let mut r = Request::new(op, var, poly);
            if random.below(12) != 0 {
                r = r.with_operand("index", idx);
            }
            r
        }
        "radical" => {
            let radicand = real_alg_random_atom(random);
            let deg = random.pick(&["1", "2", "3", "4", "0", "-2", "1/2", "x", "10000"]);
            let mut r = Request::new(op, var, radicand);
            if random.below(12) != 0 {
                r = r.with_operand("degree", deg);
            }
            r
        }
        "alg-compare" => {
            let left = real_alg_random_atom(random);
            let right = real_alg_random_atom(random);
            let mut r = Request::new(op, var, left);
            if random.below(12) != 0 {
                r = r.with_operand("right", right);
            }
            r
        }
        _ => {
            let func = random.pick(&[
                "x^2 + 1",
                "t^2 + 1",
                "(t^2 + 1)/(t - 1)",
                "0/(x^2 - 2)",
                "1/(x^2 - 2)",
                "(x^2 - 2)/(x^2 - 2)",
                "1/0",
                "sin(x)",
                "",
            ]);
            let pt = real_alg_random_atom(random);
            let mut r = Request::new("alg-at", var, func);
            if random.below(12) != 0 {
                r = r.with_operand("point", pt);
            }
            r
        }
    };
    if random.below(20) == 0 {
        request = request.with_operand("unknown_role", "1");
    }
    let limits = match random.below(6) {
        0 => Limits::new().with_max_work(1 + random.below(500)),
        1 => Limits::new().with_max_output_bytes(1 + random.below(64)),
        2 => Limits::new().with_max_nodes(1 + random.below(32)),
        3 => Limits::new().with_max_storage_bytes(1 + random.below(256)),
        4 => Limits::new().with_max_exponent(1 + random.below(4)),
        _ => Limits::new().with_max_work(50_000),
    };
    let cancel_before = random.below(25) == 0;
    (request, limits, cancel_before)
}

fn is_listed_real_alg(kind: ErrorKind) -> bool {
    matches!(
        kind,
        ErrorKind::ResourceLimit
            | ErrorKind::Cancelled
            | ErrorKind::Fault(
                FaultKind::Syntax
                    | FaultKind::UnknownSymbol
                    | FaultKind::DivisionByZero
                    | FaultKind::NonIntegerExponent
                    | FaultKind::NotPolynomial
                    | FaultKind::Unsupported
                    | FaultKind::OutsideDomain
                    | FaultKind::InvalidInterval
            )
    )
}

#[test]
fn seeded_1000_random_real_algebraic_requests_never_panic() {
    let handle = std::thread::Builder::new()
        .name("real-alg-random-2mib-stack".to_owned())
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            let nested = nested_frames();
            let max_fallback_bytes = fallback_bound();
            assert_eq!(max_fallback_bytes, 1_097);

            let mut values = 0_u64;
            let mut errors = 0_u64;
            let mut nested_hits = 0_u64;
            let mut seen_kinds: BTreeMap<String, u64> = BTreeMap::new();

            for index in 0..REAL_ALG_RANDOM_CASES {
                let (request, limits, cancel_before) = real_alg_random_request(index);
                let found = catch_unwind(AssertUnwindSafe(
                    || -> Result<(bool, bool, String), String> {
                        let flag = CancelFlag::new();
                        if cancel_before {
                            flag.cancel();
                        }
                        let mut ctx = Context::new(limits, flag);
                        let outcome = execute(&request, &mut ctx);
                        if ctx.retained() != Storage::ZERO || ctx.open_frames() != 0 {
                            return Err(format!(
                                "leaked retained/frames after execute: {}",
                                ctx.open_frames()
                            ));
                        }
                        let (is_ok, hit_nested, tag) = match outcome.result() {
                            Ok(Settled::Value(Answer::RealAlgebraic(_) | Answer::Term(_))) => {
                                (true, false, "value".to_owned())
                            }
                            Ok(_) => return Err("unexpected answer variant".to_owned()),
                            Err(err) if !is_listed_real_alg(err.kind()) => {
                                return Err(format!("unlisted error kind: {:?}", err.kind()));
                            }
                            Err(err) => {
                                let depth = err.frames().len().saturating_sub(1);
                                if depth > nested {
                                    return Err(format!("nested frames {depth} > {nested}"));
                                }
                                let hit = depth == nested
                                    && err.frames()[1].name() == "algebraic-evaluation";
                                let mut fb_ctx = Context::new(Limits::new(), CancelFlag::new());
                                let fb = serialize(&outcome, &mut fb_ctx).map_err(|e| {
                                    format!("fallback serialize failed: {:?}", e.kind())
                                })?;
                                let kind = verify_line_format_safe(&fb)?;
                                if kind != "error" && kind != "error-at" {
                                    return Err(format!(
                                        "expected error fallback line, got {kind}"
                                    ));
                                }
                                if fb.len() > max_fallback_bytes {
                                    return Err(format!(
                                        "fallback {} > {max_fallback_bytes}",
                                        fb.len()
                                    ));
                                }
                                let label = match err.exceeded().map(|e| e.id()) {
                                    Some(LimitId::Field(field)) => {
                                        format!("ResourceLimit {}", field.name())
                                    }
                                    Some(_) => "ResourceLimit parameter".to_owned(),
                                    None => format!("{:?}", err.kind()),
                                };
                                (false, hit, label)
                            }
                        };
                        let ser = serialize(&outcome, &mut ctx);
                        if ctx.retained() != Storage::ZERO || ctx.open_frames() != 0 {
                            return Err(format!(
                                "leaked retained/frames after serialize: {}",
                                ctx.open_frames()
                            ));
                        }
                        match &ser {
                            Ok(bytes) => {
                                let _ = verify_line_format_safe(bytes)?;
                            }
                            Err(err)
                                if err.kind() == ErrorKind::ResourceLimit
                                    || (cancel_before && err.kind() == ErrorKind::Cancelled) => {}
                            Err(err) => {
                                return Err(format!(
                                    "unexpected serialize error: {:?}",
                                    err.kind()
                                ));
                            }
                        }
                        Ok((is_ok, hit_nested, tag))
                    },
                ));
                let (is_ok, hit_nested, tag) = match found {
                    Ok(Ok(res)) => res,
                    Ok(Err(msg)) => panic!(
                        "real-alg random request {index} (seed {REAL_ALG_RANDOM_SEED:#x}): {msg}"
                    ),
                    Err(_) => panic!(
                        "real-alg random request {index} (seed {REAL_ALG_RANDOM_SEED:#x}) panicked"
                    ),
                };
                if is_ok {
                    values += 1;
                } else {
                    errors += 1;
                    *seen_kinds.entry(tag).or_default() += 1;
                }
                if hit_nested {
                    nested_hits += 1;
                }
            }

            assert!(values > 0, "expected positive real-alg random outcomes");
            assert!(errors > 0, "expected error real-alg random outcomes");
            assert!(
                nested_hits > 0,
                "expected nested algebraic-evaluation frames"
            );
            for required in [
                "Fault(Syntax)",
                "Fault(Unsupported)",
                "Fault(UnknownSymbol)",
                "Fault(OutsideDomain)",
                "Fault(DivisionByZero)",
            ] {
                assert!(
                    seen_kinds.get(required).copied().unwrap_or(0) > 0,
                    "missing {required} in {seen_kinds:?}"
                );
            }
            assert!(
                seen_kinds.keys().any(|k| k.starts_with("ResourceLimit ")),
                "missing ResourceLimit in {seen_kinds:?}"
            );
            assert_eq!(values + errors, REAL_ALG_RANDOM_CASES);
        })
        .expect("spawn 2 MiB stack thread");

    handle
        .join()
        .expect("real-alg random 2 MiB stack thread panicked");
}

const SUBS_AT_RANDOM_SEED: u64 = 0x50B5_A700_1234_5678;
const SUBS_AT_RANDOM_CASES: u64 = 1_000;

fn subs_at_random_request(index: u64) -> (Request, Limits, bool) {
    let mut rng = SplitMix64(SUBS_AT_RANDOM_SEED ^ index.wrapping_mul(0x9E37_79B9_7F4A_7C15));
    let op = match index % 3 {
        0 => "subs",
        1 => "f-subs",
        _ => "at",
    };

    let vars = ["x", "y", "t", "1bad", "pi", ""];
    let var = if op == "at" && rng.below(10) == 0 {
        rng.pick(&vars)
    } else if op == "at" && rng.below(4) == 0 {
        "t"
    } else {
        "x"
    };

    let inputs = [
        "x - y",
        "x^2 + y*z",
        "1/x",
        "sqrt(x^2) + log(y)",
        "(x^2 - 1)/(x - 1)",
        "0*(1/x)",
        "(1/x)^0",
        "1/t",
        "sin(x) + cos(y)",
        "piecewise(x != 0, 1/x, 0)",
        "substitute(rootn(x, 3), x = 8) + derivative(rootn(x, 3), x, 2)",
        "1/0",
        "x +",
        "",
    ];
    let scopes = [
        "",
        "x: real",
        "x: positive, y: nonzero",
        "x: integer",
        "x: positive, x: negative",
        "x: badprop",
    ];
    let bindings = [
        "x = y",
        "y = x",
        "x = x + 1",
        "x = 0",
        "x = -3",
        "x = 3/2",
        "z = 2",
        "x = 1/0",
        "x = 1+",
        "x =",
        "2x = 1",
        "pi = 1",
        "x == 1",
        "no_equals",
    ];
    let points = [
        "2",
        "1",
        "0",
        "1/2 + 1/3",
        "-5/7",
        "x",
        "pi",
        "sqrt(2)",
        "1/0",
        "1+",
    ];

    let input = rng.pick(&inputs);
    let mut req = Request::new(op, var, input);

    match op {
        "subs" => {
            let count = if rng.below(15) == 0 {
                0
            } else {
                1 + rng.below(3)
            };
            for _ in 0..count {
                req = req.with_operand("binding", rng.pick(&bindings));
            }
        }
        "f-subs" => {
            if rng.below(3) < 2 {
                let s = rng.pick(&scopes);
                if !s.is_empty() {
                    req = req.with_operand("scope", s);
                }
            }
            let count = rng.below(4);
            for _ in 0..count {
                req = req.with_operand("binding", rng.pick(&bindings));
            }
        }
        _ => {
            if rng.below(20) != 0 {
                req = req.with_operand("point", rng.pick(&points));
            }
        }
    }

    let limits = if rng.below(12) == 0 {
        Limits::new().with_max_work(rng.below(26))
    } else if rng.below(16) == 0 {
        Limits::new().with_max_nodes(1 + rng.below(12))
    } else {
        Limits::new()
    };
    let cancel_before = rng.below(20) == 0;
    (req, limits, cancel_before)
}

#[test]
fn seeded_1000_random_subs_f_subs_and_at_requests_never_panic() {
    let handle = std::thread::Builder::new()
        .name("subs-at-random-2mib-stack".to_owned())
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            let nested = nested_frames();
            let max_fallback_bytes = fallback_bound();
            assert_eq!(max_fallback_bytes, 1_097);

            let mut values = 0_u64;
            let mut errors = 0_u64;
            let mut seen_kinds: BTreeMap<String, u64> = BTreeMap::new();

            for index in 0..SUBS_AT_RANDOM_CASES {
                let (request, limits, cancel_before) = subs_at_random_request(index);
                let found = catch_unwind(AssertUnwindSafe(|| -> Result<String, String> {
                    let flag = CancelFlag::new();
                    if cancel_before {
                        flag.cancel();
                    }
                    let mut ctx = Context::new(limits, flag);
                    let outcome = execute(&request, &mut ctx);
                    if ctx.retained() != Storage::ZERO || ctx.open_frames() != 0 {
                        return Err(format!(
                            "leaked retained/frames after execute: frames={}",
                            ctx.open_frames()
                        ));
                    }
                    let tag = match outcome.result() {
                        Ok(Settled::Value(_)) => "value".to_owned(),
                        Ok(other) => {
                            return Err(format!("unexpected settled outcome {other:?}"));
                        }
                        Err(error) => {
                            if !matches!(
                                error.kind(),
                                ErrorKind::ResourceLimit
                                    | ErrorKind::Cancelled
                                    | ErrorKind::Fault(
                                        FaultKind::Syntax
                                            | FaultKind::Unsupported
                                            | FaultKind::InvalidBinding
                                            | FaultKind::UnknownSymbol
                                            | FaultKind::NotPolynomial
                                            | FaultKind::DivisionByZero
                                            | FaultKind::OutsideDomain
                                            | FaultKind::NonIntegerExponent
                                            | FaultKind::ContradictoryAssumptions
                                    )
                            ) {
                                return Err(format!("unlisted error kind {:?}", error.kind()));
                            }
                            if error.frames().len() > 1 + nested {
                                return Err(format!(
                                    "frame depth {} exceeds 1 + {nested}",
                                    error.frames().len()
                                ));
                            }
                            let mut fb_ctx = Context::new(Limits::new(), CancelFlag::new());
                            let fb = serialize(&outcome, &mut fb_ctx).map_err(|e| {
                                format!("fallback serialize failed: {:?}", e.kind())
                            })?;
                            if fb.len() > max_fallback_bytes {
                                return Err(format!(
                                    "fallback line {} bytes > {max_fallback_bytes}",
                                    fb.len()
                                ));
                            }
                            match error.exceeded().map(|e| e.id()) {
                                Some(LimitId::Field(field)) => {
                                    format!("ResourceLimit {}", field.name())
                                }
                                Some(_) => "ResourceLimit parameter".to_owned(),
                                None => format!("{:?}", error.kind()),
                            }
                        }
                    };
                    let ser = serialize(&outcome, &mut ctx);
                    if ctx.retained() != Storage::ZERO || ctx.open_frames() != 0 {
                        return Err(format!(
                            "leaked retained/frames after serialize: frames={}",
                            ctx.open_frames()
                        ));
                    }
                    match &ser {
                        Ok(bytes) => {
                            let _ = verify_line_format_safe(bytes)?;
                        }
                        Err(err)
                            if err.kind() == ErrorKind::ResourceLimit
                                || (cancel_before && err.kind() == ErrorKind::Cancelled) => {}
                        Err(err) => {
                            return Err(format!("unexpected serialize error: {:?}", err.kind()));
                        }
                    }
                    Ok(tag)
                }));
                let tag = match found {
                    Ok(Ok(tag)) => tag,
                    Ok(Err(msg)) => panic!(
                        "subs/f-subs/at random request {index} (seed {SUBS_AT_RANDOM_SEED:#x}): {msg}"
                    ),
                    Err(_) => panic!(
                        "subs/f-subs/at random request {index} (seed {SUBS_AT_RANDOM_SEED:#x}) panicked"
                    ),
                };
                if tag == "value" {
                    values += 1;
                } else {
                    errors += 1;
                    *seen_kinds.entry(tag).or_default() += 1;
                }
            }

            assert!(values > 0, "expected successful subs/f-subs/at values");
            assert!(errors > 0, "expected error outcomes");
            for required_err in [
                "Fault(InvalidBinding)",
                "Fault(OutsideDomain)",
                "Fault(DivisionByZero)",
                "Fault(Syntax)",
                "Fault(UnknownSymbol)",
                "Fault(NotPolynomial)",
                "Fault(ContradictoryAssumptions)",
            ] {
                assert!(
                    seen_kinds.get(required_err).copied().unwrap_or(0) > 0,
                    "missing required error kind {required_err} in {seen_kinds:?}"
                );
            }
            assert_eq!(values + errors, SUBS_AT_RANDOM_CASES);
        })
        .expect("spawn 2 MiB stack thread");

    handle
        .join()
        .expect("subs/f-subs/at random 2 MiB stack thread panicked");
}

const COMPLEX_RANDOM_SEED: u64 = 0xC049_1E50_2026_1211;
const COMPLEX_RANDOM_CASES: u64 = 1_000;

fn complex_random_request(index: u64) -> (Request, Limits, bool) {
    let mut rng = SplitMix64(COMPLEX_RANDOM_SEED ^ index.wrapping_mul(0x9E37_79B9_7F4A_7C15));
    let ops = [
        "complex",
        "complex-roots",
        "complex-root",
        "conjugate",
        "norm2",
        "principal-root",
        "complex-minpoly",
        "complex-at",
        "complex-equal",
        "complex-real",
        "complex-imag",
    ];
    let op = ops[(index as usize) % ops.len()];
    let vars = ["x", "t", "y", "1bad", "pi", ""];
    let var = if rng.below(10) == 0 {
        rng.pick(&vars)
    } else if rng.below(3) == 0 {
        "t"
    } else {
        "x"
    };

    let exprs = [
        "1 + 2*i",
        "(1 + 2*i)/(3 - 4*i)",
        "3 + 4*i",
        "-8",
        "-1",
        "0",
        "croot(x^3 - 2, 1)",
        "croot(x^3 - 2, 0) + 1",
        "croot(x^2 + 1, 1)",
        "rootn(3 + 4*i, 2)",
        "sqrt(-4)",
        "i/0",
        "x + i",
        "pi",
        "sin(1)",
        "croot(x^2 + 1)",
        "1 +",
        "",
    ];
    let polys = [
        "x^2 + 1",
        "(x^2 + 1)^2",
        "x^3 - 2",
        "t^2 + 1",
        "t^3 - 2",
        "5",
        "0",
        "x^2 + y",
        "sin(x)",
        "1/x",
        "1 +",
    ];
    let rat_funcs = [
        "x^2 + 1",
        "t^2 + 1",
        "(x + 1)/(x - 1)",
        "0/(x^2 + 1)",
        "1/(x^2 + 1)",
        "sin(x)",
        "x/0",
    ];
    let indices = ["0", "1", "2", "5", "-1", "1/2", "x", "5000", "1+"];
    let degrees = ["1", "2", "3", "4", "0", "-2", "1/2", "i", "5000", "1+"];

    let input = match op {
        "complex-roots" | "complex-root" => rng.pick(&polys),
        "complex-at" => rng.pick(&rat_funcs),
        _ => rng.pick(&exprs),
    };
    let mut req = Request::new(op, var, input);
    match op {
        "complex-root" => {
            if rng.below(18) != 0 {
                req = req.with_operand("index", rng.pick(&indices));
            }
        }
        "principal-root" => {
            if rng.below(18) != 0 {
                req = req.with_operand("degree", rng.pick(&degrees));
            }
        }
        "complex-equal" => {
            if rng.below(18) != 0 {
                req = req.with_operand("right", rng.pick(&exprs));
            }
        }
        "complex-at" => {
            if rng.below(18) != 0 {
                req = req.with_operand("point", rng.pick(&exprs));
            }
        }
        _ => {
            if rng.below(20) == 0 {
                req = req.with_operand("unknown_role", "1");
            }
        }
    }

    let limits = match rng.below(10) {
        0 => Limits::new().with_max_work(1 + rng.below(400)),
        1 => Limits::new().with_max_output_bytes(1 + rng.below(48)),
        2 => Limits::new().with_max_nodes(1 + rng.below(28)),
        3 => Limits::new().with_max_storage_bytes(1 + rng.below(256)),
        4 => Limits::new().with_max_exponent(1 + rng.below(4)),
        _ => Limits::new().with_max_work(50_000),
    };
    let cancel_before = rng.below(25) == 0;
    (req, limits, cancel_before)
}

#[test]
fn seeded_1000_random_complex_requests_never_panic() {
    let handle = std::thread::Builder::new()
        .name("complex-random-2mib-stack".to_owned())
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            let nested = nested_frames();
            let max_fallback_bytes = fallback_bound();
            assert_eq!(max_fallback_bytes, 1_097);

            let mut values = 0_u64;
            let mut errors = 0_u64;
            let mut seen_kinds: BTreeMap<String, u64> = BTreeMap::new();

            for index in 0..COMPLEX_RANDOM_CASES {
                let (request, limits, cancel_before) = complex_random_request(index);
                let op_name = request.operation.clone();
                let found = catch_unwind(AssertUnwindSafe(|| -> Result<String, String> {
                    let flag = CancelFlag::new();
                    if cancel_before {
                        flag.cancel();
                    }
                    let mut ctx = Context::new(limits, flag);
                    let outcome = execute(&request, &mut ctx);
                    if ctx.retained() != Storage::ZERO || ctx.open_frames() != 0 {
                        return Err(format!(
                            "leaked retained/frames after execute: frames={}",
                            ctx.open_frames()
                        ));
                    }
                    let tag = match outcome.result() {
                        Ok(Settled::Value(
                            Answer::ComplexAlgebraic(_)
                            | Answer::ComplexRoots(_)
                            | Answer::RealAlgebraic(_)
                            | Answer::Query(_)
                            | Answer::Term(_),
                        )) => "value".to_owned(),
                        Ok(other) => {
                            return Err(format!("unexpected settled outcome {other:?}"));
                        }
                        Err(err) => {
                            if !is_listed_real_alg(err.kind()) {
                                return Err(format!("unlisted error kind {:?}", err.kind()));
                            }
                            let depth = err.frames().len().saturating_sub(1);
                            if depth > nested {
                                return Err(format!("nested frames {depth} > {nested}"));
                            }
                            if op_name == "complex-at" && depth > 0 {
                                return Err(format!(
                                    "complex-at must not attach nested frames, got {:?}",
                                    err.frames()
                                ));
                            }
                            let mut fb_ctx = Context::new(Limits::new(), CancelFlag::new());
                            let fb = serialize(&outcome, &mut fb_ctx).map_err(|e| {
                                format!("fallback serialize failed: {:?}", e.kind())
                            })?;
                            let kind = verify_line_format_safe(&fb)?;
                            if kind != "error" && kind != "error-at" {
                                return Err(format!("expected error fallback line, got {kind}"));
                            }
                            if fb.len() > max_fallback_bytes {
                                return Err(format!(
                                    "fallback line {} bytes > {max_fallback_bytes}",
                                    fb.len()
                                ));
                            }
                            match err.exceeded().map(|e| e.id()) {
                                Some(LimitId::Field(field)) => {
                                    format!("ResourceLimit {}", field.name())
                                }
                                Some(_) => "ResourceLimit parameter".to_owned(),
                                None => format!("{:?}", err.kind()),
                            }
                        }
                    };
                    let ser = serialize(&outcome, &mut ctx);
                    if ctx.retained() != Storage::ZERO || ctx.open_frames() != 0 {
                        return Err(format!(
                            "leaked retained/frames after serialize: frames={}",
                            ctx.open_frames()
                        ));
                    }
                    match &ser {
                        Ok(bytes) => {
                            let _ = verify_line_format_safe(bytes)?;
                        }
                        Err(err)
                            if err.kind() == ErrorKind::ResourceLimit
                                || (cancel_before && err.kind() == ErrorKind::Cancelled) => {}
                        Err(err) => {
                            return Err(format!("unexpected serialize error: {:?}", err.kind()));
                        }
                    }
                    Ok(tag)
                }));
                let tag = match found {
                    Ok(Ok(tag)) => tag,
                    Ok(Err(msg)) => panic!(
                        "complex random request {index} (seed {COMPLEX_RANDOM_SEED:#x}): {msg}"
                    ),
                    Err(_) => panic!(
                        "complex random request {index} (seed {COMPLEX_RANDOM_SEED:#x}) panicked"
                    ),
                };
                if tag == "value" {
                    values += 1;
                } else {
                    errors += 1;
                    *seen_kinds.entry(tag).or_default() += 1;
                }
            }

            assert!(values > 0, "expected positive complex random outcomes");
            assert!(errors > 0, "expected error complex random outcomes");
            for required in [
                "Fault(Syntax)",
                "Fault(Unsupported)",
                "Fault(UnknownSymbol)",
                "Fault(OutsideDomain)",
                "Fault(DivisionByZero)",
                "Fault(NotPolynomial)",
            ] {
                assert!(
                    seen_kinds.get(required).copied().unwrap_or(0) > 0,
                    "missing {required} in {seen_kinds:?}"
                );
            }
            assert!(
                seen_kinds.keys().any(|k| k.starts_with("ResourceLimit ")),
                "missing ResourceLimit in {seen_kinds:?}"
            );
            assert_eq!(values + errors, COMPLEX_RANDOM_CASES);
        })
        .expect("spawn 2 MiB stack thread");

    handle
        .join()
        .expect("complex random 2 MiB stack thread panicked");
}

// ---------------------------------------------------------------------------
// Real sets and univariate rational inequalities: nested-frame coverage in
// the main random generator and 1,000-request seeded suite across all 11 ops

#[test]
fn random_requests_cover_rel_ops_and_contains_nested_frames() {
    let nested = nested_frames();
    let max_fallback_bytes = fallback_bound();
    assert_eq!(max_fallback_bytes, 1_097);

    let mut counts: BTreeMap<&'static str, u64> = BTreeMap::new();
    let mut nested_hits: BTreeMap<&'static str, u64> = BTreeMap::new();

    for index in 0..4_000_u64 {
        let (req, limits) = request(Category::General, index);
        let op: &'static str = match req.operation.as_str() {
            "rel-and" => "rel-and",
            "rel-or" => "rel-or",
            "rel-not" => "rel-not",
            "contains" => "contains",
            _ => continue,
        };
        *counts.entry(op).or_default() += 1;
        let mut ctx = Context::new(limits, CancelFlag::new());
        let outcome = execute(&req, &mut ctx);
        if let Err(err) = outcome.result() {
            let depth = err.frames().len().saturating_sub(1);
            assert!(
                depth <= nested,
                "{op} request {index} exceeded nested bound {nested}: {err:?}"
            );
            let expected_nested = if op == "contains" {
                "membership"
            } else {
                "ineq"
            };
            if err.frames().len() == 2 && err.frames()[1].name() == expected_nested {
                *nested_hits.entry(op).or_default() += 1;
            }
            let fb = serialize(
                &outcome,
                &mut Context::new(Limits::new(), CancelFlag::new()),
            )
            .expect("fallback line for real-set/relation error");
            assert!(fb.len() <= max_fallback_bytes);
        }
    }

    for op in ["rel-and", "rel-or", "rel-not", "contains"] {
        let total = counts.get(op).copied().unwrap_or(0);
        let hits = nested_hits.get(op).copied().unwrap_or(0);
        assert!(
            total >= 100,
            "expected >=100 general random requests for `{op}`, got {total}"
        );
        assert!(
            hits >= 1,
            "expected >=1 nested-frame hit for `{op}` in general random requests, got {hits}"
        );
    }
}

const REAL_SET_RANDOM_SEED: u64 = 0x52_45_41_4c_53_45_54_07;
const REAL_SET_RANDOM_CASES: u64 = 1_000;

fn real_set_random_request(index: u64) -> (Request, Limits, bool) {
    let mut rng = SplitMix64(REAL_SET_RANDOM_SEED.wrapping_add(index));
    let op = rng.pick(&[
        "ineq",
        "interval",
        "set",
        "set-union",
        "set-intersect",
        "set-difference",
        "set-complement",
        "contains",
        "rel-and",
        "rel-or",
        "rel-not",
    ]);
    let set_inputs = [
        "union()",
        "reals()",
        "Icc(-1, 1)",
        "Ico(0, root(x^2 - 2, 1))",
        "Ioc(-1/2, 3/2)",
        "Ioo(1, 2)",
        "Ici(0)",
        "Iic(-1)",
        "Ioi(0)",
        "Iio(0)",
        "union(Iic(-2), Icc(0, 1), Ioi(3))",
        "union(Icc(-1, 1), Ioo(1, 2))",
        "Icc(2, 1)",
        "Ioo(1, 1)",
        "[0, 1)",
        "Icc(x, 1)",
        "",
    ];
    let cond_inputs = [
        "1/x > 0",
        "x^2 - 2 <= 0",
        "x <= 2",
        "t^2 < 1",
        "t >= 1",
        "(x^2 - 1)/(x - 1) > 0",
        "sin(x) > 0",
        "and(x > 0, sin(x) > 0)",
        "1/0 > 0",
        "x < y",
        "x",
        "",
    ];
    let point_inputs = [
        "0",
        "1/2",
        "1",
        "root(x^2 - 2, 1)",
        "rootn(2, 2)",
        "1/0",
        "x",
        "sqrt(-1)",
        "",
    ];
    let vars = ["x", "x", "x", "t", "", "pi", "1x"];

    let mut req = match op {
        "ineq" | "rel-not" => Request::new(op, rng.pick(&vars), rng.pick(&cond_inputs)),
        "rel-and" | "rel-or" => {
            let mut r = Request::new(op, rng.pick(&vars), rng.pick(&cond_inputs));
            if rng.below(10) != 0 {
                r = r.with_operand("right", rng.pick(&cond_inputs));
            }
            r
        }
        "interval" | "set" | "set-complement" => {
            Request::new(op, rng.pick(&vars), rng.pick(&set_inputs))
        }
        "set-union" | "set-intersect" | "set-difference" => {
            let mut r = Request::new(op, rng.pick(&vars), rng.pick(&set_inputs));
            if rng.below(10) != 0 {
                r = r.with_operand("right", rng.pick(&set_inputs));
            }
            r
        }
        "contains" => {
            let mut r = Request::new(op, rng.pick(&vars), rng.pick(&set_inputs));
            if rng.below(10) != 0 {
                r = r.with_operand("point", rng.pick(&point_inputs));
            }
            r
        }
        other => panic!("unexpected real-set random op {other}"),
    }
    .with_input_version(rng.next())
    .with_context_version(rng.below(16))
    .with_settings_version(rng.next());

    if rng.below(20) == 0 {
        req = req.with_operand("unknown_role", "1");
    }

    let limits = match rng.below(10) {
        0 => Limits::new().with_max_work(1 + rng.below(350)),
        1 => Limits::new().with_max_output_bytes(1 + rng.below(64)),
        2 => Limits::new().with_max_nodes(1 + rng.below(32)),
        3 => Limits::new().with_max_storage_bytes(1 + rng.below(256)),
        4 => Limits::new().with_max_depth(1 + rng.below(8)),
        _ => Limits::new().with_max_work(50_000),
    };
    let cancel_before = rng.below(25) == 0;
    (req, limits, cancel_before)
}

#[test]
fn seeded_1000_random_real_set_requests_never_panic() {
    let handle = std::thread::Builder::new()
        .name("real-sets-random-2mib-stack".to_owned())
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            let nested = nested_frames();
            let max_fallback_bytes = fallback_bound();
            assert_eq!(max_fallback_bytes, 1_097);

            let mut values = 0_u64;
            let mut errors = 0_u64;
            let mut nested_hits = 0_u64;
            let mut seen_kinds: BTreeMap<String, u64> = BTreeMap::new();

            for index in 0..REAL_SET_RANDOM_CASES {
                let (request, limits, cancel_before) = real_set_random_request(index);
                let found = catch_unwind(AssertUnwindSafe(|| -> Result<(String, bool), String> {
                    let flag = CancelFlag::new();
                    if cancel_before {
                        flag.cancel();
                    }
                    let mut ctx = Context::new(limits, flag);
                    let outcome = execute(&request, &mut ctx);
                    if ctx.retained() != Storage::ZERO || ctx.open_frames() != 0 {
                        return Err(format!(
                            "leaked retained/frames after execute: frames={}",
                            ctx.open_frames()
                        ));
                    }
                    let (tag, hit_nested) = match outcome.result() {
                        Ok(Settled::Value(
                            Answer::RealSet(_) | Answer::RealRelation(_) | Answer::Query(_),
                        )) => ("value".to_owned(), false),
                        Ok(other) => {
                            return Err(format!("unexpected settled outcome {other:?}"));
                        }
                        Err(err) => {
                            let listed = matches!(
                                err.kind(),
                                ErrorKind::ResourceLimit
                                    | ErrorKind::Cancelled
                                    | ErrorKind::Fault(
                                        FaultKind::Syntax
                                            | FaultKind::UnknownSymbol
                                            | FaultKind::DivisionByZero
                                            | FaultKind::NonIntegerExponent
                                            | FaultKind::NotPolynomial
                                            | FaultKind::Unsupported
                                            | FaultKind::OutsideDomain
                                            | FaultKind::InvalidInterval
                                    )
                            );
                            if !listed {
                                return Err(format!("unlisted error kind {:?}", err.kind()));
                            }
                            let depth = err.frames().len().saturating_sub(1);
                            if depth > nested {
                                return Err(format!("nested frames {depth} > {nested}"));
                            }
                            let mut fb_ctx = Context::new(Limits::new(), CancelFlag::new());
                            let fb = serialize(&outcome, &mut fb_ctx).map_err(|e| {
                                format!("fallback serialize failed: {:?}", e.kind())
                            })?;
                            let kind = verify_line_format_safe(&fb)?;
                            if kind != "error" && kind != "error-at" {
                                return Err(format!("expected error fallback line, got {kind}"));
                            }
                            if fb.len() > max_fallback_bytes {
                                return Err(format!(
                                    "fallback line {} bytes > {max_fallback_bytes}",
                                    fb.len()
                                ));
                            }
                            let tag = match err.exceeded().map(|e| e.id()) {
                                Some(LimitId::Field(field)) => {
                                    format!("ResourceLimit {}", field.name())
                                }
                                Some(_) => "ResourceLimit parameter".to_owned(),
                                None => format!("{:?}", err.kind()),
                            };
                            (tag, depth == 1)
                        }
                    };
                    let ser = serialize(&outcome, &mut ctx);
                    if ctx.retained() != Storage::ZERO || ctx.open_frames() != 0 {
                        return Err(format!(
                            "leaked retained/frames after serialize: frames={}",
                            ctx.open_frames()
                        ));
                    }
                    match &ser {
                        Ok(bytes) => {
                            let _ = verify_line_format_safe(bytes)?;
                        }
                        Err(err)
                            if err.kind() == ErrorKind::ResourceLimit
                                || (cancel_before && err.kind() == ErrorKind::Cancelled) => {}
                        Err(err) => {
                            return Err(format!("unexpected serialize error: {:?}", err.kind()));
                        }
                    }
                    Ok((tag, hit_nested))
                }));
                let (tag, hit_nested) = match found {
                    Ok(Ok(pair)) => pair,
                    Ok(Err(msg)) => panic!(
                        "real-set random request {index} (seed {REAL_SET_RANDOM_SEED:#x}): {msg}"
                    ),
                    Err(_) => panic!(
                        "real-set random request {index} (seed {REAL_SET_RANDOM_SEED:#x}) panicked"
                    ),
                };
                if tag == "value" {
                    values += 1;
                } else {
                    errors += 1;
                    if hit_nested {
                        nested_hits += 1;
                    }
                    *seen_kinds.entry(tag).or_default() += 1;
                }
            }

            assert!(values > 0, "expected positive real-set random outcomes");
            assert!(errors > 0, "expected error real-set random outcomes");
            assert!(
                nested_hits > 0,
                "expected nested-frame hits in real-set random suite"
            );
            for required in [
                "Fault(Syntax)",
                "Fault(Unsupported)",
                "Fault(InvalidInterval)",
                "Fault(DivisionByZero)",
                "Fault(UnknownSymbol)",
            ] {
                assert!(
                    seen_kinds.get(required).copied().unwrap_or(0) > 0,
                    "missing {required} in {seen_kinds:?}"
                );
            }
            assert!(
                seen_kinds.keys().any(|k| k.starts_with("ResourceLimit ")),
                "missing ResourceLimit in {seen_kinds:?}"
            );
            assert_eq!(values + errors, REAL_SET_RANDOM_CASES);
        })
        .expect("spawn 2 MiB stack thread");

    handle
        .join()
        .expect("real-sets random 2 MiB stack thread panicked");
}

const NUMBER_FIELD_RANDOM_SEED: u64 = 0x5EED_0000_0000_0213;
const NUMBER_FIELD_RANDOM_CASES: u64 = 1_000;

fn generate_number_field_request(rng: &mut SplitMix64) -> Request {
    let op = rng.pick(&["number-field", "field-element", "field-value"]);
    let vars = ["x", "t", "y", "", "pi"];
    let polys = [
        "x - 3/2", "x^2 + 1", "x^2 - 2", "x^3 - 2", "t^2 + 1", "x^2 - 1", "5", "x + y", "sin(x)",
        "",
    ];
    let embeddings = [
        "i",
        "-i",
        "root(x^2 - 2, 1)",
        "root(x^3 - 2, 0)",
        "croot(x^3 - 2, 0)",
        "3/2",
        "1",
        "x",
        "1/0",
        "",
    ];
    let fields = [
        "field(x^2 + 1, 0)",
        "field(x^2 + 1, 1)",
        "field(x^2 - 2, 1)",
        "field(x^3 - 2, 2)",
        "field(t^2 + 1, 1)",
        "field(x^2 - 1, 0)",
        "field(x^2 + 1, 3)",
        "field(sin(x), 0)",
        "field(x^2 + 1)",
        "",
    ];
    let elems = [
        "0",
        "-3/2",
        "a",
        "1 + 2*a",
        "a^2",
        "a^(-1)",
        "(a^2 + a + 1)^(-1)",
        "1/(a^2 + 1)",
        "x + a",
        "pi",
        "1/0",
        "",
    ];
    let mut req = match op {
        "number-field" => {
            let mut r = Request::new(op, rng.pick(&vars), rng.pick(&polys));
            if rng.below(10) != 0 {
                r = r.with_operand("embedding", rng.pick(&embeddings));
            }
            r
        }
        "field-element" | "field-value" => {
            let mut r = Request::new(op, rng.pick(&vars), rng.pick(&elems));
            if rng.below(10) != 0 {
                r = r.with_operand("field", rng.pick(&fields));
            }
            r
        }
        other => panic!("unexpected number-field op {other}"),
    };
    if rng.below(25) == 0 {
        req = req.with_operand("bogus", "1");
    }
    req.with_input_version(rng.below(1_000))
        .with_context_version(rng.below(10))
        .with_settings_version(rng.below(5))
}

#[test]
fn random_requests_cover_field_value_nested_frames_and_1000_seeded_number_field_requests() {
    let nested = nested_frames();
    let max_fallback_bytes = 975_usize;

    // 1. Verify the main 4,000-request general generator covers `field-value`
    // and exercises its nested `complex-embedding` frame within `<= d`.
    let mut general_fv_total = 0_u64;
    let mut general_fv_nested = 0_u64;
    for index in 0..4_000_u64 {
        let (req, limits) = request(Category::General, index);
        if req.operation != "field-value" {
            continue;
        }
        general_fv_total += 1;
        let mut ctx = Context::new(limits, CancelFlag::new());
        let outcome = execute(&req, &mut ctx);
        assert_eq!(ctx.retained(), Storage::ZERO);
        if let Err(err) = outcome.result() {
            let depth = err.frames().len().saturating_sub(1);
            assert!(
                depth <= nested,
                "field-value general request {index} exceeded nested bound {nested}: {err:?}"
            );
            if err.frames().len() == 2
                && err.frames()[1].name() == "complex-embedding"
                && err.frames()[1].operand_index() == 1
            {
                general_fv_nested += 1;
            }
            let fb = serialize(
                &outcome,
                &mut Context::new(Limits::new(), CancelFlag::new()),
            )
            .expect("fallback line for field-value error");
            assert!(fb.len() <= max_fallback_bytes);
        }
    }
    assert!(
        general_fv_total >= 100,
        "expected >=100 general random requests for `field-value`, got {general_fv_total}"
    );
    assert!(
        general_fv_nested >= 1,
        "expected >=1 nested `complex-embedding#1` hit in general random requests, got {general_fv_nested}"
    );

    // 2. 1,000 fixed-seed number-field requests on a 2 MiB thread stack across
    // `number-field`, `field-element`, and `field-value`.
    let handle = std::thread::Builder::new()
        .name("number-fields-random-2mib".to_owned())
        .stack_size(2 * 1024 * 1024)
        .spawn(move || {
            let mut rng = SplitMix64(NUMBER_FIELD_RANDOM_SEED);
            let mut values = 0_u64;
            let mut errors = 0_u64;
            let mut nested_hits = 0_u64;
            let mut seen_kinds: BTreeMap<String, u64> = BTreeMap::new();

            for index in 0..NUMBER_FIELD_RANDOM_CASES {
                let req = generate_number_field_request(&mut rng);
                let limits = match rng.below(5) {
                    0 => Limits::new().with_max_work(500 + rng.below(4_500)),
                    1 => Limits::new().with_max_nodes(20 + rng.below(300)),
                    2 => Limits::new().with_max_storage_bytes(256 + rng.below(4_096)),
                    3 => Limits::new().with_max_output_bytes(32 + rng.below(256)),
                    _ => Limits::new().with_max_work(500_000),
                };
                let cancel_before = rng.below(30) == 0;
                let flag = CancelFlag::new();
                if cancel_before {
                    flag.cancel();
                }

                let found = catch_unwind(AssertUnwindSafe(|| {
                    let mut ctx = Context::new(limits, flag);
                    let outcome = execute(&req, &mut ctx);
                    if ctx.retained() != Storage::ZERO || ctx.open_frames() != 0 {
                        return Err(format!(
                            "leaked retained/frames after execute: frames={}",
                            ctx.open_frames()
                        ));
                    }
                    let (tag, hit_nested) = match outcome.result() {
                        Ok(Settled::Value(
                            Answer::NumberField(_)
                            | Answer::FieldElement(_)
                            | Answer::ComplexAlgebraic(_),
                        )) => ("value".to_owned(), false),
                        Ok(other) => {
                            return Err(format!("unexpected settled variant: {other:?}"));
                        }
                        Err(err) => {
                            let depth = err.frames().len().saturating_sub(1);
                            if depth > nested {
                                return Err(format!(
                                    "nested depth {depth} > {nested}: {:?}",
                                    err.frames()
                                ));
                            }
                            let fb = serialize(
                                &outcome,
                                &mut Context::new(Limits::new(), CancelFlag::new()),
                            )
                            .map_err(|e| format!("fallback serialize failed: {e:?}"))?;
                            if fb.len() > max_fallback_bytes {
                                return Err(format!(
                                    "fallback length {} > {max_fallback_bytes}",
                                    fb.len()
                                ));
                            }
                            let tag = match err.exceeded().map(|e| e.id()) {
                                Some(LimitId::Field(field)) => {
                                    format!("ResourceLimit {}", field.name())
                                }
                                Some(_) => "ResourceLimit parameter".to_owned(),
                                None => format!("{:?}", err.kind()),
                            };
                            (tag, depth == 1)
                        }
                    };
                    let ser = serialize(&outcome, &mut ctx);
                    if ctx.retained() != Storage::ZERO || ctx.open_frames() != 0 {
                        return Err(format!(
                            "leaked retained/frames after serialize: frames={}",
                            ctx.open_frames()
                        ));
                    }
                    match &ser {
                        Ok(bytes) => {
                            let _ = verify_line_format_safe(bytes)?;
                        }
                        Err(err)
                            if err.kind() == ErrorKind::ResourceLimit
                                || (cancel_before && err.kind() == ErrorKind::Cancelled) => {}
                        Err(err) => {
                            return Err(format!("unexpected serialize error: {:?}", err.kind()));
                        }
                    }
                    Ok((tag, hit_nested))
                }));
                let (tag, hit_nested) = match found {
                    Ok(Ok(pair)) => pair,
                    Ok(Err(msg)) => panic!(
                        "number-field random request {index} (seed {NUMBER_FIELD_RANDOM_SEED:#x}): {msg}"
                    ),
                    Err(_) => panic!(
                        "number-field random request {index} (seed {NUMBER_FIELD_RANDOM_SEED:#x}) panicked"
                    ),
                };
                if tag == "value" {
                    values += 1;
                } else {
                    errors += 1;
                    if hit_nested {
                        nested_hits += 1;
                    }
                    *seen_kinds.entry(tag).or_default() += 1;
                }
            }

            assert!(values > 0, "expected positive number-field random outcomes");
            assert!(errors > 0, "expected error number-field random outcomes");
            assert!(
                nested_hits > 0,
                "expected nested `complex-embedding` hits in number-field random suite"
            );
            for required in [
                "Fault(Syntax)",
                "Fault(Unsupported)",
                "Fault(OutsideDomain)",
                "Fault(DivisionByZero)",
                "Fault(UnknownSymbol)",
                "Fault(NotPolynomial)",
            ] {
                assert!(
                    seen_kinds.get(required).copied().unwrap_or(0) > 0,
                    "missing {required} in {seen_kinds:?}"
                );
            }
            assert!(
                seen_kinds.keys().any(|k| k.starts_with("ResourceLimit ")),
                "missing ResourceLimit in {seen_kinds:?}"
            );
            assert_eq!(values + errors, NUMBER_FIELD_RANDOM_CASES);
        })
        .expect("spawn 2 MiB stack thread");

    handle
        .join()
        .expect("number-fields random 2 MiB stack thread panicked");
}

const NUMERICAL_RANDOM_SEED: u64 = 0x5EED_0000_0000_0214;
const NUMERICAL_RANDOM_CASES: u64 = 256;

fn generate_numerical_request(rng: &mut SplitMix64) -> Request {
    let op = rng.pick(&["precision", "ball", "round"]);
    let vars = ["", "x", "t", "1x", "pi"];
    let bits_pool = [
        "0", "1", "2", "16", "32", "53", "64", "1000000", "-4", "abc", "",
    ];
    let roundings = [
        "nearest", "down", "up", "zero", "away", "NEAREST", "bogus", "",
    ];
    let rationals = [
        "0", "1", "-1", "1/2", "-3/4", "7/4", "1/3", "2/3", "1/1000", "-1/1000", "10^-3",
        "10000000", "1/0", "x", "sin(1)", "",
    ];
    let guards = ["0", "8", "16", "32", "64", "1000000", "bad"];
    let iters = ["0", "1", "16", "100", "bad"];

    let mut req = match op {
        "precision" => {
            let mut r = Request::new("precision", rng.pick(&vars), rng.pick(&bits_pool));
            if rng.below(10) != 0 {
                r = r.with_operand("rounding", rng.pick(&roundings));
            }
            match rng.below(5) {
                0 => {}
                1 => {
                    r = r
                        .with_operand("abs_tolerance", rng.pick(&rationals))
                        .with_operand("rel_tolerance", rng.pick(&rationals));
                }
                2 => {
                    r = r
                        .with_operand("abs_tolerance", rng.pick(&rationals))
                        .with_operand("rel_tolerance", rng.pick(&rationals))
                        .with_operand("initial_guard_bits", rng.pick(&guards))
                        .with_operand("max_guard_bits", rng.pick(&guards));
                }
                3 => {
                    r = r
                        .with_operand("abs_tolerance", rng.pick(&rationals))
                        .with_operand("rel_tolerance", rng.pick(&rationals))
                        .with_operand("initial_guard_bits", rng.pick(&guards))
                        .with_operand("max_guard_bits", rng.pick(&guards))
                        .with_operand("max_iterations", rng.pick(&iters));
                }
                _ => {
                    // Partial/invalid arity (arity 3 or 5).
                    r = r.with_operand("abs_tolerance", rng.pick(&rationals));
                }
            }
            r
        }
        "ball" => {
            let mut r = Request::new("ball", rng.pick(&vars), rng.pick(&bits_pool));
            if rng.below(12) != 0 {
                r = r
                    .with_operand("real_lower", rng.pick(&rationals))
                    .with_operand("real_upper", rng.pick(&rationals));
            }
            match rng.below(3) {
                0 => {}
                1 => {
                    r = r
                        .with_operand("imag_lower", rng.pick(&rationals))
                        .with_operand("imag_upper", rng.pick(&rationals));
                }
                _ => {
                    if rng.below(3) == 0 {
                        // Missing imag_upper -> Syntax.
                        r = r.with_operand("imag_lower", rng.pick(&rationals));
                    }
                }
            }
            r
        }
        "round" => {
            let input = if rng.below(10) == 0 {
                let d = 2 + rng.below(20) as usize;
                format!("{}7/4{}", "(".repeat(d), ")".repeat(d))
            } else {
                rng.pick(&rationals).to_owned()
            };
            let mut r = Request::new("round", rng.pick(&vars), &input);
            if rng.below(12) != 0 {
                r = r.with_operand("bits", rng.pick(&bits_pool));
            }
            if rng.below(12) != 0 {
                r = r.with_operand("rounding", rng.pick(&roundings));
            }
            r
        }
        other => panic!("unexpected numerical op {other}"),
    };

    if rng.below(16) == 0 {
        req = req.with_operand("bogus", "1");
    }
    req.with_input_version(rng.below(1_000))
        .with_context_version(rng.below(10))
        .with_settings_version(rng.below(5))
}

#[test]
fn random_requests_cover_256_seeded_numerical_command_requests() {
    let nested = nested_frames();
    let max_fallback_bytes = 1_097_usize;

    let handle = std::thread::Builder::new()
        .name("numerical-commands-random-2mib".to_owned())
        .stack_size(2 * 1024 * 1024)
        .spawn(move || {
            let mut rng = SplitMix64(NUMERICAL_RANDOM_SEED);
            let mut values = 0_u64;
            let mut errors = 0_u64;
            let mut seen_values: BTreeMap<&'static str, u64> = BTreeMap::new();
            let mut seen_errors: BTreeMap<String, u64> = BTreeMap::new();

            for index in 0..NUMERICAL_RANDOM_CASES {
                let req = generate_numerical_request(&mut rng);
                let limits = match rng.below(8) {
                    0 => Limits::new().with_max_work(1 + rng.below(64)),
                    1 => Limits::new().with_max_nodes(4 + rng.below(32)),
                    2 => Limits::new().with_max_storage_bytes(32 + rng.below(512)),
                    3 => Limits::new().with_max_output_bytes(16 + rng.below(128)),
                    4 => Limits::new().with_max_depth(2 + rng.below(12)),
                    5 => Limits::new().with_max_input_bytes(4 + rng.below(32)),
                    _ => Limits::new().with_max_work(1_000_000),
                };
                let cancel_before = rng.below(24) == 0;
                let flag = CancelFlag::new();
                if cancel_before {
                    flag.cancel();
                }

                let found = catch_unwind(AssertUnwindSafe(|| {
                    let mut ctx = Context::new(limits, flag);
                    let outcome = execute(&req, &mut ctx);
                    if ctx.retained() != Storage::ZERO || ctx.open_frames() != 0 {
                        return Err(format!(
                            "leaked retained/frames after execute: frames={}",
                            ctx.open_frames()
                        ));
                    }
                    let result_tag = match outcome.result() {
                        Ok(Settled::Value(Answer::Precision(_))) => Ok("precision"),
                        Ok(Settled::Value(Answer::RealBall(_))) => Ok("real-ball"),
                        Ok(Settled::Value(Answer::ComplexBall(_))) => Ok("complex-ball"),
                        Ok(Settled::Value(Answer::RoundedReal(_))) => Ok("rounded-real"),
                        Ok(other) => {
                            return Err(format!("unexpected settled variant: {other:?}"));
                        }
                        Err(err) => {
                            let depth = err.frames().len().saturating_sub(1);
                            if depth > nested {
                                return Err(format!(
                                    "nested depth {depth} > {nested}: {:?}",
                                    err.frames()
                                ));
                            }
                            let fb = serialize(
                                &outcome,
                                &mut Context::new(Limits::new(), CancelFlag::new()),
                            )
                            .map_err(|e| format!("fallback serialize failed: {e:?}"))?;
                            if fb.len() > max_fallback_bytes {
                                return Err(format!(
                                    "fallback length {} > {max_fallback_bytes}",
                                    fb.len()
                                ));
                            }
                            if !fb.is_ascii() {
                                return Err("non-ASCII fallback line".to_owned());
                            }
                            let tag = match err.exceeded().map(|e| e.id()) {
                                Some(LimitId::Field(field)) => {
                                    format!("ResourceLimit {}", field.name())
                                }
                                Some(_) => "ResourceLimit parameter".to_owned(),
                                None => format!("{:?}", err.kind()),
                            };
                            Err(tag)
                        }
                    };
                    let ser = serialize(&outcome, &mut ctx);
                    if ctx.retained() != Storage::ZERO || ctx.open_frames() != 0 {
                        return Err(format!(
                            "leaked retained/frames after serialize: frames={}",
                            ctx.open_frames()
                        ));
                    }
                    match &ser {
                        Ok(bytes) => {
                            if !bytes.is_ascii() {
                                return Err("non-ASCII serialized line".to_owned());
                            }
                            let _ = verify_line_format_safe(bytes)?;
                        }
                        Err(err)
                            if err.kind() == ErrorKind::ResourceLimit
                                || (cancel_before && err.kind() == ErrorKind::Cancelled) => {}
                        Err(err) => {
                            return Err(format!("unexpected serialize error: {:?}", err.kind()));
                        }
                    }
                    Ok(result_tag)
                }));

                match found {
                    Ok(Ok(Ok(kind))) => {
                        values += 1;
                        *seen_values.entry(kind).or_default() += 1;
                    }
                    Ok(Ok(Err(err_tag))) => {
                        errors += 1;
                        *seen_errors.entry(err_tag).or_default() += 1;
                    }
                    Ok(Err(msg)) => panic!(
                        "numerical random request {index} (seed {NUMERICAL_RANDOM_SEED:#x}): {msg}"
                    ),
                    Err(_) => panic!(
                        "numerical random request {index} (seed {NUMERICAL_RANDOM_SEED:#x}) panicked"
                    ),
                }
            }

            assert_eq!(values + errors, NUMERICAL_RANDOM_CASES);
            assert!(values > 0, "expected positive numerical random outcomes");
            assert!(errors > 0, "expected error numerical random outcomes");
            for required_val in ["precision", "real-ball", "complex-ball", "rounded-real"] {
                assert!(
                    seen_values.get(required_val).copied().unwrap_or(0) > 0,
                    "missing value kind {required_val} in {seen_values:?}"
                );
            }
            for required_err in [
                "Fault(Syntax)",
                "Fault(Unsupported)",
                "Fault(InvalidInterval)",
                "Fault(OutsideDomain)",
                "Fault(DivisionByZero)",
                "Cancelled",
            ] {
                assert!(
                    seen_errors.get(required_err).copied().unwrap_or(0) > 0,
                    "missing {required_err} in {seen_errors:?}"
                );
            }
            assert!(
                seen_errors.keys().any(|k| k.starts_with("ResourceLimit ")),
                "missing ResourceLimit in {seen_errors:?}"
            );
        })
        .expect("spawn 2 MiB stack thread");

    handle
        .join()
        .expect("numerical commands random 2 MiB stack thread panicked");
}

const APPROX_RANDOM_SEED: u64 = 0x5EED_0000_0000_0215;
const APPROX_RANDOM_CASES: u64 = 256;

fn generate_approx_request(rng: &mut SplitMix64) -> Request {
    let vars = ["", "x", "t", "1x", "pi"];
    let precisions = [
        "16",
        "24",
        "32",
        "40",
        "0",
        "bits: 24; rounding: nearest; abs: 1/100000; rel: 1/100000; guards: 0..16; iterations: 100",
        "bits: 32; rounding: nearest; abs: 1/1000000; rel: 0; guards: 8..8; iterations: 1",
        "bad",
        "",
    ];
    let scopes = [
        "-",
        "x: real",
        "x: positive",
        "x: negative",
        "x: integer",
        "bad",
    ];
    let exprs = [
        "3/2",
        "pi",
        "sqrt(2)",
        "sqrt(-4)",
        "pi*i",
        "sin(x) + cos(x)",
        "exp(x)",
        "log(x)",
        "tan(x)",
        "asin(x)",
        "acos(x)",
        "atan(x)",
        "rootn(x, 3)",
        "abs(x)",
        "1/(x - 3/2)",
        "0*x",
        "1/0",
        "x + y",
        "x^(1/2)",
        "(",
        "",
    ];
    let bindings = [
        "x = 1/2",
        "x = -1",
        "x = 2",
        "x = -8",
        "x = [1, 2]",
        "x = [2, 1]",
        "x = ([1/2, 1/2], [3/2, 3/2])",
        "x = ([0, 1], [3, 1])",
        "y = 3/4",
        "pi = 3",
        "x = [1]",
        "bad",
    ];

    let input = if rng.below(12) == 0 {
        let d = 2 + rng.below(18) as usize;
        format!("{}1/3{}", "(".repeat(d), ")".repeat(d))
    } else {
        rng.pick(&exprs).to_owned()
    };
    let mut req = Request::new("approx", rng.pick(&vars), &input);
    if rng.below(14) != 0 {
        req = req.with_operand("precision", rng.pick(&precisions));
    }
    if rng.below(14) != 0 {
        req = req.with_operand("scope", rng.pick(&scopes));
    }
    match rng.below(4) {
        0 => {}
        1 | 2 => {
            req = req.with_operand("binding", rng.pick(&bindings));
        }
        _ => {
            req = req
                .with_operand("binding", rng.pick(&bindings))
                .with_operand("binding", rng.pick(&bindings));
        }
    }
    if rng.below(16) == 0 {
        req = req.with_operand("bogus", "1");
    }
    req.with_input_version(rng.below(1_000))
        .with_context_version(rng.below(10))
        .with_settings_version(rng.below(5))
}

#[test]
fn random_requests_cover_256_seeded_approx_requests() {
    let nested = nested_frames();
    let max_fallback_bytes = 1_097_usize;

    let handle = std::thread::Builder::new()
        .name("approx-random-2mib".to_owned())
        .stack_size(2 * 1024 * 1024)
        .spawn(move || {
            let mut rng = SplitMix64(APPROX_RANDOM_SEED);
            let mut values = 0_u64;
            let mut states = 0_u64;
            let mut errors = 0_u64;
            let mut seen_values: BTreeMap<&'static str, u64> = BTreeMap::new();
            let mut seen_states: BTreeMap<String, u64> = BTreeMap::new();
            let mut seen_errors: BTreeMap<String, u64> = BTreeMap::new();

            for index in 0..APPROX_RANDOM_CASES {
                let req = generate_approx_request(&mut rng);
                let limits = match rng.below(8) {
                    0 => Limits::new().with_max_work(1 + rng.below(128)),
                    1 => Limits::new().with_max_nodes(4 + rng.below(32)),
                    2 => Limits::new().with_max_storage_bytes(32 + rng.below(512)),
                    3 => Limits::new().with_max_output_bytes(16 + rng.below(128)),
                    4 => Limits::new().with_max_depth(2 + rng.below(12)),
                    5 => Limits::new().with_max_input_bytes(4 + rng.below(32)),
                    _ => Limits::new().with_max_work(5_000_000),
                };
                let cancel_before = rng.below(24) == 0;
                let flag = CancelFlag::new();
                if cancel_before {
                    flag.cancel();
                }

                let found = catch_unwind(AssertUnwindSafe(|| {
                    let mut ctx = Context::new(limits, flag);
                    let outcome = execute(&req, &mut ctx);
                    if ctx.retained() != Storage::ZERO || ctx.open_frames() != 0 {
                        return Err(format!(
                            "leaked retained/frames after execute: frames={}",
                            ctx.open_frames()
                        ));
                    }
                    let outcome_class = match outcome.result() {
                        Ok(Settled::Value(Answer::RealBall(_))) => Ok(Ok("real-ball")),
                        Ok(Settled::Value(Answer::ComplexBall(_))) => Ok(Ok("complex-ball")),
                        Ok(Settled::State(state)) => Ok(Err(format!("{state:?}"))),
                        Ok(other) => {
                            return Err(format!("unexpected settled variant: {other:?}"));
                        }
                        Err(err) => {
                            let depth = err.frames().len().saturating_sub(1);
                            if depth > nested {
                                return Err(format!(
                                    "nested depth {depth} > {nested}: {:?}",
                                    err.frames()
                                ));
                            }
                            let fb = serialize(
                                &outcome,
                                &mut Context::new(Limits::new(), CancelFlag::new()),
                            )
                            .map_err(|e| format!("fallback serialize failed: {e:?}"))?;
                            if fb.len() > max_fallback_bytes {
                                return Err(format!(
                                    "fallback length {} > {max_fallback_bytes}",
                                    fb.len()
                                ));
                            }
                            if !fb.is_ascii() {
                                return Err("non-ASCII fallback line".to_owned());
                            }
                            let tag = match err.exceeded().map(|e| e.id()) {
                                Some(LimitId::Field(field)) => {
                                    format!("ResourceLimit {}", field.name())
                                }
                                Some(_) => "ResourceLimit parameter".to_owned(),
                                None => format!("{:?}", err.kind()),
                            };
                            Err(tag)
                        }
                    };
                    let ser = serialize(&outcome, &mut ctx);
                    if ctx.retained() != Storage::ZERO || ctx.open_frames() != 0 {
                        return Err(format!(
                            "leaked retained/frames after serialize: frames={}",
                            ctx.open_frames()
                        ));
                    }
                    match &ser {
                        Ok(bytes) => {
                            if !bytes.is_ascii() {
                                return Err("non-ASCII serialized line".to_owned());
                            }
                            let _ = verify_line_format_safe(bytes)?;
                        }
                        Err(err)
                            if err.kind() == ErrorKind::ResourceLimit
                                || (cancel_before && err.kind() == ErrorKind::Cancelled) => {}
                        Err(err) => {
                            return Err(format!("unexpected serialize error: {:?}", err.kind()));
                        }
                    }
                    Ok(outcome_class)
                }));

                match found {
                    Ok(Ok(Ok(Ok(kind)))) => {
                        values += 1;
                        *seen_values.entry(kind).or_default() += 1;
                    }
                    Ok(Ok(Ok(Err(state)))) => {
                        states += 1;
                        *seen_states.entry(state).or_default() += 1;
                    }
                    Ok(Ok(Err(err_tag))) => {
                        errors += 1;
                        *seen_errors.entry(err_tag).or_default() += 1;
                    }
                    Ok(Err(msg)) => panic!(
                        "approx random request {index} (seed {APPROX_RANDOM_SEED:#x}): {msg}"
                    ),
                    Err(_) => panic!(
                        "approx random request {index} (seed {APPROX_RANDOM_SEED:#x}) panicked"
                    ),
                }
            }

            assert_eq!(values + states + errors, APPROX_RANDOM_CASES);
            assert!(values > 0, "expected positive approx random outcomes");
            assert!(
                states > 0,
                "expected non-converged state approx random outcomes"
            );
            assert!(errors > 0, "expected error approx random outcomes");
            for required_val in ["real-ball", "complex-ball"] {
                assert!(
                    seen_values.get(required_val).copied().unwrap_or(0) > 0,
                    "missing value kind {required_val} in {seen_values:?}"
                );
            }
            for required_err in [
                "Fault(Syntax)",
                "Fault(Unsupported)",
                "Fault(InvalidBinding)",
                "Fault(InvalidInterval)",
                "Fault(OutsideDomain)",
                "Cancelled",
            ] {
                assert!(
                    seen_errors.get(required_err).copied().unwrap_or(0) > 0,
                    "missing {required_err} in {seen_errors:?}"
                );
            }
            assert!(
                seen_errors.keys().any(|k| k.starts_with("ResourceLimit ")),
                "missing ResourceLimit in {seen_errors:?}"
            );
        })
        .expect("spawn 2 MiB stack thread");

    handle
        .join()
        .expect("approx random 2 MiB stack thread panicked");
}
