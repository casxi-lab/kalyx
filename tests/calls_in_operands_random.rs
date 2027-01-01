//! 7,000 random operands with calls of user functions from a fixed seed, each against the
//! operand that has, in the place of every call, what the call stands for: a name of the
//! session with the value of its argument or, where a `derivative` or a `substitute`
//! around it binds a symbol in the argument, the argument itself. Both have the same
//! value with the same condition and the same assumptions, the same state or the same kind
//! of error, or the one with the calls is not supported as the contract says. A function
//! with an `if` stands for what it gives with what the session assumes, where `t` is not
//! bound. Case `i` is generated from the seed `SEED + i` alone.

#![allow(
    clippy::unwrap_used,
    clippy::panic,
    clippy::indexing_slicing,
    reason = "the test panics with the seed and the texts of a failing case"
)]

use std::collections::BTreeMap;

use kalyx::command::serialize;
use kalyx::context::CancelFlag;
use kalyx::session::Session;
use kalyx::{Context, ErrorKind, FaultKind, Limits, Outcome, Request, Settled};

/// The seed of the cases.
const SEED: u64 = 0x0F06_0001_0003_0297;

const CASES: u64 = 7_000;

/// What the session of each case defines.
const DEFINITIONS: [&str; 4] = [
    "fn id(s) := { s }",
    "fn same(s) = s",
    "fn two(s) = 2",
    "fn one_if(s) := { if s > 0 then { 1 } else { 2 } }",
];

/// What every session binds: a function value with a condition, a term with a symbol, and
/// the numbers 0 and 1.
const VALUES: [(&str, &str, &str); 4] = [
    ("k", "fexpr", "0*log(x)"),
    ("q", "literal", "x + 1"),
    ("zero", "literal", "0"),
    ("one", "literal", "1"),
];

/// SplitMix64, a fixed-seed generator written here; the tests use no external
/// generator.
struct Random(u64);

impl Random {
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

/// A text with calls, and the same one with what the calls stand for.
#[derive(Clone)]
struct Pair {
    called: String,
    written: String,
}

impl Pair {
    fn both(text: impl Into<String>) -> Self {
        let text = text.into();
        Self {
            called: text.clone(),
            written: text,
        }
    }

    /// What `text` makes of the texts of `parts`, in both.
    fn of(parts: &[Self], text: impl Fn(&[&str]) -> String) -> Self {
        let called: Vec<_> = parts.iter().map(|part| part.called.as_str()).collect();
        let written: Vec<_> = parts.iter().map(|part| part.written.as_str()).collect();
        Self {
            called: text(&called),
            written: text(&written),
        }
    }
}

struct Generator {
    random: Random,
    /// The symbols that the calls around the place bind.
    bound: Vec<&'static str>,
    /// Whether `t` is positive where nothing binds it, by its value or a fact.
    is_positive: bool,
    /// The names for the values of calls, each with the text of its value.
    values: Vec<(String, String)>,
    calls: u64,
}

const VARIABLES: [&str; 3] = ["x", "y", "t"];

impl Generator {
    /// A polynomial, which every rule keeps as it is, and whether it has a bound symbol.
    fn polynomial(&mut self) -> (String, bool) {
        let first = self.random.pick(&VARIABLES);
        let second = self.random.pick(&["1", "2", "x", "y", "t", "1/2"]);
        let text = match self.random.below(5) {
            0 => String::from(first),
            1 => format!("{first}^2"),
            2 => format!("{first}*{second}"),
            3 => format!("{first} + {second}"),
            _ => format!("{first}^2 - {second}"),
        };
        let has_bound = self.bound.iter().any(|name| text.contains(name));
        (text, has_bound)
    }

    /// A call, in the place of which the other text has what it stands for.
    fn call(&mut self) -> Pair {
        self.calls += 1;
        if self.random.below(8) == 0 {
            // Nothing is known about a bound `t`, as about `z`, whatever the session
            // assumes, and then the call ends in a state.
            let is_known = self.is_positive && !self.bound.contains(&"t");
            return Pair {
                called: String::from("one_if(t)"),
                written: String::from(if is_known { "1" } else { "one_if(z)" }),
            };
        }
        let function = self.random.pick(&["id", "same"]);
        let (argument, has_bound) = self.polynomial();
        if self.random.below(5) == 0 {
            return Pair {
                called: format!("two({argument})"),
                written: String::from("2"),
            };
        }
        if has_bound {
            return Pair {
                called: format!("{function}({argument})"),
                written: format!("({argument})"),
            };
        }
        // What the argument loses of its domain, a value of the session loses too.
        let argument = match self.random.below(6) {
            0 if !self.bound.contains(&"x") => format!("{argument} + 0*log(x)"),
            1 if !self.bound.contains(&"y") => format!("log(y) + {argument}"),
            2 if !self.bound.contains(&"x") => String::from("q"),
            _ => argument,
        };
        let name = format!("w{}", self.values.len());
        self.values.push((name.clone(), argument.clone()));
        Pair {
            called: format!("{function}({argument})"),
            written: name,
        }
    }

    fn leaf(&mut self) -> Pair {
        Pair::both(self.random.pick(&[
            "x",
            "x",
            "y",
            "t",
            "0",
            "1",
            "2",
            "3",
            "q",
            "k",
            "0*log(x)",
            "0*log(x)",
            "0*log(y)",
            "log(y)",
            "1/x",
            "(1 + 0*log(x))",
            "abs(t)",
        ]))
    }

    /// Runs `make` where the calls around bind `names` as well.
    fn under<T>(&mut self, names: &[&'static str], make: impl FnOnce(&mut Self) -> T) -> T {
        let outer = self.bound.len();
        self.bound.extend(names);
        let made = make(self);
        self.bound.truncate(outer);
        made
    }

    fn expression(&mut self, depth: u32) -> Pair {
        if self.random.below(4) == 0 {
            return self.call();
        }
        if depth == 0 {
            return self.leaf();
        }
        match self.random.below(16) {
            0 => self.leaf(),
            1 | 2 => {
                let parts = [self.expression(depth - 1), self.expression(depth - 1)];
                Pair::of(&parts, |parts| format!("({} + {})", parts[0], parts[1]))
            }
            3 => {
                let parts = [self.expression(depth - 1), self.expression(depth - 1)];
                Pair::of(&parts, |parts| format!("{}*{}", parts[0], parts[1]))
            }
            4 => {
                let parts = [self.expression(depth - 1)];
                let power = self.random.pick(&["2", "(-1)", "3", "one"]);
                Pair::of(&parts, |parts| format!("({})^{power}", parts[0]))
            }
            5 => {
                let parts = [self.expression(depth - 1)];
                let function = self.random.pick(&["sin", "log", "exp", "abs"]);
                Pair::of(&parts, |parts| format!("{function}({})", parts[0]))
            }
            6..=10 => {
                let condition = self.condition(depth - 1);
                let first = self.branch(depth - 1);
                let second = self.branch(depth - 1);
                Pair::of(&[condition, first, second], |parts| {
                    format!("piecewise({}, {}, {})", parts[0], parts[1], parts[2])
                })
            }
            11..=13 => {
                let variable = self.random.pick(&VARIABLES);
                let (order, is_zero) = self.order();
                let binds = if is_zero { &[][..] } else { &[variable][..] };
                let first = self.under(binds, |this| this.expression(depth - 1));
                Pair::of(&[first, order], |parts| {
                    format!("derivative({}, {variable}, {})", parts[0], parts[1])
                })
            }
            _ => {
                let variable = self.random.pick(&VARIABLES);
                let target = self.under(&[variable], |this| this.expression(depth - 1));
                let value = self.expression(depth - 1);
                Pair::of(&[target, value], |parts| {
                    format!("substitute({}, {variable} = {})", parts[0], parts[1])
                })
            }
        }
    }

    /// The order of a `derivative`, and whether it is 0.
    fn order(&mut self) -> (Pair, bool) {
        let (called, written, is_zero) = self.random.pick(&[
            ("1", "1", false),
            ("2", "2", false),
            ("one", "one", false),
            ("same(1)", "1", false),
            ("id(one)", "one", false),
            ("id(1) + 0*log(y)", "1 + 0*log(y)", false),
            ("1 + k", "1 + k", false),
            ("0", "0", true),
            ("zero", "zero", true),
            ("same(0)", "0", true),
            ("id(zero) + 0*log(y)", "zero + 0*log(y)", true),
            ("two(0) - 2", "2 - 2", true),
        ]);
        self.calls += u64::from(called != written);
        let (called, written) = (String::from(called), String::from(written));
        (Pair { called, written }, is_zero)
    }

    fn branch(&mut self, depth: u32) -> Pair {
        if self.random.below(6) == 0 {
            return Pair::both("undefined");
        }
        self.expression(depth)
    }

    fn condition(&mut self, depth: u32) -> Pair {
        match self.random.below(12) {
            0 => Pair::both(self.random.pick(&["true", "false"])),
            1 | 2 => Pair::both(self.random.pick(&["y > 0", "x != 0", "k == 0", "1 > 2"])),
            3 | 4 => {
                let parts = [self.expression(depth)];
                Pair::of(&parts, |parts| format!("defined({})", parts[0]))
            }
            5 if depth > 0 => {
                let parts = [self.condition(depth - 1), self.condition(depth - 1)];
                let head = self.random.pick(&["and", "or"]);
                Pair::of(&parts, |parts| {
                    format!("{head}({}, {})", parts[0], parts[1])
                })
            }
            6 if depth > 0 => {
                let parts = [self.condition(depth - 1)];
                Pair::of(&parts, |parts| format!("not({})", parts[0]))
            }
            _ => {
                let parts = [self.expression(depth)];
                let relation = self.random.pick(&["> 0", "== 2", "!= 0", "<= 1", "< y"]);
                Pair::of(&parts, |parts| format!("{} {relation}", parts[0]))
            }
        }
    }
}

// ---------------------------------------------------------------------------
// The requests

type Roles = &'static [(&'static str, &'static str)];

/// The operations, each with what else its request has.
const OPERATIONS: [(&str, &[Roles]); 8] = [
    ("simplify", &[&[]]),
    ("fexpr", &[&[], &[("scope", "x: real")]]),
    (
        "approx",
        &[
            &[
                ("precision", "20"),
                ("scope", "-"),
                ("binding", "x = 0"),
                ("binding", "y = -1"),
                ("binding", "t = 2"),
            ],
            &[
                ("precision", "20"),
                ("scope", "-"),
                ("binding", "x = [1, 2]"),
                ("binding", "y = 2"),
                ("binding", "t = 1"),
            ],
        ],
    ),
    (
        "f-subs",
        &[&[("binding", "x = 0")], &[("binding", "y = x")]],
    ),
    (
        "f-ask",
        &[
            &[("property", "real"), ("scope", "-")],
            &[("property", "nonzero"), ("scope", "y: positive")],
        ],
    ),
    ("f-diff", &[&[], &[("order", "2")]]),
    (
        "f-series",
        &[
            &[("center", "0"), ("order", "3")],
            &[("center", "1"), ("order", "2")],
        ],
    ),
    ("f-refine", &[&[("scope", "y: positive")]]),
];

fn context() -> Context {
    Context::new(Limits::new().with_max_work(5_000_000), CancelFlag::new())
}

fn run(session: &mut Session, operation: &str, input: &str, roles: Roles) -> Outcome {
    let request = Request::new(operation, "x", input).with_context_version(session.version());
    let request = roles.iter().fold(request, |request, (role, text)| {
        request.with_operand(role, text)
    });
    session.execute(&request, &mut context())
}

/// The fields of the line of `outcome` after the versions, or the kind and the place of its
/// error.
fn shown(outcome: &Outcome) -> String {
    match outcome.result() {
        Ok(_) => {
            let line = serialize(outcome, &mut context()).unwrap();
            let line = String::from_utf8(line).unwrap();
            line.trim_end().splitn(5, '\t').last().unwrap().to_owned()
        }
        Err(error) => {
            let frames = error.frames().iter();
            let frames: Vec<_> = frames
                .map(|frame| (frame.name(), frame.operand_index()))
                .collect();
            format!("{:?} {frames:?}", error.kind())
        }
    }
}

/// Binds `name` to the value of `operation`, and tells whether it has one.
fn bind(session: &mut Session, name: &str, operation: &str, input: &str) -> bool {
    let request = Request::new(operation, "x", input).with_context_version(session.version());
    let outcome = session.define(name, &request, &mut context());
    matches!(outcome.result(), Ok(Settled::Value(_)))
}

#[test]
fn an_operand_with_calls_is_that_with_their_values() {
    // By the operation: the values, the states and the errors that are the same, and the
    // operands that are not supported with the calls.
    let mut counts: BTreeMap<&str, [u64; 4]> = BTreeMap::new();
    let (mut skipped, mut limited, mut calls) = (0, 0, 0);
    for index in 0..CASES {
        let mut random = Random(SEED.wrapping_add(index));
        // A symbol that has a value, which has another symbol now and then.
        let values = [
            &[][..],
            &[],
            &[("t", "3")],
            &[("t", "y + 1")],
            &[("x", "2")],
        ];
        let values = random.pick(&values);
        let is_assumed = random.below(2) == 0;
        let of_t = values.iter().find(|(name, _)| *name == "t");
        let mut generator = Generator {
            random,
            bound: Vec::new(),
            is_positive: of_t.map_or(is_assumed, |(_, text)| *text == "3"),
            values: Vec::new(),
            calls: 0,
        };
        let mut input = generator.expression(3);
        while generator.calls == 0 {
            input = generator.expression(3);
        }
        let (operation, forms) = generator.random.pick(&OPERATIONS);
        let roles = generator.random.pick(forms);
        let mut session = Session::new();
        for definition in DEFINITIONS {
            let outcome = run(&mut session, "fn", definition, &[]);
            assert!(outcome.result().is_ok(), "{outcome:?}");
        }
        if is_assumed {
            let outcome = run(&mut session, "assume", "t: positive", &[]);
            assert!(outcome.result().is_ok(), "{outcome:?}");
        }
        for (name, text) in values {
            assert!(bind(&mut session, name, "literal", text));
        }
        for (name, by, text) in VALUES {
            assert!(bind(&mut session, name, by, text));
        }
        let mut named = generator.values.iter();
        if !named.all(|(name, text)| bind(&mut session, name, "literal", text)) {
            skipped += 1;
            continue;
        }
        let Pair { called, written } = &input;
        let with = run(&mut session, operation, called, roles);
        let without = run(&mut session, operation, written, roles);
        let is_limit = |outcome: &Outcome| {
            let kind = outcome.result().as_ref().err().map(kalyx::Error::kind);
            kind == Some(ErrorKind::ResourceLimit)
        };
        if is_limit(&with) || is_limit(&without) {
            limited += 1;
            continue;
        }
        calls += generator.calls;
        let count = counts.entry(operation).or_default();
        if shown(&with) == shown(&without) {
            match with.result() {
                Ok(Settled::Value(_)) => count[0] += 1,
                Ok(_) => count[1] += 1,
                Err(_) => count[2] += 1,
            }
            continue;
        }
        let unsupported = match with.result() {
            Err(error) if error.kind() == ErrorKind::Fault(FaultKind::Unsupported) => {
                error.message().contains("give the variable another name")
            }
            _ => false,
        };
        assert!(
            unsupported,
            "case {index}: {operation} {roles:?} with {values:?}, {is_assumed} and {:?}\n\
             {called}\n  {}\n{written}\n  {}",
            generator.values,
            shown(&with),
            shown(&without),
        );
        count[3] += 1;
    }
    println!("{counts:?}, skipped {skipped}, limited {limited}, calls {calls}");
    assert_eq!(counts.len(), OPERATIONS.len());
    for (operation, [values, _, _, unsupported]) in counts {
        assert!(values >= 200, "{operation}: {values}");
        assert!(unsupported <= 30, "{operation}: {unsupported}");
    }
    assert!(skipped <= 30 && limited <= 30, "{skipped} {limited}");
}
