//! Property tests of the canonical forms of terms that hold the named
//! constants $\pi$ and $i$ and the calls of the registered functions.
//!
//! The seven properties of `tests/term_properties.rs`, the six
//! canonical-form invariants of `docs/components/terms/contract.md` and the
//! second test of the negative-exponent invariant, are tested again here,
//! each with 1,000 cases from a fixed seed of its own, as testing obligation
//! 12 of that contract asks: uniqueness, idempotence, the order of terms in
//! sums and products, the merging of like terms and coefficients, the
//! elimination of 0 and 1, integer powers, and
//! $N(\mathrm{input}) \subseteq N(\mathrm{output})$ for every constructor,
//! the call constructor among them.
//!
//! The generator of `tests/term_properties.rs`, copied here since that file
//! does not change, writes besides symbols and numbers the constants $\pi$
//! and $i$ and the calls of the eleven functions of the function registry,
//! built through `Term::call`, and on purpose the shapes on which the rules
//! of calls act: negative arguments; the numbers 0, 1 and $-1$, $i$, the
//! multiples $q \pi$ and $c i$ and absolute values as arguments; roots of
//! rationals and of other terms with literal and other degrees, and their
//! powers and products; powers and products of $i$; and powers of $\pi$
//! whose exponents have opposite signs. The checks read terms through the
//! accessors only, as in that file, with the order of the constants and
//! the calls, the key of a power of a constant, $N(t)$ without the
//! constants, and the canonical shape of constants, calls and powers of
//! roots, all written here from the contract; a call node also passes an
//! independent statement of the rules of the call constructor, written here
//! from the contract and the tables of the function registry, so that no
//! rule would rewrite it.
//!
//! The model evaluates over $\mathbb{Q}(i)$: the symbols take Gaussian
//! rationals, real most of the time, $i$ is the imaginary unit, $\pi$ is an
//! atom with a value other than 0 at each sample point, and a call is an
//! atom valued by its head and the values of its arguments, through a
//! polynomial whose coefficients are drawn for each sample point, so that a
//! call is defined exactly where its arguments are. An input is valued only
//! when the model is exact on it: when every call in it is the call node of
//! its canonical arguments, which no rule rewrote or rejected, and none of
//! them is a root, whose powers the term core reduces. The inputs on which a
//! rule of calls acts, those that fail outside the domain of a call, and the
//! roots enter the structural checks only. Where the input is valued, the
//! two values are equal, and where it is undefined the term is undefined
//! too; an input that fails with a division by zero is undefined at every
//! sample point when it is valued.
//!
//! Each case of a property draws from its own seed, the next output of a
//! SplitMix64 started at the fixed seed of the property. A failing case
//! prints its index, its seed and its inputs, and
//! `check(&mut Case::new(property, index, seed), &mut Tally::default())`,
//! with the case function of the property as `check`, runs it alone.

#![allow(
    clippy::panic,
    clippy::unwrap_used,
    clippy::expect_used,
    reason = "a failed check panics, and the guard of its case prints the seed and the inputs"
)]

use std::cmp::Ordering;

use kalyx::context::CancelFlag;
use kalyx::number::{Integer, Rational};
use kalyx::term::{Term, TermKind};
use kalyx::{Context, Error, ErrorKind, FaultKind, Limits};

/// The cases of each property.
const CASES: u64 = 1_000;

/// The draws of one case; an input that fails with a division by zero or
/// outside the domain of a call is checked and drawn again.
const ATTEMPTS: usize = 100;

/// The sample points of the model in each case.
const POINTS: usize = 4;

/// The random orders and groupings of each input in the uniqueness property,
/// besides the plain construction.
const REGROUPINGS: usize = 3;

/// The levels of operations of a generated input.
const DEPTH: u32 = 6;

const UNIQUENESS_SEED: u64 = 0x5EED_0000_0000_0011;
const IDEMPOTENCE_SEED: u64 = 0x5EED_0000_0000_0012;
const ORDER_SEED: u64 = 0x5EED_0000_0000_0013;
const MERGING_SEED: u64 = 0x5EED_0000_0000_0014;
const ELIMINATION_SEED: u64 = 0x5EED_0000_0000_0015;
const POWERS_SEED: u64 = 0x5EED_0000_0000_0016;
const NEGATIVE_BASES_SEED: u64 = 0x5EED_0000_0000_0017;

/// The symbols of the generated terms.
const NAMES: [&str; 3] = ["x", "y", "z"];

/// The names that are not symbols.
const RESERVED: [&str; 3] = ["pi", "i", "undefined"];

/// The numbers of the generated terms, as a numerator and a positive
/// denominator; 0, 1 and $-1$ are drawn most often.
const NUMBERS: [(i64, i64); 14] = [
    (0, 1),
    (0, 1),
    (1, 1),
    (1, 1),
    (-1, 1),
    (-1, 1),
    (2, 1),
    (-2, 1),
    (3, 1),
    (1, 2),
    (-1, 3),
    (3, 2),
    (-5, 4),
    (2, 3),
];

/// The exponents of the generated powers; 0, 1 and $-1$ are drawn most often.
const EXPONENTS: [i64; 12] = [-3, -2, -1, -1, -1, 0, 0, 1, 1, 2, 2, 3];

/// The exponents to which the power property raises its bases; up to 6, so
/// that the powers of roots of the degrees 3, 4 and 6 reach their degree.
const POWER_EXPONENTS: [i64; 15] = [-4, -3, -2, -1, -1, 0, 0, 1, 1, 2, 2, 3, 4, 5, 6];

/// Pairs of scalars that add up to 1, neither of them 0 or 1, for the scaled
/// copies of nested sums.
const PAIRS_OF_ONE: [((i64, i64), (i64, i64)); 5] = [
    ((2, 1), (-1, 1)),
    ((-1, 1), (2, 1)),
    ((3, 1), (-2, 1)),
    ((1, 2), (1, 2)),
    ((-2, 1), (3, 1)),
];

/// The nonzero exponents of the like factors of the merging property.
const NONZERO_EXPONENTS: [i64; 6] = [-3, -2, -1, 1, 2, 3];

/// The scalars of the like monomials of the merging property: neither 0 nor
/// 1, so that each scaled term is a monomial of its own.
const SCALES: [(i64, i64); 8] = [
    (2, 1),
    (-1, 1),
    (3, 1),
    (1, 2),
    (-2, 3),
    (5, 1),
    (-3, 1),
    (3, 4),
];

/// The constants of the differences $c - x$ of the generator, whose content
/// is $-1$.
const MINUENDS: [(i64, i64); 5] = [(1, 1), (1, 1), (2, 1), (-1, 1), (1, 2)];

/// The counters of the scaled sums that reach the constructors, as
/// [`count_scaled_sums`], [`count_negated_sum`] and [`count_scaled_base`]
/// name them: several scaled copies of one sum $s$ among the operands of a
/// sum, in the patterns $[2s, -s, -s]$ and $[2s, -s, 2s, -s]$ and with other
/// scales; a sum times numbers alone, or negated; a sum whose content is not
/// 1 among other factors of a product; and a power of such a sum. Every
/// property asserts that its cases exercised each of them.
const SCALED_SUMS: [&str; 6] = [
    "operands [2s, -s, -s] of a sum",
    "operands [2s, -s, 2s, -s] of a sum",
    "other scaled copies of one sum among the operands of a sum",
    "sums scaled by a number",
    "sums whose content is not 1 among the factors of a product",
    "powers of sums whose content is not 1",
];

/// The values of the symbols at the sample points: 0, drawn twice as often as
/// any other value, 1 and $-1$, at which inputs are often undefined, and other
/// small nonzero rationals, at which they mostly are defined.
const VALUES: [(i64, i64); 17] = [
    (0, 1),
    (0, 1),
    (1, 1),
    (-1, 1),
    (2, 1),
    (-2, 1),
    (1, 2),
    (-1, 2),
    (3, 1),
    (-3, 1),
    (2, 3),
    (-3, 2),
    (5, 2),
    (1, 3),
    (-4, 3),
    (7, 5),
    (-5, 7),
];

/// The functions of the function registry, with their arities: the names
/// that `Term::call` takes, in the order of the registry.
const FUNCTIONS: [(&str, usize); 11] = [
    ("sin", 1),
    ("cos", 1),
    ("tan", 1),
    ("asin", 1),
    ("acos", 1),
    ("atan", 1),
    ("exp", 1),
    ("log", 1),
    ("sqrt", 1),
    ("rootn", 2),
    ("abs", 1),
];

/// The positions of `sqrt`, `rootn` and `abs` in [`FUNCTIONS`].
const SQRT: usize = 8;
const ROOTN: usize = 9;
const ABS: usize = 10;

/// The counters of the calls of each function, in the order of
/// [`FUNCTIONS`]; every property asserts that its cases built each of them.
const FUNCTION_CALLS: [&str; 11] = [
    "calls of sin",
    "calls of cos",
    "calls of tan",
    "calls of asin",
    "calls of acos",
    "calls of atan",
    "calls of exp",
    "calls of log",
    "calls of sqrt",
    "calls of rootn",
    "calls of abs",
];

/// The values of the functions at the numbers 0, 1 and $-1$ and at $i$, from
/// the table of the special values of the function registry: whether the
/// record has a value there. The values `Argument` of `sqrt` and `rootn`
/// apply only to a literal degree.
const POINT_VALUES: [[bool; 4]; 11] = [
    [true, false, false, false],
    [true, false, false, false],
    [true, false, false, false],
    [true, true, true, false],
    [true, true, true, false],
    [true, true, true, false],
    [true, false, false, false],
    [false, true, false, false],
    [true, true, false, false],
    [true, true, false, false],
    [false, false, false, true],
];

/// The functions whose parity or reflection formula negates a negative
/// argument, from the parities of the registry: `sin`, `tan`, `asin` and
/// `atan` are odd, `cos` and `abs` even, and `acos` has its reflection.
const SIGNED_FUNCTIONS: [&str; 7] = ["sin", "cos", "tan", "asin", "acos", "atan", "abs"];

/// The functions with the family of quarter turns.
const QUARTER_TURN_FUNCTIONS: [&str; 3] = ["sin", "cos", "tan"];

/// The named constants, which `Term::constant` builds.
const CONSTANTS: [&str; 2] = ["pi", "i"];

/// The positions of $\pi$ and $i$ in [`CONSTANTS`].
const PI: usize = 0;
const I: usize = 1;

/// The counters of the constants, in the order of [`CONSTANTS`].
const CONSTANT_COUNTERS: [&str; 2] = ["the constant pi", "the constant i"];

/// The counters of the calls and constants that reach the constructors, as
/// [`call_of`], [`count_call`], [`count_power`], [`count_product`] and
/// [`construct`] name them. Every property asserts that its cases exercised
/// each of them, and each of [`FUNCTION_CALLS`].
const CALLS_AND_CONSTANTS: [&str; 9] = [
    "calls kept as call nodes",
    "calls that a rule rewrote",
    "calls rejected outside their domain",
    "calls with a negative argument",
    "roots of a literal degree",
    "powers and products of roots at or above their degree",
    "powers and products of i",
    "the constant pi",
    "the constant i",
];

/// The numbers on which the rules of calls act, as arguments: 0, 1 and $-1$,
/// the points of the tables; numbers beyond $\pm 1$, outside the domain of
/// `asin` and `acos`; and squares, cubes and other rationals of the
/// principal roots.
const SPECIAL_NUMBERS: [(i64, i64); 16] = [
    (0, 1),
    (1, 1),
    (1, 1),
    (-1, 1),
    (-1, 1),
    (2, 1),
    (-2, 1),
    (1, 2),
    (-1, 2),
    (3, 2),
    (-3, 2),
    (4, 1),
    (9, 4),
    (8, 1),
    (-4, 1),
    (12, 1),
];

/// The rationals $q$ of the multiples $q \pi$ of the arguments: quarter
/// turns with $2q$ an integer, odd multiples of $\pi/2$ among them, and
/// others.
const PI_MULTIPLES: [(i64, i64); 8] = [
    (1, 2),
    (3, 2),
    (2, 1),
    (-1, 2),
    (5, 2),
    (1, 3),
    (-1, 1),
    (3, 1),
];

/// The radicands of the roots of rationals: squares, cubes, fourth and sixth
/// powers, negative ones, $-4 t^4$ and others, 0 and 1 among them.
const RADICANDS: [(i64, i64); 17] = [
    (4, 1),
    (9, 4),
    (-4, 1),
    (-1, 1),
    (8, 1),
    (12, 1),
    (-12, 1),
    (64, 1),
    (2, 1),
    (-8, 1),
    (1, 4),
    (-1, 4),
    (27, 8),
    (-64, 1),
    (16, 81),
    (0, 1),
    (1, 1),
];

/// The literal degrees of the roots that [`degree`] writes, 1 and 2 among
/// them, which `rootn` rewrites.
const LITERAL_DEGREES: [i64; 7] = [1, 2, 3, 3, 4, 6, 6];

/// The degrees of `rootn` outside its domain: 0, a negative integer and a
/// rational that is not an integer; $\pi$ and $i$ are written apart.
const EXCLUDED_DEGREES: [(i64, i64); 3] = [(0, 1), (-1, 1), (1, 2)];

/// The exponents of the powers of roots and of $i$ that the generator
/// writes: at and above the degrees of the roots, and negative ones, which
/// leave a root as it is.
const ROOT_EXPONENTS: [i64; 11] = [-3, -2, -1, 2, 2, 3, 3, 4, 5, 6, 7];

/// The values of the symbols at the sample points that are not real, drawn
/// as a pair of a real and an imaginary part, each a numerator and a
/// positive denominator.
const COMPLEX_VALUES: [((i64, i64), (i64, i64)); 6] = [
    ((0, 1), (1, 1)),
    ((0, 1), (-1, 1)),
    ((1, 1), (1, 1)),
    ((-1, 2), (2, 1)),
    ((2, 1), (-1, 3)),
    ((-1, 1), (1, 2)),
];

/// The values of $\pi$ at the sample points: an atom that is never 0.
const PI_VALUES: [(i64, i64); 8] = [
    (3, 1),
    (22, 7),
    (-1, 1),
    (1, 2),
    (2, 1),
    (-5, 3),
    (7, 2),
    (1, 1),
];

/// The coefficients of the polynomials that value the calls at the sample
/// points, Gaussian rationals as pairs of parts: 0 among them, which the
/// linear coefficient never takes.
const CALL_COEFFICIENTS: [((i64, i64), (i64, i64)); 9] = [
    ((0, 1), (0, 1)),
    ((1, 1), (0, 1)),
    ((-1, 1), (0, 1)),
    ((2, 1), (0, 1)),
    ((1, 2), (0, 1)),
    ((0, 1), (1, 1)),
    ((1, 1), (-1, 1)),
    ((-3, 2), (1, 2)),
    ((3, 1), (2, 3)),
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

    fn shuffle<T>(&mut self, items: &mut [T]) {
        for last in (1..items.len()).rev() {
            let other = self.index(last + 1);
            items.swap(last, other);
        }
    }
}

/// One case of a property: its seed, its random source, its context and the
/// inputs it drew. A case that panics prints its seed and its inputs when it
/// is dropped.
struct Case {
    property: &'static str,
    index: u64,
    seed: u64,
    random: SplitMix64,
    context: Context,
    inputs: Vec<String>,
}

impl Case {
    fn new(property: &'static str, index: u64, seed: u64) -> Self {
        Self {
            property,
            index,
            seed,
            random: SplitMix64(seed),
            context: context(),
            inputs: Vec::new(),
        }
    }

    /// Records an input for the report of a failure.
    fn note(&mut self, input: &Expression) {
        self.inputs.push(input.text());
    }

    /// Marks the last input as one that failed with `failure`, was checked
    /// and was drawn again.
    fn drawn_again(&mut self, failure: Failure, tally: &mut Tally) {
        if let Some(last) = self.inputs.last_mut() {
            last.push_str(match failure {
                Failure::DivisionByZero => " (a division by zero; drawn again)",
                Failure::OutsideDomain => " (outside the domain of a call; drawn again)",
            });
        }
        tally.add(
            match failure {
                Failure::DivisionByZero => "inputs drawn again after a division by zero",
                Failure::OutsideDomain => "inputs drawn again outside the domain of a call",
            },
            1,
        );
    }
}

impl Drop for Case {
    fn drop(&mut self) {
        if std::thread::panicking() {
            eprintln!(
                "{}: case {} of {CASES} failed; its seed is {:#018x}",
                self.property, self.index, self.seed
            );
            for input in &self.inputs {
                eprintln!("  input: {input}");
            }
        }
    }
}

/// Counts of what the cases of a property exercised, printed after the run.
#[derive(Default)]
struct Tally(Vec<(&'static str, u64)>);

impl Tally {
    fn add(&mut self, name: &'static str, amount: u64) {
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

/// Runs the cases of a property, each from its own seed: the next output of a
/// SplitMix64 started at `seed`.
fn run(property: &'static str, seed: u64, check: fn(&mut Case, &mut Tally)) -> Tally {
    let mut seeds = SplitMix64(seed);
    let mut tally = Tally::default();
    for index in 0..CASES {
        let mut case = Case::new(property, index, seeds.next());
        check(&mut case, &mut tally);
        tally.add("cases", 1);
    }
    assert_eq!(tally.get("cases"), CASES);
    println!("{property}: {}", tally.summary());
    tally
}

/// A context whose limits are far above every case: the properties concern
/// the canonical forms, not the limits, and no amount of work is asserted.
fn context() -> Context {
    Context::new(
        Limits::new()
            .with_max_work(u64::MAX)
            .with_max_output_bytes(u64::MAX)
            .with_max_depth(1 << 12)
            .with_max_nodes(1 << 32)
            .with_max_storage_bytes(1 << 40)
            .with_max_integer_bits(1 << 16)
            .with_max_exponent(1 << 16),
        CancelFlag::new(),
    )
}

// ---------------------------------------------------------------------------
// Exact arithmetic of the model

/// An integer of any size for the model: a sign and a magnitude in limbs of
/// 32 bits, the least significant first, with no zero limb at the top. Zero
/// has no limbs and is not negative.
#[derive(Clone, Debug)]
struct Big {
    negative: bool,
    limbs: Vec<u32>,
}

/// $10^9$, the base of the decimal text of a [`Big`].
const BILLION: u64 = 1_000_000_000;

impl Big {
    fn new(negative: bool, mut limbs: Vec<u32>) -> Self {
        while limbs.last() == Some(&0) {
            limbs.pop();
        }
        let negative = negative && !limbs.is_empty();
        Self { negative, limbs }
    }

    fn from_i64(value: i64) -> Self {
        let mut magnitude = value.unsigned_abs();
        let mut limbs = Vec::new();
        while magnitude != 0 {
            limbs.push(low_limb(magnitude));
            magnitude >>= 32;
        }
        Self::new(value < 0, limbs)
    }

    /// The integer of a decimal text with an optional leading `-`.
    fn parse(text: &str) -> Self {
        let (negative, digits) = match text.strip_prefix('-') {
            Some(digits) => (true, digits),
            None => (false, text),
        };
        let mut limbs: Vec<u32> = Vec::new();
        for digit in digits.bytes() {
            assert!(digit.is_ascii_digit(), "not a decimal integer: {text}");
            let mut carry = u64::from(digit - b'0');
            for limb in &mut limbs {
                let value = u64::from(*limb) * 10 + carry;
                *limb = low_limb(value);
                carry = value >> 32;
            }
            if carry != 0 {
                limbs.push(low_limb(carry));
            }
        }
        Self::new(negative, limbs)
    }

    fn is_zero(&self) -> bool {
        self.limbs.is_empty()
    }

    fn negated(&self) -> Self {
        Self::new(!self.negative, self.limbs.clone())
    }

    fn magnitude(&self) -> Self {
        Self::new(false, self.limbs.clone())
    }

    fn plus(&self, other: &Self) -> Self {
        if self.negative == other.negative {
            return Self::new(self.negative, add_magnitudes(&self.limbs, &other.limbs));
        }
        match compare_magnitudes(&self.limbs, &other.limbs) {
            Ordering::Less => Self::new(
                other.negative,
                subtract_magnitudes(&other.limbs, &self.limbs),
            ),
            Ordering::Equal => Self::new(false, Vec::new()),
            Ordering::Greater => Self::new(
                self.negative,
                subtract_magnitudes(&self.limbs, &other.limbs),
            ),
        }
    }

    fn times(&self, other: &Self) -> Self {
        Self::new(
            self.negative != other.negative,
            multiply_magnitudes(&self.limbs, &other.limbs),
        )
    }

    fn order(&self, other: &Self) -> Ordering {
        match (self.negative, other.negative) {
            (false, true) => Ordering::Greater,
            (true, false) => Ordering::Less,
            (false, false) => compare_magnitudes(&self.limbs, &other.limbs),
            (true, true) => compare_magnitudes(&other.limbs, &self.limbs),
        }
    }

    /// The decimal text, with a leading `-` when negative.
    fn decimal(&self) -> String {
        let mut limbs = self.limbs.clone();
        // Digits in base $10^9$, the least significant first.
        let mut chunks = Vec::new();
        while !limbs.is_empty() {
            let mut remainder = 0_u64;
            for limb in limbs.iter_mut().rev() {
                let value = (remainder << 32) | u64::from(*limb);
                *limb = low_limb(value / BILLION);
                remainder = value % BILLION;
            }
            while limbs.last() == Some(&0) {
                limbs.pop();
            }
            chunks.push(remainder);
        }
        let mut text = String::from(if self.negative { "-" } else { "" });
        match chunks.pop() {
            Some(first) => text.push_str(&first.to_string()),
            None => text.push('0'),
        }
        while let Some(chunk) = chunks.pop() {
            let digits = chunk.to_string();
            for _ in digits.len()..9 {
                text.push('0');
            }
            text.push_str(&digits);
        }
        text
    }
}

/// The low 32 bits of `value`.
fn low_limb(value: u64) -> u32 {
    (value & 0xFFFF_FFFF) as u32
}

fn compare_magnitudes(left: &[u32], right: &[u32]) -> Ordering {
    left.len()
        .cmp(&right.len())
        .then_with(|| left.iter().rev().cmp(right.iter().rev()))
}

fn add_magnitudes(left: &[u32], right: &[u32]) -> Vec<u32> {
    let (long, short) = if left.len() >= right.len() {
        (left, right)
    } else {
        (right, left)
    };
    let mut sum = Vec::with_capacity(long.len() + 1);
    let mut carry = 0_u64;
    for (index, limb) in long.iter().enumerate() {
        let other = u64::from(short.get(index).copied().unwrap_or(0));
        let value = u64::from(*limb) + other + carry;
        sum.push(low_limb(value));
        carry = value >> 32;
    }
    if carry != 0 {
        sum.push(low_limb(carry));
    }
    sum
}

/// `left - right`, for `left` at least `right`.
fn subtract_magnitudes(left: &[u32], right: &[u32]) -> Vec<u32> {
    let mut difference = Vec::with_capacity(left.len());
    let mut borrow = 0_u64;
    for (index, limb) in left.iter().enumerate() {
        let subtrahend = u64::from(right.get(index).copied().unwrap_or(0)) + borrow;
        let minuend = u64::from(*limb);
        if minuend >= subtrahend {
            difference.push(low_limb(minuend - subtrahend));
            borrow = 0;
        } else {
            difference.push(low_limb(minuend + (1 << 32) - subtrahend));
            borrow = 1;
        }
    }
    difference
}

fn multiply_magnitudes(left: &[u32], right: &[u32]) -> Vec<u32> {
    let mut product = vec![0_u32; left.len() + right.len()];
    for (i, a) in left.iter().enumerate() {
        let mut carry = 0_u64;
        for (j, b) in right.iter().enumerate() {
            let value = u64::from(*a) * u64::from(*b) + u64::from(product[i + j]) + carry;
            product[i + j] = low_limb(value);
            carry = value >> 32;
        }
        product[i + right.len()] = low_limb(carry);
    }
    product
}

/// An exact rational of the model: a numerator over a positive denominator,
/// not reduced, so that two fractions are equal when their cross products
/// are.
#[derive(Clone, Debug)]
struct Fraction {
    numerator: Big,
    denominator: Big,
}

impl Fraction {
    fn new(numerator: i64, denominator: i64) -> Self {
        assert!(
            denominator > 0,
            "the denominators of the tables are positive"
        );
        Self {
            numerator: Big::from_i64(numerator),
            denominator: Big::from_i64(denominator),
        }
    }

    /// The value of a rational of the library, read through its decimal
    /// parts.
    fn of(value: &Rational) -> Self {
        Self {
            numerator: Big::parse(&value.numerator().to_string()),
            denominator: Big::parse(&value.denominator().to_string()),
        }
    }

    fn is_zero(&self) -> bool {
        self.numerator.is_zero()
    }

    fn is_one(&self) -> bool {
        self.equals(&Self::new(1, 1))
    }

    fn times(&self, other: &Self) -> Self {
        Self {
            numerator: self.numerator.times(&other.numerator),
            denominator: self.denominator.times(&other.denominator),
        }
    }

    /// The inverse, or `None` for zero, whose inverse is undefined.
    fn inverse(&self) -> Option<Self> {
        if self.is_zero() {
            return None;
        }
        let numerator = if self.numerator.negative {
            self.denominator.negated()
        } else {
            self.denominator.clone()
        };
        Some(Self {
            numerator,
            denominator: self.numerator.magnitude(),
        })
    }

    /// The power to an integer exponent, with $0^0 = 1$, or `None` for a
    /// negative power of zero.
    fn power(&self, exponent: i64) -> Option<Self> {
        let mut base = if exponent < 0 {
            self.inverse()?
        } else {
            self.clone()
        };
        let mut remaining = exponent.unsigned_abs();
        let mut result = Self::new(1, 1);
        while remaining != 0 {
            if remaining & 1 == 1 {
                result = result.times(&base);
            }
            remaining >>= 1;
            if remaining != 0 {
                base = base.times(&base);
            }
        }
        Some(result)
    }

    fn order(&self, other: &Self) -> Ordering {
        self.numerator
            .times(&other.denominator)
            .order(&other.numerator.times(&self.denominator))
    }

    fn equals(&self, other: &Self) -> bool {
        self.order(other) == Ordering::Equal
    }

    fn text(&self) -> String {
        format!(
            "{}/{}",
            self.numerator.decimal(),
            self.denominator.decimal()
        )
    }
}

/// A Gaussian rational of the model, $(a + b i) / d$ with integers $a$ and
/// $b$ over a common positive denominator $d$, not reduced, in which the
/// values of the model lie. A product multiplies the denominators once, so
/// the sizes grow as those of a [`Fraction`] do.
#[derive(Clone, Debug)]
struct Complex {
    real: Big,
    imaginary: Big,
    denominator: Big,
}

impl Complex {
    /// The Gaussian rational of the parts `real` and `imaginary`.
    fn new(real: &Fraction, imaginary: &Fraction) -> Self {
        Self {
            real: real.numerator.times(&imaginary.denominator),
            imaginary: imaginary.numerator.times(&real.denominator),
            denominator: real.denominator.times(&imaginary.denominator),
        }
    }

    /// The rational `value`, whose imaginary part is 0.
    fn real(value: &Fraction) -> Self {
        Self {
            real: value.numerator.clone(),
            imaginary: Big::from_i64(0),
            denominator: value.denominator.clone(),
        }
    }

    /// The Gaussian rational of a pair of parts of a table.
    fn of_parts(parts: ((i64, i64), (i64, i64))) -> Self {
        let ((a, b), (c, d)) = parts;
        Self::new(&Fraction::new(a, b), &Fraction::new(c, d))
    }

    /// The integer `value`.
    fn integer(value: i64) -> Self {
        Self::real(&Fraction::new(value, 1))
    }

    /// The imaginary unit $i$.
    fn unit() -> Self {
        Self::new(&Fraction::new(0, 1), &Fraction::new(1, 1))
    }

    fn is_zero(&self) -> bool {
        self.real.is_zero() && self.imaginary.is_zero()
    }

    fn plus(&self, other: &Self) -> Self {
        if self.denominator.order(&other.denominator) == Ordering::Equal {
            return Self {
                real: self.real.plus(&other.real),
                imaginary: self.imaginary.plus(&other.imaginary),
                denominator: self.denominator.clone(),
            };
        }
        Self {
            real: self
                .real
                .times(&other.denominator)
                .plus(&other.real.times(&self.denominator)),
            imaginary: self
                .imaginary
                .times(&other.denominator)
                .plus(&other.imaginary.times(&self.denominator)),
            denominator: self.denominator.times(&other.denominator),
        }
    }

    fn times(&self, other: &Self) -> Self {
        let real = self
            .real
            .times(&other.real)
            .plus(&self.imaginary.times(&other.imaginary).negated());
        let imaginary = self
            .real
            .times(&other.imaginary)
            .plus(&self.imaginary.times(&other.real));
        Self {
            real,
            imaginary,
            denominator: self.denominator.times(&other.denominator),
        }
    }

    fn negated(&self) -> Self {
        Self {
            real: self.real.negated(),
            imaginary: self.imaginary.negated(),
            denominator: self.denominator.clone(),
        }
    }

    /// The inverse, $d (a - b i) / (a^2 + b^2)$, or `None` for zero, whose
    /// inverse is undefined; the norm $a^2 + b^2$ of a value other than 0
    /// is positive.
    fn inverse(&self) -> Option<Self> {
        if self.is_zero() {
            return None;
        }
        let norm = self
            .real
            .times(&self.real)
            .plus(&self.imaginary.times(&self.imaginary));
        Some(Self {
            real: self.denominator.times(&self.real),
            imaginary: self.denominator.times(&self.imaginary).negated(),
            denominator: norm,
        })
    }

    /// The power to an integer exponent, with $0^0 = 1$, or `None` for a
    /// negative power of zero.
    fn power(&self, exponent: i64) -> Option<Self> {
        let mut base = if exponent < 0 {
            self.inverse()?
        } else {
            self.clone()
        };
        let mut remaining = exponent.unsigned_abs();
        let mut result = Self::integer(1);
        while remaining != 0 {
            if remaining & 1 == 1 {
                result = result.times(&base);
            }
            remaining >>= 1;
            if remaining != 0 {
                base = base.times(&base);
            }
        }
        Some(result)
    }

    fn equals(&self, other: &Self) -> bool {
        let same_part = |left: &Big, right: &Big| {
            left.times(&other.denominator)
                .order(&right.times(&self.denominator))
                == Ordering::Equal
        };
        same_part(&self.real, &other.real) && same_part(&self.imaginary, &other.imaginary)
    }

    fn text(&self) -> String {
        format!(
            "({} + {}*i)/{}",
            self.real.decimal(),
            self.imaginary.decimal(),
            self.denominator.decimal()
        )
    }
}

// ---------------------------------------------------------------------------
// The generator

/// An input of the generator: an expression tree that the public
/// constructors build bottom-up.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Expression {
    /// A number: a numerator and a positive denominator.
    Number(i64, i64),
    /// The symbol `NAMES[index]`.
    Symbol(usize),
    /// The named constant `CONSTANTS[index]`.
    Constant(usize),
    /// `Term::call` of the function `FUNCTIONS[index]` with the arguments,
    /// in their order.
    Call(usize, Vec<Expression>),
    /// `Term::sum` of the operands.
    Sum(Vec<Expression>),
    /// `Term::product` of the operands.
    Product(Vec<Expression>),
    /// `power` of the base to the exponent.
    Power(Box<Expression>, i64),
    /// `negate` of the operand.
    Negation(Box<Expression>),
    /// `subtract` of the right operand from the left one.
    Difference(Box<Expression>, Box<Expression>),
    /// `divide` of the left operand by the right one.
    Quotient(Box<Expression>, Box<Expression>),
}

impl Expression {
    /// The text of the input, written as the calls that build it.
    fn text(&self) -> String {
        match self {
            Self::Number(numerator, 1) => numerator.to_string(),
            Self::Number(numerator, denominator) => format!("{numerator}/{denominator}"),
            Self::Symbol(index) => NAMES[*index].to_string(),
            Self::Constant(index) => CONSTANTS[*index].to_string(),
            Self::Call(function, arguments) => {
                format!("{}({})", FUNCTIONS[*function].0, texts(arguments))
            }
            Self::Sum(parts) => format!("sum({})", texts(parts)),
            Self::Product(parts) => format!("product({})", texts(parts)),
            Self::Power(base, exponent) => format!("power({}, {exponent})", base.text()),
            Self::Negation(operand) => format!("negate({})", operand.text()),
            Self::Difference(left, right) => {
                format!("subtract({}, {})", left.text(), right.text())
            }
            Self::Quotient(left, right) => format!("divide({}, {})", left.text(), right.text()),
        }
    }

    fn children(&self) -> Vec<&Self> {
        match self {
            Self::Number(..) | Self::Symbol(_) | Self::Constant(_) => Vec::new(),
            Self::Sum(parts) | Self::Product(parts) | Self::Call(_, parts) => {
                parts.iter().collect()
            }
            Self::Power(operand, _) | Self::Negation(operand) => vec![operand.as_ref()],
            Self::Difference(left, right) | Self::Quotient(left, right) => {
                vec![left.as_ref(), right.as_ref()]
            }
        }
    }
}

fn texts(parts: &[Expression]) -> String {
    let list: Vec<String> = parts.iter().map(Expression::text).collect();
    list.join(", ")
}

/// The four shapes of the negative-exponent invariant, which the generator
/// writes on purpose: $b^2 \cdot b^{-1}$, $b \cdot b^{-1}$, $0 \cdot b^{-1}$
/// and $(b^{-1})^0$.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Shape {
    SquareTimesInverse,
    BaseTimesInverse,
    ZeroTimesInverse,
    InverseToTheZero,
}

const SHAPES: [Shape; 4] = [
    Shape::SquareTimesInverse,
    Shape::BaseTimesInverse,
    Shape::ZeroTimesInverse,
    Shape::InverseToTheZero,
];

impl Shape {
    fn name(self) -> &'static str {
        match self {
            Self::SquareTimesInverse => "shape x^2*x^-1",
            Self::BaseTimesInverse => "shape x*x^-1",
            Self::ZeroTimesInverse => "shape 0*x^-1",
            Self::InverseToTheZero => "shape (x^-1)^0",
        }
    }

    /// The expression of the shape on `base`, with the two factors of a
    /// product in a random order.
    fn on(self, base: Expression, random: &mut SplitMix64) -> Expression {
        let inverse = Expression::Power(Box::new(base.clone()), -1);
        let pair = |first: Expression, second: Expression, random: &mut SplitMix64| {
            if random.chance(1, 2) {
                Expression::Product(vec![first, second])
            } else {
                Expression::Product(vec![second, first])
            }
        };
        match self {
            Self::SquareTimesInverse => pair(Expression::Power(Box::new(base), 2), inverse, random),
            Self::BaseTimesInverse => pair(base, inverse, random),
            Self::ZeroTimesInverse => pair(Expression::Number(0, 1), inverse, random),
            Self::InverseToTheZero => Expression::Power(Box::new(inverse), 0),
        }
    }

    /// The shape of `expression` at its root, if it has one.
    fn of(expression: &Expression) -> Option<Self> {
        match expression {
            Expression::Product(operands) if operands.len() == 2 => {
                Self::of_pair(&operands[0], &operands[1])
                    .or_else(|| Self::of_pair(&operands[1], &operands[0]))
            }
            Expression::Power(inner, 0) if matches!(inner.as_ref(), Expression::Power(_, -1)) => {
                Some(Self::InverseToTheZero)
            }
            _ => None,
        }
    }

    /// The shape of the product of `factor` and `inverse`.
    fn of_pair(factor: &Expression, inverse: &Expression) -> Option<Self> {
        let Expression::Power(base, -1) = inverse else {
            return None;
        };
        match factor {
            Expression::Number(0, 1) => Some(Self::ZeroTimesInverse),
            Expression::Power(square, 2) if square == base => Some(Self::SquareTimesInverse),
            _ if factor == base.as_ref() => Some(Self::BaseTimesInverse),
            _ => None,
        }
    }
}

/// Counts the shapes that occur anywhere in `expression`.
fn count_shapes(expression: &Expression, tally: &mut Tally) {
    if let Some(shape) = Shape::of(expression) {
        tally.add(shape.name(), 1);
    }
    for child in expression.children() {
        count_shapes(child, tally);
    }
}

/// Collects the bases of the negative powers and the divisors of the
/// quotients of `expression`, as written in the generator tree.
fn written_negative_bases<'a>(expression: &'a Expression, bases: &mut Vec<&'a Expression>) {
    match expression {
        Expression::Power(base, exponent) if *exponent < 0 => bases.push(base),
        Expression::Quotient(_, divisor) => bases.push(divisor),
        _ => {}
    }
    for child in expression.children() {
        written_negative_bases(child, bases);
    }
}

/// A random input: an operation at the root, with at most [`DEPTH`] levels
/// of operations.
fn input(random: &mut SplitMix64) -> Expression {
    operation(random, DEPTH)
}

/// A random expression of at most `depth` levels of operations, which ends
/// early in a leaf at one level in six.
fn expression(random: &mut SplitMix64, depth: u32) -> Expression {
    if depth == 0 || random.chance(1, 6) {
        return leaf(random);
    }
    operation(random, depth)
}

/// A random operation of at most `depth` levels, at least one: the
/// operations of `tests/term_properties.rs`, and calls, calls on the shapes
/// on which their rules act, roots and their powers, powers of $i$, powers
/// of $\pi$ and like calls.
fn operation(random: &mut SplitMix64, depth: u32) -> Expression {
    let below = depth - 1;
    match random.below(28) {
        0..=2 => Expression::Sum(operands(random, below)),
        3..=5 => Expression::Product(operands(random, below)),
        6..=8 => {
            let base = expression(random, below);
            Expression::Power(Box::new(base), random.pick(&EXPONENTS))
        }
        9 => Expression::Negation(Box::new(expression(random, below))),
        10 => {
            let left = expression(random, below);
            Expression::Difference(Box::new(left), Box::new(expression(random, below)))
        }
        11 => {
            let left = expression(random, below);
            Expression::Quotient(Box::new(left), Box::new(expression(random, below)))
        }
        12 | 13 => like_terms(random, below),
        14 | 15 => {
            let shape = random.pick(&SHAPES);
            let base = shape_base(random, below);
            shape.on(base, random)
        }
        16 => nested_scaled_sums(random, below.min(2)),
        17 | 18 => scaled_copies(random, below.min(2)),
        19 => scaled_factor(random, below),
        20 => scaled_base(random, below),
        21 | 22 => call(random, below),
        23 => rule_call(random, below),
        24 => root_power(random, below),
        25 => imaginary_power(random, below),
        26 => pi_power(random, below),
        _ => {
            let operand = call(random, below);
            like_terms_of(operand, random)
        }
    }
}

/// A symbol, a number or a constant: $\pi$ one time in ten and $i$ one time
/// in twenty.
fn leaf(random: &mut SplitMix64) -> Expression {
    match random.below(20) {
        0..=12 => Expression::Symbol(random.index(NAMES.len())),
        13..=16 => {
            let (numerator, denominator) = random.pick(&NUMBERS);
            Expression::Number(numerator, denominator)
        }
        17 | 18 => Expression::Constant(PI),
        _ => Expression::Constant(I),
    }
}

/// The operands of a sum or a product: none to four.
fn operands(random: &mut SplitMix64, depth: u32) -> Vec<Expression> {
    let count = random.pick(&[0, 1, 2, 2, 3, 3, 4, 4]);
    let mut list = Vec::with_capacity(count);
    for _ in 0..count {
        list.push(expression(random, depth));
    }
    list
}

/// An expression in which one operand occurs twice, built apart, so that
/// like monomials and like factors meet.
fn like_terms(random: &mut SplitMix64, depth: u32) -> Expression {
    let operand = expression(random, depth);
    like_terms_of(operand, random)
}

/// An expression in which `operand` occurs twice, built apart.
fn like_terms_of(operand: Expression, random: &mut SplitMix64) -> Expression {
    let copy = operand.clone();
    let (p, q) = random.pick(&NUMBERS);
    let (r, s) = random.pick(&NUMBERS);
    match random.below(7) {
        0 => Expression::Sum(vec![operand, copy]),
        1 => Expression::Sum(vec![
            operand,
            Expression::Product(vec![Expression::Number(p, q), copy]),
        ]),
        2 => Expression::Sum(vec![operand, Expression::Negation(Box::new(copy))]),
        3 => Expression::Difference(Box::new(operand), Box::new(copy)),
        4 => Expression::Product(vec![operand, copy]),
        5 => Expression::Product(vec![
            operand,
            Expression::Power(Box::new(copy), random.pick(&EXPONENTS)),
        ]),
        _ => Expression::Sum(vec![
            Expression::Product(vec![Expression::Number(p, q), operand]),
            Expression::Product(vec![copy, Expression::Number(r, s)]),
        ]),
    }
}

/// Scaled copies of nested sums. With $T_0$ a random sum and
/// $T_i = u_i + d_i T_{i-1}$ for symbols $u_i$, it is
/// $a T_n + b T_n + \sum_{i=1}^{n} e_i T_{i-1}$ with $a + b = 1$ and
/// $d_i + e_i = 1$. A number distributes over a sum, so $d_i T_{i-1}$ is
/// scaled into the monomials of $T_i$; the copies $a T_n$ and $b T_n$ add up
/// to $T_n$, whose monomials from $d_n T_{n-1}$ add up with those of
/// $e_n T_{n-1}$ to $T_{n-1}$, and so on down to $T_0$: the sum is
/// $u_n + \dots + u_1 + T_0$ in every grouping.
fn nested_scaled_sums(random: &mut SplitMix64, depth: u32) -> Expression {
    let levels = 1 + random.index(3);
    let mut parts = Vec::with_capacity(levels + 2);
    let symbol = Expression::Symbol(random.index(NAMES.len()));
    let mut inner = Expression::Sum(vec![symbol, expression(random, depth)]);
    for _ in 0..levels {
        let ((d, d_denominator), (e, e_denominator)) = random.pick(&PAIRS_OF_ONE);
        parts.push(Expression::Product(vec![
            Expression::Number(e, e_denominator),
            inner.clone(),
        ]));
        let symbol = Expression::Symbol(random.index(NAMES.len()));
        let scaled = Expression::Product(vec![Expression::Number(d, d_denominator), inner]);
        inner = Expression::Sum(vec![symbol, scaled]);
    }
    let ((a, a_denominator), (b, b_denominator)) = random.pick(&PAIRS_OF_ONE);
    parts.push(Expression::Product(vec![
        Expression::Number(a, a_denominator),
        inner.clone(),
    ]));
    parts.push(Expression::Product(vec![
        Expression::Number(b, b_denominator),
        inner,
    ]));
    random.shuffle(&mut parts);
    Expression::Sum(parts)
}

/// Several scaled copies of one sum $s$, each written and built apart, as
/// the operands of a sum in a random order: $[2s, -s, -s]$,
/// $[2s, -s, 2s, -s]$, or two to four copies with random scales, 0, 1 and
/// $-1$ among them; now and then with one more operand.
fn scaled_copies(random: &mut SplitMix64, depth: u32) -> Expression {
    let sum = copied_sum(random, depth);
    let scales = match random.below(3) {
        0 => vec![(2, 1), (-1, 1), (-1, 1)],
        1 => vec![(2, 1), (-1, 1), (2, 1), (-1, 1)],
        _ => {
            let count = 2 + random.index(3);
            let mut scales = Vec::with_capacity(count);
            for _ in 0..count {
                scales.push(random.pick(&NUMBERS));
            }
            scales
        }
    };
    let mut parts = Vec::with_capacity(scales.len() + 1);
    for scale in scales {
        parts.push(scaled(scale, sum.clone(), random));
    }
    if random.chance(1, 4) {
        parts.push(expression(random, depth));
    }
    random.shuffle(&mut parts);
    Expression::Sum(parts)
}

/// `scale` times `sum`, written as the sum itself for 1 and as its negation
/// for $-1$ half of the time, and otherwise as the product with the number
/// on either side.
fn scaled(scale: (i64, i64), sum: Expression, random: &mut SplitMix64) -> Expression {
    if scale == (1, 1) && random.chance(1, 2) {
        return sum;
    }
    if scale == (-1, 1) && random.chance(1, 2) {
        return Expression::Negation(Box::new(sum));
    }
    let number = Expression::Number(scale.0, scale.1);
    if random.chance(1, 2) {
        Expression::Product(vec![number, sum])
    } else {
        Expression::Product(vec![sum, number])
    }
}

/// The sum of which [`scaled_copies`] writes copies: two symbols, $x + y$; a
/// symbol and a reciprocal, with a constant half of the time, such as
/// $x + y^{-1}$, whose copies cancel to a witness; a symbol and a random
/// expression; or a sum whose content is mostly not 1, from [`content_sum`].
fn copied_sum(random: &mut SplitMix64, depth: u32) -> Expression {
    let first = random.index(NAMES.len());
    let second = (first + 1 + random.index(NAMES.len() - 1)) % NAMES.len();
    match random.below(4) {
        0 => Expression::Sum(vec![Expression::Symbol(first), Expression::Symbol(second)]),
        1 => {
            let symbol = Expression::Symbol(random.index(NAMES.len()));
            let mut parts = vec![
                Expression::Symbol(first),
                Expression::Power(Box::new(symbol), -1),
            ];
            if random.chance(1, 2) {
                let (numerator, denominator) = random.pick(&NUMBERS);
                parts.push(Expression::Number(numerator, denominator));
            }
            random.shuffle(&mut parts);
            Expression::Sum(parts)
        }
        2 => Expression::Sum(vec![Expression::Symbol(first), expression(random, depth)]),
        _ => content_sum(random, depth),
    }
}

/// A sum whose content is mostly not 1, as a factor or a base takes it by
/// its primitive part: two or three symbols times scalars that are neither 0
/// nor 1, such as $2x + 2y$ or $3x + 2y$, with a constant half of the time; a
/// difference $c - x$, whose content is $-1$; a random sum times a scalar
/// that is neither 0 nor 1; or a constant $c$, neither 0 nor 1, with a
/// reciprocal that cancels, $c + 0 \cdot x^{-1}$, whose content is its
/// constant.
fn content_sum(random: &mut SplitMix64, depth: u32) -> Expression {
    let symbol = random.index(NAMES.len());
    match random.below(4) {
        0 => {
            let count = 2 + random.index(2);
            let mut parts = Vec::with_capacity(count + 1);
            for offset in 0..count {
                let (numerator, denominator) = random.pick(&SCALES);
                parts.push(Expression::Product(vec![
                    Expression::Number(numerator, denominator),
                    Expression::Symbol((symbol + offset) % NAMES.len()),
                ]));
            }
            if random.chance(1, 2) {
                let (numerator, denominator) = random.pick(&NUMBERS);
                parts.push(Expression::Number(numerator, denominator));
            }
            random.shuffle(&mut parts);
            Expression::Sum(parts)
        }
        1 => {
            let (numerator, denominator) = random.pick(&MINUENDS);
            Expression::Difference(
                Box::new(Expression::Number(numerator, denominator)),
                Box::new(Expression::Symbol(symbol)),
            )
        }
        2 => {
            let sum = Expression::Sum(vec![Expression::Symbol(symbol), expression(random, depth)]);
            let scale = random.pick(&SCALES);
            scaled(scale, sum, random)
        }
        _ => {
            let (numerator, denominator) = random.pick(&SCALES);
            let reciprocal = Expression::Power(Box::new(Expression::Symbol(symbol)), -1);
            Expression::Sum(vec![
                Expression::Number(numerator, denominator),
                reciprocal.clone(),
                Expression::Negation(Box::new(reciprocal)),
            ])
        }
    }
}

/// A product with a sum whose content is mostly not 1 among its two or three
/// operands, in a random order, such as $(2x + 2y) z$.
fn scaled_factor(random: &mut SplitMix64, depth: u32) -> Expression {
    let mut parts = vec![content_sum(random, depth.min(2)), expression(random, depth)];
    if random.chance(1, 3) {
        parts.push(expression(random, depth));
    }
    random.shuffle(&mut parts);
    Expression::Product(parts)
}

/// A power of a sum whose content is mostly not 1, such as $(1 - x)^{-1}$.
fn scaled_base(random: &mut SplitMix64, depth: u32) -> Expression {
    let base = content_sum(random, depth.min(2));
    Expression::Power(Box::new(base), random.pick(&EXPONENTS))
}

/// The base of a shape: mostly a symbol, now and then a sum whose content is
/// mostly not 1, from [`content_sum`], a call, a root, and otherwise any
/// expression.
fn shape_base(random: &mut SplitMix64, depth: u32) -> Expression {
    match random.below(8) {
        0..=2 => Expression::Symbol(random.index(NAMES.len())),
        3 => content_sum(random, depth),
        4 => call(random, depth.min(2)),
        5 => root(random, depth.min(1)),
        _ => expression(random, depth),
    }
}

/// A call of a random function: on an operand from [`argument`], or on a
/// radicand from [`radicand`] for a root, with a degree from [`degree`] for
/// `rootn`.
fn call(random: &mut SplitMix64, depth: u32) -> Expression {
    let function = random.index(FUNCTIONS.len());
    let operand = if function == SQRT || function == ROOTN {
        radicand(random, depth)
    } else {
        argument(random, depth)
    };
    with_degree(function, operand, random)
}

/// The call of `function` on `operand`, with a degree from [`degree`] for
/// `rootn`.
fn with_degree(function: usize, operand: Expression, random: &mut SplitMix64) -> Expression {
    if function == ROOTN {
        Expression::Call(function, vec![operand, degree(random)])
    } else {
        Expression::Call(function, vec![operand])
    }
}

/// A call of a random function on a shape on which the rules of calls act,
/// from [`special_argument`].
fn rule_call(random: &mut SplitMix64, depth: u32) -> Expression {
    let function = random.index(FUNCTIONS.len());
    let operand = special_argument(random, depth);
    with_degree(function, operand, random)
}

/// The operand of a call: mostly any expression, and otherwise a negative
/// one, a negation or a product with a negative number, or a shape from
/// [`special_argument`].
fn argument(random: &mut SplitMix64, depth: u32) -> Expression {
    match random.below(8) {
        0..=4 => expression(random, depth),
        5 => Expression::Negation(Box::new(expression(random, depth))),
        6 => special_argument(random, depth),
        _ => {
            let (numerator, denominator) = random.pick(&SCALES);
            Expression::Product(vec![
                Expression::Number(-numerator.abs(), denominator),
                expression(random, depth),
            ])
        }
    }
}

/// A shape on which a rule of calls acts, as the operand of a call: a
/// number of [`SPECIAL_NUMBERS`], $i$, $c i$, $\pi$, $q \pi$, an absolute
/// value, a zero witness $0 \cdot x^{-1}$, or a sum whose content is
/// negative, such as $1 - x$ and $-3 + 0 \cdot x^{-1}$.
fn special_argument(random: &mut SplitMix64, depth: u32) -> Expression {
    match random.below(9) {
        0 | 1 => {
            let (numerator, denominator) = random.pick(&SPECIAL_NUMBERS);
            Expression::Number(numerator, denominator)
        }
        2 => Expression::Constant(I),
        3 => {
            let (numerator, denominator) = random.pick(&SCALES);
            Expression::Product(vec![
                Expression::Number(numerator, denominator),
                Expression::Constant(I),
            ])
        }
        4 => Expression::Constant(PI),
        5 => {
            let (numerator, denominator) = random.pick(&PI_MULTIPLES);
            Expression::Product(vec![
                Expression::Number(numerator, denominator),
                Expression::Constant(PI),
            ])
        }
        6 => Expression::Call(ABS, vec![expression(random, depth.min(1))]),
        7 => {
            let symbol = Expression::Symbol(random.index(NAMES.len()));
            Shape::ZeroTimesInverse.on(symbol, random)
        }
        _ => {
            let symbol = Expression::Symbol(random.index(NAMES.len()));
            if random.chance(1, 2) {
                let (numerator, denominator) = random.pick(&MINUENDS);
                Expression::Difference(
                    Box::new(Expression::Number(numerator, denominator)),
                    Box::new(symbol),
                )
            } else {
                let reciprocal = Expression::Power(Box::new(symbol), -1);
                Expression::Sum(vec![
                    Expression::Number(-3, 1),
                    reciprocal.clone(),
                    Expression::Negation(Box::new(reciprocal)),
                ])
            }
        }
    }
}

/// The operand of a root: a symbol, a number of [`RADICANDS`], a small
/// expression, a symbol plus a number, a sum whose content is not 1 from
/// [`content_sum`], a symbol times a one $(y^{-1})^0$, or a negated symbol.
/// The powers of a root return the content of a sum and the ones of a
/// product to the product that holds them.
fn radicand(random: &mut SplitMix64, depth: u32) -> Expression {
    match random.below(8) {
        0 | 1 => Expression::Symbol(random.index(NAMES.len())),
        2 => {
            let (numerator, denominator) = random.pick(&RADICANDS);
            Expression::Number(numerator, denominator)
        }
        3 => expression(random, depth.min(2)),
        4 => {
            let (numerator, denominator) = random.pick(&NUMBERS);
            Expression::Sum(vec![
                Expression::Symbol(random.index(NAMES.len())),
                Expression::Number(numerator, denominator),
            ])
        }
        5 => content_sum(random, depth.min(1)),
        6 => {
            let symbol = Expression::Symbol(random.index(NAMES.len()));
            let other = Expression::Symbol(random.index(NAMES.len()));
            let one = Shape::InverseToTheZero.on(other, random);
            if random.chance(1, 2) {
                Expression::Product(vec![symbol, one])
            } else {
                Expression::Product(vec![one, symbol])
            }
        }
        _ => {
            let symbol = Expression::Symbol(random.index(NAMES.len()));
            Expression::Negation(Box::new(symbol))
        }
    }
}

/// The degree of a call of `rootn`: mostly a literal degree of
/// [`LITERAL_DEGREES`], and otherwise a symbol, a symbol plus 1, $2 \pi$,
/// $-i$ or a zero witness, which build the call as it is, or a degree
/// outside the domain, 0, $-1$, $1/2$, $\pi$ or $i$, which fails.
fn degree(random: &mut SplitMix64) -> Expression {
    match random.below(16) {
        0..=10 => Expression::Number(random.pick(&LITERAL_DEGREES), 1),
        11 => Expression::Symbol(random.index(NAMES.len())),
        12 => Expression::Sum(vec![
            Expression::Symbol(random.index(NAMES.len())),
            Expression::Number(1, 1),
        ]),
        13 => match random.below(3) {
            0 => Expression::Product(vec![Expression::Number(2, 1), Expression::Constant(PI)]),
            1 => Expression::Negation(Box::new(Expression::Constant(I))),
            _ => {
                let symbol = Expression::Symbol(random.index(NAMES.len()));
                Shape::ZeroTimesInverse.on(symbol, random)
            }
        },
        14 => {
            let (numerator, denominator) = random.pick(&EXCLUDED_DEGREES);
            Expression::Number(numerator, denominator)
        }
        _ => Expression::Constant(if random.chance(1, 2) { PI } else { I }),
    }
}

/// A root of a literal degree: $\sqrt{u}$, or $\mathrm{rootn}(u, n)$ with
/// $n \ge 2$, on a radicand from [`radicand`].
fn root(random: &mut SplitMix64, depth: u32) -> Expression {
    let operand = radicand(random, depth);
    if random.chance(1, 2) {
        Expression::Call(SQRT, vec![operand])
    } else {
        let degree = random.pick(&[2, 3, 3, 4, 6]);
        Expression::Call(ROOTN, vec![operand, Expression::Number(degree, 1)])
    }
}

/// Powers and products of one root: a power of the root, two to four
/// copies of it, built apart, among the operands of a product, the product
/// of two of its powers, a power of a power of it, and the quotient of a
/// power of it by the root.
fn root_power(random: &mut SplitMix64, depth: u32) -> Expression {
    let root = root(random, depth.min(2));
    match random.below(5) {
        0 => Expression::Power(Box::new(root), random.pick(&ROOT_EXPONENTS)),
        1 => {
            let count = 2 + random.index(3);
            let mut parts = vec![root; count];
            if random.chance(1, 3) {
                parts.push(expression(random, depth));
            }
            random.shuffle(&mut parts);
            Expression::Product(parts)
        }
        2 => {
            let first = Expression::Power(Box::new(root.clone()), random.pick(&ROOT_EXPONENTS));
            let second = Expression::Power(Box::new(root), random.pick(&ROOT_EXPONENTS));
            Expression::Product(vec![first, second])
        }
        3 => {
            let inner = Expression::Power(Box::new(root), random.pick(&EXPONENTS));
            Expression::Power(Box::new(inner), random.pick(&EXPONENTS))
        }
        _ => {
            let power = Expression::Power(Box::new(root.clone()), random.pick(&ROOT_EXPONENTS));
            Expression::Quotient(Box::new(power), Box::new(root))
        }
    }
}

/// Powers and products of $i$: a power of $i$, two to four factors $i$
/// among the operands of a product, a power of $c i$, and the product of
/// $i$ and $\sqrt{-1}$ or $\sqrt{-4}$.
fn imaginary_power(random: &mut SplitMix64, depth: u32) -> Expression {
    let unit = Expression::Constant(I);
    match random.below(4) {
        0 => Expression::Power(Box::new(unit), random.pick(&ROOT_EXPONENTS)),
        1 => {
            let count = 2 + random.index(3);
            let mut parts = vec![unit; count];
            if random.chance(1, 3) {
                parts.push(expression(random, depth));
            }
            random.shuffle(&mut parts);
            Expression::Product(parts)
        }
        2 => {
            let (numerator, denominator) = random.pick(&SCALES);
            let scaled =
                Expression::Product(vec![Expression::Number(numerator, denominator), unit]);
            Expression::Power(Box::new(scaled), random.pick(&EXPONENTS))
        }
        _ => {
            let radicand = if random.chance(1, 2) { -1 } else { -4 };
            let root = Expression::Call(SQRT, vec![Expression::Number(radicand, 1)]);
            let mut parts = vec![unit, root];
            random.shuffle(&mut parts);
            Expression::Product(parts)
        }
    }
}

/// Powers of $\pi$ that merge whatever the signs of their exponents: the
/// product of two powers of $\pi$, now and then among other operands, the
/// quotient of an expression by $\pi$, $1/(1/\pi)$, and a power of a
/// power of $\pi$.
fn pi_power(random: &mut SplitMix64, depth: u32) -> Expression {
    let pi = Expression::Constant(PI);
    match random.below(4) {
        0 => {
            let first = Expression::Power(Box::new(pi.clone()), random.pick(&NONZERO_EXPONENTS));
            let second = Expression::Power(Box::new(pi), random.pick(&NONZERO_EXPONENTS));
            let mut parts = vec![first, second];
            if random.chance(1, 3) {
                parts.push(expression(random, depth));
            }
            random.shuffle(&mut parts);
            Expression::Product(parts)
        }
        1 => Expression::Quotient(Box::new(expression(random, depth)), Box::new(pi)),
        2 => {
            let inverse = Expression::Quotient(Box::new(Expression::Number(1, 1)), Box::new(pi));
            Expression::Quotient(Box::new(Expression::Number(1, 1)), Box::new(inverse))
        }
        _ => {
            let inner = Expression::Power(Box::new(pi), random.pick(&EXPONENTS));
            Expression::Power(Box::new(inner), random.pick(&EXPONENTS))
        }
    }
}

/// A base for the power property: often a power, a power of a power, a
/// product with a numeric operand, a number, a shape, a sum whose content is
/// mostly not 1, a sum of which the generator writes scaled copies, a root,
/// a power or product of a root, $i$ and its multiples and powers, $\pi$
/// and its powers, a call, or a product with a root among its factors.
fn power_base(random: &mut SplitMix64) -> Expression {
    match random.below(18) {
        0..=2 => {
            let base = expression(random, DEPTH - 1);
            Expression::Power(Box::new(base), random.pick(&EXPONENTS))
        }
        3 => {
            let base = shape_base(random, 1);
            let inner = Expression::Power(Box::new(base), random.pick(&EXPONENTS));
            Expression::Power(Box::new(inner), random.pick(&EXPONENTS))
        }
        4 | 5 => {
            let (numerator, denominator) = random.pick(&NUMBERS);
            let first = expression(random, DEPTH - 1);
            let second = expression(random, DEPTH - 1);
            Expression::Product(vec![
                Expression::Number(numerator, denominator),
                first,
                second,
            ])
        }
        6 => {
            let (numerator, denominator) = random.pick(&NUMBERS);
            Expression::Number(numerator, denominator)
        }
        7 => {
            let shape = random.pick(&SHAPES);
            let base = shape_base(random, 1);
            shape.on(base, random)
        }
        8 | 9 => content_sum(random, 2),
        10 => copied_sum(random, 2),
        11 => input(random),
        12 | 13 => root(random, 2),
        14 => root_power(random, 2),
        15 => match random.below(3) {
            0 => Expression::Constant(I),
            1 => {
                let (numerator, denominator) = random.pick(&SCALES);
                Expression::Product(vec![
                    Expression::Number(numerator, denominator),
                    Expression::Constant(I),
                    expression(random, 2),
                ])
            }
            _ => imaginary_power(random, 2),
        },
        16 => match random.below(3) {
            0 => Expression::Constant(PI),
            1 => {
                let pi = Expression::Constant(PI);
                Expression::Power(Box::new(pi), random.pick(&NONZERO_EXPONENTS))
            }
            _ => pi_power(random, 2),
        },
        _ => {
            if random.chance(1, 2) {
                call(random, 2)
            } else {
                let mut parts = vec![root(random, 1), expression(random, 2)];
                random.shuffle(&mut parts);
                Expression::Product(parts)
            }
        }
    }
}

/// An input of the negative-exponent property: a sum, a product, a power, a
/// negation, a difference, a quotient or a call, each of whose operands is
/// one of the four shapes on a random base half of the time; with the
/// position, the shape and the base of each such operand. The degree of
/// `rootn` is not such an operand.
fn negative_bases_input(random: &mut SplitMix64) -> (Expression, Vec<(usize, Shape, Expression)>) {
    let constructor = random.below(7);
    let arity = match constructor {
        0 | 1 => 1 + random.index(4),
        2 | 3 | 6 => 1,
        _ => 2,
    };
    let mut operands = Vec::with_capacity(arity);
    let mut shapes = Vec::new();
    for position in 0..arity {
        if random.chance(1, 2) {
            let shape = random.pick(&SHAPES);
            let base = shape_base(random, 2);
            operands.push(shape.on(base.clone(), random));
            shapes.push((position, shape, base));
        } else {
            operands.push(expression(random, DEPTH - 1));
        }
    }
    let input = match constructor {
        0 => Expression::Sum(operands),
        1 => Expression::Product(operands),
        2 => {
            let exponent = random.pick(&EXPONENTS);
            Expression::Power(Box::new(first(operands)), exponent)
        }
        3 => Expression::Negation(Box::new(first(operands))),
        6 => {
            let function = random.index(FUNCTIONS.len());
            with_degree(function, first(operands), random)
        }
        _ => {
            let mut operands = operands.into_iter();
            let left = Box::new(operands.next().expect("a left operand"));
            let right = Box::new(operands.next().expect("a right operand"));
            if constructor == 4 {
                Expression::Difference(left, right)
            } else {
                Expression::Quotient(left, right)
            }
        }
    };
    (input, shapes)
}

fn first(operands: Vec<Expression>) -> Expression {
    operands.into_iter().next().expect("an operand")
}

/// The name of the constructor at the root of `input`.
fn constructor_name(input: &Expression) -> &'static str {
    match input {
        Expression::Number(..) => "number",
        Expression::Symbol(_) => "symbol",
        Expression::Constant(_) => "constant",
        Expression::Call(..) => "call",
        Expression::Sum(_) => "sum",
        Expression::Product(_) => "product",
        Expression::Power(..) => "power",
        Expression::Negation(_) => "negation",
        Expression::Difference(..) => "difference",
        Expression::Quotient(..) => "quotient",
    }
}

// ---------------------------------------------------------------------------
// Construction through the public constructors

/// The number `numerator / denominator`.
fn number(numerator: i64, denominator: i64, context: &mut Context) -> kalyx::Result<Term> {
    let value = Rational::new(
        Integer::from(numerator),
        Integer::from(denominator),
        context,
    )?;
    Term::number(value, context)
}

/// Builds the operands of `expression`, each with [`build`], and then its
/// root, with the operands in their given order; returns the operands and
/// the result.
fn construct(
    expression: &Expression,
    context: &mut Context,
    tally: &mut Tally,
) -> kalyx::Result<(Vec<Term>, Term)> {
    match expression {
        Expression::Number(numerator, denominator) => {
            Ok((Vec::new(), number(*numerator, *denominator, context)?))
        }
        Expression::Symbol(index) => Ok((Vec::new(), Term::symbol(NAMES[*index], context)?)),
        Expression::Constant(index) => {
            tally.add(CONSTANT_COUNTERS[*index], 1);
            Ok((Vec::new(), Term::constant(CONSTANTS[*index], context)?))
        }
        Expression::Call(function, parts) => {
            let operands = build_all(parts, context, tally)?;
            let result = call_of(*function, &operands, context, tally)?;
            Ok((operands, result))
        }
        Expression::Sum(parts) => {
            let operands = build_all(parts, context, tally)?;
            count_scaled_sums(Join::Sum, &operands, tally);
            let result = Term::sum(&operands, context)?;
            Ok((operands, result))
        }
        Expression::Product(parts) => {
            let operands = build_all(parts, context, tally)?;
            count_scaled_sums(Join::Product, &operands, tally);
            count_product(&operands, tally);
            let result = Term::product(&operands, context)?;
            Ok((operands, result))
        }
        Expression::Power(base, exponent) => {
            let base = build(base, context, tally)?;
            count_scaled_base(&base, *exponent, tally);
            count_power(&base, *exponent, tally);
            let result = base.power(*exponent, context)?;
            Ok((vec![base], result))
        }
        Expression::Negation(operand) => {
            let operand = build(operand, context, tally)?;
            count_negated_sum(&operand, tally);
            let result = operand.negate(context)?;
            Ok((vec![operand], result))
        }
        Expression::Difference(left, right) => {
            let left = build(left, context, tally)?;
            let right = build(right, context, tally)?;
            let result = left.subtract(&right, context)?;
            Ok((vec![left, right], result))
        }
        Expression::Quotient(left, right) => {
            let left = build(left, context, tally)?;
            let right = build(right, context, tally)?;
            let result = left.divide(&right, context)?;
            Ok((vec![left, right], result))
        }
    }
}

/// Builds `expression` bottom-up through the public constructors, with the
/// operands in their given order, and checks at every constructor that $N$
/// of each operand is contained in $N$ of the result.
fn build(expression: &Expression, context: &mut Context, tally: &mut Tally) -> kalyx::Result<Term> {
    let (operands, result) = construct(expression, context, tally)?;
    if !operands.is_empty() {
        assert_keeps_negative_bases(&operands, &result);
        tally.add("constructors checked for N", 1);
    }
    Ok(result)
}

fn build_all(
    parts: &[Expression],
    context: &mut Context,
    tally: &mut Tally,
) -> kalyx::Result<Vec<Term>> {
    let mut terms = Vec::with_capacity(parts.len());
    for part in parts {
        terms.push(build(part, context, tally)?);
    }
    Ok(terms)
}

/// How [`combine`] joins terms.
#[derive(Clone, Copy)]
enum Join {
    Sum,
    Product,
}

impl Join {
    fn apply(
        self,
        terms: &[Term],
        context: &mut Context,
        tally: &mut Tally,
    ) -> kalyx::Result<Term> {
        count_scaled_sums(self, terms, tally);
        let result = match self {
            Self::Sum => Term::sum(terms, context)?,
            Self::Product => {
                count_product(terms, tally);
                Term::product(terms, context)?
            }
        };
        if !terms.is_empty() {
            assert_keeps_negative_bases(terms, &result);
            tally.add("constructors checked for N", 1);
        }
        Ok(result)
    }
}

/// Counts the scaled sums among the operands of a sum or a product, read
/// through the accessors: for a sum, each group of two or more operands that
/// are sums with one primitive part, by the pattern of their contents; for a
/// product, a sum times numbers alone whose product is neither 0 nor 1, which
/// scales the sum, and a sum whose content is not 1 among two or more
/// operands that are not numbers.
fn count_scaled_sums(join: Join, operands: &[Term], tally: &mut Tally) {
    match join {
        Join::Sum => {
            let mut groups: Vec<Vec<&Term>> = Vec::new();
            for operand in operands.iter().filter(|operand| operand.as_sum().is_some()) {
                match groups
                    .iter_mut()
                    .find(|group| same_primitive(group[0], operand))
                {
                    Some(group) => group.push(operand),
                    None => groups.push(vec![operand]),
                }
            }
            for group in groups.iter().filter(|group| group.len() >= 2) {
                let mut contents: Vec<Fraction> = group.iter().map(|sum| content(sum)).collect();
                contents.sort_by(Fraction::order);
                tally.add(copies_pattern(&contents), 1);
            }
        }
        Join::Product => {
            let mut scale = Fraction::new(1, 1);
            let mut sums = 0;
            let mut contents_not_one = 0;
            let mut others = 0;
            for operand in operands {
                if let Some(value) = operand.as_number() {
                    scale = scale.times(&Fraction::of(value));
                } else if operand.as_sum().is_some() {
                    sums += 1;
                    if !content(operand).is_one() {
                        contents_not_one += 1;
                    }
                } else {
                    others += 1;
                }
            }
            if sums == 1 && others == 0 && !scale.is_zero() && !scale.is_one() {
                tally.add("sums scaled by a number", 1);
            }
            if contents_not_one > 0 && sums + others >= 2 {
                tally.add(
                    "sums whose content is not 1 among the factors of a product",
                    1,
                );
            }
        }
    }
}

/// The name of the pattern of the contents of scaled copies of one sum, in
/// increasing order: $[2s, -s, -s]$, $[2s, -s, 2s, -s]$ or another.
fn copies_pattern(contents: &[Fraction]) -> &'static str {
    // Whether `twice` is $-2$ times `once`.
    let doubled =
        |twice: &Fraction, once: &Fraction| twice.equals(&once.times(&Fraction::new(-2, 1)));
    match contents {
        [a, b, c] if (b.equals(c) && doubled(a, b)) || (a.equals(b) && doubled(c, a)) => {
            "operands [2s, -s, -s] of a sum"
        }
        [a, b, c, d] if a.equals(b) && c.equals(d) && (doubled(a, c) || doubled(c, a)) => {
            "operands [2s, -s, 2s, -s] of a sum"
        }
        _ => "other scaled copies of one sum among the operands of a sum",
    }
}

/// Counts a power of a sum whose content is not 1 to an exponent other than
/// 0 and 1, which takes the sum by its primitive part.
fn count_scaled_base(base: &Term, exponent: i64, tally: &mut Tally) {
    if base.as_sum().is_some() && exponent != 0 && exponent != 1 && !content(base).is_one() {
        tally.add("powers of sums whose content is not 1", 1);
    }
}

/// Counts the negation of a sum, which scales the sum by $-1$.
fn count_negated_sum(operand: &Term, tally: &mut Tally) {
    if operand.as_sum().is_some() {
        tally.add("sums scaled by a number", 1);
    }
}

/// Builds the call of `function` with the canonical `arguments` through the
/// call constructor, checks its outcome against the rules that
/// [`rule_of`] states, and counts it as [`count_call`] states: the call
/// fails outside the domain exactly where a rule of the domain or of the
/// degree applies; otherwise it is kept as the call node of its arguments
/// where no rule applies, and rewritten where one does, or where the
/// principal root of a number of a literal degree reduces it.
fn call_of(
    function: usize,
    arguments: &[Term],
    context: &mut Context,
    tally: &mut Tally,
) -> kalyx::Result<Term> {
    tally.add(FUNCTION_CALLS[function], 1);
    let (name, _) = FUNCTIONS[function];
    let rule = rule_of(function, arguments);
    let rejects = matches!(
        rule,
        Some("an argument outside the domain" | "a degree outside the domain of rootn")
    );
    let text = || format!("{name}({})", list_text(arguments));
    let result = match Term::call(name, arguments, context) {
        Ok(result) => result,
        Err(error) => {
            assert!(
                rejects && failure_of(&error) == Failure::OutsideDomain,
                "the call {} failed with {:?}, while the rule that applies is {rule:?}",
                text(),
                error.kind()
            );
            tally.add("calls rejected outside their domain", 1);
            return Err(error);
        }
    };
    assert!(
        !rejects,
        "the call {} is built, while {rule:?} rejects it",
        text()
    );
    if kept(&result, function, arguments) {
        assert!(
            rule.is_none(),
            "the call {} is kept as it is, while {rule:?} applies to it",
            text()
        );
    } else {
        let principal_root = (name == "sqrt" || name == "rootn")
            && arguments[0].as_number().is_some()
            && (name == "sqrt" || arguments[1].as_number().is_some());
        assert!(
            rule.is_some() || principal_root,
            "the call {} is rewritten to {}, while no rule applies to it",
            text(),
            render(&result)
        );
    }
    count_call(function, arguments, &result, tally);
    Ok(result)
}

/// Counts a call that the call constructor built: kept as the call node of
/// its arguments or rewritten by a rule, with a negative first argument,
/// and a root of a literal degree.
fn count_call(function: usize, arguments: &[Term], result: &Term, tally: &mut Tally) {
    tally.add(
        if kept(result, function, arguments) {
            "calls kept as call nodes"
        } else {
            "calls that a rule rewrote"
        },
        1,
    );
    if arguments.first().is_some_and(negative) {
        tally.add("calls with a negative argument", 1);
    }
    if root_degree(result).is_some() {
        tally.add("roots of a literal degree", 1);
    }
}

/// Counts a power of a root of a literal degree $n$ at an exponent of $n$ or
/// more, and a power of $i$ at an exponent other than 0 and 1.
fn count_power(base: &Term, exponent: i64, tally: &mut Tally) {
    if root_degree(base).is_some_and(|degree| exponent >= degree) {
        tally.add("powers and products of roots at or above their degree", 1);
    }
    if base.as_constant() == Some("i") && exponent != 0 && exponent != 1 {
        tally.add("powers and products of i", 1);
    }
}

/// Counts the operands of a product that hold one root of a literal degree
/// $n$ with positive exponents adding up to $n$ or more, in two or more
/// operands, and the products of two or more operands that hold $i$.
fn count_product(operands: &[Term], tally: &mut Tally) {
    let mut roots: Vec<(Term, i64, usize)> = Vec::new();
    let mut units = 0;
    for operand in operands {
        let (base, exponent) = match operand.as_power() {
            Some((base, exponent)) => (base.clone(), exponent),
            None => (operand.clone(), 1),
        };
        if root_degree(&base).is_some() && exponent > 0 {
            match roots.iter_mut().find(|entry| same(&entry.0, &base)) {
                Some(entry) => {
                    entry.1 += exponent;
                    entry.2 += 1;
                }
                None => roots.push((base, exponent, 1)),
            }
        }
        let holds_unit = |term: &Term| term.as_constant() == Some("i");
        let unit = holds_unit(operand)
            || operand
                .as_product()
                .is_some_and(|(_, factors)| factors.iter().any(holds_unit));
        if unit {
            units += 1;
        }
    }
    let reaches = roots.iter().any(|(base, total, count)| {
        *count >= 2 && root_degree(base).is_some_and(|degree| *total >= degree)
    });
    if reaches {
        tally.add("powers and products of roots at or above their degree", 1);
    }
    if units >= 2 {
        tally.add("powers and products of i", 1);
    }
}

/// Joins `terms` in a random order and a random grouping: a sum of the sums
/// of consecutive runs, or a product of their products, with now and then a
/// sum or a product of a single term.
fn combine(
    mut terms: Vec<Term>,
    join: Join,
    random: &mut SplitMix64,
    context: &mut Context,
    tally: &mut Tally,
) -> kalyx::Result<Term> {
    random.shuffle(&mut terms);
    if terms.len() < 2 || random.chance(1, 4) {
        return join.apply(&terms, context, tally);
    }
    // Two or more runs, so that each run is shorter than `terms`.
    let cut = 1 + random.index(terms.len() - 1);
    let mut runs: Vec<Vec<Term>> = Vec::new();
    let mut run = Vec::new();
    for (position, term) in terms.into_iter().enumerate() {
        if position == cut || (position > 0 && random.chance(1, 3)) {
            runs.push(std::mem::take(&mut run));
        }
        run.push(term);
    }
    runs.push(run);
    let mut parts = Vec::with_capacity(runs.len());
    for mut run in runs {
        let part = if run.len() == 1 && random.chance(3, 4) {
            run.pop().expect("a run of one term")
        } else {
            combine(run, join, random, context, tally)?
        };
        parts.push(part);
    }
    join.apply(&parts, context, tally)
}

/// Builds `expression` through the public constructors with a random order
/// and grouping of the operands of every sum and product, and with each
/// negation, difference and quotient built either by its method or by the
/// product, sum or power that defines it.
fn realize(
    expression: &Expression,
    random: &mut SplitMix64,
    context: &mut Context,
    tally: &mut Tally,
) -> kalyx::Result<Term> {
    match expression {
        Expression::Number(..) | Expression::Symbol(_) | Expression::Constant(_) => {
            build(expression, context, tally)
        }
        Expression::Call(function, parts) => {
            let terms = realize_all(parts, random, context, tally)?;
            let result = call_of(*function, &terms, context, tally)?;
            assert_keeps_negative_bases(&terms, &result);
            tally.add("constructors checked for N", 1);
            Ok(result)
        }
        Expression::Sum(parts) => {
            let terms = realize_all(parts, random, context, tally)?;
            combine(terms, Join::Sum, random, context, tally)
        }
        Expression::Product(parts) => {
            let terms = realize_all(parts, random, context, tally)?;
            combine(terms, Join::Product, random, context, tally)
        }
        Expression::Power(base, exponent) => {
            let base = realize(base, random, context, tally)?;
            count_scaled_base(&base, *exponent, tally);
            count_power(&base, *exponent, tally);
            base.power(*exponent, context)
        }
        Expression::Negation(operand) => {
            let operand = realize(operand, random, context, tally)?;
            count_negated_sum(&operand, tally);
            let minus_one = number(-1, 1, context)?;
            match random.below(3) {
                0 => operand.negate(context),
                1 => Term::product(&[minus_one, operand], context),
                _ => Term::product(&[operand, minus_one], context),
            }
        }
        Expression::Difference(left, right) => {
            let left = realize(left, random, context, tally)?;
            let right = realize(right, random, context, tally)?;
            match random.below(3) {
                0 => left.subtract(&right, context),
                1 => {
                    let negated = right.negate(context)?;
                    combine(vec![left, negated], Join::Sum, random, context, tally)
                }
                _ => {
                    let minus_one = number(-1, 1, context)?;
                    let negated = Term::product(&[right, minus_one], context)?;
                    combine(vec![left, negated], Join::Sum, random, context, tally)
                }
            }
        }
        Expression::Quotient(left, right) => {
            let left = realize(left, random, context, tally)?;
            let right = realize(right, random, context, tally)?;
            if random.chance(1, 2) {
                left.divide(&right, context)
            } else {
                let inverse = right.power(-1, context)?;
                combine(vec![left, inverse], Join::Product, random, context, tally)
            }
        }
    }
}

fn realize_all(
    parts: &[Expression],
    random: &mut SplitMix64,
    context: &mut Context,
    tally: &mut Tally,
) -> kalyx::Result<Vec<Term>> {
    let mut terms = Vec::with_capacity(parts.len());
    for part in parts {
        terms.push(realize(part, random, context, tally)?);
    }
    Ok(terms)
}

/// [`build`] with the signature of a [`Construction`].
fn plain(
    expression: &Expression,
    _random: &mut SplitMix64,
    context: &mut Context,
    tally: &mut Tally,
) -> kalyx::Result<Term> {
    build(expression, context, tally)
}

/// A way to build an input: [`plain`] or [`realize`].
type Construction =
    fn(&Expression, &mut SplitMix64, &mut Context, &mut Tally) -> kalyx::Result<Term>;

/// Draws an input from `generate` and builds it with `construct`. An input
/// that fails is checked as [`check_failure`] states and drawn again.
fn draw(
    case: &mut Case,
    tally: &mut Tally,
    generate: fn(&mut SplitMix64) -> Expression,
    construct: Construction,
) -> (Expression, Term, Vec<Point>) {
    for _ in 0..ATTEMPTS {
        let input = generate(&mut case.random);
        case.note(&input);
        let points = points(&mut case.random);
        match construct(&input, &mut case.random, &mut case.context, tally) {
            Ok(term) => {
                tally.add("nodes of the terms", term.size());
                return (input, term, points);
            }
            Err(error) => {
                let failure = failure_of(&error);
                check_failure(failure, &input, &points, &mut case.context, tally);
                case.drawn_again(failure, tally);
            }
        }
    }
    panic!("none of {ATTEMPTS} inputs was built");
}

/// The two failures that the inputs of the generator may meet.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Failure {
    /// `Fault(DivisionByZero)`.
    DivisionByZero,
    /// `Fault(OutsideDomain)`, from the call constructor.
    OutsideDomain,
}

/// The failure of `error`, which must be a division by zero or an argument
/// outside the domain of a call: the generator writes no unknown name, no
/// wrong number of arguments and no degree beyond `max_exponent`.
fn failure_of(error: &Error) -> Failure {
    match error.kind() {
        ErrorKind::Fault(FaultKind::DivisionByZero) => Failure::DivisionByZero,
        ErrorKind::Fault(FaultKind::OutsideDomain) => Failure::OutsideDomain,
        _ => panic!("an input failed with another error: {error}"),
    }
}

/// Checks an input that failed with `failure`. A division by zero of an
/// input that the model values exactly leaves it undefined at every sample
/// point; one that a rule of calls may have caused, such as a divisor
/// $\sin 0$, which the rule makes 0 while the model values the call as an
/// atom, is counted apart. An argument outside the domain comes from a
/// call of the input.
fn check_failure(
    failure: Failure,
    input: &Expression,
    points: &[Point],
    context: &mut Context,
    tally: &mut Tally,
) {
    match failure {
        Failure::DivisionByZero => {
            if exact(input, context) {
                assert_undefined(input, points);
                tally.add("divisions by zero of valued inputs", 1);
            } else {
                tally.add("divisions by zero of inputs that are not valued", 1);
            }
        }
        Failure::OutsideDomain => assert!(
            holds(input, is_call),
            "an input without calls failed outside the domain of a call"
        ),
    }
}

fn assert_division_by_zero(error: &Error) {
    assert_eq!(
        error.kind(),
        ErrorKind::Fault(FaultKind::DivisionByZero),
        "an input failed with another error: {error}"
    );
}

// ---------------------------------------------------------------------------
// The model

/// A sample point: the values of `x`, `y` and `z`; the value of $\pi$, never
/// 0; and, for each function of [`FUNCTIONS`], the coefficients $a_0$,
/// $a_1$, $a_2$ and $a_3$ of the polynomial
/// $a_0 + a_1 u + a_2 u^2 + a_3 v$ that values its calls at their first
/// argument $u$ and their second argument $v$, if any.
struct Point {
    symbols: [Complex; 3],
    pi: Complex,
    calls: Vec<[Complex; 4]>,
}

fn points(random: &mut SplitMix64) -> Vec<Point> {
    let mut list = Vec::with_capacity(POINTS);
    for _ in 0..POINTS {
        let symbols = [value(random), value(random), value(random)];
        let (numerator, denominator) = random.pick(&PI_VALUES);
        let pi = Complex::real(&Fraction::new(numerator, denominator));
        let mut calls = Vec::with_capacity(FUNCTIONS.len());
        for _ in FUNCTIONS {
            calls.push(call_coefficients(random));
        }
        list.push(Point { symbols, pi, calls });
    }
    list
}

/// The value of a symbol: three times in four a rational of [`VALUES`], 0
/// among them, and otherwise a Gaussian rational of [`COMPLEX_VALUES`] that
/// is not real.
fn value(random: &mut SplitMix64) -> Complex {
    if random.chance(3, 4) {
        let (numerator, denominator) = random.pick(&VALUES);
        Complex::real(&Fraction::new(numerator, denominator))
    } else {
        Complex::of_parts(random.pick(&COMPLEX_VALUES))
    }
}

/// The coefficients of the polynomial of one function at one point; the
/// linear one is never 0, so that the value of a call depends on its first
/// argument.
fn call_coefficients(random: &mut SplitMix64) -> [Complex; 4] {
    let linear = CALL_COEFFICIENTS[1 + random.index(CALL_COEFFICIENTS.len() - 1)];
    [
        Complex::of_parts(random.pick(&CALL_COEFFICIENTS)),
        Complex::of_parts(linear),
        Complex::of_parts(random.pick(&CALL_COEFFICIENTS)),
        Complex::of_parts(random.pick(&CALL_COEFFICIENTS)),
    ]
}

fn point_text(point: &Point) -> String {
    format!(
        "x = {}, y = {}, z = {}, pi = {}",
        point.symbols[0].text(),
        point.symbols[1].text(),
        point.symbols[2].text(),
        point.pi.text()
    )
}

/// The value of a call of `function` with the values `arguments` at
/// `point`: the polynomial of the function at that point, so that two calls
/// of one head whose arguments have equal values have one value.
fn call_value(function: usize, arguments: &[Complex], point: &Point) -> Complex {
    let [constant, linear, square, second] = &point.calls[function];
    let operand = &arguments[0];
    let mut total = constant
        .plus(&linear.times(operand))
        .plus(&square.times(&operand.times(operand)));
    if let Some(other) = arguments.get(1) {
        total = total.plus(&second.times(other));
    }
    total
}

/// The value of the constant `name` at `point`: $\pi$ by the point, and $i$
/// itself.
fn constant_value(name: &str, point: &Point) -> Complex {
    match name {
        "pi" => point.pi.clone(),
        "i" => Complex::unit(),
        other => panic!("a constant {other} that the generator does not use"),
    }
}

/// The value of an input at `point`, or `None` where it is undefined: the
/// evaluation is strict, so an undefined operand leaves every expression
/// around it undefined, a factor 0 and a call included, and $0^0 = 1$.
fn evaluate(expression: &Expression, point: &Point) -> Option<Complex> {
    match expression {
        Expression::Number(numerator, denominator) => {
            Some(Complex::real(&Fraction::new(*numerator, *denominator)))
        }
        Expression::Symbol(index) => Some(point.symbols[*index].clone()),
        Expression::Constant(index) => Some(constant_value(CONSTANTS[*index], point)),
        Expression::Call(function, arguments) => {
            let mut values = Vec::with_capacity(arguments.len());
            for argument in arguments {
                values.push(evaluate(argument, point)?);
            }
            Some(call_value(*function, &values, point))
        }
        Expression::Sum(parts) => {
            let mut total = Complex::integer(0);
            for part in parts {
                total = total.plus(&evaluate(part, point)?);
            }
            Some(total)
        }
        Expression::Product(parts) => {
            let mut total = Complex::integer(1);
            for part in parts {
                total = total.times(&evaluate(part, point)?);
            }
            Some(total)
        }
        Expression::Power(base, exponent) => evaluate(base, point)?.power(*exponent),
        Expression::Negation(operand) => Some(evaluate(operand, point)?.negated()),
        Expression::Difference(left, right) => {
            let left = evaluate(left, point)?;
            let right = evaluate(right, point)?;
            Some(left.plus(&right.negated()))
        }
        Expression::Quotient(left, right) => {
            let left = evaluate(left, point)?;
            let right = evaluate(right, point)?;
            Some(left.times(&right.inverse()?))
        }
    }
}

/// The value of a canonical term at `point`, read through its accessors, or
/// `None` where it is undefined, with the same strict rules: a call by the
/// position of its head in [`FUNCTIONS`] and the values of its arguments.
fn evaluate_term(term: &Term, point: &Point) -> Option<Complex> {
    match term.kind() {
        TermKind::Number => Some(Complex::real(&Fraction::of(
            term.as_number().expect("a number"),
        ))),
        TermKind::Constant => Some(constant_value(
            term.as_constant().expect("a constant"),
            point,
        )),
        TermKind::Symbol => {
            let name = term.as_symbol().expect("a symbol");
            let index = NAMES
                .iter()
                .position(|candidate| *candidate == name)
                .unwrap_or_else(|| panic!("a symbol {name} that the generator does not use"));
            Some(point.symbols[index].clone())
        }
        TermKind::Call => {
            let function = function_of(term);
            let mut values = Vec::with_capacity(term.children().len());
            for argument in term.children() {
                values.push(evaluate_term(argument, point)?);
            }
            Some(call_value(function, &values, point))
        }
        TermKind::Power => {
            let (base, exponent) = term.as_power().expect("a power");
            evaluate_term(base, point)?.power(exponent)
        }
        TermKind::Product => {
            let (coefficient, factors) = term.as_product().expect("a product");
            let mut total = Complex::real(&Fraction::of(coefficient));
            for factor in factors {
                total = total.times(&evaluate_term(factor, point)?);
            }
            Some(total)
        }
        TermKind::Sum => {
            let (constant, coefficients, cores) = term.as_sum().expect("a sum");
            assert_eq!(coefficients.len(), cores.len(), "a sum {}", render(term));
            let mut total = Complex::real(&Fraction::of(constant));
            for (coefficient, core) in coefficients.iter().zip(cores) {
                let value = evaluate_term(core, point)?;
                total = total.plus(&Complex::real(&Fraction::of(coefficient)).times(&value));
            }
            Some(total)
        }
        other => panic!("a term of kind {other:?}"),
    }
}

/// The position in [`FUNCTIONS`] of the head of the call `term`.
fn function_of(term: &Term) -> usize {
    let name = term.as_call().expect("a call");
    FUNCTIONS
        .iter()
        .position(|(candidate, _)| *candidate == name)
        .unwrap_or_else(|| panic!("a call of {name}, which is not a registered function"))
}

/// Asserts that `term` agrees with `input` at every point: equal where the
/// input is defined, and undefined where the input is undefined.
fn agree(input: &Expression, term: &Term, points: &[Point], tally: &mut Tally) {
    for point in points {
        match (evaluate(input, point), evaluate_term(term, point)) {
            (Some(expected), Some(actual)) => {
                assert!(
                    expected.equals(&actual),
                    "at {}, the input is {} but the term {} is {}",
                    point_text(point),
                    expected.text(),
                    render(term),
                    actual.text()
                );
                tally.add("defined points", 1);
            }
            (None, None) => tally.add("undefined points", 1),
            (None, Some(actual)) => panic!(
                "at {}, the input is undefined but the term {} is {}",
                point_text(point),
                render(term),
                actual.text()
            ),
            (Some(expected), None) => panic!(
                "at {}, the input is {} but the term {} is undefined",
                point_text(point),
                expected.text(),
                render(term)
            ),
        }
    }
}

/// Asserts that `input`, whose construction failed with a division by
/// zero, is undefined at every point.
fn assert_undefined(input: &Expression, points: &[Point]) {
    for point in points {
        if let Some(value) = evaluate(input, point) {
            panic!(
                "the input failed with a division by zero, but at {} it is {}",
                point_text(point),
                value.text()
            );
        }
    }
}

/// Whether the model values `input` exactly: every call in it, built
/// through the call constructor from its canonical arguments, is the call
/// node of its head over those arguments, which no rule rewrote or
/// rejected, and none of them is a root, `sqrt` or `rootn`, whose powers the
/// term core reduces. The constants are exact as the model values them. A
/// call whose arguments fail to build is judged by the calls inside them,
/// whose failure leaves the call undefined.
fn exact(input: &Expression, context: &mut Context) -> bool {
    let mut stack = vec![input];
    while let Some(node) = stack.pop() {
        if let Expression::Call(function, arguments) = node {
            if *function == SQRT || *function == ROOTN {
                return false;
            }
            let mut scratch = Tally::default();
            if let Ok(built) = build_all(arguments, context, &mut scratch) {
                match Term::call(FUNCTIONS[*function].0, &built, context) {
                    Ok(term) if kept(&term, *function, &built) => {}
                    _ => return false,
                }
            }
        }
        stack.extend(node.children());
    }
    true
}

/// Whether `expression` or one of its subexpressions passes `test`.
fn holds(expression: &Expression, test: fn(&Expression) -> bool) -> bool {
    test(expression)
        || expression
            .children()
            .into_iter()
            .any(|child| holds(child, test))
}

fn is_call(expression: &Expression) -> bool {
    matches!(expression, Expression::Call(..))
}

/// Values `input` and `term` at `points`, as [`agree`] states, when the
/// model values the input exactly, and counts what the valued input holds;
/// otherwise counts an input that only the structural checks see.
fn agree_when_exact(
    input: &Expression,
    term: &Term,
    points: &[Point],
    context: &mut Context,
    tally: &mut Tally,
) {
    if !exact(input, context) {
        tally.add("inputs checked by structure only", 1);
        return;
    }
    tally.add("inputs valued over Q(i)", 1);
    if holds(input, is_call) {
        tally.add("valued inputs with calls", 1);
    }
    if holds(
        input,
        |expression| matches!(expression, Expression::Constant(index) if *index == PI),
    ) {
        tally.add("valued inputs with pi", 1);
    }
    if holds(
        input,
        |expression| matches!(expression, Expression::Constant(index) if *index == I),
    ) {
        tally.add("valued inputs with i", 1);
    }
    agree(input, term, points, tally);
}

// ---------------------------------------------------------------------------
// Structure, read through the accessors

/// Whether `left` and `right` have the same structure.
fn same(left: &Term, right: &Term) -> bool {
    if left.kind() != right.kind() {
        return false;
    }
    match left.kind() {
        TermKind::Number => left.as_number() == right.as_number(),
        TermKind::Constant => left.as_constant() == right.as_constant(),
        TermKind::Symbol => left.as_symbol() == right.as_symbol(),
        TermKind::Call => {
            left.as_call() == right.as_call() && same_list(left.children(), right.children())
        }
        TermKind::Power => match (left.as_power(), right.as_power()) {
            (Some((base, exponent)), Some((other_base, other_exponent))) => {
                exponent == other_exponent && same(base, other_base)
            }
            _ => false,
        },
        TermKind::Product => match (left.as_product(), right.as_product()) {
            (Some((coefficient, factors)), Some((other_coefficient, other_factors))) => {
                coefficient == other_coefficient && same_list(factors, other_factors)
            }
            _ => false,
        },
        TermKind::Sum => match (left.as_sum(), right.as_sum()) {
            (
                Some((constant, coefficients, cores)),
                Some((other_constant, other_coefficients, other_cores)),
            ) => {
                constant == other_constant
                    && coefficients == other_coefficients
                    && same_list(cores, other_cores)
            }
            _ => false,
        },
        other => panic!("a term of kind {other:?}"),
    }
}

fn same_list(left: &[Term], right: &[Term]) -> bool {
    left.len() == right.len()
        && left
            .iter()
            .zip(right)
            .all(|(term, other)| same(term, other))
}

/// The rank of the kind of `term` in the total order, from the table of the
/// contract.
fn rank(term: &Term) -> u8 {
    match term.kind() {
        TermKind::Number => 0,
        TermKind::Constant => 1,
        TermKind::Symbol => 2,
        TermKind::Call => 3,
        TermKind::Power => 4,
        TermKind::Product => 5,
        TermKind::Sum => 6,
        other => panic!("a term of kind {other:?}"),
    }
}

/// The total order of the contract, written here: by rank, then numbers by
/// value, constants and symbols by the bytes of their names, calls by the
/// bytes of their head names, then their arguments one by one and then the
/// number of arguments, powers by base and then exponent, products by their
/// factors one by one, the number of factors and then the coefficient, and
/// sums by their monomials one by one (core, then coefficient), the number
/// of monomials and then the constant. Every call that `Term::call` builds
/// has the class `Registered`, so the class, which the order takes after the
/// head name, never decides here.
fn order(left: &Term, right: &Term) -> Ordering {
    let ranks = rank(left).cmp(&rank(right));
    if ranks != Ordering::Equal {
        return ranks;
    }
    match left.kind() {
        TermKind::Number => rational_order(
            left.as_number().expect("a number"),
            right.as_number().expect("a number"),
        ),
        TermKind::Constant => {
            let name = left.as_constant().expect("a constant");
            let other = right.as_constant().expect("a constant");
            name.as_bytes().cmp(other.as_bytes())
        }
        TermKind::Symbol => {
            let name = left.as_symbol().expect("a symbol");
            let other = right.as_symbol().expect("a symbol");
            name.as_bytes().cmp(other.as_bytes())
        }
        TermKind::Call => {
            let head = left.as_call().expect("a call");
            let other = right.as_call().expect("a call");
            head.as_bytes()
                .cmp(other.as_bytes())
                .then_with(|| order_lists(left.children(), right.children()))
                .then(left.children().len().cmp(&right.children().len()))
        }
        TermKind::Power => {
            let (base, exponent) = left.as_power().expect("a power");
            let (other_base, other_exponent) = right.as_power().expect("a power");
            order(base, other_base).then(exponent.cmp(&other_exponent))
        }
        TermKind::Product => {
            let (coefficient, factors) = left.as_product().expect("a product");
            let (other_coefficient, other_factors) = right.as_product().expect("a product");
            order_lists(factors, other_factors)
                .then(factors.len().cmp(&other_factors.len()))
                .then_with(|| rational_order(coefficient, other_coefficient))
        }
        TermKind::Sum => {
            let (constant, coefficients, cores) = left.as_sum().expect("a sum");
            let (other_constant, other_coefficients, other_cores) = right.as_sum().expect("a sum");
            let monomials = cores.iter().zip(coefficients);
            let other_monomials = other_cores.iter().zip(other_coefficients);
            for ((core, coefficient), (other_core, other_coefficient)) in
                monomials.zip(other_monomials)
            {
                let step = order(core, other_core)
                    .then_with(|| rational_order(coefficient, other_coefficient));
                if step != Ordering::Equal {
                    return step;
                }
            }
            cores
                .len()
                .cmp(&other_cores.len())
                .then_with(|| rational_order(constant, other_constant))
        }
        other => panic!("a term of kind {other:?}"),
    }
}

fn order_lists(left: &[Term], right: &[Term]) -> Ordering {
    for (term, other) in left.iter().zip(right) {
        let step = order(term, other);
        if step != Ordering::Equal {
            return step;
        }
    }
    Ordering::Equal
}

fn rational_order(left: &Rational, right: &Rational) -> Ordering {
    Fraction::of(left).order(&Fraction::of(right))
}

/// The public order of `left` and `right`, which must be the order of the
/// contract written here.
fn compare(left: &Term, right: &Term, context: &mut Context) -> Ordering {
    let public = left.compare(right, context).unwrap();
    assert_eq!(
        public,
        order(left, right),
        "compare and the order of the contract differ on {} and {}",
        render(left),
        render(right)
    );
    public
}

/// Every node of `term`, a shared subterm once for each occurrence.
fn nodes(term: &Term) -> Vec<Term> {
    let mut list = Vec::new();
    let mut stack = vec![term.clone()];
    while let Some(node) = stack.pop() {
        stack.extend(node.children().iter().cloned());
        list.push(node);
    }
    list
}

/// The content of a sum, as the contract defines it: the coefficient of its
/// first monomial, in the stored order of its cores, whose coefficient is not
/// 0, or its constant when every monomial has the coefficient 0, as the
/// witness monomial does. [`check_shape`] asserts that it is never 0.
fn content(sum: &Term) -> Fraction {
    let (constant, coefficients, _) = sum.as_sum().expect("a sum");
    let first = coefficients
        .iter()
        .find(|coefficient| !coefficient.is_zero())
        .unwrap_or(constant);
    Fraction::of(first)
}

/// The content of `term` when it is a sum, and 1 for any other term, which a
/// product or a power takes as it is.
fn content_of(term: &Term) -> Fraction {
    if term.as_sum().is_some() {
        content(term)
    } else {
        Fraction::new(1, 1)
    }
}

/// Whether the sums `left` and `right` have the same cores in the same order,
/// and the constant and each coefficient of `left` times `left_scale` equal
/// those of `right` times `right_scale`; false when either is not a sum.
fn proportional(left: &Term, right: &Term, left_scale: &Fraction, right_scale: &Fraction) -> bool {
    let (
        Some((left_constant, left_coefficients, left_cores)),
        Some((right_constant, right_coefficients, right_cores)),
    ) = (left.as_sum(), right.as_sum())
    else {
        return false;
    };
    let scaled_equal = |left: &Rational, right: &Rational| {
        Fraction::of(left)
            .times(left_scale)
            .equals(&Fraction::of(right).times(right_scale))
    };
    same_list(left_cores, right_cores)
        && left_coefficients.len() == right_coefficients.len()
        && scaled_equal(left_constant, right_constant)
        && left_coefficients
            .iter()
            .zip(right_coefficients)
            .all(|(left, right)| scaled_equal(left, right))
}

/// Whether `result` is the sum `sum` scaled by `scale`: a sum over the cores
/// of `sum` in their order whose constant and coefficients are those of `sum`
/// times `scale`.
fn is_scaled(result: &Term, sum: &Term, scale: &Fraction) -> bool {
    proportional(result, sum, &Fraction::new(1, 1), scale)
}

/// Whether `candidate` is the primitive part $p = s / c$ of `sum`, a sum $s$
/// with the content $c$: $s$ is $p$ scaled by $c$, so $p$ has the cores of
/// $s$ and the content 1.
fn is_primitive_part(candidate: &Term, sum: &Term) -> bool {
    is_scaled(sum, candidate, &content(sum))
}

/// Whether `candidate` is how a product or a power takes `base`: the
/// primitive part of a sum, and any other term itself.
fn is_base_part(candidate: &Term, base: &Term) -> bool {
    if base.as_sum().is_some() {
        is_primitive_part(candidate, base)
    } else {
        same(candidate, base)
    }
}

/// Whether `left` and `right` have one primitive part: two sums over the
/// same cores whose parts divided by their contents are equal, or two other
/// terms of the same structure.
fn same_primitive(left: &Term, right: &Term) -> bool {
    match (left.as_sum(), right.as_sum()) {
        (Some(_), Some(_)) => proportional(left, right, &content(right), &content(left)),
        _ => same(left, right),
    }
}

/// $N(t)$: the bases of the powers with a negative exponent anywhere in
/// `term`, nested ones included, the arguments of calls among them, without
/// repetitions and without the constants, which are never 0. A base that is
/// a sum stands for its primitive part: [`contains`] compares sums by their
/// primitive parts, which this file computes from the accessors, so two
/// sums with one primitive part are one element.
fn negative_set(term: &Term) -> Vec<Term> {
    let mut bases: Vec<Term> = Vec::new();
    for node in nodes(term) {
        if let Some((base, exponent)) = node.as_power()
            && exponent < 0
            && base.kind() != TermKind::Constant
            && !contains(&bases, base)
        {
            bases.push(base.clone());
        }
    }
    bases
}

/// Whether `set`, a set of bases, holds `term`, a sum compared by its
/// primitive part.
fn contains(set: &[Term], term: &Term) -> bool {
    set.iter().any(|member| same_primitive(member, term))
}

/// $\max N$: the elements of `set` that do not occur with a negative exponent
/// inside another element.
fn maximal(set: &[Term]) -> Vec<Term> {
    let mut result = Vec::new();
    for candidate in set {
        let inside = set.iter().any(|other| {
            !same_primitive(other, candidate) && contains(&negative_set(other), candidate)
        });
        if !inside {
            result.push(candidate.clone());
        }
    }
    result
}

/// The key of a factor: its base and whether its exponent is negative. A
/// factor that is not a power is its own base with the exponent 1, a one
/// $(b^{-1})^0$ has the base $b^{-1}$ with a nonnegative exponent, and a
/// power of a constant has the key of the constant, whatever the sign of
/// its exponent.
fn key(factor: &Term) -> (Term, bool) {
    match factor.as_power() {
        Some((base, _)) if base.kind() == TermKind::Constant => (base.clone(), false),
        Some((base, exponent)) => (base.clone(), exponent < 0),
        None => (factor.clone(), false),
    }
}

/// The merge condition of a power of a power $(b^j)^k$: $jk < 0$, or
/// $j, k \ge 0$, or $j = 0$.
fn merges(j: i64, k: i64) -> bool {
    i128::from(j) * i128::from(k) < 0 || (j >= 0 && k >= 0) || j == 0
}

fn is_one_value(value: &Rational) -> bool {
    *value == Rational::from(1)
}

/// Whether `term` is the power `exponent` of `base`.
fn is_power_of(term: &Term, base: &Term, exponent: i64) -> bool {
    term.as_power()
        .is_some_and(|(inner, power)| power == exponent && same(inner, base))
}

/// Whether `term` is the power `exponent` of `base` as a power takes it: of
/// the primitive part of a sum, and of any other term itself.
fn is_power_of_part(term: &Term, base: &Term, exponent: i64) -> bool {
    term.as_power()
        .is_some_and(|(inner, power)| power == exponent && is_base_part(inner, base))
}

/// Whether `result` is $c^k p^k$ for `base`, a sum with the content $c$ and
/// the primitive part $p$, or a symbol with $c = 1$ and $p$ the symbol, and
/// the exponent $k$, with `scale` $= c^k$: the power $p^k$ itself when
/// $c^k = 1$, and otherwise the product of $c^k$ and the single factor $p^k$.
fn is_scaled_power(result: &Term, scale: &Fraction, base: &Term, exponent: i64) -> bool {
    if scale.is_one() {
        return is_power_of_part(result, base, exponent);
    }
    result.as_product().is_some_and(|(coefficient, factors)| {
        Fraction::of(coefficient).equals(scale)
            && factors.len() == 1
            && is_power_of_part(&factors[0], base, exponent)
    })
}

/// Whether `term` is the one $(b^{-1})^0$ of `base`.
fn is_one_of(term: &Term, base: &Term) -> bool {
    term.as_power()
        .is_some_and(|(inner, exponent)| exponent == 0 && is_power_of(inner, base, -1))
}

/// The base $b$ that a one $(b^{-1})^0$ keeps, or `None` for any other term.
fn one_base(term: &Term) -> Option<Term> {
    let (inner, exponent) = term.as_power()?;
    let (base, inverse) = inner.as_power()?;
    (exponent == 0 && inverse == -1).then(|| base.clone())
}

/// The ones $(b^{-1})^0$ among the nodes of `term`.
fn ones(term: &Term) -> Vec<Term> {
    let mut list = Vec::new();
    for node in nodes(term) {
        if one_base(&node).is_some() {
            list.push(node);
        }
    }
    list
}

/// The bases of a witness core, a reciprocal $b^{-1}$ or a product of
/// reciprocals with the coefficient 1, or `None` for any other core.
fn reciprocal_bases(core: &Term) -> Option<Vec<Term>> {
    if let Some((base, -1)) = core.as_power() {
        return Some(vec![base.clone()]);
    }
    let (coefficient, factors) = core.as_product()?;
    if !is_one_value(coefficient) || factors.len() < 2 {
        return None;
    }
    let mut bases = Vec::with_capacity(factors.len());
    for factor in factors {
        match factor.as_power() {
            Some((base, -1)) => bases.push(base.clone()),
            _ => return None,
        }
    }
    Some(bases)
}

fn is_identifier(name: &str) -> bool {
    let mut bytes = name.bytes();
    match bytes.next() {
        Some(first) if first.is_ascii_alphabetic() || first == b'_' => {
            bytes.all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
        }
        _ => false,
    }
}

/// A text of `term` for the messages of failed checks, read through the
/// accessors as `power(base, k)`, `product(c; [factors])`,
/// `sum(c; coefficient*core, ...)` and `name(arguments)`; it is not the
/// display grammar.
fn render(term: &Term) -> String {
    match term.kind() {
        TermKind::Number => term.as_number().expect("a number").to_string(),
        TermKind::Constant => term.as_constant().expect("a constant").to_string(),
        TermKind::Symbol => term.as_symbol().expect("a symbol").to_string(),
        TermKind::Call => {
            let arguments: Vec<String> = term.children().iter().map(render).collect();
            format!(
                "{}({})",
                term.as_call().expect("a call"),
                arguments.join(", ")
            )
        }
        TermKind::Power => {
            let (base, exponent) = term.as_power().expect("a power");
            format!("power({}, {exponent})", render(base))
        }
        TermKind::Product => {
            let (coefficient, factors) = term.as_product().expect("a product");
            format!("product({coefficient}; {})", list_text(factors))
        }
        TermKind::Sum => {
            let (constant, coefficients, cores) = term.as_sum().expect("a sum");
            let monomials: Vec<String> = coefficients
                .iter()
                .zip(cores)
                .map(|(coefficient, core)| format!("{coefficient}*{}", render(core)))
                .collect();
            format!("sum({constant}; {})", monomials.join(", "))
        }
        other => format!("{other:?}"),
    }
}

/// Whether `term` is the call node of `function` over `arguments`, which no
/// rule rewrote: its head is the name of the function and its arguments
/// are `arguments`, in their order.
fn kept(term: &Term, function: usize, arguments: &[Term]) -> bool {
    term.as_call() == Some(FUNCTIONS[function].0) && same_list(term.children(), arguments)
}

/// The literal degree $n$ of `term` when it is a root whose powers reduce:
/// a call of `sqrt`, of the degree 2, or of `rootn` whose degree is a
/// number that is an integer $n \ge 2$.
fn root_degree(term: &Term) -> Option<i64> {
    match (term.as_call()?, term.children()) {
        ("sqrt", [_]) => Some(2),
        ("rootn", [_, degree]) => {
            let value = degree.as_number()?;
            let degree = value.to_string().parse::<i64>().ok()?;
            (degree >= 2).then_some(degree)
        }
        _ => None,
    }
}

/// Whether `term` is negative in the sense of the parity of calls: a
/// negative number, a product with a negative coefficient, or a sum whose
/// content is negative.
fn negative(term: &Term) -> bool {
    if let Some(value) = term.as_number() {
        return value.is_negative();
    }
    if let Some((coefficient, _)) = term.as_product() {
        return coefficient.is_negative();
    }
    term.as_sum().is_some() && content(term).order(&Fraction::new(0, 1)) == Ordering::Less
}

/// The rational $c$ when `term` is $c \cdot$ `constant`: the constant
/// itself for $c = 1$, or a product of the coefficient $c$ and the single
/// factor `constant`, with the exponent 1.
fn multiple_of(term: &Term, constant: &str) -> Option<Rational> {
    if term.as_constant() == Some(constant) {
        return Some(Rational::from(1));
    }
    let (coefficient, factors) = term.as_product()?;
    match factors {
        [factor] if factor.as_constant() == Some(constant) => Some(coefficient.clone()),
        _ => None,
    }
}

/// The rule of the call constructor that rewrites or rejects the call of
/// `function` with the canonical `arguments`, written here from the steps of
/// the contract and the tables of the function registry, or `None` when
/// none applies: a degree of `rootn` outside its domain or a literal degree
/// 1 or 2, an argument outside the domain, the parities, the point values
/// at 0, 1, $-1$ and $i$, the quarter turns, the principal roots of 0, 1 and
/// of a negative number of the degree 2, the modulus and the absolute value
/// of an absolute value. The other principal roots of rationals, which
/// rewrite a root of a literal degree on a number only when the number is
/// a power, are not stated here: [`call_of`] allows them, and the
/// idempotence property rebuilds every call through the constructor.
fn rule_of(function: usize, arguments: &[Term]) -> Option<&'static str> {
    let (name, _) = FUNCTIONS[function];
    let operand = &arguments[0];
    let mut literal = name == "sqrt";
    if name == "rootn" {
        let degree = &arguments[1];
        if degree.kind() == TermKind::Constant {
            return Some("a degree outside the domain of rootn");
        }
        if let Some(value) = degree.as_number() {
            if !value.is_integer() || !value.is_positive() {
                return Some("a degree outside the domain of rootn");
            }
            if *value == Rational::from(1) || *value == Rational::from(2) {
                return Some("the literal degree 1 or 2 of rootn");
            }
            literal = true;
        }
    }
    let number = operand.as_number();
    let beyond_one = number.is_some_and(|value| {
        let value = Fraction::of(value);
        value.order(&Fraction::new(1, 1)) == Ordering::Greater
            || value.order(&Fraction::new(-1, 1)) == Ordering::Less
    });
    let imaginary = multiple_of(operand, "i").is_some_and(|c| !c.is_zero());
    let pi = multiple_of(operand, "pi");
    let half_turns = pi.as_ref().is_some_and(|q| {
        let denominator = q.denominator().to_string();
        denominator == "1" || denominator == "2"
    });
    let outside = match name {
        "log" => {
            number.is_some_and(Rational::is_zero)
                || operand.as_product().is_some_and(|(c, _)| c.is_zero())
        }
        "tan" => pi
            .as_ref()
            .is_some_and(|q| q.denominator().to_string() == "2"),
        "asin" | "acos" => beyond_one || imaginary,
        "atan" => imaginary,
        _ => false,
    };
    if outside {
        return Some("an argument outside the domain");
    }
    if SIGNED_FUNCTIONS.contains(&name) && negative(operand) {
        return Some("the parity");
    }
    let slot = match number {
        Some(value) if value.is_zero() => Some(0),
        Some(value) if *value == Rational::from(1) => Some(1),
        Some(value) if *value == Rational::from(-1) => Some(2),
        _ if operand.as_constant() == Some("i") => Some(3),
        _ => None,
    };
    let roots = name == "sqrt" || name == "rootn";
    if let Some(slot) = slot
        && POINT_VALUES[function][slot]
        && (literal || !roots)
    {
        return Some("a point value");
    }
    if QUARTER_TURN_FUNCTIONS.contains(&name) && half_turns {
        return Some("a quarter turn");
    }
    if name == "sqrt" && number.is_some_and(Rational::is_negative) {
        return Some("the principal root of a negative number");
    }
    if name == "abs" {
        if number.is_some() || pi.is_some() || multiple_of(operand, "i").is_some() {
            return Some("the modulus");
        }
        if operand.as_call() == Some("abs") {
            return Some("the absolute value of an absolute value");
        }
    }
    None
}

fn list_text(terms: &[Term]) -> String {
    let list: Vec<String> = terms.iter().map(render).collect();
    format!("[{}]", list.join(", "))
}

// ---------------------------------------------------------------------------
// Checks of the canonical forms

/// Asserts that `left` and `right` are one term: the same structure,
/// `compare` gives `Equal` both ways, `equals` holds, and the display bytes
/// are the same.
fn assert_same_term(left: &Term, right: &Term, context: &mut Context, what: &str) {
    assert!(
        same(left, right),
        "{what}: {} and {} differ in structure",
        render(left),
        render(right)
    );
    assert_eq!(
        left.compare(right, context).unwrap(),
        Ordering::Equal,
        "{what}: compare"
    );
    assert_eq!(
        right.compare(left, context).unwrap(),
        Ordering::Equal,
        "{what}: compare"
    );
    assert!(left.equals(right, context).unwrap(), "{what}: equals");
    let text = left.display(context).unwrap();
    let other = right.display(context).unwrap();
    assert_eq!(text.as_bytes(), other.as_bytes(), "{what}: display");
}

/// Asserts $N(o) \subseteq N(\mathrm{result})$ for every operand $o$, both
/// sets computed here.
fn assert_keeps_negative_bases(operands: &[Term], result: &Term) {
    let kept = negative_set(result);
    for operand in operands {
        for base in negative_set(operand) {
            assert!(
                contains(&kept, &base),
                "the base {} of the operand {} is not in N of the result {}",
                render(&base),
                render(operand),
                render(result)
            );
        }
    }
}

/// Asserts that `negative_bases` gives $N$ of `term` as computed here,
/// sorted strictly by `compare`, and that `has_negative_power` holds at
/// exactly the nodes whose $N$ is not empty.
fn assert_negative_bases(term: &Term, context: &mut Context) {
    let expected = negative_set(term);
    let listed = term.negative_bases(context).unwrap();
    assert_eq!(
        listed.len(),
        expected.len(),
        "negative_bases of {} gives {}, not {}",
        render(term),
        list_text(&listed),
        list_text(&expected)
    );
    for base in &listed {
        assert!(
            contains(&expected, base),
            "negative_bases of {} gives {}, which is not in N",
            render(term),
            render(base)
        );
    }
    for pair in listed.windows(2) {
        assert_eq!(
            compare(&pair[0], &pair[1], context),
            Ordering::Less,
            "negative_bases of {} is not sorted strictly",
            render(term)
        );
    }
    for node in nodes(term) {
        assert_eq!(
            node.has_negative_power(),
            !negative_set(&node).is_empty(),
            "has_negative_power of {}",
            render(&node)
        );
    }
}

/// Asserts that the bases of a witness do not occur with a negative exponent
/// inside one another.
fn assert_not_nested(bases: &[Term], text: &str) {
    for (index, base) in bases.iter().enumerate() {
        for (other_index, other) in bases.iter().enumerate() {
            assert!(
                index == other_index || !contains(&negative_set(other), base),
                "in {text}, the base {} occurs with a negative exponent inside {}",
                render(base),
                render(other)
            );
        }
    }
}

/// The elimination of 0 and 1 at every node of `term`: no exponent 1, the
/// exponent 0 only in a one $(b^{-1})^0$ whose base $b$ is not a constant,
/// no factor that is a number, no product with the coefficient 1 and a
/// single factor, only reciprocals of bases that are not constants with the
/// coefficient 0, no sum of fewer than two parts, no core that is a number,
/// and no monomial with the coefficient 0 but one witness monomial, whose
/// bases are not constants.
fn check_eliminated(term: &Term) {
    for node in nodes(term) {
        let text = render(&node);
        if let Some((_, exponent)) = node.as_power() {
            assert_ne!(exponent, 1, "the exponent 1 is left in {text}");
            assert!(
                exponent != 0 || one_base(&node).is_some(),
                "the exponent 0 is left in {text}, which is not a one"
            );
            assert!(
                one_base(&node).is_none_or(|base| base.kind() != TermKind::Constant),
                "the one {text} keeps a constant, which is never 0"
            );
        }
        if let Some((coefficient, factors)) = node.as_product() {
            assert!(!factors.is_empty(), "the product {text} has no factor");
            assert!(
                factors.len() > 1 || !is_one_value(coefficient),
                "the product {text} has the coefficient 1 and a single factor"
            );
            for factor in factors {
                assert!(
                    factor.as_number().is_none(),
                    "the product {text} has a number among its factors"
                );
                assert!(
                    !coefficient.is_zero() || is_power_of_exponent(factor, -1),
                    "the product {text} has the coefficient 0 and a factor that is not a reciprocal"
                );
                assert!(
                    !coefficient.is_zero()
                        || factor
                            .as_power()
                            .is_some_and(|(base, _)| base.kind() != TermKind::Constant),
                    "the product {text} has the coefficient 0 and a reciprocal of a constant"
                );
            }
        }
        if let Some((constant, coefficients, cores)) = node.as_sum() {
            let parts = cores.len() + usize::from(!constant.is_zero());
            assert!(parts >= 2, "the sum {text} has fewer than two parts");
            let mut witnesses = 0;
            for (coefficient, core) in coefficients.iter().zip(cores) {
                assert!(
                    core.as_number().is_none(),
                    "the sum {text} has a number among its cores"
                );
                if coefficient.is_zero() {
                    witnesses += 1;
                    let bases = reciprocal_bases(core);
                    assert!(
                        bases.is_some(),
                        "the sum {text} has a monomial with the coefficient 0 that is not a witness"
                    );
                    assert!(
                        bases
                            .unwrap_or_default()
                            .iter()
                            .all(|base| base.kind() != TermKind::Constant),
                        "the witness monomial of the sum {text} keeps a constant"
                    );
                }
            }
            assert!(
                witnesses <= 1,
                "the sum {text} has two monomials with the coefficient 0"
            );
        }
    }
}

fn is_power_of_exponent(term: &Term, exponent: i64) -> bool {
    term.as_power().is_some_and(|(_, power)| power == exponent)
}

/// The canonical shape of every node of `term`, as the contract lists it for
/// numbers, constants, symbols, calls, powers, products and sums, with the
/// elimination of 0 and 1: in particular, no core of a sum is a sum, every
/// sum that is a factor of a product or the base of a power is primitive,
/// with the content 1, no power has the base $i$, a power of a root of a
/// literal degree $n$ has an exponent below $n$, and a call has the head and
/// the arity of a registered function, and no rule of the call constructor
/// applies to it, as [`rule_of`] states.
fn check_shape(term: &Term) {
    check_eliminated(term);
    for node in nodes(term) {
        let text = render(&node);
        match node.kind() {
            TermKind::Number => {
                let value = node.as_number().expect("a number");
                assert!(
                    value.denominator().is_positive(),
                    "the number {text} has a denominator that is not positive"
                );
            }
            TermKind::Constant => {
                let name = node.as_constant().expect("a constant");
                assert!(
                    CONSTANTS.contains(&name),
                    "the constant {text} is not a named constant"
                );
            }
            TermKind::Symbol => {
                let name = node.as_symbol().expect("a symbol");
                assert!(
                    is_identifier(name) && !RESERVED.contains(&name),
                    "the symbol {text} is not a valid name"
                );
            }
            TermKind::Call => {
                let function = function_of(&node);
                assert_eq!(
                    node.children().len(),
                    FUNCTIONS[function].1,
                    "the call {text} does not have the arity of its function"
                );
                if let Some(rule) = rule_of(function, node.children()) {
                    panic!("the call {text} is not canonical: {rule} applies to it");
                }
            }
            TermKind::Power => {
                let (base, exponent) = node.as_power().expect("a power");
                assert_ne!(
                    base.as_constant(),
                    Some("i"),
                    "the power {text} has the base i, whose powers reduce"
                );
                if let Some(degree) = root_degree(base) {
                    assert!(
                        exponent < degree,
                        "the power {text} of a root of the degree {degree} is not below it"
                    );
                }
                assert!(
                    !matches!(base.kind(), TermKind::Number | TermKind::Product),
                    "the power {text} has a number or a product as its base"
                );
                if base.as_sum().is_some() {
                    assert!(
                        content(base).is_one(),
                        "the power {text} has a sum base whose content is {}, not 1",
                        content(base).text()
                    );
                }
                if let Some((_, inner)) = base.as_power() {
                    assert!(
                        !merges(inner, exponent),
                        "the power of a power {text} meets the merge condition"
                    );
                }
            }
            TermKind::Product => check_product_shape(&node, &text),
            TermKind::Sum => check_sum_shape(&node, &text),
            other => panic!("a term of kind {other:?}"),
        }
    }
}

fn check_product_shape(node: &Term, text: &str) {
    let (coefficient, factors) = node.as_product().expect("a product");
    for factor in factors {
        assert!(
            factor.as_product().is_none(),
            "the product {text} has a product among its factors"
        );
        if factor.as_sum().is_some() {
            assert!(
                content(factor).is_one(),
                "the product {text} has a sum factor whose content is {}, not 1",
                content(factor).text()
            );
        }
    }
    assert!(
        factors.len() > 1 || factors.iter().all(|factor| factor.as_sum().is_none()),
        "the product {text} is a number times a single sum, which it does not scale"
    );
    for pair in factors.windows(2) {
        let (base, negative) = key(&pair[0]);
        let (other_base, other_negative) = key(&pair[1]);
        assert_eq!(
            order(&base, &other_base).then(negative.cmp(&other_negative)),
            Ordering::Less,
            "the keys of the factors of {text} do not increase strictly"
        );
    }
    if coefficient.is_zero() {
        let mut bases = Vec::with_capacity(factors.len());
        for factor in factors {
            let (base, _) = factor.as_power().expect("a reciprocal");
            bases.push(base.clone());
        }
        assert_not_nested(&bases, text);
        return;
    }
    for (index, factor) in factors.iter().enumerate() {
        let Some(kept) = one_base(factor) else {
            continue;
        };
        for (other_index, other) in factors.iter().enumerate() {
            assert!(
                index == other_index || !contains(&negative_set(other), &kept),
                "the one {} of {text} keeps a base that the factor {} holds",
                render(factor),
                render(other)
            );
        }
    }
}

fn check_sum_shape(node: &Term, text: &str) {
    let (_, coefficients, cores) = node.as_sum().expect("a sum");
    assert_eq!(coefficients.len(), cores.len(), "the sum {text}");
    assert!(!content(node).is_zero(), "the sum {text} has the content 0");
    for pair in cores.windows(2) {
        assert_eq!(
            order(&pair[0], &pair[1]),
            Ordering::Less,
            "the cores of {text} do not increase strictly"
        );
    }
    for (index, (coefficient, core)) in coefficients.iter().zip(cores).enumerate() {
        if let Some((inner, _)) = core.as_product() {
            assert!(
                is_one_value(inner),
                "the sum {text} has a product core with a coefficient other than 1"
            );
        }
        assert!(
            core.as_sum().is_none(),
            "the sum {text} has a sum among its cores"
        );
        if coefficient.is_zero() {
            let bases = reciprocal_bases(core).expect("a witness core");
            assert_not_nested(&bases, text);
            for (other_index, other) in cores.iter().enumerate() {
                for base in &bases {
                    assert!(
                        index == other_index || !contains(&negative_set(other), base),
                        "the witness of {text} keeps the base {}, which the core {} holds",
                        render(base),
                        render(other)
                    );
                }
            }
        }
    }
}

/// Asserts that `result` is the ones $(b^{-1})^0$ of `bases`: the number 1
/// for none, the one itself for a single base, and otherwise their product
/// with the coefficient 1.
fn assert_ones(result: &Term, bases: &[Term], what: &str) {
    let kept = match bases {
        [] => result.as_number().is_some_and(is_one_value),
        [base] => is_one_of(result, base),
        _ => result.as_product().is_some_and(|(coefficient, factors)| {
            is_one_value(coefficient)
                && factors.len() == bases.len()
                && factors
                    .iter()
                    .all(|factor| bases.iter().any(|base| is_one_of(factor, base)))
        }),
    };
    assert!(
        kept,
        "{what} is {}, not the ones of {}",
        render(result),
        list_text(bases)
    );
}

/// Asserts that `result` is the zero witness of `bases`, the number 0 for
/// none and otherwise the product of their reciprocals with the coefficient
/// 0.
fn assert_zero_witness(result: &Term, bases: &[Term], what: &str) {
    let kept = match bases {
        [] => result.as_number().is_some_and(Rational::is_zero),
        _ => result.as_product().is_some_and(|(coefficient, factors)| {
            coefficient.is_zero()
                && factors.len() == bases.len()
                && factors
                    .iter()
                    .all(|factor| bases.iter().any(|base| is_power_of(factor, base, -1)))
        }),
    };
    assert!(
        kept,
        "{what} is {}, not the zero witness of {}",
        render(result),
        list_text(bases)
    );
}

/// Asserts that a shape on a symbol or a sum `base` is kept as written, a
/// sum $b = c \cdot p$ by its content $c$ and its primitive part $p$, and a
/// symbol $b$ as itself, with $c = 1$ and $p = b$: $b^2 \cdot b^{-1}$ as the
/// two factors $p^2$ and $p^{-1}$ with the coefficient $c$, $b \cdot b^{-1}$
/// as the two factors $p$ and $p^{-1}$ with the coefficient 1,
/// $0 \cdot b^{-1}$ as the zero witness $0 \cdot p^{-1}$, and $(b^{-1})^0$
/// as the one $(p^{-1})^0$.
fn assert_kept_as_written(term: &Term, shape: Shape, base: &Term) {
    // A product with the coefficient `scale` whose factors are, in this
    // order, the base as a product takes it for `None` and its power `k`
    // for `Some(k)`.
    let product_of = |scale: &Fraction, expected: &[Option<i64>]| {
        term.as_product().is_some_and(|(coefficient, factors)| {
            Fraction::of(coefficient).equals(scale)
                && factors.len() == expected.len()
                && factors
                    .iter()
                    .zip(expected)
                    .all(|(factor, power)| match power {
                        Some(exponent) => is_power_of_part(factor, base, *exponent),
                        None => is_base_part(factor, base),
                    })
        })
    };
    let kept = match shape {
        Shape::SquareTimesInverse => product_of(&content_of(base), &[Some(2), Some(-1)]),
        Shape::BaseTimesInverse => product_of(&Fraction::new(1, 1), &[None, Some(-1)]),
        Shape::ZeroTimesInverse => product_of(&Fraction::new(0, 1), &[Some(-1)]),
        Shape::InverseToTheZero => term
            .as_power()
            .is_some_and(|(inner, exponent)| exponent == 0 && is_power_of_part(inner, base, -1)),
    };
    assert!(
        kept,
        "{} on the base {} gives {}, which is not kept as written",
        shape.name(),
        render(base),
        render(term)
    );
}

/// Asserts that `result` is the sum `sum` scaled by `scale`, a number other
/// than 0 and 1: a sum over the cores of `sum` in their order, whose constant
/// and coefficients are those of `sum` times `scale`.
fn assert_scaled(result: &Term, sum: &Term, scale: &Fraction, what: &str) {
    assert!(
        is_scaled(result, sum, scale),
        "{what}: {} times {} is {}, not the scaled sum",
        scale.text(),
        render(sum),
        render(result)
    );
}

/// What the contract makes of a power, worked out here from its base.
enum Expected {
    /// `Fault(DivisionByZero)`.
    DivisionByZero,
    /// The number of this value.
    Value(Fraction),
    /// This term.
    Same(Term),
    /// The ones $(b^{-1})^0$ of these bases, as [`assert_ones`] states.
    Ones(Vec<Term>),
    /// The power node of this base and exponent.
    Power(Term, i64),
    /// $c^k p^k$ for a sum with the content $c$ and the primitive part $p$:
    /// the value $c^k$, the sum and $k$, as [`is_scaled_power`] states.
    ScaledPower(Fraction, Term, i64),
    /// The product node of this coefficient and the single factor of this
    /// term, such as $(-1) \cdot i$.
    Scaled(Fraction, Term),
}

/// The power `base^exponent` by the rules of powers: a number strictly, the
/// exponent 1 the base, the exponent 0 the ones of $\max N$ of the base, a
/// product $c \prod f$ as the product of $c^k$ and the $f^k$, each checked
/// by [`other_power`], so that the powers of $i$ and of roots among the
/// factors return to the merging of the product, a sum $s = c \cdot p$ with
/// its content $c$ and its primitive part $p$ as $c^k p^k$, and any other
/// base by [`other_power`].
fn expected_power(
    base: &Term,
    exponent: i64,
    context: &mut Context,
    tally: &mut Tally,
) -> Expected {
    if let Some(value) = base.as_number() {
        tally.add("numeric bases", 1);
        return match Fraction::of(value).power(exponent) {
            Some(power) => Expected::Value(power),
            None => Expected::DivisionByZero,
        };
    }
    if exponent == 1 {
        tally.add("exponent 1", 1);
        return Expected::Same(base.clone());
    }
    if exponent == 0 {
        let bases = maximal(&negative_set(base));
        tally.add(
            if bases.is_empty() {
                "exponent 0 giving 1"
            } else {
                "exponent 0 giving ones"
            },
            1,
        );
        return Expected::Ones(bases);
    }
    if base.as_sum().is_some() {
        let content = content(base);
        let scale = content
            .power(exponent)
            .expect("the content of a sum is not 0");
        tally.add(
            if content.is_one() {
                "powers of sums whose content is 1"
            } else if scale.is_one() {
                "powers of sums whose content is not 1 but whose power is 1"
            } else {
                "powers of sums with a scaled power of the content"
            },
            1,
        );
        return Expected::ScaledPower(scale, base.clone(), exponent);
    }
    let Some((coefficient, factors)) = base.as_product() else {
        return other_power(base, exponent, context, tally);
    };
    if coefficient.is_zero() && exponent < 0 {
        tally.add("negative powers of products with the coefficient 0", 1);
        return Expected::DivisionByZero;
    }
    tally.add("powers of products", 1);
    let scalar = coefficient.power(exponent, context).unwrap();
    let mut parts = vec![Term::number(scalar, context).unwrap()];
    for factor in factors {
        let power = factor.power(exponent, context).unwrap();
        let what = format!("the factor {} to the power {exponent}", render(factor));
        let expected = other_power(factor, exponent, context, tally);
        assert_expected(&power, &expected, &what);
        parts.push(power);
    }
    Expected::Same(Term::product(&parts, context).unwrap())
}

/// The power of a base that is neither a number nor a product: while the
/// base is a power $b^j$ that meets the merge condition with the exponent
/// $k$, it becomes $b$ with the exponent $jk$; then the exponent 1 gives the
/// base, the exponent 0 the ones of $\max N$ of the base, a power of $i$
/// its reduction by $k \bmod 4$, a power of a root $\sqrt[n]{u}$ of a
/// literal degree $n$ with $k \ge n$ the product of $u^{\lfloor k/n \rfloor}$
/// and the power $k \bmod n$ of the root, built through the constructors,
/// and any other exponent a power node, a negative power of a root
/// included.
fn other_power(base: &Term, exponent: i64, context: &mut Context, tally: &mut Tally) -> Expected {
    let mut base = base.clone();
    let mut exponent = exponent;
    while let Some((inner, j)) = mergeable(&base, exponent) {
        exponent = j.checked_mul(exponent).expect("a small exponent");
        base = inner;
        tally.add("merged powers of powers", 1);
    }
    match exponent {
        1 => Expected::Same(base),
        0 => Expected::Ones(maximal(&negative_set(&base))),
        _ => {
            if base.as_constant() == Some("i") {
                tally.add("powers of i reduced modulo 4", 1);
                return unit_power(exponent, context);
            }
            if let Some(degree) = root_degree(&base) {
                if exponent >= degree {
                    tally.add("powers of roots reduced by their degree", 1);
                    let radicand = &base.children()[0];
                    let mut parts = vec![radicand.power(exponent / degree, context).unwrap()];
                    if exponent % degree != 0 {
                        parts.push(base.power(exponent % degree, context).unwrap());
                    }
                    return Expected::Same(Term::product(&parts, context).unwrap());
                }
                tally.add("powers of roots below their degree kept", 1);
            } else if base.kind() == TermKind::Call {
                tally.add("powers of calls", 1);
            }
            if base.as_constant() == Some("pi") {
                tally.add("powers of pi", 1);
            }
            if base.as_power().is_some() {
                tally.add("powers of powers kept apart", 1);
            }
            Expected::Power(base, exponent)
        }
    }
}

/// $i^k$ by $k \bmod 4$: the number 1, $i$, the number $-1$ or the product
/// $(-1) \cdot i$.
fn unit_power(exponent: i64, context: &mut Context) -> Expected {
    let unit = Term::constant("i", context).unwrap();
    match exponent.rem_euclid(4) {
        0 => Expected::Value(Fraction::new(1, 1)),
        1 => Expected::Same(unit),
        2 => Expected::Value(Fraction::new(-1, 1)),
        _ => Expected::Scaled(Fraction::new(-1, 1), unit),
    }
}

/// The base $b$ and the exponent $j$ of `base`, when it is a power $b^j$ that
/// meets the merge condition with `exponent`.
fn mergeable(base: &Term, exponent: i64) -> Option<(Term, i64)> {
    let (inner, j) = base.as_power()?;
    merges(j, exponent).then(|| (inner.clone(), j))
}

fn assert_expected(result: &Term, expected: &Expected, what: &str) {
    match expected {
        Expected::DivisionByZero => {
            panic!("{what} is {}, not a division by zero", render(result))
        }
        Expected::Value(value) => {
            let actual = result
                .as_number()
                .unwrap_or_else(|| panic!("{what} is {}, not a number", render(result)));
            assert!(
                Fraction::of(actual).equals(value),
                "{what} is {actual}, not {}",
                value.text()
            );
        }
        Expected::Same(term) => assert!(
            same(result, term),
            "{what} is {}, not {}",
            render(result),
            render(term)
        ),
        Expected::Ones(bases) => assert_ones(result, bases, what),
        Expected::Power(base, exponent) => assert!(
            is_power_of(result, base, *exponent),
            "{what} is {}, not the power {exponent} of {}",
            render(result),
            render(base)
        ),
        Expected::ScaledPower(scale, sum, exponent) => assert!(
            is_scaled_power(result, scale, sum, *exponent),
            "{what} is {}, not {} times the power {exponent} of the primitive part of {}",
            render(result),
            scale.text(),
            render(sum)
        ),
        Expected::Scaled(scale, factor) => assert!(
            result.as_product().is_some_and(|(coefficient, factors)| {
                Fraction::of(coefficient).equals(scale)
                    && factors.len() == 1
                    && same(&factors[0], factor)
            }),
            "{what} is {}, not {} times {}",
            render(result),
            scale.text(),
            render(factor)
        ),
    }
}

/// Rebuilds `term` bottom-up through the public constructors from the parts
/// that its accessors give, in their stored order or reversed; the
/// arguments of a call keep their order, and each call is rebuilt through
/// the call constructor.
fn rebuild(term: &Term, reversed: bool, context: &mut Context) -> Term {
    match term.kind() {
        TermKind::Number => Term::number(term.as_number().unwrap().clone(), context).unwrap(),
        TermKind::Constant => Term::constant(term.as_constant().unwrap(), context).unwrap(),
        TermKind::Symbol => Term::symbol(term.as_symbol().unwrap(), context).unwrap(),
        TermKind::Call => {
            let mut arguments = Vec::with_capacity(term.children().len());
            for argument in term.children() {
                arguments.push(rebuild(argument, reversed, context));
            }
            Term::call(term.as_call().unwrap(), &arguments, context).unwrap()
        }
        TermKind::Power => {
            let (base, exponent) = term.as_power().unwrap();
            rebuild(base, reversed, context)
                .power(exponent, context)
                .unwrap()
        }
        TermKind::Product => {
            let (coefficient, factors) = term.as_product().unwrap();
            let mut parts = vec![Term::number(coefficient.clone(), context).unwrap()];
            for factor in factors {
                parts.push(rebuild(factor, reversed, context));
            }
            if reversed {
                parts.reverse();
            }
            Term::product(&parts, context).unwrap()
        }
        TermKind::Sum => {
            let (constant, coefficients, cores) = term.as_sum().unwrap();
            let mut parts = vec![Term::number(constant.clone(), context).unwrap()];
            for (coefficient, core) in coefficients.iter().zip(cores) {
                let coefficient = Term::number(coefficient.clone(), context).unwrap();
                let core = rebuild(core, reversed, context);
                parts.push(Term::product(&[coefficient, core], context).unwrap());
            }
            if reversed {
                parts.reverse();
            }
            Term::sum(&parts, context).unwrap()
        }
        other => panic!("a term of kind {other:?}"),
    }
}

// ---------------------------------------------------------------------------
// The properties

/// The counters of the value checks: the inputs that the model values,
/// those with calls, with $\pi$ and with $i$ among them, the inputs that
/// only the structural checks see, and the defined and undefined points.
const VALUED: [&str; 7] = [
    "inputs valued over Q(i)",
    "valued inputs with calls",
    "valued inputs with pi",
    "valued inputs with i",
    "inputs checked by structure only",
    "defined points",
    "undefined points",
];

/// Asserts that the cases of `property` exercised every shape of the
/// generator: the scaled sums, each function, and the calls and constants
/// of [`CALLS_AND_CONSTANTS`].
fn require_generated(property: &str, tally: &Tally) {
    tally.require(property, &SCALED_SUMS);
    tally.require(property, &FUNCTION_CALLS);
    tally.require(property, &CALLS_AND_CONSTANTS);
}

/// Uniqueness: every order and grouping of the operands of the sums and
/// products of an input, the arguments of its calls included, with
/// negation, difference and quotient built by their methods or by the
/// constructors that define them, gives one term: the same structure,
/// `compare` gives `Equal` both ways, and the display bytes are the same.
/// The rules of calls read the canonical arguments, so an input fails in
/// every order and grouping alike or in none. The term agrees with the
/// model where the model values the input. The inputs hold several scaled
/// copies of one sum $s$, such as $[2s, -s, -s]$ and $[2s, -s, 2s, -s]$,
/// sums whose content is not 1 as factors and bases, copies of one root
/// and of $i$ among the factors of a product, and calls whose arguments the
/// groupings build in different ways.
fn uniqueness_case(case: &mut Case, tally: &mut Tally) {
    for _ in 0..ATTEMPTS {
        let input = input(&mut case.random);
        case.note(&input);
        let points = points(&mut case.random);
        let mut outcomes = vec![build(&input, &mut case.context, tally)];
        for _ in 0..REGROUPINGS {
            outcomes.push(realize(&input, &mut case.random, &mut case.context, tally));
        }
        let failures: Vec<Failure> = outcomes
            .iter()
            .filter_map(|outcome| outcome.as_ref().err())
            .map(failure_of)
            .collect();
        if failures.len() == outcomes.len() {
            assert!(
                failures.iter().all(|failure| *failure == failures[0]),
                "the orders and groupings failed with different errors: {failures:?}"
            );
            check_failure(failures[0], &input, &points, &mut case.context, tally);
            case.drawn_again(failures[0], tally);
            continue;
        }
        if !failures.is_empty() {
            let texts: Vec<String> = outcomes
                .iter()
                .map(|outcome| match outcome {
                    Ok(term) => render(term),
                    Err(error) => format!("error {:?}", error.kind()),
                })
                .collect();
            panic!(
                "some orders and groupings failed and others did not: {}",
                texts.join(" | ")
            );
        }
        let terms: Vec<Term> = outcomes.into_iter().map(Result::unwrap).collect();
        tally.add("nodes of the terms", terms[0].size());
        agree_when_exact(&input, &terms[0], &points, &mut case.context, tally);
        for other in &terms[1..] {
            assert_same_term(
                &terms[0],
                other,
                &mut case.context,
                "another order and grouping",
            );
            tally.add("orders and groupings compared", 1);
        }
        return;
    }
    panic!("none of {ATTEMPTS} inputs was built");
}

#[test]
fn calls_and_constants_uniqueness_every_order_and_grouping_gives_one_term() {
    let tally = run("uniqueness", UNIQUENESS_SEED, uniqueness_case);
    tally.require(
        "uniqueness",
        &[
            "orders and groupings compared",
            "inputs drawn again after a division by zero",
            "inputs drawn again outside the domain of a call",
            "divisions by zero of valued inputs",
        ],
    );
    tally.require("uniqueness", &VALUED);
    require_generated("uniqueness", &tally);
}

/// Idempotence: every node of a term has the canonical shape, the calls
/// and the powers of roots and of constants included, and the term rebuilt
/// through the constructors from the parts that its accessors give, in their
/// stored order and reversed, is the term itself; so every call of the term
/// rebuilt through the call constructor from its arguments is the call
/// itself, which no rule rewrites or rejects. Moreover, a content that
/// cancels against a coefficient leaves no product: every sum $s$ in the
/// term, with the content $c$, times $1/c$ is its primitive part, a sum
/// over the cores of $s$ with the content 1, and $c$ times that part is $s$
/// again.
fn idempotence_case(case: &mut Case, tally: &mut Tally) {
    let (_, term, _) = draw(case, tally, input, plain);
    check_shape(&term);
    for reversed in [false, true] {
        let rebuilt = rebuild(&term, reversed, &mut case.context);
        assert_same_term(&term, &rebuilt, &mut case.context, "the rebuilt term");
        tally.add("terms rebuilt", 1);
    }
    for node in nodes(&term) {
        if node.as_sum().is_some() {
            tally.add("sums rebuilt", 1);
            assert_content_cancels(&node, &mut case.context, tally);
        }
        match node.kind() {
            TermKind::Call if root_degree(&node).is_some() => tally.add("roots rebuilt", 1),
            TermKind::Call => tally.add("calls rebuilt", 1),
            TermKind::Constant => tally.add("constants rebuilt", 1),
            _ => {}
        }
    }
}

/// Asserts that a sum $s$ with the content $c$ times $1/c$ is its primitive
/// part, whose content is 1, and that $c$ times that part is $s$ again.
fn assert_content_cancels(sum: &Term, context: &mut Context, tally: &mut Tally) {
    let (constant, coefficients, _) = sum.as_sum().expect("a sum");
    let content = coefficients
        .iter()
        .find(|coefficient| !coefficient.is_zero())
        .unwrap_or(constant)
        .clone();
    let inverse = Term::number(content.inverse(context).unwrap(), context).unwrap();
    let part = Term::product(&[inverse, sum.clone()], context).unwrap();
    assert!(
        is_primitive_part(&part, sum) && content_of(&part).is_one(),
        "1/c times the sum {} with the content c = {content} is {}, not its primitive part",
        render(sum),
        render(&part)
    );
    let scale = Term::number(content.clone(), context).unwrap();
    let back = Term::product(&[part, scale], context).unwrap();
    assert_same_term(sum, &back, context, "c times the primitive part of a sum");
    tally.add(
        if is_one_value(&content) {
            "sums whose content is 1 divided by it"
        } else {
            "sums whose content is not 1 divided by it and scaled back"
        },
        1,
    );
}

#[test]
fn calls_and_constants_idempotence_rebuilding_gives_the_term() {
    let tally = run("idempotence", IDEMPOTENCE_SEED, idempotence_case);
    tally.require(
        "idempotence",
        &[
            "terms rebuilt",
            "sums rebuilt",
            "calls rebuilt",
            "roots rebuilt",
            "constants rebuilt",
            "sums whose content is 1 divided by it",
            "sums whose content is not 1 divided by it and scaled back",
            "inputs drawn again outside the domain of a call",
        ],
    );
    require_generated("idempotence", &tally);
}

/// The order of terms: the keys of the factors of every product, by base in
/// the public order and then a nonnegative exponent first, a power of a
/// constant by the constant alone, and the cores of every sum increase
/// strictly, and `negative_bases` is sorted strictly. The public `compare`
/// is the order of the contract, written here, on every pair that this
/// checks, on pairs of three terms and some of their subterms, and on pairs
/// of the calls and constants of the three terms; it is antisymmetric
/// there, and `Equal` exactly for equal structure.
fn order_case(case: &mut Case, tally: &mut Tally) {
    let mut terms = Vec::with_capacity(3);
    for _ in 0..3 {
        let (_, term, _) = draw(case, tally, input, plain);
        terms.push(term);
    }
    for term in &terms {
        for node in nodes(term) {
            if let Some((_, factors)) = node.as_product() {
                for pair in factors.windows(2) {
                    let (base, negative) = key(&pair[0]);
                    let (other_base, other_negative) = key(&pair[1]);
                    let keys = compare(&base, &other_base, &mut case.context)
                        .then(negative.cmp(&other_negative));
                    assert_eq!(
                        keys,
                        Ordering::Less,
                        "the factors {} and {} of {} are not in increasing order of their keys",
                        render(&pair[0]),
                        render(&pair[1]),
                        render(&node)
                    );
                    tally.add("pairs of factors in order", 1);
                    if base.kind() == TermKind::Constant || other_base.kind() == TermKind::Constant
                    {
                        tally.add("pairs of factors with a constant in order", 1);
                    }
                }
            }
            if let Some((_, _, cores)) = node.as_sum() {
                for pair in cores.windows(2) {
                    assert_eq!(
                        compare(&pair[0], &pair[1], &mut case.context),
                        Ordering::Less,
                        "the cores {} and {} of {} are not in increasing order",
                        render(&pair[0]),
                        render(&pair[1]),
                        render(&node)
                    );
                    tally.add("pairs of monomials in order", 1);
                }
            }
        }
        let bases = term.negative_bases(&mut case.context).unwrap();
        for pair in bases.windows(2) {
            assert_eq!(
                compare(&pair[0], &pair[1], &mut case.context),
                Ordering::Less,
                "negative_bases of {} is not sorted strictly",
                render(term)
            );
        }
    }
    let mut sample = terms.clone();
    for term in &terms {
        let all = nodes(term);
        for _ in 0..2 {
            sample.push(all[case.random.index(all.len())].clone());
        }
    }
    let mut atoms = Vec::new();
    for term in &terms {
        for node in nodes(term) {
            if matches!(node.kind(), TermKind::Call | TermKind::Constant) && atoms.len() < 12 {
                atoms.push(node);
            }
        }
    }
    for list in [&sample, &atoms] {
        for left in list {
            for right in list {
                let forward = compare(left, right, &mut case.context);
                let backward = compare(right, left, &mut case.context);
                assert_eq!(
                    backward,
                    forward.reverse(),
                    "compare is not antisymmetric on {} and {}",
                    render(left),
                    render(right)
                );
                assert_eq!(
                    left.equals(right, &mut case.context).unwrap(),
                    forward == Ordering::Equal
                );
                assert_eq!(same(left, right), forward == Ordering::Equal);
                tally.add("pairs compared", 1);
                if left.kind() == TermKind::Constant && right.kind() == TermKind::Constant {
                    tally.add("pairs of constants compared", 1);
                }
                if left.as_call().is_some() && left.as_call() == right.as_call() {
                    tally.add("pairs of calls of one head compared", 1);
                    if !same(left, right) {
                        tally.add(
                            "pairs of calls of one head with other arguments compared",
                            1,
                        );
                    }
                }
                if left.kind() == TermKind::Call
                    && right.kind() == TermKind::Call
                    && left.as_call() != right.as_call()
                {
                    tally.add("pairs of calls of two heads compared", 1);
                }
            }
        }
    }
}

#[test]
fn calls_and_constants_order_increases_strictly() {
    let tally = run("order of terms", ORDER_SEED, order_case);
    tally.require(
        "order of terms",
        &[
            "pairs of factors in order",
            "pairs of factors with a constant in order",
            "pairs of monomials in order",
            "pairs compared",
            "pairs of constants compared",
            "pairs of calls of one head compared",
            "pairs of calls of one head with other arguments compared",
            "pairs of calls of two heads compared",
        ],
    );
    require_generated("order of terms", &tally);
}

/// Like terms and coefficients: in every sum no two monomials share a core
/// and no core is a number, in every product no two factors share a key,
/// the base and the sign of the exponent, with the powers of one constant
/// under one key whatever their signs, and no factor is a number, and the
/// term, built in a random order and grouping, agrees with the model where
/// the model values the input. Moreover, with the same input built apart in
/// another order as $t'$ and scalars $p$ and $q$, neither 0 nor 1:
/// $p t + q t' = (p + q) t$, also when $t$ is a sum, which $p$ and $q$ scale
/// into sums over its cores. Writing a symbol or a call $t$ as $1 \cdot t$
/// and a sum $t$ as $c \cdot u$, with its content $c$ and its primitive part
/// $u$: a sum times a symbol $z$ is $c \cdot z \cdot u$, and $t^a t'^b$ is
/// $c^{a + b}$ times $u^{a + b}$ when $a$ and $b$ have one sign, and times
/// the two factors $u^a$ and $u^b$ otherwise. For a root $t$ of a literal
/// degree, $t^a t'^b$ is $t^{a + b}$ when $a$ and $b$ have one sign, both
/// reduced by the degree; for $t = \pi$, it is $\pi^{a + b}$ whatever the
/// signs, and for $t = i$, $i^{(a + b) \bmod 4}$. When the term itself is
/// none of these, the last checks take a random node of it that is one, with
/// its copy rebuilt apart.
fn merging_case(case: &mut Case, tally: &mut Tally) {
    let (input, term, points) = draw(case, tally, input, realize);
    for node in nodes(&term) {
        if let Some((_, _, cores)) = node.as_sum() {
            for (index, core) in cores.iter().enumerate() {
                assert!(
                    core.as_number().is_none(),
                    "the sum {} has a number among its cores",
                    render(&node)
                );
                for other in &cores[index + 1..] {
                    assert!(
                        !same(core, other),
                        "two monomials of {} have the core {}",
                        render(&node),
                        render(core)
                    );
                }
            }
            tally.add("sums checked", 1);
        }
        if let Some((_, factors)) = node.as_product() {
            for (index, factor) in factors.iter().enumerate() {
                assert!(
                    factor.as_number().is_none(),
                    "the product {} has a number among its factors",
                    render(&node)
                );
                let (base, negative) = key(factor);
                for other in &factors[index + 1..] {
                    let (other_base, other_negative) = key(other);
                    assert!(
                        negative != other_negative || !same(&base, &other_base),
                        "two factors of {} have the key of the base {}",
                        render(&node),
                        render(&base)
                    );
                }
            }
            tally.add("products checked", 1);
        }
    }
    agree_when_exact(&input, &term, &points, &mut case.context, tally);

    let context = &mut case.context;
    let copy = realize(&input, &mut case.random, context, tally).unwrap();
    let (p, q) = (case.random.pick(&SCALES), case.random.pick(&SCALES));
    let (p_value, q_value) = (Fraction::new(p.0, p.1), Fraction::new(q.0, q.1));
    let p = Rational::new(Integer::from(p.0), Integer::from(p.1), context).unwrap();
    let q = Rational::new(Integer::from(q.0), Integer::from(q.1), context).unwrap();
    let p_plus_q = Term::number(p.add(&q, context).unwrap(), context).unwrap();
    let p = Term::number(p, context).unwrap();
    let q = Term::number(q, context).unwrap();
    let left = Term::product(&[p, term.clone()], context).unwrap();
    let right = Term::product(&[copy.clone(), q], context).unwrap();
    if term.as_sum().is_some() {
        assert_scaled(&left, &term, &p_value, "p t");
        assert_scaled(&right, &copy, &q_value, "t' q");
        tally.add("sums scaled by p and q", 1);
    }
    let merged = Term::sum(&[left, right], context).unwrap();
    let expected = Term::product(&[p_plus_q, term.clone()], context).unwrap();
    assert_same_term(&merged, &expected, context, "p t + q t'");
    tally.add("like monomials merged", 1);
    if term.as_sum().is_some() {
        tally.add("like monomials of sums merged", 1);
    }
    if holds(&input, is_call) {
        tally.add("like monomials with calls merged", 1);
    }

    if term.as_sum().is_some() {
        let symbol = Term::symbol(NAMES[case.random.index(NAMES.len())], context).unwrap();
        let product = Term::product(&[term.clone(), symbol.clone()], context).unwrap();
        let kept = product.as_product().is_some_and(|(coefficient, factors)| {
            Fraction::of(coefficient).equals(&content(&term))
                && factors.len() == 2
                && same(&factors[0], &symbol)
                && is_primitive_part(&factors[1], &term)
        });
        assert!(
            kept,
            "the sum {} times the symbol {} gives {}, not its content times the symbol and its primitive part",
            render(&term),
            render(&symbol),
            render(&product)
        );
        tally.add(
            if content(&term).is_one() {
                "sums whose content is 1 times a symbol"
            } else {
                "sums whose content is not 1 times a symbol"
            },
            1,
        );
    }

    let like = |node: &Term| {
        matches!(
            node.kind(),
            TermKind::Symbol | TermKind::Sum | TermKind::Call | TermKind::Constant
        )
    };
    let (atom, atom_copy) = if like(&term) {
        (term.clone(), copy)
    } else {
        let candidates: Vec<Term> = nodes(&term).into_iter().filter(like).collect();
        if candidates.is_empty() {
            return;
        }
        let node = candidates[case.random.index(candidates.len())].clone();
        let rebuilt = rebuild(&node, true, context);
        (node, rebuilt)
    };
    let a = case.random.pick(&NONZERO_EXPONENTS);
    let b = case.random.pick(&NONZERO_EXPONENTS);
    let first = atom.power(a, context).unwrap();
    let second = atom_copy.power(b, context).unwrap();
    let product = Term::product(&[first, second], context).unwrap();
    assert_like_factors(&product, &atom, a, b, context, tally);
}

/// Asserts that `product`, the product of the powers $t^a$ and $t'^b$ of a
/// symbol, a sum, a call or a constant $t$ and its copy $t'$, merges as
/// [`merging_case`] states.
fn assert_like_factors(
    product: &Term,
    atom: &Term,
    a: i64,
    b: i64,
    context: &mut Context,
    tally: &mut Tally,
) {
    let what = format!("the factors of exponents {a} and {b} of {}", render(atom));
    if let Some(name) = atom.as_constant() {
        let total = atom.power(a + b, context).unwrap();
        if name == "pi" {
            let expected = match a + b {
                0 => product.as_number().is_some_and(is_one_value),
                1 => same(product, atom),
                total_exponent => is_power_of(product, atom, total_exponent),
            };
            assert!(
                expected,
                "{what} give {}, not the power {} of pi",
                render(product),
                a + b
            );
            tally.add(
                if (a > 0) == (b > 0) {
                    "like factors of pi merged"
                } else {
                    "like factors of pi merged across signs"
                },
                1,
            );
        } else {
            assert_expected(product, &unit_power(a + b, context), &what);
            tally.add("like factors of i merged", 1);
        }
        assert_same_term(product, &total, context, "t^a t'^b of a constant");
        return;
    }
    if root_degree(atom).is_some() {
        if (a > 0) == (b > 0) {
            let total = atom.power(a + b, context).unwrap();
            assert_same_term(product, &total, context, "t^a t'^b of a root");
            tally.add("like factors of roots merged", 1);
        }
        return;
    }
    let scale = content_of(atom)
        .power(a + b)
        .expect("the content of a sum is not 0");
    if (a > 0) == (b > 0) {
        assert!(
            is_scaled_power(product, &scale, atom, a + b),
            "{what} give {}, not {} times the power {} of its primitive part",
            render(product),
            scale.text(),
            a + b
        );
        tally.add("like factors merged", 1);
    } else {
        let (positive, negative) = if a > 0 { (a, b) } else { (b, a) };
        let kept = product.as_product().is_some_and(|(coefficient, factors)| {
            Fraction::of(coefficient).equals(&scale)
                && factors.len() == 2
                && (if positive == 1 {
                    is_base_part(&factors[0], atom)
                } else {
                    is_power_of_part(&factors[0], atom, positive)
                })
                && is_power_of_part(&factors[1], atom, negative)
        });
        assert!(
            kept,
            "{what} give {}, not {} times the two powers of its primitive part",
            render(product),
            scale.text()
        );
        tally.add("factors of opposite signs kept apart", 1);
    }
    if atom.as_sum().is_some() && !content(atom).is_one() {
        tally.add("like factors of sums whose content is not 1", 1);
    }
    if atom.kind() == TermKind::Call {
        tally.add("like factors of calls", 1);
    }
}

#[test]
fn calls_and_constants_merging_leaves_no_like_terms() {
    let tally = run("like terms and coefficients", MERGING_SEED, merging_case);
    tally.require(
        "like terms and coefficients",
        &[
            "sums checked",
            "products checked",
            "like monomials merged",
            "sums scaled by p and q",
            "like monomials of sums merged",
            "like monomials with calls merged",
            "sums whose content is 1 times a symbol",
            "sums whose content is not 1 times a symbol",
            "like factors merged",
            "factors of opposite signs kept apart",
            "like factors of sums whose content is not 1",
            "like factors of calls",
            "like factors of roots merged",
            "like factors of pi merged",
            "like factors of pi merged across signs",
            "like factors of i merged",
            "inputs drawn again outside the domain of a call",
        ],
    );
    tally.require("like terms and coefficients", &VALUED);
    require_generated("like terms and coefficients", &tally);
}

/// The elimination of 0 and 1: no node keeps a 0 or a 1 but a witness, as
/// [`check_eliminated`] states, and no witness keeps a constant; $t + 0$,
/// $0 + t$, $t \cdot 1$, $1 \cdot t$, $t^1$ and the sum and the product of
/// $t$ alone are $t$, also for a root, a call and a constant; the empty sum
/// is 0 and the empty product 1; $0 \cdot t$ and $t \cdot 0$ are 0 or the
/// zero witness of $\max N(t)$, and $t^0$ is 1 or the ones of $\max N(t)$,
/// whose bases are never constants. A number distributes over a sum, so the
/// negation of a sum $t$ is the sum with the negated constant and
/// coefficients, and the monomials of $t - t$ and of $t - t'$, with the same
/// input built apart in another order and grouping as $t'$, cancel to 0 or
/// to the zero witness of $\max N(t)$ for every $t$, a sum or not; their
/// power $-1$, and the quotient of $t$ by them, fail with `DivisionByZero`.
fn elimination_case(case: &mut Case, tally: &mut Tally) {
    let (input, term, _) = draw(case, tally, input, plain);
    let context = &mut case.context;
    check_eliminated(&term);
    let zero = number(0, 1, context).unwrap();
    let one = number(1, 1, context).unwrap();
    let identities = [
        ("t + 0", Term::sum(&[term.clone(), zero.clone()], context)),
        ("0 + t", Term::sum(&[zero.clone(), term.clone()], context)),
        (
            "the sum of t alone",
            Term::sum(std::slice::from_ref(&term), context),
        ),
        (
            "t * 1",
            Term::product(&[term.clone(), one.clone()], context),
        ),
        ("1 * t", Term::product(&[one, term.clone()], context)),
        (
            "the product of t alone",
            Term::product(std::slice::from_ref(&term), context),
        ),
        ("t^1", term.power(1, context)),
    ];
    for (what, result) in identities {
        assert_same_term(&term, &result.unwrap(), context, what);
        tally.add("identities of 0 and 1", 1);
    }
    let empty_sum = Term::sum(&[], context).unwrap();
    assert!(empty_sum.as_number().is_some_and(Rational::is_zero));
    let empty_product = Term::product(&[], context).unwrap();
    assert!(empty_product.as_number().is_some_and(is_one_value));

    let bases = maximal(&negative_set(&term));
    tally.add(
        if bases.is_empty() {
            "terms without negative bases"
        } else {
            "terms with negative bases"
        },
        1,
    );
    let all = nodes(&term);
    if all.iter().any(|node| node.kind() == TermKind::Call) {
        tally.add("terms with calls", 1);
    }
    if all.iter().any(|node| node.kind() == TermKind::Constant) {
        tally.add("terms with constants", 1);
    }
    if all.iter().any(|node| root_degree(node).is_some()) {
        tally.add("terms with roots", 1);
    }
    let mut results = Vec::new();
    let left = Term::product(&[zero.clone(), term.clone()], context).unwrap();
    assert_zero_witness(&left, &bases, "0 * t");
    results.push(left);
    let right = Term::product(&[term.clone(), zero], context).unwrap();
    assert_zero_witness(&right, &bases, "t * 0");
    results.push(right);
    let power = term.power(0, context).unwrap();
    assert_ones(&power, &bases, "t^0");
    results.push(power);
    let negation = term.negate(context).unwrap();
    if term.as_sum().is_some() {
        assert_scaled(&negation, &term, &Fraction::new(-1, 1), "-t");
        tally.add("negations of sums", 1);
    }
    let copy = realize(&input, &mut case.random, context, tally).unwrap();
    let differences = [
        ("t - t", term.subtract(&term, context)),
        ("t - t'", term.subtract(&copy, context)),
    ];
    for (what, difference) in differences {
        let difference = difference.unwrap();
        assert_zero_witness(&difference, &bases, what);
        for (operation, reciprocal) in [
            ("the power -1", difference.power(-1, context)),
            ("the quotient of t", term.divide(&difference, context)),
        ] {
            match reciprocal {
                Err(error) => assert_division_by_zero(&error),
                Ok(result) => panic!(
                    "{operation} of {what} = {} is {}, not a division by zero",
                    render(&difference),
                    render(&result)
                ),
            }
        }
        results.push(difference);
    }
    tally.add("differences t - t", 1);
    if term.as_sum().is_some() {
        tally.add("differences t - t of sums", 1);
    }
    for result in &results {
        check_eliminated(result);
    }
}

#[test]
fn calls_and_constants_elimination_leaves_only_witnesses() {
    let tally = run("elimination of 0 and 1", ELIMINATION_SEED, elimination_case);
    tally.require(
        "elimination of 0 and 1",
        &[
            "identities of 0 and 1",
            "terms without negative bases",
            "terms with negative bases",
            "terms with calls",
            "terms with constants",
            "terms with roots",
            "negations of sums",
            "differences t - t",
            "differences t - t of sums",
            "inputs drawn again outside the domain of a call",
        ],
    );
    require_generated("elimination of 0 and 1", &tally);
}

/// Integer powers: the power of a base follows the rules of powers, worked
/// out here from the structure of the base: a number strictly, the exponent
/// 1 and 0, the distribution over a product with $c^k$ computed strictly, a
/// sum $s = c \cdot p$ with its content $c$ and its primitive part $p$ as
/// $c^k p^k$, which is $p^k$ alone when $c^k = 1$, as in
/// $(1 - x)^2 = (x - 1)^2$, the merge condition of a power of a power, a
/// power of $i$ by its exponent modulo 4, a power of $\pi$ as a power node,
/// and a power $k \ge n$ of a root of a literal degree $n$ as
/// $u^{\lfloor k/n \rfloor}$ times the root to the power $k \bmod n$. Every
/// node of the result has the canonical shape, $N$ of the base is contained
/// in $N$ of the result, the result agrees with the model where the model
/// values the input, and every integer power of a one $(b^{-1})^0$ in the
/// base or the result is the one itself.
fn powers_case(case: &mut Case, tally: &mut Tally) {
    for _ in 0..ATTEMPTS {
        let base = power_base(&mut case.random);
        let exponent = case.random.pick(&POWER_EXPONENTS);
        let input = Expression::Power(Box::new(base.clone()), exponent);
        case.note(&input);
        let points = points(&mut case.random);
        let base_term = match build(&base, &mut case.context, tally) {
            Ok(term) => term,
            Err(error) => {
                let failure = failure_of(&error);
                check_failure(failure, &base, &points, &mut case.context, tally);
                case.drawn_again(failure, tally);
                continue;
            }
        };
        check_shape(&base_term);
        count_scaled_base(&base_term, exponent, tally);
        count_power(&base_term, exponent, tally);
        let expected = expected_power(&base_term, exponent, &mut case.context, tally);
        let what = format!("{} to the power {exponent}", render(&base_term));
        let result = match (base_term.power(exponent, &mut case.context), expected) {
            (Err(error), Expected::DivisionByZero) => {
                assert_division_by_zero(&error);
                check_failure(
                    Failure::DivisionByZero,
                    &input,
                    &points,
                    &mut case.context,
                    tally,
                );
                tally.add("strict divisions by zero", 1);
                return;
            }
            (Err(error), _) => panic!("{what} failed: {error}"),
            (Ok(result), expected) => {
                assert_expected(&result, &expected, &what);
                result
            }
        };
        tally.add("nodes of the terms", result.size());
        check_shape(&result);
        assert_keeps_negative_bases(std::slice::from_ref(&base_term), &result);
        agree_when_exact(&input, &result, &points, &mut case.context, tally);
        let other = case.random.pick(&POWER_EXPONENTS);
        for one in ones(&base_term).into_iter().chain(ones(&result)) {
            for power in [exponent, other] {
                let raised = one.power(power, &mut case.context).unwrap();
                assert!(
                    same(&raised, &one),
                    "the one {} to the power {power} is {}",
                    render(&one),
                    render(&raised)
                );
                tally.add("powers of ones", 1);
            }
        }
        return;
    }
    panic!("none of {ATTEMPTS} bases was built");
}

#[test]
fn calls_and_constants_integer_powers_merge_and_keep_values() {
    let tally = run("integer powers", POWERS_SEED, powers_case);
    tally.require(
        "integer powers",
        &[
            "numeric bases",
            "exponent 1",
            "exponent 0 giving 1",
            "exponent 0 giving ones",
            "powers of products",
            "negative powers of products with the coefficient 0",
            "strict divisions by zero",
            "powers of sums whose content is 1",
            "powers of sums with a scaled power of the content",
            "powers of sums whose content is not 1 but whose power is 1",
            "merged powers of powers",
            "powers of powers kept apart",
            "powers of ones",
            "powers of i reduced modulo 4",
            "powers of pi",
            "powers of roots reduced by their degree",
            "powers of roots below their degree kept",
            "powers of calls",
            "inputs drawn again outside the domain of a call",
        ],
    );
    tally.require("integer powers", &VALUED);
    require_generated("integer powers", &tally);
}

/// The negative-exponent invariant: for a sum, a product, a power, a
/// negation, a difference, a quotient or a call whose operands are often
/// one of the shapes $x^2 \cdot x^{-1}$, $x \cdot x^{-1}$, $0 \cdot x^{-1}$
/// and $(x^{-1})^0$ on a random base, a call and a root among the bases,
/// $N$ of each operand is contained in $N$ of the result, and so at every
/// constructor of the generator tree, with $N$ computed here on each
/// canonical term, without the constants, and its sums compared by their
/// primitive parts. Read on the generator tree itself, every base of a
/// negative power and every divisor of the input whose canonical form is a
/// symbol, a call, or a sum by its primitive part, is in $N$ of the result;
/// a constant is never in it. `negative_bases` and `has_negative_power`
/// agree with $N$, a shape on a symbol or a call is kept as written and a
/// shape on a sum by its content and its primitive part, except
/// $b^2 \cdot b^{-1}$ on a root of the degree 2, whose square reduces, and
/// wherever the model values the input and the input is undefined, the
/// result is too.
fn negative_bases_case(case: &mut Case, tally: &mut Tally) {
    for _ in 0..ATTEMPTS {
        let (input, shapes) = negative_bases_input(&mut case.random);
        case.note(&input);
        let points = points(&mut case.random);
        let (operands, result) = match construct(&input, &mut case.context, tally) {
            Ok(built) => built,
            Err(error) => {
                let failure = failure_of(&error);
                check_failure(failure, &input, &points, &mut case.context, tally);
                case.drawn_again(failure, tally);
                continue;
            }
        };
        assert_keeps_negative_bases(&operands, &result);
        tally.add(constructor_name(&input), 1);
        tally.add("nodes of the terms", result.size());
        assert_negative_bases(&result, &mut case.context);
        for operand in &operands {
            assert_negative_bases(operand, &mut case.context);
        }
        agree_when_exact(&input, &result, &points, &mut case.context, tally);
        let kept = negative_set(&result);
        let mut bases = Vec::new();
        written_negative_bases(&input, &mut bases);
        for base in bases {
            let base = build(base, &mut case.context, tally).unwrap();
            if matches!(
                base.kind(),
                TermKind::Symbol | TermKind::Sum | TermKind::Call
            ) {
                assert!(
                    contains(&kept, &base),
                    "the base {} of a negative power of the input, by its primitive part, is not in N of the result {}",
                    render(&base),
                    render(&result)
                );
                tally.add("negative bases of the generator tree kept", 1);
                if !content_of(&base).is_one() {
                    tally.add(
                        "negative bases of the generator tree that are sums whose content is not 1",
                        1,
                    );
                }
                if base.kind() == TermKind::Call {
                    tally.add("negative bases of the generator tree that are calls", 1);
                }
            }
            if base.kind() == TermKind::Constant {
                let listed = result.negative_bases(&mut case.context).unwrap();
                assert!(
                    !listed.iter().any(|member| same(member, &base)),
                    "the constant {} is in N of the result {}",
                    render(&base),
                    render(&result)
                );
                tally.add("negative powers of constants left out of N", 1);
            }
        }
        for (position, shape, base) in &shapes {
            let base = build(base, &mut case.context, tally).unwrap();
            let square_of_root = *shape == Shape::SquareTimesInverse
                && root_degree(&base).is_some_and(|degree| degree <= 2);
            if matches!(
                base.kind(),
                TermKind::Symbol | TermKind::Sum | TermKind::Call
            ) && !square_of_root
            {
                assert_kept_as_written(&operands[*position], *shape, &base);
                tally.add("shapes kept as written", 1);
                if !content_of(&base).is_one() {
                    tally.add("shapes on sums whose content is not 1", 1);
                }
                if base.kind() == TermKind::Call {
                    tally.add("shapes on calls kept as written", 1);
                }
            }
        }
        count_shapes(&input, tally);
        if !negative_set(&result).is_empty() {
            tally.add("results with negative bases", 1);
        }
        return;
    }
    panic!("none of {ATTEMPTS} inputs was built");
}

#[test]
fn calls_and_constants_keep_the_negative_bases_of_operands() {
    let tally = run(
        "negative exponents",
        NEGATIVE_BASES_SEED,
        negative_bases_case,
    );
    tally.require(
        "negative exponents",
        &[
            "sum",
            "product",
            "power",
            "negation",
            "difference",
            "quotient",
            "call",
            "shapes kept as written",
            "shapes on sums whose content is not 1",
            "shapes on calls kept as written",
            "negative bases of the generator tree kept",
            "negative bases of the generator tree that are sums whose content is not 1",
            "negative bases of the generator tree that are calls",
            "negative powers of constants left out of N",
            "results with negative bases",
            "inputs drawn again after a division by zero",
            "inputs drawn again outside the domain of a call",
        ],
    );
    tally.require("negative exponents", &VALUED);
    require_generated("negative exponents", &tally);
    for shape in SHAPES {
        let count = tally.get(shape.name());
        assert!(
            count >= 100,
            "the generator wrote the {} only {count} times",
            shape.name()
        );
    }
}

// ---------------------------------------------------------------------------
// Conditions, formal calls, strong Kleene normalization, and rank 7 order

mod condition_properties {
    use std::cmp::Ordering;

    use kalyx::assumptions::Property;
    use kalyx::context::StorageCost;
    use kalyx::number::Rational;
    use kalyx::term::{CallClass, CondShape, Relation, Term, TermKind};
    use kalyx::{Context, ErrorKind, FaultKind};

    use super::{CASES, Fraction, NAMES, SplitMix64, Tally, context};

    const CONDITION_SEED: u64 = 0x5EED_0000_0000_0019;

    const RELATIONS: [Relation; 6] = [
        Relation::Eq,
        Relation::Ne,
        Relation::Lt,
        Relation::Le,
        Relation::Gt,
        Relation::Ge,
    ];

    const VALUE_SYMBOLS: [&str; 5] = ["x", "y", "z", "true", "false"];

    #[derive(Clone)]
    enum CondExpr {
        Truth(bool),
        Comparison(Relation, Term, Term),
        Predicate(Property, Term),
        Defined(Term),
        Not(Box<CondExpr>),
        And(Vec<CondExpr>),
        Or(Vec<CondExpr>),
    }

    fn draw_value(rng: &mut SplitMix64, depth: u32, ctx: &mut Context) -> Term {
        if depth == 0 {
            return match rng.below(5) {
                0 => {
                    let (n, d) = rng.pick(&[(-2, 1), (-1, 1), (0, 1), (1, 1), (2, 1), (1, 2)]);
                    let q = Rational::from(n).divide(&Rational::from(d), ctx).unwrap();
                    Term::number(q, ctx).unwrap()
                }
                1 => Term::constant(if rng.chance(1, 2) { "pi" } else { "i" }, ctx).unwrap(),
                _ => {
                    let sym = rng.pick(&VALUE_SYMBOLS);
                    Term::symbol(sym, ctx).unwrap()
                }
            };
        }
        match rng.below(7) {
            0 => draw_value(rng, 0, ctx),
            1 => {
                let b = draw_value(rng, depth - 1, ctx);
                let exp = rng.pick(&[-2_i64, -1, 1, 2, 3]);
                b.power(exp, ctx)
                    .unwrap_or_else(|_| Term::symbol("x", ctx).unwrap())
            }
            2 => {
                let a = draw_value(rng, depth - 1, ctx);
                let b = draw_value(rng, depth - 1, ctx);
                Term::product(&[a, b], ctx).unwrap_or_else(|_| Term::symbol("y", ctx).unwrap())
            }
            3 => {
                let a = draw_value(rng, depth - 1, ctx);
                let b = draw_value(rng, depth - 1, ctx);
                Term::sum(&[a, b], ctx).unwrap()
            }
            4 => {
                let a = draw_value(rng, depth - 1, ctx);
                Term::call("sin", &[a], ctx).unwrap()
            }
            5 => {
                let a = draw_value(rng, depth - 1, ctx);
                let three = Term::number(Rational::from(3), ctx).unwrap();
                Term::call("rootn", &[a, three], ctx).unwrap()
            }
            _ => {
                let sym = Term::symbol(rng.pick(&NAMES), ctx).unwrap();
                sym.power(-1, ctx).unwrap()
            }
        }
    }

    fn draw_cond_expr(rng: &mut SplitMix64, depth: u32, ctx: &mut Context) -> CondExpr {
        if depth == 0 {
            return match rng.below(4) {
                0 => CondExpr::Truth(rng.chance(1, 2)),
                1 => {
                    let rel = rng.pick(&RELATIONS);
                    let lhs = draw_value(rng, 1, ctx);
                    let rhs = if rng.chance(1, 5) {
                        lhs.clone()
                    } else {
                        draw_value(rng, 1, ctx)
                    };
                    CondExpr::Comparison(rel, lhs, rhs)
                }
                2 => CondExpr::Predicate(rng.pick(&Property::ALL), draw_value(rng, 1, ctx)),
                _ => CondExpr::Defined(draw_value(rng, 1, ctx)),
            };
        }
        match rng.below(7) {
            0 => draw_cond_expr(rng, 0, ctx),
            1 => CondExpr::Not(Box::new(draw_cond_expr(rng, depth - 1, ctx))),
            2 | 3 => {
                let len = rng.below(5) as usize;
                let mut ops = Vec::with_capacity(len);
                for _ in 0..len {
                    ops.push(draw_cond_expr(rng, depth - 1, ctx));
                }
                CondExpr::And(ops)
            }
            4 | 5 => {
                let len = rng.below(5) as usize;
                let mut ops = Vec::with_capacity(len);
                for _ in 0..len {
                    ops.push(draw_cond_expr(rng, depth - 1, ctx));
                }
                CondExpr::Or(ops)
            }
            _ => {
                let rel = rng.pick(&RELATIONS);
                CondExpr::Comparison(rel, draw_value(rng, 1, ctx), draw_value(rng, 1, ctx))
            }
        }
    }

    fn build_cond(expr: &CondExpr, ctx: &mut Context) -> Term {
        match expr {
            CondExpr::Truth(v) => Term::truth(*v, ctx).unwrap(),
            CondExpr::Comparison(rel, l, r) => Term::comparison(*rel, l, r, ctx).unwrap(),
            CondExpr::Predicate(p, u) => Term::property(&p.to_string(), u, ctx).unwrap(),
            CondExpr::Defined(u) => Term::defined(u, ctx).unwrap(),
            CondExpr::Not(inner) => {
                let c = build_cond(inner, ctx);
                Term::not(&c, ctx).unwrap()
            }
            CondExpr::And(ops) => {
                let built: Vec<Term> = ops.iter().map(|op| build_cond(op, ctx)).collect();
                Term::and(&built, ctx).unwrap()
            }
            CondExpr::Or(ops) => {
                let built: Vec<Term> = ops.iter().map(|op| build_cond(op, ctx)).collect();
                Term::or(&built, ctx).unwrap()
            }
        }
    }

    /// Rebuilds a `CondExpr` with shuffled and duplicated operands on `and`/`or`
    /// to test associativity, commutativity, flattening, and idempotence.
    fn build_cond_regrouped(expr: &CondExpr, rng: &mut SplitMix64, ctx: &mut Context) -> Term {
        match expr {
            CondExpr::Truth(_)
            | CondExpr::Comparison(_, _, _)
            | CondExpr::Predicate(_, _)
            | CondExpr::Defined(_) => build_cond(expr, ctx),
            CondExpr::Not(inner) => {
                let inner_term = build_cond_regrouped(inner, rng, ctx);
                Term::not(&inner_term, ctx).unwrap()
            }
            CondExpr::And(ops) => {
                let mut built: Vec<Term> = ops
                    .iter()
                    .map(|op| build_cond_regrouped(op, rng, ctx))
                    .collect();
                if !built.is_empty() {
                    let dup = built[rng.index(built.len())].clone();
                    built.push(dup);
                    rng.shuffle(&mut built);
                    if built.len() >= 3 {
                        let mid = built.len() / 2;
                        let left = Term::and(&built[..mid], ctx).unwrap();
                        let right = Term::and(&built[mid..], ctx).unwrap();
                        return Term::and(&[right, left], ctx).unwrap();
                    }
                }
                Term::and(&built, ctx).unwrap()
            }
            CondExpr::Or(ops) => {
                let mut built: Vec<Term> = ops
                    .iter()
                    .map(|op| build_cond_regrouped(op, rng, ctx))
                    .collect();
                if !built.is_empty() {
                    let dup = built[rng.index(built.len())].clone();
                    built.push(dup);
                    rng.shuffle(&mut built);
                    if built.len() >= 3 {
                        let mid = built.len() / 2;
                        let left = Term::or(&built[..mid], ctx).unwrap();
                        let right = Term::or(&built[mid..], ctx).unwrap();
                        return Term::or(&[right, left], ctx).unwrap();
                    }
                }
                Term::or(&built, ctx).unwrap()
            }
        }
    }

    fn cond_shape_rank(shape: &CondShape) -> u8 {
        match shape {
            CondShape::Truth(false) => 0,
            CondShape::Truth(true) => 1,
            CondShape::Comparison(_) => 2,
            CondShape::Predicate(_) => 3,
            CondShape::Defined => 4,
            CondShape::Not => 5,
            CondShape::And => 6,
            CondShape::Or => 7,
            other => panic!("unexpected CondShape {other:?}"),
        }
    }

    fn rel_rank(rel: Relation) -> u8 {
        match rel {
            Relation::Eq => 0,
            Relation::Ne => 1,
            Relation::Lt => 2,
            Relation::Le => 3,
            Relation::Gt => 4,
            Relation::Ge => 5,
            other => panic!("unexpected Relation {other:?}"),
        }
    }

    /// Independent total order covering all 8 ranks, formal & registered calls, and all CondShapes.
    fn ref_order(left: &Term, right: &Term) -> Ordering {
        let lr = left.kind().rank();
        let rr = right.kind().rank();
        if lr != rr {
            return lr.cmp(&rr);
        }
        match left.kind() {
            TermKind::Number => Fraction::of(left.as_number().unwrap())
                .order(&Fraction::of(right.as_number().unwrap())),
            TermKind::Constant => left
                .as_constant()
                .unwrap()
                .as_bytes()
                .cmp(right.as_constant().unwrap().as_bytes()),
            TermKind::Symbol => left
                .as_symbol()
                .unwrap()
                .as_bytes()
                .cmp(right.as_symbol().unwrap().as_bytes()),
            TermKind::Call => {
                let lc = match left.call_class().unwrap() {
                    CallClass::Registered => 0_u8,
                    CallClass::Formal => 1_u8,
                    other => panic!("unexpected CallClass {other:?}"),
                };
                let rc = match right.call_class().unwrap() {
                    CallClass::Registered => 0_u8,
                    CallClass::Formal => 1_u8,
                    other => panic!("unexpected CallClass {other:?}"),
                };
                left.as_call()
                    .unwrap()
                    .as_bytes()
                    .cmp(right.as_call().unwrap().as_bytes())
                    .then_with(|| lc.cmp(&rc))
                    .then_with(|| ref_order_slice(left.children(), right.children()))
                    .then_with(|| left.children().len().cmp(&right.children().len()))
            }
            TermKind::Power => {
                let (lb, le) = left.as_power().unwrap();
                let (rb, re) = right.as_power().unwrap();
                ref_order(lb, rb).then_with(|| le.cmp(&re))
            }
            TermKind::Product => {
                let (lc, lf) = left.as_product().unwrap();
                let (rc, rf) = right.as_product().unwrap();
                ref_order_slice(lf, rf)
                    .then_with(|| lf.len().cmp(&rf.len()))
                    .then_with(|| Fraction::of(lc).order(&Fraction::of(rc)))
            }
            TermKind::Sum => {
                let (lk, lc, lcores) = left.as_sum().unwrap();
                let (rk, rc, rcores) = right.as_sum().unwrap();
                for ((lcore, lcoeff), (rcore, rcoeff)) in
                    lcores.iter().zip(lc).zip(rcores.iter().zip(rc))
                {
                    let step = ref_order(lcore, rcore)
                        .then_with(|| Fraction::of(lcoeff).order(&Fraction::of(rcoeff)));
                    if step != Ordering::Equal {
                        return step;
                    }
                }
                lcores
                    .len()
                    .cmp(&rcores.len())
                    .then_with(|| Fraction::of(lk).order(&Fraction::of(rk)))
            }
            TermKind::Condition => {
                let (ls, lch) = left.as_condition().unwrap();
                let (rs, rch) = right.as_condition().unwrap();
                let by_shape = cond_shape_rank(ls).cmp(&cond_shape_rank(rs));
                if by_shape != Ordering::Equal {
                    return by_shape;
                }
                let by_head = match (ls, rs) {
                    (CondShape::Comparison(lr), CondShape::Comparison(rr)) => {
                        rel_rank(*lr).cmp(&rel_rank(*rr))
                    }
                    (CondShape::Predicate(ln), CondShape::Predicate(rn)) => {
                        ln.as_bytes().cmp(rn.as_bytes())
                    }
                    _ => Ordering::Equal,
                };
                by_head
                    .then_with(|| ref_order_slice(lch, rch))
                    .then_with(|| lch.len().cmp(&rch.len()))
            }
            other => panic!("unexpected TermKind {other:?}"),
        }
    }

    fn ref_order_slice(left: &[Term], right: &[Term]) -> Ordering {
        for (l, r) in left.iter().zip(right) {
            let step = ref_order(l, r);
            if step != Ordering::Equal {
                return step;
            }
        }
        Ordering::Equal
    }

    fn check_condition_shape(term: &Term, ctx: &mut Context, tally: &mut Tally) {
        assert_eq!(term.kind(), TermKind::Condition);
        assert_eq!(term.kind().rank(), 7);
        assert!(term.is_condition());
        let (shape, children) = term.as_condition().unwrap();
        match shape {
            CondShape::Truth(v) => {
                assert!(children.is_empty());
                tally.add(if *v { "truth true" } else { "truth false" }, 1);
            }
            CondShape::Comparison(rel) => {
                assert_eq!(children.len(), 2);
                assert!(!children[0].is_condition());
                assert!(!children[1].is_condition());
                let _ = rel.symbol();
                tally.add("comparison", 1);
            }
            CondShape::Predicate(name) => {
                assert_eq!(children.len(), 1);
                assert!(!children[0].is_condition());
                assert!(name.parse::<Property>().is_ok());
                tally.add("predicate", 1);
            }
            CondShape::Defined => {
                assert_eq!(children.len(), 1);
                assert!(!children[0].is_condition());
                tally.add("defined", 1);
            }
            CondShape::Not => {
                assert_eq!(children.len(), 1);
                assert!(children[0].is_condition());
                let (inner, _) = children[0].as_condition().unwrap();
                assert!(!matches!(inner, CondShape::Truth(_) | CondShape::Not));
                tally.add("not", 1);
                check_condition_shape(&children[0], ctx, tally);
            }
            CondShape::And => {
                assert!(children.len() >= 2);
                tally.add("and", 1);
                for i in 0..children.len() {
                    let child = &children[i];
                    let (cs, _) = child.as_condition().unwrap();
                    assert!(!matches!(cs, CondShape::Truth(_) | CondShape::And));
                    if i + 1 < children.len() {
                        assert_eq!(
                            child.compare(&children[i + 1], ctx).unwrap(),
                            Ordering::Less
                        );
                    }
                    check_condition_shape(child, ctx, tally);
                }
            }
            CondShape::Or => {
                assert!(children.len() >= 2);
                tally.add("or", 1);
                for i in 0..children.len() {
                    let child = &children[i];
                    let (cs, _) = child.as_condition().unwrap();
                    assert!(!matches!(cs, CondShape::Truth(_) | CondShape::Or));
                    if i + 1 < children.len() {
                        assert_eq!(
                            child.compare(&children[i + 1], ctx).unwrap(),
                            Ordering::Less
                        );
                    }
                    check_condition_shape(child, ctx, tally);
                }
            }
            other => panic!("unexpected CondShape {other:?}"),
        }
    }

    fn rebuild_any(term: &Term, ctx: &mut Context) -> Term {
        if let Some(v) = term.as_number() {
            return Term::number(v.clone(), ctx).unwrap();
        }
        if let Some(name) = term.as_constant() {
            return Term::constant(name, ctx).unwrap();
        }
        if let Some(name) = term.as_symbol() {
            return Term::symbol(name, ctx).unwrap();
        }
        if let Some((expr, var, order)) = term.as_derivative() {
            return Term::derivative(&rebuild_any(expr, ctx), var, &rebuild_any(order, ctx), ctx)
                .unwrap();
        }
        if let Some(target) = term.as_substitute_target() {
            let count = term.substitute_binding_count().unwrap();
            let mut bindings = Vec::with_capacity(count);
            for i in 0..count {
                let (name, val) = term.substitute_binding(i).unwrap();
                bindings.push((name, rebuild_any(val, ctx)));
            }
            return Term::substitute(&rebuild_any(target, ctx), &bindings, ctx).unwrap();
        }
        if let Some(name) = term.as_call() {
            if term.call_class() == Some(CallClass::Formal) && name == "piecewise" {
                let ch = term.children();
                return Term::piecewise(
                    &rebuild_any(&ch[0], ctx),
                    &rebuild_any(&ch[1], ctx),
                    &rebuild_any(&ch[2], ctx),
                    ctx,
                )
                .unwrap();
            }
            let args: Vec<Term> = term
                .children()
                .iter()
                .map(|a| rebuild_any(a, ctx))
                .collect();
            return Term::call(name, &args, ctx).unwrap();
        }
        if let Some((base, exp)) = term.as_power() {
            return rebuild_any(base, ctx).power(exp, ctx).unwrap();
        }
        if let Some((coeff, factors)) = term.as_product() {
            let mut ops = vec![Term::number(coeff.clone(), ctx).unwrap()];
            for f in factors {
                ops.push(rebuild_any(f, ctx));
            }
            return Term::product(&ops, ctx).unwrap();
        }
        if let Some((constant, coeffs, cores)) = term.as_sum() {
            let mut ops = vec![Term::number(constant.clone(), ctx).unwrap()];
            for (k, c) in coeffs.iter().zip(cores) {
                let kn = Term::number(k.clone(), ctx).unwrap();
                ops.push(Term::product(&[kn, rebuild_any(c, ctx)], ctx).unwrap());
            }
            return Term::sum(&ops, ctx).unwrap();
        }
        let (shape, children) = term.as_condition().unwrap();
        match shape {
            CondShape::Truth(v) => Term::truth(*v, ctx).unwrap(),
            CondShape::Comparison(rel) => Term::comparison(
                *rel,
                &rebuild_any(&children[0], ctx),
                &rebuild_any(&children[1], ctx),
                ctx,
            )
            .unwrap(),
            CondShape::Predicate(name) => {
                Term::property(name, &rebuild_any(&children[0], ctx), ctx).unwrap()
            }
            CondShape::Defined => Term::defined(&rebuild_any(&children[0], ctx), ctx).unwrap(),
            CondShape::Not => Term::not(&rebuild_any(&children[0], ctx), ctx).unwrap(),
            CondShape::And => {
                let ops: Vec<Term> = children.iter().map(|c| rebuild_any(c, ctx)).collect();
                Term::and(&ops, ctx).unwrap()
            }
            CondShape::Or => {
                let ops: Vec<Term> = children.iter().map(|c| rebuild_any(c, ctx)).collect();
                Term::or(&ops, ctx).unwrap()
            }
            other => panic!("unexpected CondShape {other:?}"),
        }
    }

    fn assert_syntax(result: kalyx::Result<Term>, what: &str) {
        let err = result.unwrap_err();
        assert_eq!(
            err.kind(),
            ErrorKind::Fault(FaultKind::Syntax),
            "{what}: {err}"
        );
    }

    fn assert_same_term_and_bytes(left: &Term, right: &Term, ctx: &mut Context, what: &str) {
        assert!(left.equals(right, ctx).unwrap(), "{what}");
        assert_eq!(left.storage(), right.storage(), "{what}: storage");
        assert_eq!(
            left.display(ctx).unwrap(),
            right.display(ctx).unwrap(),
            "{what}: display"
        );
    }

    fn assert_keeps_negative(operands: &[&Term], result: &Term, ctx: &mut Context, what: &str) {
        let kept = result.negative_bases(ctx).unwrap();
        assert_eq!(
            result.has_negative_power(),
            !kept.is_empty(),
            "{what}: flag"
        );
        for op in operands {
            for base in op.negative_bases(ctx).unwrap() {
                assert!(
                    kept.iter().any(|k| k.equals(&base, ctx).unwrap()),
                    "{what}: lost negative base"
                );
            }
        }
    }

    fn check_consistent_measures(term: &Term, ctx: &mut Context) {
        let bases = term.negative_bases(ctx).unwrap();
        assert_eq!(term.has_negative_power(), !bases.is_empty());
        let free = term.free_symbols(ctx).unwrap();
        assert_eq!(term.has_free_symbol(ctx).unwrap(), !free.is_empty());
        let d1 = term.display(ctx).unwrap();
        let d2 = term.display(ctx).unwrap();
        assert_eq!(d1, d2);
        let rebuilt = rebuild_any(term, ctx);
        assert_same_term_and_bytes(term, &rebuilt, ctx, "idempotent rebuild");
    }

    fn check_case(rng: &mut SplitMix64, ctx: &mut Context, tally: &mut Tally) {
        let v1 = draw_value(rng, 2, ctx);
        let v2 = draw_value(rng, 2, ctx);
        let v3 = draw_value(rng, 1, ctx);
        let e1 = draw_cond_expr(rng, 2, ctx);
        let e2 = draw_cond_expr(rng, 2, ctx);
        let e3 = draw_cond_expr(rng, 1, ctx);

        let c1 = build_cond(&e1, ctx);
        let c1_regrouped = build_cond_regrouped(&e1, rng, ctx);
        let c2 = build_cond(&e2, ctx);
        let c3 = build_cond(&e3, ctx);

        check_condition_shape(&c1, ctx, tally);
        check_condition_shape(&c2, ctx, tally);
        check_condition_shape(&c3, ctx, tally);
        assert_same_term_and_bytes(&c1, &c1_regrouped, ctx, "regrouped condition");

        // Strong Kleene laws on c1.
        let t = Term::truth(true, ctx).unwrap();
        let f = Term::truth(false, ctx).unwrap();
        let nc1 = Term::not(&c1, ctx).unwrap();
        let nnc1 = Term::not(&nc1, ctx).unwrap();
        assert_same_term_and_bytes(&nnc1, &c1, ctx, "not(not(c)) == c");
        assert_same_term_and_bytes(&Term::not(&t, ctx).unwrap(), &f, ctx, "not(true)");
        assert_same_term_and_bytes(&Term::not(&f, ctx).unwrap(), &t, ctx, "not(false)");
        assert_same_term_and_bytes(&Term::and(&[], ctx).unwrap(), &t, ctx, "empty and");
        assert_same_term_and_bytes(&Term::or(&[], ctx).unwrap(), &f, ctx, "empty or");
        assert_same_term_and_bytes(
            &Term::and(std::slice::from_ref(&c1), ctx).unwrap(),
            &c1,
            ctx,
            "singleton and",
        );
        assert_same_term_and_bytes(
            &Term::or(std::slice::from_ref(&c1), ctx).unwrap(),
            &c1,
            ctx,
            "singleton or",
        );
        assert_same_term_and_bytes(
            &Term::and(&[c1.clone(), t.clone()], ctx).unwrap(),
            &c1,
            ctx,
            "and identity",
        );
        assert_same_term_and_bytes(
            &Term::or(&[c1.clone(), f.clone()], ctx).unwrap(),
            &c1,
            ctx,
            "or identity",
        );
        assert_same_term_and_bytes(
            &Term::and(&[c1.clone(), f.clone()], ctx).unwrap(),
            &f,
            ctx,
            "and absorption",
        );
        assert_same_term_and_bytes(
            &Term::or(&[c1.clone(), t.clone()], ctx).unwrap(),
            &t,
            ctx,
            "or absorption",
        );
        assert_same_term_and_bytes(
            &Term::and(&[c1.clone(), c1.clone()], ctx).unwrap(),
            &c1,
            ctx,
            "and idempotent",
        );
        assert_same_term_and_bytes(
            &Term::or(&[c1.clone(), c1.clone()], ctx).unwrap(),
            &c1,
            ctx,
            "or idempotent",
        );

        // Non-cancellation of c and not(c) when c is not a truth literal.
        let both_and = Term::and(&[c1.clone(), nc1.clone()], ctx).unwrap();
        let both_or = Term::or(&[c1.clone(), nc1.clone()], ctx).unwrap();
        if !matches!(c1.as_condition(), Some((CondShape::Truth(_), _))) {
            let count_flat = |term: &Term, target: &CondShape| match term.as_condition() {
                Some((s, ch)) if s == target => ch.len(),
                _ => 1,
            };
            let expected_and_len =
                count_flat(&c1, &CondShape::And) + count_flat(&nc1, &CondShape::And);
            let expected_or_len =
                count_flat(&c1, &CondShape::Or) + count_flat(&nc1, &CondShape::Or);
            assert!(
                matches!(both_and.as_condition(), Some((CondShape::And, ch)) if ch.len() == expected_and_len)
            );
            assert!(
                matches!(both_or.as_condition(), Some((CondShape::Or, ch)) if ch.len() == expected_or_len)
            );
            tally.add("non-cancelling complements", 1);
        }

        // Comparisons stay unreduced even when operands are identical.
        let rel = rng.pick(&RELATIONS);
        let self_cmp = Term::comparison(rel, &v1, &v1, ctx).unwrap();
        assert_eq!(
            self_cmp.as_condition().map(|(s, _)| s),
            Some(&CondShape::Comparison(rel))
        );
        assert_keeps_negative(&[&v1], &self_cmp, ctx, "comparison negative bases");
        let prop = rng.pick(&Property::ALL);
        let pred = Term::property(&prop.to_string(), &v1, ctx).unwrap();
        assert_keeps_negative(&[&v1], &pred, ctx, "predicate negative bases");
        let def = Term::defined(&v1, ctx).unwrap();
        assert_keeps_negative(&[&v1], &def, ctx, "defined negative bases");
        assert_keeps_negative(&[&c1], &nc1, ctx, "not negative bases");

        // Two-class separation across all value and condition constructors.
        let one = Term::number(Rational::from(1), ctx).unwrap();
        let two = Term::number(Rational::from(2), ctx).unwrap();
        assert_syntax(Term::sum(std::slice::from_ref(&c1), ctx), "sum(c)");
        assert_syntax(Term::sum(&[v1.clone(), c1.clone()], ctx), "sum(v, c)");
        assert_syntax(Term::product(std::slice::from_ref(&c1), ctx), "product(c)");
        assert_syntax(
            Term::product(&[v1.clone(), c1.clone()], ctx),
            "product(v, c)",
        );
        for exp in [0_i64, 1, 2, -1] {
            assert_syntax(c1.power(exp, ctx), "c^exp");
        }
        assert_syntax(c1.negate(ctx), "-c");
        assert_syntax(v1.subtract(&c1, ctx), "v - c");
        assert_syntax(c1.subtract(&v1, ctx), "c - v");
        assert_syntax(v1.divide(&c1, ctx), "v / c");
        let v1_is_zero = v1.as_number().is_some_and(Rational::is_zero)
            || v1.as_product().is_some_and(|(coeff, _)| coeff.is_zero());
        if v1_is_zero {
            assert_eq!(
                c1.divide(&v1, ctx).unwrap_err().kind(),
                ErrorKind::Fault(FaultKind::DivisionByZero),
                "c / 0"
            );
        } else {
            assert_syntax(c1.divide(&v1, ctx), "c / v");
        }
        assert_syntax(Term::call("sin", std::slice::from_ref(&c1), ctx), "sin(c)");
        assert_syntax(
            Term::call("rootn", &[v1.clone(), c1.clone()], ctx),
            "rootn(v, c)",
        );
        assert_syntax(
            Term::call("rootn", &[c1.clone(), two.clone()], ctx),
            "rootn(c, 2)",
        );
        assert_syntax(Term::comparison(rel, &c1, &v1, ctx), "comparison(c, v)");
        assert_syntax(Term::comparison(rel, &v1, &c1, ctx), "comparison(v, c)");
        assert_syntax(Term::property("real", &c1, ctx), "property(c)");
        assert_syntax(Term::defined(&c1, ctx), "defined(c)");
        assert_syntax(Term::not(&v1, ctx), "not(v)");
        assert_syntax(Term::and(&[f.clone(), v1.clone()], ctx), "and(false, v)");
        assert_syntax(Term::and(&[v1.clone(), f.clone()], ctx), "and(v, false)");
        assert_syntax(Term::and(&[c1.clone(), v1.clone()], ctx), "and(c, v)");
        assert_syntax(Term::or(&[t.clone(), v1.clone()], ctx), "or(true, v)");
        assert_syntax(Term::or(&[v1.clone(), t.clone()], ctx), "or(v, true)");
        assert_syntax(Term::or(&[c1.clone(), v1.clone()], ctx), "or(c, v)");
        assert_syntax(Term::piecewise(&v1, &v2, &v3, ctx), "piecewise(v, v, v)");
        assert_syntax(Term::piecewise(&c1, &c2, &v2, ctx), "piecewise(c, c, v)");
        assert_syntax(Term::piecewise(&c1, &v2, &c2, ctx), "piecewise(c, v, c)");
        assert_syntax(Term::derivative(&c1, "x", &one, ctx), "derivative(c, x, 1)");
        assert_syntax(Term::derivative(&v1, "x", &c1, ctx), "derivative(v, x, c)");
        assert_syntax(
            Term::substitute(&c1, &[("x", v1.clone())], ctx),
            "substitute(c, x = v)",
        );
        assert_syntax(
            Term::substitute(&v1, &[("x", v2.clone()), ("y", c1.clone())], ctx),
            "substitute(v, x = v, y = c)",
        );

        // Formal calls: piecewise, derivative, substitute.
        let pw = Term::piecewise(&c1, &v1, &v2, ctx).unwrap();
        tally.add("piecewise", 1);
        let ord_val = Term::number(Rational::from(rng.below(4) as i64), ctx).unwrap();
        let var = rng.pick(&NAMES);
        let deriv = Term::derivative(&v1, var, &ord_val, ctx).unwrap();
        tally.add("derivative", 1);
        if ord_val.as_number().is_some_and(|q| !q.is_zero()) {
            assert_keeps_negative(&[&v1], &deriv, ctx, "derivative negative bases");
        }
        let mut pairs = vec![("y", v2.clone()), ("x", v1.clone()), ("z", v3.clone())];
        let count = (rng.below(3) as usize) + 1;
        pairs.truncate(count);
        rng.shuffle(&mut pairs);
        let sub = Term::substitute(&v1, &pairs, ctx).unwrap();
        tally.add("substitute", 1);
        assert_keeps_negative(&[&v1], &sub, ctx, "substitute target negative bases");

        for item in [&c1, &c2, &c3, &both_and, &both_or, &pw, &deriv, &sub] {
            check_consistent_measures(item, ctx);
        }

        // Rank 7 total order across all 8 ranks and all 8 CondShape variants.
        let x = Term::symbol("x", ctx).unwrap();
        let y = Term::symbol("y", ctx).unwrap();
        let eq_xy = Term::comparison(Relation::Eq, &x, &y, ctx).unwrap();
        let ne_xy = Term::comparison(Relation::Ne, &x, &y, ctx).unwrap();
        let pool = vec![
            one,
            Term::constant("pi", ctx).unwrap(),
            x.clone(),
            Term::call("sin", std::slice::from_ref(&x), ctx).unwrap(),
            pw,
            deriv,
            sub,
            x.power(2, ctx).unwrap(),
            Term::product(&[x.clone(), y.clone()], ctx).unwrap(),
            Term::sum(&[x, y], ctx).unwrap(),
            f,
            t,
            self_cmp,
            pred,
            def,
            Term::not(&eq_xy, ctx).unwrap(),
            Term::and(&[eq_xy.clone(), ne_xy.clone()], ctx).unwrap(),
            Term::or(&[eq_xy, ne_xy], ctx).unwrap(),
            c1,
            c2,
            c3,
            both_and,
            both_or,
        ];
        for (i, a) in pool.iter().enumerate() {
            assert_eq!(a.compare(a, ctx).unwrap(), Ordering::Equal, "reflexive");
            assert_eq!(ref_order(a, a), Ordering::Equal);
            for b in &pool[(i + 1)..] {
                let ab = a.compare(b, ctx).unwrap();
                let ba = b.compare(a, ctx).unwrap();
                assert_eq!(ab, ref_order(a, b), "ref_order mismatch");
                assert_eq!(ab, ba.reverse(), "antisymmetry");
                if !a.is_condition() && b.is_condition() {
                    assert_eq!(ab, Ordering::Less, "value < condition");
                }
            }
        }
        // Check transitivity on sampled triples.
        for _ in 0..8 {
            let a = &pool[rng.index(pool.len())];
            let b = &pool[rng.index(pool.len())];
            let c = &pool[rng.index(pool.len())];
            let ab = a.compare(b, ctx).unwrap();
            let bc = b.compare(c, ctx).unwrap();
            let ac = a.compare(c, ctx).unwrap();
            if ab != Ordering::Greater && bc != Ordering::Greater {
                assert_ne!(ac, Ordering::Greater, "transitivity <=");
            }
            if ab == Ordering::Less && bc == Ordering::Less {
                assert_eq!(ac, Ordering::Less, "transitivity <");
            }
        }
    }

    pub(super) fn run() {
        let mut seeds = SplitMix64(CONDITION_SEED);
        let mut tally = Tally::default();
        for _ in 0..CASES {
            let mut rng = SplitMix64(seeds.next());
            let mut ctx = context();
            check_case(&mut rng, &mut ctx, &mut tally);
            tally.add("cases", 1);
        }
        assert_eq!(tally.get("cases"), CASES);
        tally.require(
            "conditions and rank 7 order",
            &[
                "truth true",
                "truth false",
                "comparison",
                "predicate",
                "defined",
                "not",
                "and",
                "or",
                "non-cancelling complements",
                "piecewise",
                "derivative",
                "substitute",
            ],
        );
        println!("conditions and rank 7 order: {}", tally.summary());
    }
}

#[test]
fn condition_terms_normalize_under_strong_kleene_and_rank_7_order() {
    condition_properties::run();
}

mod algebraic_constant_properties {
    use super::*;
    use kalyx::coefficient::Rationals;
    use kalyx::context::StorageCost;
    use kalyx::polynomial::PolynomialRing;
    use kalyx::real_roots::RealAlgebraic;
    use kalyx::syntax::parse;

    const ALGEBRAIC_CONSTANT_SEED: u64 = 0x5EED_0000_0000_0021;

    /// Builds a diverse pool of rank-1 real algebraic constants spanning
    /// degrees 3, 4 and 5, varying coefficients, fractions and root indices.
    fn constant_pool(ctx: &mut Context) -> Vec<(Term, RealAlgebraic)> {
        let ring = PolynomialRing::new(Rationals, "x", ctx).unwrap();
        let specs: [(&str, u64); 12] = [
            ("x^3 - 3*x + 1", 0),
            ("x^3 - 3*x + 1", 1),
            ("x^3 - 3*x + 1", 2),
            ("x^3 - 2*x - 5", 0),
            ("x^3 + x - 1", 0),
            ("2*x^3 + 2*x - 1", 0),
            ("x^3 - 6*x + 2", 0),
            ("x^3 - 6*x + 2", 2),
            ("x^4 - 10*x^2 + 1", 0),
            ("x^4 - 10*x^2 + 1", 3),
            ("x^4 - 4*x^2 + x + 1", 1),
            ("x^5 - x - 1", 0),
        ];
        let mut pool = Vec::with_capacity(specs.len());
        for (poly_src, idx) in specs {
            let poly_term = parse(poly_src, ctx).unwrap();
            let poly = ring.expand(&poly_term, ctx).unwrap();
            let alg = RealAlgebraic::from_root(&poly, idx, ctx).unwrap();
            let term = Term::from_real_algebraic(&alg, ctx).unwrap();
            assert_eq!(term.kind(), TermKind::Constant, "{poly_src} root {idx}");
            assert_eq!(term.as_constant(), None);
            assert!(term.as_real_algebraic().is_some());
            pool.push((term, alg));
        }
        pool
    }

    /// Independent reference total order matching `Order.lean:114-131`:
    /// rank first; within rank 1, named constants by bytes before real
    /// algebraic constants ordered by degree, ascending-degree coefficients,
    /// then 0-based root index.
    fn ref_order(left: &Term, right: &Term, ctx: &mut Context) -> Ordering {
        let rank_cmp = left.kind().rank().cmp(&right.kind().rank());
        if rank_cmp != Ordering::Equal {
            return rank_cmp;
        }
        match left.kind() {
            TermKind::Number => left
                .as_number()
                .unwrap()
                .compare(right.as_number().unwrap(), ctx)
                .unwrap(),
            TermKind::Constant => match (left.as_constant(), right.as_constant()) {
                (Some(a), Some(b)) => a.as_bytes().cmp(b.as_bytes()),
                (Some(_), None) => Ordering::Less,
                (None, Some(_)) => Ordering::Greater,
                (None, None) => {
                    let (ca, ia) = left.as_real_algebraic().unwrap();
                    let (cb, ib) = right.as_real_algebraic().unwrap();
                    let by_len = ca.len().cmp(&cb.len());
                    if by_len != Ordering::Equal {
                        return by_len;
                    }
                    for (ra, rb) in ca.iter().zip(cb.iter()) {
                        let cmp = ra.compare(rb, ctx).unwrap();
                        if cmp != Ordering::Equal {
                            return cmp;
                        }
                    }
                    ia.cmp(&ib)
                }
            },
            TermKind::Symbol => left
                .as_symbol()
                .unwrap()
                .as_bytes()
                .cmp(right.as_symbol().unwrap().as_bytes()),
            TermKind::Call => {
                let by_name = left
                    .as_call()
                    .unwrap()
                    .as_bytes()
                    .cmp(right.as_call().unwrap().as_bytes());
                if by_name != Ordering::Equal {
                    return by_name;
                }
                for (a, b) in left.children().iter().zip(right.children().iter()) {
                    let cmp = ref_order(a, b, ctx);
                    if cmp != Ordering::Equal {
                        return cmp;
                    }
                }
                left.children().len().cmp(&right.children().len())
            }
            TermKind::Power => {
                let (ba, ea) = left.as_power().unwrap();
                let (bb, eb) = right.as_power().unwrap();
                let by_base = ref_order(ba, bb, ctx);
                if by_base != Ordering::Equal {
                    return by_base;
                }
                ea.cmp(&eb)
            }
            TermKind::Product => {
                let (ca, fa) = left.as_product().unwrap();
                let (cb, fb) = right.as_product().unwrap();
                for (a, b) in fa.iter().zip(fb.iter()) {
                    let cmp = ref_order(a, b, ctx);
                    if cmp != Ordering::Equal {
                        return cmp;
                    }
                }
                let by_len = fa.len().cmp(&fb.len());
                if by_len != Ordering::Equal {
                    return by_len;
                }
                ca.compare(cb, ctx).unwrap()
            }
            TermKind::Sum => {
                let (ka, ca, ma) = left.as_sum().unwrap();
                let (kb, cb, mb) = right.as_sum().unwrap();
                for ((a_core, a_coeff), (b_core, b_coeff)) in
                    ma.iter().zip(ca.iter()).zip(mb.iter().zip(cb.iter()))
                {
                    let by_core = ref_order(a_core, b_core, ctx);
                    if by_core != Ordering::Equal {
                        return by_core;
                    }
                    let by_coeff = a_coeff.compare(b_coeff, ctx).unwrap();
                    if by_coeff != Ordering::Equal {
                        return by_coeff;
                    }
                }
                let by_len = ma.len().cmp(&mb.len());
                if by_len != Ordering::Equal {
                    return by_len;
                }
                ka.compare(kb, ctx).unwrap()
            }
            _ => left.compare(right, ctx).unwrap(),
        }
    }

    fn draw_atom(rng: &mut SplitMix64, pool: &[(Term, RealAlgebraic)], ctx: &mut Context) -> Term {
        match rng.below(10) {
            0..=4 => pool[rng.index(pool.len())].0.clone(),
            5 => Term::constant("pi", ctx).unwrap(),
            6 => Term::constant("i", ctx).unwrap(),
            7 => Term::symbol(NAMES[rng.index(NAMES.len())], ctx).unwrap(),
            8 => {
                let (n, d) = NUMBERS[rng.index(NUMBERS.len())];
                let q = Rational::new(Integer::from(n), Integer::from(d), ctx).unwrap();
                Term::number(q, ctx).unwrap()
            }
            _ => {
                let inner = pool[rng.index(pool.len())].0.clone();
                Term::call("sin", &[inner], ctx).unwrap()
            }
        }
    }

    fn rebuild_term(term: &Term, ctx: &mut Context) -> Term {
        match term.kind() {
            TermKind::Number => Term::number(term.as_number().unwrap().clone(), ctx).unwrap(),
            TermKind::Constant => {
                if let Some(name) = term.as_constant() {
                    Term::constant(name, ctx).unwrap()
                } else {
                    // Round-trip via display -> parse for real algebraic constants.
                    let text = term.display(ctx).unwrap();
                    parse(&text, ctx).unwrap()
                }
            }
            TermKind::Symbol => Term::symbol(term.as_symbol().unwrap(), ctx).unwrap(),
            TermKind::Call => {
                let args: Vec<Term> = term
                    .children()
                    .iter()
                    .map(|ch| rebuild_term(ch, ctx))
                    .collect();
                Term::call(term.as_call().unwrap(), &args, ctx).unwrap()
            }
            TermKind::Power => {
                let (base, exp) = term.as_power().unwrap();
                rebuild_term(base, ctx).power(exp, ctx).unwrap()
            }
            TermKind::Product => {
                let (coeff, factors) = term.as_product().unwrap();
                let mut ops = Vec::with_capacity(factors.len() + 1);
                ops.push(Term::number(coeff.clone(), ctx).unwrap());
                for f in factors {
                    ops.push(rebuild_term(f, ctx));
                }
                Term::product(&ops, ctx).unwrap()
            }
            TermKind::Sum => {
                let (constant, coeffs, cores) = term.as_sum().unwrap();
                let mut ops = Vec::with_capacity(cores.len() + 1);
                if !constant.is_zero() {
                    ops.push(Term::number(constant.clone(), ctx).unwrap());
                }
                for (c, core) in coeffs.iter().zip(cores.iter()) {
                    let rc = Term::number(c.clone(), ctx).unwrap();
                    let rcore = rebuild_term(core, ctx);
                    ops.push(Term::product(&[rc, rcore], ctx).unwrap());
                }
                Term::sum(&ops, ctx).unwrap()
            }
            _ => term.clone(),
        }
    }

    fn check_case(
        rng: &mut SplitMix64,
        pool: &[(Term, RealAlgebraic)],
        ctx: &mut Context,
        tally: &mut Tally,
    ) {
        // 1. Verify total order across mixed rank-1 and other-rank terms.
        let mut sample = Vec::with_capacity(8);
        for _ in 0..8 {
            let a = draw_atom(rng, pool, ctx);
            let exp = EXPONENTS[rng.index(EXPONENTS.len())];
            let built = match a.power(exp, ctx) {
                Ok(t) => t,
                Err(_) => a,
            };
            sample.push(built);
        }
        for (i, a) in sample.iter().enumerate() {
            assert_eq!(a.compare(a, ctx).unwrap(), Ordering::Equal);
            assert_eq!(ref_order(a, a, ctx), Ordering::Equal);
            for b in &sample[(i + 1)..] {
                let ab = a.compare(b, ctx).unwrap();
                let ba = b.compare(a, ctx).unwrap();
                assert_eq!(ab, ref_order(a, b, ctx), "order mismatch vs Order.lean");
                assert_eq!(ab, ba.reverse(), "antisymmetry");
            }
        }
        // Transitivity on sampled triples.
        for _ in 0..6 {
            let a = &sample[rng.index(sample.len())];
            let b = &sample[rng.index(sample.len())];
            let c = &sample[rng.index(sample.len())];
            let ab = a.compare(b, ctx).unwrap();
            let bc = b.compare(c, ctx).unwrap();
            let ac = a.compare(c, ctx).unwrap();
            if ab != Ordering::Greater && bc != Ordering::Greater {
                assert_ne!(ac, Ordering::Greater, "transitivity <=");
            }
            if ab == Ordering::Less && bc == Ordering::Less {
                assert_eq!(ac, Ordering::Less, "transitivity <");
            }
        }
        tally.add("order checks", 1);

        // 2. Uniqueness under operand shuffles & regrouping in sums and products.
        let count = 3 + (rng.below(3) as usize);
        let mut ops = Vec::with_capacity(count);
        for _ in 0..count {
            ops.push(draw_atom(rng, pool, ctx));
        }
        let s1 = Term::sum(&ops, ctx).unwrap();
        let mut shuffled = ops.clone();
        rng.shuffle(&mut shuffled);
        let s2 = Term::sum(&shuffled, ctx).unwrap();
        let split = shuffled.len() / 2;
        let left_s = Term::sum(&shuffled[..split], ctx).unwrap();
        let right_s = Term::sum(&shuffled[split..], ctx).unwrap();
        let s3 = Term::sum(&[left_s, right_s], ctx).unwrap();
        assert!(s1.equals(&s2, ctx).unwrap(), "sum commutativity");
        assert!(s1.equals(&s3, ctx).unwrap(), "sum associativity");
        assert_eq!(s1.display(ctx).unwrap(), s2.display(ctx).unwrap());
        assert_eq!(s1.display(ctx).unwrap(), s3.display(ctx).unwrap());
        tally.add("sum uniqueness", 1);

        let p1 = Term::product(&ops, ctx).unwrap();
        let p2 = Term::product(&shuffled, ctx).unwrap();
        let left_p = Term::product(&shuffled[..split], ctx).unwrap();
        let right_p = Term::product(&shuffled[split..], ctx).unwrap();
        let p3 = Term::product(&[left_p, right_p], ctx).unwrap();
        assert!(p1.equals(&p2, ctx).unwrap(), "product commutativity");
        assert!(p1.equals(&p3, ctx).unwrap(), "product associativity");
        assert_eq!(p1.display(ctx).unwrap(), p2.display(ctx).unwrap());
        assert_eq!(p1.display(ctx).unwrap(), p3.display(ctx).unwrap());
        tally.add("product uniqueness", 1);

        // 3. Constant exponent merging across opposite signs & never entering N(t).
        let c_alg = pool[rng.index(pool.len())].0.clone();
        let e1 = 1 + (rng.below(4) as i64);
        let e2 = -(1 + (rng.below(4) as i64));
        let p_pos = c_alg.power(e1, ctx).unwrap();
        let p_neg = c_alg.power(e2, ctx).unwrap();
        assert!(!p_neg.has_negative_power(), "constant never enters N(t)");
        assert!(p_neg.negative_bases(ctx).unwrap().is_empty());
        let merged = Term::product(&[p_pos.clone(), p_neg.clone()], ctx).unwrap();
        let direct = c_alg.power(e1 + e2, ctx).unwrap();
        assert!(merged.equals(&direct, ctx).unwrap(), "opposite-sign merge");
        assert_eq!(merged.display(ctx).unwrap(), direct.display(ctx).unwrap());
        tally.add("constant merge", 1);

        // 4. Negative-exponent invariant N(operands) <= N(result) when mixed with symbols.
        let x = Term::symbol("x", ctx).unwrap();
        let x_inv = x.power(-1, ctx).unwrap();
        let mixed = Term::product(&[c_alg.clone(), x_inv.clone(), p_neg.clone()], ctx).unwrap();
        let bases = mixed.negative_bases(ctx).unwrap();
        assert_eq!(bases.len(), 1);
        assert!(bases[0].equals(&x, ctx).unwrap());
        assert!(mixed.has_negative_power());
        tally.add("negative bases", 1);

        // 5. Idempotent rebuild and storage consistency on sums, products and powers.
        for item in [&s1, &p1, &merged, &mixed] {
            let rebuilt = rebuild_term(item, ctx);
            assert!(item.equals(&rebuilt, ctx).unwrap(), "idempotent rebuild");
            assert_eq!(item.storage(), rebuilt.storage(), "storage consistency");
            assert_eq!(
                item.display(ctx).unwrap(),
                rebuilt.display(ctx).unwrap(),
                "display consistency"
            );
        }
        tally.add("idempotence", 1);
    }

    pub(super) fn run() {
        let mut ctx = context();
        let pool = constant_pool(&mut ctx);
        let mut seeds = SplitMix64(ALGEBRAIC_CONSTANT_SEED);
        let mut tally = Tally::default();
        for _ in 0..CASES {
            let mut rng = SplitMix64(seeds.next());
            let mut case_ctx = context();
            check_case(&mut rng, &pool, &mut case_ctx, &mut tally);
            tally.add("cases", 1);
        }
        assert_eq!(tally.get("cases"), CASES);
        tally.require(
            "algebraic constants",
            &[
                "order checks",
                "sum uniqueness",
                "product uniqueness",
                "constant merge",
                "negative bases",
                "idempotence",
            ],
        );
    }
}

#[test]
fn term_algebraic_constants_preserve_canonical_order_and_properties() {
    algebraic_constant_properties::run();
}
