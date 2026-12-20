//! Tests of the function registry. The expected names, order and arities,
//! the slots and the identity list are written out from the tables of the
//! contract of the registry, `docs/components/registry/contract.md`, and the
//! reserved words from the words by position of the architecture, not taken
//! from the tables under test.

use super::*;
use crate::{ErrorKind, FaultKind, Result, Span};

/// The records of the contract in their order, with their names and
/// arities.
const KEYS: [(FunctionId, &str, usize); 11] = [
    (FunctionId::Sin, "sin", 1),
    (FunctionId::Cos, "cos", 1),
    (FunctionId::Tan, "tan", 1),
    (FunctionId::Asin, "asin", 1),
    (FunctionId::Acos, "acos", 1),
    (FunctionId::Atan, "atan", 1),
    (FunctionId::Exp, "exp", 1),
    (FunctionId::Log, "log", 1),
    (FunctionId::Sqrt, "sqrt", 1),
    (FunctionId::Rootn, "rootn", 2),
    (FunctionId::Abs, "abs", 1),
];

/// The special forms, whose heads are calls of the class `Formal` without a
/// record.
const SPECIAL_FORMS: [&str; 3] = ["piecewise", "derivative", "substitute"];

/// The words of the table of words by position in the architecture other
/// than the names of the registered functions and the special forms: the
/// constants and `undefined`, the literal heads, the truth values and the
/// condition heads, the heads of other start symbols, the generator `a` and
/// the names that are never constants. The predicates `is_<name>` are
/// checked by their prefix.
const RESERVED: [&str; 30] = [
    "pi",
    "i",
    "undefined",
    "root",
    "croot",
    "true",
    "false",
    "and",
    "or",
    "not",
    "defined",
    "field",
    "field_element",
    "Icc",
    "Ico",
    "Ioc",
    "Ioo",
    "Ici",
    "Iic",
    "Ioi",
    "Iio",
    "union",
    "reals",
    "a",
    "e",
    "E",
    "I",
    "Pi",
    "inf",
    "empty",
];

/// Names of no record: near misses of registered names, other function names
/// and inputs that are not identifiers.
const NON_NAMES: [&str; 52] = [
    "",
    "s",
    "si",
    "sinh",
    "cosh",
    "tanh",
    "asinh",
    "acosh",
    "atanh",
    "arcsin",
    "arccos",
    "arctan",
    "atan2",
    "Sin",
    "SIN",
    "sIn",
    "Exp",
    "LOG",
    "Abs",
    "ln",
    "log10",
    "log2",
    "lg",
    "exp2",
    "expm1",
    "sq",
    "sqr",
    "sqrtn",
    "cbrt",
    "root",
    "roots",
    "rootn2",
    "nroot",
    "abs_",
    "_abs",
    "fabs",
    "sec",
    "csc",
    "cot",
    "sinc",
    "x",
    "y",
    "f",
    "foo",
    "is_real",
    "is_positive",
    "sin ",
    " sin",
    "sin\0",
    "rootn\0\0\0",
    "sin(x)",
    "cosine",
];

/// The name of the key of a record.
fn name(record: FunctionRecord) -> &'static str {
    KEYS.iter()
        .find(|key| key.0 == record.id)
        .expect("every record has a key")
        .1
}

/// The name bytes of a record, up to its length.
fn bytes(record: &FunctionRecord) -> &[u8] {
    &record.name[..record.length]
}

#[test]
fn records_follow_the_keys_of_the_contract() {
    assert_eq!(RECORDS.len(), KEYS.len());
    for (index, (id, key, arity)) in KEYS.into_iter().enumerate() {
        let entry = RECORDS[index];
        assert_eq!(entry.id, id, "record {index}");
        assert_eq!(bytes(&entry), key.as_bytes(), "record {index}");
        assert_eq!(entry.arity, arity, "{key}");
        assert_eq!(id as usize, index, "the identifier of {key}");
        let copy = record(id);
        assert_eq!(copy.id, id, "{key}");
        assert_eq!(bytes(&copy), key.as_bytes(), "{key}");
        assert_eq!(name(copy), key);
    }
}

#[test]
fn names_are_unique_padded_identifiers() {
    for (index, entry) in RECORDS.iter().enumerate() {
        let key = name(*entry);
        assert!((1..=entry.name.len()).contains(&entry.length), "{key}");
        assert!(
            entry.name[entry.length..].iter().all(|&b| b == 0),
            "{key} is padded with zero bytes"
        );
        // The lexer reads an ASCII letter followed by letters, digits and `_`
        // as one name; a registered name starts with a letter.
        assert!(entry.name[0].is_ascii_alphabetic(), "{key}");
        assert!(
            bytes(entry)
                .iter()
                .all(|&b| b.is_ascii_alphanumeric() || b == b'_'),
            "{key}"
        );
        for other in &RECORDS[index + 1..] {
            assert_ne!(bytes(entry), bytes(other), "{key} is registered twice");
        }
    }
}

#[test]
fn lookup_finds_exactly_the_registered_names() {
    for (id, key, _) in KEYS {
        assert_eq!(lookup(key.as_bytes()), Some(id), "{key}");
        // The entry finds the same record.
        let found = resolve(key.as_bytes(), Span::new(0, key.len()));
        assert_eq!(found.ok(), Some(id), "{key}");
    }
    for s in NON_NAMES {
        assert_eq!(lookup(s.as_bytes()), None, "{s:?}");
    }
}

#[test]
fn only_rootn_takes_a_degree() {
    for (id, key, _) in KEYS {
        let entry = record(id);
        if key == "rootn" {
            assert_eq!(entry.arity, 2);
            assert_eq!(entry.roles, [FunctionRole::Operand, FunctionRole::Degree]);
        } else {
            assert_eq!(entry.arity, 1, "{key}");
            // The second position is unused and holds `Operand`.
            assert_eq!(
                entry.roles,
                [FunctionRole::Operand, FunctionRole::Operand],
                "{key}"
            );
        }
    }
}

#[test]
fn registered_names_are_not_reserved() {
    for s in SPECIAL_FORMS.into_iter().chain(RESERVED) {
        assert_eq!(lookup(s.as_bytes()), None, "{s}");
    }
    // Predicates are written `is_<name>`.
    for entry in &RECORDS {
        assert!(!bytes(entry).starts_with(b"is_"), "{}", name(*entry));
    }
}

/// A fixed linear congruential sequence for reproducible generated inputs.
///
/// When a test panics while a sequence is alive, the sequence reports its
/// seed and how many values it produced, which identify the generated case
/// that failed.
struct Sequence {
    seed: u64,
    state: u64,
    drawn: u64,
}

impl Sequence {
    fn new(seed: u64) -> Self {
        Self {
            seed,
            state: seed,
            drawn: 0,
        }
    }

    /// The next value, uniformly in `low..=high` up to the generator's bias.
    fn next_in(&mut self, low: i64, high: i64) -> i64 {
        self.state = self
            .state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        self.drawn += 1;
        let span = (high - low + 1) as u64;
        low + ((self.state >> 33) % span) as i64
    }

    /// An index below `len`, which must be positive.
    fn index(&mut self, len: usize) -> usize {
        self.next_in(0, len as i64 - 1) as usize
    }

    /// One of `items`, which must not be empty.
    fn pick<'a, T>(&mut self, items: &'a [T]) -> &'a T {
        &items[self.index(items.len())]
    }
}

impl Drop for Sequence {
    fn drop(&mut self) {
        if std::thread::panicking() {
            eprintln!(
                "generated inputs: seed {:#x}, failure after {} values were drawn",
                self.seed, self.drawn
            );
        }
    }
}

/// Runs one generated case; if it panics, reports `label`, the input that
/// reproduces the case, before the panic continues.
fn case(label: impl std::fmt::Display, check: impl FnOnce()) {
    struct Report<L: std::fmt::Display>(L);

    impl<L: std::fmt::Display> Drop for Report<L> {
        fn drop(&mut self) {
            if std::thread::panicking() {
                eprintln!("generated case failed: {}", self.0);
            }
        }
    }

    let _report = Report(label);
    check();
}

/// The registered names, the fixed non-names, the special forms and the
/// reserved words, and generated identifiers: edits of registered names and
/// random names.
fn corpus() -> Vec<String> {
    let mut names: Vec<String> = KEYS.iter().map(|k| k.1.to_owned()).collect();
    names.extend(NON_NAMES.iter().map(|s| (*s).to_owned()));
    names.extend(SPECIAL_FORMS.iter().map(|s| (*s).to_owned()));
    names.extend(RESERVED.iter().map(|s| (*s).to_owned()));
    let letters = b"abcegilnopqrstxABCLSZ";
    let tail = b"abcegilnopqrstx_029";
    let mut sequence = Sequence::new(0x5eed_f00d_0001);
    for _ in 0..400 {
        let mut s = KEYS[sequence.index(KEYS.len())].1.as_bytes().to_vec();
        let at = sequence.index(s.len() + 1);
        match sequence.index(4) {
            0 if at < s.len() => {
                s.remove(at);
            }
            1 => s.insert(at, *sequence.pick(tail)),
            2 if at < s.len() => s[at] = *sequence.pick(tail),
            _ if at < s.len() => s[at] = s[at].to_ascii_uppercase(),
            _ => s.push(*sequence.pick(tail)),
        }
        names.push(String::from_utf8(s).unwrap());
    }
    for _ in 0..400 {
        let length = sequence.index(7);
        let mut s = vec![*sequence.pick(letters)];
        for _ in 0..length {
            s.push(*sequence.pick(tail));
        }
        names.push(String::from_utf8(s).unwrap());
    }
    names
}

#[test]
fn lookup_agrees_with_the_keys_on_a_name_corpus() {
    for name in corpus() {
        case(format!("{name:?}"), || {
            let expected = KEYS.iter().find(|key| key.1 == name).map(|key| key.0);
            let found = lookup(name.as_bytes());
            assert_eq!(found, expected, "{name:?}");
            assert_eq!(
                found.map(|id| record(id).arity == 2),
                expected.map(|_| name == "rootn"),
                "{name:?}"
            );
            let span = Span::new(1, 1 + name.len());
            match expected {
                Some(id) => assert_eq!(resolve(name.as_bytes(), span).ok(), Some(id)),
                None => {
                    let error = resolve(name.as_bytes(), span).unwrap_err();
                    assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::Syntax));
                    assert_eq!(error.span(), span);
                }
            }
        });
    }
}

#[test]
fn log_value_on_the_cut_is_not_from_below() {
    // The record of `log` holds its value on the cut, the limit from above,
    // the side reached counterclockwise: $\ln \lvert u \rvert + \pi i$ at a
    // negative real $u$, so $\log(-1) = \pi i$, and not
    // $\ln \lvert u \rvert - \pi i$, the limit from below.
    let log = items(FunctionId::Log);
    assert_eq!(log.cut, FunctionCut::Logarithm);
    assert_eq!(log.closed_side, FunctionClosedSide::Above);
    assert_eq!(log.cut_value, FunctionCutValue::Logarithm);
    assert_eq!(imaginary_at_minus_one(log.cut_value), Some((1, 1)));
    assert_ne!(imaginary_at_minus_one(log.cut_value), Some((-1, 1)));
    // The principal range holds the imaginary part $\pi$, not $-\pi$.
    assert_eq!(log.principal_range, FunctionRange::LogarithmStrip);
    // Every record with a cut takes its value on the cut from above, and a
    // record without a cut has neither a side nor a value on a cut.
    for (id, key, _) in KEYS {
        let items = items(id);
        let cut = items.cut != FunctionCut::NoCut;
        assert_eq!(items.closed_side == FunctionClosedSide::Above, cut, "{key}");
        assert_eq!(
            items.closed_side == FunctionClosedSide::NoCut,
            !cut,
            "{key}"
        );
        assert_eq!(items.cut_value == FunctionCutValue::NoCut, !cut, "{key}");
    }
}

/// The imaginary part of the value on the cut at $u = -1$ that `value`
/// gives, as the variant documents it, written as the multiple $p/q$ of
/// $\pi$, or `None` where it is not a rational multiple of $\pi$ at every
/// degree.
fn imaginary_at_minus_one(value: FunctionCutValue) -> Option<(i64, i64)> {
    match value {
        // $\ln 1 + \pi i$.
        FunctionCutValue::Logarithm => Some((1, 1)),
        // $e^{i \pi / n}$, whose imaginary part is $\sin(\pi / n)$.
        FunctionCutValue::Root => None,
        FunctionCutValue::Empty | FunctionCutValue::NoCut => None,
    }
}

#[test]
fn exp_log_keeps_the_domain_of_its_left_side() {
    // $\exp(\log u)$ is undefined at $u = 0$, and $u$ is defined everywhere,
    // so the entry keeps the domain $u \ne 0$ of its left side: it is not
    // unconditional, which the call constructor would apply.
    let entry = identity(FunctionIdentityId::ExpLog);
    assert_eq!(entry.class, FunctionIdentityClass::KeepsLeftDomain);
    assert_ne!(entry.class, FunctionIdentityClass::Unconditional);
    assert_eq!(entry.condition, FunctionIdentityCondition::Nonzero);
    assert_eq!(
        entry.records[..entry.count],
        [FunctionId::Exp, FunctionId::Log]
    );
    // The condition is the domain of `log`, the inner call of the left side.
    assert_eq!(items(FunctionId::Log).domain, FunctionDomain::Nonzero);
    // $\log(\exp u) = u$ holds under the assumption on the imaginary part,
    // and is not unconditional either.
    let reverse = identity(FunctionIdentityId::LogExp);
    assert_eq!(reverse.class, FunctionIdentityClass::UnderAssumption);
    assert_eq!(reverse.condition, FunctionIdentityCondition::PrincipalStrip);
}

#[test]
fn abs_is_not_analytic() {
    assert_eq!(
        items(FunctionId::Abs).analyticity,
        FunctionAnalyticity::NotAnalytic
    );
    // The field is filled for every record, and `abs` is the only record
    // that is analytic nowhere.
    for (id, key, _) in KEYS {
        let analyticity = items(id).analyticity;
        assert_ne!(analyticity, FunctionAnalyticity::Empty, "{key}");
        assert_eq!(
            analyticity == FunctionAnalyticity::NotAnalytic,
            id == FunctionId::Abs,
            "{key}"
        );
    }
}

#[test]
fn unregistered_names_are_not_resolved() {
    // Names that a user might declare, near misses, the empty name and names
    // longer than the capacity of 8 bytes find no record, and the entry
    // reports `Syntax` with the span that its caller gives: there is no
    // table of declared functions to fall back on.
    let cases = [
        ("f", Span::new(0, 1)),
        ("g", Span::new(4, 5)),
        ("foo", Span::new(2, 5)),
        ("sinh", Span::new(0, 4)),
        ("Sin", Span::new(7, 10)),
        ("", Span::new(3, 3)),
        ("rootnrootn", Span::new(0, 10)),
        ("sqrtsqrtsqrt", Span::new(5, 17)),
        ("f", None),
    ];
    for (name, span) in cases {
        assert_eq!(lookup(name.as_bytes()), None, "{name:?}");
        let error = resolve(name.as_bytes(), span).unwrap_err();
        assert_eq!(
            error.kind(),
            ErrorKind::Fault(FaultKind::Syntax),
            "{name:?}"
        );
        assert_eq!(error.span(), span, "{name:?}");
    }
}

#[test]
fn lookup_and_record_access_take_no_context() {
    // Each binding fixes the type of a function of the registry; none takes
    // a request context, so none can charge work.
    let find: fn(&[u8]) -> Option<FunctionId> = lookup;
    let entry: fn(&[u8], Option<Span>) -> Result<FunctionId> = resolve;
    let access: fn(FunctionId) -> FunctionRecord = record;
    let slots: fn(FunctionId) -> FunctionItems = items;
    let list: fn(FunctionIdentityId) -> FunctionIdentity = identity;
    assert_eq!(find(b"log"), Some(FunctionId::Log));
    assert_eq!(find(b"ln"), None);
    assert_eq!(entry(b"log", None).ok(), Some(FunctionId::Log));
    let error = entry(b"ln", Span::new(0, 2)).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::Syntax));
    assert_eq!(access(FunctionId::Log).arity, 1);
    assert_eq!(slots(FunctionId::Log).domain, FunctionDomain::Nonzero);
    assert_eq!(
        list(FunctionIdentityId::ExpLog).records,
        [FunctionId::Exp, FunctionId::Log]
    );
}

/// The domain labels of the contract, in the order of the records.
const DOMAINS: [FunctionDomain; 11] = [
    FunctionDomain::Total,
    FunctionDomain::Total,
    FunctionDomain::CosineNonzero,
    FunctionDomain::RealUnitInterval,
    FunctionDomain::RealUnitInterval,
    FunctionDomain::Real,
    FunctionDomain::Total,
    FunctionDomain::Nonzero,
    FunctionDomain::Total,
    FunctionDomain::PositiveDegree,
    FunctionDomain::Total,
];

/// The supports of the contract.
const SUPPORTS: [FunctionSupport; 11] = [
    FunctionSupport::Complex,
    FunctionSupport::Complex,
    FunctionSupport::Complex,
    FunctionSupport::Real,
    FunctionSupport::Real,
    FunctionSupport::Real,
    FunctionSupport::Complex,
    FunctionSupport::Complex,
    FunctionSupport::Complex,
    FunctionSupport::Complex,
    FunctionSupport::Complex,
];

/// The cuts of the contract.
const CUTS: [FunctionCut; 11] = [
    FunctionCut::NoCut,
    FunctionCut::NoCut,
    FunctionCut::NoCut,
    FunctionCut::NoCut,
    FunctionCut::NoCut,
    FunctionCut::NoCut,
    FunctionCut::NoCut,
    FunctionCut::Logarithm,
    FunctionCut::Root,
    FunctionCut::RootFromDegreeTwo,
    FunctionCut::NoCut,
];

/// The closed sides of the contract.
const SIDES: [FunctionClosedSide; 11] = [
    FunctionClosedSide::NoCut,
    FunctionClosedSide::NoCut,
    FunctionClosedSide::NoCut,
    FunctionClosedSide::NoCut,
    FunctionClosedSide::NoCut,
    FunctionClosedSide::NoCut,
    FunctionClosedSide::NoCut,
    FunctionClosedSide::Above,
    FunctionClosedSide::Above,
    FunctionClosedSide::Above,
    FunctionClosedSide::NoCut,
];

/// The values on the cut of the contract.
const CUT_VALUES: [FunctionCutValue; 11] = [
    FunctionCutValue::NoCut,
    FunctionCutValue::NoCut,
    FunctionCutValue::NoCut,
    FunctionCutValue::NoCut,
    FunctionCutValue::NoCut,
    FunctionCutValue::NoCut,
    FunctionCutValue::NoCut,
    FunctionCutValue::Logarithm,
    FunctionCutValue::Root,
    FunctionCutValue::Root,
    FunctionCutValue::NoCut,
];

/// The principal ranges of the contract.
const RANGES: [FunctionRange; 11] = [
    FunctionRange::SingleValued,
    FunctionRange::SingleValued,
    FunctionRange::SingleValued,
    FunctionRange::ClosedHalfPi,
    FunctionRange::ZeroToPi,
    FunctionRange::OpenHalfPi,
    FunctionRange::SingleValued,
    FunctionRange::LogarithmStrip,
    FunctionRange::RootArgument,
    FunctionRange::RootArgument,
    FunctionRange::SingleValued,
];

/// The values at 0, 1, $-1$ and $i$ of the contract.
const POINT_VALUES: [[FunctionPointValue; 4]; 11] = [
    [
        FunctionPointValue::Zero,
        FunctionPointValue::NoValue,
        FunctionPointValue::NoValue,
        FunctionPointValue::NoValue,
    ],
    [
        FunctionPointValue::One,
        FunctionPointValue::NoValue,
        FunctionPointValue::NoValue,
        FunctionPointValue::NoValue,
    ],
    [
        FunctionPointValue::Zero,
        FunctionPointValue::NoValue,
        FunctionPointValue::NoValue,
        FunctionPointValue::NoValue,
    ],
    [
        FunctionPointValue::ZeroPi,
        FunctionPointValue::HalfPi,
        FunctionPointValue::MinusHalfPi,
        FunctionPointValue::NoValue,
    ],
    [
        FunctionPointValue::HalfPi,
        FunctionPointValue::ZeroPi,
        FunctionPointValue::Pi,
        FunctionPointValue::NoValue,
    ],
    [
        FunctionPointValue::ZeroPi,
        FunctionPointValue::QuarterPi,
        FunctionPointValue::MinusQuarterPi,
        FunctionPointValue::NoValue,
    ],
    [
        FunctionPointValue::One,
        FunctionPointValue::NoValue,
        FunctionPointValue::NoValue,
        FunctionPointValue::NoValue,
    ],
    [
        FunctionPointValue::NoValue,
        FunctionPointValue::Zero,
        FunctionPointValue::NoValue,
        FunctionPointValue::NoValue,
    ],
    [
        FunctionPointValue::Argument,
        FunctionPointValue::Argument,
        FunctionPointValue::NoValue,
        FunctionPointValue::NoValue,
    ],
    [
        FunctionPointValue::Argument,
        FunctionPointValue::Argument,
        FunctionPointValue::NoValue,
        FunctionPointValue::NoValue,
    ],
    [
        FunctionPointValue::NoValue,
        FunctionPointValue::NoValue,
        FunctionPointValue::NoValue,
        FunctionPointValue::One,
    ],
];

/// The value families of the contract.
const FAMILIES: [FunctionFamily; 11] = [
    FunctionFamily::QuarterTurns,
    FunctionFamily::QuarterTurns,
    FunctionFamily::QuarterTurns,
    FunctionFamily::NoFamily,
    FunctionFamily::NoFamily,
    FunctionFamily::NoFamily,
    FunctionFamily::NoFamily,
    FunctionFamily::NoFamily,
    FunctionFamily::PrincipalRoots,
    FunctionFamily::PrincipalRoots,
    FunctionFamily::Modulus,
];

/// The quarter-turn tables of `sin`, `cos` and `tan` in the contract; every
/// other record has `NoQuarterTurns` at each quarter turn.
const TURNS: [(FunctionId, [FunctionQuarterValue; 4]); 3] = [
    (
        FunctionId::Sin,
        [
            FunctionQuarterValue::Zero,
            FunctionQuarterValue::One,
            FunctionQuarterValue::Zero,
            FunctionQuarterValue::MinusOne,
        ],
    ),
    (
        FunctionId::Cos,
        [
            FunctionQuarterValue::One,
            FunctionQuarterValue::Zero,
            FunctionQuarterValue::MinusOne,
            FunctionQuarterValue::Zero,
        ],
    ),
    (
        FunctionId::Tan,
        [
            FunctionQuarterValue::Zero,
            FunctionQuarterValue::Undefined,
            FunctionQuarterValue::Zero,
            FunctionQuarterValue::Undefined,
        ],
    ),
];

/// The undefined points of the contract.
const UNDEFINED: [FunctionUndefinedPoints; 11] = [
    FunctionUndefinedPoints::NoPoints,
    FunctionUndefinedPoints::NoPoints,
    FunctionUndefinedPoints::OddHalfPiMultiples,
    FunctionUndefinedPoints::BeyondOneOrImaginary,
    FunctionUndefinedPoints::BeyondOneOrImaginary,
    FunctionUndefinedPoints::ImaginaryMultiples,
    FunctionUndefinedPoints::NoPoints,
    FunctionUndefinedPoints::Zero,
    FunctionUndefinedPoints::NoPoints,
    FunctionUndefinedPoints::ExcludedDegrees,
    FunctionUndefinedPoints::NoPoints,
];

/// The periods of the contract.
const PERIODS: [FunctionPeriod; 11] = [
    FunctionPeriod::TwoPi,
    FunctionPeriod::TwoPi,
    FunctionPeriod::Pi,
    FunctionPeriod::NoPeriod,
    FunctionPeriod::NoPeriod,
    FunctionPeriod::NoPeriod,
    FunctionPeriod::TwoPiI,
    FunctionPeriod::NoPeriod,
    FunctionPeriod::NoPeriod,
    FunctionPeriod::NoPeriod,
    FunctionPeriod::NoPeriod,
];

/// The parities of the contract.
const PARITIES: [FunctionParity; 11] = [
    FunctionParity::Odd,
    FunctionParity::Even,
    FunctionParity::Odd,
    FunctionParity::Odd,
    FunctionParity::Reflection,
    FunctionParity::Odd,
    FunctionParity::NoParity,
    FunctionParity::NoParity,
    FunctionParity::NoParity,
    FunctionParity::NoParity,
    FunctionParity::Even,
];

/// The sign rules of the contract.
const SIGN_RULES: [FunctionSignRule; 11] = [
    FunctionSignRule::NoSignRule,
    FunctionSignRule::NoSignRule,
    FunctionSignRule::NoSignRule,
    FunctionSignRule::NoSignRule,
    FunctionSignRule::NoSignRule,
    FunctionSignRule::NoSignRule,
    FunctionSignRule::NoSignRule,
    FunctionSignRule::NoSignRule,
    FunctionSignRule::NoSignRule,
    FunctionSignRule::NoSignRule,
    FunctionSignRule::Modulus,
];

/// The conjugate symmetries of the contract.
const CONJUGATIONS: [FunctionConjugation; 11] = [
    FunctionConjugation::OnDomain,
    FunctionConjugation::OnDomain,
    FunctionConjugation::OnDomain,
    FunctionConjugation::OnDomain,
    FunctionConjugation::OnDomain,
    FunctionConjugation::OnDomain,
    FunctionConjugation::OnDomain,
    FunctionConjugation::OffCut,
    FunctionConjugation::OffCut,
    FunctionConjugation::OffCut,
    FunctionConjugation::OnDomain,
];

/// The zeros and poles of the contract.
const ZEROS: [FunctionZerosAndPoles; 11] = [
    FunctionZerosAndPoles::MultiplesOfPi,
    FunctionZerosAndPoles::OddHalfPiMultiples,
    FunctionZerosAndPoles::TangentZerosAndPoles,
    FunctionZerosAndPoles::ZeroAtOrigin,
    FunctionZerosAndPoles::ZeroAtOne,
    FunctionZerosAndPoles::ZeroAtOrigin,
    FunctionZerosAndPoles::NoZeros,
    FunctionZerosAndPoles::ZeroAtOne,
    FunctionZerosAndPoles::ZeroAtOrigin,
    FunctionZerosAndPoles::ZeroAtOrigin,
    FunctionZerosAndPoles::ZeroAtOrigin,
];

/// The derivative formulas and regions of the contract.
const DERIVATIVES: [(FunctionDerivative, FunctionRegion); 11] = [
    (FunctionDerivative::Cosine, FunctionRegion::Domain),
    (FunctionDerivative::NegativeSine, FunctionRegion::Domain),
    (
        FunctionDerivative::InverseCosineSquared,
        FunctionRegion::Domain,
    ),
    (
        FunctionDerivative::Arcsine,
        FunctionRegion::RealOpenUnitInterval,
    ),
    (
        FunctionDerivative::Arccosine,
        FunctionRegion::RealOpenUnitInterval,
    ),
    (FunctionDerivative::Arctangent, FunctionRegion::RealLine),
    (FunctionDerivative::Itself, FunctionRegion::Domain),
    (
        FunctionDerivative::Reciprocal,
        FunctionRegion::OffCutOrRealDomain,
    ),
    (
        FunctionDerivative::RootPower,
        FunctionRegion::OffCutOrRealNonzero,
    ),
    (
        FunctionDerivative::RootPower,
        FunctionRegion::OffCutOrRealNonzero,
    ),
    (FunctionDerivative::Sign, FunctionRegion::RealNonzero),
];

/// The regular-point methods of the contract.
const EXPANSIONS: [FunctionExpansion; 11] = [
    FunctionExpansion::SineRecurrence,
    FunctionExpansion::CosineRecurrence,
    FunctionExpansion::TangentQuotient,
    FunctionExpansion::ArcsineIntegral,
    FunctionExpansion::ArccosineIntegral,
    FunctionExpansion::ArctangentIntegral,
    FunctionExpansion::ExponentialRecurrence,
    FunctionExpansion::LogarithmIntegral,
    FunctionExpansion::RootComposition,
    FunctionExpansion::RootComposition,
    FunctionExpansion::ModulusSign,
];

/// The analyticity of the contract.
const ANALYTICITY: [FunctionAnalyticity; 11] = [
    FunctionAnalyticity::Entire,
    FunctionAnalyticity::Entire,
    FunctionAnalyticity::Meromorphic,
    FunctionAnalyticity::RealAnalyticOnOpenUnitInterval,
    FunctionAnalyticity::RealAnalyticOnOpenUnitInterval,
    FunctionAnalyticity::RealAnalyticOnReals,
    FunctionAnalyticity::Entire,
    FunctionAnalyticity::OffCut,
    FunctionAnalyticity::OffCut,
    FunctionAnalyticity::OffCut,
    FunctionAnalyticity::NotAnalytic,
];

/// The property inference of the contract.
const INFERENCES: [FunctionInference; 11] = [
    FunctionInference::RealOnReals,
    FunctionInference::RealOnReals,
    FunctionInference::RealOnReals,
    FunctionInference::RealValued,
    FunctionInference::RealValued,
    FunctionInference::RealValued,
    FunctionInference::Exponential,
    FunctionInference::Logarithm,
    FunctionInference::Root,
    FunctionInference::Root,
    FunctionInference::Modulus,
];

/// The enclosure kernels of the contract.
const KERNELS: [FunctionKernel; 11] = [
    FunctionKernel::Sine,
    FunctionKernel::Cosine,
    FunctionKernel::Tangent,
    FunctionKernel::Arcsine,
    FunctionKernel::Arccosine,
    FunctionKernel::Arctangent,
    FunctionKernel::Exponential,
    FunctionKernel::Logarithm,
    FunctionKernel::Root,
    FunctionKernel::Root,
    FunctionKernel::Modulus,
];

/// The argument requirements of the contract.
const REQUIREMENTS: [FunctionRequirement; 11] = [
    FunctionRequirement::NoRequirement,
    FunctionRequirement::NoRequirement,
    FunctionRequirement::NoRequirement,
    FunctionRequirement::RealEnclosure,
    FunctionRequirement::RealEnclosure,
    FunctionRequirement::RealEnclosure,
    FunctionRequirement::NoRequirement,
    FunctionRequirement::NoRequirement,
    FunctionRequirement::NoRequirement,
    FunctionRequirement::NoRequirement,
    FunctionRequirement::NoRequirement,
];

/// The Taylor-model eligibility values of the contract.
const TAYLOR_MODELS: [FunctionTaylorModel; 11] = [
    FunctionTaylorModel::Eligible,
    FunctionTaylorModel::Eligible,
    FunctionTaylorModel::NotEligible,
    FunctionTaylorModel::NotEligible,
    FunctionTaylorModel::NotEligible,
    FunctionTaylorModel::NotEligible,
    FunctionTaylorModel::Eligible,
    FunctionTaylorModel::Eligible,
    FunctionTaylorModel::NotEligible,
    FunctionTaylorModel::NotEligible,
    FunctionTaylorModel::NotEligible,
];

/// The reproducible binary64 entries of the contract (11 of 11).
const BINARY64: [FunctionBinary64; 11] = [
    FunctionBinary64::Sine,
    FunctionBinary64::Cosine,
    FunctionBinary64::Tangent,
    FunctionBinary64::Arcsine,
    FunctionBinary64::Arccosine,
    FunctionBinary64::Arctangent,
    FunctionBinary64::Exponential,
    FunctionBinary64::Logarithm,
    FunctionBinary64::SquareRoot,
    FunctionBinary64::PrincipalRoot,
    FunctionBinary64::AbsoluteValue,
];

/// The number of records whose slot `empty` does not hold the empty variant.
fn filled(empty: fn(&FunctionItems) -> bool) -> usize {
    KEYS.iter().filter(|key| !empty(&items(key.0))).count()
}

#[test]
fn items_are_those_of_the_contract() {
    for (index, (id, key, _)) in KEYS.into_iter().enumerate() {
        let items = items(id);
        assert_eq!(items.domain, DOMAINS[index], "{key}");
        assert_eq!(items.support, SUPPORTS[index], "{key}");
        assert_eq!(items.cut, CUTS[index], "{key}");
        assert_eq!(items.closed_side, SIDES[index], "{key}");
        assert_eq!(items.cut_value, CUT_VALUES[index], "{key}");
        assert_eq!(items.principal_range, RANGES[index], "{key}");
        let points = [
            items.at_zero,
            items.at_one,
            items.at_minus_one,
            items.at_unit,
        ];
        assert_eq!(points, POINT_VALUES[index], "{key}");
        assert_eq!(items.family, FAMILIES[index], "{key}");
        let turns = TURNS
            .iter()
            .find(|turns| turns.0 == id)
            .map_or([FunctionQuarterValue::NoQuarterTurns; 4], |turns| turns.1);
        assert_eq!(items.quarter_turns, turns, "{key}");
        assert_eq!(items.undefined_points, UNDEFINED[index], "{key}");
        assert_eq!(items.period, PERIODS[index], "{key}");
        assert_eq!(items.parity, PARITIES[index], "{key}");
        assert_eq!(items.sign_rule, SIGN_RULES[index], "{key}");
        assert_eq!(items.conjugation, CONJUGATIONS[index], "{key}");
        assert_eq!(items.zeros_and_poles, ZEROS[index], "{key}");
        let derivative = (items.derivative, items.region);
        assert_eq!(derivative, DERIVATIVES[index], "{key}");
        assert_eq!(items.expansion, EXPANSIONS[index], "{key}");
        let pole = match id {
            FunctionId::Tan => FunctionPoleExpansion::TangentQuotient,
            _ => FunctionPoleExpansion::NoPoles,
        };
        assert_eq!(items.pole_expansion, pole, "{key}");
        assert_eq!(items.kernel, KERNELS[index], "{key}");
        assert_eq!(items.requirement, REQUIREMENTS[index], "{key}");
        assert_eq!(items.taylor_model, TAYLOR_MODELS[index], "{key}");
        assert_eq!(items.binary64, BINARY64[index], "{key}");
        assert_eq!(items.analyticity, ANALYTICITY[index], "{key}");
        assert_eq!(items.inference, INFERENCES[index], "{key}");
        // The 11 slots of the exemption list are empty.
        assert_eq!(items.branch_expansion, FunctionBranchExpansion::Empty);
        assert_eq!(items.at_plus_infinity, FunctionAtInfinity::Empty);
        assert_eq!(items.at_minus_infinity, FunctionAtInfinity::Empty);
        assert_eq!(items.antiderivative, FunctionAntiderivative::Empty);
        assert_eq!(items.integration_result, FunctionIntegrationResult::Empty);
        assert_eq!(items.derivative_family, FunctionDerivativeFamily::Empty);
        assert_eq!(items.summation, FunctionSummation::Empty);
        assert_eq!(items.inversion, FunctionInversion::Empty);
        assert_eq!(items.limit_rule, FunctionLimitRule::Empty);
        assert_eq!(items.output_name, FunctionOutputName::Empty);
        assert_eq!(items.dimensions, FunctionDimensions::Empty);
    }
    // All 28 non-exempt slots hold a value for each of the 11 records.
    let counts = [
        filled(|i| i.domain == FunctionDomain::Empty),
        filled(|i| i.support == FunctionSupport::Empty),
        filled(|i| i.cut == FunctionCut::Empty),
        filled(|i| i.closed_side == FunctionClosedSide::Empty),
        filled(|i| i.cut_value == FunctionCutValue::Empty),
        filled(|i| i.principal_range == FunctionRange::Empty),
        filled(|i| i.at_zero == FunctionPointValue::Empty),
        filled(|i| i.at_one == FunctionPointValue::Empty),
        filled(|i| i.at_minus_one == FunctionPointValue::Empty),
        filled(|i| i.at_unit == FunctionPointValue::Empty),
        filled(|i| i.family == FunctionFamily::Empty),
        filled(|i| i.quarter_turns.contains(&FunctionQuarterValue::Empty)),
        filled(|i| i.undefined_points == FunctionUndefinedPoints::Empty),
        filled(|i| i.period == FunctionPeriod::Empty),
        filled(|i| i.parity == FunctionParity::Empty),
        filled(|i| i.sign_rule == FunctionSignRule::Empty),
        filled(|i| i.conjugation == FunctionConjugation::Empty),
        filled(|i| i.zeros_and_poles == FunctionZerosAndPoles::Empty),
        filled(|i| i.derivative == FunctionDerivative::Empty),
        filled(|i| i.region == FunctionRegion::Empty),
        filled(|i| i.expansion == FunctionExpansion::Empty),
        filled(|i| i.pole_expansion == FunctionPoleExpansion::Empty),
        filled(|i| i.kernel == FunctionKernel::Empty),
        filled(|i| i.requirement == FunctionRequirement::Empty),
        filled(|i| i.taylor_model == FunctionTaylorModel::Empty),
        filled(|i| i.binary64 == FunctionBinary64::Empty),
        filled(|i| i.analyticity == FunctionAnalyticity::Empty),
        filled(|i| i.inference == FunctionInference::Empty),
    ];
    assert_eq!(counts, [11; 28]);
}

#[test]
fn registry_fills_asin_acos_atan_expansion_slots_with_zero_non_exempt_empty() {
    assert_eq!(
        items(FunctionId::Asin).expansion,
        FunctionExpansion::ArcsineIntegral
    );
    assert_eq!(
        items(FunctionId::Acos).expansion,
        FunctionExpansion::ArccosineIntegral
    );
    assert_eq!(
        items(FunctionId::Atan).expansion,
        FunctionExpansion::ArctangentIntegral
    );

    for (id, key, _) in KEYS {
        let entry = items(id);
        assert_ne!(entry.expansion, FunctionExpansion::Empty, "{key}");
        assert_ne!(entry.domain, FunctionDomain::Empty, "{key}");
        assert_ne!(entry.support, FunctionSupport::Empty, "{key}");
        assert_ne!(entry.cut, FunctionCut::Empty, "{key}");
        assert_ne!(entry.closed_side, FunctionClosedSide::Empty, "{key}");
        assert_ne!(entry.cut_value, FunctionCutValue::Empty, "{key}");
        assert_ne!(entry.principal_range, FunctionRange::Empty, "{key}");
        assert_ne!(entry.at_zero, FunctionPointValue::Empty, "{key}");
        assert_ne!(entry.at_one, FunctionPointValue::Empty, "{key}");
        assert_ne!(entry.at_minus_one, FunctionPointValue::Empty, "{key}");
        assert_ne!(entry.at_unit, FunctionPointValue::Empty, "{key}");
        assert_ne!(entry.family, FunctionFamily::Empty, "{key}");
        assert!(
            !entry.quarter_turns.contains(&FunctionQuarterValue::Empty),
            "{key}"
        );
        assert_ne!(
            entry.undefined_points,
            FunctionUndefinedPoints::Empty,
            "{key}"
        );
        assert_ne!(entry.period, FunctionPeriod::Empty, "{key}");
        assert_ne!(entry.parity, FunctionParity::Empty, "{key}");
        assert_ne!(entry.sign_rule, FunctionSignRule::Empty, "{key}");
        assert_ne!(entry.conjugation, FunctionConjugation::Empty, "{key}");
        assert_ne!(entry.zeros_and_poles, FunctionZerosAndPoles::Empty, "{key}");
        assert_ne!(entry.derivative, FunctionDerivative::Empty, "{key}");
        assert_ne!(entry.region, FunctionRegion::Empty, "{key}");
        assert_ne!(entry.pole_expansion, FunctionPoleExpansion::Empty, "{key}");
        assert_ne!(entry.kernel, FunctionKernel::Empty, "{key}");
        assert_ne!(entry.requirement, FunctionRequirement::Empty, "{key}");
        assert_ne!(entry.taylor_model, FunctionTaylorModel::Empty, "{key}");
        assert_ne!(entry.binary64, FunctionBinary64::Empty, "{key}");
        assert_ne!(entry.analyticity, FunctionAnalyticity::Empty, "{key}");
        assert_ne!(entry.inference, FunctionInference::Empty, "{key}");
    }
}

/// The identity list of the contract: each entry with its class, its
/// condition and the records it names.
const IDENTITY_LIST: [(
    FunctionIdentityId,
    FunctionIdentityClass,
    FunctionIdentityCondition,
    &[FunctionId],
); 10] = [
    (
        FunctionIdentityId::SqrtEqRootn,
        FunctionIdentityClass::Unconditional,
        FunctionIdentityCondition::NoCondition,
        &[FunctionId::Sqrt, FunctionId::Rootn],
    ),
    (
        FunctionIdentityId::RootnOne,
        FunctionIdentityClass::Unconditional,
        FunctionIdentityCondition::NoCondition,
        &[FunctionId::Rootn],
    ),
    (
        FunctionIdentityId::AbsAbs,
        FunctionIdentityClass::Unconditional,
        FunctionIdentityCondition::NoCondition,
        &[FunctionId::Abs],
    ),
    (
        FunctionIdentityId::RootPow,
        FunctionIdentityClass::Unconditional,
        FunctionIdentityCondition::NoCondition,
        &[FunctionId::Sqrt, FunctionId::Rootn],
    ),
    (
        FunctionIdentityId::SqrtSq,
        FunctionIdentityClass::UnderAssumption,
        FunctionIdentityCondition::Real,
        &[FunctionId::Sqrt, FunctionId::Abs],
    ),
    (
        FunctionIdentityId::LogExp,
        FunctionIdentityClass::UnderAssumption,
        FunctionIdentityCondition::PrincipalStrip,
        &[FunctionId::Log, FunctionId::Exp],
    ),
    (
        FunctionIdentityId::ExpLog,
        FunctionIdentityClass::KeepsLeftDomain,
        FunctionIdentityCondition::Nonzero,
        &[FunctionId::Exp, FunctionId::Log],
    ),
    (
        FunctionIdentityId::SinAsin,
        FunctionIdentityClass::KeepsLeftDomain,
        FunctionIdentityCondition::RealUnitInterval,
        &[FunctionId::Sin, FunctionId::Asin],
    ),
    (
        FunctionIdentityId::CosAcos,
        FunctionIdentityClass::KeepsLeftDomain,
        FunctionIdentityCondition::RealUnitInterval,
        &[FunctionId::Cos, FunctionId::Acos],
    ),
    (
        FunctionIdentityId::TanAtan,
        FunctionIdentityClass::KeepsLeftDomain,
        FunctionIdentityCondition::Real,
        &[FunctionId::Tan, FunctionId::Atan],
    ),
];

#[test]
fn identities_are_those_of_the_contract() {
    assert_eq!(IDENTITIES.len(), IDENTITY_LIST.len());
    for (index, (id, class, condition, records)) in IDENTITY_LIST.into_iter().enumerate() {
        let entry = identity(id);
        assert_eq!(entry, IDENTITIES[index], "{id:?}");
        assert_eq!(entry.id, id);
        assert_eq!(entry.class, class, "{id:?}");
        assert_eq!(entry.condition, condition, "{id:?}");
        assert!((1..=entry.records.len()).contains(&entry.count), "{id:?}");
        assert_eq!(entry.records[..entry.count], *records, "{id:?}");
        // The unused positions repeat the first record.
        assert!(
            entry.records[entry.count..]
                .iter()
                .all(|r| *r == entry.records[0]),
            "{id:?}"
        );
        // Only an entry with a condition is of a class other than
        // unconditional.
        assert_eq!(
            class == FunctionIdentityClass::Unconditional,
            condition == FunctionIdentityCondition::NoCondition,
            "{id:?}"
        );
    }
    // Every record is named by at least one entry.
    for (id, key, _) in KEYS {
        let named = IDENTITIES
            .iter()
            .any(|entry| entry.records[..entry.count].contains(&id));
        assert!(named, "{key}");
    }
}

/// Tests of the item slots that read one record against another or against
/// the documented meaning of a variant.
mod items {
    use std::cmp::Ordering;

    use crate::assumptions::{Assumptions, Property};
    use crate::context::CancelFlag;
    use crate::number::{Integer, Rational};
    use crate::numerical::framework::dispatch_registered;
    use crate::numerical::{ComplexBall, NumericStatus, Precision, RealBall, Rounding};
    use crate::term::Term;
    use crate::{Context, ErrorKind, FaultKind, Guarantee, Limits, Settled, Truth};

    use super::*;

    /// Exact complex sample point `re_rat + re_half_pi * (pi / 2) + i * (im_rat + im_half_pi * (pi / 2))`.
    #[derive(Clone, Debug, PartialEq, Eq)]
    struct Sample {
        re_rat: Rational,
        re_half_pi: i32,
        im_rat: Rational,
        im_half_pi: i32,
    }

    impl Sample {
        fn rat(re_num: i64, re_den: i64, im_num: i64, im_den: i64, ctx: &mut Context) -> Self {
            Self {
                re_rat: Rational::new(Integer::from(re_num), Integer::from(re_den), ctx).unwrap(),
                re_half_pi: 0,
                im_rat: Rational::new(Integer::from(im_num), Integer::from(im_den), ctx).unwrap(),
                im_half_pi: 0,
            }
        }

        fn real_rat(num: i64, den: i64, ctx: &mut Context) -> Self {
            Self::rat(num, den, 0, 1, ctx)
        }

        fn half_pi(k: i32) -> Self {
            Self {
                re_rat: Rational::from(0_i64),
                re_half_pi: k,
                im_rat: Rational::from(0_i64),
                im_half_pi: 0,
            }
        }

        fn imag_half_pi(k: i32) -> Self {
            Self {
                re_rat: Rational::from(0_i64),
                re_half_pi: 0,
                im_rat: Rational::from(0_i64),
                im_half_pi: k,
            }
        }

        fn from_rationals(re_rat: Rational, im_rat: Rational) -> Self {
            Self {
                re_rat,
                re_half_pi: 0,
                im_rat,
                im_half_pi: 0,
            }
        }

        fn neg(&self, ctx: &mut Context) -> Self {
            Self {
                re_rat: self.re_rat.negate(ctx).unwrap(),
                re_half_pi: -self.re_half_pi,
                im_rat: self.im_rat.negate(ctx).unwrap(),
                im_half_pi: -self.im_half_pi,
            }
        }

        fn add(&self, other: &Self, ctx: &mut Context) -> Self {
            Self {
                re_rat: self.re_rat.add(&other.re_rat, ctx).unwrap(),
                re_half_pi: self.re_half_pi + other.re_half_pi,
                im_rat: self.im_rat.add(&other.im_rat, ctx).unwrap(),
                im_half_pi: self.im_half_pi + other.im_half_pi,
            }
        }

        fn sub(&self, other: &Self, ctx: &mut Context) -> Self {
            let neg_other = other.neg(ctx);
            self.add(&neg_other, ctx)
        }

        fn scale_i32(&self, factor: i32, ctx: &mut Context) -> Self {
            let f = Rational::from(i64::from(factor));
            Self {
                re_rat: self.re_rat.multiply(&f, ctx).unwrap(),
                re_half_pi: self.re_half_pi * factor,
                im_rat: self.im_rat.multiply(&f, ctx).unwrap(),
                im_half_pi: self.im_half_pi * factor,
            }
        }

        fn is_real(&self) -> bool {
            self.im_rat.is_zero() && self.im_half_pi == 0
        }

        fn is_zero(&self) -> bool {
            self.re_rat.is_zero() && self.re_half_pi == 0 && self.is_real()
        }

        fn is_odd_half_pi(&self) -> bool {
            self.is_real() && self.re_rat.is_zero() && self.re_half_pi.rem_euclid(2) == 1
        }

        /// Exact real-part enclosure at `bits` working precision.
        fn real_ball(&self, bits: u32, max_iter: usize, ctx: &mut Context) -> RealBall {
            if self.re_half_pi == 0 {
                return RealBall::from_rational(&self.re_rat, bits, ctx).unwrap();
            }
            let pi = match RealBall::pi(bits, max_iter, ctx).unwrap() {
                Settled::Value(v) => v,
                Settled::State(s) => panic!("RealBall::pi did not settle: {s:?}"),
            };
            let coeff = Rational::new(
                Integer::from(i64::from(self.re_half_pi)),
                Integer::from(2_i64),
                ctx,
            )
            .unwrap();
            let coeff_ball = RealBall::from_rational(&coeff, bits, ctx).unwrap();
            let pi_term = pi.multiply(&coeff_ball, bits, ctx).unwrap();
            if self.re_rat.is_zero() {
                pi_term
            } else {
                let r_ball = RealBall::from_rational(&self.re_rat, bits, ctx).unwrap();
                r_ball.add(&pi_term, bits, ctx).unwrap()
            }
        }

        /// Exact imaginary-part enclosure at `bits` working precision.
        fn imag_ball(&self, bits: u32, max_iter: usize, ctx: &mut Context) -> RealBall {
            if self.im_half_pi == 0 {
                return RealBall::from_rational(&self.im_rat, bits, ctx).unwrap();
            }
            let pi = match RealBall::pi(bits, max_iter, ctx).unwrap() {
                Settled::Value(v) => v,
                Settled::State(s) => panic!("RealBall::pi did not settle: {s:?}"),
            };
            let coeff = Rational::new(
                Integer::from(i64::from(self.im_half_pi)),
                Integer::from(2_i64),
                ctx,
            )
            .unwrap();
            let coeff_ball = RealBall::from_rational(&coeff, bits, ctx).unwrap();
            let pi_term = pi.multiply(&coeff_ball, bits, ctx).unwrap();
            if self.im_rat.is_zero() {
                pi_term
            } else {
                let r_ball = RealBall::from_rational(&self.im_rat, bits, ctx).unwrap();
                r_ball.add(&pi_term, bits, ctx).unwrap()
            }
        }

        fn to_ball(&self, bits: u32, max_iter: usize, ctx: &mut Context) -> ComplexBall {
            let re = self.real_ball(bits, max_iter, ctx);
            if self.is_real() {
                ComplexBall::from_real(&re, ctx).unwrap()
            } else {
                let im = self.imag_ball(bits, max_iter, ctx);
                ComplexBall::new(&re, &im, ctx).unwrap()
            }
        }

        /// Exact sign of the real part for a real sample.
        fn sign_real(&self, ctx: &mut Context) -> Ordering {
            assert!(self.is_real(), "sign_real requires a real sample");
            if self.re_half_pi == 0 {
                return self.re_rat.compare(&Rational::from(0_i64), ctx).unwrap();
            }
            let ball = self.real_ball(96, 1024, ctx);
            if ball.lower().is_positive() {
                Ordering::Greater
            } else if ball.upper().is_negative() {
                Ordering::Less
            } else {
                panic!("real sample {self:?} straddled zero at 96 bits");
            }
        }

        fn in_unit_interval(&self, ctx: &mut Context) -> bool {
            if !self.is_real() {
                return false;
            }
            let neg_one = Rational::from(-1_i64);
            let one = Rational::from(1_i64);
            if self.re_half_pi == 0 {
                return !matches!(self.re_rat.compare(&neg_one, ctx).unwrap(), Ordering::Less)
                    && !matches!(self.re_rat.compare(&one, ctx).unwrap(), Ordering::Greater);
            }
            let ball = self.real_ball(96, 1024, ctx);
            if matches!(ball.lower().compare(&neg_one, ctx).unwrap(), Ordering::Less) {
                assert!(
                    matches!(ball.upper().compare(&neg_one, ctx).unwrap(), Ordering::Less),
                    "real sample {self:?} straddled -1"
                );
                return false;
            }
            if matches!(ball.upper().compare(&one, ctx).unwrap(), Ordering::Greater) {
                assert!(
                    matches!(ball.lower().compare(&one, ctx).unwrap(), Ordering::Greater),
                    "real sample {self:?} straddled 1"
                );
                return false;
            }
            true
        }

        fn in_open_unit_interval(&self, ctx: &mut Context) -> bool {
            if !self.is_real() {
                return false;
            }
            let neg_one = Rational::from(-1_i64);
            let one = Rational::from(1_i64);
            if self.re_half_pi == 0 {
                return matches!(
                    self.re_rat.compare(&neg_one, ctx).unwrap(),
                    Ordering::Greater
                ) && matches!(self.re_rat.compare(&one, ctx).unwrap(), Ordering::Less);
            }
            let ball = self.real_ball(96, 1024, ctx);
            matches!(
                ball.lower().compare(&neg_one, ctx).unwrap(),
                Ordering::Greater
            ) && matches!(ball.upper().compare(&one, ctx).unwrap(), Ordering::Less)
        }
    }

    fn oracle_ctx() -> Context {
        Context::new(
            Limits::new()
                .with_max_work(u64::MAX)
                .with_max_integer_bits(32_768)
                .with_max_nodes(65_536)
                .with_max_storage_bytes(4_194_304),
            CancelFlag::new(),
        )
    }

    /// Independent 40-digit rational bracket for pi, used by the independent
    /// specification oracle so it never depends on `RealBall::pi`.
    fn independent_pi_ball(bits: u32, ctx: &mut Context) -> RealBall {
        let scale = Rational::from(10_i64).power(39, ctx).unwrap();
        let lo_num =
            Rational::parse_decimal("3141592653589793238462643383279502884197", ctx).unwrap();
        let hi_num =
            Rational::parse_decimal("3141592653589793238462643383279502884198", ctx).unwrap();
        let lo = lo_num.divide(&scale, ctx).unwrap();
        let hi = hi_num.divide(&scale, ctx).unwrap();
        RealBall::from_bounds(&lo, &hi, bits, ctx).unwrap()
    }

    /// Exact sample converted to a `ComplexBall` using the independent pi
    /// bracket (for independent specification checks).
    fn sample_to_independent_ball(u: &Sample, bits: u32, ctx: &mut Context) -> ComplexBall {
        let pi = independent_pi_ball(bits, ctx);
        let half = RealBall::from_rational(
            &Rational::new(Integer::from(1_i64), Integer::from(2_i64), ctx).unwrap(),
            bits,
            ctx,
        )
        .unwrap();
        let half_pi = pi.multiply(&half, bits, ctx).unwrap();
        let re = if u.re_half_pi == 0 {
            RealBall::from_rational(&u.re_rat, bits, ctx).unwrap()
        } else {
            let k = RealBall::from_rational(&Rational::from(i64::from(u.re_half_pi)), bits, ctx)
                .unwrap();
            let term = half_pi.multiply(&k, bits, ctx).unwrap();
            if u.re_rat.is_zero() {
                term
            } else {
                RealBall::from_rational(&u.re_rat, bits, ctx)
                    .unwrap()
                    .add(&term, bits, ctx)
                    .unwrap()
            }
        };
        if u.is_real() {
            return ComplexBall::from_real(&re, ctx).unwrap();
        }
        let im = if u.im_half_pi == 0 {
            RealBall::from_rational(&u.im_rat, bits, ctx).unwrap()
        } else {
            let k = RealBall::from_rational(&Rational::from(i64::from(u.im_half_pi)), bits, ctx)
                .unwrap();
            let term = half_pi.multiply(&k, bits, ctx).unwrap();
            if u.im_rat.is_zero() {
                term
            } else {
                RealBall::from_rational(&u.im_rat, bits, ctx)
                    .unwrap()
                    .add(&term, bits, ctx)
                    .unwrap()
            }
        };
        ComplexBall::new(&re, &im, ctx).unwrap()
    }

    /// Independent pure-rational complex exponential oracle via argument
    /// halving (`w = z / 2^k` with `|w| <= 1/2`), direct Taylor summation
    /// through degree 32 with rigorous remainder bound, and `k` squarings.
    /// Uses only basic interval arithmetic (`add`, `multiply`, `from_bounds`)
    /// and never calls `enclose_exp`, `enclose_sin`, `enclose_cos`, or `f64`.
    fn independent_exp(z: &ComplexBall, bits: u32, ctx: &mut Context) -> ComplexBall {
        let half = Rational::new(Integer::from(1_i64), Integer::from(2_i64), ctx).unwrap();
        let mut halvings = 0_u32;
        let mut w = z.clone();
        loop {
            let norm_ub = w.abs(bits, ctx).unwrap().upper().clone();
            if !matches!(norm_ub.compare(&half, ctx).unwrap(), Ordering::Greater) {
                break;
            }
            let half_ball = ComplexBall::from_rational(&half, bits, ctx).unwrap();
            w = w.multiply(&half_ball, bits, ctx).unwrap();
            halvings += 1;
        }
        let one = ComplexBall::from_rational(&Rational::from(1_i64), bits, ctx).unwrap();
        let mut sum = one.clone();
        let mut term = one;
        for k in 1_i64..=32 {
            let inv_k = Rational::new(Integer::from(1_i64), Integer::from(k), ctx).unwrap();
            let inv_k_ball = ComplexBall::from_rational(&inv_k, bits, ctx).unwrap();
            term = term
                .multiply(&w, bits, ctx)
                .unwrap()
                .multiply(&inv_k_ball, bits, ctx)
                .unwrap();
            sum = sum.add(&term, bits, ctx).unwrap();
        }
        // For `|w| <= 1/2`, `sum_{k >= 33} |w|^k / k! <= (1/2)^33 / (33! * (1 - 1/2)) < 10^-45`.
        // Use a conservative rational remainder bound of `10^-35` on both parts.
        let rem = Rational::from(10_i64).power(-35, ctx).unwrap();
        let neg_rem = rem.negate(ctx).unwrap();
        let err_box = RealBall::from_bounds(&neg_rem, &rem, bits, ctx).unwrap();
        let err_complex = ComplexBall::new(&err_box, &err_box, ctx).unwrap();
        let mut result = sum.add(&err_complex, bits, ctx).unwrap();
        for _ in 0..halvings {
            result = result.multiply(&result, bits, ctx).unwrap();
        }
        result
    }

    /// Independent complex sine oracle: `(exp(i*z) - exp(-i*z)) / (2*i)`.
    fn independent_sin(z: &ComplexBall, bits: u32, ctx: &mut Context) -> ComplexBall {
        let zero = RealBall::from_rational(&Rational::from(0_i64), bits, ctx).unwrap();
        let one = RealBall::from_rational(&Rational::from(1_i64), bits, ctx).unwrap();
        let imag_unit = ComplexBall::new(&zero, &one, ctx).unwrap();
        let iz = imag_unit.multiply(z, bits, ctx).unwrap();
        let neg_iz = iz.negate(ctx).unwrap();
        let e_pos = independent_exp(&iz, bits, ctx);
        let e_neg = independent_exp(&neg_iz, bits, ctx);
        let diff = e_pos.subtract(&e_neg, bits, ctx).unwrap();
        let two_i = ComplexBall::new(
            &zero,
            &RealBall::from_rational(&Rational::from(2_i64), bits, ctx).unwrap(),
            ctx,
        )
        .unwrap();
        match diff.divide(&two_i, bits, ctx).unwrap() {
            Settled::Value(v) => v,
            Settled::State(s) => panic!("independent_sin division unsettled: {s:?}"),
        }
    }

    /// Independent complex cosine oracle: `(exp(i*z) + exp(-i*z)) / 2`.
    fn independent_cos(z: &ComplexBall, bits: u32, ctx: &mut Context) -> ComplexBall {
        let zero = RealBall::from_rational(&Rational::from(0_i64), bits, ctx).unwrap();
        let one = RealBall::from_rational(&Rational::from(1_i64), bits, ctx).unwrap();
        let imag_unit = ComplexBall::new(&zero, &one, ctx).unwrap();
        let iz = imag_unit.multiply(z, bits, ctx).unwrap();
        let neg_iz = iz.negate(ctx).unwrap();
        let e_pos = independent_exp(&iz, bits, ctx);
        let e_neg = independent_exp(&neg_iz, bits, ctx);
        let sum = e_pos.add(&e_neg, bits, ctx).unwrap();
        let half = ComplexBall::from_rational(
            &Rational::new(Integer::from(1_i64), Integer::from(2_i64), ctx).unwrap(),
            bits,
            ctx,
        )
        .unwrap();
        sum.multiply(&half, bits, ctx).unwrap()
    }

    /// Independent complex tangent oracle: `sin(z) / cos(z)`.
    fn independent_tan(z: &ComplexBall, bits: u32, ctx: &mut Context) -> ComplexBall {
        let s = independent_sin(z, bits, ctx);
        let c = independent_cos(z, bits, ctx);
        match s.divide(&c, bits, ctx).unwrap() {
            Settled::Value(v) => v,
            Settled::State(st) => panic!("independent_tan division unsettled: {st:?}"),
        }
    }

    fn real_ball_intersects(a: &RealBall, b: &RealBall, ctx: &mut Context) -> bool {
        !matches!(
            a.lower().compare(b.upper(), ctx).unwrap(),
            Ordering::Greater
        ) && !matches!(
            b.lower().compare(a.upper(), ctx).unwrap(),
            Ordering::Greater
        )
    }

    fn complex_ball_intersects(a: &ComplexBall, b: &ComplexBall, ctx: &mut Context) -> bool {
        real_ball_intersects(a.real(), b.real(), ctx)
            && real_ball_intersects(a.imaginary(), b.imaginary(), ctx)
    }

    /// Checks `|a - b|_upper <= tol * (1 + |b|_upper)` in exact rational arithmetic.
    fn complex_ball_within_rel_tol(
        a: &ComplexBall,
        b: &ComplexBall,
        tol: &Rational,
        bits: u32,
        ctx: &mut Context,
    ) -> bool {
        let diff = a.subtract(b, bits, ctx).unwrap();
        let diff_ub = diff.abs(bits, ctx).unwrap().upper().clone();
        let b_ub = b.abs(bits, ctx).unwrap().upper().clone();
        let one_plus_b = Rational::from(1_i64).add(&b_ub, ctx).unwrap();
        let limit = tol.multiply(&one_plus_b, ctx).unwrap();
        !matches!(diff_ub.compare(&limit, ctx).unwrap(), Ordering::Greater)
    }

    /// The degrees at which a record is checked: a `sqrt` call is a root of
    /// degree 2, and `rootn` is checked from degree 0 on.
    fn degrees(id: FunctionId) -> Vec<u32> {
        match id {
            FunctionId::Rootn => vec![0, 1, 2, 3, 4],
            _ => vec![2],
        }
    }

    /// Operands around the special points of every record: the exact 24
    /// baseline samples (10 real rationals, 9 quarter turns `k * pi / 2`,
    /// and 5 non-real complex rationals).
    fn samples(ctx: &mut Context) -> Vec<Sample> {
        let mut out = Vec::with_capacity(24);
        for (num, den) in [
            (0, 1),
            (1, 1),
            (-1, 1),
            (1, 2),
            (-1, 2),
            (2, 1),
            (-2, 1),
            (3, 10),
            (-17, 10),
            (3, 1),
        ] {
            out.push(Sample::real_rat(num, den, ctx));
        }
        for k in -4_i32..=4 {
            out.push(Sample::half_pi(k));
        }
        for (re_n, re_d, im_n, im_d) in [
            (0, 1, 1, 1),
            (0, 1, -1, 1),
            (1, 1, 1, 1),
            (-2, 1, 1, 2),
            (3, 10, -17, 10),
        ] {
            out.push(Sample::rat(re_n, re_d, im_n, im_d, ctx));
        }
        assert_eq!(out.len(), 24);
        out
    }

    /// Whether the domain condition `domain` holds at `u` with `degree`, as
    /// the variant documents it.
    fn admits(domain: FunctionDomain, u: &Sample, degree: u32, ctx: &mut Context) -> bool {
        match domain {
            FunctionDomain::Total => true,
            FunctionDomain::CosineNonzero => !u.is_odd_half_pi(),
            FunctionDomain::RealUnitInterval => u.in_unit_interval(ctx),
            FunctionDomain::Real => u.is_real(),
            FunctionDomain::Nonzero => !u.is_zero(),
            FunctionDomain::PositiveDegree => degree >= 1,
            FunctionDomain::Empty => panic!("empty domain slot"),
        }
    }

    /// Certified enclosure semantics of `id` at `u` (degree `degree` for
    /// `rootn`), evaluated via `dispatch_registered` in pure rational interval
    /// arithmetic. Returns `None` iff `u` (or `degree`) is outside the domain.
    fn semantics(
        id: FunctionId,
        u: &Sample,
        degree: u32,
        bits: u32,
        ctx: &mut Context,
    ) -> Option<ComplexBall> {
        let prec_bits = 32_u32;
        let precision = Precision::new(prec_bits, Rounding::NearestEven, ctx).unwrap();
        let u_ball = u.to_ball(bits, precision.max_iterations(), ctx);
        let root_deg = match id {
            FunctionId::Rootn => Some(degree),
            _ => None,
        };
        match dispatch_registered(id, &u_ball, root_deg, &precision, bits, ctx) {
            Ok(res) => {
                assert_eq!(res.guarantee(), Guarantee::Certified, "{id:?} at {u:?}");
                match res.status() {
                    NumericStatus::Converged => Some(res.enclosure().unwrap().clone()),
                    NumericStatus::IndeterminateDomain => None,
                    other => panic!("unexpected numeric status {other:?} for {id:?} at {u:?}"),
                }
            }
            Err(err) if err.kind() == ErrorKind::Fault(FaultKind::OutsideDomain) => None,
            Err(err) => panic!("unexpected error {err:?} for {id:?} at {u:?}"),
        }
    }

    #[test]
    fn items_follow_the_records() {
        for (id, key, _) in KEYS {
            assert_eq!(items(id), ITEMS[id as usize], "{key}");
            // The quarter-turn values are filled exactly for that family.
            let filled = items(id)
                .quarter_turns
                .iter()
                .filter(|v| **v != FunctionQuarterValue::NoQuarterTurns)
                .count();
            match items(id).family {
                FunctionFamily::QuarterTurns => assert_eq!(filled, 4, "{key}"),
                FunctionFamily::Empty
                | FunctionFamily::NoFamily
                | FunctionFamily::PrincipalRoots
                | FunctionFamily::Modulus => assert_eq!(filled, 0, "{key}"),
            }
        }
    }

    /// The exact points of the value slots.
    #[derive(Clone, Copy, Debug, PartialEq)]
    enum Point {
        Zero,
        One,
        MinusOne,
        Unit,
    }

    impl Point {
        const ALL: [Point; 4] = [Point::Zero, Point::One, Point::MinusOne, Point::Unit];

        fn slot(self, items: FunctionItems) -> FunctionPointValue {
            match self {
                Point::Zero => items.at_zero,
                Point::One => items.at_one,
                Point::MinusOne => items.at_minus_one,
                Point::Unit => items.at_unit,
            }
        }
    }

    /// The registered special values of the contract: $\sin 0$, $\cos 0$,
    /// $\tan 0$, $\exp 0$, $\log 1$, `asin`, `acos` and `atan` at $-1$, 0
    /// and 1, `sqrt` and `rootn` at 0 and 1, and $\lvert i \rvert$.
    const VALUES: [(FunctionId, Point); 19] = [
        (FunctionId::Sin, Point::Zero),
        (FunctionId::Cos, Point::Zero),
        (FunctionId::Tan, Point::Zero),
        (FunctionId::Exp, Point::Zero),
        (FunctionId::Log, Point::One),
        (FunctionId::Asin, Point::MinusOne),
        (FunctionId::Asin, Point::Zero),
        (FunctionId::Asin, Point::One),
        (FunctionId::Acos, Point::MinusOne),
        (FunctionId::Acos, Point::Zero),
        (FunctionId::Acos, Point::One),
        (FunctionId::Atan, Point::MinusOne),
        (FunctionId::Atan, Point::Zero),
        (FunctionId::Atan, Point::One),
        (FunctionId::Sqrt, Point::Zero),
        (FunctionId::Sqrt, Point::One),
        (FunctionId::Rootn, Point::Zero),
        (FunctionId::Rootn, Point::One),
        (FunctionId::Abs, Point::Unit),
    ];

    /// How a registered value is built.
    #[derive(Debug, PartialEq)]
    enum Form {
        /// An integer.
        Integer,
        /// The argument itself.
        Argument,
        /// The product of a rational and $\pi$.
        PiMultiple,
    }

    /// The form in which `value` is built, as the variant documents it.
    fn form(value: FunctionPointValue) -> Option<Form> {
        match value {
            FunctionPointValue::Empty | FunctionPointValue::NoValue => None,
            FunctionPointValue::Zero | FunctionPointValue::One => Some(Form::Integer),
            FunctionPointValue::Argument => Some(Form::Argument),
            FunctionPointValue::ZeroPi
            | FunctionPointValue::HalfPi
            | FunctionPointValue::MinusHalfPi
            | FunctionPointValue::Pi
            | FunctionPointValue::QuarterPi
            | FunctionPointValue::MinusQuarterPi => Some(Form::PiMultiple),
        }
    }

    #[test]
    fn values_are_built_in_the_form_of_their_record() {
        // The contract fixes the form in which the call constructor builds a
        // value, which decides the nodes that it builds and so the work of a
        // call: the inverse trigonometric functions write every value as a
        // multiple of $\pi$, 0 as $0 \pi$; the roots return their argument
        // at their fixed points 0 and 1; the other records build an integer.
        for (id, point) in VALUES {
            let expected = match id {
                FunctionId::Asin | FunctionId::Acos | FunctionId::Atan => Form::PiMultiple,
                FunctionId::Sqrt | FunctionId::Rootn => Form::Argument,
                _ => Form::Integer,
            };
            assert_eq!(
                form(point.slot(items(id))),
                Some(expected),
                "{id:?} at {point:?}"
            );
        }
        // Every other point has no registered value.
        for (id, key, _) in KEYS {
            for point in Point::ALL {
                let registered = VALUES.contains(&(id, point));
                assert_eq!(
                    form(point.slot(items(id))).is_some(),
                    registered,
                    "{key} at {point:?}"
                );
            }
        }
    }

    /// The domain label that `domain` gives at the degree `degree`: a degree
    /// that is a positive integer meets `PositiveDegree` for every operand.
    fn domain_at(domain: FunctionDomain, degree: u32) -> FunctionDomain {
        match domain {
            FunctionDomain::PositiveDegree if degree >= 1 => FunctionDomain::Total,
            other => other,
        }
    }

    /// The cut that `cut` gives at the degree `degree`.
    fn cut_at(cut: FunctionCut, degree: u32) -> FunctionCut {
        match cut {
            FunctionCut::RootFromDegreeTwo if degree >= 2 => FunctionCut::Root,
            FunctionCut::RootFromDegreeTwo => FunctionCut::NoCut,
            other => other,
        }
    }

    /// The undefined points that `points` gives at the degree `degree`: a
    /// degree that is a positive integer is not excluded, and the operand
    /// has no undefined point.
    fn undefined_at(points: FunctionUndefinedPoints, degree: u32) -> FunctionUndefinedPoints {
        match points {
            FunctionUndefinedPoints::ExcludedDegrees if degree >= 1 => {
                FunctionUndefinedPoints::NoPoints
            }
            other => other,
        }
    }

    /// The binary64 entry that `entry` gives at the degree `degree`: degree 2
    /// of `PrincipalRoot` is the square root.
    fn binary64_at(entry: FunctionBinary64, degree: u32) -> FunctionBinary64 {
        match entry {
            FunctionBinary64::PrincipalRoot if degree == 2 => FunctionBinary64::SquareRoot,
            other => other,
        }
    }

    /// The items of a record at the degree `degree`.
    fn at_degree(items: FunctionItems, degree: u32) -> FunctionItems {
        FunctionItems {
            domain: domain_at(items.domain, degree),
            cut: cut_at(items.cut, degree),
            undefined_points: undefined_at(items.undefined_points, degree),
            binary64: binary64_at(items.binary64, degree),
            ..items
        }
    }

    #[test]
    fn sqrt_has_the_items_of_rootn_of_degree_two() {
        // `sqrt_eq_rootn`: every slot means the same for `sqrt` and for
        // `rootn` of degree 2. The four slots that depend on the degree are
        // compared at degree 2 through the labels that they give there; the
        // other 35 slots are equal.
        let (sqrt, rootn) = (items(FunctionId::Sqrt), items(FunctionId::Rootn));
        assert_eq!(at_degree(sqrt, 2), sqrt);
        assert_eq!(at_degree(rootn, 2), sqrt);
        for point in Point::ALL {
            assert_eq!(point.slot(sqrt), point.slot(rootn), "{point:?}");
        }
        // At degree 1 the root has no cut and is not `sqrt`.
        assert_eq!(cut_at(rootn.cut, 1), FunctionCut::NoCut);
        assert_ne!(at_degree(rootn, 1), sqrt);
    }

    #[test]
    fn domains_are_those_of_the_specification() {
        let mut ctx = oracle_ctx();
        let sample_points = samples(&mut ctx);
        for (index, (id, key, _)) in KEYS.into_iter().enumerate() {
            assert_eq!(items(id).domain, DOMAINS[index], "{key}");
            for u in &sample_points {
                for degree in degrees(id) {
                    assert_eq!(
                        admits(items(id).domain, u, degree, &mut ctx),
                        semantics(id, u, degree, 80, &mut ctx).is_some(),
                        "{key} at {u:?} of degree {degree}"
                    );
                }
            }
        }
    }

    #[test]
    fn only_the_inverse_functions_are_real_only() {
        let mut ctx = oracle_ctx();
        let sample_points = samples(&mut ctx);
        for (id, key, _) in KEYS {
            let real_only = sample_points
                .iter()
                .all(|u| match semantics(id, u, 2, 80, &mut ctx) {
                    Some(v) => u.is_real() && v.is_real(),
                    None => true,
                });
            assert_eq!(
                matches!(items(id).support, FunctionSupport::Real),
                real_only,
                "{key}"
            );
            assert_eq!(real_only, matches!(key, "asin" | "acos" | "atan"), "{key}");
        }
    }

    /// The cut that `cut` describes at `degree`: `None` without a cut, and
    /// otherwise whether the record is defined and continuous at the branch
    /// point 0.
    fn cut_continuous_at_zero(cut: FunctionCut, degree: u32) -> Option<bool> {
        match cut {
            FunctionCut::NoCut => None,
            FunctionCut::Logarithm => Some(false),
            FunctionCut::Root => Some(true),
            FunctionCut::RootFromDegreeTwo => (degree >= 2).then_some(true),
            FunctionCut::Empty => panic!("empty cut slot"),
        }
    }

    #[test]
    fn cuts_are_those_of_the_specification() {
        let mut ctx = oracle_ctx();
        for (index, (id, key, _)) in KEYS.into_iter().enumerate() {
            assert_eq!(items(id).cut, CUTS[index], "{key}");
        }
        let expected = |id: FunctionId, degree: u32| match id {
            FunctionId::Log => Some(false),
            FunctionId::Sqrt => Some(true),
            FunctionId::Rootn if degree >= 2 => Some(true),
            _ => None,
        };
        let eps = Rational::from(10_i64).power(-9, &mut ctx).unwrap();
        let neg_eps = eps.negate(&mut ctx).unwrap();
        let jump_threshold =
            Rational::new(Integer::from(1_i64), Integer::from(1_000_i64), &mut ctx).unwrap();
        let cont_threshold = Rational::from(10_i64).power(-6, &mut ctx).unwrap();
        let tiny = Rational::from(10_i64).power(-40, &mut ctx).unwrap();
        let neg_tiny = tiny.negate(&mut ctx).unwrap();
        let zero_rat = Rational::from(0_i64);

        for (id, key, _) in KEYS {
            for degree in degrees(id).into_iter().filter(|&d| d != 0) {
                assert_eq!(
                    cut_continuous_at_zero(items(id).cut, degree),
                    expected(id, degree),
                    "{key} of degree {degree}"
                );
                // The values jump across the negative real axis exactly when
                // there is a cut, and never across the positive real axis.
                for (re_n, re_d) in [(-3_i64, 1_i64), (-1, 1), (-1, 2), (1, 2), (2, 1)] {
                    let re_r =
                        Rational::new(Integer::from(re_n), Integer::from(re_d), &mut ctx).unwrap();
                    let above_u = Sample::from_rationals(re_r.clone(), eps.clone());
                    let below_u = Sample::from_rationals(re_r, neg_eps.clone());
                    let above = semantics(id, &above_u, degree, 80, &mut ctx);
                    let below = semantics(id, &below_u, degree, 80, &mut ctx);
                    let jumps = match (above, below) {
                        (Some(a), Some(b)) => {
                            let diff = a.subtract(&b, 80, &mut ctx).unwrap();
                            let norm = diff.abs(80, &mut ctx).unwrap();
                            if matches!(
                                norm.lower().compare(&jump_threshold, &mut ctx).unwrap(),
                                Ordering::Greater
                            ) {
                                true
                            } else {
                                assert!(
                                    matches!(
                                        norm.upper().compare(&jump_threshold, &mut ctx).unwrap(),
                                        Ordering::Less
                                    ),
                                    "{key} of degree {degree} straddled jump threshold at {re_n}/{re_d}"
                                );
                                false
                            }
                        }
                        _ => false,
                    };
                    assert_eq!(
                        jumps,
                        re_n < 0 && expected(id, degree).is_some(),
                        "{key} of degree {degree} at {re_n}/{re_d}"
                    );
                }
                if let Some(continuous) = expected(id, degree) {
                    let zero_u = Sample::real_rat(0, 1, &mut ctx);
                    let at_zero = semantics(id, &zero_u, degree, 80, &mut ctx);
                    assert_eq!(at_zero.is_some(), continuous, "{key}");
                    if let Some(v) = at_zero {
                        let near_points = [
                            Sample::from_rationals(tiny.clone(), zero_rat.clone()),
                            Sample::from_rationals(neg_tiny.clone(), zero_rat.clone()),
                            Sample::from_rationals(zero_rat.clone(), tiny.clone()),
                        ];
                        for near in near_points {
                            let w = semantics(id, &near, degree, 80, &mut ctx).unwrap();
                            let diff = w.subtract(&v, 80, &mut ctx).unwrap();
                            let norm_ub = diff.abs(80, &mut ctx).unwrap().upper().clone();
                            assert!(
                                matches!(
                                    norm_ub.compare(&cont_threshold, &mut ctx).unwrap(),
                                    Ordering::Less
                                ),
                                "{key} of degree {degree} near zero: {norm_ub}"
                            );
                        }
                    }
                }
            }
        }
    }

    /// An exact real value `r + q * pi`, with `r` and `q` as reduced fractions.
    type ExactValue = ((i64, i64), (i64, i64));

    /// The exact value that `value` registers at `point`, as the variant
    /// documents it.
    fn registered_exact(value: FunctionPointValue, point: Point) -> Option<ExactValue> {
        let pi_mul = |q: (i64, i64)| Some(((0, 1), q));
        let point_rat = |p: Point| match p {
            Point::Zero => Some((0, 1)),
            Point::One => Some((1, 1)),
            Point::MinusOne => Some((-1, 1)),
            Point::Unit => None,
        };
        match value {
            FunctionPointValue::Empty | FunctionPointValue::NoValue => None,
            FunctionPointValue::Zero => Some(((0, 1), (0, 1))),
            FunctionPointValue::One => Some(((1, 1), (0, 1))),
            FunctionPointValue::Argument => {
                Some((point_rat(point).expect("a real argument"), (0, 1)))
            }
            FunctionPointValue::ZeroPi => pi_mul((0, 1)),
            FunctionPointValue::HalfPi => pi_mul((1, 2)),
            FunctionPointValue::MinusHalfPi => pi_mul((-1, 2)),
            FunctionPointValue::Pi => pi_mul((1, 1)),
            FunctionPointValue::QuarterPi => pi_mul((1, 4)),
            FunctionPointValue::MinusQuarterPi => pi_mul((-1, 4)),
        }
    }

    const SPECIAL_EXACT_VALUES: [(FunctionId, Point, ExactValue); 19] = [
        (FunctionId::Sin, Point::Zero, ((0, 1), (0, 1))),
        (FunctionId::Cos, Point::Zero, ((1, 1), (0, 1))),
        (FunctionId::Tan, Point::Zero, ((0, 1), (0, 1))),
        (FunctionId::Exp, Point::Zero, ((1, 1), (0, 1))),
        (FunctionId::Log, Point::One, ((0, 1), (0, 1))),
        (FunctionId::Asin, Point::MinusOne, ((0, 1), (-1, 2))),
        (FunctionId::Asin, Point::Zero, ((0, 1), (0, 1))),
        (FunctionId::Asin, Point::One, ((0, 1), (1, 2))),
        (FunctionId::Acos, Point::MinusOne, ((0, 1), (1, 1))),
        (FunctionId::Acos, Point::Zero, ((0, 1), (1, 2))),
        (FunctionId::Acos, Point::One, ((0, 1), (0, 1))),
        (FunctionId::Atan, Point::MinusOne, ((0, 1), (-1, 4))),
        (FunctionId::Atan, Point::Zero, ((0, 1), (0, 1))),
        (FunctionId::Atan, Point::One, ((0, 1), (1, 4))),
        (FunctionId::Sqrt, Point::Zero, ((0, 1), (0, 1))),
        (FunctionId::Sqrt, Point::One, ((1, 1), (0, 1))),
        (FunctionId::Rootn, Point::Zero, ((0, 1), (0, 1))),
        (FunctionId::Rootn, Point::One, ((1, 1), (0, 1))),
        (FunctionId::Abs, Point::Unit, ((1, 1), (0, 1))),
    ];

    #[test]
    fn special_values_are_those_of_the_specification() {
        let mut ctx = oracle_ctx();
        let tol = Rational::from(10_i64).power(-9, &mut ctx).unwrap();
        let pi_ball = independent_pi_ball(96, &mut ctx);
        for (id, key, _) in KEYS {
            for point in Point::ALL {
                let expected = SPECIAL_EXACT_VALUES
                    .iter()
                    .find(|(i, p, _)| *i == id && *p == point)
                    .map(|v| v.2);
                let value = registered_exact(point.slot(items(id)), point);
                assert_eq!(value, expected, "{key} at {point:?}");
                if let Some(((rn, rd), (qn, qd))) = value {
                    let r = Rational::new(Integer::from(rn), Integer::from(rd), &mut ctx).unwrap();
                    let q = Rational::new(Integer::from(qn), Integer::from(qd), &mut ctx).unwrap();
                    let exact_re = RealBall::from_rational(&r, 96, &mut ctx)
                        .unwrap()
                        .add(
                            &RealBall::from_rational(&q, 96, &mut ctx)
                                .unwrap()
                                .multiply(&pi_ball, 96, &mut ctx)
                                .unwrap(),
                            96,
                            &mut ctx,
                        )
                        .unwrap();
                    let exact_ball = ComplexBall::from_real(&exact_re, &mut ctx).unwrap();
                    let sample = match point {
                        Point::Zero => Sample::real_rat(0, 1, &mut ctx),
                        Point::One => Sample::real_rat(1, 1, &mut ctx),
                        Point::MinusOne => Sample::real_rat(-1, 1, &mut ctx),
                        Point::Unit => Sample::rat(0, 1, 1, 1, &mut ctx),
                    };
                    for degree in degrees(id).into_iter().filter(|&d| d != 0) {
                        let v = semantics(id, &sample, degree, 96, &mut ctx).unwrap();
                        assert!(
                            complex_ball_intersects(&v, &exact_ball, &mut ctx),
                            "{key} at {point:?}: {v} does not intersect {exact_ball}"
                        );
                        assert!(
                            complex_ball_within_rel_tol(&v, &exact_ball, &tol, 96, &mut ctx),
                            "{key} at {point:?}: {v} not within 1e-9 of {exact_ball}"
                        );
                    }
                }
            }
        }
    }

    /// The exact integer values at quarter turns 0, 1, 2 and 3 registered by a
    /// slot, with `None` for an undefined point.
    fn quarter_turn_values(entry: FunctionItems) -> Option<[Option<i64>; 4]> {
        match entry.family {
            FunctionFamily::QuarterTurns => Some(entry.quarter_turns.map(|v| match v {
                FunctionQuarterValue::Zero => Some(0),
                FunctionQuarterValue::One => Some(1),
                FunctionQuarterValue::MinusOne => Some(-1),
                FunctionQuarterValue::Undefined => None,
                FunctionQuarterValue::Empty | FunctionQuarterValue::NoQuarterTurns => {
                    panic!("a quarter turn without a value")
                }
            })),
            FunctionFamily::NoFamily | FunctionFamily::PrincipalRoots | FunctionFamily::Modulus => {
                None
            }
            FunctionFamily::Empty => panic!("empty family slot"),
        }
    }

    #[test]
    fn quarter_turns_are_the_values_at_multiples_of_half_pi() {
        let mut ctx = oracle_ctx();
        let tol = Rational::from(10_i64).power(-9, &mut ctx).unwrap();
        let expected = |key: &str| match key {
            "sin" => Some([Some(0), Some(1), Some(0), Some(-1)]),
            "cos" => Some([Some(1), Some(0), Some(-1), Some(0)]),
            "tan" => Some([Some(0), None, Some(0), None]),
            _ => None,
        };
        for (id, key, _) in KEYS {
            let turns = quarter_turn_values(items(id));
            assert_eq!(turns, expected(key), "{key}");
            let Some(turns) = turns else {
                continue;
            };
            for k in -8_i32..=8 {
                let u = Sample::half_pi(k);
                let value = semantics(id, &u, 2, 96, &mut ctx);
                let index = k.rem_euclid(4) as usize;
                match (turns[index], value) {
                    (Some(t), Some(v)) => {
                        let target =
                            ComplexBall::from_rational(&Rational::from(t), 96, &mut ctx).unwrap();
                        assert!(
                            complex_ball_intersects(&v, &target, &mut ctx),
                            "{key} at {k}*pi/2: {v} does not enclose {t}"
                        );
                        assert!(
                            complex_ball_within_rel_tol(&v, &target, &tol, 96, &mut ctx),
                            "{key} at {k}*pi/2: {v} too wide"
                        );
                    }
                    (None, None) => {}
                    (_, other) => panic!("{key} at {k}*pi/2: {other:?}"),
                }
            }
        }
    }

    #[test]
    fn root_values_are_the_principal_roots() {
        let mut ctx = oracle_ctx();
        let tol = Rational::from(10_i64).power(-9, &mut ctx).unwrap();
        for (id, key, _) in KEYS {
            assert_eq!(
                matches!(items(id).family, FunctionFamily::PrincipalRoots),
                matches!(key, "sqrt" | "rootn"),
                "{key}"
            );
        }
        for u in samples(&mut ctx) {
            let v = semantics(FunctionId::Rootn, &u, 1, 96, &mut ctx).unwrap();
            let u_ball = u.to_ball(96, 1024, &mut ctx);
            assert!(
                complex_ball_intersects(&v, &u_ball, &mut ctx),
                "rootn({u:?}, 1): {v} vs {u_ball}"
            );
            assert!(
                complex_ball_within_rel_tol(&v, &u_ball, &tol, 96, &mut ctx),
                "rootn({u:?}, 1) width"
            );
        }
        let cases = [
            ((9, 4), (3, 2, 0, 1)),
            ((-4, 1), (0, 1, 2, 1)),
            ((49, 1), (7, 1, 0, 1)),
        ];
        for ((sq_n, sq_d), (r_re_n, r_re_d, r_im_n, r_im_d)) in cases {
            let sq = Sample::real_rat(sq_n, sq_d, &mut ctx);
            let target =
                Sample::rat(r_re_n, r_re_d, r_im_n, r_im_d, &mut ctx).to_ball(96, 1024, &mut ctx);
            for id in [FunctionId::Sqrt, FunctionId::Rootn] {
                let v = semantics(id, &sq, 2, 96, &mut ctx).unwrap();
                assert!(
                    complex_ball_intersects(&v, &target, &mut ctx),
                    "{id:?} of {sq_n}/{sq_d}: {v} vs {target}"
                );
                assert!(
                    complex_ball_within_rel_tol(&v, &target, &tol, 96, &mut ctx),
                    "{id:?} of {sq_n}/{sq_d} width"
                );
            }
        }
    }

    #[test]
    fn periods_are_those_of_the_specification() {
        let mut ctx = oracle_ctx();
        let tol = Rational::from(10_i64).power(-9, &mut ctx).unwrap();
        let sample_points = samples(&mut ctx);
        for (index, (id, key, _)) in KEYS.into_iter().enumerate() {
            assert_eq!(items(id).period, PERIODS[index], "{key}");
            let shift = match items(id).period {
                FunctionPeriod::NoPeriod => continue,
                FunctionPeriod::TwoPi => Sample::half_pi(4),
                FunctionPeriod::Pi => Sample::half_pi(2),
                FunctionPeriod::TwoPiI => Sample::imag_half_pi(4),
                FunctionPeriod::Empty => panic!("empty period slot"),
            };
            for u in &sample_points {
                for k in [-2_i32, -1, 1, 3] {
                    let delta = shift.scale_i32(k, &mut ctx);
                    let shifted = u.add(&delta, &mut ctx);
                    match (
                        semantics(id, u, 2, 96, &mut ctx),
                        semantics(id, &shifted, 2, 96, &mut ctx),
                    ) {
                        (Some(a), Some(b)) => {
                            assert!(
                                complex_ball_intersects(&b, &a, &mut ctx),
                                "{key} at {u:?} shifted by {k}: {b} vs {a}"
                            );
                            assert!(
                                complex_ball_within_rel_tol(&b, &a, &tol, 96, &mut ctx),
                                "{key} at {u:?} shifted by {k}: relative diff too large"
                            );
                        }
                        (None, None) => {}
                        (a, b) => panic!("{key} at {u:?} shifted by {k}: {a:?} and {b:?}"),
                    }
                }
            }
        }
    }

    #[test]
    fn parities_are_those_of_the_specification() {
        let mut ctx = oracle_ctx();
        let sample_points = samples(&mut ctx);
        let pi_ball = ComplexBall::from_real(&independent_pi_ball(96, &mut ctx), &mut ctx).unwrap();
        let holds = |id: FunctionId,
                     transform: fn(&ComplexBall, &ComplexBall, &mut Context) -> ComplexBall,
                     ctx: &mut Context| {
            sample_points.iter().all(|u| {
                let neg_u = u.neg(ctx);
                match (
                    semantics(id, &neg_u, 3, 96, ctx),
                    semantics(id, u, 3, 96, ctx),
                ) {
                    (Some(a), Some(b)) => {
                        let expected = transform(&b, &pi_ball, ctx);
                        complex_ball_intersects(&a, &expected, ctx)
                    }
                    _ => true,
                }
            })
        };
        let odd = |v: &ComplexBall, _pi: &ComplexBall, ctx: &mut Context| v.negate(ctx).unwrap();
        let even = |v: &ComplexBall, _pi: &ComplexBall, _ctx: &mut Context| v.clone();
        let reflection =
            |v: &ComplexBall, pi: &ComplexBall, ctx: &mut Context| pi.subtract(v, 96, ctx).unwrap();
        for (index, (id, key, _)) in KEYS.into_iter().enumerate() {
            assert_eq!(items(id).parity, PARITIES[index], "{key}");
            match items(id).parity {
                FunctionParity::Odd => assert!(holds(id, odd, &mut ctx), "{key}"),
                FunctionParity::Even => assert!(holds(id, even, &mut ctx), "{key}"),
                FunctionParity::Reflection => assert!(holds(id, reflection, &mut ctx), "{key}"),
                FunctionParity::NoParity => assert!(
                    !holds(id, odd, &mut ctx)
                        && !holds(id, even, &mut ctx)
                        && !holds(id, reflection, &mut ctx),
                    "{key}"
                ),
                FunctionParity::Empty => panic!("empty parity slot"),
            }
        }
    }

    #[test]
    fn only_abs_has_sign_rules() {
        let mut ctx = oracle_ctx();
        let tol = Rational::from(10_i64).power(-9, &mut ctx).unwrap();
        for (id, key, _) in KEYS {
            let modulus = matches!(items(id).sign_rule, FunctionSignRule::Modulus);
            assert_eq!(modulus, key == "abs", "{key}");
        }
        for u in samples(&mut ctx).into_iter().filter(Sample::is_real) {
            let v = semantics(FunctionId::Abs, &u, 2, 96, &mut ctx).unwrap();
            let expected_sample = if matches!(u.sign_real(&mut ctx), Ordering::Less) {
                u.neg(&mut ctx)
            } else {
                u.clone()
            };
            let expected = expected_sample.to_ball(96, 1024, &mut ctx);
            assert!(
                complex_ball_intersects(&v, &expected, &mut ctx),
                "abs({u:?}): {v} vs {expected}"
            );
            assert!(
                complex_ball_within_rel_tol(&v, &expected, &tol, 96, &mut ctx),
                "abs({u:?}) width"
            );
        }
    }

    /// Evaluates the registered derivative formula `rule` at operand `u` of a
    /// call of degree `degree` whose value is `value`, in certified rational
    /// interval arithmetic.
    fn derivative_formula(
        rule: FunctionDerivative,
        u: &Sample,
        u_ball: &ComplexBall,
        value: &ComplexBall,
        degree: u32,
        bits: u32,
        ctx: &mut Context,
    ) -> ComplexBall {
        let one = ComplexBall::from_rational(&Rational::from(1_i64), bits, ctx).unwrap();
        match rule {
            FunctionDerivative::Cosine => semantics(FunctionId::Cos, u, 2, bits, ctx).unwrap(),
            FunctionDerivative::NegativeSine => semantics(FunctionId::Sin, u, 2, bits, ctx)
                .unwrap()
                .negate(ctx)
                .unwrap(),
            FunctionDerivative::InverseCosineSquared => {
                let c = semantics(FunctionId::Cos, u, 2, bits, ctx).unwrap();
                let c2 = c.multiply(&c, bits, ctx).unwrap();
                match one.divide(&c2, bits, ctx).unwrap() {
                    Settled::Value(v) => v,
                    Settled::State(s) => panic!("cos^-2 unsettled: {s:?}"),
                }
            }
            FunctionDerivative::Arcsine | FunctionDerivative::Arccosine => {
                let u2 = u_ball.multiply(u_ball, bits, ctx).unwrap();
                let diff = one.subtract(&u2, bits, ctx).unwrap();
                let root = match diff.root(2, bits, 1024, ctx).unwrap() {
                    Settled::Value(v) => v,
                    Settled::State(s) => panic!("sqrt(1 - u^2) unsettled: {s:?}"),
                };
                let inv = match one.divide(&root, bits, ctx).unwrap() {
                    Settled::Value(v) => v,
                    Settled::State(s) => panic!("1/sqrt(1 - u^2) unsettled: {s:?}"),
                };
                if matches!(rule, FunctionDerivative::Arccosine) {
                    inv.negate(ctx).unwrap()
                } else {
                    inv
                }
            }
            FunctionDerivative::Arctangent => {
                let u2 = u_ball.multiply(u_ball, bits, ctx).unwrap();
                let denom = one.add(&u2, bits, ctx).unwrap();
                match one.divide(&denom, bits, ctx).unwrap() {
                    Settled::Value(v) => v,
                    Settled::State(s) => panic!("1/(1 + u^2) unsettled: {s:?}"),
                }
            }
            FunctionDerivative::Itself => value.clone(),
            FunctionDerivative::Reciprocal => match one.divide(u_ball, bits, ctx).unwrap() {
                Settled::Value(v) => v,
                Settled::State(s) => panic!("1/u unsettled: {s:?}"),
            },
            FunctionDerivative::RootPower => {
                let mut power = one;
                for _ in 1..degree {
                    power = power.multiply(value, bits, ctx).unwrap();
                }
                let inv_deg = ComplexBall::from_rational(
                    &Rational::new(Integer::from(1_i64), Integer::from(i64::from(degree)), ctx)
                        .unwrap(),
                    bits,
                    ctx,
                )
                .unwrap();
                match inv_deg.divide(&power, bits, ctx).unwrap() {
                    Settled::Value(v) => v,
                    Settled::State(s) => panic!("root derivative unsettled: {s:?}"),
                }
            }
            FunctionDerivative::Sign => {
                let sign = match u.sign_real(ctx) {
                    Ordering::Greater => 1_i64,
                    Ordering::Less => -1_i64,
                    Ordering::Equal => 0_i64,
                };
                ComplexBall::from_rational(&Rational::from(sign), bits, ctx).unwrap()
            }
            FunctionDerivative::Empty => panic!("empty derivative slot"),
        }
    }

    /// Whether `region` holds the operand `u`, along a real path when `real`
    /// is true (where `u` is real), and along a complex path otherwise.
    fn in_region(region: FunctionRegion, u: &Sample, real: bool, ctx: &mut Context) -> bool {
        let off_cut = !(u.is_real() && !matches!(u.sign_real(ctx), Ordering::Greater));
        match region {
            FunctionRegion::Domain => true,
            FunctionRegion::OffCutOrRealDomain => off_cut || real,
            FunctionRegion::OffCutOrRealNonzero => off_cut || (real && !u.is_zero()),
            FunctionRegion::RealOpenUnitInterval => real && u.in_open_unit_interval(ctx),
            FunctionRegion::RealLine => real,
            FunctionRegion::RealNonzero => real && !u.is_zero(),
            FunctionRegion::Empty => panic!("empty region slot"),
        }
    }

    /// Whether `semantics` of `id` at degree `degree` is differentiable at `u`
    /// along the real axis (when `real` is true) or in the complex plane,
    /// tested via exact-rational one-sided difference quotients.
    fn differentiable(
        id: FunctionId,
        u: &Sample,
        degree: u32,
        real: bool,
        ctx: &mut Context,
    ) -> bool {
        let bits = 96_u32;
        let Some(value) = semantics(id, u, degree, bits, ctx) else {
            return false;
        };
        let step = Rational::from(10_i64).power(-7, ctx).unwrap();
        let neg_step = step.negate(ctx).unwrap();
        let zero = Rational::from(0_i64);
        let mut directions = vec![
            Sample::from_rationals(step.clone(), zero.clone()),
            Sample::from_rationals(neg_step.clone(), zero.clone()),
        ];
        if !real {
            directions.push(Sample::from_rationals(zero.clone(), step));
            directions.push(Sample::from_rationals(zero, neg_step));
        }
        let mut quotients = Vec::with_capacity(directions.len());
        for direction in directions {
            let shifted = u.add(&direction, ctx);
            match semantics(id, &shifted, degree, bits, ctx) {
                Some(near) => {
                    let dir_ball = direction.to_ball(bits, 1024, ctx);
                    let diff = near.subtract(&value, bits, ctx).unwrap();
                    let q = match diff.divide(&dir_ball, bits, ctx).unwrap() {
                        Settled::Value(v) => v,
                        Settled::State(s) => panic!("difference quotient unsettled: {s:?}"),
                    };
                    quotients.push(q);
                }
                None => return false,
            }
        }
        let bound = Rational::from(10_000_i64);
        let rel_tol = Rational::new(Integer::from(1_i64), Integer::from(1_000_i64), ctx).unwrap();
        let first = &quotients[0];
        quotients.iter().all(|q| {
            let norm_ub = q.abs(bits, ctx).unwrap().upper().clone();
            matches!(norm_ub.compare(&bound, ctx).unwrap(), Ordering::Less)
                && complex_ball_within_rel_tol(q, first, &rel_tol, bits, ctx)
        })
    }

    #[test]
    fn derivatives_are_those_of_the_specification() {
        let mut ctx = oracle_ctx();
        for (index, (id, key, _)) in KEYS.into_iter().enumerate() {
            assert_eq!(
                (items(id).derivative, items(id).region),
                DERIVATIVES[index],
                "{key}"
            );
        }
        let bits = 96_u32;
        let step = Rational::from(10_i64).power(-6, &mut ctx).unwrap();
        let zero = Rational::from(0_i64);
        let tol = Rational::from(10_i64).power(-5, &mut ctx).unwrap();
        let sample_points = samples(&mut ctx);
        let mut checked = 0_usize;

        for (id, key, _) in KEYS {
            let entry = items(id);
            for degree in degrees(id).into_iter().filter(|&d| d != 0) {
                for u in &sample_points {
                    let Some(value) = semantics(id, u, degree, bits, &mut ctx) else {
                        continue;
                    };
                    let u_ball = u.to_ball(bits, 1024, &mut ctx);
                    for real in [true, false] {
                        if (real && !u.is_real()) || !in_region(entry.region, u, real, &mut ctx) {
                            continue;
                        }
                        let expected = derivative_formula(
                            entry.derivative,
                            u,
                            &u_ball,
                            &value,
                            degree,
                            bits,
                            &mut ctx,
                        );
                        let mut directions =
                            vec![Sample::from_rationals(step.clone(), zero.clone())];
                        if !real {
                            directions.push(Sample::from_rationals(zero.clone(), step.clone()));
                        }
                        for direction in directions {
                            let after_u = u.add(&direction, &mut ctx);
                            let before_u = u.sub(&direction, &mut ctx);
                            let after = semantics(id, &after_u, degree, bits, &mut ctx).unwrap();
                            let before = semantics(id, &before_u, degree, bits, &mut ctx).unwrap();
                            let two_dir = direction
                                .add(&direction, &mut ctx)
                                .to_ball(bits, 1024, &mut ctx);
                            let diff = after.subtract(&before, bits, &mut ctx).unwrap();
                            let quotient = match diff.divide(&two_dir, bits, &mut ctx).unwrap() {
                                Settled::Value(v) => v,
                                Settled::State(s) => panic!("centered quotient unsettled: {s:?}"),
                            };
                            assert!(
                                complex_ball_within_rel_tol(
                                    &quotient, &expected, &tol, bits, &mut ctx
                                ),
                                "{key} of degree {degree} at {u:?}: {quotient} is not {expected}"
                            );
                            checked += 1;
                        }
                    }
                }
            }
        }
        assert!(checked > 300, "{checked}");
    }

    #[test]
    fn regions_hold_exactly_where_the_records_are_differentiable() {
        let mut ctx = oracle_ctx();
        let sample_points = samples(&mut ctx);
        for (id, key, _) in KEYS {
            for degree in degrees(id).into_iter().filter(|&d| d >= 2) {
                for u in &sample_points {
                    if semantics(id, u, degree, 96, &mut ctx).is_none() {
                        continue;
                    }
                    for real in [true, false] {
                        if real && !u.is_real() {
                            continue;
                        }
                        assert_eq!(
                            in_region(items(id).region, u, real, &mut ctx),
                            differentiable(id, u, degree, real, &mut ctx),
                            "{key} of degree {degree} at {u:?} on a real path: {real}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn expansions_are_those_of_the_baseline() {
        let mut ctx = oracle_ctx();
        let bits = 96_u32;
        let sample_points = samples(&mut ctx);
        for (index, (id, key, _)) in KEYS.into_iter().enumerate() {
            assert_eq!(items(id).expansion, EXPANSIONS[index], "{key}");
        }
        for (id, key, _) in KEYS {
            let entry = items(id);
            match entry.expansion {
                FunctionExpansion::ExponentialRecurrence => {
                    assert_eq!(entry.derivative, FunctionDerivative::Itself, "{key}");
                }
                FunctionExpansion::SineRecurrence | FunctionExpansion::CosineRecurrence => {
                    assert_eq!(
                        super::items(FunctionId::Sin).derivative,
                        FunctionDerivative::Cosine
                    );
                    assert_eq!(
                        super::items(FunctionId::Cos).derivative,
                        FunctionDerivative::NegativeSine
                    );
                }
                FunctionExpansion::LogarithmIntegral => {
                    assert_eq!(entry.derivative, FunctionDerivative::Reciprocal, "{key}");
                    assert_eq!(entry.cut, FunctionCut::Logarithm, "{key}");
                }
                FunctionExpansion::ArcsineIntegral => {
                    assert_eq!(entry.derivative, FunctionDerivative::Arcsine, "{key}");
                    assert_eq!(entry.region, FunctionRegion::RealOpenUnitInterval, "{key}");
                }
                FunctionExpansion::ArccosineIntegral => {
                    assert_eq!(entry.derivative, FunctionDerivative::Arccosine, "{key}");
                    assert_eq!(entry.region, FunctionRegion::RealOpenUnitInterval, "{key}");
                }
                FunctionExpansion::ArctangentIntegral => {
                    assert_eq!(entry.derivative, FunctionDerivative::Arctangent, "{key}");
                    assert_eq!(entry.region, FunctionRegion::RealLine, "{key}");
                }
                FunctionExpansion::TangentQuotient => {
                    for u in &sample_points {
                        if let Some(v) = semantics(id, u, 2, bits, &mut ctx) {
                            let s = semantics(FunctionId::Sin, u, 2, bits, &mut ctx).unwrap();
                            let c = semantics(FunctionId::Cos, u, 2, bits, &mut ctx).unwrap();
                            let quotient = match s.divide(&c, bits, &mut ctx).unwrap() {
                                Settled::Value(q) => q,
                                Settled::State(st) => panic!("tan quotient unsettled: {st:?}"),
                            };
                            assert!(
                                complex_ball_intersects(&v, &quotient, &mut ctx),
                                "{key} at {u:?}: {v} vs {quotient}"
                            );
                        }
                    }
                }
                FunctionExpansion::RootComposition => {
                    for degree in degrees(id).into_iter().filter(|&d| d != 0) {
                        let deg_ball = ComplexBall::from_rational(
                            &Rational::from(i64::from(degree)),
                            bits,
                            &mut ctx,
                        )
                        .unwrap();
                        for u in sample_points.iter().filter(|u| !u.is_zero()) {
                            let logged = semantics(FunctionId::Log, u, 2, bits, &mut ctx).unwrap();
                            let scaled = match logged.divide(&deg_ball, bits, &mut ctx).unwrap() {
                                Settled::Value(q) => q,
                                Settled::State(st) => panic!("log/deg unsettled: {st:?}"),
                            };
                            let prec = Precision::new(64, Rounding::NearestEven, &mut ctx).unwrap();
                            let composition = dispatch_registered(
                                FunctionId::Exp,
                                &scaled,
                                None,
                                &prec,
                                bits,
                                &mut ctx,
                            )
                            .unwrap()
                            .enclosure()
                            .unwrap()
                            .clone();
                            let v = semantics(id, u, degree, bits, &mut ctx).unwrap();
                            assert!(
                                complex_ball_intersects(&v, &composition, &mut ctx),
                                "{key} of degree {degree} at {u:?}: {v} vs {composition}"
                            );
                        }
                    }
                }
                FunctionExpansion::ModulusSign => {
                    assert_eq!(entry.sign_rule, FunctionSignRule::Modulus, "{key}");
                    for u in sample_points.iter().filter(|u| u.is_real()) {
                        let v = semantics(id, u, 2, bits, &mut ctx).unwrap();
                        let expected_sample = if matches!(u.sign_real(&mut ctx), Ordering::Greater)
                        {
                            u.clone()
                        } else {
                            u.neg(&mut ctx)
                        };
                        let expected = expected_sample.to_ball(bits, 1024, &mut ctx);
                        assert!(
                            complex_ball_intersects(&v, &expected, &mut ctx),
                            "abs({u:?}): {v} vs {expected}"
                        );
                    }
                }
                FunctionExpansion::Empty => panic!("empty expansion slot for {key}"),
            }
        }
    }

    /// Whether the values of `id` at degree `degree`, or their slope, grow
    /// without bound as the real operand approaches `p` from either side where
    /// the record is defined.
    fn singular_at(id: FunctionId, p: &Sample, degree: u32, ctx: &mut Context) -> bool {
        let bits = 96_u32;
        let step = Rational::from(10_i64).power(-7, ctx).unwrap();
        let half_step = step.divide(&Rational::from(2_i64), ctx).unwrap();
        let zero = Rational::from(0_i64);
        let threshold = Rational::from(1_000_i64);
        [1_i32, -1].into_iter().any(|side| {
            let s = Rational::from(i64::from(side));
            let d1 = Sample::from_rationals(step.multiply(&s, ctx).unwrap(), zero.clone());
            let d2 = Sample::from_rationals(half_step.multiply(&s, ctx).unwrap(), zero.clone());
            let near = semantics(id, &p.add(&d1, ctx), degree, bits, ctx);
            let nearer = semantics(id, &p.add(&d2, ctx), degree, bits, ctx);
            match (near, nearer) {
                (Some(a), Some(b)) => {
                    let diff = a.subtract(&b, bits, ctx).unwrap();
                    let norm_lb = diff.abs(bits, ctx).unwrap().lower().clone();
                    let slope_lb = norm_lb.divide(&half_step, ctx).unwrap();
                    matches!(
                        slope_lb.compare(&threshold, ctx).unwrap(),
                        Ordering::Greater
                    )
                }
                _ => false,
            }
        })
    }

    /// Whether `id` has a pole at `p`: the value itself grows large from both
    /// real sides of `p` while `p` lies outside the domain.
    fn pole_at(id: FunctionId, p: &Sample, degree: u32, ctx: &mut Context) -> bool {
        let bits = 96_u32;
        if semantics(id, p, degree, bits, ctx).is_some() {
            return false;
        }
        let step = Rational::from(10_i64).power(-7, ctx).unwrap();
        let zero = Rational::from(0_i64);
        let threshold = Rational::from(1_000_i64);
        [1_i32, -1].into_iter().all(|side| {
            let s = Rational::from(i64::from(side));
            let d = Sample::from_rationals(step.multiply(&s, ctx).unwrap(), zero.clone());
            match semantics(id, &p.add(&d, ctx), degree, bits, ctx) {
                Some(v) => {
                    let norm_lb = v.abs(bits, ctx).unwrap().lower().clone();
                    matches!(norm_lb.compare(&threshold, ctx).unwrap(), Ordering::Greater)
                }
                None => false,
            }
        })
    }

    #[test]
    fn singular_points_are_those_of_the_baseline() {
        let mut ctx = oracle_ctx();
        // Adapted for the split slots: `pole_expansion` and `zeros_and_poles`
        // are filled for all 11 records (only `tan` has poles), while
        // `branch_expansion` remains on the exemption list until release 0.5.
        for (index, (id, key, _)) in KEYS.into_iter().enumerate() {
            let entry = items(id);
            let expected_pole = if id == FunctionId::Tan {
                FunctionPoleExpansion::TangentQuotient
            } else {
                FunctionPoleExpansion::NoPoles
            };
            assert_eq!(entry.pole_expansion, expected_pole, "{key}");
            assert_eq!(entry.zeros_and_poles, ZEROS[index], "{key}");
            assert_eq!(
                entry.pole_expansion == FunctionPoleExpansion::TangentQuotient,
                entry.zeros_and_poles == FunctionZerosAndPoles::TangentZerosAndPoles,
                "{key}"
            );
            assert_eq!(
                entry.branch_expansion,
                FunctionBranchExpansion::Empty,
                "{key}"
            );
        }

        let points = [
            Sample::real_rat(0, 1, &mut ctx),
            Sample::real_rat(1, 1, &mut ctx),
            Sample::real_rat(-1, 1, &mut ctx),
            Sample::half_pi(1),
            Sample::half_pi(-1),
            Sample::real_rat(2, 1, &mut ctx),
            Sample::real_rat(-2, 1, &mut ctx),
            Sample::real_rat(1, 2, &mut ctx),
        ];

        for (id, key, _) in KEYS {
            let entry = items(id);
            for degree in degrees(id).into_iter().filter(|&d| d >= 2) {
                let has_pole = points.iter().any(|p| pole_at(id, p, degree, &mut ctx));
                assert_eq!(
                    has_pole,
                    entry.pole_expansion != FunctionPoleExpansion::NoPoles,
                    "{key} pole check at degree {degree}"
                );
                let has_singularity = points.iter().any(|p| singular_at(id, p, degree, &mut ctx));
                let expected_singular = entry.pole_expansion != FunctionPoleExpansion::NoPoles
                    || entry.cut != FunctionCut::NoCut
                    || entry.region == FunctionRegion::RealOpenUnitInterval;
                assert_eq!(
                    has_singularity, expected_singular,
                    "{key} singularity check at degree {degree}"
                );
            }
        }

        // `log` has no value at 0, and its real values decrease below `-2*k`
        // as the operand tends to 0 from the right (`10^-k`).
        let zero_u = Sample::real_rat(0, 1, &mut ctx);
        assert!(semantics(FunctionId::Log, &zero_u, 2, 96, &mut ctx).is_none());
        let mut previous: Option<Rational> = None;
        for k in [2_i64, 4, 8, 16] {
            let x = Rational::from(10_i64).power(-k, &mut ctx).unwrap();
            let u = Sample::from_rationals(x, Rational::from(0_i64));
            let v = semantics(FunctionId::Log, &u, 2, 96, &mut ctx).unwrap();
            assert!(v.is_real(), "log(10^-{k}) must be real");
            let upper = v.real().upper().clone();
            let bound = Rational::from(-2 * k);
            assert!(
                matches!(upper.compare(&bound, &mut ctx).unwrap(), Ordering::Less),
                "log(10^-{k}) upper {upper} not < {bound}"
            );
            if let Some(prev) = previous {
                assert!(
                    matches!(upper.compare(&prev, &mut ctx).unwrap(), Ordering::Less),
                    "log(10^-{k}) did not decrease strictly"
                );
            }
            previous = Some(v.real().lower().clone());
        }
    }

    #[test]
    fn kernels_and_requirements_are_those_of_the_baseline() {
        for (index, (id, key, _)) in KEYS.into_iter().enumerate() {
            let entry = items(id);
            assert_eq!(entry.binary64, BINARY64[index], "{key}");
            assert_eq!(entry.kernel, KERNELS[index], "{key}");
            assert_eq!(entry.requirement, REQUIREMENTS[index], "{key}");
            assert_eq!(
                matches!(entry.requirement, FunctionRequirement::RealEnclosure),
                matches!(key, "asin" | "acos" | "atan"),
                "{key}"
            );
        }
    }

    /// Whether `kernel` runs on the real part of the enclosure.
    fn is_real_kernel(kernel: FunctionKernel) -> bool {
        match kernel {
            FunctionKernel::Arcsine | FunctionKernel::Arccosine | FunctionKernel::Arctangent => {
                true
            }
            FunctionKernel::Sine
            | FunctionKernel::Cosine
            | FunctionKernel::Tangent
            | FunctionKernel::Exponential
            | FunctionKernel::Logarithm
            | FunctionKernel::Root
            | FunctionKernel::Modulus => false,
            FunctionKernel::Empty => panic!("empty kernel slot"),
        }
    }

    #[test]
    fn real_kernels_run_exactly_on_real_enclosures() {
        let mut ctx = oracle_ctx();
        let sample_points = samples(&mut ctx);
        for (id, key, _) in KEYS {
            let entry = items(id);
            let real = is_real_kernel(entry.kernel);
            assert_eq!(
                real,
                matches!(entry.requirement, FunctionRequirement::RealEnclosure),
                "{key}"
            );
            assert_eq!(
                real,
                matches!(entry.support, FunctionSupport::Real),
                "{key}"
            );
            let real_result = real || matches!(entry.kernel, FunctionKernel::Modulus);
            let real_values = sample_points
                .iter()
                .all(|u| semantics(id, u, 2, 80, &mut ctx).is_none_or(|v| v.is_real()));
            assert_eq!(real_result, real_values, "{key}");
            assert_eq!(
                real_result,
                matches!(
                    entry.inference,
                    FunctionInference::RealValued | FunctionInference::Modulus
                ),
                "{key}"
            );
        }
    }

    #[test]
    fn only_the_root_heads_have_the_root_kernel() {
        // Only `sqrt` and `rootn` use `FunctionKernel::Root`, and only they
        // accept a root degree in `dispatch_registered`.
        let mut ctx = oracle_ctx();
        let precision = Precision::new(32, Rounding::NearestEven, &mut ctx).unwrap();
        let two = ComplexBall::from_rational(&Rational::from(2_i64), 64, &mut ctx).unwrap();
        for (id, key, _) in KEYS {
            let is_root = matches!(id, FunctionId::Sqrt | FunctionId::Rootn);
            assert_eq!(
                matches!(items(id).kernel, FunctionKernel::Root),
                is_root,
                "{key}"
            );
            if !is_root {
                let err =
                    dispatch_registered(id, &two, Some(2), &precision, 64, &mut ctx).unwrap_err();
                assert_eq!(
                    err.kind(),
                    ErrorKind::Fault(FaultKind::OutsideDomain),
                    "{key} must reject a degree"
                );
            }
        }
        // `sqrt` accepts `None` or `Some(2)` and rejects any other degree;
        // `rootn` accepts positive degrees `[1, 2, 3, 300]`.
        assert_eq!(
            dispatch_registered(FunctionId::Sqrt, &two, None, &precision, 64, &mut ctx)
                .unwrap()
                .status(),
            NumericStatus::Converged
        );
        assert_eq!(
            dispatch_registered(FunctionId::Sqrt, &two, Some(2), &precision, 64, &mut ctx)
                .unwrap()
                .status(),
            NumericStatus::Converged
        );
        for n in [1_u32, 2, 3, 300] {
            let res =
                dispatch_registered(FunctionId::Rootn, &two, Some(n), &precision, 64, &mut ctx)
                    .unwrap();
            assert_eq!(res.status(), NumericStatus::Converged, "rootn degree {n}");
        }
    }

    #[test]
    fn only_sin_cos_exp_and_log_are_taylor_eligible() {
        for (id, key, _) in KEYS {
            assert_eq!(
                matches!(items(id).taylor_model, FunctionTaylorModel::Eligible),
                matches!(key, "sin" | "cos" | "exp" | "log"),
                "{key}"
            );
        }
        // An eligible record has a derivative formula valid on its whole real
        // domain, and the formula names only eligible records, the call itself,
        // or an integer power of the operand.
        for (id, key, _) in KEYS {
            let entry = items(id);
            match entry.taylor_model {
                FunctionTaylorModel::NotEligible => continue,
                FunctionTaylorModel::Eligible => {}
                FunctionTaylorModel::Empty => panic!("empty taylor_model slot for {key}"),
            }
            assert!(
                matches!(
                    entry.region,
                    FunctionRegion::Domain | FunctionRegion::OffCutOrRealDomain
                ),
                "{key}"
            );
            let named = match entry.derivative {
                FunctionDerivative::Cosine => Some(FunctionId::Cos),
                FunctionDerivative::NegativeSine => Some(FunctionId::Sin),
                FunctionDerivative::Itself => Some(id),
                FunctionDerivative::Reciprocal => None,
                other => panic!("{key}: the formula {other:?} leaves the eligible records"),
            };
            if let Some(named) = named {
                assert!(
                    matches!(
                        super::items(named).taylor_model,
                        FunctionTaylorModel::Eligible
                    ),
                    "{key}"
                );
            }
        }
    }

    #[test]
    fn kernels_enclose_the_values_of_the_specification() {
        // Evaluate every record through `dispatch_registered` at all 291
        // in-domain samples across `KEYS` and `degrees(id)` (`d != 0`),
        // verifying:
        // 1. Certified convergence and relative width `<= 10^-9` in exact
        //    rational arithmetic;
        // 2. Agreement with an independent pure-rational specification oracle
        //    (direct Taylor-series `independent_exp` + exact defining inverse
        //    equations and principal branch constraints, zero `f64`/`libm`).
        let mut ctx = oracle_ctx();
        let prec = Precision::new(53, Rounding::NearestEven, &mut ctx).unwrap();
        let dispatch_bits = 80_u32;
        let oracle_bits = 128_u32;
        let tol = Rational::from(10_i64).power(-9, &mut ctx).unwrap();
        let pi_ball = independent_pi_ball(oracle_bits, &mut ctx);
        let half = RealBall::from_rational(
            &Rational::new(Integer::from(1_i64), Integer::from(2_i64), &mut ctx).unwrap(),
            oracle_bits,
            &mut ctx,
        )
        .unwrap();
        let half_pi = pi_ball.multiply(&half, oracle_bits, &mut ctx).unwrap();
        let neg_half_pi = half_pi.negate(&mut ctx).unwrap();
        let neg_pi = pi_ball.negate(&mut ctx).unwrap();
        let zero_rat = Rational::from(0_i64);

        let sample_points = samples(&mut ctx);
        let mut checked = 0_usize;

        for (id, key, _) in KEYS {
            for degree in degrees(id).into_iter().filter(|&d| d != 0) {
                for u in &sample_points {
                    if !admits(items(id).domain, u, degree, &mut ctx) {
                        continue;
                    }
                    let label = format!("{key} of degree {degree} at {u:?}");
                    let u_ball = u.to_ball(dispatch_bits, prec.max_iterations(), &mut ctx);
                    let root_deg = match id {
                        FunctionId::Rootn => Some(degree),
                        _ => None,
                    };
                    let result =
                        dispatch_registered(id, &u_ball, root_deg, &prec, dispatch_bits, &mut ctx)
                            .expect(&label);
                    assert_eq!(result.status(), NumericStatus::Converged, "{label}");
                    assert_eq!(result.guarantee(), Guarantee::Certified, "{label}");
                    let ball = result.enclosure().expect("a converged enclosure");

                    // 1. Check tight rational endpoint width `upper - lower <= 10^-9 * (1 + |v|)`.
                    let norm_ub = ball.abs(dispatch_bits, &mut ctx).unwrap().upper().clone();
                    let width_bound = tol
                        .multiply(
                            &Rational::from(1_i64).add(&norm_ub, &mut ctx).unwrap(),
                            &mut ctx,
                        )
                        .unwrap();
                    for part in [ball.real(), ball.imaginary()] {
                        let w = part.width(&mut ctx).unwrap();
                        assert!(
                            !matches!(
                                w.compare(&width_bound, &mut ctx).unwrap(),
                                Ordering::Greater
                            ),
                            "{label}: width {w} > {width_bound}"
                        );
                    }

                    // 2. Check against the independent pure-rational specification oracle.
                    let u_ind = sample_to_independent_ball(u, oracle_bits, &mut ctx);
                    let ball_hi = ball.round(oracle_bits, &mut ctx).unwrap();
                    match id {
                        FunctionId::Sin => {
                            let oracle = independent_sin(&u_ind, oracle_bits, &mut ctx);
                            assert!(
                                complex_ball_intersects(&ball_hi, &oracle, &mut ctx),
                                "{label}: {ball_hi} vs {oracle}"
                            );
                        }
                        FunctionId::Cos => {
                            let oracle = independent_cos(&u_ind, oracle_bits, &mut ctx);
                            assert!(
                                complex_ball_intersects(&ball_hi, &oracle, &mut ctx),
                                "{label}: {ball_hi} vs {oracle}"
                            );
                        }
                        FunctionId::Tan => {
                            let oracle = independent_tan(&u_ind, oracle_bits, &mut ctx);
                            assert!(
                                complex_ball_intersects(&ball_hi, &oracle, &mut ctx),
                                "{label}: {ball_hi} vs {oracle}"
                            );
                        }
                        FunctionId::Exp => {
                            let oracle = independent_exp(&u_ind, oracle_bits, &mut ctx);
                            assert!(
                                complex_ball_intersects(&ball_hi, &oracle, &mut ctx),
                                "{label}: {ball_hi} vs {oracle}"
                            );
                        }
                        FunctionId::Log => {
                            let exp_of_log = independent_exp(&ball_hi, oracle_bits, &mut ctx);
                            assert!(
                                complex_ball_intersects(&exp_of_log, &u_ind, &mut ctx),
                                "{label}: exp(log(u))={exp_of_log} vs u={u_ind}"
                            );
                            // Principal strip: `-pi < Im(log u) <= pi` (the certified
                            // enclosure must intersect `[-pi, pi]`), and `Im = pi` on
                            // the negative real axis.
                            let strip = RealBall::from_bounds(
                                neg_pi.lower(),
                                pi_ball.upper(),
                                oracle_bits,
                                &mut ctx,
                            )
                            .unwrap();
                            assert!(
                                real_ball_intersects(ball_hi.imaginary(), &strip, &mut ctx),
                                "{label}: Im(log) outside (-pi, pi]"
                            );
                            if u.is_real() && matches!(u.sign_real(&mut ctx), Ordering::Less) {
                                assert!(
                                    real_ball_intersects(ball_hi.imaginary(), &pi_ball, &mut ctx),
                                    "{label}: negative real cut must take +pi"
                                );
                            }
                        }
                        FunctionId::Asin => {
                            assert!(ball.is_real(), "{label}");
                            let range = RealBall::from_bounds(
                                neg_half_pi.lower(),
                                half_pi.upper(),
                                oracle_bits,
                                &mut ctx,
                            )
                            .unwrap();
                            assert!(
                                real_ball_intersects(ball_hi.real(), &range, &mut ctx),
                                "{label}: asin outside [-pi/2, pi/2]"
                            );
                            let sin_of_asin = independent_sin(&ball_hi, oracle_bits, &mut ctx);
                            assert!(
                                complex_ball_intersects(&sin_of_asin, &u_ind, &mut ctx),
                                "{label}: sin(asin(u))={sin_of_asin} vs u={u_ind}"
                            );
                        }
                        FunctionId::Acos => {
                            assert!(ball.is_real(), "{label}");
                            let range = RealBall::from_bounds(
                                &zero_rat,
                                pi_ball.upper(),
                                oracle_bits,
                                &mut ctx,
                            )
                            .unwrap();
                            assert!(
                                real_ball_intersects(ball_hi.real(), &range, &mut ctx),
                                "{label}: acos outside [0, pi]"
                            );
                            let cos_of_acos = independent_cos(&ball_hi, oracle_bits, &mut ctx);
                            assert!(
                                complex_ball_intersects(&cos_of_acos, &u_ind, &mut ctx),
                                "{label}: cos(acos(u))={cos_of_acos} vs u={u_ind}"
                            );
                        }
                        FunctionId::Atan => {
                            assert!(ball.is_real(), "{label}");
                            let range = RealBall::from_bounds(
                                neg_half_pi.lower(),
                                half_pi.upper(),
                                oracle_bits,
                                &mut ctx,
                            )
                            .unwrap();
                            assert!(
                                real_ball_intersects(ball_hi.real(), &range, &mut ctx),
                                "{label}: atan outside (-pi/2, pi/2)"
                            );
                            let tan_of_atan = independent_tan(&ball_hi, oracle_bits, &mut ctx);
                            assert!(
                                complex_ball_intersects(&tan_of_atan, &u_ind, &mut ctx),
                                "{label}: tan(atan(u))={tan_of_atan} vs u={u_ind}"
                            );
                        }
                        FunctionId::Sqrt | FunctionId::Rootn => {
                            let n = if id == FunctionId::Sqrt { 2 } else { degree };
                            if u.is_zero() {
                                assert!(
                                    ball.is_singleton() && ball.contains_zero(),
                                    "{label}: root(0) must be 0"
                                );
                            } else {
                                let pow_n = match ball_hi
                                    .pow(i64::from(n), oracle_bits, &mut ctx)
                                    .unwrap()
                                {
                                    Settled::Value(v) => v,
                                    Settled::State(s) => panic!("{label}: w^n unsettled: {s:?}"),
                                };
                                assert!(
                                    complex_ball_intersects(&pow_n, &u_ind, &mut ctx),
                                    "{label}: w^{n}={pow_n} vs u={u_ind}"
                                );
                                // Uniquely pin the principal branch `arg(w) in (-pi/n, pi/n]`:
                                // for `n >= 2`, `Re(w) >= |w| * cos(pi/n)` and on the cut
                                // (`u < 0`) `Im(w) > 0`.
                                if n >= 2 {
                                    let pi_over_n = pi_ball
                                        .multiply(
                                            &RealBall::from_rational(
                                                &Rational::new(
                                                    Integer::from(1_i64),
                                                    Integer::from(i64::from(n)),
                                                    &mut ctx,
                                                )
                                                .unwrap(),
                                                oracle_bits,
                                                &mut ctx,
                                            )
                                            .unwrap(),
                                            oracle_bits,
                                            &mut ctx,
                                        )
                                        .unwrap();
                                    let cos_sector = independent_cos(
                                        &ComplexBall::from_real(&pi_over_n, &mut ctx).unwrap(),
                                        oracle_bits,
                                        &mut ctx,
                                    )
                                    .real()
                                    .clone();
                                    let mod_w = ball_hi.abs(oracle_bits, &mut ctx).unwrap();
                                    let min_re =
                                        mod_w.multiply(&cos_sector, oracle_bits, &mut ctx).unwrap();
                                    assert!(
                                        !matches!(
                                            ball_hi
                                                .real()
                                                .upper()
                                                .compare(min_re.lower(), &mut ctx)
                                                .unwrap(),
                                            Ordering::Less
                                        ),
                                        "{label}: principal root left sector (-pi/{n}, pi/{n}]"
                                    );
                                    if u.is_real()
                                        && matches!(u.sign_real(&mut ctx), Ordering::Less)
                                    {
                                        assert!(
                                            ball_hi.imaginary().lower().is_positive(),
                                            "{label}: negative real cut must take upper root"
                                        );
                                    }
                                }
                            }
                        }
                        FunctionId::Abs => {
                            assert!(ball.is_real(), "{label}");
                            assert!(!ball.real().lower().is_negative(), "{label}: abs < 0");
                            let w_sq = ball_hi.real().square(oracle_bits, &mut ctx).unwrap();
                            let u_norm_sq = u_ind.norm_squared(oracle_bits, &mut ctx).unwrap();
                            assert!(
                                real_ball_intersects(&w_sq, &u_norm_sq, &mut ctx),
                                "{label}: |u|^2={w_sq} vs norm_sq={u_norm_sq}"
                            );
                        }
                    }
                    checked += 1;
                }
            }
        }
        assert_eq!(checked, 291);
    }

    /// Exact six-class witness bit of a `Sample`:
    /// 1 = zero, 2 = pos int, 4 = neg int, 8 = pos non-int real,
    /// 16 = neg non-int real, 32 = non-real complex.
    fn class_of_sample(u: &Sample, ctx: &mut Context) -> u8 {
        if !u.is_real() {
            return 32;
        }
        if u.is_zero() {
            return 1;
        }
        if u.re_half_pi != 0 {
            return match u.sign_real(ctx) {
                Ordering::Greater => 8,
                Ordering::Less => 16,
                Ordering::Equal => 1,
            };
        }
        let positive = u.re_rat.is_positive();
        if u.re_rat.is_integer() {
            if positive { 2 } else { 4 }
        } else if positive {
            8
        } else {
            16
        }
    }

    /// Six-class witness bit of a certified complex enclosure `v` using pure
    /// exact rational arithmetic (zero `f64`).
    fn class_of_ball(v: &ComplexBall, bits: u32, ctx: &mut Context) -> u8 {
        let tol_scale = Rational::from(10_i64).power(-9, ctx).unwrap();
        let norm = v.abs(bits, ctx).unwrap();
        let tol = tol_scale
            .multiply(&Rational::from(1_i64).add(norm.upper(), ctx).unwrap(), ctx)
            .unwrap();
        if !matches!(norm.upper().compare(&tol, ctx).unwrap(), Ordering::Greater) {
            return 1;
        }
        let im_abs = v.imaginary().abs(bits, ctx).unwrap();
        if matches!(
            im_abs.lower().compare(&tol, ctx).unwrap(),
            Ordering::Greater
        ) {
            return 32;
        }
        let mid = v.real().midpoint(ctx).unwrap();
        let nearest = Rational::from(mid.round_to_integer_unchecked());
        let dist = mid.subtract(&nearest, ctx).unwrap();
        let dist_abs = if dist.is_negative() {
            dist.negate(ctx).unwrap()
        } else {
            dist
        };
        if !matches!(dist_abs.compare(&tol, ctx).unwrap(), Ordering::Greater) {
            if mid.is_positive() { 2 } else { 4 }
        } else if mid.is_positive() {
            8
        } else {
            16
        }
    }

    #[test]
    fn inferred_properties_hold_at_samples_of_every_class() {
        // Every constructible six-class assumption mask on `x` (all 26
        // non-trivial masks from `Assumptions::mask_basis` plus the
        // unconstrained mask 63, covering all 6 singleton classes and all 9
        // properties): every decided property of every call holds at all
        // in-domain samples whose class belongs to the mask.
        let mut ctx = oracle_ctx();
        let sample_points = samples(&mut ctx);
        let sample_classes: Vec<u8> = sample_points
            .iter()
            .map(|u| class_of_sample(u, &mut ctx))
            .collect();

        let x = Term::symbol("x", &mut ctx).unwrap();
        let calls: [(FunctionId, u32, Term); 12] = [
            (
                FunctionId::Sin,
                2,
                Term::call("sin", std::slice::from_ref(&x), &mut ctx).unwrap(),
            ),
            (
                FunctionId::Cos,
                2,
                Term::call("cos", std::slice::from_ref(&x), &mut ctx).unwrap(),
            ),
            (
                FunctionId::Tan,
                2,
                Term::call("tan", std::slice::from_ref(&x), &mut ctx).unwrap(),
            ),
            (
                FunctionId::Asin,
                2,
                Term::call("asin", std::slice::from_ref(&x), &mut ctx).unwrap(),
            ),
            (
                FunctionId::Acos,
                2,
                Term::call("acos", std::slice::from_ref(&x), &mut ctx).unwrap(),
            ),
            (
                FunctionId::Atan,
                2,
                Term::call("atan", std::slice::from_ref(&x), &mut ctx).unwrap(),
            ),
            (
                FunctionId::Exp,
                2,
                Term::call("exp", std::slice::from_ref(&x), &mut ctx).unwrap(),
            ),
            (
                FunctionId::Log,
                2,
                Term::call("log", std::slice::from_ref(&x), &mut ctx).unwrap(),
            ),
            (
                FunctionId::Abs,
                2,
                Term::call("abs", std::slice::from_ref(&x), &mut ctx).unwrap(),
            ),
            (
                FunctionId::Sqrt,
                2,
                Term::call("sqrt", std::slice::from_ref(&x), &mut ctx).unwrap(),
            ),
            (
                FunctionId::Rootn,
                3,
                Term::call(
                    "rootn",
                    &[
                        x.clone(),
                        Term::number(Rational::from(3_i64), &mut ctx).unwrap(),
                    ],
                    &mut ctx,
                )
                .unwrap(),
            ),
            (
                FunctionId::Rootn,
                4,
                Term::call(
                    "rootn",
                    &[
                        x.clone(),
                        Term::number(Rational::from(4_i64), &mut ctx).unwrap(),
                    ],
                    &mut ctx,
                )
                .unwrap(),
            ),
        ];

        // Precompute `(sample_class, output_class)` for every call and sample.
        let mut call_sample_classes: Vec<Vec<(usize, u8, u8)>> = Vec::with_capacity(calls.len());
        for (id, degree, _) in &calls {
            let mut entries = Vec::new();
            for (idx, u) in sample_points.iter().enumerate() {
                if let Some(v) = semantics(*id, u, *degree, 80, &mut ctx) {
                    let out_class = class_of_ball(&v, 80, &mut ctx);
                    entries.push((idx, sample_classes[idx], out_class));
                }
            }
            call_sample_classes.push(entries);
        }

        let mut masks_checked = 0_usize;
        for mask in 1_u8..=63 {
            let scope = if mask == 63 {
                Assumptions::new()
            } else if let Some(basis) = Assumptions::mask_basis(mask) {
                let mut s = Assumptions::new();
                for &(prop, holds) in basis {
                    s = s.with("x", prop, holds, &mut ctx).unwrap();
                }
                s
            } else {
                continue;
            };
            assert_eq!(scope.symbol_mask("x"), mask);
            masks_checked += 1;

            for ((id, degree, term), entries) in calls.iter().zip(&call_sample_classes) {
                for p in Property::ALL {
                    let (truth, _) = scope.query(term, p, &mut ctx).unwrap();
                    if truth == Truth::Unknown {
                        continue;
                    }
                    for &(sample_idx, in_class, out_class) in entries {
                        if in_class & mask == 0 {
                            continue;
                        }
                        let holds = out_class & p.mask() != 0;
                        assert_eq!(
                            truth == Truth::True,
                            holds,
                            "{id:?} (deg {degree}) with mask {mask} at {:?}: {p} is {truth:?}",
                            sample_points[sample_idx]
                        );
                    }
                }
            }
        }
        assert_eq!(masks_checked, 27);
    }

    #[test]
    fn only_the_sign_formula_has_the_real_nonzero_region() {
        // The region `RealNonzero` adds no condition; the case split of the
        // `Sign` formula is what keeps the derivative at 0 formal. A record
        // therefore has that region exactly when it has that formula.
        for (id, key, _) in KEYS {
            let items = items(id);
            assert_eq!(
                items.region == FunctionRegion::RealNonzero,
                items.derivative == FunctionDerivative::Sign,
                "{key}"
            );
        }
    }
}

/// Completeness, negative-generator, entry slot-reading, and consistency tests
/// of the function registry across all eleven records and all 39 schema slots.
mod completeness_and_consistency {
    use std::cmp::Ordering;

    use crate::assumptions::Assumptions;
    use crate::command::{Answer, Request, execute};
    use crate::context::CancelFlag;
    use crate::functions::FunctionValue;
    use crate::number::{Integer, Rational};
    use crate::numerical::framework::{
        dispatch_registered, registry_numerical_slot_counts, reset_registry_numerical_counters,
    };
    use crate::numerical::{
        ComplexBall, NumericMethod, NumericResult, NumericStatus, Precision, RealBall, Rounding,
    };
    use crate::syntax::{parse, parse_scope};
    use crate::term::{CallClass, CondShape, Relation, Term, TermKind};
    use crate::{Context, ErrorKind, FaultKind, Guarantee, Limits, Result, Settled};

    use super::{
        FunctionAnalyticity, FunctionAntiderivative, FunctionAtInfinity, FunctionBinary64,
        FunctionBranchExpansion, FunctionClosedSide, FunctionConjugation, FunctionCut,
        FunctionCutValue, FunctionDerivative, FunctionDerivativeFamily, FunctionDimensions,
        FunctionDomain, FunctionExpansion, FunctionFamily, FunctionId, FunctionIdentityId,
        FunctionInference, FunctionIntegrationResult, FunctionInversion, FunctionItems,
        FunctionKernel, FunctionLimitRule, FunctionOutputName, FunctionParity, FunctionPeriod,
        FunctionPointValue, FunctionPoleExpansion, FunctionQuarterValue, FunctionRange,
        FunctionRegion, FunctionRequirement, FunctionSignRule, FunctionSummation, FunctionSupport,
        FunctionTaylorModel, FunctionUndefinedPoints, FunctionZerosAndPoles, KEYS, identity, items,
        record,
    };

    /// Every slot of `FunctionItems`, in the order of the registry schema.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    enum SlotId {
        Domain,
        Support,
        Cut,
        ClosedSide,
        CutValue,
        PrincipalRange,
        AtZero,
        AtOne,
        AtMinusOne,
        AtUnit,
        Family,
        QuarterTurns,
        UndefinedPoints,
        Period,
        Parity,
        SignRule,
        Conjugation,
        ZerosAndPoles,
        Derivative,
        Region,
        Expansion,
        PoleExpansion,
        BranchExpansion,
        AtPlusInfinity,
        AtMinusInfinity,
        Kernel,
        Requirement,
        TaylorModel,
        Binary64,
        Antiderivative,
        IntegrationResult,
        DerivativeFamily,
        Summation,
        Inversion,
        LimitRule,
        OutputName,
        Dimensions,
        Analyticity,
        Inference,
    }

    /// All 39 slots of the record schema.
    const ALL_SLOTS: [SlotId; 39] = [
        SlotId::Domain,
        SlotId::Support,
        SlotId::Cut,
        SlotId::ClosedSide,
        SlotId::CutValue,
        SlotId::PrincipalRange,
        SlotId::AtZero,
        SlotId::AtOne,
        SlotId::AtMinusOne,
        SlotId::AtUnit,
        SlotId::Family,
        SlotId::QuarterTurns,
        SlotId::UndefinedPoints,
        SlotId::Period,
        SlotId::Parity,
        SlotId::SignRule,
        SlotId::Conjugation,
        SlotId::ZerosAndPoles,
        SlotId::Derivative,
        SlotId::Region,
        SlotId::Expansion,
        SlotId::PoleExpansion,
        SlotId::BranchExpansion,
        SlotId::AtPlusInfinity,
        SlotId::AtMinusInfinity,
        SlotId::Kernel,
        SlotId::Requirement,
        SlotId::TaylorModel,
        SlotId::Binary64,
        SlotId::Antiderivative,
        SlotId::IntegrationResult,
        SlotId::DerivativeFamily,
        SlotId::Summation,
        SlotId::Inversion,
        SlotId::LimitRule,
        SlotId::OutputName,
        SlotId::Dimensions,
        SlotId::Analyticity,
        SlotId::Inference,
    ];

    /// The 11 slots of the contract exemption list (connection rules,
    /// branch-point and infinity series, output names, and dimensions and
    /// angles).
    const EXEMPT_SLOTS: [SlotId; 11] = [
        SlotId::Antiderivative,
        SlotId::IntegrationResult,
        SlotId::DerivativeFamily,
        SlotId::Summation,
        SlotId::Inversion,
        SlotId::LimitRule,
        SlotId::BranchExpansion,
        SlotId::AtPlusInfinity,
        SlotId::AtMinusInfinity,
        SlotId::OutputName,
        SlotId::Dimensions,
    ];

    /// A completeness failure reported by [`check_registry_completeness`].
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    enum CompletenessViolation {
        /// A slot outside the supplied exemption list held `Empty`.
        NonExemptSlotEmpty { id: FunctionId, slot: SlotId },
    }

    fn is_slot_empty(entry: &FunctionItems, slot: SlotId) -> bool {
        match slot {
            SlotId::Domain => entry.domain == FunctionDomain::Empty,
            SlotId::Support => entry.support == FunctionSupport::Empty,
            SlotId::Cut => entry.cut == FunctionCut::Empty,
            SlotId::ClosedSide => entry.closed_side == FunctionClosedSide::Empty,
            SlotId::CutValue => entry.cut_value == FunctionCutValue::Empty,
            SlotId::PrincipalRange => entry.principal_range == FunctionRange::Empty,
            SlotId::AtZero => entry.at_zero == FunctionPointValue::Empty,
            SlotId::AtOne => entry.at_one == FunctionPointValue::Empty,
            SlotId::AtMinusOne => entry.at_minus_one == FunctionPointValue::Empty,
            SlotId::AtUnit => entry.at_unit == FunctionPointValue::Empty,
            SlotId::Family => entry.family == FunctionFamily::Empty,
            SlotId::QuarterTurns => entry.quarter_turns.contains(&FunctionQuarterValue::Empty),
            SlotId::UndefinedPoints => entry.undefined_points == FunctionUndefinedPoints::Empty,
            SlotId::Period => entry.period == FunctionPeriod::Empty,
            SlotId::Parity => entry.parity == FunctionParity::Empty,
            SlotId::SignRule => entry.sign_rule == FunctionSignRule::Empty,
            SlotId::Conjugation => entry.conjugation == FunctionConjugation::Empty,
            SlotId::ZerosAndPoles => entry.zeros_and_poles == FunctionZerosAndPoles::Empty,
            SlotId::Derivative => entry.derivative == FunctionDerivative::Empty,
            SlotId::Region => entry.region == FunctionRegion::Empty,
            SlotId::Expansion => entry.expansion == FunctionExpansion::Empty,
            SlotId::PoleExpansion => entry.pole_expansion == FunctionPoleExpansion::Empty,
            SlotId::BranchExpansion => entry.branch_expansion == FunctionBranchExpansion::Empty,
            SlotId::AtPlusInfinity => entry.at_plus_infinity == FunctionAtInfinity::Empty,
            SlotId::AtMinusInfinity => entry.at_minus_infinity == FunctionAtInfinity::Empty,
            SlotId::Kernel => entry.kernel == FunctionKernel::Empty,
            SlotId::Requirement => entry.requirement == FunctionRequirement::Empty,
            SlotId::TaylorModel => entry.taylor_model == FunctionTaylorModel::Empty,
            SlotId::Binary64 => entry.binary64 == FunctionBinary64::Empty,
            SlotId::Antiderivative => entry.antiderivative == FunctionAntiderivative::Empty,
            SlotId::IntegrationResult => {
                entry.integration_result == FunctionIntegrationResult::Empty
            }
            SlotId::DerivativeFamily => entry.derivative_family == FunctionDerivativeFamily::Empty,
            SlotId::Summation => entry.summation == FunctionSummation::Empty,
            SlotId::Inversion => entry.inversion == FunctionInversion::Empty,
            SlotId::LimitRule => entry.limit_rule == FunctionLimitRule::Empty,
            SlotId::OutputName => entry.output_name == FunctionOutputName::Empty,
            SlotId::Dimensions => entry.dimensions == FunctionDimensions::Empty,
            SlotId::Analyticity => entry.analyticity == FunctionAnalyticity::Empty,
            SlotId::Inference => entry.inference == FunctionInference::Empty,
        }
    }

    fn clear_slot(entry: &mut FunctionItems, slot: SlotId) {
        match slot {
            SlotId::Domain => entry.domain = FunctionDomain::Empty,
            SlotId::Support => entry.support = FunctionSupport::Empty,
            SlotId::Cut => entry.cut = FunctionCut::Empty,
            SlotId::ClosedSide => entry.closed_side = FunctionClosedSide::Empty,
            SlotId::CutValue => entry.cut_value = FunctionCutValue::Empty,
            SlotId::PrincipalRange => entry.principal_range = FunctionRange::Empty,
            SlotId::AtZero => entry.at_zero = FunctionPointValue::Empty,
            SlotId::AtOne => entry.at_one = FunctionPointValue::Empty,
            SlotId::AtMinusOne => entry.at_minus_one = FunctionPointValue::Empty,
            SlotId::AtUnit => entry.at_unit = FunctionPointValue::Empty,
            SlotId::Family => entry.family = FunctionFamily::Empty,
            SlotId::QuarterTurns => entry.quarter_turns = [FunctionQuarterValue::Empty; 4],
            SlotId::UndefinedPoints => entry.undefined_points = FunctionUndefinedPoints::Empty,
            SlotId::Period => entry.period = FunctionPeriod::Empty,
            SlotId::Parity => entry.parity = FunctionParity::Empty,
            SlotId::SignRule => entry.sign_rule = FunctionSignRule::Empty,
            SlotId::Conjugation => entry.conjugation = FunctionConjugation::Empty,
            SlotId::ZerosAndPoles => entry.zeros_and_poles = FunctionZerosAndPoles::Empty,
            SlotId::Derivative => entry.derivative = FunctionDerivative::Empty,
            SlotId::Region => entry.region = FunctionRegion::Empty,
            SlotId::Expansion => entry.expansion = FunctionExpansion::Empty,
            SlotId::PoleExpansion => entry.pole_expansion = FunctionPoleExpansion::Empty,
            SlotId::BranchExpansion => entry.branch_expansion = FunctionBranchExpansion::Empty,
            SlotId::AtPlusInfinity => entry.at_plus_infinity = FunctionAtInfinity::Empty,
            SlotId::AtMinusInfinity => entry.at_minus_infinity = FunctionAtInfinity::Empty,
            SlotId::Kernel => entry.kernel = FunctionKernel::Empty,
            SlotId::Requirement => entry.requirement = FunctionRequirement::Empty,
            SlotId::TaylorModel => entry.taylor_model = FunctionTaylorModel::Empty,
            SlotId::Binary64 => entry.binary64 = FunctionBinary64::Empty,
            SlotId::Antiderivative => entry.antiderivative = FunctionAntiderivative::Empty,
            SlotId::IntegrationResult => {
                entry.integration_result = FunctionIntegrationResult::Empty;
            }
            SlotId::DerivativeFamily => entry.derivative_family = FunctionDerivativeFamily::Empty,
            SlotId::Summation => entry.summation = FunctionSummation::Empty,
            SlotId::Inversion => entry.inversion = FunctionInversion::Empty,
            SlotId::LimitRule => entry.limit_rule = FunctionLimitRule::Empty,
            SlotId::OutputName => entry.output_name = FunctionOutputName::Empty,
            SlotId::Dimensions => entry.dimensions = FunctionDimensions::Empty,
            SlotId::Analyticity => entry.analyticity = FunctionAnalyticity::Empty,
            SlotId::Inference => entry.inference = FunctionInference::Empty,
        }
    }

    /// Snapshot copy of all eleven live registry records for completeness checks.
    fn live_items_table() -> [(FunctionId, FunctionItems); 11] {
        KEYS.map(|(id, _, _)| (id, items(id)))
    }

    /// Compile-time witness that every variant of `FunctionId` and every field
    /// of `FunctionItems` is represented in `KEYS` and `ALL_SLOTS`. Adding a
    /// new function or schema slot causes a compile error until the
    /// completeness suite is updated to cover it.
    fn assert_schema_exhaustive(id: FunctionId, entry: &FunctionItems) {
        match id {
            FunctionId::Sin
            | FunctionId::Cos
            | FunctionId::Tan
            | FunctionId::Asin
            | FunctionId::Acos
            | FunctionId::Atan
            | FunctionId::Exp
            | FunctionId::Log
            | FunctionId::Sqrt
            | FunctionId::Rootn
            | FunctionId::Abs => {}
        }
        let FunctionItems {
            domain: _,
            support: _,
            cut: _,
            closed_side: _,
            cut_value: _,
            principal_range: _,
            at_zero: _,
            at_one: _,
            at_minus_one: _,
            at_unit: _,
            family: _,
            quarter_turns: _,
            undefined_points: _,
            period: _,
            parity: _,
            sign_rule: _,
            conjugation: _,
            zeros_and_poles: _,
            derivative: _,
            region: _,
            expansion: _,
            pole_expansion: _,
            branch_expansion: _,
            at_plus_infinity: _,
            at_minus_infinity: _,
            kernel: _,
            requirement: _,
            taylor_model: _,
            binary64: _,
            antiderivative: _,
            integration_result: _,
            derivative_family: _,
            summation: _,
            inversion: _,
            limit_rule: _,
            output_name: _,
            dimensions: _,
            analyticity: _,
            inference: _,
        } = entry;
    }

    /// Checks that across all eleven records and all 39 schema slots, `Empty`
    /// appears only in slots listed in `exempt`.
    fn check_registry_completeness(
        table: &[(FunctionId, FunctionItems); 11],
        exempt: &[SlotId],
    ) -> std::result::Result<(), CompletenessViolation> {
        for (id, entry) in table {
            assert_schema_exhaustive(*id, entry);
            for slot in ALL_SLOTS {
                if is_slot_empty(entry, slot) && !exempt.contains(&slot) {
                    return Err(CompletenessViolation::NonExemptSlotEmpty { id: *id, slot });
                }
            }
        }
        Ok(())
    }

    fn test_context() -> Context {
        Context::new(Limits::new(), CancelFlag::new())
    }

    fn parse_scope_opt(scope_src: &str, ctx: &mut Context) -> Assumptions {
        if scope_src.is_empty() {
            Assumptions::new()
        } else {
            parse_scope(scope_src, ctx).unwrap()
        }
    }

    /// Shared iterative walker that resolves every `piecewise` node to its
    /// locally active branch on an open neighborhood of `var = center`,
    /// optionally substituting `var -> center`.
    ///
    /// Rejects non-open guards (`=`, `<=`, `>=`) and rejects any active branch
    /// that still contains a formal `derivative` call. Uses only exact rational
    /// and canonical `Term` constructors (no binary64 arithmetic or platform
    /// math library).
    fn walk_term_at_point(
        root: &Term,
        var: &str,
        center: &Term,
        substitute: bool,
        ctx: &mut Context,
    ) -> Term {
        enum Step {
            Visit(Term),
            Sum {
                constant: Rational,
                coeffs: Vec<Rational>,
            },
            Product {
                coeff: Rational,
                count: usize,
            },
            Power(i64),
            Call {
                head: String,
                arity: usize,
            },
        }

        let mut steps = vec![Step::Visit(root.clone())];
        let mut values: Vec<Term> = Vec::new();

        while let Some(step) = steps.pop() {
            match step {
                Step::Visit(node) => match node.kind() {
                    TermKind::Number | TermKind::Constant => values.push(node),
                    TermKind::Symbol => {
                        if substitute {
                            let name = node.as_symbol().expect("symbol node has a name");
                            assert_eq!(name, var, "unexpected free symbol `{name}`");
                            values.push(center.clone());
                        } else {
                            values.push(node);
                        }
                    }
                    TermKind::Sum => {
                        let (constant, coeffs, cores) = node.as_sum().expect("sum shape");
                        steps.push(Step::Sum {
                            constant: constant.clone(),
                            coeffs: coeffs.to_vec(),
                        });
                        for core in cores.iter().rev() {
                            steps.push(Step::Visit(core.clone()));
                        }
                    }
                    TermKind::Product => {
                        let (coeff, factors) = node.as_product().expect("product shape");
                        steps.push(Step::Product {
                            coeff: coeff.clone(),
                            count: factors.len(),
                        });
                        for factor in factors.iter().rev() {
                            steps.push(Step::Visit(factor.clone()));
                        }
                    }
                    TermKind::Power => {
                        let (base, exp) = node.as_power().expect("power shape");
                        steps.push(Step::Power(exp));
                        steps.push(Step::Visit(base.clone()));
                    }
                    TermKind::Call => {
                        let head = node.as_call().expect("call head");
                        let children = node.children();
                        match node.call_class() {
                            Some(CallClass::Registered) => {
                                steps.push(Step::Call {
                                    head: head.to_owned(),
                                    arity: children.len(),
                                });
                                for child in children.iter().rev() {
                                    steps.push(Step::Visit(child.clone()));
                                }
                            }
                            Some(CallClass::Formal) if head == "piecewise" => {
                                assert_eq!(children.len(), 3, "piecewise expects 3 arguments");
                                let branch =
                                    if eval_open_guard_at_point(&children[0], var, center, ctx) {
                                        children[1].clone()
                                    } else {
                                        children[2].clone()
                                    };
                                steps.push(Step::Visit(branch));
                            }
                            other => {
                                panic!(
                                    "unexpected call `{head}` ({other:?}) in exact evaluation of `{}`",
                                    root.display(ctx).unwrap()
                                );
                            }
                        }
                    }
                    other => panic!("unexpected term kind {other:?} in exact evaluation"),
                },
                Step::Sum { constant, coeffs } => {
                    let count = coeffs.len();
                    let start = values
                        .len()
                        .checked_sub(count)
                        .expect("sum stack underflow");
                    let eval_cores: Vec<Term> = values.drain(start..).collect();
                    let mut terms = Vec::with_capacity(count + 1);
                    terms.push(Term::number(constant, ctx).unwrap());
                    for (c, core) in coeffs.into_iter().zip(eval_cores) {
                        let c_term = Term::number(c, ctx).unwrap();
                        terms.push(Term::product(&[c_term, core], ctx).unwrap());
                    }
                    values.push(Term::sum(&terms, ctx).unwrap());
                }
                Step::Product { coeff, count } => {
                    let start = values
                        .len()
                        .checked_sub(count)
                        .expect("product stack underflow");
                    let mut factors = Vec::with_capacity(count + 1);
                    factors.push(Term::number(coeff, ctx).unwrap());
                    factors.extend(values.drain(start..));
                    values.push(Term::product(&factors, ctx).unwrap());
                }
                Step::Power(exp) => {
                    let base = values.pop().expect("power stack underflow");
                    values.push(base.power(exp, ctx).unwrap());
                }
                Step::Call { head, arity } => {
                    let start = values
                        .len()
                        .checked_sub(arity)
                        .expect("call stack underflow");
                    let args: Vec<Term> = values.drain(start..).collect();
                    values.push(Term::call(&head, &args, ctx).unwrap());
                }
            }
        }

        assert_eq!(values.len(), 1, "expected single walked term");
        values.pop().expect("single walked term")
    }

    /// Resolves `piecewise` nodes to their locally active analytic branch on an
    /// open neighborhood of `var = center`, keeping `var` symbolic.
    fn select_open_branch_at_point(
        root: &Term,
        var: &str,
        center: &Term,
        ctx: &mut Context,
    ) -> Term {
        walk_term_at_point(root, var, center, false, ctx)
    }

    /// Exact iterative evaluator of a canonical `Term` at `var = center`,
    /// simplifying constant registered calls through exact registry refinement.
    fn eval_term_at_point(root: &Term, var: &str, center: &Term, ctx: &mut Context) -> Term {
        let raw = walk_term_at_point(root, var, center, true, ctx);
        let empty = Assumptions::new();
        FunctionValue::from_term(&raw, empty.clone(), ctx)
            .unwrap()
            .refine(&empty, ctx)
            .unwrap()
            .term()
            .clone()
    }

    /// Exact iterative evaluator of an open-neighborhood guard at `var = center`.
    fn eval_open_guard_at_point(cond: &Term, var: &str, center: &Term, ctx: &mut Context) -> bool {
        enum CondStep {
            Visit(Term),
            Not,
            And(usize),
            Or(usize),
        }

        let mut steps = vec![CondStep::Visit(cond.clone())];
        let mut results: Vec<bool> = Vec::new();

        while let Some(step) = steps.pop() {
            match step {
                CondStep::Visit(node) => {
                    let (shape, children) = node
                        .as_condition()
                        .expect("piecewise guard must be a condition term");
                    match shape {
                        CondShape::Truth(b) => results.push(*b),
                        CondShape::Comparison(rel) => {
                            assert_eq!(children.len(), 2, "comparison expects 2 operands");
                            let lhs = eval_term_at_point(&children[0], var, center, ctx);
                            let rhs = eval_term_at_point(&children[1], var, center, ctx);
                            let holds = match (lhs.as_number(), rhs.as_number()) {
                                (Some(a), Some(b)) => {
                                    let ord = a.compare(b, ctx).unwrap();
                                    match rel {
                                        Relation::Ne => ord != Ordering::Equal,
                                        Relation::Lt => ord == Ordering::Less,
                                        Relation::Gt => ord == Ordering::Greater,
                                        Relation::Eq | Relation::Le | Relation::Ge => {
                                            panic!(
                                                "non-open guard relation {rel:?} at regular point"
                                            )
                                        }
                                    }
                                }
                                _ => match rel {
                                    Relation::Ne => !lhs.equals(&rhs, ctx).unwrap(),
                                    other => {
                                        panic!("non-open or non-rational guard relation {other:?}")
                                    }
                                },
                            };
                            results.push(holds);
                        }
                        CondShape::Predicate(name) => {
                            assert_eq!(children.len(), 1, "predicate expects 1 operand");
                            let val = eval_term_at_point(&children[0], var, center, ctx);
                            let holds = match name.as_str() {
                                "real" => {
                                    val.as_number().is_some()
                                        || val.as_constant() == Some("pi")
                                        || matches!(val.kind(), TermKind::Product | TermKind::Sum)
                                }
                                "positive" => {
                                    let n = val
                                        .as_number()
                                        .expect("positive predicate expects rational value");
                                    n.compare(&Rational::from(0_i64), ctx).unwrap()
                                        == Ordering::Greater
                                }
                                "negative" => {
                                    let n = val
                                        .as_number()
                                        .expect("negative predicate expects rational value");
                                    n.compare(&Rational::from(0_i64), ctx).unwrap()
                                        == Ordering::Less
                                }
                                "nonzero" => {
                                    let zero = Term::number(Rational::from(0_i64), ctx).unwrap();
                                    !val.equals(&zero, ctx).unwrap()
                                }
                                other => panic!("unsupported condition predicate `{other}`"),
                            };
                            results.push(holds);
                        }
                        CondShape::Defined => {
                            assert_eq!(children.len(), 1, "defined expects 1 operand");
                            let target = &children[0];
                            if target.call_class() == Some(CallClass::Formal)
                                && target.as_call() == Some("derivative")
                            {
                                // Never treat a formal derivative fallback as an
                                // analytic witness at a regular point.
                                results.push(false);
                            } else {
                                let _ = eval_term_at_point(target, var, center, ctx);
                                results.push(true);
                            }
                        }
                        CondShape::Not => {
                            assert_eq!(children.len(), 1, "not expects 1 operand");
                            steps.push(CondStep::Not);
                            steps.push(CondStep::Visit(children[0].clone()));
                        }
                        CondShape::And => {
                            steps.push(CondStep::And(children.len()));
                            for child in children.iter().rev() {
                                steps.push(CondStep::Visit(child.clone()));
                            }
                        }
                        CondShape::Or => {
                            steps.push(CondStep::Or(children.len()));
                            for child in children.iter().rev() {
                                steps.push(CondStep::Visit(child.clone()));
                            }
                        }
                    }
                }
                CondStep::Not => {
                    let b = results.pop().expect("not stack underflow");
                    results.push(!b);
                }
                CondStep::And(count) => {
                    let start = results
                        .len()
                        .checked_sub(count)
                        .expect("and stack underflow");
                    let all_true = results.drain(start..).all(|b| b);
                    results.push(all_true);
                }
                CondStep::Or(count) => {
                    let start = results
                        .len()
                        .checked_sub(count)
                        .expect("or stack underflow");
                    let any_true = results.drain(start..).any(|b| b);
                    results.push(any_true);
                }
            }
        }

        assert_eq!(results.len(), 1, "expected single condition result");
        results.pop().expect("single condition result")
    }

    #[test]
    fn completeness_traverses_all_eleven_records_and_thirty_nine_slots() {
        // Verify that the 39-slot catalog and 11-slot exemption list contain
        // distinct entries and partition all 429 cells into 308 filled
        // non-exempt cells and 121 empty exempt cells.
        for (i, slot) in ALL_SLOTS.iter().enumerate() {
            assert!(
                !ALL_SLOTS[i + 1..].contains(slot),
                "duplicate slot in ALL_SLOTS: {slot:?}"
            );
        }
        for (i, slot) in EXEMPT_SLOTS.iter().enumerate() {
            assert!(
                ALL_SLOTS.contains(slot),
                "exempt slot not in ALL_SLOTS: {slot:?}"
            );
            assert!(
                !EXEMPT_SLOTS[i + 1..].contains(slot),
                "duplicate slot in EXEMPT_SLOTS: {slot:?}"
            );
        }

        let live = live_items_table();
        assert_eq!(check_registry_completeness(&live, &EXEMPT_SLOTS), Ok(()));

        let mut filled_non_exempt = 0usize;
        let mut empty_exempt = 0usize;
        for (id, entry) in &live {
            for slot in ALL_SLOTS {
                let empty = is_slot_empty(entry, slot);
                if EXEMPT_SLOTS.contains(&slot) {
                    assert!(
                        empty,
                        "expected exempt slot {slot:?} of {id:?} to hold Empty"
                    );
                    empty_exempt += 1;
                } else {
                    assert!(
                        !empty,
                        "expected non-exempt slot {slot:?} of {id:?} to be filled"
                    );
                    filled_non_exempt += 1;
                }
            }
        }
        assert_eq!(filled_non_exempt, 11 * 28);
        assert_eq!(empty_exempt, 11 * 11);
        assert_eq!(filled_non_exempt + empty_exempt, 11 * 39);
    }

    #[test]
    fn completeness_exercises_refine_differentiate_and_series_entries_for_all_eleven_functions() {
        let live = live_items_table();
        assert_eq!(check_registry_completeness(&live, &EXEMPT_SLOTS), Ok(()));

        let mut ctx = test_context();

        // 1. Local normalization (`FunctionValue::refine` and `f-refine`).
        let refine_cases: [(&str, &str); 11] = [
            ("", "sin(x + 2*pi)"),
            ("", "cos(x + 2*pi)"),
            ("", "tan(x + 2*pi)"),
            ("x: positive", "asin(x)"),
            ("x: positive", "acos(x)"),
            ("x: real", "atan(x)"),
            ("", "exp(x + 2*pi*i)"),
            ("x: real", "log(exp(x))"),
            ("x: real", "sqrt(x^2)"),
            ("n: positive, n: integer", "rootn(x, n)"),
            ("x: nonnegative", "abs(x)"),
        ];
        for (idx, (scope_src, expr_src)) in refine_cases.iter().enumerate() {
            let scope = parse_scope_opt(scope_src, &mut ctx);
            crate::functions::reset_refine_counters();
            let fv = FunctionValue::parse(expr_src, Assumptions::new(), &mut ctx).unwrap();
            let _ = fv.refine(&scope, &mut ctx).unwrap();
            assert!(
                crate::functions::refine_registry_items_count() >= 1,
                "library refine did not read registry items at idx={idx} ({expr_src})"
            );

            crate::functions::reset_refine_counters();
            let mut req = Request::new("f-refine", "", expr_src);
            if !scope_src.is_empty() {
                req = req.with_operand("scope", scope_src);
            }
            let out = execute(&req, &mut ctx);
            assert!(
                matches!(out.result(), Ok(Settled::Value(Answer::FunctionValue(_)))),
                "f-refine failed at idx={idx} ({expr_src}): {:?}",
                out.result()
            );
            assert!(
                crate::functions::refine_registry_items_count() >= 1,
                "f-refine did not read registry items at idx={idx} ({expr_src})"
            );
        }
        // Also verify scoped identity-list access through `f-refine`.
        crate::functions::reset_refine_counters();
        let inv_req = Request::new("f-refine", "", "exp(log(x))");
        let inv_out = execute(&inv_req, &mut ctx);
        assert!(matches!(
            inv_out.result(),
            Ok(Settled::Value(Answer::FunctionValue(_)))
        ));
        assert!(crate::functions::refine_registry_identity_count() >= 1);

        // 2. Differentiation (`FunctionValue::differentiate` and `f-diff`).
        let diff_cases: [(&str, &str); 11] = [
            ("", "sin(x)"),
            ("", "cos(x)"),
            ("", "tan(x)"),
            ("x: real", "asin(x)"),
            ("x: real", "acos(x)"),
            ("x: real", "atan(x)"),
            ("", "exp(x)"),
            ("x: positive", "log(x)"),
            ("x: positive", "sqrt(x)"),
            ("x: positive", "rootn(x, 3)"),
            ("x: positive", "abs(x)"),
        ];
        crate::functions::reset_differentiate_counters();
        for (scope_src, expr_src) in diff_cases {
            let scope = parse_scope_opt(scope_src, &mut ctx);
            let fv = FunctionValue::parse(expr_src, scope, &mut ctx).unwrap();
            let _ = fv.differentiate("x", 1, &mut ctx).unwrap();
        }
        let lib_diff_counts = crate::functions::differentiate_registry_slot_counts();
        for (slot, &hits) in lib_diff_counts.iter().enumerate() {
            assert!(
                hits >= 1,
                "library differentiate missed registry slot={slot}: {lib_diff_counts:?}"
            );
        }

        crate::functions::reset_differentiate_counters();
        for (scope_src, expr_src) in diff_cases {
            let mut req = Request::new("f-diff", "x", expr_src);
            if !scope_src.is_empty() {
                req = req.with_operand("scope", scope_src);
            }
            let out = execute(&req, &mut ctx);
            assert!(
                matches!(out.result(), Ok(Settled::Value(Answer::FunctionValue(_)))),
                "f-diff failed for {expr_src}: {:?}",
                out.result()
            );
        }
        let cmd_diff_counts = crate::functions::differentiate_registry_slot_counts();
        for (slot, &hits) in cmd_diff_counts.iter().enumerate() {
            assert!(
                hits >= 1,
                "f-diff missed registry slot={slot}: {cmd_diff_counts:?}"
            );
        }

        // 3. Series expansion (`FunctionValue::series` and `f-series`).
        let series_cases: [(&str, &str, &str, u64); 12] = [
            ("", "sin(x)", "0", 3),
            ("", "cos(x)", "0", 3),
            ("", "tan(x)", "0", 3),
            ("", "tan(x)", "pi/2", 3),
            ("x: real", "asin(x)", "0", 3),
            ("x: real", "acos(x)", "0", 3),
            ("x: real", "atan(x)", "0", 3),
            ("", "exp(x)", "0", 3),
            ("x: positive", "log(x)", "1", 3),
            ("x: positive", "sqrt(x)", "4", 3),
            ("x: positive", "rootn(x, 3)", "8", 3),
            ("x: positive", "abs(x)", "1", 3),
        ];
        crate::functions::reset_series_counters();
        for (scope_src, expr_src, center_src, order) in series_cases {
            let scope = parse_scope_opt(scope_src, &mut ctx);
            let fv = FunctionValue::parse(expr_src, scope, &mut ctx).unwrap();
            let center = parse(center_src, &mut ctx).unwrap();
            let expansion = fv.series("x", &center, order, &mut ctx).unwrap();
            assert!(
                expansion.is_evaluated(),
                "library series unevaluated for {expr_src}"
            );
        }
        let lib_exp = crate::functions::series_registry_expansion_counts();
        for (slot, &hits) in lib_exp.iter().enumerate() {
            assert!(
                hits >= 1,
                "library series missed expansion slot={slot}: {lib_exp:?}"
            );
        }
        let lib_pole = crate::functions::series_registry_pole_counts();
        assert!(
            lib_pole[2] >= 1,
            "library series missed tan pole slot: {lib_pole:?}"
        );

        crate::functions::reset_series_counters();
        for (scope_src, expr_src, center_src, order) in series_cases {
            let order_text = order.to_string();
            let mut req = Request::new("f-series", "x", expr_src)
                .with_operand("center", center_src)
                .with_operand("order", &order_text);
            if !scope_src.is_empty() {
                req = req.with_operand("scope", scope_src);
            }
            let out = execute(&req, &mut ctx);
            match out.result() {
                Ok(Settled::Value(Answer::Series(expansion))) => {
                    assert!(
                        expansion.is_evaluated(),
                        "f-series unevaluated for {expr_src} at {center_src}"
                    );
                }
                other => panic!("f-series failed for {expr_src} at {center_src}: {other:?}"),
            }
        }
        let cmd_exp = crate::functions::series_registry_expansion_counts();
        for (slot, &hits) in cmd_exp.iter().enumerate() {
            assert!(
                hits >= 1,
                "f-series missed expansion slot={slot}: {cmd_exp:?}"
            );
        }
        let cmd_pole = crate::functions::series_registry_pole_counts();
        assert!(
            cmd_pole[2] >= 1,
            "f-series missed tan pole slot: {cmd_pole:?}"
        );

        // 4. Numerical evaluation (`dispatch_registered`).
        let mut num_ctx = Context::new(Limits::new().with_max_work(5_000_000), CancelFlag::new());
        let precision = Precision::new(32, Rounding::NearestEven, &mut num_ctx).unwrap();
        let half = Rational::new(Integer::from(1_i64), Integer::from(2_i64), &mut num_ctx).unwrap();
        let arg = ComplexBall::from_rational(&half, 64, &mut num_ctx).unwrap();
        reset_registry_numerical_counters();
        for (id, key, _) in KEYS {
            let degree = match id {
                FunctionId::Rootn => Some(3),
                _ => None,
            };
            let res = dispatch_registered(id, &arg, degree, &precision, 64, &mut num_ctx).unwrap();
            assert_eq!(res.status(), NumericStatus::Converged, "{key}");
            assert_eq!(res.guarantee(), Guarantee::Certified, "{key}");
            assert!(res.enclosure().is_some(), "{key}");
        }
        let num_counts = registry_numerical_slot_counts();
        for (slot, &hits) in num_counts.iter().enumerate() {
            assert!(
                hits >= 1,
                "numerical dispatch missed registry slot={slot}: {num_counts:?}"
            );
        }
    }

    #[test]
    fn numerical_dispatch_routes_all_eleven_functions_through_certified_kernels() {
        // Method (a) type-level witness: the registry numerical entry returns
        // `Result<NumericResult<ComplexBall>>` carrying `Guarantee::Certified`
        // and the echoed `NumericMethod` of each certified elementary kernel.
        type RegistryDispatchFn = fn(
            FunctionId,
            &ComplexBall,
            Option<u32>,
            &Precision,
            u32,
            &mut Context,
        ) -> Result<NumericResult<ComplexBall>>;
        let entry_fn: RegistryDispatchFn = dispatch_registered;

        let mut ctx = Context::new(Limits::new().with_max_work(5_000_000), CancelFlag::new());
        let precision = Precision::new(32, Rounding::NearestEven, &mut ctx).unwrap();
        let working_bits = 64_u32;
        let half = Rational::new(Integer::from(1_i64), Integer::from(2_i64), &mut ctx).unwrap();
        let real_half = ComplexBall::from_rational(&half, working_bits, &mut ctx).unwrap();
        let real_two =
            ComplexBall::from_rational(&Rational::from(2_i64), working_bits, &mut ctx).unwrap();

        let cases: [(FunctionId, &ComplexBall, Option<u32>, NumericMethod); 11] = [
            (
                FunctionId::Sin,
                &real_half,
                None,
                NumericMethod::ComplexTrig,
            ),
            (
                FunctionId::Cos,
                &real_half,
                None,
                NumericMethod::ComplexTrig,
            ),
            (FunctionId::Tan, &real_half, None, NumericMethod::ComplexTan),
            (FunctionId::Asin, &real_half, None, NumericMethod::AsinAtan),
            (FunctionId::Acos, &real_half, None, NumericMethod::AcosAtan),
            (
                FunctionId::Atan,
                &real_half,
                None,
                NumericMethod::AtanSeries,
            ),
            (FunctionId::Exp, &real_half, None, NumericMethod::ComplexExp),
            (FunctionId::Log, &real_two, None, NumericMethod::ComplexLog),
            (
                FunctionId::Sqrt,
                &real_two,
                None,
                NumericMethod::ComplexRoot,
            ),
            (
                FunctionId::Rootn,
                &real_two,
                Some(3),
                NumericMethod::ComplexRoot,
            ),
            (
                FunctionId::Abs,
                &real_half,
                None,
                NumericMethod::IntegerRoot,
            ),
        ];

        // Method (b) thread-local counters: verify each of the 11 functions
        // routes through its elementary enclosure kernel exactly once.
        reset_registry_numerical_counters();
        for (id, arg, degree, expected_method) in cases {
            let res = entry_fn(id, arg, degree, &precision, working_bits, &mut ctx).unwrap();
            assert_eq!(res.status(), NumericStatus::Converged, "{id:?}");
            assert_eq!(res.guarantee(), Guarantee::Certified, "{id:?}");
            assert_eq!(res.method(), expected_method, "{id:?}");
            assert!(res.enclosure().is_some(), "{id:?}");
        }
        assert_eq!(registry_numerical_slot_counts(), [1; 11]);

        // Argument requirement enforcement: `asin`, `acos`, and `atan` reject
        // strictly non-real enclosures at zero work and report
        // `IndeterminateDomain` for enclosures straddling the real axis
        // without invoking a kernel.
        let r_half = RealBall::from_rational(&half, working_bits, &mut ctx).unwrap();
        let r_one =
            RealBall::from_rational(&Rational::from(1_i64), working_bits, &mut ctx).unwrap();
        let non_real = ComplexBall::new(&r_half, &r_one, &mut ctx).unwrap();
        let eps = Rational::new(Integer::from(1_i64), Integer::from(16_i64), &mut ctx).unwrap();
        let neg_eps =
            Rational::new(Integer::from(-1_i64), Integer::from(16_i64), &mut ctx).unwrap();
        let straddling_im = RealBall::from_bounds(&neg_eps, &eps, working_bits, &mut ctx).unwrap();
        let straddling = ComplexBall::new(&r_half, &straddling_im, &mut ctx).unwrap();

        reset_registry_numerical_counters();
        for id in [FunctionId::Asin, FunctionId::Acos, FunctionId::Atan] {
            let mut zero_ctx = Context::new(Limits::new(), CancelFlag::new());
            let err =
                entry_fn(id, &non_real, None, &precision, working_bits, &mut zero_ctx).unwrap_err();
            assert_eq!(
                err.kind(),
                ErrorKind::Fault(FaultKind::OutsideDomain),
                "{id:?}"
            );
            assert_eq!(zero_ctx.work_used(), 0, "{id:?}");

            let mut und_ctx = Context::new(Limits::new(), CancelFlag::new());
            let und = entry_fn(
                id,
                &straddling,
                None,
                &precision,
                working_bits,
                &mut und_ctx,
            )
            .unwrap();
            assert_eq!(und.status(), NumericStatus::IndeterminateDomain, "{id:?}");
            assert_eq!(und.guarantee(), Guarantee::Certified, "{id:?}");
            assert!(und.enclosure().is_none(), "{id:?}");
            assert_eq!(und_ctx.work_used(), 0, "{id:?}");
        }
        assert_eq!(registry_numerical_slot_counts(), [0; 11]);

        // Root degree validation fails at zero work without invoking a kernel.
        for (id, degree) in [
            (FunctionId::Rootn, None),
            (FunctionId::Rootn, Some(0)),
            (FunctionId::Sqrt, Some(3)),
            (FunctionId::Sin, Some(2)),
        ] {
            let mut deg_ctx = Context::new(Limits::new(), CancelFlag::new());
            let err = entry_fn(
                id,
                &real_two,
                degree,
                &precision,
                working_bits,
                &mut deg_ctx,
            )
            .unwrap_err();
            assert_eq!(
                err.kind(),
                ErrorKind::Fault(FaultKind::OutsideDomain),
                "{id:?} deg={degree:?}"
            );
            assert_eq!(deg_ctx.work_used(), 0, "{id:?} deg={degree:?}");
        }
        assert_eq!(registry_numerical_slot_counts(), [0; 11]);
    }

    #[test]
    fn empty_numerical_slot_fails_completeness() {
        let live = live_items_table();
        let numerical_slots = [
            SlotId::Kernel,
            SlotId::Requirement,
            SlotId::TaylorModel,
            SlotId::Binary64,
        ];
        for slot in numerical_slots {
            assert!(
                !EXEMPT_SLOTS.contains(&slot),
                "{slot:?} must no longer be in EXEMPT_SLOTS"
            );
            let mut mutated = live;
            clear_slot(&mut mutated[0].1, slot);
            assert_eq!(
                check_registry_completeness(&mutated, &EXEMPT_SLOTS),
                Err(CompletenessViolation::NonExemptSlotEmpty {
                    id: FunctionId::Sin,
                    slot,
                }),
                "clearing non-exempt numerical slot {slot:?} must fail completeness"
            );
        }
    }

    #[test]
    fn clearing_any_non_exempt_slot_on_any_record_fails_completeness() {
        let live = live_items_table();
        let non_exempt: Vec<SlotId> = ALL_SLOTS
            .into_iter()
            .filter(|slot| !EXEMPT_SLOTS.contains(slot))
            .collect();
        assert_eq!(non_exempt.len(), 28);

        let mut cleared_cells = 0usize;
        for record_index in 0..live.len() {
            let expected_id = live[record_index].0;
            for &slot in &non_exempt {
                let mut mutated = live;
                clear_slot(&mut mutated[record_index].1, slot);
                assert_eq!(
                    check_registry_completeness(&mutated, &EXEMPT_SLOTS),
                    Err(CompletenessViolation::NonExemptSlotEmpty {
                        id: expected_id,
                        slot,
                    }),
                    "clearing {slot:?} on {expected_id:?} must fail completeness"
                );
                cleared_cells += 1;
            }
        }
        assert_eq!(cleared_cells, 11 * 28);

        // Clearing any single position of the 4-element quarter-turn table
        // must also fail completeness on every record.
        let mut quarter_turn_checks = 0usize;
        for record_index in 0..live.len() {
            let expected_id = live[record_index].0;
            for pos in 0..4 {
                let mut mutated = live;
                mutated[record_index].1.quarter_turns[pos] = FunctionQuarterValue::Empty;
                assert_eq!(
                    check_registry_completeness(&mutated, &EXEMPT_SLOTS),
                    Err(CompletenessViolation::NonExemptSlotEmpty {
                        id: expected_id,
                        slot: SlotId::QuarterTurns,
                    }),
                    "clearing quarter_turns[{pos}] on {expected_id:?} must fail completeness"
                );
                quarter_turn_checks += 1;
            }
        }
        assert_eq!(quarter_turn_checks, 11 * 4);
    }

    #[test]
    fn removing_any_exemption_while_slot_stays_empty_fails_completeness() {
        let live = live_items_table();
        let mut removed_count = 0usize;

        for (drop_index, &dropped) in EXEMPT_SLOTS.iter().enumerate() {
            let reduced: Vec<SlotId> = EXEMPT_SLOTS
                .iter()
                .enumerate()
                .filter_map(|(i, &slot)| (i != drop_index).then_some(slot))
                .collect();
            assert_eq!(reduced.len(), EXEMPT_SLOTS.len() - 1);
            assert_eq!(
                check_registry_completeness(&live, &reduced),
                Err(CompletenessViolation::NonExemptSlotEmpty {
                    id: FunctionId::Sin,
                    slot: dropped,
                }),
                "removing {dropped:?} from the exemption list while empty must fail"
            );
            removed_count += 1;
        }
        assert_eq!(removed_count, 11);
    }

    #[test]
    fn derivative_and_series_slots_agree_at_regular_points_for_all_eleven_functions() {
        type RegularPointCase<'a> = (&'a str, &'a str, &'a str, u64, [&'a str; 6]);

        let cases: [RegularPointCase<'_>; 18] = [
            // Twelve primary regular points covering all eleven functions and
            // both branches of `abs`.
            ("sin(x)", "", "0", 6, ["0", "1", "0", "-1/6", "0", "1/120"]),
            ("cos(x)", "", "0", 6, ["1", "0", "-1/2", "0", "1/24", "0"]),
            ("tan(x)", "", "0", 6, ["0", "1", "0", "1/3", "0", "2/15"]),
            (
                "asin(x)",
                "x: real",
                "0",
                6,
                ["0", "1", "0", "1/6", "0", "3/40"],
            ),
            (
                "acos(x)",
                "x: real",
                "0",
                6,
                ["1/2*pi", "-1", "0", "-1/6", "0", "-3/40"],
            ),
            (
                "atan(x)",
                "x: real",
                "0",
                6,
                ["0", "1", "0", "-1/3", "0", "1/5"],
            ),
            (
                "exp(x)",
                "",
                "0",
                6,
                ["1", "1", "1/2", "1/6", "1/24", "1/120"],
            ),
            (
                "log(x)",
                "x: positive",
                "1",
                6,
                ["0", "1", "-1/2", "1/3", "-1/4", "1/5"],
            ),
            (
                "sqrt(x)",
                "x: positive",
                "4",
                6,
                ["2", "1/4", "-1/64", "1/512", "-5/16384", "7/131072"],
            ),
            (
                "rootn(x, 3)",
                "x: positive",
                "8",
                6,
                ["2", "1/12", "-1/288", "5/20736", "-5/248832", "11/5971968"],
            ),
            (
                "abs(x)",
                "x: positive",
                "1",
                6,
                ["1", "1", "0", "0", "0", "0"],
            ),
            (
                "abs(x)",
                "x: negative",
                "-2",
                6,
                ["2", "-1", "0", "0", "0", "0"],
            ),
            // Six secondary regular points (quarter-turn, transcendental, and
            // unit centers).
            (
                "sin(x)",
                "",
                "pi/2",
                6,
                ["1", "0", "-1/2", "0", "1/24", "0"],
            ),
            (
                "cos(x)",
                "",
                "pi/2",
                6,
                ["0", "-1", "0", "1/6", "0", "-1/120"],
            ),
            (
                "atan(x)",
                "x: real",
                "1",
                6,
                ["1/4*pi", "1/2", "-1/4", "1/12", "0", "-1/40"],
            ),
            (
                "log(x)",
                "x: positive",
                "2",
                6,
                ["log(2)", "1/2", "-1/8", "1/24", "-1/64", "1/160"],
            ),
            (
                "sqrt(x)",
                "x: positive",
                "1",
                6,
                ["1", "1/2", "-1/8", "1/16", "-5/128", "7/256"],
            ),
            (
                "rootn(x, 3)",
                "x: positive",
                "1",
                6,
                ["1", "1/3", "-1/9", "5/81", "-10/243", "22/729"],
            ),
        ];

        crate::functions::reset_differentiate_counters();
        crate::functions::reset_series_counters();

        for (idx, (expr_src, scope_src, center_src, order, expected_coeffs)) in
            cases.iter().enumerate()
        {
            let mut ctx = test_context();
            let zero = Term::number(Rational::from(0_i64), &mut ctx).unwrap();
            let scope = parse_scope_opt(scope_src, &mut ctx);
            let fv = FunctionValue::parse(expr_src, scope.clone(), &mut ctx).unwrap();
            let center = parse(center_src, &mut ctx).unwrap();
            let expansion = fv.series("x", &center, *order, &mut ctx).unwrap();
            assert!(
                expansion.is_evaluated(),
                "expected evaluated series at case {idx} ({expr_src} at {center_src})"
            );
            let coeffs = expansion.coefficients().expect("evaluated coefficients");

            let mut cur_fv = fv;
            let mut factorial: i64 = 1;
            for (k_usize, expected_src) in expected_coeffs.iter().enumerate() {
                let k = u64::try_from(k_usize).unwrap();
                let k_i64 = i64::try_from(k_usize).unwrap();
                if k_i64 > 1 {
                    factorial = factorial.checked_mul(k_i64).unwrap();
                }

                if k > 0 {
                    let step = cur_fv.differentiate("x", 1, &mut ctx).unwrap();
                    let active_branch =
                        select_open_branch_at_point(step.term(), "x", &center, &mut ctx);
                    cur_fv =
                        FunctionValue::from_term(&active_branch, scope.clone(), &mut ctx).unwrap();
                }
                let value_at_c = eval_term_at_point(cur_fv.term(), "x", &center, &mut ctx);
                let inv_fact =
                    Rational::new(Integer::from(1_i64), Integer::from(factorial), &mut ctx)
                        .unwrap();
                let inv_fact_term = Term::number(inv_fact, &mut ctx).unwrap();
                let deriv_coeff = Term::product(&[inv_fact_term, value_at_c], &mut ctx).unwrap();

                let series_coeff = coeffs
                    .iter()
                    .find_map(|(exp, term)| (*exp == k_i64).then(|| term.clone()))
                    .unwrap_or_else(|| zero.clone());

                assert!(
                    deriv_coeff.equals(&series_coeff, &mut ctx).unwrap(),
                    "derivative/series mismatch at case {idx} ({expr_src} at {center_src}), k={k}: deriv={} vs series={}",
                    deriv_coeff.display(&mut ctx).unwrap(),
                    series_coeff.display(&mut ctx).unwrap()
                );

                let expected_term = parse(expected_src, &mut ctx).unwrap();
                assert!(
                    series_coeff.equals(&expected_term, &mut ctx).unwrap(),
                    "oracle mismatch at case {idx} ({expr_src} at {center_src}), k={k}: got={} vs want={expected_src}",
                    series_coeff.display(&mut ctx).unwrap()
                );
            }
        }

        // Confirm both derivative and series registry slots were read for all
        // eleven registered functions during the consistency run.
        let diff_counts = crate::functions::differentiate_registry_slot_counts();
        let series_counts = crate::functions::series_registry_expansion_counts();
        for slot in 0..11 {
            assert!(
                diff_counts[slot] >= 1,
                "consistency check did not exercise derivative slot {slot}"
            );
            assert!(
                series_counts[slot] >= 1,
                "consistency check did not exercise series slot {slot}"
            );
        }
    }

    #[test]
    fn registered_names_parse_and_display_canonically_for_all_eleven_functions() {
        let mut ctx = test_context();

        for (id, expected_name, expected_arity) in KEYS {
            let rec = record(id);
            let canonical = std::str::from_utf8(&rec.name[..rec.length])
                .expect("registered name bytes must be UTF-8");
            assert_eq!(canonical, expected_name);
            assert_eq!(rec.arity, expected_arity);

            let call_src = match rec.arity {
                1 => format!("{canonical}(x)"),
                2 => format!("{canonical}(x, 3)"),
                other => panic!("unexpected registered arity {other} for {canonical}"),
            };

            // 1. Parser entry (`syntax::parse`) + `Term::display` + re-parse.
            let parsed = parse(&call_src, &mut ctx).unwrap();
            assert_eq!(parsed.kind(), TermKind::Call);
            assert_eq!(parsed.call_class(), Some(CallClass::Registered));
            assert_eq!(parsed.as_call(), Some(canonical));
            let displayed = parsed.display(&mut ctx).unwrap();
            assert_eq!(displayed, call_src);
            let reparsed = parse(&displayed, &mut ctx).unwrap();
            assert!(reparsed.equals(&parsed, &mut ctx).unwrap());

            // 2. Function-value parser entry (`FunctionValue::parse`).
            let fv = FunctionValue::parse(&call_src, Assumptions::new(), &mut ctx).unwrap();
            assert_eq!(fv.term().call_class(), Some(CallClass::Registered));
            assert_eq!(fv.term().as_call(), Some(canonical));
            assert_eq!(fv.term().display(&mut ctx).unwrap(), call_src);

            // 3. Public command entry (`execute("fexpr")`).
            let req = Request::new("fexpr", "", &call_src);
            let out = execute(&req, &mut ctx);
            match out.result() {
                Ok(Settled::Value(Answer::FunctionValue(cmd_fv))) => {
                    assert_eq!(cmd_fv.term().call_class(), Some(CallClass::Registered));
                    assert_eq!(cmd_fv.term().as_call(), Some(canonical));
                    assert_eq!(cmd_fv.term().display(&mut ctx).unwrap(), call_src);
                    assert!(cmd_fv.term().equals(&parsed, &mut ctx).unwrap());
                }
                other => panic!("fexpr failed for {call_src}: {other:?}"),
            }
        }
    }

    #[test]
    fn all_required_slot_categories_and_identities_are_filled_for_all_eleven_functions() {
        const NODE_DOMAIN_CUT_SLOTS: [SlotId; 6] = [
            SlotId::Domain,
            SlotId::Support,
            SlotId::Cut,
            SlotId::ClosedSide,
            SlotId::CutValue,
            SlotId::PrincipalRange,
        ];
        const SPECIAL_AND_SYMMETRY_SLOTS: [SlotId; 12] = [
            SlotId::AtZero,
            SlotId::AtOne,
            SlotId::AtMinusOne,
            SlotId::AtUnit,
            SlotId::Family,
            SlotId::QuarterTurns,
            SlotId::UndefinedPoints,
            SlotId::Period,
            SlotId::Parity,
            SlotId::SignRule,
            SlotId::Conjugation,
            SlotId::ZerosAndPoles,
        ];
        const DERIVATIVE_SLOTS: [SlotId; 2] = [SlotId::Derivative, SlotId::Region];
        const SERIES_SLOTS: [SlotId; 2] = [SlotId::Expansion, SlotId::PoleExpansion];
        const NUMERICAL_SLOTS: [SlotId; 4] = [
            SlotId::Kernel,
            SlotId::Requirement,
            SlotId::TaylorModel,
            SlotId::Binary64,
        ];
        const OTHER_FILLED_SLOTS: [SlotId; 2] = [SlotId::Analyticity, SlotId::Inference];

        for (id, key, _) in KEYS {
            let entry = items(id);
            for slot in NODE_DOMAIN_CUT_SLOTS
                .into_iter()
                .chain(SPECIAL_AND_SYMMETRY_SLOTS)
                .chain(DERIVATIVE_SLOTS)
                .chain(SERIES_SLOTS)
                .chain(NUMERICAL_SLOTS)
                .chain(OTHER_FILLED_SLOTS)
            {
                assert!(
                    !is_slot_empty(&entry, slot),
                    "required slot {slot:?} is empty on `{key}`"
                );
            }
        }

        // All ten identity entries are well-formed and cover every registered
        // function at least once.
        const ALL_IDENTITIES: [FunctionIdentityId; 10] = [
            FunctionIdentityId::SqrtEqRootn,
            FunctionIdentityId::RootnOne,
            FunctionIdentityId::AbsAbs,
            FunctionIdentityId::RootPow,
            FunctionIdentityId::SqrtSq,
            FunctionIdentityId::LogExp,
            FunctionIdentityId::ExpLog,
            FunctionIdentityId::SinAsin,
            FunctionIdentityId::CosAcos,
            FunctionIdentityId::TanAtan,
        ];
        let mut seen = [false; 11];
        for id in ALL_IDENTITIES {
            let entry = identity(id);
            assert_eq!(entry.id, id);
            assert!(
                (1..=2).contains(&entry.count),
                "identity {id:?} has invalid record count {}",
                entry.count
            );
            for &fn_id in &entry.records[..entry.count] {
                let pos = KEYS
                    .iter()
                    .position(|(k, _, _)| *k == fn_id)
                    .expect("identity names a registered function");
                seen[pos] = true;
            }
        }
        assert_eq!(
            seen, [true; 11],
            "every registered function must appear in an identity"
        );
    }

    /// Parses an exact signed integer or fraction `"a"` / `"a/b"` into a
    /// `Rational` with zero floating-point arithmetic.
    fn parse_exact_rational(text: &str, ctx: &mut Context) -> Rational {
        if let Some((num_s, den_s)) = text.split_once('/') {
            let num = parse_signed_int(num_s, ctx);
            let den = parse_signed_int(den_s, ctx);
            Rational::new(num, den, ctx)
                .unwrap_or_else(|e| panic!("invalid rational {text:?}: {e}"))
        } else {
            Rational::from(parse_signed_int(text, ctx))
        }
    }

    fn parse_signed_int(text: &str, ctx: &mut Context) -> Integer {
        let (neg, digits) = match text.strip_prefix('-') {
            Some(rest) => (true, rest),
            None => (false, text),
        };
        let mut q = Rational::parse_decimal(digits, ctx)
            .unwrap_or_else(|e| panic!("invalid decimal integer {text:?}: {e}"));
        assert!(q.is_integer(), "expected integer, got {text:?}");
        if neg {
            q = q.negate(ctx).unwrap();
        }
        q.numerator().clone()
    }

    /// Parses an ASCII decimal or scientific-notation literal into an exact
    /// `Rational` with zero floating-point arithmetic.
    fn parse_decimal_rational(text: &str, ctx: &mut Context) -> Rational {
        assert!(!text.is_empty(), "empty decimal literal");
        if text == "0" {
            return Rational::from(0_i64);
        }
        let (neg, rest) = match text.strip_prefix('-') {
            Some(r) => (true, r),
            None => (false, text),
        };
        let (mantissa, exp10): (&str, i64) = match rest.split_once(['e', 'E']) {
            Some((m, e_str)) => {
                let e: i64 = e_str
                    .parse()
                    .unwrap_or_else(|e| panic!("invalid exponent in {text:?}: {e}"));
                (m, e)
            }
            None => (rest, 0),
        };
        let (whole, frac) = match mantissa.split_once('.') {
            Some((w, f)) => (w, f),
            None => (mantissa, ""),
        };
        let combined = format!("{whole}{frac}");
        assert!(
            !combined.is_empty() && combined.bytes().all(|b| b.is_ascii_digit()),
            "invalid decimal mantissa in {text:?}"
        );
        let base = Rational::parse_decimal(&combined, ctx)
            .unwrap_or_else(|e| panic!("failed to parse mantissa {combined:?}: {e}"));
        let total_exp = exp10 - (frac.len() as i64);
        let scaled = if total_exp == 0 {
            base
        } else {
            let scale = Rational::from(10_i64)
                .power(total_exp, ctx)
                .unwrap_or_else(|e| panic!("10^{total_exp} failed: {e}"));
            base.multiply(&scale, ctx).unwrap()
        };
        if neg {
            scaled.negate(ctx).unwrap()
        } else {
            scaled
        }
    }

    fn real_ball_intersects_bracket(
        ball: &RealBall,
        ref_lo: &Rational,
        ref_hi: &Rational,
        ctx: &mut Context,
    ) -> bool {
        let lo_le_ref_hi = !matches!(
            ball.lower().compare(ref_hi, ctx).unwrap(),
            Ordering::Greater
        );
        let ref_lo_le_hi = !matches!(
            ref_lo.compare(ball.upper(), ctx).unwrap(),
            Ordering::Greater
        );
        lo_le_ref_hi && ref_lo_le_hi
    }

    #[test]
    fn registry_numerical_dispatch_matches_mpmath_random_110_rows() {
        const FIXTURE: &str = include_str!("../../tests/fixtures/mpmath-registry-random.tsv");
        let lines: Vec<&str> = FIXTURE.lines().collect();
        assert!(lines.len() >= 5, "fixture missing header lines");
        assert!(lines[0].starts_with("# source: ") && lines[0].contains("mpmath==1.3.0"));
        assert!(lines[1].starts_with("# precision: "));
        assert!(lines[2].starts_with("# command: "));
        assert!(lines[3].starts_with("# license: ") && lines[3].contains("BSD-3-Clause"));
        assert_eq!(
            lines[4],
            "id\tfunction\tdomain\targ_re\targ_im\taux_param\tref_re_lo\tref_re_hi\tref_im_lo\tref_im_hi"
        );

        let data_lines = &lines[5..];
        assert_eq!(data_lines.len(), 110, "expected 110 random fixture rows");

        let mut seen_ids = std::collections::BTreeSet::new();
        let mut counts_per_fn = [0_usize; 11];

        reset_registry_numerical_counters();

        for (idx, line) in data_lines.iter().enumerate() {
            let cols: Vec<&str> = line.split('\t').collect();
            let [
                row_id,
                function,
                domain,
                arg_re_s,
                arg_im_s,
                aux_param,
                ref_re_lo_s,
                ref_re_hi_s,
                ref_im_lo_s,
                ref_im_hi_s,
            ] = cols.as_slice()
            else {
                panic!("row {} must have 10 columns", idx + 1);
            };
            assert!(seen_ids.insert(*row_id), "duplicate row id {row_id}");

            let fn_id = super::lookup(function.as_bytes())
                .unwrap_or_else(|| panic!("unknown registry function {function:?} in {row_id}"));
            counts_per_fn[fn_id as usize] += 1;

            let degree = match fn_id {
                FunctionId::Rootn => Some(
                    aux_param
                        .parse::<u32>()
                        .unwrap_or_else(|e| panic!("invalid rootn degree in {row_id}: {e}")),
                ),
                _ => {
                    assert_eq!(*aux_param, "-", "unexpected aux_param in {row_id}");
                    None
                }
            };

            let mut ctx = Context::new(
                Limits::new()
                    .with_max_work(500_000_000)
                    .with_max_integer_bits(32_768)
                    .with_max_nodes(65_536)
                    .with_max_storage_bytes(4_194_304),
                CancelFlag::new(),
            );
            let arg_re = parse_exact_rational(arg_re_s, &mut ctx);
            let arg_im = parse_exact_rational(arg_im_s, &mut ctx);
            let ref_re_lo = parse_decimal_rational(ref_re_lo_s, &mut ctx);
            let ref_re_hi = parse_decimal_rational(ref_re_hi_s, &mut ctx);
            let ref_im_lo = parse_decimal_rational(ref_im_lo_s, &mut ctx);
            let ref_im_hi = parse_decimal_rational(ref_im_hi_s, &mut ctx);
            assert!(
                !matches!(
                    ref_re_lo.compare(&ref_re_hi, &mut ctx).unwrap(),
                    Ordering::Greater
                ),
                "{row_id}: ref_re_lo > ref_re_hi"
            );
            assert!(
                !matches!(
                    ref_im_lo.compare(&ref_im_hi, &mut ctx).unwrap(),
                    Ordering::Greater
                ),
                "{row_id}: ref_im_lo > ref_im_hi"
            );

            let working_bits = 160_u32;
            let precision = Precision::new(128, Rounding::NearestEven, &mut ctx).unwrap();
            let arg = if *domain == "real" {
                assert_eq!(*arg_im_s, "0", "{row_id}: real row must have arg_im = 0");
                ComplexBall::from_rational(&arg_re, working_bits, &mut ctx).unwrap()
            } else {
                let re_ball = RealBall::from_rational(&arg_re, working_bits, &mut ctx).unwrap();
                let im_ball = RealBall::from_rational(&arg_im, working_bits, &mut ctx).unwrap();
                ComplexBall::new(&re_ball, &im_ball, &mut ctx).unwrap()
            };

            let res = dispatch_registered(fn_id, &arg, degree, &precision, working_bits, &mut ctx)
                .unwrap_or_else(|e| panic!("{row_id} ({function}) dispatch failed: {e}"));
            assert_eq!(
                res.status(),
                NumericStatus::Converged,
                "{row_id} ({function}) did not converge at 128 bits: {res:?}"
            );
            assert_eq!(res.guarantee(), Guarantee::Certified, "{row_id}");
            let ball = res
                .enclosure()
                .expect("converged dispatch must carry an enclosure");
            assert!(
                real_ball_intersects_bracket(ball.real(), &ref_re_lo, &ref_re_hi, &mut ctx),
                "{row_id} ({function}) real enclosure {ball} missed [{ref_re_lo_s}, {ref_re_hi_s}]"
            );
            assert!(
                real_ball_intersects_bracket(ball.imaginary(), &ref_im_lo, &ref_im_hi, &mut ctx),
                "{row_id} ({function}) imag enclosure {ball} missed [{ref_im_lo_s}, {ref_im_hi_s}]"
            );
        }

        // Verify exact 10-point coverage and 10 enclosure kernel dispatches
        // for each of the 11 registered functions (110 total).
        assert_eq!(counts_per_fn, [10; 11]);
        assert_eq!(registry_numerical_slot_counts(), [10; 11]);
    }
}
