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
    use super::*;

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
}
