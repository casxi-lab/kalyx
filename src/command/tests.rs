//! Unit tests of the command entry for what code outside the library cannot
//! build: the dispatch table, its index in the contract and its metadata, the
//! rejection of settings other than the default, the operand table under signatures
//! with roles, including synthetic optional and repeatable roles, the lines
//! of a state, of an answer, of a request parameter, of messages that need
//! escaping and of errors with cause frames, the representative lines of
//! the serialization at their limits and under cancellation, the bound of
//! the fallback line and the table of value kinds. Errors are compared by
//! kind, span, cause frames and exceeded limit, never by the wording of a
//! message, but for the three rules that the message of a missing role ends
//! with its role, that the message of an unknown operation lists the
//! operations of the dispatch table and that the longest message, that of an
//! unknown operation, has the bytes that the bound of the fallback line
//! counts.

use std::collections::BTreeSet;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use crate::assumptions::Assumptions;
use crate::context::{CancelFlag, CancelProbe, Clock};
use crate::session::Session;
use crate::term::{Term, TermKind};
use crate::value::VALUE_KINDS;
use crate::{
    CauseFrame, Context, Error, ErrorClass, ErrorKind, FaultKind, Guarantee, LimitAmount,
    LimitExceeded, LimitField, LimitId, LimitScope, Limits, MathState, Result, Settled, Span,
};

use super::dispatch::{
    CATEGORY_NAMES, CommandOperation, NESTED_FRAMES, OPERATIONS, lookup, signature,
};
use super::line::answer_line;
use super::metadata::{RoleMeta, RolePresence, operation, operations};
use super::operands::{self, Operands, Signature};
use super::{Answer, Outcome, Request, check_default, execute, guarantee_keyword, serialize};

fn context(limits: Limits) -> Context {
    Context::new(limits, CancelFlag::new())
}

/// An outcome with the versions 1, 2 and 3 and the result `result`.
fn outcome(result: Result<Settled<Answer>>) -> Outcome {
    Outcome {
        input_version: 1,
        context_version: 2,
        settings_version: 3,
        committed_context_version: None,
        result,
    }
}

/// The line of `outcome` under the default limits, with the output that it
/// charged.
fn line(outcome: &Outcome) -> (String, u64) {
    let c = &mut context(Limits::new());
    let bytes = serialize(outcome, c).unwrap();
    assert_eq!(
        c.output_used(),
        bytes.len() as u64,
        "every byte is charged once"
    );
    (String::from_utf8(bytes).unwrap(), c.output_used())
}

/// The contract of the command entry.
const CONTRACT: &str = include_str!("../../docs/components/command/contract.md");

/// The input syntax and semantics, with the output lines and the table of
/// value kinds.
const SEMANTICS: &str = include_str!("../../docs/semantics.md");

/// The rows of the Markdown table under the header line `header` in
/// `text`, which may be indented, each as its cells without their
/// surrounding spaces.
fn table_rows<'a>(text: &'a str, header: &str) -> Vec<Vec<&'a str>> {
    let mut lines = text
        .lines()
        .map(str::trim_start)
        .skip_while(|line| *line != header);
    assert_eq!(lines.next(), Some(header), "no table {header:?}");
    assert!(
        lines.next().is_some_and(|rule| rule.starts_with("| ---")),
        "{header:?}"
    );
    lines
        .take_while(|line| line.starts_with('|'))
        .map(|line| line.trim_matches('|').split(" | ").map(str::trim).collect())
        .collect()
}

// The dispatch table holds the operations of this release, each
// once, and a lookup finds each by its name, byte for byte, and nothing else.
// The operation index of the contract names the same operations in the same
// order: the table is the one place that registers an operation, by name.
// The message of an unknown operation lists the operations of the table, in
// its order, and no other name after the first of them, so it changes with
// the table.
#[test]
fn the_dispatch_table_holds_all_operations() {
    assert_eq!(
        OPERATIONS,
        [
            ("eval", CommandOperation::Eval),
            ("expand", CommandOperation::Expand),
            ("diff", CommandOperation::Diff),
            ("divrem", CommandOperation::Divrem),
            ("gcd", CommandOperation::Gcd),
            ("gcdex", CommandOperation::Gcdex),
            ("resultant", CommandOperation::Resultant),
            ("discriminant", CommandOperation::Discriminant),
            ("compose", CommandOperation::Compose),
            ("squarefree", CommandOperation::Squarefree),
            ("roots", CommandOperation::Roots),
            ("count-roots", CommandOperation::CountRoots),
            ("refine", CommandOperation::Refine),
            ("fexpr", CommandOperation::Fexpr),
            ("simplify", CommandOperation::Simplify),
            ("factor", CommandOperation::Factor),
            ("apart", CommandOperation::Apart),
            ("f-refine", CommandOperation::FRefine),
            ("ask", CommandOperation::Ask),
            ("f-ask", CommandOperation::FAsk),
            ("poly-ring", CommandOperation::PolyRing),
            ("mpoly", CommandOperation::Mpoly),
            ("mdiv", CommandOperation::Mdiv),
            ("mgcd", CommandOperation::Mgcd),
            ("mfactor", CommandOperation::Mfactor),
            ("mp-at", CommandOperation::MpAt),
            ("msubs", CommandOperation::Msubs),
            ("mdiff", CommandOperation::Mdiff),
            ("f-diff", CommandOperation::FDiff),
            ("rat-diff", CommandOperation::RatDiff),
            ("f-series", CommandOperation::FSeries),
            ("alg", CommandOperation::Alg),
            ("alg-root", CommandOperation::AlgRoot),
            ("radical", CommandOperation::Radical),
            ("alg-compare", CommandOperation::AlgCompare),
            ("minpoly", CommandOperation::Minpoly),
            ("alg-at", CommandOperation::AlgAt),
            ("f-subs", CommandOperation::FSubs),
            ("subs", CommandOperation::Subs),
            ("at", CommandOperation::At),
            ("complex", CommandOperation::Complex),
            ("complex-roots", CommandOperation::ComplexRoots),
            ("complex-root", CommandOperation::ComplexRoot),
            ("conjugate", CommandOperation::Conjugate),
            ("norm2", CommandOperation::Norm2),
            ("principal-root", CommandOperation::PrincipalRoot),
            ("complex-minpoly", CommandOperation::ComplexMinpoly),
            ("complex-at", CommandOperation::ComplexAt),
            ("complex-equal", CommandOperation::ComplexEqual),
            ("complex-real", CommandOperation::ComplexReal),
            ("complex-imag", CommandOperation::ComplexImag),
            ("ineq", CommandOperation::Ineq),
            ("interval", CommandOperation::Interval),
            ("set", CommandOperation::Set),
            ("set-union", CommandOperation::SetUnion),
            ("set-intersect", CommandOperation::SetIntersect),
            ("set-difference", CommandOperation::SetDifference),
            ("set-complement", CommandOperation::SetComplement),
            ("contains", CommandOperation::Contains),
            ("rel-and", CommandOperation::RelAnd),
            ("rel-or", CommandOperation::RelOr),
            ("rel-not", CommandOperation::RelNot),
            ("number-field", CommandOperation::NumberField),
            ("field-element", CommandOperation::FieldElement),
            ("field-value", CommandOperation::FieldValue),
            ("precision", CommandOperation::Precision),
            ("ball", CommandOperation::Ball),
            ("round", CommandOperation::Round),
            ("approx", CommandOperation::Approx),
            ("session-set", CommandOperation::SessionSet),
            ("session-get", CommandOperation::SessionGet),
            ("session-vars", CommandOperation::SessionVars),
            ("session-clear", CommandOperation::SessionClear),
            ("assume", CommandOperation::Assume),
            ("assumptions", CommandOperation::Assumptions),
            ("series-coeff", CommandOperation::SeriesCoeff),
            ("col-len", CommandOperation::ColLen),
            ("col-elem", CommandOperation::ColElem),
            ("col-slice", CommandOperation::ColSlice),
            ("col-concat", CommandOperation::ColConcat),
            ("col-equal", CommandOperation::ColEqual),
            ("col-field", CommandOperation::ColField),
            ("col-lookup", CommandOperation::ColLookup),
            ("col-contains", CommandOperation::ColContains),
            ("literal", CommandOperation::Literal),
            ("iter-range", CommandOperation::IterRange),
            ("iter-counter", CommandOperation::IterCounter),
            ("iter-repeat", CommandOperation::IterRepeat),
            ("iter-list", CommandOperation::IterList),
            ("iter-map", CommandOperation::IterMap),
            ("iter-filter", CommandOperation::IterFilter),
            ("iter-zip", CommandOperation::IterZip),
            ("iter-product", CommandOperation::IterProduct),
            ("iter-permutations", CommandOperation::IterPermutations),
            ("iter-combinations", CommandOperation::IterCombinations),
            ("iter-collect", CommandOperation::IterCollect),
            ("iter-step", CommandOperation::IterStep),
            ("encode-value", CommandOperation::EncodeValue),
            ("decode-value", CommandOperation::DecodeValue),
            ("value-digest", CommandOperation::ValueDigest),
            ("program", CommandOperation::Program),
            ("fn", CommandOperation::Fn),
            ("call", CommandOperation::Call),
            ("rand-stream", CommandOperation::RandStream),
            ("rand-fork", CommandOperation::RandFork),
            ("rand-int", CommandOperation::RandInt),
            ("rand-permute", CommandOperation::RandPermute),
            ("deps", CommandOperation::Deps),
        ]
    );
    for (name, operation) in OPERATIONS {
        assert_eq!(lookup(name).unwrap(), (name, operation));
    }
    for name in ["", "Eval", "eval ", " eval", "evaluate", "solve", "dif"] {
        let error = lookup(name).unwrap_err();
        assert_eq!(
            error.kind(),
            ErrorKind::Fault(FaultKind::Unsupported),
            "{name:?}"
        );
        assert_eq!(error.span(), None);
        assert!(error.frames().is_empty());
    }
    let index = table_rows(
        CONTRACT,
        "| Operation | Contract | Signature | Result | Since |",
    );
    let names: Vec<String> = index.iter().map(|row| row[0].replace('`', "")).collect();
    let registered: Vec<&str> = OPERATIONS.iter().map(|(name, _)| *name).collect();
    assert_eq!(names, registered);
    for (i, row) in index.iter().enumerate() {
        assert_eq!(row.len(), 5, "{row:?}");
        let expected_result = match registered[i] {
            "divrem" => "`Answer::Divrem`",
            "gcdex" => "`Answer::Gcdex`",
            "squarefree" => "`Answer::Squarefree`",
            "roots" | "refine" => "`Answer::Roots`",
            "count-roots" => "`Answer::RootCount`",
            "fexpr" | "f-refine" | "f-diff" | "f-subs" | "series-coeff" => {
                "`Answer::FunctionValue`"
            }
            "factor" => "`Answer::Factorization`",
            "apart" => "`Answer::PartialFractions`",
            "rat-diff" => "`Answer::RationalFunction`",
            "ask" | "f-ask" | "complex-equal" | "contains" => "`Answer::Query`",
            "poly-ring" => "`Answer::MultivariateRing`",
            "mpoly" | "mgcd" | "msubs" | "mdiff" => "`Answer::MultivariatePolynomial`",
            "mdiv" => "`Answer::MultivariateDivision`",
            "mfactor" => "`Answer::MultivariateFactorization`",
            "f-series" => "`Answer::Series`",
            "alg" | "alg-root" | "radical" | "alg-at" | "norm2" | "complex-real"
            | "complex-imag" => "`Answer::RealAlgebraic`",
            "complex" | "complex-root" | "conjugate" | "principal-root" | "complex-at"
            | "field-value" => "`Answer::ComplexAlgebraic`",
            "complex-roots" => "`Answer::ComplexRoots`",
            "interval" | "set" | "set-union" | "set-intersect" | "set-difference"
            | "set-complement" => "`Answer::RealSet`",
            "ineq" | "rel-and" | "rel-or" | "rel-not" => "`Answer::RealRelation`",
            "number-field" => "`Answer::NumberField`",
            "field-element" => "`Answer::FieldElement`",
            "precision" => "`Answer::Precision`",
            "ball" => "`Answer::RealBall` or `Answer::ComplexBall`",
            "round" => "`Answer::RoundedReal`",
            "approx" => "`Answer::RealBall`, `Answer::ComplexBall`, or `Settled::State`",
            "session-set" => {
                "the result of the operation that it runs, an `Answer` or `Settled::State`"
            }
            "session-get" => "the `Answer` of the bound value",
            "session-vars" | "deps" => "`Answer::List`",
            "iter-collect" => "`Answer::List`, or `Settled::State`",
            "assume" | "assumptions" => "`Answer::AssumptionScope`",
            "simplify" => {
                "`Answer::Term`; in a session, for an input that is the name of a stored value, also the `Answer` of that value"
            }
            "col-elem" => "the `Answer` of the element",
            "col-slice" | "col-concat" => "`Answer::Text`, `Answer::List`, or `Answer::Tuple`",
            "col-equal" | "col-contains" => "`Answer::Truth`",
            "col-field" => "the `Answer` of the field value",
            "col-lookup" => "the `Answer` of the entry value",
            "literal" | "decode-value" => "the `Answer` of the value",
            "iter-range" | "iter-counter" | "iter-repeat" | "iter-list" | "iter-map"
            | "iter-filter" | "iter-zip" | "iter-product" | "iter-permutations"
            | "iter-combinations" => "`Answer::Iterator`",
            "iter-step" => "`Answer::Record`, or `Settled::State`",
            "rand-int" | "rand-permute" => "`Answer::Record`",
            "rand-stream" | "rand-fork" => "`Answer::RandomStream`",
            "encode-value" | "value-digest" => "`Answer::Text`",
            "program" | "call" => "the `Answer` of the result, or `Settled::State`",
            "fn" => "`Answer::UserFunction`",
            _ => "`Answer::Term`",
        };
        let expected_since = if i < 3 {
            "`v0.1.0`"
        } else if i < 65 {
            "`v0.2.0`"
        } else {
            "`v0.3.0`"
        };
        assert_eq!(row[3], expected_result, "{row:?}");
        assert_eq!(row[4], expected_since, "{row:?}");
    }
    let unknown = lookup("solve").unwrap_err();
    let message = unknown.message();
    let words: Vec<&str> = message
        .split(|character: char| !(character.is_ascii_alphanumeric() || character == '-'))
        .filter(|word| !word.is_empty())
        .collect();
    let first = words
        .iter()
        .position(|word| *word == registered[0])
        .unwrap_or_else(|| panic!("{message:?}"));
    assert!(
        words[..first].iter().all(|word| !registered.contains(word)),
        "{message:?}"
    );
    let listed: Vec<&str> = words[first..]
        .iter()
        .copied()
        .filter(|word| *word != "and")
        .collect();
    assert_eq!(listed, registered, "the message lists the table");
}

/// A settings record with one setting, standing in for a later release: its
/// default is `0`.
#[derive(Debug, Default, PartialEq)]
struct LaterSettings {
    precision: u32,
}

/// Every operation with its first version, what it reads beside its roles,
/// and its roles, each with its presence and its start symbol, written out
/// apart from the dispatch table.
const METADATA: &str = "\
eval | v0.1.0 | input | -
expand | v0.1.0 | variable input | -
diff | v0.1.0 | variable input | -
divrem | v0.2.0 | variable input | divisor required input
gcd | v0.2.0 | variable input | right required input
gcdex | v0.2.0 | variable input | right required input
resultant | v0.2.0 | variable input | right required input
discriminant | v0.2.0 | variable input | -
compose | v0.2.0 | variable input | inner required input
squarefree | v0.2.0 | variable input | -
roots | v0.2.0 | variable input | -
count-roots | v0.2.0 | variable input | lower optional input, upper optional input
refine | v0.2.0 | variable input | width required input
fexpr | v0.2.0 | input | scope optional scope_input
simplify | v0.2.0 | input | -
factor | v0.2.0 | variable input | -
apart | v0.2.0 | variable input | -
f-refine | v0.2.0 | input | scope optional scope_input
ask | v0.2.0 | input | property required property, scope optional scope_input
f-ask | v0.2.0 | input | property required property, scope optional scope_input
poly-ring | v0.2.0 | - | variables required symbols, monomial_order required monomial_order
mpoly | v0.2.0 | input | variables required symbols, monomial_order required monomial_order
mdiv | v0.2.0 | input | variables required symbols, monomial_order required monomial_order, divisor repeatable input
mgcd | v0.2.0 | input | variables required symbols, monomial_order required monomial_order, right required input
mfactor | v0.2.0 | input | variables required symbols, monomial_order required monomial_order
mp-at | v0.2.0 | input | variables required symbols, monomial_order required monomial_order, value repeatable input
msubs | v0.2.0 | input | variables required symbols, monomial_order required monomial_order, binding repeatable binding
mdiff | v0.2.0 | variable input | variables required symbols, monomial_order required monomial_order
f-diff | v0.2.0 | variable input | scope optional scope_input, order optional input
rat-diff | v0.2.0 | variable input | -
f-series | v0.2.0 | variable input | scope optional scope_input, center required input, order required input
alg | v0.2.0 | input | -
alg-root | v0.2.0 | variable input | index required input
radical | v0.2.0 | input | degree required input
alg-compare | v0.2.0 | input | right required input
minpoly | v0.2.0 | variable input | -
alg-at | v0.2.0 | variable input | point required input
f-subs | v0.2.0 | input | scope optional scope_input, binding repeatable binding
subs | v0.2.0 | input | binding required repeatable binding
at | v0.2.0 | variable input | point required input
complex | v0.2.0 | input | -
complex-roots | v0.2.0 | variable input | -
complex-root | v0.2.0 | variable input | index required input
conjugate | v0.2.0 | input | -
norm2 | v0.2.0 | input | -
principal-root | v0.2.0 | input | degree required input
complex-minpoly | v0.2.0 | variable input | -
complex-at | v0.2.0 | variable input | point required input
complex-equal | v0.2.0 | input | right required input
complex-real | v0.2.0 | input | -
complex-imag | v0.2.0 | input | -
ineq | v0.2.0 | variable input | -
interval | v0.2.0 | input | -
set | v0.2.0 | input | -
set-union | v0.2.0 | input | right required set_input
set-intersect | v0.2.0 | input | right required set_input
set-difference | v0.2.0 | input | right required set_input
set-complement | v0.2.0 | input | -
contains | v0.2.0 | input | point required input
rel-and | v0.2.0 | variable input | right required condition_input
rel-or | v0.2.0 | variable input | right required condition_input
rel-not | v0.2.0 | variable input | -
number-field | v0.2.0 | variable input | embedding required input
field-element | v0.2.0 | input | field required field_input
field-value | v0.2.0 | input | field required field_input
precision | v0.3.0 | input | rounding required rounding, abs_tolerance optional input, rel_tolerance optional input, initial_guard_bits optional u32, max_guard_bits optional u32, max_iterations optional usize
ball | v0.3.0 | input | real_lower required input, real_upper required input, imag_lower optional input, imag_upper optional input
round | v0.3.0 | input | bits required u32, rounding required rounding
approx | v0.3.0 | input | precision required precision, scope required scope_input, binding repeatable binding
session-set | v0.3.0 | variable input | name required symbol, operation required operation
session-get | v0.3.0 | - | name required symbol
session-vars | v0.3.0 | - | -
session-clear | v0.3.0 | - | name optional symbol
assume | v0.3.0 | input | mode optional assume_mode
assumptions | v0.3.0 | - | scope repeatable scope_input
series-coeff | v0.3.0 | input | power required input
col-len | v0.3.0 | input | -
col-elem | v0.3.0 | input | position required literal_input
col-slice | v0.3.0 | input | start required literal_input, end required literal_input
col-concat | v0.3.0 | input | right required literal_input
col-equal | v0.3.0 | input | right required literal_input
col-field | v0.3.0 | input | field required identifier
col-lookup | v0.3.0 | input | key required literal_input
col-contains | v0.3.0 | input | key required literal_input
literal | v0.3.0 | input | -
iter-range | v0.3.0 | input | end required literal_input, step optional literal_input
iter-counter | v0.3.0 | input | step optional literal_input
iter-repeat | v0.3.0 | input | -
iter-list | v0.3.0 | input | -
iter-map | v0.3.0 | input | function required literal_input
iter-filter | v0.3.0 | input | function required literal_input
iter-zip | v0.3.0 | input | right required literal_input
iter-product | v0.3.0 | - | source repeatable literal_input
iter-permutations | v0.3.0 | input | count required literal_input
iter-combinations | v0.3.0 | input | count required literal_input
iter-collect | v0.3.0 | input | -
iter-step | v0.3.0 | input | -
encode-value | v0.3.0 | input | -
decode-value | v0.3.0 | input | -
value-digest | v0.3.0 | input | -
program | v0.3.0 | input | -
fn | v0.3.0 | input | -
call | v0.3.0 | input | -
rand-stream | v0.3.0 | input | algorithm optional random_algorithm
rand-fork | v0.3.0 | input | label required literal_input
rand-int | v0.3.0 | input | low required literal_input, high required literal_input, count optional literal_input
rand-permute | v0.3.0 | input | stream required literal_input
deps | v0.3.0 | input | kind optional deps_kind
";

// The metadata has one entry for each operation of the dispatch table, in its
// order, with the roles of its signature, and gives what the table above and
// the operation index of the contract state. The index tags the operations
// that need a session.
#[test]
fn the_metadata_matches_the_dispatch_table() {
    let index = table_rows(
        CONTRACT,
        "| Operation | Contract | Signature | Result | Since |",
    );
    let expected: Vec<&str> = METADATA.lines().collect();
    assert_eq!(operations().len(), OPERATIONS.len());
    assert_eq!(expected.len(), OPERATIONS.len());
    assert_eq!(index.len(), OPERATIONS.len());
    let mut summaries = BTreeSet::new();
    for (position, meta) in operations().iter().enumerate() {
        let (name, command) = OPERATIONS[position];
        assert_eq!(meta.name(), name);
        assert_eq!(meta.roles(), signature(command).roles, "{name}");
        assert!(
            operation(name).is_some_and(|found| std::ptr::eq(found, meta)),
            "{name}"
        );

        let reads = match (meta.reads_variable(), meta.reads_input()) {
            (true, true) => "variable input",
            (false, true) => "input",
            (true, false) => "variable",
            (false, false) => "-",
        };
        let roles: Vec<String> = meta
            .roles()
            .iter()
            .map(|role| {
                let presence = match role.presence() {
                    RolePresence::Required => "required",
                    RolePresence::Optional => "optional",
                    RolePresence::Repeatable => "repeatable",
                    RolePresence::RequiredRepeatable => "required repeatable",
                };
                format!("{} {presence} {}", role.name(), role.start_symbol())
            })
            .collect();
        let roles = if roles.is_empty() {
            "-".to_owned()
        } else {
            roles.join(", ")
        };
        assert_eq!(
            format!("{name} | {} | {reads} | {roles}", meta.since()),
            expected[position]
        );

        let (text, since) = (index[position][2], index[position][4]);
        assert_eq!(since, format!("`{}`", meta.since()), "{name}");
        assert_eq!(
            text.contains("the typed field `variable`"),
            meta.reads_variable(),
            "{name}"
        );
        assert_eq!(
            text.contains("`input`, required"),
            meta.reads_input(),
            "{name}"
        );
        for role in meta.roles() {
            assert!(text.contains(&format!("`{}`", role.name())), "{name}");
        }

        let summary = meta.summary();
        assert!(!summary.is_empty() && !summary.ends_with('.'), "{name}");
        assert!(!summary.contains(['\n', '\t']), "{name}");
        assert!(summaries.insert(summary), "{name}: {summary}");
        let needs_session = matches!(
            name,
            "session-set"
                | "session-get"
                | "session-vars"
                | "session-clear"
                | "assume"
                | "assumptions"
                | "series-coeff"
                | "fn"
                | "call"
        );
        assert_eq!(meta.requires_session(), needs_session, "{name}");
        assert_eq!(text.contains("`session only`"), needs_session, "{name}");
        let mutates = matches!(name, "session-set" | "session-clear" | "assume" | "fn");
        assert_eq!(text.contains("`mutating`"), mutates, "{name}");
        // `session-set` takes the roles of the operation that it runs beside
        // its own, so no other operation has a role of these names.
        for role in meta.roles() {
            assert!(
                needs_session || !matches!(role.name(), "name" | "operation"),
                "{name}"
            );
        }
    }
    for name in ["", "Eval", "eval ", " eval", "evaluate", "solve", "dif"] {
        assert!(operation(name).is_none(), "{name:?}");
    }
}

// Settings other than the default are unsupported. The settings of this
// release have no field, so their only value is the default, which the
// check accepts; the same check rejects a record with a setting other than
// its default and accepts that record at its default.
#[test]
fn a_settings_record_other_than_its_default_is_unsupported() {
    check_default(&super::Settings::new()).unwrap();
    check_default(&LaterSettings::default()).unwrap();
    let error = check_default(&LaterSettings { precision: 53 }).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::Unsupported));
    assert_eq!(error.span(), None);
    assert!(error.exceeded().is_none());
    assert!(error.frames().is_empty());
}

// A state is written as a state line with the name of the state, after the
// versions.
#[test]
fn a_state_is_written_as_a_state_line() {
    for (state, name) in [
        (MathState::NotConverged, "NotConverged"),
        (MathState::Unevaluated, "Unevaluated"),
        (MathState::NotApplicable, "NotApplicable"),
        (MathState::Undecided, "Undecided"),
        (MathState::IterationLimit, "IterationLimit"),
    ] {
        let (text, _) = line(&outcome(Ok(Settled::State(state))));
        assert_eq!(text, format!("state\t1\t2\t3\t{name}\n"));
    }
}

// A limit of a request parameter is written as `Parameter(name)`, with the
// name escaped, no scope, the allowed value and the amount.
#[test]
fn a_parameter_limit_is_written_with_its_escaped_name() {
    let c = context(Limits::new());
    let error = c.check_parameter("max_terms", 3, 4).unwrap_err();
    let (text, _) = line(&outcome(Err(error.clone())));
    assert_eq!(
        text,
        format!(
            "error\t1\t2\t3\tResourceLimit\t-\tParameter(max_terms)\t-\t3\tRequired(4)\t{}\n",
            error.message()
        )
    );
    let odd = c
        .check_parameter("a\tb\nc\\d\re\u{1}\u{7f}é", 0, 1)
        .unwrap_err();
    let (text, _) = line(&outcome(Err(odd.clone())));
    let fields: Vec<&str> = text.trim_end_matches('\n').split('\t').collect();
    assert_eq!(fields.len(), 11, "{text:?}");
    assert_eq!(fields[6], "Parameter(a\\tb\\nc\\\\d\\re\\x01\\x7fé)");
    assert_eq!(fields[10], reference_escape(odd.message()));
}

/// The escaping of the format, written here: a backslash, a tab, a line
/// feed and a carriage return by their letters, every other control
/// character as `\xhh`.
fn reference_escape(text: &str) -> String {
    let mut escaped = String::new();
    for character in text.chars() {
        match character {
            '\\' => escaped.push_str("\\\\"),
            '\t' => escaped.push_str("\\t"),
            '\n' => escaped.push_str("\\n"),
            '\r' => escaped.push_str("\\r"),
            '\u{0}'..='\u{1f}' | '\u{7f}' => {
                escaped.push_str(&format!("\\x{:02x}", u32::from(character)));
            }
            other => escaped.push(other),
        }
    }
    escaped
}

// A message is written with its backslashes, tabs, line feeds, carriage
// returns and other control characters escaped, so that the line keeps its
// fields; other text, UTF-8 included, is kept.
#[test]
fn messages_are_escaped() {
    let error = Error::new(
        FaultKind::Internal,
        Span::new(2, 5),
        "one\ttwo\nthree\\four\r\u{0}\u{1b}\u{7f} λ ok",
    );
    let (text, output) = line(&outcome(Err(error)));
    assert_eq!(
        text,
        "error\t1\t2\t3\tInternal\t2..5\t-\t-\t-\t-\tone\\ttwo\\nthree\\\\four\\r\\x00\\x1b\\x7f λ ok\n"
    );
    assert_eq!(output, text.len() as u64);
}

// Every kind of error has its name: the request failures by their own
// names, a fault by the name of its kind.
#[test]
fn every_kind_has_its_name() {
    for (fault, name) in [
        (FaultKind::Syntax, "Syntax"),
        (FaultKind::UnknownSymbol, "UnknownSymbol"),
        (FaultKind::DivisionByZero, "DivisionByZero"),
        (FaultKind::NonIntegerExponent, "NonIntegerExponent"),
        (FaultKind::NotPolynomial, "NotPolynomial"),
        (FaultKind::Unsupported, "Unsupported"),
        (FaultKind::Internal, "Internal"),
        (FaultKind::OutsideDomain, "OutsideDomain"),
        (FaultKind::VariableMismatch, "VariableMismatch"),
        (FaultKind::InvalidInterval, "InvalidInterval"),
        (
            FaultKind::ContradictoryAssumptions,
            "ContradictoryAssumptions",
        ),
        (FaultKind::InvalidBinding, "InvalidBinding"),
        (FaultKind::StaleEnvironment, "StaleEnvironment"),
        (FaultKind::DimensionMismatch, "DimensionMismatch"),
        (FaultKind::InvalidEncoding, "InvalidEncoding"),
        (FaultKind::VerificationFailure, "VerificationFailure"),
    ] {
        let (text, _) = line(&outcome(Err(Error::new(fault, None, "fault"))));
        assert_eq!(
            text,
            format!("error\t1\t2\t3\t{name}\t-\t-\t-\t-\t-\tfault\n")
        );
    }
    let c = &mut context(Limits::new());
    let flag = CancelFlag::new();
    let mut cancelled = Context::new(Limits::new(), flag.clone());
    flag.cancel();
    let mut expired = context(Limits::new()).with_timeout(0);
    for (error, name) in [
        (c.charge(u64::MAX).unwrap_err(), "ResourceLimit"),
        (cancelled.charge(1).unwrap_err(), "Cancelled"),
        (expired.charge(1).unwrap_err(), "DeadlineExceeded"),
    ] {
        let (text, _) = line(&outcome(Err(error)));
        let fields: Vec<&str> = text.split('\t').collect();
        assert_eq!(fields[4], name, "{text:?}");
    }
}

// The identifier, the scope, the allowed value and the amount of a limit are
// written by their names: every field of `Limits`, every scope and every
// kind of amount, with the span of the error when it has one.
#[test]
fn every_limit_field_scope_and_amount_has_its_text() {
    for (field, name) in [
        (LimitField::Work, "max_work"),
        (LimitField::InputBytes, "max_input_bytes"),
        (LimitField::OutputBytes, "max_output_bytes"),
        (LimitField::Depth, "max_depth"),
        (LimitField::Nodes, "max_nodes"),
        (LimitField::StorageBytes, "max_storage_bytes"),
        (LimitField::IntegerBits, "max_integer_bits"),
        (LimitField::Exponent, "max_exponent"),
        (LimitField::Frames, "max_frames"),
    ] {
        let exceeded = LimitExceeded::new(LimitId::Field(field), None, 7, LimitAmount::Used(8));
        let error = Error::resource_limit(exceeded, Span::new(0, 3));
        let (text, _) = line(&outcome(Err(error)));
        let fields: Vec<&str> = text.split('\t').collect();
        let id = format!("Field({name})");
        assert_eq!(
            fields[4..10],
            ["ResourceLimit", "0..3", id.as_str(), "-", "7", "Used(8)"],
            "{text:?}"
        );
    }
    for (scope, amount, scope_text, amount_text) in [
        (
            LimitScope::Value,
            LimitAmount::Required(9),
            "Value",
            "Required(9)",
        ),
        (
            LimitScope::Frame,
            LimitAmount::Bound(u64::MAX),
            "Frame",
            "Bound(18446744073709551615)",
        ),
        (
            LimitScope::Temporary,
            LimitAmount::Used(0),
            "Temporary",
            "Used(0)",
        ),
    ] {
        let id = LimitId::Field(LimitField::StorageBytes);
        let exceeded = LimitExceeded::new(id, Some(scope), u64::MAX, amount);
        let error = Error::resource_limit(exceeded, None);
        let (text, _) = line(&outcome(Err(error)));
        let fields: Vec<&str> = text.split('\t').collect();
        assert_eq!(
            fields[5..10],
            [
                "-",
                "Field(max_storage_bytes)",
                scope_text,
                "18446744073709551615",
                amount_text
            ],
            "{text:?}"
        );
    }
}

// ---------------------------------------------------------------------------
// The operand table, under signatures that only these tests build

/// The operation of the signatures of these tests, which the dispatch table
/// does not hold.
const PROBE: &str = "probe";

/// A signature with one required role of the table.
const ONE_REQUIRED: Signature = Signature {
    roles: &[RoleMeta::new("left", RolePresence::Required, "input")],
};

/// A signature with a required, a repeatable, an optional and a second
/// required role, in this order.
const MIXED: Signature = Signature {
    roles: &[
        RoleMeta::new("left", RolePresence::Required, "input"),
        RoleMeta::new("items", RolePresence::Repeatable, "input"),
        RoleMeta::new("order", RolePresence::Optional, "input"),
        RoleMeta::new("right", RolePresence::Required, "input"),
    ],
};

/// Steps 3, 4, 6 and 7 of the order of a request of `PROBE` with
/// `signature`: the steps of the operand table of an operation that does
/// not read the variable, as the dispatch table runs them.
fn probe(signature: &Signature, request: &Request, context: &mut Context) -> Result<Operands> {
    let table = operands::check_table(PROBE, signature, &request.operands, context)?;
    match operands::read(PROBE, &table, request, context) {
        Ok(operands) => Ok(operands),
        Err(operands::Stop::Error(error)) => Err(error),
        Err(operands::Stop::State(state)) => panic!("{state:?}"),
    }
}

/// The cause frames of `error`, each as its name and operand index.
fn frames(error: &Error) -> Vec<(&str, u64)> {
    error
        .frames()
        .iter()
        .map(|frame| (frame.name(), frame.operand_index()))
        .collect()
}

/// The display texts of `terms`, under the default limits.
fn texts(terms: &[Term]) -> Vec<String> {
    let c = &mut context(Limits::new());
    terms.iter().map(|term| term.display(c).unwrap()).collect()
}

/// A context whose flag is cancelled.
fn cancelled() -> Context {
    let flag = CancelFlag::new();
    flag.cancel();
    Context::new(Limits::new(), flag)
}

/// The fields of a line, without its line feed.
fn fields_of(text: &str) -> Vec<&str> {
    text.strip_suffix('\n')
        .expect("a line ends with a line feed")
        .split('\t')
        .collect()
}

// A required role that the table does not hold is a missing operand: step 4
// charges one unit for the role, then fails with `Syntax`, without a span,
// without a frame and so without a location, and its message names the
// role of the signature, a name of the library. Under a cancelled flag the
// charge fails first, with `Cancelled`. A synthetic probe signature stands
// in here to exercise the shared required-role path.
#[test]
fn a_missing_required_role_is_a_syntax_error_without_a_location() {
    let request = Request::new(PROBE, "", "1");
    let c = &mut context(Limits::new());
    let error = probe(&ONE_REQUIRED, &request, c).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::Syntax));
    assert_eq!(error.span(), None);
    assert!(error.frames().is_empty());
    assert_eq!(c.work_used(), 1, "one unit for the required role");
    assert!(error.message().ends_with(" left"), "{}", error.message());
    let (text, _) = line(&outcome(Err(error)));
    let found = fields_of(&text);
    assert_eq!(found.len(), 11, "{text:?}");
    assert_eq!(
        found[..10],
        ["error", "1", "2", "3", "Syntax", "-", "-", "-", "-", "-"]
    );
    let c = &mut cancelled();
    let error = probe(&ONE_REQUIRED, &request, c).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::Cancelled);
    assert_eq!(c.work_used(), 0);
}

// A second entry of a role that is not repeatable fails at its own index:
// step 3 charges one unit for the entry, then fails with `Syntax`, without a
// span, with the frame of the entry, so its line is an `error-at` line whose
// location is the index of the second entry. An optional role cannot repeat
// either, and a repeatable role can.
#[test]
fn a_role_that_cannot_repeat_is_a_syntax_error_at_its_second_index() {
    let request = Request::new(PROBE, "", "1")
        .with_operand("left", "2")
        .with_operand("left", "3");
    let c = &mut context(Limits::new());
    let error = probe(&ONE_REQUIRED, &request, c).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::Syntax));
    assert_eq!(error.span(), None);
    assert_eq!(frames(&error), [(PROBE, 2)]);
    assert_eq!(c.work_used(), 2, "one unit for each entry up to the second");
    let (text, _) = line(&outcome(Err(error)));
    let found = fields_of(&text);
    assert_eq!(found.len(), 12, "{text:?}");
    assert_eq!(
        (found[0], found[4], found[5], found[11]),
        ("error-at", "Syntax", "-", "2")
    );
    let request = Request::new(PROBE, "", "1")
        .with_operand("order", "1")
        .with_operand("left", "2")
        .with_operand("order", "3");
    let error = probe(&MIXED, &request, &mut context(Limits::new())).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::Syntax));
    assert_eq!(frames(&error), [(PROBE, 3)]);
    let request = Request::new(PROBE, "", "1")
        .with_operand("items", "1")
        .with_operand("left", "2")
        .with_operand("items", "3")
        .with_operand("right", "4")
        .with_operand("items", "5");
    let read = probe(&MIXED, &request, &mut context(Limits::new())).unwrap();
    assert_eq!(texts(&read.roles[1]), ["1", "3", "5"]);
}

// With a nonempty table, the entry checks the byte sum of every text
// operand, the input and each entry, against `max_input_bytes`: the sum at
// the limit passes, and one byte more fails with `ResourceLimit` naming
// `max_input_bytes`, `Required` of the sum, without a span and without a
// frame. The check is not a charge point: it charges and polls nothing, so
// a cancelled flag does not change it. With an empty table the parser
// checks the input alone before it reads it, as in release 0.1, with the
// span of the whole input.
#[test]
fn the_byte_sum_of_the_operands_is_checked_against_max_input_bytes() {
    let request = Request::new(PROBE, "", "1")
        .with_operand("left", "22")
        .with_operand("right", "333");
    let c = &mut context(Limits::new().with_max_input_bytes(6));
    probe(&MIXED, &request, c).unwrap();
    let c = &mut context(Limits::new().with_max_input_bytes(5));
    let error = probe(&MIXED, &request, c).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::ResourceLimit);
    assert_eq!(error.span(), None);
    assert!(error.frames().is_empty());
    let exceeded = error.exceeded().unwrap();
    assert_eq!(exceeded.id(), &LimitId::Field(LimitField::InputBytes));
    assert_eq!(exceeded.scope(), None);
    assert_eq!(exceeded.allowed(), 5);
    assert_eq!(exceeded.amount(), LimitAmount::Required(6));
    for (limit, passes) in [(6, true), (5, false)] {
        let flag = CancelFlag::new();
        flag.cancel();
        let c = Context::new(Limits::new().with_max_input_bytes(limit), flag).with_timeout(0);
        match operands::check_input_bytes(&request, &c) {
            Ok(()) => assert!(passes),
            Err(error) => {
                assert!(!passes);
                assert_eq!(error.kind(), ErrorKind::ResourceLimit, "not a charge point");
            }
        }
        assert_eq!((c.work_used(), c.output_used()), (0, 0));
    }
    let request = Request::new("eval", "x", "1234567");
    let limited = context(Limits::new().with_max_input_bytes(6));
    operands::check_input_bytes(&request, &limited).unwrap();
    let mut limited = limited;
    let outcome = execute(&request, &mut limited);
    let error = outcome.result().as_ref().unwrap_err();
    assert_eq!(error.kind(), ErrorKind::ResourceLimit);
    assert_eq!(error.span(), Span::new(0, 7));
    let exceeded = error.exceeded().unwrap();
    assert_eq!(exceeded.id(), &LimitId::Field(LimitField::InputBytes));
    assert_eq!(exceeded.amount(), LimitAmount::Required(7));
    assert_eq!(frames(error), [("eval", 0)]);
}

// The byte sum is added with checked addition: a sum that does not fit in a
// `u64` is reported as `Bound(u64::MAX)` and fails under every value of
// `max_input_bytes`, `u64::MAX` included, while a sum of exactly `u64::MAX`
// passes under that limit.
#[test]
fn an_overflowing_byte_sum_is_reported_as_the_u64_bound() {
    for limit in [0, 1, 1 << 40, u64::MAX] {
        let c = &context(Limits::new().with_max_input_bytes(limit));
        for lengths in [
            &[u64::MAX, 1][..],
            &[1, u64::MAX - 1, 1],
            &[u64::MAX, u64::MAX],
        ] {
            let error = operands::check_byte_sum(lengths, c).unwrap_err();
            assert_eq!(error.kind(), ErrorKind::ResourceLimit);
            assert_eq!(error.span(), None);
            let exceeded = error.exceeded().unwrap();
            assert_eq!(exceeded.id(), &LimitId::Field(LimitField::InputBytes));
            assert_eq!(exceeded.allowed(), limit);
            assert_eq!(exceeded.amount(), LimitAmount::Bound(u64::MAX));
        }
    }
    let c = &context(Limits::new().with_max_input_bytes(u64::MAX));
    operands::check_byte_sum(&[u64::MAX - 1, 1], c).unwrap();
    operands::check_byte_sum(&[], c).unwrap();
}

// The operands are read in the order of the signature: the input first,
// then each role, the entries of a repeatable role in the order of the
// table, and an optional role that the table does not hold gives no term,
// so that its operation applies its default. An error of an operand has the
// frame of its index and its span into the text of that operand, and the
// first error in the order of the signature is the one reported, not the
// first of the table. The steps come in their order: the entries, the
// required roles, the byte sum, then the reading.
#[test]
fn operands_are_read_in_the_order_of_the_signature() {
    let request = Request::new(PROBE, "", "0")
        .with_operand("items", "2")
        .with_operand("right", "4")
        .with_operand("items", "3")
        .with_operand("left", "1");
    let c = &mut context(Limits::new());
    let read = probe(&MIXED, &request, c).unwrap();
    assert_eq!(texts(&[read.input]), ["0"]);
    let roles: Vec<Vec<String>> = read.roles.iter().map(|terms| texts(terms)).collect();
    assert_eq!(roles, [vec!["1"], vec!["2", "3"], vec![], vec!["4"]]);
    let request = request.with_operand("order", "5");
    let read = probe(&MIXED, &request, &mut context(Limits::new())).unwrap();
    assert_eq!(texts(&read.roles[2]), ["5"]);

    let span_of = |text: &str| {
        crate::parse(text, &mut context(Limits::new()))
            .unwrap_err()
            .span()
    };
    let request = Request::new(PROBE, "", "0")
        .with_operand("items", "2 +")
        .with_operand("right", "4")
        .with_operand("left", "(1");
    let error = probe(&MIXED, &request, &mut context(Limits::new())).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::Syntax));
    assert_eq!(frames(&error), [(PROBE, 3)], "left comes before items");
    assert_eq!(error.span(), span_of("(1"));
    let request = Request::new(PROBE, "", "0")
        .with_operand("items", "2 +")
        .with_operand("right", "4")
        .with_operand("left", "1");
    let error = probe(&MIXED, &request, &mut context(Limits::new())).unwrap_err();
    assert_eq!(frames(&error), [(PROBE, 1)]);
    assert_eq!(error.span(), span_of("2 +"));
    let request = Request::new(PROBE, "", "1/0")
        .with_operand("left", "(1")
        .with_operand("right", "4");
    let error = probe(&MIXED, &request, &mut context(Limits::new())).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::DivisionByZero));
    assert_eq!(frames(&error), [(PROBE, 0)], "the input comes first");

    // An unknown role comes before a missing role, which comes before the
    // byte sum, which comes before the reading.
    let request = Request::new(PROBE, "", "(").with_operand("other", "1");
    let error = probe(&MIXED, &request, &mut context(Limits::new())).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::Unsupported));
    assert_eq!(frames(&error), [(PROBE, 1)]);
    let request = Request::new(PROBE, "", "(").with_operand("left", "1");
    let limits = Limits::new().with_max_input_bytes(1);
    let error = probe(&MIXED, &request, &mut context(limits)).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::Syntax));
    assert!(error.frames().is_empty(), "the missing role `right`");
    let request = request.with_operand("right", "1");
    let error = probe(&MIXED, &request, &mut context(limits)).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::ResourceLimit);
    // One unit for each entry and for each required role, then the parser.
    let request = Request::new(PROBE, "", "")
        .with_operand("left", "")
        .with_operand("right", "");
    let c = &mut context(Limits::new());
    let error = probe(&MIXED, &request, c).unwrap_err();
    assert_eq!(frames(&error), [(PROBE, 0)]);
    let parsed = &mut context(Limits::new());
    crate::parse("", parsed).unwrap_err();
    assert_eq!(c.work_used(), 2 + 2 + parsed.work_used());
}

// Errors outside the operands have no cause frame: settings other than the
// default, an unknown operation, a missing role and the byte sum, and a
// request failure at the charge of a required role, whose line is then an
// `error` line, also as the fallback line under a fresh context.
#[test]
fn errors_outside_the_operands_have_no_frame() {
    let settings = check_default(&LaterSettings { precision: 53 }).unwrap_err();
    let operation = lookup("solve").unwrap_err();
    let missing = probe(
        &ONE_REQUIRED,
        &Request::new(PROBE, "", "1"),
        &mut context(Limits::new()),
    )
    .unwrap_err();
    let request = Request::new(PROBE, "", "1").with_operand("left", "2");
    let limits = Limits::new().with_max_input_bytes(1);
    let bytes = probe(&ONE_REQUIRED, &request, &mut context(limits)).unwrap_err();
    for error in [&settings, &operation, &missing, &bytes] {
        assert!(error.frames().is_empty(), "{error}");
    }
    let c = &mut cancelled();
    let error = probe(&ONE_REQUIRED, &Request::new(PROBE, "", "1"), c).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::Cancelled);
    assert!(error.frames().is_empty());
    let failed = outcome(Err(error));
    assert_eq!(
        serialize(&failed, c).unwrap_err().kind(),
        ErrorKind::Cancelled
    );
    let fresh = &mut Context::new(Limits::new(), CancelFlag::new());
    let text = String::from_utf8(serialize(&failed, fresh).unwrap()).unwrap();
    assert_eq!(fields_of(&text)[..5], ["error", "1", "2", "3", "Cancelled"]);
}

// ---------------------------------------------------------------------------
// The lines of answers and of errors with cause frames

/// An outcome with the versions 0 and the result `result`.
fn plain(result: Result<Settled<Answer>>) -> Outcome {
    Outcome {
        input_version: 0,
        context_version: 0,
        settings_version: 0,
        committed_context_version: None,
        result,
    }
}

/// `error` with the frames `frames`, outer first.
fn framed(error: Error, frames: &[(&'static str, u64)]) -> Error {
    let mut error = error;
    for (name, index) in frames.iter().rev() {
        error = error.with_outer_frame(CauseFrame::new(name, *index));
    }
    error
}

// An answer line has eight fields for every non-term value kind other than
// `real-ball` and `complex-ball` (which always append a display-only 9th
// field; see `docs/semantics.md#output-lines`): `answer`, the three
// versions, the kind, the text, the condition and the assumptions, `-` for a
// part that the value does not have. Each field with its tab is charged and
// written, so the output charged is the length of the line, and the three
// texts are UTF-8 without control characters (printable ASCII for kinds
// whose display writes no string). This test constructs a representative
// eight-field answer line directly from its parts to cover condition and
// assumptions fields.
#[test]
fn an_answer_line_has_its_eight_fields() {
    let versions = outcome(Ok(Settled::State(MathState::Undecided)));
    for (condition, assumptions, expected) in [
        (
            Some(&b"x != 0"[..]),
            None,
            "answer\t1\t2\t3\tfunction-value\tlog(x)\tx != 0\t-\n",
        ),
        (
            Some(b"x != 0"),
            Some(&b"x: positive"[..]),
            "answer\t1\t2\t3\tfunction-value\tlog(x)\tx != 0\tx: positive\n",
        ),
        (
            None,
            None,
            "answer\t1\t2\t3\tfunction-value\tlog(x)\t-\t-\n",
        ),
    ] {
        let probe = CountingProbe::never();
        let c = &mut observed(Limits::new(), &probe);
        let bytes = answer_line(
            &versions,
            b"function-value",
            b"log(x)",
            condition,
            assumptions,
            c,
        )
        .unwrap();
        let text = String::from_utf8(bytes).unwrap();
        assert_eq!(text, expected);
        assert_eq!(c.output_used(), text.len() as u64);
        assert_eq!(probe.polls(), 9, "one charge per field and the line feed");
        let found = fields_of(&text);
        assert_eq!(found.len(), 8);
        for field in &found[5..8] {
            assert!(
                field.bytes().all(|byte| (0x20..0x7f).contains(&byte)),
                "{field:?}"
            );
        }
    }
}

// An `error-at` line has twelve fields: its fields 2 to 11 are byte for
// byte those of the `error` line of the same error without frames, and the
// twelfth is the location. An error whose only frame is the entry frame of
// the input, the operand 0, is written as an `error` line.
#[test]
fn an_error_at_line_has_its_twelve_fields() {
    let c = &mut context(Limits::new().with_max_work(3));
    let limit = c.charge(4).unwrap_err().with_default_span(Span::new(1, 2));
    for error in [
        Error::new(
            FaultKind::Syntax,
            Span::new(0, 3),
            "an operand that ends early",
        ),
        Error::new(FaultKind::Unsupported, None, "unknown role"),
        limit,
    ] {
        let (plain_line, _) = line(&outcome(Err(error.clone())));
        let (at_input, _) = line(&outcome(Err(framed(error.clone(), &[("eval", 0)]))));
        assert_eq!(at_input, plain_line, "the entry frame of the input");
        for (frames, location) in [
            (&[("eval", 1)][..], "1"),
            (&[("eval", 2)], "2"),
            (&[("rel-and", 0), ("ineq", 0)], "0>ineq#0"),
            (
                &[("eval", 18_446_744_073_709_551_615)],
                "18446744073709551615",
            ),
        ] {
            let (text, output) = line(&outcome(Err(framed(error.clone(), frames))));
            let found = fields_of(&text);
            let plain_fields = fields_of(&plain_line);
            assert_eq!(found.len(), 12, "{text:?}");
            assert_eq!(found[0], "error-at");
            assert_eq!(found[1..11], plain_fields[1..11], "{text:?}");
            assert_eq!(found[11], location);
            assert_eq!(output, text.len() as u64);
        }
    }
}

// The output lines of the examples in `docs/semantics.md` that no request
// of this release writes: the state line, the two answer lines and the
// three `error-at` lines, each built here from its parts, with every field
// but the message, which the examples leave out.
#[test]
fn the_examples_of_answers_and_locations_hold() {
    let examples: Vec<&str> = SEMANTICS
        .lines()
        .filter(|line| {
            ["value⇥", "state⇥", "error⇥", "error-at⇥", "answer⇥"]
                .iter()
                .any(|kind| line.starts_with(kind))
        })
        .collect();
    let example = |prefix: &str| -> String {
        let found: Vec<&&str> = examples
            .iter()
            .filter(|line| line.starts_with(prefix))
            .collect();
        assert_eq!(found.len(), 1, "{prefix:?} in {examples:?}");
        found[0].replace('⇥', "\t")
    };
    let state = String::from_utf8(
        serialize(
            &plain(Ok(Settled::State(MathState::IterationLimit))),
            &mut context(Limits::new()),
        )
        .unwrap(),
    )
    .unwrap();
    assert_eq!(state, format!("{}\n", example("state⇥")));
    for (assumptions, prefix) in [
        (None, "answer⇥0⇥0⇥0⇥function-value⇥log(x)⇥x != 0⇥-"),
        (
            Some(&b"x: positive"[..]),
            "answer⇥0⇥0⇥0⇥function-value⇥log(x)⇥x != 0⇥x: positive",
        ),
    ] {
        let line = answer_line(
            &plain(Ok(Settled::State(MathState::Undecided))),
            b"function-value",
            b"log(x)",
            Some(b"x != 0"),
            assumptions,
            &mut context(Limits::new()),
        )
        .unwrap();
        assert_eq!(
            String::from_utf8(line).unwrap(),
            format!("{}\n", example(prefix))
        );
    }
    for (error, frames, prefix) in [
        (
            Error::new(
                FaultKind::Syntax,
                Span::new(0, 3),
                "an operand that ends early",
            ),
            &[("eval", 1)][..],
            "error-at⇥0⇥0⇥0⇥Syntax⇥0..3⇥",
        ),
        (
            Error::new(FaultKind::Unsupported, None, "unknown role"),
            &[("eval", 2)],
            "error-at⇥0⇥0⇥0⇥Unsupported⇥-⇥-⇥-⇥-⇥-⇥<message>⇥2",
        ),
        (
            Error::new(
                FaultKind::OutsideDomain,
                Span::new(3, 5),
                "outside the domain",
            ),
            &[("rel-and", 0), ("ineq", 0)],
            "error-at⇥0⇥0⇥0⇥OutsideDomain⇥3..5⇥",
        ),
    ] {
        let line = serialize(
            &plain(Err(framed(error, frames))),
            &mut context(Limits::new()),
        )
        .unwrap();
        let text = String::from_utf8(line).unwrap();
        let found = fields_of(&text);
        let expected = example(prefix);
        let expected: Vec<&str> = expected.split('\t').collect();
        assert_eq!(found.len(), 12);
        assert_eq!(found[..10], expected[..10], "{text:?}");
        assert_eq!(found[11], expected[11], "{text:?}");
    }
}

// ---------------------------------------------------------------------------
// Cancellation at every charge point

/// A probe that counts its polls and reports cancellation from the poll
/// after the first `cancel_after` polls on.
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
        self.polls.load(Ordering::SeqCst)
    }
}

impl CancelProbe for CountingProbe {
    fn is_cancelled(&mut self) -> bool {
        let poll = self.polls.fetch_add(1, Ordering::SeqCst) + 1;
        poll > self.cancel_after
    }

    fn fork(&self) -> Box<dyn CancelProbe> {
        Box::new(self.clone())
    }
}

/// A clock that stays at 0.
#[derive(Clone, Copy)]
struct StoppedClock;

impl Clock for StoppedClock {
    fn now(&mut self) -> u64 {
        0
    }

    fn fork(&self) -> Box<dyn Clock> {
        Box::new(*self)
    }
}

/// A context under `limits` on a stopped clock, with a deadline that never
/// passes, polling `probe`.
fn observed(limits: Limits, probe: &CountingProbe) -> Context {
    Context::with_observers(limits, Box::new(StoppedClock), Box::new(probe.clone()))
        .with_deadline(u64::MAX)
}

/// A writer of a line under a context.
type Writer<'a> = &'a dyn Fn(&mut Context) -> Result<Vec<u8>>;

/// The charge points of `write`: the polls of its probe when it writes its
/// line, with that line.
fn charge_points(write: Writer<'_>) -> (u64, Vec<u8>) {
    let probe = CountingProbe::never();
    let line = write(&mut observed(Limits::new(), &probe)).unwrap();
    (probe.polls(), line)
}

/// Asserts that a cancellation at each charge point of `write`, from the
/// first to the last, fails with `Cancelled` at that point and returns no
/// bytes, leaving the retained storage of the context as it was, and that a
/// cancellation after the last leaves the whole line. Returns the number of
/// charge points.
fn assert_whole_line_or_nothing(write: Writer<'_>) -> u64 {
    let (points, whole) = charge_points(write);
    for k in 0..points {
        let probe = CountingProbe::after(k);
        let c = &mut observed(Limits::new(), &probe);
        let before = c.retained();
        let error = write(c).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::Cancelled, "charge point {}", k + 1);
        assert_eq!(probe.polls(), k + 1, "observed at its charge point");
        assert!(c.output_used() < whole.len() as u64);
        assert_eq!(c.retained(), before);
    }
    let probe = CountingProbe::after(points);
    assert_eq!(write(&mut observed(Limits::new(), &probe)).unwrap(), whole);
    points
}

// With an injected probe on a stopped clock, a cancellation injected at each
// charge point of a value, state, error, `error-at` and answer line, from
// the first to the last, gives `Cancelled` and no bytes, and after the last
// the whole line. Each field with its tab is one charge point and the line
// feed the last; the display of a value adds its own.
#[test]
fn a_cancellation_at_any_charge_point_writes_a_whole_line_or_nothing() {
    let value = execute(
        &Request::new("diff", "x", "(x+1)^3 - x"),
        &mut context(Limits::new()),
    );
    let state = outcome(Ok(Settled::State(MathState::NotConverged)));
    let fault = Error::new(
        FaultKind::DivisionByZero,
        Span::new(3, 6),
        "division by zero",
    );
    let error = outcome(Err(fault.clone()));
    let located = outcome(Err(framed(fault, &[("eval", 1)])));
    let answer = |c: &mut Context| {
        answer_line(
            &state,
            b"function-value",
            b"log(x)",
            Some(b"x != 0"),
            None,
            c,
        )
    };
    let points = assert_whole_line_or_nothing(&|c| serialize(&value, c));
    assert!(
        points > 7,
        "a poll at every field and in the display: {points}"
    );
    for (write, expected) in [
        (&(|c: &mut Context| serialize(&state, c)) as Writer<'_>, 6),
        (&|c: &mut Context| serialize(&error, c), 12),
        (&|c: &mut Context| serialize(&located, c), 13),
        (&answer, 9),
    ] {
        assert_eq!(assert_whole_line_or_nothing(write), expected);
    }
}

// No stateless request returns a scope, so its lines are written from outcomes.
// The text has no braces, `-` stands for a scope without facts, and the
// condition and the assumptions of the line stay `-`.
#[test]
fn the_lines_of_an_assumption_scope_hold_its_facts_or_a_hyphen() {
    let c = &mut context(Limits::new());
    let facts = crate::syntax::parse_scope("y: !real, x: positive & !integer", c).unwrap();
    for (scope, text) in [
        (facts, "x: positive, x: !integer, y: !real"),
        (Assumptions::new(), "-"),
    ] {
        let mut answered = outcome(Ok(Settled::Value(Answer::AssumptionScope(scope))));
        let fields = format!("assumption-scope\t{text}\t-\t-\n");
        assert_eq!(line(&answered).0, format!("answer\t1\t2\t3\t{fields}"));
        answered.committed_context_version = Some(3);
        let (committed, length) = line(&answered);
        assert_eq!(committed, format!("committed\t1\t2\t3\t3\t{fields}"));

        assert_whole_line_or_nothing(&|c| serialize(&answered, c));
        let short = &mut context(Limits::new().with_max_output_bytes(length - 1));
        let error = serialize(&answered, short).unwrap_err();
        assert_eq!(
            error.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::OutputBytes)
        );
    }
}

// ---------------------------------------------------------------------------
// The representative lines of the serialization

/// Asserts the two sides of the line of `write` and its cancellation: under
/// `max_output_bytes` and `max_work` at exactly what it needs, the line is
/// written; one less fails with `ResourceLimit` naming that field and gives
/// no bytes; and a cancellation at each of its charge points gives
/// `Cancelled`; each leaves the retained storage of the context as it was.
/// Returns the charge points, the work and the length of the line.
fn assert_representative(write: Writer<'_>) -> (u64, u64, u64) {
    let c = &mut context(Limits::new());
    let line = write(c).unwrap();
    let (work, length) = (c.work_used(), line.len() as u64);
    assert_eq!(c.output_used(), length);
    for (limits, field) in [
        (
            Limits::new().with_max_output_bytes(length),
            LimitField::OutputBytes,
        ),
        (Limits::new().with_max_work(work), LimitField::Work),
    ] {
        let c = &mut context(limits);
        assert_eq!(write(c).unwrap(), line);
        let less = match field {
            LimitField::OutputBytes => Limits::new().with_max_output_bytes(length - 1),
            _ => Limits::new().with_max_work(work - 1),
        };
        let c = &mut context(less);
        let before = c.retained();
        let error = write(c).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::ResourceLimit);
        assert_eq!(error.exceeded().unwrap().id(), &LimitId::Field(field));
        assert_eq!(c.retained(), before);
    }
    (assert_whole_line_or_nothing(write), work, length)
}

// The representative lines that no request of this release writes, at
// their limits and under cancellation: an `error-at` line with a nested
// frame, an answer line, a state line and the longest `error-at` line of
// the fallback step. Each needs one work unit per byte, and its charge
// points are its fields and its line feed.
#[test]
fn representative_lines_pass_at_their_exact_limits_and_fail_one_below() {
    let nested = plain(Err(framed(
        Error::new(
            FaultKind::OutsideDomain,
            Span::new(3, 5),
            "outside the domain",
        ),
        &[("rel-and", 0), ("ineq", 0)],
    )));
    let state = plain(Ok(Settled::State(MathState::IterationLimit)));
    let longest = longest_fallback_lines().swap_remove(0);
    let (points, work, length) = assert_representative(&|c| serialize(&nested, c));
    assert_eq!((points, work), (13, length));
    assert!(
        String::from_utf8(serialize(&nested, &mut context(Limits::new())).unwrap())
            .unwrap()
            .ends_with("\t0>ineq#0\n")
    );
    let (points, work, length) = assert_representative(&|c| {
        answer_line(
            &state,
            b"function-value",
            b"log(x)",
            Some(b"x != 0"),
            None,
            c,
        )
    });
    assert_eq!((points, work), (9, length));
    let (points, work, length) = assert_representative(&|c| serialize(&state, c));
    assert_eq!((points, work), (6, length));
    let (points, work, length) = assert_representative(&|c| serialize(&longest, c));
    assert_eq!((points, work), (13, length));
}

// Every representative line that no request writes, cancelled at each of
// its charge points, leaves no half line and the retained storage as it
// was; the same holds of the requests in `tests/command.rs`.
#[test]
fn representative_lines_cancelled_at_every_charge_point_leave_nothing() {
    let nested = plain(Err(framed(
        Error::new(
            FaultKind::OutsideDomain,
            Span::new(3, 5),
            "outside the domain",
        ),
        &[("rel-and", 0), ("ineq", 0)],
    )));
    let state = plain(Ok(Settled::State(MathState::IterationLimit)));
    let longest = longest_fallback_lines().swap_remove(0);
    let answer = |c: &mut Context| {
        answer_line(
            &state,
            b"function-value",
            b"log(x)",
            Some(b"x != 0"),
            None,
            c,
        )
    };
    for (write, points) in [
        (&(|c: &mut Context| serialize(&nested, c)) as Writer<'_>, 13),
        (&answer, 9),
        (&|c: &mut Context| serialize(&state, c), 6),
        (&|c: &mut Context| serialize(&longest, c), 13),
    ] {
        assert_eq!(assert_whole_line_or_nothing(write), points);
    }
}

// ---------------------------------------------------------------------------
// Nested categories and the bound of the fallback line

// Each nested category writes its frame in the location: an error with the
// entry frame of its operation and one nested frame, built here so that the
// writing of a location is checked apart from what a request does in each
// category, which `tests/command.rs` tests, lists its frames outer first,
// writes the index of the entry frame, then `>`, the name of the nested
// frame, `#` and its index, and keeps its span, which counts bytes of the
// operand that the innermost frame names. A nested frame takes the name of an
// operation, as `ineq`, or of a category, and no category name is the name of
// an operation of the table.
#[test]
fn every_nested_category_writes_its_frame_in_the_location() {
    assert_eq!(
        CATEGORY_NAMES,
        ["algebraic-evaluation", "complex-embedding", "membership"]
    );
    for name in CATEGORY_NAMES.iter().chain(&["ineq"]) {
        let mut bytes = name.bytes();
        assert!(
            bytes.next().is_some_and(|first| first.is_ascii_lowercase()),
            "{name}"
        );
        assert!(
            bytes.all(|byte| byte.is_ascii_lowercase() || byte.is_ascii_digit() || byte == b'-'),
            "{name}"
        );
    }
    for name in CATEGORY_NAMES {
        assert!(
            OPERATIONS.iter().all(|(operation, _)| *operation != name),
            "{name}"
        );
    }
    assert!(
        OPERATIONS.iter().any(|(operation, _)| *operation == "ineq"),
        "ineq is registered in OPERATIONS"
    );
    assert!(!CATEGORY_NAMES.contains(&"ineq"), "ineq is an operation");
    for (entry, nested, location) in [
        (("rel-and", 0), ("ineq", 0), "0>ineq#0"),
        (
            ("alg-at", 1),
            (CATEGORY_NAMES[0], 2),
            "1>algebraic-evaluation#2",
        ),
        (
            ("field-value", 0),
            (CATEGORY_NAMES[1], 1),
            "0>complex-embedding#1",
        ),
        (("contains", 2), (CATEGORY_NAMES[2], 0), "2>membership#0"),
    ] {
        let error = framed(
            Error::new(
                FaultKind::OutsideDomain,
                Span::new(3, 5),
                "outside the domain",
            ),
            &[entry, nested],
        );
        assert_eq!(frames(&error), [entry, nested]);
        assert_eq!(error.span(), Span::new(3, 5));
        assert!(error.frames().len() - 1 <= NESTED_FRAMES);
        let (text, _) = line(&outcome(Err(error)));
        let found = fields_of(&text);
        assert_eq!(
            (found[0], found[5], found[11]),
            ("error-at", "3..5", location)
        );
    }
}

/// The current values of the bound of the fallback line: the longest kind
/// name $K$, the longest limit $Q$, the longest escaped message $M$, the
/// nested frames $d$ and the longest frame name $N$, as the contract of the
/// command entry states them, and the bound
/// $B = 181 + K + Q + M + 20 + d \cdot (N + 22)$.
const K: u64 = 24;
const Q: u64 = 24;
const M: u64 = 1_180;
const N: u64 = 20;
const B: u64 = 181 + K + Q + M + 20 + (NESTED_FRAMES as u64) * (N + 22);

/// The longest `error-at` lines that the fallback step can write: every
/// version, the span and the indices at `u64::MAX`, with one nested frame
/// of the longest frame name; the first a `ResourceLimit` with its longest
/// limit, scope, allowed value and amount, the second a fault with the
/// longest message of the library, that of an unknown operation.
fn longest_fallback_lines() -> Vec<Outcome> {
    let frames = [("expand", u64::MAX), (CATEGORY_NAMES[0], u64::MAX)];
    let exceeded = LimitExceeded::new(
        LimitId::Field(LimitField::StorageBytes),
        Some(LimitScope::Temporary),
        u64::MAX,
        LimitAmount::Required(u64::MAX),
    );
    let limit = Error::resource_limit(exceeded, Span::new(usize::MAX, usize::MAX));
    let unknown = execute(
        &Request::new("solve", "x", "x"),
        &mut context(Limits::new()),
    )
    .into_result()
    .unwrap_err()
    .with_default_span(Span::new(usize::MAX, usize::MAX));
    assert_eq!(unknown.message().len() as u64, M, "the longest message");
    [limit, unknown]
        .into_iter()
        .map(|error| Outcome {
            input_version: u64::MAX,
            context_version: u64::MAX,
            settings_version: u64::MAX,
            committed_context_version: None,
            result: Err(framed(error, &frames)),
        })
        .collect()
}

/// The source of the lines, whose functions `kind_name` and `fault_name`
/// write the name of every request failure and every fault kind.
const LINE: &str = include_str!("line.rs");

/// The byte strings that the arms of the function `function` of
/// `src/command/line.rs` return; its match has no wildcard arm.
fn arm_names(function: &str) -> Vec<&'static str> {
    let start = LINE
        .find(&format!("\nfn {function}("))
        .unwrap_or_else(|| panic!("no function {function}"));
    let body = &LINE[start..];
    let body = &body[..body.find("\n}\n").unwrap()];
    assert!(!body.contains("_ =>"), "{function} has a wildcard");
    let names = body
        .split("=> b\"")
        .skip(1)
        .map(|arm| arm.split_once('"').unwrap().0)
        .collect::<Vec<_>>();
    assert!(!names.is_empty(), "{function} has no names");
    names
}

/// A token of Rust source for the scan of the messages: an identifier or a
/// number, a punctuation character, or the value of a string literal, plain,
/// byte or raw. Comments, character literals and lifetimes are left out.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Token {
    Word(String),
    Punct(char),
    Text(String),
}

/// The value of the string literal that starts at `index` of `chars` and the
/// index after it, or `None` when no string literal starts there.
fn string_literal(chars: &[char], index: usize) -> Option<(String, usize)> {
    let mut at = index;
    if chars.get(at) == Some(&'b') {
        at += 1;
    }
    let raw = chars.get(at) == Some(&'r');
    let mut hashes = 0;
    if raw {
        at += 1;
        while chars.get(at) == Some(&'#') {
            hashes += 1;
            at += 1;
        }
    }
    if chars.get(at) != Some(&'"') {
        return None;
    }
    at += 1;
    let mut text = String::new();
    loop {
        let character = chars[at];
        if character == '"' && (0..hashes).all(|k| chars.get(at + 1 + k) == Some(&'#')) {
            return Some((text, at + 1 + hashes));
        }
        if raw || character != '\\' {
            text.push(character);
            at += 1;
            continue;
        }
        let escaped = chars[at + 1];
        at += 2;
        match escaped {
            'n' => text.push('\n'),
            't' => text.push('\t'),
            'r' => text.push('\r'),
            '0' => text.push('\0'),
            'x' => {
                let digits: String = chars[at..at + 2].iter().collect();
                text.push(char::from(u8::from_str_radix(&digits, 16).unwrap()));
                at += 2;
            }
            'u' => {
                let end = at + chars[at..].iter().position(|c| *c == '}').unwrap();
                let digits: String = chars[at + 1..end].iter().collect();
                text.push(char::from_u32(u32::from_str_radix(&digits, 16).unwrap()).unwrap());
                at = end + 1;
            }
            '\n' => {
                while chars[at].is_whitespace() {
                    at += 1;
                }
            }
            other => text.push(other),
        }
    }
}

/// The index after the character literal or the lifetime that starts with
/// the quote at `index` of `chars`.
fn quote_end(chars: &[char], index: usize) -> usize {
    if chars.get(index + 1) == Some(&'\\') {
        let mut at = index + 3;
        while chars[at] != '\'' {
            at += 1;
        }
        at + 1
    } else if chars.get(index + 2) == Some(&'\'') {
        index + 3
    } else {
        let mut at = index + 1;
        while chars[at] == '_' || chars[at].is_alphanumeric() {
            at += 1;
        }
        at
    }
}

/// The tokens of the Rust source `source`.
fn rust_tokens(source: &str) -> Vec<Token> {
    let chars: Vec<char> = source.chars().collect();
    let mut tokens = Vec::new();
    let mut index = 0;
    while index < chars.len() {
        let character = chars[index];
        let next = chars.get(index + 1).copied();
        if character.is_whitespace() {
            index += 1;
        } else if character == '/' && next == Some('/') {
            while index < chars.len() && chars[index] != '\n' {
                index += 1;
            }
        } else if character == '/' && next == Some('*') {
            let mut depth = 0;
            loop {
                if chars[index] == '/' && chars[index + 1] == '*' {
                    depth += 1;
                    index += 2;
                } else if chars[index] == '*' && chars[index + 1] == '/' {
                    depth -= 1;
                    index += 2;
                    if depth == 0 {
                        break;
                    }
                } else {
                    index += 1;
                }
            }
        } else if let Some((text, end)) = string_literal(&chars, index) {
            tokens.push(Token::Text(text));
            index = end;
        } else if character == '\'' {
            index = quote_end(&chars, index);
        } else if character == '_' || character.is_alphanumeric() {
            let start = index;
            while index < chars.len() && (chars[index] == '_' || chars[index].is_alphanumeric()) {
                index += 1;
            }
            tokens.push(Token::Word(chars[start..index].iter().collect()));
        } else {
            tokens.push(Token::Punct(character));
            index += 1;
        }
    }
    tokens
}

/// The index after the group of brackets that opens at `open` of `tokens`.
fn group_end(tokens: &[Token], open: usize) -> usize {
    let mut depth = 0;
    let mut index = open;
    loop {
        match tokens[index] {
            Token::Punct('(' | '[' | '{') => depth += 1,
            Token::Punct(')' | ']' | '}') => depth -= 1,
            _ => {}
        }
        index += 1;
        if depth == 0 {
            return index;
        }
    }
}

/// The index after the item that starts at `start` of `tokens`: after its
/// `;` or after the block that ends it.
fn item_end(tokens: &[Token], start: usize) -> usize {
    let mut index = start;
    loop {
        match tokens[index] {
            Token::Punct(';') => return index + 1,
            Token::Punct('{') => return group_end(tokens, index),
            Token::Punct('(' | '[') => index = group_end(tokens, index),
            _ => index += 1,
        }
    }
}

/// What the scan of a Rust file finds outside its attributes: the string
/// literals of the code outside the items marked `#[cfg(test)]`, the
/// modules that this code declares as `mod name;`, and the modules that
/// test code declares in the same way.
#[derive(Default)]
struct Scan {
    literals: Vec<String>,
    modules: Vec<String>,
    test_modules: Vec<String>,
}

/// The scan of the Rust source `source`.
fn scan(source: &str) -> Scan {
    let tokens = rust_tokens(source);
    let mut found = Scan::default();
    let mut index = 0;
    while index < tokens.len() {
        match &tokens[index] {
            Token::Punct('#') => {
                let mut open = index + 1;
                if tokens.get(open) == Some(&Token::Punct('!')) {
                    open += 1;
                }
                if tokens.get(open) != Some(&Token::Punct('[')) {
                    index += 1;
                    continue;
                }
                let end = group_end(&tokens, open);
                let cfg_test = [
                    Token::Word("cfg".to_owned()),
                    Token::Punct('('),
                    Token::Word("test".to_owned()),
                    Token::Punct(')'),
                ];
                if tokens[open + 1..end - 1] == cfg_test {
                    index = item_end(&tokens, end);
                    if let [Token::Word(word), Token::Word(name), Token::Punct(';')] =
                        &tokens[index - 3..index]
                        && word == "mod"
                    {
                        found.test_modules.push(name.clone());
                    }
                } else {
                    index = end;
                }
            }
            Token::Text(text) => {
                found.literals.push(text.clone());
                index += 1;
            }
            Token::Word(word) if word == "mod" => {
                if let (Some(Token::Word(name)), Some(Token::Punct(';'))) =
                    (tokens.get(index + 1), tokens.get(index + 2))
                {
                    found.modules.push(name.clone());
                }
                index += 1;
            }
            _ => index += 1,
        }
    }
    found
}

/// The file of the module `name` that the file `parent` declares.
fn module_file(parent: &std::path::Path, name: &str) -> std::path::PathBuf {
    let directory = match parent.file_name().and_then(|file| file.to_str()) {
        Some("lib.rs" | "mod.rs" | "main.rs") => parent.parent().unwrap().to_path_buf(),
        _ => parent.with_extension(""),
    };
    let file = directory.join(format!("{name}.rs"));
    if file.exists() {
        file
    } else {
        directory.join(name).join("mod.rs")
    }
}

/// The string literals of the code of the library outside its tests and
/// attributes: of every file that `src/lib.rs` reaches through its `mod
/// name;` declarations outside test code. Every other Rust file under `src/`
/// is the program `src/main.rs` or the file of a module that test code
/// declares, so no file of the library is left out.
fn library_literals() -> Vec<String> {
    let src = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
    let mut pending = vec![src.join("lib.rs")];
    let mut reached = Vec::new();
    let mut tests = Vec::new();
    let mut literals = Vec::new();
    while let Some(file) = pending.pop() {
        let found = scan(&std::fs::read_to_string(&file).unwrap());
        for name in &found.modules {
            pending.push(module_file(&file, name));
        }
        for name in &found.test_modules {
            tests.push(module_file(&file, name));
        }
        literals.extend(found.literals);
        reached.push(file);
    }
    let mut directories = vec![src.clone()];
    while let Some(directory) = directories.pop() {
        for entry in std::fs::read_dir(&directory).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                directories.push(path);
            } else if path.extension().is_some_and(|extension| extension == "rs") {
                assert!(
                    reached.contains(&path) || tests.contains(&path) || path == src.join("main.rs"),
                    "{} is neither reached nor a test file",
                    path.display()
                );
            }
        }
    }
    assert!(reached.contains(&src.join("command/dispatch.rs")));
    literals
}

/// The functions of the library that read a text by the grammar.
const READERS: [&str; 20] = [
    "parse",
    "parse_binding",
    "parse_call",
    "parse_condition",
    "parse_field_element",
    "parse_literal",
    "parse_number_field",
    "parse_program",
    "parse_real_set",
    "parse_scope",
    "parse_user_function",
    "parse_with_calls",
    "read_call_tree",
    "read_condition_tree",
    "read_literal_tree",
    "read_program_tree",
    "read_tree",
    "read_tree_with_calls",
    "read_user_function_tree",
    "build_from_syntax_tree",
];

/// The places of the Rust source `source` that name a function of
/// [`READERS`] or the module `syntax`, each as the words that name it. A
/// method call such as `text.parse::<u32>()` and the definition of a function
/// are no such place.
fn grammar_uses(source: &str) -> Vec<String> {
    let tokens = rust_tokens(source);
    let mut found = Vec::new();
    for (index, token) in tokens.iter().enumerate() {
        let Token::Word(word) = token else {
            continue;
        };
        let before = index.checked_sub(1).map(|before| &tokens[before]);
        if before == Some(&Token::Punct('.')) || before == Some(&Token::Word("fn".to_owned())) {
            continue;
        }
        let named = before == Some(&Token::Punct(':'))
            || matches!(tokens.get(index + 1), Some(Token::Punct('(')))
            || tokens.get(index + 1) == Some(&Token::Word("as".to_owned()));
        if word == "syntax" || (named && READERS.contains(&word.as_str())) {
            found.push(word.clone());
        }
    }
    found
}

/// The Rust files of the command entry and of the session outside their
/// tests, with their paths below `src/`.
fn entry_sources() -> Vec<(String, String)> {
    let src = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
    let mut files = vec!["command.rs".to_owned(), "session.rs".to_owned()];
    let mut directories = vec!["command".to_owned(), "session".to_owned()];
    while let Some(directory) = directories.pop() {
        for entry in std::fs::read_dir(src.join(&directory)).unwrap() {
            let entry = entry.unwrap();
            let path = format!("{directory}/{}", entry.file_name().into_string().unwrap());
            if entry.file_type().unwrap().is_dir() {
                directories.push(path);
            } else if !path.ends_with("tests.rs") {
                files.push(path);
            }
        }
    }
    files.sort();
    files
        .into_iter()
        .map(|file| {
            let source = std::fs::read_to_string(src.join(&file)).unwrap();
            (file, source)
        })
        .collect()
}

/// The files that read operands: the module, the part of it that reads the calls of
/// user functions, and the part that writes an operand again and builds an order of it,
/// which reads by what the module gives it.
const OPERANDS: [&str; 3] = [
    "command/operands.rs",
    "command/operands/calls.rs",
    "command/operands/places.rs",
];

/// The files of `sources` other than those of [`OPERANDS`] that read a text by
/// the grammar.
fn other_readers(sources: &[(String, String)]) -> Vec<&str> {
    sources
        .iter()
        .filter(|(file, source)| {
            !OPERANDS.contains(&file.as_str()) && !grammar_uses(source).is_empty()
        })
        .map(|(file, _)| file.as_str())
        .collect()
}

// Every operand is read in `src/command/operands.rs`, which gives the names
// that a session binds their values, so no operation can read an operand past
// them. Its module `calls` reads the operands that can have a call, and its module
// `places` has the types of a syntax tree and names no reader.
#[test]
fn operands_are_read_in_one_place() {
    let sources = entry_sources();
    assert!(sources.len() >= 10, "{}", sources.len());
    assert_eq!(other_readers(&sources), Vec::<&str>::new());
    let (_, operands) = sources
        .iter()
        .find(|(file, _)| file == "command/operands.rs")
        .unwrap();
    let uses = grammar_uses(operands);
    for reader in READERS {
        let read_there = !matches!(
            reader,
            "parse_binding"
                | "parse_field_element"
                | "parse_literal"
                | "read_call_tree"
                | "read_program_tree"
                | "read_tree_with_calls"
                | "read_user_function_tree"
        );
        assert_eq!(uses.contains(&reader.to_owned()), read_there, "{reader}");
    }
    for (part, expected) in [
        (
            "calls",
            &["read_tree_with_calls", "read_literal_tree", "read_tree"][..],
        ),
        ("places", &[]),
    ] {
        let path = format!("command/operands/{part}.rs");
        let (_, source) = sources.iter().find(|(file, _)| *file == path).unwrap();
        let mut readers = grammar_uses(source);
        readers.retain(|word| word != "syntax");
        assert_eq!(readers, expected, "{part}");
    }
}

// The check finds a second place, however it names the reader.
#[test]
fn a_second_place_that_reads_operands_is_found() {
    for call in [
        "let term = crate::syntax::parse(text, context)?;",
        "let term = crate::parse(text, context)?;",
        "let term = parse(text, context)?;",
        "use crate::parse as read;",
        "let value = FunctionValue::parse(text, scope, context)?;",
        "let set = parse_real_set(text, context)?;",
        "use crate::syntax;",
    ] {
        let mut sources = entry_sources();
        let (_, source) = sources
            .iter_mut()
            .find(|(file, _)| file == "command/dispatch.rs")
            .unwrap();
        source.push_str(&format!("\nfn second() {{ {call} }}\n"));
        assert_eq!(other_readers(&sources), ["command/dispatch.rs"], "{call}");
    }
    assert!(grammar_uses("let bits = text.parse::<u32>();").is_empty());
}

/// The bytes of the longest escaped message that an error of the library can
/// have, read from its sources. Every message is a string literal of the
/// code of the library, or adds a name of the library to one: the message
/// of a limit adds the name of its field, and that of a missing role the
/// name of a required role of a signature of the dispatch table. Literals
/// that are no message, such as names and pieces of display text, are
/// counted too, so no message is longer.
fn longest_message() -> u64 {
    let escaped = |message: &str| {
        let error = Error::new(FaultKind::Syntax, None, message);
        let (text, _) = line(&outcome(Err(error)));
        fields_of(&text)[10].len() as u64
    };
    let literals = library_literals();
    let mut longest = literals
        .iter()
        .map(|literal| escaped(literal))
        .max()
        .unwrap();
    for field in LimitField::ALL {
        let exceeded = LimitExceeded::new(LimitId::Field(*field), None, 0, LimitAmount::Used(1));
        longest = longest.max(escaped(Error::resource_limit(exceeded, None).message()));
    }
    let request = Request::new(PROBE, "", "1");
    let missing = probe(&ONE_REQUIRED, &request, &mut context(Limits::new())).unwrap_err();
    let prefix = escaped(missing.message()) - ONE_REQUIRED.roles[0].name.len() as u64;
    let role = OPERATIONS
        .iter()
        .flat_map(|(_, operation)| signature(*operation).roles)
        .filter(|role| {
            matches!(
                role.presence,
                RolePresence::Required | RolePresence::RequiredRepeatable
            )
        })
        .map(|role| role.name.len() as u64)
        .max()
        .unwrap_or(0);
    longest.max(prefix + role)
}

// The longest `error-at` lines, with $d$ nested frames of the longest frame
// name, are written under `Context::new(Limits::new(), CancelFlag::new())`
// and are at most $B$ bytes, which is at most 65,536, the default
// `max_output_bytes`. $K$ is the longest name of the matches without a
// wildcard that write the kind of every request failure and fault kind,
// which the lines of the kinds have, $Q$ the longest limit of every field,
// $N$ the longest frame name and $M$ the longest escaped message that the
// sources of the library give, the bytes of the message of an unknown
// operation; the contract states these values and $B$.
#[test]
fn a_fallback_line_with_d_nested_frames_fits_its_bound() {
    assert_eq!(B, 1_471);
    const { assert!(B <= 65_536) };
    assert_eq!(longest_message(), M, "the longest message of the sources");
    assert!(CONTRACT.contains("$B = 1471$"), "the contract states B");
    let d = NESTED_FRAMES as u64;
    for (quantity, value) in [("K", K), ("Q", Q), ("M", M), ("d", d), ("N", N)] {
        let stated = format!("${quantity} = {value}$");
        assert!(CONTRACT.contains(&stated), "the contract states {stated}");
    }
    assert_eq!(NESTED_FRAMES, 1);
    // Every statement of $d$ in the contract, which the integration tests
    // read, is the constant of the library.
    let stated: Vec<&str> = CONTRACT
        .split("$d = ")
        .skip(1)
        .map(|rest| rest.split_once('$').unwrap().0)
        .collect();
    assert!(
        stated.iter().all(|value| *value == d.to_string()),
        "{stated:?}"
    );
    // The frame names of the list of nested categories in the contract are
    // the name of an operation, such as `ineq`, or the category names of
    // `src/command/dispatch.rs`; $N$ is the longest of them and of the
    // operations of the table.
    let listed = table_rows(CONTRACT, "| Nested category | Entered from | Frame name |");
    let frame_name = |row: &Vec<&'static str>| row[2].split('`').nth(1).unwrap();
    let categories: Vec<&str> = listed
        .iter()
        .filter(|row| !row[2].ends_with("the name of the operation"))
        .map(frame_name)
        .collect();
    assert_eq!(categories, CATEGORY_NAMES);
    let frame_names: Vec<&str> = listed.iter().map(frame_name).collect();
    assert!(frame_names.contains(&"ineq"), "{frame_names:?}");
    let longest_name = frame_names
        .into_iter()
        .chain(CATEGORY_NAMES)
        .chain(OPERATIONS.iter().map(|(name, _)| *name))
        .map(|name| name.len() as u64)
        .max();
    assert_eq!(longest_name, Some(N));
    // The names come from the source of the two matches that write them,
    // which have no wildcard, so a kind is counted once the library
    // compiles with it; the lines of the kinds below must have exactly those
    // names, so the list below holds every kind.
    let mut names = arm_names("kind_name");
    names.extend(arm_names("fault_name"));
    let mut written = [
        FaultKind::Syntax,
        FaultKind::UnknownSymbol,
        FaultKind::DivisionByZero,
        FaultKind::NonIntegerExponent,
        FaultKind::NotPolynomial,
        FaultKind::Unsupported,
        FaultKind::Internal,
        FaultKind::OutsideDomain,
        FaultKind::VariableMismatch,
        FaultKind::InvalidInterval,
        FaultKind::ContradictoryAssumptions,
        FaultKind::InvalidBinding,
        FaultKind::StaleEnvironment,
        FaultKind::DimensionMismatch,
        FaultKind::InvalidEncoding,
        FaultKind::VerificationFailure,
    ]
    .into_iter()
    .map(|fault| Error::new(fault, None, "fault"))
    .chain([
        context(Limits::new()).charge(u64::MAX).unwrap_err(),
        cancelled().charge(1).unwrap_err(),
        context(Limits::new())
            .with_timeout(0)
            .charge(1)
            .unwrap_err(),
    ])
    .map(|error| fields_of(&line(&outcome(Err(error))).0)[4].to_owned())
    .collect::<Vec<_>>();
    written.sort_unstable();
    let mut sorted = names.clone();
    sorted.sort_unstable();
    assert_eq!(written, sorted, "the lines have the names of the matches");
    let longest_kind = names.iter().map(|name| name.len() as u64).max();
    assert_eq!(longest_kind, Some(K));
    let longest_limit = LimitField::ALL
        .iter()
        .map(|field| {
            let exceeded =
                LimitExceeded::new(LimitId::Field(*field), None, 0, LimitAmount::Used(1));
            let (text, _) = line(&outcome(Err(Error::resource_limit(exceeded, None))));
            fields_of(&text)[6].len() as u64
        })
        .max();
    assert_eq!(longest_limit, Some(Q));
    for outcome in longest_fallback_lines() {
        let fresh = &mut Context::new(Limits::new(), CancelFlag::new());
        let bytes = serialize(&outcome, fresh).unwrap();
        assert!(bytes.len() as u64 <= B, "{} bytes", bytes.len());
        let text = String::from_utf8(bytes).unwrap();
        let found = fields_of(&text);
        assert_eq!(
            found[11],
            "18446744073709551615>algebraic-evaluation#18446744073709551615"
        );
        let nested = outcome.result().as_ref().unwrap_err().frames().len() - 1;
        assert!(nested <= NESTED_FRAMES);
    }
}

// ---------------------------------------------------------------------------
// The table of value kinds

/// The enum variant name of `answer`, matching the source declaration of
/// `Answer` without formatting `answer` via `Debug`.
fn answer_variant(answer: &Answer) -> &'static str {
    match answer {
        Answer::Term(_) => "Term",
        Answer::Divrem(_) => "Divrem",
        Answer::Gcdex(_) => "Gcdex",
        Answer::Squarefree(_) => "Squarefree",
        Answer::Roots(_) => "Roots",
        Answer::RootCount(_) => "RootCount",
        Answer::FunctionValue(_) => "FunctionValue",
        Answer::Factorization(_) => "Factorization",
        Answer::PartialFractions(_) => "PartialFractions",
        Answer::RationalFunction(_) => "RationalFunction",
        Answer::Query(_) => "Query",
        Answer::MultivariateRing(_) => "MultivariateRing",
        Answer::MultivariatePolynomial(_) => "MultivariatePolynomial",
        Answer::MultivariateDivision(_) => "MultivariateDivision",
        Answer::MultivariateFactorization(_) => "MultivariateFactorization",
        Answer::Series(_) => "Series",
        Answer::RealAlgebraic(_) => "RealAlgebraic",
        Answer::ComplexAlgebraic(_) => "ComplexAlgebraic",
        Answer::ComplexRoots(_) => "ComplexRoots",
        Answer::RealSet(_) => "RealSet",
        Answer::RealRelation(_) => "RealRelation",
        Answer::NumberField(_) => "NumberField",
        Answer::FieldElement(_) => "FieldElement",
        Answer::Precision(_) => "Precision",
        Answer::RealBall(_) => "RealBall",
        Answer::ComplexBall(_) => "ComplexBall",
        Answer::RoundedReal(_) => "RoundedReal",
        Answer::List(_) => "List",
        Answer::AssumptionScope(_) => "AssumptionScope",
        Answer::Truth(_) => "Truth",
        Answer::Text(_) => "Text",
        Answer::Tuple(_) => "Tuple",
        Answer::Record(_) => "Record",
        Answer::Map(_) => "Map",
        Answer::Iterator(_) => "Iterator",
        Answer::UserFunction(_) => "UserFunction",
        Answer::Program(_) => "Program",
        Answer::Evidence(_) => "Evidence",
        Answer::Binary64Value(_) => "Binary64Value",
        Answer::RandomStream(_) => "RandomStream",
        Answer::Polynomial(_) => "Polynomial",
    }
}

/// The answer of `decode-value` for the encoding that `digits` writes.
fn decoded_answer(digits: &str) -> Answer {
    let request = Request::new("decode-value", "", &format!("\"{digits}\""));
    match execute(&request, &mut context(Limits::new())).into_result() {
        Ok(Settled::Value(answer)) => answer,
        other => panic!("{digits}: {other:?}"),
    }
}

/// The kind of an answer, as the table of value kinds names it: one name
/// for each variant of `Answer`, which this match lists.
fn answer_kind(answer: &Answer) -> &'static str {
    match answer {
        Answer::Term(_) => "term",
        Answer::Divrem(_) => "divrem",
        Answer::Gcdex(_) => "gcdex",
        Answer::Squarefree(_) => "squarefree",
        Answer::Roots(_) => "roots",
        Answer::RootCount(_) => "root-count",
        Answer::FunctionValue(_) => "function-value",
        Answer::Factorization(_) => "factorization",
        Answer::PartialFractions(_) => "partial-fractions",
        Answer::RationalFunction(_) => "rational-function",
        Answer::Query(_) => "query",
        Answer::MultivariateRing(_) => "multivariate-ring",
        Answer::MultivariatePolynomial(_) => "multivariate-polynomial",
        Answer::MultivariateDivision(_) => "multivariate-division",
        Answer::MultivariateFactorization(_) => "multivariate-factorization",
        Answer::Series(_) => "series",
        Answer::RealAlgebraic(_) => "real-algebraic",
        Answer::ComplexAlgebraic(_) => "complex-algebraic",
        Answer::ComplexRoots(_) => "complex-roots",
        Answer::RealSet(_) => "real-set",
        Answer::RealRelation(_) => "relation",
        Answer::NumberField(_) => "number-field",
        Answer::FieldElement(_) => "field-element",
        Answer::Precision(_) => "precision",
        Answer::RealBall(_) => "real-ball",
        Answer::ComplexBall(_) => "complex-ball",
        Answer::RoundedReal(_) => "rounded-real",
        Answer::List(_) => "list",
        Answer::AssumptionScope(_) => "assumption-scope",
        Answer::Truth(_) => "truth",
        Answer::Text(_) => "text",
        Answer::Tuple(_) => "tuple",
        Answer::Record(_) => "record",
        Answer::Map(_) => "map",
        Answer::Iterator(_) => "iterator",
        Answer::UserFunction(_) => "user-function",
        Answer::Program(_) => "program",
        Answer::Evidence(_) => "evidence",
        Answer::Binary64Value(_) => "binary64",
        Answer::RandomStream(_) => "random-stream",
        Answer::Polynomial(_) => "polynomial",
    }
}

/// The kinds of a shape of a term with a display rule, as the table of value
/// kinds names them; every variant of `TermKind` has at least one row.
fn shape_kinds(kind: TermKind) -> &'static [&'static str] {
    match kind {
        TermKind::Number => &["number"],
        TermKind::Constant => &[
            "constant",
            "algebraic-constant",
            "complex-algebraic-constant",
        ],
        TermKind::Symbol => &["symbol"],
        TermKind::Call => &["call", "piecewise", "formal-call"],
        TermKind::Power => &["power"],
        TermKind::Product => &["product"],
        TermKind::Sum => &["sum"],
        TermKind::Condition => &["condition"],
    }
}

/// The source of the command entry, which declares `Answer`.
const COMMAND: &str = include_str!("../command.rs");

/// The source of the term core, which declares `TermKind`.
const TERM: &str = include_str!("../term.rs");

/// The variants of the public enum `name` of `source`, in their order: the
/// names that start the lines of its body at the indentation of a variant,
/// after their documentation and attributes.
fn variants(source: &'static str, name: &str) -> Vec<&'static str> {
    let header = format!("\npub enum {name} {{\n");
    let start = source
        .find(&header)
        .unwrap_or_else(|| panic!("no enum {name}"))
        + header.len();
    let body = &source[start..];
    let body = &body[..body.find("\n}\n").unwrap()];
    let names: Vec<&str> = body
        .lines()
        .filter_map(|line| line.strip_prefix("    "))
        .filter(|line| line.starts_with(|first: char| first.is_ascii_uppercase()))
        .map(|line| {
            line.split(|character: char| !character.is_ascii_alphanumeric() && character != '_')
                .next()
                .unwrap()
        })
        .collect();
    assert!(!names.is_empty(), "{name} has no variants");
    names
}

/// The test files that the table of value kinds names.
const TEST_FILES: [(&str, &str); 5] = [
    ("tests/terms.rs", include_str!("../../tests/terms.rs")),
    ("tests/command.rs", include_str!("../../tests/command.rs")),
    (
        "tests/syntax_properties.rs",
        include_str!("../../tests/syntax_properties.rs"),
    ),
    ("tests/syntax.rs", include_str!("../../tests/syntax.rs")),
    ("tests/value.rs", include_str!("../../tests/value.rs")),
];

/// Asserts that the cell `cell` names at least one test, as
/// `` `file::name` ``, and that each is a function of its file.
fn assert_tests_exist(cell: &str) {
    let named: Vec<&str> = cell.split('`').skip(1).step_by(2).collect();
    assert!(!named.is_empty(), "{cell:?}");
    for test in named {
        let (file, name) = test.split_once("::").unwrap_or_else(|| panic!("{test:?}"));
        let (_, source) = TEST_FILES
            .iter()
            .find(|(path, _)| *path == file)
            .unwrap_or_else(|| panic!("no test file {file}"));
        assert!(source.contains(&format!("fn {name}(")), "{test}");
    }
}

// The table of value kinds in `docs/semantics.md` has one row for every
// variant of `Answer` and one for each shape of a term with a display rule,
// and every row names its display tests and its round-trip tests, each a
// function of the test file that the row names, and links to the contract of
// the encoding. The variants are read from the source of the
// two enums: a value of each variant is listed below, so a new variant
// fails until it is listed, and the matches above, which have no wildcard,
// give every variant its row(s). The kinds are those of the registry, and no
// cell calls one planned.
#[test]
fn the_table_of_value_kinds_has_a_row_for_every_answer_variant_and_term_shape() {
    let rows = table_rows(
        SEMANTICS,
        "| Kind | Level | Component | Line | Condition | Scope | Display | Display tests | Reading | Round-trip tests | Value model and encoding |",
    );
    let kinds: Vec<String> = rows.iter().map(|row| row[0].replace('`', "")).collect();
    let symbol = Term::symbol("x", &mut context(Limits::new())).unwrap();
    let sqf = execute(
        &Request::new("squarefree", "x", "x^2"),
        &mut context(Limits::new()),
    )
    .into_result()
    .unwrap();
    let Settled::Value(sqf_answer @ Answer::Squarefree(_)) = sqf else {
        panic!("expected Answer::Squarefree");
    };
    let roots_settled = execute(
        &Request::new("roots", "x", "x - 1"),
        &mut context(Limits::new()),
    )
    .into_result()
    .unwrap();
    let Settled::Value(roots_answer @ Answer::Roots(_)) = roots_settled else {
        panic!("expected Answer::Roots");
    };
    let count_settled = execute(
        &Request::new("count-roots", "x", "x - 1"),
        &mut context(Limits::new()),
    )
    .into_result()
    .unwrap();
    let Settled::Value(count_answer @ Answer::RootCount(_)) = count_settled else {
        panic!("expected Answer::RootCount");
    };
    let fexpr_settled = execute(
        &Request::new("fexpr", "", "log(x)"),
        &mut context(Limits::new()),
    )
    .into_result()
    .unwrap();
    let Settled::Value(fexpr_answer @ Answer::FunctionValue(_)) = fexpr_settled else {
        panic!("expected Answer::FunctionValue");
    };
    let factor_settled = execute(
        &Request::new("factor", "x", "x^2 - 1"),
        &mut context(Limits::new()),
    )
    .into_result()
    .unwrap();
    let Settled::Value(factor_answer @ Answer::Factorization(_)) = factor_settled else {
        panic!("expected Answer::Factorization");
    };
    let apart_settled = execute(
        &Request::new("apart", "x", "1/(x^2 - 1)"),
        &mut context(Limits::new()),
    )
    .into_result()
    .unwrap();
    let Settled::Value(Answer::PartialFractions(pf)) = apart_settled else {
        panic!("expected Answer::PartialFractions");
    };
    let rational = pf.recompose(&mut context(Limits::new())).unwrap();
    let apart_answer = Answer::PartialFractions(pf);
    let rational_answer = Answer::RationalFunction(rational);
    let query_settled = execute(
        &Request::new("ask", "", "x").with_operand("property", "positive"),
        &mut context(Limits::new()),
    )
    .into_result()
    .unwrap();
    let Settled::Value(query_answer @ Answer::Query(_)) = query_settled else {
        panic!("expected Answer::Query");
    };
    let mring_settled = execute(
        &Request::new("poly-ring", "", "")
            .with_operand("variables", "x, y")
            .with_operand("monomial_order", "lex"),
        &mut context(Limits::new()),
    )
    .into_result()
    .unwrap();
    let Settled::Value(mring_answer @ Answer::MultivariateRing(_)) = mring_settled else {
        panic!("expected Answer::MultivariateRing");
    };
    let mpoly_settled = execute(
        &Request::new("mpoly", "", "x + y")
            .with_operand("variables", "x, y")
            .with_operand("monomial_order", "lex"),
        &mut context(Limits::new()),
    )
    .into_result()
    .unwrap();
    let Settled::Value(mpoly_answer @ Answer::MultivariatePolynomial(_)) = mpoly_settled else {
        panic!("expected Answer::MultivariatePolynomial");
    };
    let mdiv_settled = execute(
        &Request::new("mdiv", "", "x^2 - y^2")
            .with_operand("variables", "x, y")
            .with_operand("monomial_order", "lex")
            .with_operand("divisor", "x - y"),
        &mut context(Limits::new()),
    )
    .into_result()
    .unwrap();
    let Settled::Value(mdiv_answer @ Answer::MultivariateDivision(_)) = mdiv_settled else {
        panic!("expected Answer::MultivariateDivision");
    };
    let mfactor_settled = execute(
        &Request::new("mfactor", "", "x^2 - y^2")
            .with_operand("variables", "x, y")
            .with_operand("monomial_order", "lex"),
        &mut context(Limits::new()),
    )
    .into_result()
    .unwrap();
    let Settled::Value(mfactor_answer @ Answer::MultivariateFactorization(_)) = mfactor_settled
    else {
        panic!("expected Answer::MultivariateFactorization");
    };
    let series_settled = execute(
        &Request::new("f-series", "x", "sin(x)")
            .with_operand("center", "0")
            .with_operand("order", "4"),
        &mut context(Limits::new()),
    )
    .into_result()
    .unwrap();
    let Settled::Value(series_answer @ Answer::Series(_)) = series_settled else {
        panic!("expected Answer::Series");
    };
    let alg_settled = execute(
        &Request::new("alg", "", "root(x^2 - 2, 1)"),
        &mut context(Limits::new()),
    )
    .into_result()
    .unwrap();
    let Settled::Value(alg_answer @ Answer::RealAlgebraic(_)) = alg_settled else {
        panic!("expected Answer::RealAlgebraic");
    };
    let complex_settled = execute(
        &Request::new("complex", "", "1 + i"),
        &mut context(Limits::new()),
    )
    .into_result()
    .unwrap();
    let Settled::Value(complex_answer @ Answer::ComplexAlgebraic(_)) = complex_settled else {
        panic!("expected Answer::ComplexAlgebraic");
    };
    let complex_roots_settled = execute(
        &Request::new("complex-roots", "x", "x^2 + 1"),
        &mut context(Limits::new()),
    )
    .into_result()
    .unwrap();
    let Settled::Value(complex_roots_answer @ Answer::ComplexRoots(_)) = complex_roots_settled
    else {
        panic!("expected Answer::ComplexRoots");
    };
    let real_set_settled = execute(
        &Request::new("set", "", "Ico(0, 1)"),
        &mut context(Limits::new()),
    )
    .into_result()
    .unwrap();
    let Settled::Value(real_set_answer @ Answer::RealSet(_)) = real_set_settled else {
        panic!("expected Answer::RealSet");
    };
    let real_relation_settled = execute(
        &Request::new("ineq", "x", "x > 0"),
        &mut context(Limits::new()),
    )
    .into_result()
    .unwrap();
    let Settled::Value(real_relation_answer @ Answer::RealRelation(_)) = real_relation_settled
    else {
        panic!("expected Answer::RealRelation");
    };
    let number_field_settled = execute(
        &Request::new("number-field", "x", "x^2 + 1").with_operand("embedding", "i"),
        &mut context(Limits::new()),
    )
    .into_result()
    .unwrap();
    let Settled::Value(number_field_answer @ Answer::NumberField(_)) = number_field_settled else {
        panic!("expected Answer::NumberField");
    };
    let field_element_settled = execute(
        &Request::new("field-element", "", "a^(-1)").with_operand("field", "field(x^2 + 1, 1)"),
        &mut context(Limits::new()),
    )
    .into_result()
    .unwrap();
    let Settled::Value(field_element_answer @ Answer::FieldElement(_)) = field_element_settled
    else {
        panic!("expected Answer::FieldElement");
    };
    let precision_settled = execute(
        &Request::new("precision", "", "53").with_operand("rounding", "nearest"),
        &mut context(Limits::new()),
    )
    .into_result()
    .unwrap();
    let Settled::Value(precision_answer @ Answer::Precision(_)) = precision_settled else {
        panic!("expected Answer::Precision");
    };
    let real_ball_settled = execute(
        &Request::new("ball", "", "16")
            .with_operand("real_lower", "1")
            .with_operand("real_upper", "2"),
        &mut context(Limits::new()),
    )
    .into_result()
    .unwrap();
    let Settled::Value(real_ball_answer @ Answer::RealBall(_)) = real_ball_settled else {
        panic!("expected Answer::RealBall");
    };
    let complex_ball_settled = execute(
        &Request::new("ball", "", "16")
            .with_operand("real_lower", "1")
            .with_operand("real_upper", "2")
            .with_operand("imag_lower", "0")
            .with_operand("imag_upper", "0"),
        &mut context(Limits::new()),
    )
    .into_result()
    .unwrap();
    let Settled::Value(complex_ball_answer @ Answer::ComplexBall(_)) = complex_ball_settled else {
        panic!("expected Answer::ComplexBall");
    };
    let rounded_real_settled = execute(
        &Request::new("round", "", "7/4")
            .with_operand("bits", "2")
            .with_operand("rounding", "nearest"),
        &mut context(Limits::new()),
    )
    .into_result()
    .unwrap();
    let Settled::Value(rounded_real_answer @ Answer::RoundedReal(_)) = rounded_real_settled else {
        panic!("expected Answer::RoundedReal");
    };
    let list_settled = Session::new()
        .execute(
            &Request::new("session-vars", "", ""),
            &mut context(Limits::new()),
        )
        .into_result()
        .unwrap();
    let Settled::Value(list_answer @ Answer::List(_)) = list_settled else {
        panic!("expected Answer::List");
    };
    let truth_settled = execute(
        &Request::new("col-equal", "", "1").with_operand("right", "1"),
        &mut context(Limits::new()),
    )
    .into_result()
    .unwrap();
    let Settled::Value(truth_answer @ Answer::Truth(_)) = truth_settled else {
        panic!("expected Answer::Truth");
    };
    let text_settled = execute(
        &Request::new("literal", "", "\"a\""),
        &mut context(Limits::new()),
    )
    .into_result()
    .unwrap();
    let Settled::Value(text_answer @ Answer::Text(_)) = text_settled else {
        panic!("expected Answer::Text");
    };
    let tuple_settled = execute(
        &Request::new("literal", "", "tuple(1)"),
        &mut context(Limits::new()),
    )
    .into_result()
    .unwrap();
    let Settled::Value(tuple_answer @ Answer::Tuple(_)) = tuple_settled else {
        panic!("expected Answer::Tuple");
    };
    let record_settled = execute(
        &Request::new("literal", "", "record(a: 1)"),
        &mut context(Limits::new()),
    )
    .into_result()
    .unwrap();
    let Settled::Value(record_answer @ Answer::Record(_)) = record_settled else {
        panic!("expected Answer::Record");
    };
    let map_settled = execute(
        &Request::new("literal", "", "map(1: 2)"),
        &mut context(Limits::new()),
    )
    .into_result()
    .unwrap();
    let Settled::Value(map_answer @ Answer::Map(_)) = map_settled else {
        panic!("expected Answer::Map");
    };
    let iterator_settled = execute(
        &Request::new("iter-range", "", "0").with_operand("end", "3"),
        &mut context(Limits::new()),
    )
    .into_result()
    .unwrap();
    let Settled::Value(iterator_answer @ Answer::Iterator(_)) = iterator_settled else {
        panic!("expected Answer::Iterator");
    };
    let answers = [
        Answer::Term(symbol.clone()),
        Answer::Divrem(super::DivremAnswer {
            quotient: symbol.clone(),
            remainder: symbol.clone(),
        }),
        Answer::Gcdex(super::GcdexAnswer {
            left: symbol.clone(),
            right: symbol.clone(),
            gcd: symbol,
        }),
        sqf_answer,
        roots_answer,
        count_answer,
        fexpr_answer,
        factor_answer,
        apart_answer,
        rational_answer,
        query_answer,
        mring_answer,
        mpoly_answer,
        mdiv_answer,
        mfactor_answer,
        series_answer,
        alg_answer,
        complex_answer,
        complex_roots_answer,
        real_set_answer,
        real_relation_answer,
        number_field_answer,
        field_element_answer,
        precision_answer,
        real_ball_answer,
        complex_ball_answer,
        rounded_real_answer,
        list_answer,
        Answer::AssumptionScope(Assumptions::new()),
        truth_answer,
        text_answer,
        tuple_answer,
        record_answer,
        map_answer,
        iterator_answer,
        decoded_answer(
            "014a01ff660001ff01ff780702ff000301ff61050301ff780002ff01ff01ff01ff61170001ff02ff",
        ),
        decoded_answer(
            "014b03ff1c01ff7300ff01ff1e01ff6b1002ff0001ff01ff0002ff01ff01ff1c01ff730602ff000301ff730301ff6b1b0301ff73",
        ),
        decoded_answer("012420"),
        decoded_answer("014c3ff0000000000000"),
        decoded_answer(
            "014d01000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f2d01ff02ffff07ff",
        ),
        decoded_answer("014e0001ff7801ff01ff0001ff01ff"),
    ];
    let listed: Vec<&str> = answers.iter().map(answer_variant).collect();
    assert_eq!(
        listed,
        variants(COMMAND, "Answer"),
        "every variant of Answer"
    );
    let shapes = [
        TermKind::Number,
        TermKind::Constant,
        TermKind::Symbol,
        TermKind::Call,
        TermKind::Power,
        TermKind::Product,
        TermKind::Sum,
        TermKind::Condition,
    ];
    let listed: Vec<String> = shapes.iter().map(|shape| format!("{shape:?}")).collect();
    assert_eq!(
        listed,
        variants(TERM, "TermKind"),
        "every variant of TermKind"
    );
    let without_row: Vec<TermKind> = shapes
        .into_iter()
        .filter(|shape| shape_kinds(*shape).is_empty())
        .collect();
    assert!(
        without_row.is_empty(),
        "every TermKind has at least one row"
    );
    const SUB_VALUE_KINDS: [&str; 2] = ["truth", "evidence"];
    const VALUE_MODEL_KINDS: [&str; 12] = [
        "text",
        "list",
        "tuple",
        "record",
        "map",
        "iterator",
        "user-function",
        "program",
        "binary64",
        "random-stream",
        "polynomial",
        "assumption-scope",
    ];
    // Truth, collection values, and assumption scopes are answers too, and
    // their rows stand in their groups at the end of the table.
    let mut expected: Vec<&str> = answers
        .iter()
        .map(answer_kind)
        .filter(|kind| !VALUE_MODEL_KINDS.contains(kind) && !SUB_VALUE_KINDS.contains(kind))
        .collect();
    expected.extend(
        shapes
            .into_iter()
            .flat_map(|shape| shape_kinds(shape).iter().copied()),
    );
    expected.extend(SUB_VALUE_KINDS);
    expected.extend(VALUE_MODEL_KINDS);
    assert_eq!(kinds, expected);
    // The table and the registry name the same kinds.
    let mut named: Vec<&str> = kinds.iter().map(String::as_str).collect();
    let mut registered: Vec<&str> = VALUE_KINDS.iter().map(|kind| kind.name()).collect();
    named.sort_unstable();
    registered.sort_unstable();
    assert_eq!(named, registered);
    for row in &rows {
        assert_eq!(row.len(), 11, "{row:?}");
        // Every kind of the table is implemented.
        assert!(!row.iter().any(|cell| cell.contains("planned")), "{row:?}");
        let (level, reading) = match row[0] {
            "`term`" => (
                "the answer `Answer::Term`".to_owned(),
                "the input grammar reads it back",
            ),
            "`divrem`" => (
                "the answer `Answer::Divrem`".to_owned(),
                "a display grammar reads it back",
            ),
            "`gcdex`" => (
                "the answer `Answer::Gcdex`".to_owned(),
                "a display grammar reads it back",
            ),
            "`squarefree`" => (
                "the answer `Answer::Squarefree`".to_owned(),
                "a display grammar reads it back",
            ),
            "`roots`" => (
                "the answer `Answer::Roots`".to_owned(),
                "a display grammar reads it back",
            ),
            "`root-count`" => (
                "the answer `Answer::RootCount`".to_owned(),
                "a display grammar reads it back",
            ),
            "`function-value`" => (
                "the answer `Answer::FunctionValue`".to_owned(),
                "the input grammar reads it back",
            ),
            "`factorization`" => (
                "the answer `Answer::Factorization`".to_owned(),
                "a display grammar reads it back",
            ),
            "`partial-fractions`" => (
                "the answer `Answer::PartialFractions`".to_owned(),
                "a display grammar reads it back",
            ),
            "`rational-function`" => (
                "the answer `Answer::RationalFunction`".to_owned(),
                "a display grammar reads it back",
            ),
            "`query`" => (
                "the answer `Answer::Query`".to_owned(),
                "a display grammar reads it back",
            ),
            "`multivariate-ring`" => (
                "the answer `Answer::MultivariateRing`".to_owned(),
                "a display grammar reads it back",
            ),
            "`multivariate-polynomial`" => (
                "the answer `Answer::MultivariatePolynomial`".to_owned(),
                "a display grammar reads it back",
            ),
            "`multivariate-division`" => (
                "the answer `Answer::MultivariateDivision`".to_owned(),
                "a display grammar reads it back",
            ),
            "`multivariate-factorization`" => (
                "the answer `Answer::MultivariateFactorization`".to_owned(),
                "a display grammar reads it back",
            ),
            "`series`" => (
                "the answer `Answer::Series`".to_owned(),
                "a display grammar reads it back",
            ),
            "`real-algebraic`" => (
                "the answer `Answer::RealAlgebraic`".to_owned(),
                "the input grammar reads it back",
            ),
            "`complex-algebraic`" => (
                "the answer `Answer::ComplexAlgebraic`".to_owned(),
                "the input grammar reads it back",
            ),
            "`complex-roots`" => (
                "the answer `Answer::ComplexRoots`".to_owned(),
                "a display grammar reads it back",
            ),
            "`real-set`" => (
                "the answer `Answer::RealSet`".to_owned(),
                "the input grammar reads it back",
            ),
            "`relation`" => (
                "the answer `Answer::RealRelation`".to_owned(),
                "a display grammar reads it back",
            ),
            "`number-field`" => (
                "the answer `Answer::NumberField`".to_owned(),
                "the input grammar reads it back",
            ),
            "`field-element`" => (
                "the answer `Answer::FieldElement`".to_owned(),
                "the input grammar reads it back",
            ),
            "`precision`" => (
                "the answer `Answer::Precision`".to_owned(),
                "a display grammar reads it back",
            ),
            "`real-ball`" => (
                "the answer `Answer::RealBall`".to_owned(),
                "a display grammar reads it back",
            ),
            "`complex-ball`" => (
                "the answer `Answer::ComplexBall`".to_owned(),
                "a display grammar reads it back",
            ),
            "`rounded-real`" => (
                "the answer `Answer::RoundedReal`".to_owned(),
                "a display grammar reads it back",
            ),
            "`algebraic-constant`" => (
                "a shape in a term, `TermKind::Constant` (real algebraic constant)".to_owned(),
                "the input grammar reads it back",
            ),
            "`complex-algebraic-constant`" => (
                "a shape in a term, `TermKind::Constant` (complex algebraic constant)".to_owned(),
                "the input grammar reads it back",
            ),
            "`truth`" => (
                "the answer `Answer::Truth`".to_owned(),
                "a display grammar reads it back",
            ),
            "`evidence`" => (
                "the answer `Answer::Evidence`, and a sub-value of `Answer::Query`".to_owned(),
                "a display grammar reads it back",
            ),
            "`text`" => (
                "the answer `Answer::Text`".to_owned(),
                "the input grammar reads it back",
            ),
            "`list`" => (
                "the answer `Answer::List`".to_owned(),
                "the input grammar reads it back",
            ),
            "`tuple`" => (
                "the answer `Answer::Tuple`".to_owned(),
                "the input grammar reads it back",
            ),
            "`record`" => (
                "the answer `Answer::Record`".to_owned(),
                "the input grammar reads it back",
            ),
            "`map`" => (
                "the answer `Answer::Map`".to_owned(),
                "the input grammar reads it back",
            ),
            "`iterator`" => (
                "the answer `Answer::Iterator`".to_owned(),
                "a display grammar reads it back",
            ),
            "`user-function`" => (
                "the answer `Answer::UserFunction`".to_owned(),
                "a display grammar reads it back",
            ),
            "`program`" => (
                "the answer `Answer::Program`".to_owned(),
                "the input grammar reads it back",
            ),
            "`binary64`" => (
                "the answer `Answer::Binary64Value`".to_owned(),
                "a display grammar reads it back",
            ),
            "`random-stream`" => (
                "the answer `Answer::RandomStream`".to_owned(),
                "a display grammar reads it back",
            ),
            "`polynomial`" => (
                "the answer `Answer::Polynomial`".to_owned(),
                "a display grammar reads it back",
            ),
            "`assumption-scope`" => (
                "the answer `Answer::AssumptionScope`".to_owned(),
                "the input grammar reads it back",
            ),
            "`call`" => (
                "a shape in a term, `TermKind::Call` (`CallClass::Registered`)".to_owned(),
                "the input grammar reads it back",
            ),
            "`piecewise`" => (
                "a shape in a term, `TermKind::Call` (`CallClass::Formal`, `piecewise`)".to_owned(),
                "the input grammar reads it back",
            ),
            "`formal-call`" => (
                "a shape in a term, `TermKind::Call` (`CallClass::Formal`, `derivative` and `substitute`)".to_owned(),
                "the input grammar reads it back",
            ),
            _ => {
                let kind = row[0].replace('`', "");
                let variant = kind[..1].to_uppercase() + &kind[1..];
                (
                    format!("a shape in a term, `TermKind::{variant}`"),
                    "the input grammar reads it back",
                )
            }
        };
        assert_eq!(row[1], level, "{row:?}");
        assert_eq!(row[8], reading, "{row:?}");
        assert_eq!(
            row[10], "[encoding](components/encoding/contract.md)",
            "{row:?}"
        );
        assert_tests_exist(row[7]);
        assert_tests_exist(row[9]);
    }
}

// Verifies the value-kinds, public-enums, root-names, operation-index, and
// command-contract completeness wording invariants together.
#[test]
fn value_kinds_public_enums_root_names_and_completeness_checks_pass() {
    the_dispatch_table_holds_all_operations();
    the_table_of_value_kinds_has_a_row_for_every_answer_variant_and_term_shape();
    assert!(
        CONTRACT.contains("An answer whose completeness is partial or unsolved,"),
        "command contract uses 'partial or unsolved' wording"
    );
    assert!(
        !CONTRACT.contains("An answer whose completeness is unsolved,"),
        "command contract must not contain stale 'completeness is unsolved' wording"
    );
    let root_names_list = include_str!("../../api/root-names.txt");
    let listed_roots: Vec<&str> = root_names_list
        .lines()
        .map(str::trim)
        .filter(|line| !line.is_empty() && !line.starts_with('#'))
        .collect();
    assert!(listed_roots.contains(&"real_roots"));
    assert!(listed_roots.contains(&"real_sets"));
    assert!(listed_roots.contains(&"assumptions"));
    assert!(listed_roots.contains(&"functions"));
    assert!(listed_roots.contains(&"encoding"));
    assert!(listed_roots.contains(&"dependencies"));
    assert!(listed_roots.contains(&"numerical"));
    assert!(listed_roots.contains(&"value"));
    assert!(listed_roots.contains(&"Guarantee"));
    assert_eq!(listed_roots.len(), 45);
    let enums_list = include_str!("../../api/public-enums.txt");
    assert!(
        enums_list
            .lines()
            .any(|line| line.trim() == "Answer src/command.rs")
    );
    assert!(
        enums_list
            .lines()
            .any(|line| line.trim() == "CompiledUnit src/dependencies.rs")
    );
    assert!(
        enums_list
            .lines()
            .any(|line| line.trim() == "Guarantee src/shared.rs")
    );
}

// Checks the value-kinds table, public-enums list, root-names list, and
// dispatch-table operation index invariants together.
#[test]
fn value_kinds_public_enums_and_dispatch_index_checks_pass() {
    value_kinds_public_enums_root_names_and_completeness_checks_pass();
}

// Checks the value-kinds table, public-enums list, root-names list,
// dispatch-table operation index, and fallback-line bounds together.
#[test]
fn value_kinds_public_enums_dispatch_index_and_fallback_bounds_pass() {
    value_kinds_public_enums_root_names_and_completeness_checks_pass();
    a_fallback_line_with_d_nested_frames_fits_its_bound();
}

// Checks the 53 value kinds, all 108 registered operations, updated
// fallback-line bounds (M = 1,180, B = 1,471 <= 65,536), and public API lists.
#[test]
fn dispatch_table_value_kinds_and_fallback_bound_stay_consistent() {
    value_kinds_public_enums_dispatch_index_and_fallback_bounds_pass();
    let rows = table_rows(
        SEMANTICS,
        "| Kind | Level | Component | Line | Condition | Scope | Display | Display tests | Reading | Round-trip tests | Value model and encoding |",
    );
    assert_eq!(rows.len(), 53);
    assert_eq!(OPERATIONS.len(), 108);
    assert_eq!((M, B), (1_180, 1_471));
}

// Verifies the 108-operation dispatch table, 53 value kinds, fallback-line
// bounds (M = 1,180, B = 1,471 <= 65,536), nested category invariants (`ineq` in
// `OPERATIONS`, `CATEGORY_NAMES` disjoint), and public API lists (`real_sets`,
// `Endpoint`).
#[test]
fn dispatch_table_value_kinds_fallback_and_api_lists_updated() {
    dispatch_table_value_kinds_and_fallback_bound_stay_consistent();
    every_nested_category_writes_its_frame_in_the_location();
    let enums_list = include_str!("../../api/public-enums.txt");
    assert!(
        enums_list
            .lines()
            .any(|line| line.trim() == "Endpoint src/real_sets.rs"),
        "Endpoint must be listed in api/public-enums.txt"
    );
}

// Verifies through the public `mgcd` and `mfactor` command entries that both
// exercise `MultivariateRing`, `MonomialOrder`, `PrimeField`, and `number::crt`,
// that `mfactor` delegates to `factor_univariate`, and that `mgcd` never calls
// univariate or multivariate factorization.
#[test]
fn mgcd_and_mfactor_command_entries_exercise_multivariate_foundations() {
    use crate::algebra::{factorization_foundation_counters, multivariate_foundation_counters};

    factorization_foundation_counters::reset();
    multivariate_foundation_counters::reset();
    let mut ctx = context(Limits::new());
    let gcd_req = Request::new("mgcd", "", "(x + 2*y + 1)*(x^2 - y^2)")
        .with_operand("variables", "x, y")
        .with_operand("monomial_order", "lex")
        .with_operand("right", "(x + 2*y + 1)*(x + 3*y - 1)");
    let gcd_out = execute(&gcd_req, &mut ctx);
    let Ok(Settled::Value(Answer::MultivariatePolynomial(gcd_ans))) = gcd_out.result() else {
        panic!("mgcd command must settle to Answer::MultivariatePolynomial");
    };
    assert_eq!(gcd_ans.format_display(&mut ctx).unwrap(), "x + 2*y + 1");
    let mv_gcd = multivariate_foundation_counters::snapshot();
    let fac_gcd = factorization_foundation_counters::snapshot();
    assert!(
        mv_gcd.multivariate_ring >= 1,
        "mgcd must exercise MultivariateRing"
    );
    assert!(
        mv_gcd.monomial_order >= 1,
        "mgcd must exercise MonomialOrder"
    );
    assert!(mv_gcd.prime_field >= 1, "mgcd must exercise PrimeField");
    assert!(mv_gcd.crt >= 1, "mgcd must exercise number::crt");
    assert_eq!(
        mv_gcd.factor_multivariate, 0,
        "mgcd must never invoke factor_multivariate"
    );
    assert_eq!(
        fac_gcd.factor_univariate, 0,
        "mgcd must never invoke factor_univariate"
    );

    factorization_foundation_counters::reset();
    multivariate_foundation_counters::reset();
    let mut ctx = context(Limits::new());
    let fac_req = Request::new("mfactor", "", "(x + 3*y + 1)^2*(x^2 - y^2)")
        .with_operand("variables", "x, y")
        .with_operand("monomial_order", "lex");
    let fac_out = execute(&fac_req, &mut ctx);
    let Ok(Settled::Value(Answer::MultivariateFactorization(fac_ans))) = fac_out.result() else {
        panic!("mfactor command must settle to Answer::MultivariateFactorization");
    };
    assert_eq!(
        fac_ans.format_display(&mut ctx).unwrap(),
        "ring: Q[x,y]; order: lex; coefficient: 1; factors: (x - y)^1, (x + y)^1, (x + 3*y + 1)^2"
    );
    let mv_fac = multivariate_foundation_counters::snapshot();
    let fac_fac = factorization_foundation_counters::snapshot();
    assert!(
        mv_fac.multivariate_ring >= 1,
        "mfactor must exercise MultivariateRing"
    );
    assert!(
        mv_fac.monomial_order >= 1,
        "mfactor must exercise MonomialOrder"
    );
    assert!(mv_fac.prime_field >= 1, "mfactor must exercise PrimeField");
    assert!(mv_fac.crt >= 1, "mfactor must exercise number::crt");
    assert!(
        mv_fac.factor_multivariate >= 1,
        "mfactor must exercise factor_multivariate"
    );
    assert!(
        fac_fac.factor_univariate >= 1,
        "mfactor must delegate to factor_univariate"
    );
}

// Verifies that the public `factor` command entry traverses `PrimeField`,
// the Gauss–Jordan `elimination` skeleton, and `ResidueRing` ($\mathbb{Z}/n$).
#[test]
fn factor_calls_prime_field_elimination_skeleton_and_residue_ring() {
    let before = crate::algebra::factorization_foundation_counters::counts();
    let mut ctx = context(Limits::new());
    let outcome = execute(&Request::new("factor", "x", "x^4 - 10*x^2 + 1"), &mut ctx);
    let after = crate::algebra::factorization_foundation_counters::counts();
    assert!(
        matches!(
            outcome.result(),
            Ok(Settled::Value(Answer::Factorization(_)))
        ),
        "factor command must settle to Answer::Factorization"
    );
    assert!(
        after.0.saturating_sub(before.0) >= 1,
        "expected PrimeField call delta >= 1"
    );
    assert!(
        after.1.saturating_sub(before.1) >= 1,
        "expected elimination skeleton call delta >= 1"
    );
    assert!(
        after.2.saturating_sub(before.2) >= 1,
        "expected ResidueRing call delta >= 1"
    );
}

// Exercises the `Answer::RationalFunction` serialization arm in `src/command/line.rs`
// across unit/non-unit denominators and empty/single/multiple conditions, verifying
// exact 8-field line bytes, `output_used == bytes.len()`, `Storage::ZERO` retained,
// tight `max_output_bytes` and `max_work` boundaries, and cancellation at every
// charge point.
#[test]
fn rational_function_answer_line_serializes_with_exact_limits_and_cancellation() {
    use crate::algebra::RationalFunction;
    use crate::coefficient::Rationals;
    use crate::context::Storage;
    use crate::polynomial::PolynomialRing;
    use crate::syntax::parse;

    let cases: [(&str, &str, &str, &str); 3] = [
        ("x + 1", "1 + x", "true", "unit-denom-empty-cond"),
        (
            "(x + 1)/(x - 1)",
            "(1 + x)/(-1 + x)",
            "-1 + x != 0",
            "single-cond",
        ),
        (
            "((x + 1)/(x - 1))*(x - 11)/(x - 11)",
            "(1 + x)/(-1 + x)",
            "and(-11 + x != 0, -1 + x != 0)",
            "removable-hole-multi-cond",
        ),
    ];

    for (source, expected_text, expected_cond, label) in cases {
        let mut build_ctx = context(Limits::new());
        let ring = PolynomialRing::new(Rationals, "x", &mut build_ctx).unwrap();
        let term = parse(source, &mut build_ctx).unwrap();
        let rf = RationalFunction::from_term(&ring, &term, &mut build_ctx).unwrap();
        let out = outcome(Ok(Settled::Value(Answer::RationalFunction(rf))));

        let probe = CountingProbe::never();
        let mut ctx = observed(Limits::new(), &probe);
        let bytes = serialize(&out, &mut ctx).unwrap();
        let len = bytes.len() as u64;
        let work = ctx.work_used();
        let total_points = probe.polls();
        assert_eq!(ctx.output_used(), len, "{label}: output_used");
        assert_eq!(ctx.retained(), Storage::ZERO, "{label}: retained");
        assert!(total_points > 0, "{label}: expected >0 charge points");

        let expected_line =
            format!("answer\t1\t2\t3\trational-function\t{expected_text}\t{expected_cond}\t-\n");
        assert!(
            bytes.as_slice() == expected_line.as_bytes(),
            "{label}: serialized line mismatch (got len={}, expected len={})",
            bytes.len(),
            expected_line.len()
        );

        // Exact max_output_bytes passes; one less fails with ResourceLimit(OutputBytes).
        let mut exact_out = context(Limits::new().with_max_output_bytes(len));
        let exact_bytes = serialize(&out, &mut exact_out).unwrap();
        assert!(exact_bytes.len() as u64 == len, "{label}: exact output");
        assert_eq!(exact_out.retained(), Storage::ZERO);

        let mut tight_out = context(Limits::new().with_max_output_bytes(len - 1));
        let err = serialize(&out, &mut tight_out).unwrap_err();
        assert_eq!(
            err.kind(),
            ErrorKind::ResourceLimit,
            "{label}: tight output"
        );
        assert_eq!(
            err.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::OutputBytes)
        );
        assert_eq!(tight_out.retained(), Storage::ZERO);

        // Exact max_work passes; one less fails with ResourceLimit(Work).
        let mut exact_work = context(Limits::new().with_max_work(work));
        assert!(
            serialize(&out, &mut exact_work).is_ok(),
            "{label}: exact work"
        );
        assert_eq!(exact_work.retained(), Storage::ZERO);

        let mut tight_work = context(Limits::new().with_max_work(work - 1));
        let err = serialize(&out, &mut tight_work).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::ResourceLimit, "{label}: tight work");
        assert_eq!(
            err.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::Work)
        );
        assert_eq!(tight_work.retained(), Storage::ZERO);

        // Cancellation at every charge point 1..=total_points returns Cancelled with zero leak.
        for k in 1..=total_points {
            let cancel_probe = CountingProbe::after(k - 1);
            let mut c_ctx = observed(Limits::new(), &cancel_probe);
            let c_err = serialize(&out, &mut c_ctx).unwrap_err();
            assert_eq!(c_err.kind(), ErrorKind::Cancelled, "{label}: cancel k={k}");
            assert_eq!(cancel_probe.polls(), k, "{label}: polls k={k}");
            assert_eq!(c_ctx.retained(), Storage::ZERO, "{label}: retained k={k}");
        }
    }
}

// Exercises `QueryAnswer::new`, `QueryAnswer::format_display`, and the
// `Answer::Query` serialization arm in `src/command/line.rs` across `ask`
// (`CONDITION = -`) and `f-ask` (`CONDITION = C`), empty and non-empty scopes,
// verifying exact 8-field line bytes, `output_used == bytes.len()`,
// `Storage::ZERO` retained, tight `max_output_bytes` and `max_work` boundaries,
// and cancellation rollback at every charge point `1..=K`.
#[test]
fn query_answer_line_serializes_with_exact_limits_and_cancellation() {
    use crate::assumptions::Assumptions;
    use crate::context::Storage;
    use crate::{Evidence, Truth};

    // Invariant enforcement in `QueryAnswer::new`.
    for (pair_id, (truth, evidence)) in [
        (Truth::True, Evidence::Unknown),
        (Truth::True, Evidence::NumericEvidence),
        (Truth::False, Evidence::Proved),
        (Truth::Unknown, Evidence::Refuted),
    ]
    .into_iter()
    .enumerate()
    {
        let err = super::QueryAnswer::new(truth, evidence, None, Assumptions::new()).unwrap_err();
        assert_eq!(
            err.kind(),
            ErrorKind::Fault(FaultKind::Internal),
            "invalid pair {pair_id}"
        );
    }

    // Valid numeric-evidence display formatting and exact output charge.
    let numeric = super::QueryAnswer::new(
        Truth::Unknown,
        Evidence::NumericEvidence,
        None,
        Assumptions::new(),
    )
    .unwrap();
    let mut num_ctx = context(Limits::new());
    let num_text = numeric.format_display(&mut num_ctx).unwrap();
    let expected_num = b"unknown; evidence: numeric-evidence";
    assert!(
        num_text.as_bytes() == expected_num,
        "numeric evidence display length got {} expected {}",
        num_text.len(),
        expected_num.len()
    );
    assert_eq!(num_ctx.output_used(), expected_num.len() as u64);
    assert_eq!(num_ctx.retained(), Storage::ZERO);

    struct Case {
        op: &'static str,
        input: &'static str,
        prop: &'static str,
        scope: Option<&'static str>,
        expected: &'static [u8],
    }

    let cases = [
        Case {
            op: "ask",
            input: "x",
            prop: "positive",
            scope: None,
            expected: b"answer\t1\t2\t3\tquery\tunknown; evidence: unknown\t-\t-\n",
        },
        Case {
            op: "ask",
            input: "x",
            prop: "positive",
            scope: Some("x: positive"),
            expected: b"answer\t1\t2\t3\tquery\ttrue; evidence: proved\t-\tx: positive\n",
        },
        Case {
            op: "ask",
            input: "x",
            prop: "positive",
            scope: Some("x: negative"),
            expected: b"answer\t1\t2\t3\tquery\tfalse; evidence: refuted\t-\tx: negative\n",
        },
        Case {
            op: "f-ask",
            input: "log(x)",
            prop: "real",
            scope: None,
            expected: b"answer\t1\t2\t3\tquery\tunknown; evidence: unknown\tx != 0\t-\n",
        },
        Case {
            op: "f-ask",
            input: "log(x)",
            prop: "real",
            scope: Some("x: positive"),
            expected: b"answer\t1\t2\t3\tquery\ttrue; evidence: proved\tx != 0\tx: positive\n",
        },
    ];

    for (case_id, case) in cases.into_iter().enumerate() {
        let mut req = Request::new(case.op, "", case.input).with_operand("property", case.prop);
        if let Some(scope_text) = case.scope {
            req = req.with_operand("scope", scope_text);
        }
        crate::assumptions::reset_query_call_count();
        let mut build_ctx = context(Limits::new());
        let settled = execute(&req, &mut build_ctx).into_result().unwrap();
        assert!(
            crate::assumptions::query_call_count() >= 1,
            "case {case_id}: expected Assumptions::query invocation"
        );
        let Settled::Value(Answer::Query(qa)) = settled else {
            panic!("case {case_id}: expected Answer::Query");
        };
        assert_eq!(qa.evidence().truth(), qa.truth(), "case {case_id}: truth");
        assert_eq!(
            qa.condition().is_some(),
            case.op == "f-ask",
            "case {case_id}: cond"
        );
        assert_eq!(
            qa.scope().is_empty(),
            case.scope.is_none(),
            "case {case_id}: scope"
        );
        let out = outcome(Ok(Settled::Value(Answer::Query(qa))));

        let probe = CountingProbe::never();
        let mut ctx = observed(Limits::new(), &probe);
        let bytes = serialize(&out, &mut ctx).unwrap();
        let len = bytes.len() as u64;
        let work = ctx.work_used();
        let total_points = probe.polls();
        assert_eq!(ctx.output_used(), len, "case {case_id}: output_used");
        assert_eq!(ctx.retained(), Storage::ZERO, "case {case_id}: retained");
        assert!(
            total_points > 0,
            "case {case_id}: expected >0 charge points"
        );
        assert!(
            bytes.as_slice() == case.expected,
            "case {case_id}: byte mismatch (got len={}, expected len={})",
            bytes.len(),
            case.expected.len()
        );

        // Exact max_output_bytes passes; one less fails with ResourceLimit(OutputBytes).
        let mut exact_out = context(Limits::new().with_max_output_bytes(len));
        let exact_bytes = serialize(&out, &mut exact_out).unwrap();
        assert_eq!(
            exact_bytes.len() as u64,
            len,
            "case {case_id}: exact output"
        );
        assert_eq!(
            exact_out.retained(),
            Storage::ZERO,
            "case {case_id}: exact out retained"
        );

        let mut tight_out = context(Limits::new().with_max_output_bytes(len - 1));
        let err = serialize(&out, &mut tight_out).unwrap_err();
        assert_eq!(
            err.kind(),
            ErrorKind::ResourceLimit,
            "case {case_id}: tight output kind"
        );
        assert_eq!(
            err.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::OutputBytes),
            "case {case_id}: tight output field"
        );
        assert_eq!(
            tight_out.retained(),
            Storage::ZERO,
            "case {case_id}: tight out retained"
        );

        // Exact max_work passes; one less fails with ResourceLimit(Work).
        let mut exact_work = context(Limits::new().with_max_work(work));
        assert!(
            serialize(&out, &mut exact_work).is_ok(),
            "case {case_id}: exact work"
        );
        assert_eq!(
            exact_work.retained(),
            Storage::ZERO,
            "case {case_id}: exact work retained"
        );

        let mut tight_work = context(Limits::new().with_max_work(work - 1));
        let err = serialize(&out, &mut tight_work).unwrap_err();
        assert_eq!(
            err.kind(),
            ErrorKind::ResourceLimit,
            "case {case_id}: tight work kind"
        );
        assert_eq!(
            err.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::Work),
            "case {case_id}: tight work field"
        );
        assert_eq!(
            tight_work.retained(),
            Storage::ZERO,
            "case {case_id}: tight work retained"
        );

        // Cancellation at every charge point 1..=total_points returns Cancelled with zero leak.
        for k in 1..=total_points {
            let cancel_probe = CountingProbe::after(k - 1);
            let mut c_ctx = observed(Limits::new(), &cancel_probe);
            let c_err = serialize(&out, &mut c_ctx).unwrap_err();
            assert_eq!(
                c_err.kind(),
                ErrorKind::Cancelled,
                "case {case_id}: cancel k={k}"
            );
            assert_eq!(cancel_probe.polls(), k, "case {case_id}: polls k={k}");
            assert_eq!(
                c_ctx.retained(),
                Storage::ZERO,
                "case {case_id}: retained k={k}"
            );
        }
    }
}

// Exercises `parse_names`, `parse_monomial_order`, all eight multivariate
// commands, `FaultKind::InvalidBinding` + RHS span shifting in `msubs`,
// `FaultKind::OutsideDomain` in `mp-at`, step-5 `Request.variable` validation
// in `mdiff`, and serialization of all four new `Answer` variants at exact
// output/work limits and under cancellation at every charge point.
#[test]
fn multivariate_helpers_commands_and_answer_lines_behave_as_specified() {
    use crate::context::Storage;
    use crate::multivariate::MonomialOrder;

    // 1. `parse_names` positive & negative span checks.
    let mut ctx = context(Limits::new());
    assert!(
        super::multivariate::parse_names("", &mut ctx)
            .unwrap()
            .is_empty()
    );
    assert!(
        super::multivariate::parse_names(" \t\n ", &mut ctx)
            .unwrap()
            .is_empty()
    );
    assert_eq!(
        super::multivariate::parse_names(" x , y , _z1 ", &mut ctx).unwrap(),
        vec!["x", "y", "_z1"]
    );
    for (bad, expected_kind, expected_span) in [
        (",x", FaultKind::Syntax, Span::new(0, 0)),
        ("x,", FaultKind::Syntax, Span::new(2, 2)),
        ("x,,y", FaultKind::Syntax, Span::new(2, 2)),
        ("x, , y", FaultKind::Syntax, Span::new(3, 3)),
        ("1x", FaultKind::Syntax, Span::new(0, 1)),
        ("x, pi", FaultKind::Unsupported, Span::new(3, 5)),
        ("i", FaultKind::Unsupported, Span::new(0, 1)),
        ("undefined", FaultKind::Unsupported, Span::new(0, 9)),
        ("x, y, x", FaultKind::Syntax, Span::new(6, 7)),
    ] {
        let err = super::multivariate::parse_names(bad, &mut ctx).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::Fault(expected_kind), "{bad:?}");
        assert_eq!(err.span(), expected_span, "{bad:?}");
    }

    // 2. `parse_monomial_order` positive & negative span checks.
    assert_eq!(
        super::multivariate::parse_monomial_order("  lex ", &mut ctx).unwrap(),
        MonomialOrder::Lex
    );
    assert_eq!(
        super::multivariate::parse_monomial_order("grlex", &mut ctx).unwrap(),
        MonomialOrder::GradedLex
    );
    assert_eq!(
        super::multivariate::parse_monomial_order("\tgrevlex\n", &mut ctx).unwrap(),
        MonomialOrder::GradedReverseLex
    );
    for (bad, expected_span) in [
        ("", Span::new(0, 0)),
        ("  ", Span::new(2, 2)),
        (" LEX ", Span::new(1, 4)),
        ("block(1)", Span::new(0, 8)),
    ] {
        let err = super::multivariate::parse_monomial_order(bad, &mut ctx).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::Fault(FaultKind::Syntax), "{bad:?}");
        assert_eq!(err.span(), expected_span, "{bad:?}");
    }

    // 3. `mp-at`: value count mismatch -> OutsideDomain, 0-var ring -> 0 values.
    let eval_ok = execute(
        &Request::new("mp-at", "", "x^2 + 2*x*y + 1")
            .with_operand("variables", "x, y")
            .with_operand("monomial_order", "lex")
            .with_operand("value", "3")
            .with_operand("value", "1/2"),
        &mut context(Limits::new()),
    );
    assert_eq!(
        serialize(&eval_ok, &mut context(Limits::new())).unwrap(),
        b"value\t0\t0\t0\t13\n"
    );
    let eval_zero_vars = execute(
        &Request::new("mp-at", "", "5/3")
            .with_operand("variables", "")
            .with_operand("monomial_order", "lex"),
        &mut context(Limits::new()),
    );
    assert_eq!(
        serialize(&eval_zero_vars, &mut context(Limits::new())).unwrap(),
        b"value\t0\t0\t0\t5/3\n"
    );
    let eval_mismatch = execute(
        &Request::new("mp-at", "", "x + y")
            .with_operand("variables", "x, y")
            .with_operand("monomial_order", "lex")
            .with_operand("value", "1"),
        &mut context(Limits::new()),
    )
    .into_result()
    .unwrap_err();
    assert_eq!(
        eval_mismatch.kind(),
        ErrorKind::Fault(FaultKind::OutsideDomain)
    );
    assert_eq!(frames(&eval_mismatch), [("mp-at", 0)]);

    // 4. `msubs`: simultaneous swap, InvalidBinding cases, RHS span shift, UnknownSymbol.
    let swap_out = execute(
        &Request::new("msubs", "", "x^2 + 3*y")
            .with_operand("variables", "x, y")
            .with_operand("monomial_order", "lex")
            .with_operand("binding", "x = y")
            .with_operand("binding", "y = x + 1"),
        &mut context(Limits::new()),
    );
    assert_eq!(
        serialize(&swap_out, &mut context(Limits::new())).unwrap(),
        b"answer\t0\t0\t0\tmultivariate-polynomial\t3*x + y^2 + 3\t-\t-\n"
    );
    for (bad_binding, expected_span) in [
        ("x", Span::new(0, 1)),
        ("x == 1", Span::new(2, 4)),
        ("x != 1", Span::new(2, 4)),
        ("x <= 1", Span::new(2, 4)),
        ("x >= 1", Span::new(2, 4)),
        (" = 1", Span::new(1, 1)),
        ("1x = 1", Span::new(0, 2)),
        ("pi = 1", Span::new(0, 2)),
        ("x =  ", Span::new(5, 5)),
    ] {
        let err = execute(
            &Request::new("msubs", "", "x + y")
                .with_operand("variables", "x, y")
                .with_operand("monomial_order", "lex")
                .with_operand("binding", bad_binding),
            &mut context(Limits::new()),
        )
        .into_result()
        .unwrap_err();
        assert_eq!(
            err.kind(),
            ErrorKind::Fault(FaultKind::InvalidBinding),
            "{bad_binding:?}"
        );
        assert_eq!(err.span(), expected_span, "{bad_binding:?}");
        assert_eq!(frames(&err), [("msubs", 3)], "{bad_binding:?}");
    }
    let dup_err = execute(
        &Request::new("msubs", "", "x + y")
            .with_operand("variables", "x, y")
            .with_operand("monomial_order", "lex")
            .with_operand("binding", "x = 1")
            .with_operand("binding", "  x = 2"),
        &mut context(Limits::new()),
    )
    .into_result()
    .unwrap_err();
    assert_eq!(dup_err.kind(), ErrorKind::Fault(FaultKind::InvalidBinding));
    assert_eq!(dup_err.span(), Span::new(2, 3));
    assert_eq!(frames(&dup_err), [("msubs", 4)]);

    let rhs_div0 = execute(
        &Request::new("msubs", "", "x + y")
            .with_operand("variables", "x, y")
            .with_operand("monomial_order", "lex")
            .with_operand("binding", "x = 1/0"),
        &mut context(Limits::new()),
    )
    .into_result()
    .unwrap_err();
    assert_eq!(rhs_div0.kind(), ErrorKind::Fault(FaultKind::DivisionByZero));
    assert_eq!(rhs_div0.span(), Span::new(4, 7));
    assert_eq!(frames(&rhs_div0), [("msubs", 3)]);

    let unknown_bound = execute(
        &Request::new("msubs", "", "x + y")
            .with_operand("variables", "x, y")
            .with_operand("monomial_order", "lex")
            .with_operand("binding", "z = 1"),
        &mut context(Limits::new()),
    )
    .into_result()
    .unwrap_err();
    assert_eq!(
        unknown_bound.kind(),
        ErrorKind::Fault(FaultKind::UnknownSymbol)
    );
    assert_eq!(frames(&unknown_bound), [("msubs", 3)]);

    // 5. `mdiff`: step-5 variable checks (no frame, no span) & unknown ring variable.
    let bad_var = execute(
        &Request::new("mdiff", "1x", "x^2")
            .with_operand("variables", "x, y")
            .with_operand("monomial_order", "lex"),
        &mut context(Limits::new()),
    )
    .into_result()
    .unwrap_err();
    assert_eq!(bad_var.kind(), ErrorKind::Fault(FaultKind::Syntax));
    assert_eq!(bad_var.span(), None);
    assert!(bad_var.frames().is_empty());

    let reserved_var = execute(
        &Request::new("mdiff", "pi", "x^2")
            .with_operand("variables", "x, y")
            .with_operand("monomial_order", "lex"),
        &mut context(Limits::new()),
    )
    .into_result()
    .unwrap_err();
    assert_eq!(
        reserved_var.kind(),
        ErrorKind::Fault(FaultKind::Unsupported)
    );
    assert_eq!(reserved_var.span(), None);
    assert!(reserved_var.frames().is_empty());

    // Steps 3 and 4 charge 2 + 2 = 4 work units for the two required operands;
    // `max_work = 5` reaches step 5 and fails on `request.variable` ("x", cost 2)
    // without a span or cause frame.
    let step5_work_var = execute(
        &Request::new("mdiff", "x", "x^2")
            .with_operand("variables", "x, y")
            .with_operand("monomial_order", "lex"),
        &mut context(Limits::new().with_max_work(5)),
    )
    .into_result()
    .unwrap_err();
    assert_eq!(step5_work_var.kind(), ErrorKind::ResourceLimit);
    assert_eq!(step5_work_var.span(), None);
    assert!(step5_work_var.frames().is_empty());

    let missing_var = execute(
        &Request::new("mdiff", "z", "x^2 + y")
            .with_operand("variables", "x, y")
            .with_operand("monomial_order", "lex"),
        &mut context(Limits::new()),
    )
    .into_result()
    .unwrap_err();
    assert_eq!(
        missing_var.kind(),
        ErrorKind::Fault(FaultKind::UnknownSymbol)
    );
    assert_eq!(missing_var.span(), None);
    assert!(missing_var.frames().is_empty());

    let missing_before_input = execute(
        &Request::new("mdiff", "z", "1/0")
            .with_operand("variables", "x, y")
            .with_operand("monomial_order", "lex"),
        &mut context(Limits::new()),
    )
    .into_result()
    .unwrap_err();
    assert_eq!(
        missing_before_input.kind(),
        ErrorKind::Fault(FaultKind::UnknownSymbol)
    );
    assert_eq!(missing_before_input.span(), None);
    assert!(missing_before_input.frames().is_empty());

    let mdiff_ok = execute(
        &Request::new("mdiff", "x", "x^3*y + 2*x*y^2 + y")
            .with_operand("variables", "x, y")
            .with_operand("monomial_order", "lex"),
        &mut context(Limits::new()),
    );
    assert_eq!(
        serialize(&mdiff_ok, &mut context(Limits::new())).unwrap(),
        b"answer\t0\t0\t0\tmultivariate-polynomial\t3*x^2*y + 2*y^2\t-\t-\n"
    );

    // 6. All four new `Answer` variants: exact serialized bytes, limits, and cancellation.
    let line_cases: [(Request, &[u8]); 4] = [
        (
            Request::new("poly-ring", "", "")
                .with_operand("variables", "x, y")
                .with_operand("monomial_order", "grevlex"),
            b"answer\t1\t2\t3\tmultivariate-ring\tQ[x,y]; order: grevlex\t-\t-\n",
        ),
        (
            Request::new("mpoly", "", "(x + y)^2")
                .with_operand("variables", "x, y")
                .with_operand("monomial_order", "lex"),
            b"answer\t1\t2\t3\tmultivariate-polynomial\tx^2 + 2*x*y + y^2\t-\t-\n",
        ),
        (
            Request::new("mdiv", "", "x^2*y + x*y^2 + y^2")
                .with_operand("variables", "x, y")
                .with_operand("monomial_order", "lex")
                .with_operand("divisor", "x*y - 1")
                .with_operand("divisor", "y^2 - 1"),
            b"answer\t1\t2\t3\tmultivariate-division\tquotients: [x + y; 1]; remainder: x + y + 1\t-\t-\n",
        ),
        (
            Request::new("mfactor", "", "(x - y)*(x + y)^2")
                .with_operand("variables", "x, y")
                .with_operand("monomial_order", "lex"),
            b"answer\t1\t2\t3\tmultivariate-factorization\tring: Q[x,y]; order: lex; coefficient: 1; factors: (x - y)^1, (x + y)^2\t-\t-\n",
        ),
    ];

    for (case_id, (req, expected)) in line_cases.into_iter().enumerate() {
        let req = req
            .with_input_version(1)
            .with_context_version(2)
            .with_settings_version(3);
        let out = execute(&req, &mut context(Limits::new()));
        assert!(out.result().is_ok(), "case {case_id}");
        let probe = CountingProbe::never();
        let mut s_ctx = observed(Limits::new(), &probe);
        let bytes = serialize(&out, &mut s_ctx).unwrap();
        let len = bytes.len() as u64;
        let work = s_ctx.work_used();
        let total_points = probe.polls();
        assert_eq!(bytes.as_slice(), expected, "case {case_id}");
        assert_eq!(s_ctx.output_used(), len, "case {case_id}: output_used");
        assert_eq!(s_ctx.retained(), Storage::ZERO, "case {case_id}: retained");

        let mut exact_out = context(Limits::new().with_max_output_bytes(len));
        assert_eq!(serialize(&out, &mut exact_out).unwrap(), expected);
        let mut tight_out = context(Limits::new().with_max_output_bytes(len - 1));
        let err = serialize(&out, &mut tight_out).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::ResourceLimit);
        assert_eq!(
            err.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::OutputBytes)
        );
        assert_eq!(tight_out.retained(), Storage::ZERO);

        let mut exact_work = context(Limits::new().with_max_work(work));
        assert_eq!(serialize(&out, &mut exact_work).unwrap(), expected);
        let mut tight_work = context(Limits::new().with_max_work(work - 1));
        let err = serialize(&out, &mut tight_work).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::ResourceLimit);
        assert_eq!(
            err.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::Work)
        );
        assert_eq!(tight_work.retained(), Storage::ZERO);

        for k in 1..=total_points {
            let cancel_probe = CountingProbe::after(k - 1);
            let mut c_ctx = observed(Limits::new(), &cancel_probe);
            let c_err = serialize(&out, &mut c_ctx).unwrap_err();
            assert_eq!(c_err.kind(), ErrorKind::Cancelled);
            assert_eq!(cancel_probe.polls(), k);
            assert_eq!(c_ctx.retained(), Storage::ZERO);
        }
    }
}

// Verifies through the public `f-diff` command entry that symbolic
// differentiation exercises all eleven registered function derivative/region
// slots without invoking scoped refinement, and checks `f-diff` order/variable
// validation and `rat-diff` command dispatch and serialization.
#[test]
fn f_diff_command_entry_exercises_registry_derivative_slots() {
    let cases: [(Option<&str>, &str, &str); 11] = [
        (None, "sin(x)", "cos(x)"),
        (None, "cos(x)", "-sin(x)"),
        (None, "tan(x)", "cos(x)^(-2)"),
        (
            Some("x: real"),
            "asin(x)",
            "piecewise(and(x < 1, x > -1), sqrt(1 - x^2)^(-1), derivative(asin(x), x, 1))",
        ),
        (
            Some("x: real"),
            "acos(x)",
            "piecewise(and(x < 1, x > -1), -sqrt(1 - x^2)^(-1), derivative(acos(x), x, 1))",
        ),
        (Some("x: real"), "atan(x)", "(1 + x^2)^(-1)"),
        (None, "exp(x)", "exp(x)"),
        (Some("x: positive"), "log(x)", "x^(-1)"),
        (Some("x: positive"), "sqrt(x)", "1/2*sqrt(x)^(-1)"),
        (Some("x: positive"), "rootn(x, 3)", "1/3*rootn(x, 3)^(-2)"),
        (Some("x: positive"), "abs(x)", "1"),
    ];

    crate::functions::reset_differentiate_counters();
    crate::functions::reset_refine_counters();

    for (idx, (scope, input, expected_display)) in cases.iter().enumerate() {
        let mut req = Request::new("f-diff", "x", input);
        if let Some(scope_text) = scope {
            req = req.with_operand("scope", scope_text);
        }
        let mut c = context(Limits::new());
        let out = execute(&req, &mut c);
        let fv = match out.result() {
            Ok(Settled::Value(Answer::FunctionValue(fv))) => fv,
            other => panic!("case {idx} ({input}) expected FunctionValue, got {other:?}"),
        };
        assert_eq!(
            fv.display(&mut context(Limits::new())).unwrap(),
            *expected_display,
            "display mismatch at case {idx} ({input})"
        );
    }

    let counts = crate::functions::differentiate_registry_slot_counts();
    for (slot, &hits) in counts.iter().enumerate() {
        assert!(
            hits >= 1,
            "expected at least one registry derivative slot read for slot={slot}, counts={counts:?}"
        );
    }
    assert_eq!(crate::functions::refine_registry_items_count(), 0);
    assert_eq!(crate::functions::refine_registry_identity_count(), 0);
    assert_eq!(crate::functions::refine_assumptions_query_count(), 0);

    // `f-diff` optional `order` handling: 0, compound integer `1 + 1`, invalid
    // orders -> Fault(OutsideDomain) framed at order operand, and exponent limits.
    let zero_out = execute(
        &Request::new("f-diff", "x", "sin(x + 2*pi)").with_operand("order", "0"),
        &mut context(Limits::new()),
    );
    assert_eq!(
        serialize(&zero_out, &mut context(Limits::new())).unwrap(),
        b"answer\t0\t0\t0\tfunction-value\tsin(2*pi + x)\ttrue\t-\n"
    );

    let second_out = execute(
        &Request::new("f-diff", "x", "sin(x)").with_operand("order", "1 + 1"),
        &mut context(Limits::new()),
    );
    assert_eq!(
        serialize(&second_out, &mut context(Limits::new())).unwrap(),
        b"answer\t0\t0\t0\tfunction-value\t-sin(x)\ttrue\t-\n"
    );

    for bad_order in [
        "-1",
        "1/2",
        "-3/2",
        "x",
        "pi",
        "i",
        "sin(1)",
        "x + 1",
        "piecewise(x > 0, 1, 2)",
    ] {
        let req = Request::new("f-diff", "x", "x^2")
            .with_operand("scope", "x: real")
            .with_operand("order", bad_order);
        let err = execute(&req, &mut context(Limits::new()))
            .into_result()
            .unwrap_err();
        assert_eq!(
            err.kind(),
            ErrorKind::Fault(FaultKind::OutsideDomain),
            "bad order {bad_order:?}"
        );
        assert_eq!(err.span(), None, "bad order {bad_order:?}");
        assert_eq!(
            err.frames(),
            &[CauseFrame::new("f-diff", 2)],
            "bad order {bad_order:?}"
        );
    }

    // Condition text in `order` (read with start symbol `input`) fails with Syntax at order index.
    let cond_order = execute(
        &Request::new("f-diff", "x", "x^2")
            .with_operand("scope", "x: real")
            .with_operand("order", "x > 0"),
        &mut context(Limits::new()),
    )
    .into_result()
    .unwrap_err();
    assert_eq!(cond_order.kind(), ErrorKind::Fault(FaultKind::Syntax));
    assert_eq!(cond_order.frames(), &[CauseFrame::new("f-diff", 2)]);

    // Order > max_exponent -> ResourceLimit(Exponent) with Required(k) and frame.
    let over_exp = execute(
        &Request::new("f-diff", "x", "x^2").with_operand("order", "5"),
        &mut context(Limits::new().with_max_exponent(4)),
    )
    .into_result()
    .unwrap_err();
    assert_eq!(over_exp.kind(), ErrorKind::ResourceLimit);
    assert_eq!(over_exp.span(), None);
    assert_eq!(over_exp.frames(), &[CauseFrame::new("f-diff", 1)]);
    let exceeded = over_exp.exceeded().unwrap();
    assert_eq!(exceeded.id(), &LimitId::Field(LimitField::Exponent));
    assert_eq!(exceeded.allowed(), 4);
    assert_eq!(exceeded.amount(), LimitAmount::Required(5));

    // Order > u64::MAX -> ResourceLimit(Exponent) with Bound(u64::MAX) even when max_exponent = u64::MAX.
    let over_u64 = execute(
        &Request::new("f-diff", "x", "x^2").with_operand("order", "2^100"),
        &mut context(Limits::new().with_max_exponent(u64::MAX)),
    )
    .into_result()
    .unwrap_err();
    assert_eq!(over_u64.kind(), ErrorKind::ResourceLimit);
    assert_eq!(over_u64.span(), None);
    assert_eq!(over_u64.frames(), &[CauseFrame::new("f-diff", 1)]);
    let exceeded = over_u64.exceeded().unwrap();
    assert_eq!(exceeded.id(), &LimitId::Field(LimitField::Exponent));
    assert_eq!(exceeded.allowed(), u64::MAX);
    assert_eq!(exceeded.amount(), LimitAmount::Bound(u64::MAX));

    // Step-5 variable validation for `f-diff` and `rat-diff` (no span, no frame).
    for op in ["f-diff", "rat-diff"] {
        let bad_var = execute(&Request::new(op, "1x", "x"), &mut context(Limits::new()))
            .into_result()
            .unwrap_err();
        assert_eq!(bad_var.kind(), ErrorKind::Fault(FaultKind::Syntax), "{op}");
        assert_eq!(bad_var.span(), None, "{op}");
        assert!(bad_var.frames().is_empty(), "{op}");

        let reserved_var = execute(&Request::new(op, "pi", "x"), &mut context(Limits::new()))
            .into_result()
            .unwrap_err();
        assert_eq!(
            reserved_var.kind(),
            ErrorKind::Fault(FaultKind::Unsupported),
            "{op}"
        );
        assert_eq!(reserved_var.span(), None, "{op}");
        assert!(reserved_var.frames().is_empty(), "{op}");
    }

    // `rat-diff` executes with `Signature::INPUT_ONLY`, preserves removable holes,
    // and serializes as `rational-function`.
    let rat_out = execute(
        &Request::new("rat-diff", "x", "(x^2 - 1)/(x - 1)"),
        &mut context(Limits::new()),
    );
    assert_eq!(
        serialize(&rat_out, &mut context(Limits::new())).unwrap(),
        b"answer\t0\t0\t0\trational-function\t1\t-1 + x != 0\t-\n"
    );

    let rat_extra_role = execute(
        &Request::new("rat-diff", "x", "1/x").with_operand("order", "1"),
        &mut context(Limits::new()),
    )
    .into_result()
    .unwrap_err();
    assert_eq!(
        rat_extra_role.kind(),
        ErrorKind::Fault(FaultKind::Unsupported)
    );
    assert_eq!(rat_extra_role.frames(), &[CauseFrame::new("rat-diff", 1)]);
}

// Verifies through the public `f-series` command entry that Taylor/Laurent
// series expansion exercises all eleven registered function expansion slots
// and the `tan` pole-expansion slot without invoking scoped refinement, checks
// `docs/architecture.md` Function registry row lists `f-series`, and verifies
// `f-series` center, order, and step-5 variable validation.
#[test]
fn f_series_command_entry_exercises_registry_expansion_and_pole_slots() {
    type Case<'a> = (Option<&'a str>, &'a str, &'a str, &'a str, &'a str);
    let cases: [Case<'_>; 12] = [
        (
            None,
            "sin(x)",
            "0",
            "4",
            "series(x, center: 0, order: 4; coefficients: [1: 1, 3: -1/6]; O((x-(0))^4))",
        ),
        (
            None,
            "cos(x)",
            "0",
            "4",
            "series(x, center: 0, order: 4; coefficients: [0: 1, 2: -1/2]; O((x-(0))^4))",
        ),
        (
            None,
            "tan(x)",
            "0",
            "4",
            "series(x, center: 0, order: 4; coefficients: [1: 1, 3: 1/3]; O((x-(0))^4))",
        ),
        (
            None,
            "tan(x)",
            "pi/2",
            "3",
            "series(x, center: 1/2*pi, order: 3; coefficients: [-1: -1, 1: 1/3]; O((x-(1/2*pi))^3))",
        ),
        (
            Some("x: real"),
            "asin(x)",
            "0",
            "4",
            "series(x, center: 0, order: 4; coefficients: [1: 1, 3: 1/6]; O((x-(0))^4))",
        ),
        (
            Some("x: real"),
            "acos(x)",
            "0",
            "4",
            "series(x, center: 0, order: 4; coefficients: [0: 1/2*pi, 1: -1, 3: -1/6]; O((x-(0))^4))",
        ),
        (
            Some("x: real"),
            "atan(x)",
            "0",
            "4",
            "series(x, center: 0, order: 4; coefficients: [1: 1, 3: -1/3]; O((x-(0))^4))",
        ),
        (
            None,
            "exp(x)",
            "0",
            "4",
            "series(x, center: 0, order: 4; coefficients: [0: 1, 1: 1, 2: 1/2, 3: 1/6]; O((x-(0))^4))",
        ),
        (
            None,
            "log(x)",
            "1",
            "4",
            "series(x, center: 1, order: 4; coefficients: [1: 1, 2: -1/2, 3: 1/3]; O((x-(1))^4))",
        ),
        (
            None,
            "sqrt(x)",
            "4",
            "3",
            "series(x, center: 4, order: 3; coefficients: [0: 2, 1: 1/4, 2: -1/64]; O((x-(4))^3))",
        ),
        (
            None,
            "rootn(x, 3)",
            "8",
            "3",
            "series(x, center: 8, order: 3; coefficients: [0: 2, 1: 1/12, 2: -1/288]; O((x-(8))^3))",
        ),
        (
            Some("x: real"),
            "abs(x)",
            "1",
            "3",
            "series(x, center: 1, order: 3; coefficients: [0: 1, 1: 1]; O((x-(1))^3))",
        ),
    ];

    crate::functions::reset_series_counters();
    crate::functions::reset_refine_counters();

    for (idx, (scope, input, center_src, order_src, expected_display)) in cases.iter().enumerate() {
        let mut req = Request::new("f-series", "x", input)
            .with_operand("center", center_src)
            .with_operand("order", order_src);
        if let Some(scope_text) = scope {
            req = req.with_operand("scope", scope_text);
        }
        let mut c = context(Limits::new());
        let out = execute(&req, &mut c);
        let expansion = match out.result() {
            Ok(Settled::Value(Answer::Series(expansion))) => expansion,
            other => panic!("case {idx} ({input}) expected Answer::Series, got {other:?}"),
        };
        assert!(expansion.is_evaluated(), "case {idx} ({input})");
        assert_eq!(
            expansion.display(&mut context(Limits::new())).unwrap(),
            *expected_display,
            "display mismatch at case {idx} ({input})"
        );
    }

    let exp_counts = crate::functions::series_registry_expansion_counts();
    for (slot, &hits) in exp_counts.iter().enumerate() {
        assert!(
            hits >= 1,
            "expected >=1 expansion slot read for slot={slot}, counts={exp_counts:?}"
        );
    }
    let pole_counts = crate::functions::series_registry_pole_counts();
    assert!(
        pole_counts[2] >= 1,
        "expected >=1 tan pole slot read, counts={pole_counts:?}"
    );
    assert_eq!(crate::functions::refine_registry_items_count(), 0);
    assert_eq!(crate::functions::refine_registry_identity_count(), 0);
    assert_eq!(crate::functions::refine_assumptions_query_count(), 0);

    // `docs/architecture.md` Function registry row lists `f-series`.
    let arch = include_str!("../../docs/architecture.md");
    let reg_row = arch
        .lines()
        .find(|line| line.starts_with("| Function registry:"))
        .expect("Function registry row in docs/architecture.md");
    assert!(
        reg_row.contains("`f-series`"),
        "Function registry row must list `f-series`: {reg_row}"
    );

    // `center` with free symbol -> Fault(UnknownSymbol) framed at center operand.
    let free_center = execute(
        &Request::new("f-series", "x", "sin(x)")
            .with_operand("scope", "x: real")
            .with_operand("center", "a + 1")
            .with_operand("order", "3"),
        &mut context(Limits::new()),
    )
    .into_result()
    .unwrap_err();
    assert_eq!(
        free_center.kind(),
        ErrorKind::Fault(FaultKind::UnknownSymbol)
    );
    assert_eq!(free_center.span(), None);
    assert_eq!(free_center.frames(), &[CauseFrame::new("f-series", 2)]);

    // Condition text in `center` -> Fault(Syntax) framed at center operand.
    let cond_center = execute(
        &Request::new("f-series", "x", "sin(x)")
            .with_operand("center", "x > 0")
            .with_operand("order", "3"),
        &mut context(Limits::new()),
    )
    .into_result()
    .unwrap_err();
    assert_eq!(cond_center.kind(), ErrorKind::Fault(FaultKind::Syntax));
    assert_eq!(cond_center.frames(), &[CauseFrame::new("f-series", 1)]);

    // Invalid `order` values -> Fault(OutsideDomain) framed at order operand.
    for bad_order in ["-1", "1/2", "-3/2", "x", "pi", "i", "sin(1)"] {
        let req = Request::new("f-series", "x", "sin(x)")
            .with_operand("center", "0")
            .with_operand("order", bad_order);
        let err = execute(&req, &mut context(Limits::new()))
            .into_result()
            .unwrap_err();
        assert_eq!(
            err.kind(),
            ErrorKind::Fault(FaultKind::OutsideDomain),
            "bad order {bad_order:?}"
        );
        assert_eq!(err.span(), None, "bad order {bad_order:?}");
        assert_eq!(
            err.frames(),
            &[CauseFrame::new("f-series", 2)],
            "bad order {bad_order:?}"
        );
    }

    // Condition text in `order` -> Fault(Syntax) framed at order operand.
    let cond_order = execute(
        &Request::new("f-series", "x", "sin(x)")
            .with_operand("center", "0")
            .with_operand("order", "x > 0"),
        &mut context(Limits::new()),
    )
    .into_result()
    .unwrap_err();
    assert_eq!(cond_order.kind(), ErrorKind::Fault(FaultKind::Syntax));
    assert_eq!(cond_order.frames(), &[CauseFrame::new("f-series", 2)]);

    // Order > max_exponent -> ResourceLimit(Exponent) framed at order operand.
    let over_exp = execute(
        &Request::new("f-series", "x", "sin(x)")
            .with_operand("center", "0")
            .with_operand("order", "5"),
        &mut context(Limits::new().with_max_exponent(4)),
    )
    .into_result()
    .unwrap_err();
    assert_eq!(over_exp.kind(), ErrorKind::ResourceLimit);
    assert_eq!(over_exp.span(), None);
    assert_eq!(over_exp.frames(), &[CauseFrame::new("f-series", 2)]);
    let exceeded = over_exp.exceeded().unwrap();
    assert_eq!(exceeded.id(), &LimitId::Field(LimitField::Exponent));
    assert_eq!(exceeded.allowed(), 4);
    assert_eq!(exceeded.amount(), LimitAmount::Required(5));

    // Order > MAX_SERIES_POWER (even with max_exponent = u64::MAX) -> ResourceLimit(Exponent) at order operand.
    let over_width = execute(
        &Request::new("f-series", "x", "sin(x)")
            .with_operand("center", "0")
            .with_operand("order", "2^100"),
        &mut context(Limits::new().with_max_exponent(u64::MAX)),
    )
    .into_result()
    .unwrap_err();
    assert_eq!(over_width.kind(), ErrorKind::ResourceLimit);
    assert_eq!(over_width.span(), None);
    assert_eq!(over_width.frames(), &[CauseFrame::new("f-series", 2)]);
    let exceeded = over_width.exceeded().unwrap();
    assert_eq!(exceeded.id(), &LimitId::Field(LimitField::Exponent));
    assert_eq!(exceeded.allowed(), crate::functions::MAX_SERIES_POWER);
    assert_eq!(exceeded.amount(), LimitAmount::Bound(u64::MAX));

    // Step-5 variable validation for `f-series` (no span, no frame).
    let bad_var = execute(
        &Request::new("f-series", "1x", "sin(x)")
            .with_operand("center", "0")
            .with_operand("order", "3"),
        &mut context(Limits::new()),
    )
    .into_result()
    .unwrap_err();
    assert_eq!(bad_var.kind(), ErrorKind::Fault(FaultKind::Syntax));
    assert_eq!(bad_var.span(), None);
    assert!(bad_var.frames().is_empty());

    let reserved_var = execute(
        &Request::new("f-series", "pi", "sin(x)")
            .with_operand("center", "0")
            .with_operand("order", "3"),
        &mut context(Limits::new()),
    )
    .into_result()
    .unwrap_err();
    assert_eq!(
        reserved_var.kind(),
        ErrorKind::Fault(FaultKind::Unsupported)
    );
    assert_eq!(reserved_var.span(), None);
    assert!(reserved_var.frames().is_empty());
}

// Exercises `Answer::Series` serialization across evaluated, `order == 0`,
// and unevaluated expansions with and without condition/scope, verifying exact
// per-byte `output_used == line.len()`, tight `max_output_bytes` rejection at
// `len - 1`, and cancellation rollback at every charge point `1..=K`.
#[test]
fn series_answer_line_serializes_with_exact_limits_and_cancellation() {
    use crate::context::Storage;

    struct Case {
        input: &'static str,
        center: &'static str,
        order: &'static str,
        scope: Option<&'static str>,
        expected: &'static [u8],
    }

    let cases = [
        Case {
            input: "sin(x)",
            center: "0",
            order: "4",
            scope: None,
            expected: b"answer\t1\t2\t3\tseries\tseries(x, center: 0, order: 4; coefficients: [1: 1, 3: -1/6]; O((x-(0))^4))\ttrue\t-\n",
        },
        Case {
            input: "sin(x)",
            center: "0",
            order: "0",
            scope: None,
            expected: b"answer\t1\t2\t3\tseries\tseries(x, center: 0, order: 0; coefficients: []; O((x-(0))^0))\ttrue\t-\n",
        },
        Case {
            input: "log(x)",
            center: "0",
            order: "4",
            scope: Some("x: real"),
            expected: b"answer\t1\t2\t3\tseries\tseries(x, center: 0, order: 4; unevaluated)\tx != 0\tx: real\n",
        },
        Case {
            input: "1/sin(x)",
            center: "0",
            order: "4",
            scope: None,
            expected: b"answer\t1\t2\t3\tseries\tseries(x, center: 0, order: 4; coefficients: [-1: 1, 1: 1/6, 3: 7/360]; O((x-(0))^4))\ttrue\t-\n",
        },
        Case {
            input: "tan(x)",
            center: "pi/2",
            order: "4",
            scope: Some("x: real"),
            expected: b"answer\t1\t2\t3\tseries\tseries(x, center: 1/2*pi, order: 4; coefficients: [-1: -1, 1: 1/3, 3: 1/45]; O((x-(1/2*pi))^4))\tcos(x) != 0\tx: real\n",
        },
    ];

    for (case_id, case) in cases.into_iter().enumerate() {
        let mut req = Request::new("f-series", "x", case.input)
            .with_operand("center", case.center)
            .with_operand("order", case.order);
        if let Some(scope_text) = case.scope {
            req = req.with_operand("scope", scope_text);
        }
        let settled = execute(&req, &mut context(Limits::new()))
            .into_result()
            .unwrap();
        let Settled::Value(Answer::Series(expansion)) = settled else {
            panic!("case {case_id}: expected Answer::Series");
        };
        let out = outcome(Ok(Settled::Value(Answer::Series(expansion))));

        let probe = CountingProbe::never();
        let mut ctx = observed(Limits::new(), &probe);
        let bytes = serialize(&out, &mut ctx).unwrap();
        let len = bytes.len() as u64;
        let total_points = probe.polls();
        assert_eq!(ctx.output_used(), len, "case {case_id}: output_used");
        assert_eq!(ctx.retained(), Storage::ZERO, "case {case_id}: retained");
        assert!(total_points > 0, "case {case_id}: expected >0 polls");
        assert_eq!(
            bytes.as_slice(),
            case.expected,
            "case {case_id}: serialized line mismatch"
        );

        let mut exact_ctx = context(Limits::new().with_max_output_bytes(len));
        let exact_bytes = serialize(&out, &mut exact_ctx).unwrap();
        assert_eq!(exact_bytes.len() as u64, len, "case {case_id}: exact len");
        assert_eq!(exact_ctx.output_used(), len, "case {case_id}: exact used");
        assert_eq!(exact_ctx.retained(), Storage::ZERO);

        let mut tight_ctx = context(Limits::new().with_max_output_bytes(len - 1));
        let err = serialize(&out, &mut tight_ctx).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::ResourceLimit, "case {case_id}");
        assert_eq!(
            err.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::OutputBytes),
            "case {case_id}"
        );
        assert_eq!(tight_ctx.retained(), Storage::ZERO);

        for k in 1..=total_points {
            let cancel_probe = CountingProbe::after(k - 1);
            let mut c_ctx = observed(Limits::new(), &cancel_probe);
            let c_err = serialize(&out, &mut c_ctx).unwrap_err();
            assert_eq!(
                c_err.kind(),
                ErrorKind::Cancelled,
                "case {case_id}: cancel k={k}"
            );
            assert_eq!(cancel_probe.polls(), k, "case {case_id}: polls k={k}");
            assert_eq!(c_ctx.retained(), Storage::ZERO);
        }
    }
}

/// Checks `Error::Display`, `ErrorClass::Input`, `command::serialize`
/// error-line output, and that the serialized outcome is an `Err` of a fault
/// of class `Input` (which `src/main.rs` maps to exit status 1 and Table 1 of
/// the command entry maps to `failed`).
fn assert_input_fault_display_line_and_exit_status(fault: FaultKind, expected_name: &str) {
    let unspanned = Error::new(fault, None, "fault detail");
    assert_eq!(unspanned.kind(), ErrorKind::Fault(fault));
    assert_eq!(fault.class(), ErrorClass::Input);
    assert_eq!(unspanned.kind().class(), ErrorClass::Input);
    assert!(unspanned.exceeded().is_none());
    assert_eq!(unspanned.to_string(), unspanned.message());

    let spanned = Error::new(fault, Span::new(2, 5), "fault detail");
    assert_eq!(
        spanned.to_string(),
        format!("{} at bytes 2..5", spanned.message())
    );

    let out = outcome(Err(spanned));
    let mut ctx = context(Limits::new());
    let bytes = serialize(&out, &mut ctx).unwrap();
    assert_eq!(ctx.output_used(), bytes.len() as u64);
    assert!(bytes.len() as u64 <= B);
    let text = String::from_utf8(bytes).unwrap();
    assert_eq!(
        text,
        format!("error\t1\t2\t3\t{expected_name}\t2..5\t-\t-\t-\t-\tfault detail\n")
    );
    let fields = fields_of(&text);
    assert_eq!(fields.len(), 11);
    assert_eq!(fields[0], "error");
    assert_eq!(fields[4], expected_name);
    assert_eq!(fields[5], "2..5");

    // `src/main.rs` (`respond`/`status_of`) maps every `Err` outcome to exit
    // status 1, and Table 1 of the command entry maps every `Fault(_)` to
    // terminal state `failed`.
    assert!(out.result().is_err());
}

#[test]
fn stale_environment_display_error_line_and_exit_status() {
    assert_input_fault_display_line_and_exit_status(
        FaultKind::StaleEnvironment,
        "StaleEnvironment",
    );
}

#[test]
fn dimension_mismatch_display_error_line_and_exit_status() {
    assert_input_fault_display_line_and_exit_status(
        FaultKind::DimensionMismatch,
        "DimensionMismatch",
    );
}

#[test]
fn invalid_encoding_display_error_line_and_exit_status() {
    assert_input_fault_display_line_and_exit_status(FaultKind::InvalidEncoding, "InvalidEncoding");
}

#[test]
fn verification_failure_display_error_line_and_exit_status() {
    assert_input_fault_display_line_and_exit_status(
        FaultKind::VerificationFailure,
        "VerificationFailure",
    );
}

#[test]
fn guarantee_exact_displays_as_exact() {
    let value = Guarantee::Exact;
    let keyword = guarantee_keyword(value);
    assert_eq!(keyword, "exact");
    assert!(keyword.bytes().all(|b| b.is_ascii_lowercase()));
}

#[test]
fn guarantee_certified_displays_as_certified() {
    let value = Guarantee::Certified;
    let keyword = guarantee_keyword(value);
    assert_eq!(keyword, "certified");
    assert!(keyword.bytes().all(|b| b.is_ascii_lowercase()));
}

#[test]
fn guarantee_estimated_displays_as_estimated() {
    let value = Guarantee::Estimated;
    let keyword = guarantee_keyword(value);
    assert_eq!(keyword, "estimated");
    assert!(keyword.bytes().all(|b| b.is_ascii_lowercase()));
}

#[test]
fn guarantee_heuristic_displays_as_heuristic() {
    let value = Guarantee::Heuristic;
    let keyword = guarantee_keyword(value);
    assert_eq!(keyword, "heuristic");
    assert!(keyword.bytes().all(|b| b.is_ascii_lowercase()));
}

#[test]
fn field9_pure_integer_matches_all_24_worked_examples() {
    use super::numerical::{compute_real_component_decimal, midpoint_significant_digits};
    use crate::number::{Integer, Rational};

    assert_eq!(midpoint_significant_digits(1), 1);
    assert_eq!(midpoint_significant_digits(30), 9);
    assert_eq!(midpoint_significant_digits(40), 12);
    assert_eq!(midpoint_significant_digits(53), 15);
    assert_eq!(midpoint_significant_digits(4096), 1233);

    fn q_str(num: &str, den: &str) -> Rational {
        let mut c = context(Limits::new().with_max_work(10_000_000));
        let n = crate::syntax::parse(num, &mut c)
            .unwrap()
            .as_number()
            .unwrap()
            .numerator()
            .clone();
        let d = crate::syntax::parse(den, &mut c)
            .unwrap()
            .as_number()
            .unwrap()
            .numerator()
            .clone();
        Rational::new(n, d, &mut c).unwrap()
    }

    fn q_pow2(num: i128, shift: usize) -> Rational {
        let mut c = context(Limits::new().with_max_work(10_000_000));
        let n = if num >= 0 {
            let hi = (num >> 64) as u64;
            let lo = num as u64;
            let mut v = Integer::from(hi);
            v = v.shl_bits(64);
            v.add(&Integer::from(lo), &mut c).unwrap()
        } else {
            let mag = (-num) as u128;
            let hi = (mag >> 64) as u64;
            let lo = mag as u64;
            let mut v = Integer::from(hi);
            v = v.shl_bits(64);
            v.add(&Integer::from(lo), &mut c).unwrap().negated()
        };
        let d = Integer::from(1_u64).shl_bits(shift);
        Rational::new(n, d, &mut c).unwrap()
    }

    fn q_expr(expr: &str) -> Rational {
        let mut c = context(
            Limits::new()
                .with_max_work(10_000_000)
                .with_max_integer_bits(4096),
        );
        crate::syntax::parse(expr, &mut c)
            .unwrap()
            .as_number()
            .unwrap()
            .clone()
    }

    let real_cases: [(&str, Rational, Rational, u64, &str); 22] = [
        ("E01", q_str("3", "2"), q_str("3", "2"), 15, "1.5 +/- 0"),
        (
            "E02",
            q_pow2(6_369_051_672_525_772, 52),
            q_pow2(6_369_051_672_525_773, 52),
            15,
            "1.4142135623731 +/- 5.1e-15",
        ),
        (
            "E03",
            q_pow2(3_373_259_426, 30),
            q_pow2(3_373_259_427, 30),
            9,
            "3.14159265 +/- 4.4e-9",
        ),
        (
            "E04",
            q_pow2(-762_123_384_786, 40),
            q_pow2(-762_123_384_785, 40),
            12,
            "-0.69314718056 +/- 8e-13",
        ),
        ("E05", q_str("0", "1"), q_str("0", "1"), 15, "0 +/- 0"),
        ("E06", q_str("-1", "1"), q_str("2", "1"), 10, "0.5 +/- 1.5"),
        ("E07", q_expr("-1"), q_expr("1 + 1/10^20"), 15, "0 +/- 1.1"),
        (
            "E08",
            q_expr("(10^12 - 1)/10^62"),
            q_expr("(10^12 + 1)/10^62"),
            10,
            "1e-50 +/- 1e-62",
        ),
        (
            "E09",
            q_expr("-(10^12 + 1)*10^38"),
            q_expr("-(10^12 - 1)*10^38"),
            10,
            "-1e+50 +/- 1e+38",
        ),
        (
            "E10",
            q_str("1", "1"),
            q_str("1000", "1"),
            6,
            "500.5 +/- 500",
        ),
        (
            "E11",
            q_str("1", "3"),
            q_str("1", "3"),
            6,
            "0.333333 +/- 3.4e-7",
        ),
        (
            "E12",
            q_str("99996", "10000"),
            q_str("99998", "10000"),
            4,
            "10 +/- 0.0004",
        ),
        (
            "E13",
            q_str("12345", "10000"),
            q_str("12345", "10000"),
            4,
            "1.234 +/- 0.0005",
        ),
        (
            "E14",
            q_str("12355", "10000"),
            q_str("12355", "10000"),
            4,
            "1.236 +/- 0.0005",
        ),
        (
            "E15a",
            q_expr("1 - 995/10^12"),
            q_expr("1 + 995/10^12"),
            10,
            "1 +/- 1e-9",
        ),
        ("E16a", q_expr("-1"), q_expr("1 + 4/10000"), 4, "0 +/- 1.1"),
        (
            "E16b",
            q_expr("-1"),
            q_expr("1 + 5/10000"),
            4,
            "0.00025 +/- 1.1",
        ),
        ("E18", q_str("-1", "3"), q_str("1", "3"), 6, "0 +/- 0.34"),
        (
            "E19",
            q_str("1", "10000"),
            q_str("1", "10000"),
            4,
            "0.0001 +/- 0",
        ),
        (
            "E20",
            q_str("1", "100000"),
            q_str("1", "100000"),
            4,
            "1e-5 +/- 0",
        ),
        (
            "E21",
            q_str("1000000", "1"),
            q_str("1000000", "1"),
            4,
            "1000000 +/- 0",
        ),
        (
            "E22",
            q_str("10000000", "1"),
            q_str("10000000", "1"),
            4,
            "1e+7 +/- 0",
        ),
    ];

    for (cid, lo, hi, d, expected) in &real_cases {
        let mut c = context(Limits::new().with_max_work(10_000_000));
        let (mid, rad) = compute_real_component_decimal(lo, hi, *d, &mut c).unwrap();
        let actual = format!("{mid} +/- {rad}");
        assert_eq!(actual, *expected, "case {cid}");
        assert!(c.work_used() > 0, "case {cid} must charge work");
    }

    // Complex cases E15b and E17.
    let mut c = context(Limits::new().with_max_work(10_000_000));
    let (mr, rr) =
        compute_real_component_decimal(&q_str("0", "1"), &q_str("0", "1"), 8, &mut c).unwrap();
    let (mi, ri) = compute_real_component_decimal(
        &q_expr("314159265/10^8"),
        &q_expr("314159266/10^8"),
        8,
        &mut c,
    )
    .unwrap();
    assert_eq!(
        format!("({mr} +/- {rr}, {mi} +/- {ri})"),
        "(0 +/- 0, 3.1415927 +/- 5e-8)"
    );

    let (mr, rr) =
        compute_real_component_decimal(&q_str("3", "2"), &q_str("3", "2"), 15, &mut c).unwrap();
    let (mi, ri) =
        compute_real_component_decimal(&q_str("0", "1"), &q_str("0", "1"), 15, &mut c).unwrap();
    assert_eq!(
        format!("({mr} +/- {rr}, {mi} +/- {ri})"),
        "(1.5 +/- 0, 0 +/- 0)"
    );
}

#[test]
fn numerical_answer_lines_serialize_with_exact_limits_and_cancellation() {
    use crate::context::Storage;

    let cases: [(&str, Request, usize); 4] = [
        (
            "precision",
            Request::new("precision", "", "16").with_operand("rounding", "nearest"),
            8,
        ),
        (
            "real-ball",
            Request::new("ball", "", "16")
                .with_operand("real_lower", "3/2")
                .with_operand("real_upper", "3/2"),
            9,
        ),
        (
            "complex-ball",
            Request::new("ball", "", "16")
                .with_operand("real_lower", "3/2")
                .with_operand("real_upper", "3/2")
                .with_operand("imag_lower", "0")
                .with_operand("imag_upper", "0"),
            9,
        ),
        (
            "rounded-real",
            Request::new("round", "", "7/4")
                .with_operand("bits", "2")
                .with_operand("rounding", "nearest"),
            8,
        ),
    ];

    for (case_id, req, expected_fields) in cases {
        let mut exec_ctx = context(Limits::new());
        let out = execute(&req, &mut exec_ctx);
        assert!(out.result().is_ok(), "case {case_id}");

        let probe = CountingProbe::never();
        let mut measure_ctx = observed(Limits::new(), &probe);
        let bytes = serialize(&out, &mut measure_ctx).unwrap();
        let text = std::str::from_utf8(&bytes).unwrap();
        let fields = fields_of(text);
        assert_eq!(fields.len(), expected_fields, "case {case_id}: {text}");
        let len = bytes.len() as u64;
        let work = measure_ctx.work_used();
        let total_points = probe.polls();
        assert_eq!(measure_ctx.output_used(), len, "case {case_id}");
        assert_eq!(measure_ctx.retained(), Storage::ZERO, "case {case_id}");

        let mut exact_ctx = context(Limits::new().with_max_output_bytes(len).with_max_work(work));
        let exact_bytes = serialize(&out, &mut exact_ctx).unwrap();
        assert_eq!(exact_bytes, bytes, "case {case_id}");
        assert_eq!(exact_ctx.output_used(), len, "case {case_id}");
        assert_eq!(exact_ctx.retained(), Storage::ZERO, "case {case_id}");

        let mut tight_out = context(Limits::new().with_max_output_bytes(len - 1));
        let err = serialize(&out, &mut tight_out).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::ResourceLimit, "case {case_id}");
        assert_eq!(
            err.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::OutputBytes),
            "case {case_id}"
        );
        assert_eq!(tight_out.retained(), Storage::ZERO, "case {case_id}");

        let mut tight_work = context(Limits::new().with_max_work(work - 1));
        let w_err = serialize(&out, &mut tight_work).unwrap_err();
        assert_eq!(w_err.kind(), ErrorKind::ResourceLimit, "case {case_id}");
        assert_eq!(
            w_err.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::Work),
            "case {case_id}"
        );
        assert_eq!(tight_work.retained(), Storage::ZERO, "case {case_id}");

        for k in 1..=total_points {
            let cancel_probe = CountingProbe::after(k - 1);
            let mut c_ctx = observed(Limits::new(), &cancel_probe);
            let c_err = serialize(&out, &mut c_ctx).unwrap_err();
            assert_eq!(
                c_err.kind(),
                ErrorKind::Cancelled,
                "case {case_id}: cancel k={k}"
            );
            assert_eq!(cancel_probe.polls(), k, "case {case_id}: polls k={k}");
            assert_eq!(c_ctx.retained(), Storage::ZERO, "case {case_id}");
        }
    }
}

#[test]
fn approx_routes_through_single_precision_driver_and_registry_kernel_slots() {
    use crate::numerical::driver::{driver_call_count, reset_driver_call_count};
    use crate::numerical::framework::{
        registry_numerical_slot_counts, reset_registry_numerical_counters,
    };

    // Every one of the 11 registered functions must invoke both the single
    // precision driver (`escalate_precision` via `approximate`) and its exact
    // registry kernel slot in `dispatch_registered`.
    let calls: [(&str, &str, usize); 11] = [
        ("sin", "sin(1/2)", 0),
        ("cos", "cos(1/2)", 1),
        ("tan", "tan(1/2)", 2),
        ("asin", "asin(1/2)", 3),
        ("acos", "acos(1/2)", 4),
        ("atan", "atan(1/2)", 5),
        ("exp", "exp(1/2)", 6),
        ("log", "log(2)", 7),
        ("sqrt", "sqrt(2)", 8),
        ("rootn", "rootn(9/4, 3)", 9),
        ("abs", "abs(pi - 4)", 10),
    ];

    for (label, expr, expected_slot) in calls {
        reset_driver_call_count();
        reset_registry_numerical_counters();

        let req = Request::new("approx", "", expr)
            .with_operand("precision", "32")
            .with_operand("scope", "-");
        let mut c = context(Limits::new().with_max_work(50_000_000));
        let outcome = execute(&req, &mut c);
        assert!(
            matches!(outcome.result(), Ok(Settled::Value(Answer::RealBall(_)))),
            "{label}: expected converged RealBall, got {:?}",
            outcome.result()
        );
        assert_eq!(
            driver_call_count(),
            1,
            "{label}: approx must call the single precision driver exactly once"
        );
        let counts = registry_numerical_slot_counts();
        assert!(
            counts[expected_slot] >= 1,
            "{label}: expected registry slot {expected_slot} to be hit, got {counts:?}"
        );
    }

    // Complex registered call also routes through driver + dispatch_registered.
    reset_driver_call_count();
    reset_registry_numerical_counters();
    let req = Request::new("approx", "", "exp(i) + sin(1 + i)")
        .with_operand("precision", "32")
        .with_operand("scope", "-");
    let mut c = context(Limits::new().with_max_work(50_000_000));
    let outcome = execute(&req, &mut c);
    assert!(matches!(
        outcome.result(),
        Ok(Settled::Value(Answer::ComplexBall(_)))
    ));
    assert_eq!(driver_call_count(), 1);
    let counts = registry_numerical_slot_counts();
    assert!(counts[0] >= 1, "sin slot not hit: {counts:?}");
    assert!(counts[6] >= 1, "exp slot not hit: {counts:?}");
}

#[test]
fn field9_work_charging_and_component_order() {
    // Verifies deterministic total `serialize` work charging (integer scratch
    // work + output byte charges) for real-ball and complex-ball `approx`
    // lines, exact boundary `max_work = W` vs `W - 1`, and real-before-imag
    // charging order.
    let cases: [(&str, Request); 4] = [
        (
            "approx-exact-real",
            Request::new("approx", "", "3/2")
                .with_operand("precision", "53")
                .with_operand("scope", "-"),
        ),
        (
            "approx-nonterminating-real",
            Request::new("approx", "", "1/3")
                .with_operand("precision", "20")
                .with_operand("scope", "-"),
        ),
        (
            "approx-pi-30",
            Request::new("approx", "", "pi")
                .with_operand("precision", "30")
                .with_operand("scope", "-"),
        ),
        (
            "approx-complex",
            Request::new("approx", "", "1/3 + 2*i/7")
                .with_operand("precision", "24")
                .with_operand("scope", "-"),
        ),
    ];

    for (label, req) in cases {
        let mut exec_ctx = context(Limits::new().with_max_work(50_000_000));
        let outcome = execute(&req, &mut exec_ctx);
        assert!(outcome.result().is_ok(), "{label}");

        let mut c1 = context(Limits::new().with_max_work(10_000_000));
        let line1 = serialize(&outcome, &mut c1).unwrap();
        let w1 = c1.work_used();

        let mut c2 = context(Limits::new().with_max_work(10_000_000));
        let line2 = serialize(&outcome, &mut c2).unwrap();
        let w2 = c2.work_used();

        assert_eq!(line1, line2, "{label}: deterministic bytes");
        assert_eq!(w1, w2, "{label}: deterministic total work");
        assert!(
            w1 > line1.len() as u64,
            "{label}: total work ({w1}) must exceed byte count ({}) due to integer field-9 charges",
            line1.len()
        );

        let mut exact = context(
            Limits::new()
                .with_max_work(w1)
                .with_max_output_bytes(line1.len() as u64),
        );
        assert_eq!(serialize(&outcome, &mut exact).unwrap(), line1, "{label}");
        assert_eq!(exact.work_used(), w1, "{label}");
        assert_eq!(exact.output_used(), line1.len() as u64, "{label}");

        let mut short = context(Limits::new().with_max_work(w1 - 1));
        let err = serialize(&outcome, &mut short).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::ResourceLimit, "{label}");
        assert_eq!(
            err.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::Work),
            "{label}"
        );
    }

    // Real component is computed strictly before imaginary component for complex-ball:
    // comparing work of `([1/3, 1/3], [0, 0])` vs `([1/3, 1/3], [1/7, 1/7])` shows
    // additional scratch integer work from the imaginary component.
    let mut c = context(Limits::new().with_max_work(10_000_000));
    let out_zero_im = execute(
        &Request::new("ball", "", "24")
            .with_operand("real_lower", "1/3")
            .with_operand("real_upper", "1/3")
            .with_operand("imag_lower", "0")
            .with_operand("imag_upper", "0"),
        &mut c,
    );
    let out_nonzero_im = execute(
        &Request::new("ball", "", "24")
            .with_operand("real_lower", "1/3")
            .with_operand("real_upper", "1/3")
            .with_operand("imag_lower", "1/7")
            .with_operand("imag_upper", "1/7"),
        &mut c,
    );
    let mut s1 = context(Limits::new().with_max_work(10_000_000));
    let l1 = serialize(&out_zero_im, &mut s1).unwrap();
    let mut s2 = context(Limits::new().with_max_work(10_000_000));
    let l2 = serialize(&out_nonzero_im, &mut s2).unwrap();
    let scratch_zero_im = s1.work_used() - (l1.len() as u64);
    let scratch_nonzero_im = s2.work_used() - (l2.len() as u64);
    assert!(
        scratch_nonzero_im > scratch_zero_im,
        "imaginary component must charge additional scratch work: {scratch_nonzero_im} vs {scratch_zero_im}"
    );
}

#[test]
fn stateless_and_cosigned_line_kinds_remain_invariant() {
    // 1. Stateless `serialize` emits strictly the 5 stateless line kinds.
    let expected_stateless = ["value", "state", "error", "error-at", "answer"];
    for tag in expected_stateless {
        let needle = format!("b\"{tag}\"");
        assert!(
            LINE.contains(&needle),
            "src/command/line.rs must emit line kind {tag}"
        );
    }
    assert!(
        !LINE.contains("b\"approx\""),
        "approx must not introduce a new line kind"
    );

    // 2. Co-signed contract table lists strictly the 6 line kinds.
    let line_rows = table_rows(
        CONTRACT,
        "| Kind | Release 0.1 | Release 0.2 | Release 0.3 |",
    );
    let contract_kinds: Vec<String> = line_rows
        .iter()
        .map(|row| row[0].replace('`', ""))
        .collect();
    assert_eq!(
        contract_kinds,
        vec!["value", "state", "error", "answer", "error-at", "committed"]
    );

    // 3. Live `approx` outcomes use only existing `answer` (9 fields), `state`
    // (5 fields), and `error`/`error-at` (11/12 fields) line kinds.
    let mut c = context(Limits::new().with_max_work(50_000_000));
    let ok_out = execute(
        &Request::new("approx", "", "pi")
            .with_operand("precision", "30")
            .with_operand("scope", "-"),
        &mut c,
    );
    let ok_line = String::from_utf8(serialize(&ok_out, &mut c).unwrap()).unwrap();
    let ok_fields = fields_of(&ok_line);
    assert_eq!(ok_fields[0], "answer");
    assert_eq!(ok_fields.len(), 9);

    let state_out = execute(
        &Request::new("approx", "", "x")
            .with_operand(
                "precision",
                "bits: 30; rounding: nearest; abs: 1/1000000; rel: 1/1000000; guards: 0..16; iterations: 100",
            )
            .with_operand("scope", "-")
            .with_operand("binding", "x = [1, 2]"),
        &mut c,
    );
    let state_line = String::from_utf8(serialize(&state_out, &mut c).unwrap()).unwrap();
    let state_fields = fields_of(&state_line);
    assert_eq!(state_fields[0], "state");
    assert_eq!(state_fields.len(), 5);
    assert_eq!(state_fields[4], "NotConverged");

    let err_out = execute(
        &Request::new("approx", "", "x")
            .with_operand("precision", "30")
            .with_operand("scope", "-")
            .with_operand("binding", "bad_binding"),
        &mut c,
    );
    let err_line = String::from_utf8(serialize(&err_out, &mut c).unwrap()).unwrap();
    let err_fields = fields_of(&err_line);
    assert_eq!(err_fields[0], "error-at");
    assert_eq!(err_fields.len(), 12);
}

#[test]
fn collection_and_truth_answers_serialize_at_exact_output_bounds_and_commit() {
    use crate::context::Storage;

    let cases: [(&str, Request, &str); 5] = [
        (
            "truth",
            Request::new("col-equal", "", "1").with_operand("right", "1"),
            "true",
        ),
        ("text", Request::new("literal", "", "\"hi\""), "\"hi\""),
        (
            "tuple",
            Request::new("literal", "", "(1, 2)"),
            "tuple(1, 2)",
        ),
        (
            "record",
            Request::new("literal", "", "{b: 2, a: 1}"),
            "record(a: 1, b: 2)",
        ),
        (
            "map",
            Request::new("literal", "", "{true: 1, \"k\": 2}"),
            "map(true: 1, \"k\": 2)",
        ),
    ];

    for (kind, request, expected_display) in cases {
        let outcome = execute(&request, &mut context(Limits::new()));
        let expected_answer = format!("answer\t0\t0\t0\t{kind}\t{expected_display}\t-\t-\n");
        let exact = expected_answer.len() as u64;

        let mut c_exact = context(Limits::new().with_max_output_bytes(exact));
        let bytes = serialize(&outcome, &mut c_exact).unwrap();
        assert_eq!(bytes, expected_answer.as_bytes(), "{kind}");
        assert_eq!(c_exact.output_used(), exact, "{kind}");
        assert_eq!(c_exact.retained(), Storage::ZERO, "{kind}");

        let mut c_short = context(Limits::new().with_max_output_bytes(exact - 1));
        let before = c_short.retained();
        let err = serialize(&outcome, &mut c_short).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::ResourceLimit, "{kind}");
        assert_eq!(
            err.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::OutputBytes),
            "{kind}"
        );
        assert!(c_short.output_used() < exact, "{kind}");
        assert_eq!(c_short.retained(), before, "{kind}");

        let mut session = Session::new();
        let committed = session.define("v", &request, &mut context(Limits::new()));
        assert_eq!(committed.committed_context_version(), Some(1), "{kind}");
        let expected_committed =
            format!("committed\t0\t0\t0\t1\t{kind}\t{expected_display}\t-\t-\n");
        let committed_exact = expected_committed.len() as u64;

        let mut c_exact = context(Limits::new().with_max_output_bytes(committed_exact));
        let bytes = serialize(&committed, &mut c_exact).unwrap();
        assert_eq!(bytes, expected_committed.as_bytes(), "{kind} committed");
        assert_eq!(c_exact.output_used(), committed_exact, "{kind} committed");
        assert_eq!(c_exact.retained(), Storage::ZERO, "{kind} committed");

        let mut c_short = context(Limits::new().with_max_output_bytes(committed_exact - 1));
        let before = c_short.retained();
        let err = serialize(&committed, &mut c_short).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::ResourceLimit, "{kind} committed");
        assert_eq!(
            err.exceeded().unwrap().id(),
            &LimitId::Field(LimitField::OutputBytes),
            "{kind} committed"
        );
        assert!(c_short.output_used() < committed_exact, "{kind} committed");
        assert_eq!(c_short.retained(), before, "{kind} committed");
    }
}

#[test]
fn unicode_format_and_control_characters_serialize_and_round_trip_in_lines() {
    use crate::syntax::parse_literal;
    use crate::value::{Text, Value};

    let raw = "a\u{202e}b\u{2028}c\u{200b}d\u{85}e";
    let input = "\"a\u{202e}b\u{2028}c\u{200b}d\\u{85}e\"";
    let expected_display = "\"a\u{202e}b\u{2028}c\u{200b}d\\u{85}e\"";

    let c = &mut context(Limits::new());
    let expected_value = Value::from_text(Text::new(raw, c).unwrap(), c).unwrap();

    let request = Request::new("literal", "", input);
    let answer_outcome = execute(&request, c);
    let answer_text = String::from_utf8(serialize(&answer_outcome, c).unwrap()).unwrap();
    let answer_fields = fields_of(&answer_text);
    assert_eq!(answer_fields[0], "answer");
    assert_eq!(answer_fields[4], "text");
    assert_eq!(answer_fields[5], expected_display);
    assert!(answer_fields[5].contains('\u{202e}'));
    assert!(answer_fields[5].contains('\u{2028}'));
    assert!(answer_fields[5].contains('\u{200b}'));
    assert!(answer_fields[5].contains("\\u{85}"));
    assert!(!answer_fields[5].contains('\u{85}'));
    for field in &answer_fields {
        assert!(
            field.chars().all(|ch| !ch.is_control()),
            "raw control character in answer field: {field:?}"
        );
    }
    let parsed_answer = parse_literal(answer_fields[5], c).unwrap();
    assert!(parsed_answer.stored_eq(&expected_value, c).unwrap());

    let mut session = Session::new();
    let committed_outcome = session.define("s", &request, c);
    let committed_text = String::from_utf8(serialize(&committed_outcome, c).unwrap()).unwrap();
    let committed_fields = fields_of(&committed_text);
    assert_eq!(committed_fields[0], "committed");
    assert_eq!(committed_fields[5], "text");
    assert_eq!(committed_fields[6], expected_display);
    assert!(committed_fields[6].contains('\u{202e}'));
    assert!(committed_fields[6].contains('\u{2028}'));
    assert!(committed_fields[6].contains('\u{200b}'));
    assert!(committed_fields[6].contains("\\u{85}"));
    assert!(!committed_fields[6].contains('\u{85}'));
    for field in &committed_fields {
        assert!(
            field.chars().all(|ch| !ch.is_control()),
            "raw control character in committed field: {field:?}"
        );
    }
    let parsed_committed = parse_literal(committed_fields[6], c).unwrap();
    assert!(parsed_committed.stored_eq(&expected_value, c).unwrap());
}
