//! The comparison of an outcome with an answer of the full vectors in
//! `vectors/`: the frozen text is read into a value of kalyx, or into a result
//! state or the kind of an error, and compared with what the request gave,
//! never as display text. `vectors/README.md` describes the answers and the
//! rewrites of frozen text.

use std::cmp::Ordering;

use kalyx::algebra::{RationalFunction, yun_squarefree};
use kalyx::assumptions::Assumptions;
use kalyx::coefficient::{CoefficientRing, Rationals};
use kalyx::command::{Answer, serialize};
use kalyx::context::CancelFlag;
use kalyx::multivariate::{MonomialOrder, MultivariatePolynomial, MultivariateRing};
use kalyx::number::Rational;
use kalyx::numerical::{NumericMethod, Rounding};
use kalyx::polynomial::{Polynomial, PolynomialRing};
use kalyx::real_roots::{
    ComplexAlgebraic, ComplexRoots, FieldElement, RealRoot, RealRoots, count_real_roots,
    evaluate_algebraic_term, evaluate_complex_term, isolate_real_roots,
    number_field_from_embedding,
};
use kalyx::syntax::{parse_condition, parse_literal, parse_real_set, parse_scope};
use kalyx::term::Term;
use kalyx::{
    Completeness, Context, ErrorKind, Evidence, FaultKind, Guarantee, LimitExceeded, LimitField,
    LimitId, Limits, MathState, Outcome, Settled, Truth, parse,
};

/// Translates one frozen bracketed interval piece (such as `[0, 1)`,
/// `(-inf, 0)`, `(-inf, inf)`, or `[0, root(x^2-2,1)]`) into release 0.2
/// `set_input` syntax; returns `None` for unmappable forms such as closed
/// infinite endpoints (`[0, inf]`).
fn translate_frozen_interval_piece(piece: &str) -> Option<String> {
    let trimmed = piece.trim();
    let bytes = trimmed.as_bytes();
    if bytes.len() < 4 {
        return None;
    }
    let lower_closed = match bytes[0] {
        b'[' => true,
        b'(' => false,
        _ => return None,
    };
    let upper_closed = match bytes[bytes.len() - 1] {
        b']' => true,
        b')' => false,
        _ => return None,
    };
    let inner = &trimmed[1..trimmed.len() - 1];
    let (lo, hi) = split_two_top_level_args(inner)?;
    let lo_neg_inf = lo == "-inf";
    let hi_pos_inf = hi == "inf" || hi == "+inf";
    if lo == "inf" || lo == "+inf" || hi == "-inf" {
        return None;
    }
    if (lo_neg_inf && lower_closed) || (hi_pos_inf && upper_closed) {
        return None;
    }
    match (lo_neg_inf, hi_pos_inf) {
        (true, true) => Some(String::from("reals()")),
        (true, false) => {
            let head = if upper_closed { "Iic" } else { "Iio" };
            Some(format!("{head}({hi})"))
        }
        (false, true) => {
            let head = if lower_closed { "Ici" } else { "Ioi" };
            Some(format!("{head}({lo})"))
        }
        (false, false) => {
            let head = match (lower_closed, upper_closed) {
                (true, true) => "Icc",
                (true, false) => "Ico",
                (false, true) => "Ioc",
                (false, false) => "Ioo",
            };
            Some(format!("{head}({lo}, {hi})"))
        }
    }
}

/// Translates a frozen real-set string (`empty`, `empty set`, single bracketed
/// interval, or `I1 union I2 ...`) into release 0.2 `set_input` syntax without
/// modifying frozen vector files (see `vectors/README.md`).
pub fn translate_frozen_real_set(source: &str) -> Option<String> {
    let trimmed = source.trim();
    if trimmed == "empty" || trimmed == "empty set" {
        return Some(String::from("union()"));
    }
    let mut pieces = Vec::new();
    for piece in trimmed.split(" union ") {
        pieces.push(translate_frozen_interval_piece(piece)?);
    }
    match pieces.len() {
        0 => None,
        1 => Some(pieces.swap_remove(0)),
        _ => Some(format!("union({})", pieces.join(", "))),
    }
}

/// Rewrites frozen earlier algebraic literal heads into release 0.2 syntax
/// without altering the frozen vector files (see `vectors/README.md`):
/// - `principal(u, n)` -> `rootn(u, n)`;
/// - `radical(q, n)` -> `rootn(q, n)` when `q` is a nonnegative rational
///   literal, and `-rootn(-q, n)` when `q` is a negative rational literal and
///   `n` is an odd positive integer.
pub fn rewrite_frozen_algebraic_literals(source: &str) -> String {
    let mut current = source.to_owned();
    for _ in 0..16 {
        let next = rewrite_frozen_algebraic_literals_pass(&current);
        if next == current {
            break;
        }
        current = next;
    }
    current
}

fn is_ident_byte(byte: u8) -> bool {
    byte.is_ascii_alphanumeric() || byte == b'_'
}

fn split_two_top_level_args(inner: &str) -> Option<(&str, &str)> {
    let bytes = inner.as_bytes();
    let mut depth = 0_usize;
    let mut comma = None;
    for (idx, &b) in bytes.iter().enumerate() {
        match b {
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => depth = depth.checked_sub(1)?,
            b',' if depth == 0 => {
                if comma.is_some() {
                    return None;
                }
                comma = Some(idx);
            }
            _ => {}
        }
    }
    let idx = comma?;
    Some((inner[..idx].trim(), inner[idx + 1..].trim()))
}

fn is_unsigned_rational_literal(text: &str) -> bool {
    let mut parts = text.split('/');
    let Some(num) = parts.next() else {
        return false;
    };
    let is_digits = |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit());
    if !is_digits(num.trim()) {
        return false;
    }
    match (parts.next(), parts.next()) {
        (None, None) => true,
        (Some(den), None) => is_digits(den.trim()),
        _ => false,
    }
}

fn rewrite_frozen_algebraic_literals_pass(source: &str) -> String {
    let bytes = source.as_bytes();
    let mut out = String::with_capacity(source.len());
    let mut i = 0_usize;
    while i < bytes.len() {
        let prev_ident = i > 0 && is_ident_byte(bytes[i - 1]);
        let head = if !prev_ident && source[i..].starts_with("principal(") {
            Some("principal")
        } else if !prev_ident && source[i..].starts_with("radical(") {
            Some("radical")
        } else {
            None
        };
        if let Some(name) = head {
            let open = i + name.len();
            let mut depth = 0_usize;
            let mut close = None;
            for (offset, &b) in bytes[open..].iter().enumerate() {
                match b {
                    b'(' => depth += 1,
                    b')' => {
                        depth -= 1;
                        if depth == 0 {
                            close = Some(open + offset);
                            break;
                        }
                    }
                    _ => {}
                }
            }
            if let Some(end) = close {
                let inner = &source[open + 1..end];
                if name == "principal" {
                    if let Some((arg, deg)) = split_two_top_level_args(inner) {
                        out.push_str("rootn(");
                        out.push_str(arg);
                        out.push_str(", ");
                        out.push_str(deg);
                        out.push(')');
                        i = end + 1;
                        continue;
                    }
                } else if let Some((arg, deg)) = split_two_top_level_args(inner)
                    && let Ok(n) = deg.parse::<u64>()
                    && n >= 1
                {
                    if is_unsigned_rational_literal(arg) {
                        out.push_str("rootn(");
                        out.push_str(arg);
                        out.push_str(", ");
                        out.push_str(deg);
                        out.push(')');
                        i = end + 1;
                        continue;
                    } else if let Some(unsigned) = arg.strip_prefix('-').map(str::trim)
                        && is_unsigned_rational_literal(unsigned)
                        && n % 2 == 1
                    {
                        out.push_str("-rootn(");
                        out.push_str(unsigned);
                        out.push_str(", ");
                        out.push_str(deg);
                        out.push(')');
                        i = end + 1;
                        continue;
                    }
                }
            }
        }
        let ch = source[i..].chars().next().expect("valid utf-8 boundary");
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

/// The scope of a scope argument of the earlier command-line program, such
/// as `{x:positive}` or `{x:real,y:positive}`, as the text of the role
/// `scope`, `x: real, y: positive` with a space after each `:` and `,`;
/// `Some(None)` for the empty scope `{}`, which holds no facts and so gives
/// no entry, as the default of the role; and `None` for an argument that is
/// no scope, such as a program `{ 1 }`.
pub fn scope_argument(item: &str) -> Option<Option<String>> {
    let inner = item.strip_prefix('{')?.strip_suffix('}')?;
    if inner.is_empty() {
        return Some(None);
    }
    let mut facts = Vec::new();
    for fact in inner.split(',') {
        let (name, property) = fact.trim().split_once(':')?;
        let (name, property) = (name.trim(), property.trim());
        if !is_name(name) || !is_name(property) {
            return None;
        }
        facts.push(format!("{name}: {property}"));
    }
    Some(Some(facts.join(", ")))
}

/// Whether `text` is an identifier: an ASCII letter or `_`, then ASCII
/// letters, digits and `_`.
pub fn is_name(text: &str) -> bool {
    let mut bytes = text.bytes();
    bytes
        .next()
        .is_some_and(|first| first.is_ascii_alphabetic() || first == b'_')
        && bytes.all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
}

/// An outcome as the `kind` and `result` columns name it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Named {
    /// `ok`: an answer.
    Answer,
    /// A result state.
    State(MathState),
    /// An error kind.
    Error(ErrorKind),
}

/// The outcome named `name`, or `None` for a name that kalyx does not
/// define, such as a kind of a later release.
pub fn named(name: &str) -> Option<Named> {
    let fault = |kind| Named::Error(ErrorKind::Fault(kind));
    Some(match name {
        "ok" => Named::Answer,
        "Undecided" => Named::State(MathState::Undecided),
        "NotConverged" => Named::State(MathState::NotConverged),
        "ResourceLimit" => Named::Error(ErrorKind::ResourceLimit),
        "Cancelled" => Named::Error(ErrorKind::Cancelled),
        "DeadlineExceeded" => Named::Error(ErrorKind::DeadlineExceeded),
        "Syntax" => fault(FaultKind::Syntax),
        "UnknownSymbol" => fault(FaultKind::UnknownSymbol),
        "DivisionByZero" => fault(FaultKind::DivisionByZero),
        "NonIntegerExponent" => fault(FaultKind::NonIntegerExponent),
        "NotPolynomial" => fault(FaultKind::NotPolynomial),
        "Unsupported" => fault(FaultKind::Unsupported),
        "Internal" => fault(FaultKind::Internal),
        "OutsideDomain" => fault(FaultKind::OutsideDomain),
        "VariableMismatch" => fault(FaultKind::VariableMismatch),
        "InvalidInterval" => fault(FaultKind::InvalidInterval),
        "ContradictoryAssumptions" => fault(FaultKind::ContradictoryAssumptions),
        "InvalidBinding" => fault(FaultKind::InvalidBinding),
        "StaleEnvironment" => fault(FaultKind::StaleEnvironment),
        "DimensionMismatch" => fault(FaultKind::DimensionMismatch),
        "InvalidEncoding" => fault(FaultKind::InvalidEncoding),
        "VerificationFailure" => fault(FaultKind::VerificationFailure),
        _ => return None,
    })
}

/// Limits far beyond every answer of the vectors, for reading, comparing
/// and displaying answers.
pub fn wide() -> Context {
    let limits = Limits::new()
        .with_max_work(u64::MAX)
        .with_max_depth(1 << 20)
        .with_max_nodes(1 << 40)
        .with_max_storage_bytes(1 << 40)
        .with_max_output_bytes(u64::MAX)
        .with_max_exponent(1 << 20)
        .with_max_integer_bits(1 << 20);
    Context::new(limits, CancelFlag::new())
}

/// The lowercase ASCII keyword of `truth`, for difference reporting.
fn truth_name(truth: Truth) -> &'static str {
    match truth {
        Truth::True => "true",
        Truth::False => "false",
        Truth::Unknown => "unknown",
        _ => "unknown",
    }
}

/// The outcome as the vectors write it, for the report of a difference.
fn observed(outcome: &Outcome) -> String {
    match outcome.result() {
        Ok(Settled::Value(Answer::Term(term))) => match term.display(&mut wide()) {
            Ok(text) => format!("ok {text}"),
            Err(error) => format!("ok, whose display failed with {:?}", error.kind()),
        },
        Ok(Settled::Value(Answer::Divrem(divrem))) => match divrem.format_display(&mut wide()) {
            Ok(text) => format!("ok {text}"),
            Err(error) => format!("ok, whose display failed with {:?}", error.kind()),
        },
        Ok(Settled::Value(Answer::Gcdex(gcdex))) => match gcdex.format_display(&mut wide()) {
            Ok(text) => format!("ok {text}"),
            Err(error) => format!("ok, whose display failed with {:?}", error.kind()),
        },
        Ok(Settled::Value(Answer::Squarefree(sqf))) => match sqf.format_display(&mut wide()) {
            Ok(text) => format!("ok {text}"),
            Err(error) => format!("ok, whose display failed with {:?}", error.kind()),
        },
        Ok(Settled::Value(Answer::Roots(roots))) => match roots.format_display(&mut wide()) {
            Ok(text) => format!("ok {text}"),
            Err(error) => format!("ok, whose display failed with {:?}", error.kind()),
        },
        Ok(Settled::Value(Answer::RootCount(count))) => match count.format_display(&mut wide()) {
            Ok(text) => format!("ok {text}"),
            Err(error) => format!("ok, whose display failed with {:?}", error.kind()),
        },
        Ok(Settled::Value(Answer::FunctionValue(_))) | Ok(Settled::Value(Answer::Series(_))) => {
            match serialize(outcome, &mut wide()) {
                Ok(bytes) => {
                    let line = String::from_utf8(bytes).expect("a line is UTF-8");
                    let cols: Vec<&str> = line
                        .strip_suffix('\n')
                        .expect("a line ends with a line feed")
                        .split('\t')
                        .collect();
                    let (text, cond, scope) = (cols[5], cols[6], cols[7]);
                    let mut out = format!("ok {text}");
                    if cond != "true" {
                        out.push_str(" where ");
                        out.push_str(cond);
                    }
                    if scope != "-" {
                        out.push_str(" assuming {");
                        out.push_str(scope);
                        out.push('}');
                    }
                    out
                }
                Err(error) => format!("ok, whose display failed with {:?}", error.kind()),
            }
        }
        Ok(Settled::Value(Answer::Factorization(fac))) => {
            format!("ok (factorization, {} factors)", fac.factors().len())
        }
        Ok(Settled::Value(Answer::PartialFractions(pf))) => format!(
            "ok (partial-fractions, {} terms, {} conditions)",
            pf.terms().len(),
            pf.conditions().len()
        ),
        Ok(Settled::Value(Answer::RationalFunction(_))) => match serialize(outcome, &mut wide()) {
            Ok(bytes) => {
                let line = String::from_utf8(bytes).expect("a line is UTF-8");
                let cols: Vec<&str> = line
                    .strip_suffix('\n')
                    .expect("a line ends with a line feed")
                    .split('\t')
                    .collect();
                let (text, cond) = (cols[5], cols[6]);
                if cond == "true" || cond == "-" {
                    format!("ok {text}; domain: all")
                } else {
                    format!("ok {text}; domain: {cond}")
                }
            }
            Err(error) => format!("ok, whose display failed with {:?}", error.kind()),
        },
        Ok(Settled::Value(Answer::Query(q))) => format!("ok {}", truth_name(q.truth())),
        Ok(Settled::Value(Answer::MultivariateRing(ring))) => {
            format!(
                "ok Q[{}]; order: {}",
                ring.variables().join(","),
                ring.order()
            )
        }
        Ok(Settled::Value(Answer::MultivariatePolynomial(mp))) => {
            match mp.format_display(&mut wide()) {
                Ok(text) => format!("ok {text}"),
                Err(error) => format!("ok, whose display failed with {:?}", error.kind()),
            }
        }
        Ok(Settled::Value(Answer::MultivariateDivision(mdiv))) => {
            match mdiv.format_display(&mut wide()) {
                Ok(text) => format!("ok {text}"),
                Err(error) => format!("ok, whose display failed with {:?}", error.kind()),
            }
        }
        Ok(Settled::Value(Answer::MultivariateFactorization(mfac))) => {
            match mfac.format_display(&mut wide()) {
                Ok(text) => format!("ok {text}"),
                Err(error) => format!("ok, whose display failed with {:?}", error.kind()),
            }
        }
        Ok(Settled::Value(Answer::RealAlgebraic(alg))) => match alg.format_display(&mut wide()) {
            Ok(text) => format!("ok {text}"),
            Err(error) => format!("ok, whose display failed with {:?}", error.kind()),
        },
        Ok(Settled::Value(Answer::ComplexAlgebraic(c))) => match c.format_display(&mut wide()) {
            Ok(text) => format!("ok {text}"),
            Err(error) => format!("ok, whose display failed with {:?}", error.kind()),
        },
        Ok(Settled::Value(Answer::ComplexRoots(roots))) => {
            match roots.format_display(&mut wide()) {
                Ok(text) => format!("ok {text}"),
                Err(error) => format!("ok, whose display failed with {:?}", error.kind()),
            }
        }
        Ok(Settled::Value(Answer::RealSet(set))) => match set.format_display(&mut wide()) {
            Ok(text) => format!("ok {text}"),
            Err(error) => format!("ok, whose display failed with {:?}", error.kind()),
        },
        Ok(Settled::Value(Answer::RealRelation(rel))) => match rel.format_display(&mut wide()) {
            Ok(text) => format!("ok {text}"),
            Err(error) => format!("ok, whose display failed with {:?}", error.kind()),
        },
        Ok(Settled::Value(Answer::Precision(p))) => format!("ok {p}"),
        Ok(Settled::Value(Answer::RealBall(ball))) => match ball.format_display(&mut wide()) {
            Ok(text) => format!("ok {text}"),
            Err(error) => format!("ok, whose display failed with {:?}", error.kind()),
        },
        Ok(Settled::Value(Answer::ComplexBall(ball))) => match ball.format_display(&mut wide()) {
            Ok(text) => format!("ok {text}"),
            Err(error) => format!("ok, whose display failed with {:?}", error.kind()),
        },
        Ok(Settled::Value(Answer::RoundedReal(rounded))) => format!("ok {rounded}"),
        Ok(Settled::Value(Answer::Truth(truth))) => format!("ok {}", truth_name(*truth)),
        Ok(Settled::Value(
            Answer::Text(value)
            | Answer::List(value)
            | Answer::Tuple(value)
            | Answer::Record(value)
            | Answer::Map(value)
            | Answer::Iterator(value),
        )) => match value.display(&mut wide()) {
            Ok(text) => format!("ok {text}"),
            Err(error) => format!("ok, whose display failed with {:?}", error.kind()),
        },
        Ok(Settled::State(state)) => format!("{state:?}"),
        Ok(_) => "ok (unhandled settled variant)".to_owned(),
        Err(error) => match (error.kind(), error.exceeded()) {
            (ErrorKind::ResourceLimit, Some(exceeded)) => {
                format!("ResourceLimit on {}", exceeded.id().name())
            }
            (ErrorKind::Fault(fault), _) => format!("{fault:?}"),
            (kind, _) => format!("{kind:?}"),
        },
    }
}

/// An expected answer split into the text of its value, its condition after
/// ` where ` and its scope after ` assuming `, as an answer line holds them
/// in its fields TEXT, CONDITION and ASSUMPTIONS.
#[derive(Debug, PartialEq, Eq)]
pub struct Expected<'a> {
    /// The text of the value.
    pub text: &'a str,
    /// The condition, without ` where `.
    pub condition: Option<&'a str>,
    /// The scope, without ` assuming ` and its braces, written as the role
    /// `scope` is.
    pub assumptions: Option<String>,
}

/// The expected answer `answer` split into its parts: a trailing
/// ` assuming {…}` is its scope, and then the text before the first
/// ` where ` is the text of its value and the rest its condition. The parts
/// are split only; the replay compares the text, and the condition and the
/// scope are compared with the answers whose kinds have them.
pub fn split_answer(answer: &str) -> Expected<'_> {
    let (rest, assumptions) = match answer.rsplit_once(" assuming ") {
        Some((rest, scope)) => match scope_argument(scope) {
            Some(scope) => (rest, Some(scope.unwrap_or_default())),
            None => (answer, None),
        },
        None => (answer, None),
    };
    let (text, condition) = match rest.split_once(" where ") {
        Some((text, condition)) => (text, Some(condition)),
        None => (rest, None),
    };
    Expected {
        text,
        condition,
        assumptions,
    }
}

/// Compares `outcome` with the expectation of a row: `result` names an
/// answer, a result state or an error kind; `answer` is the expected
/// answer, whose text is read with `parse` and compared with the value by
/// canonical form (except that a string, list, tuple, record or map answer is
/// read whole with `parse_literal` without splitting ` where ` or
/// ` assuming ` and compared by `stored_eq`, and a truth value is compared by
/// its keyword); and `field`, when the row sets one, is the field of `Limits`
/// that a `ResourceLimit` must name. Never compares display text or work.
/// Returns how they differ.
pub fn compare_outcome(
    result: &str,
    answer: Option<&str>,
    field: Option<LimitField>,
    refine_width: Option<&str>,
    expected_scope: Option<&str>,
    outcome: &Outcome,
) -> Result<(), String> {
    let expected = match (result, answer) {
        ("ok", Some(answer)) => format!("ok {answer}"),
        _ => result.to_owned(),
    };
    let differ = |why: &str| format!("expected {expected}, observed {}{why}", observed(outcome));
    let Some(named) = named(result) else {
        return Err(differ(", and kalyx has no such outcome"));
    };
    match (named, outcome.result()) {
        (Named::Answer, Ok(Settled::Value(Answer::Term(term)))) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let c = &mut wide();
            let expected = parse(split_answer(answer).text, c).map_err(|error| {
                differ(&format!(
                    ", and the answer fails to parse with {:?}",
                    error.kind()
                ))
            })?;
            match term.equals(&expected, c) {
                Ok(true) => Ok(()),
                Ok(false) => Err(differ("")),
                Err(error) => Err(differ(&format!(
                    ", and the comparison failed with {:?}",
                    error.kind()
                ))),
            }
        }
        (Named::Answer, Ok(Settled::Value(Answer::Divrem(divrem)))) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let c = &mut wide();
            let (exp_q, exp_r) = parse_divrem_expected(split_answer(answer).text, c)
                .map_err(|msg| differ(&format!(", and {msg}")))?;
            match (
                divrem.quotient().equals(&exp_q, c),
                divrem.remainder().equals(&exp_r, c),
            ) {
                (Ok(true), Ok(true)) => Ok(()),
                (Ok(_), Ok(_)) => Err(differ("")),
                (Err(error), _) | (_, Err(error)) => Err(differ(&format!(
                    ", and the comparison failed with {:?}",
                    error.kind()
                ))),
            }
        }
        (Named::Answer, Ok(Settled::Value(Answer::Gcdex(gcdex)))) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let c = &mut wide();
            let (exp_s, exp_t, exp_g) = parse_gcdex_expected(split_answer(answer).text, c)
                .map_err(|msg| differ(&format!(", and {msg}")))?;
            match (
                gcdex.left().equals(&exp_s, c),
                gcdex.right().equals(&exp_t, c),
                gcdex.gcd().equals(&exp_g, c),
            ) {
                (Ok(true), Ok(true), Ok(true)) => Ok(()),
                (Ok(_), Ok(_), Ok(_)) => Err(differ("")),
                (Err(error), _, _) | (_, Err(error), _) | (_, _, Err(error)) => Err(differ(
                    &format!(", and the comparison failed with {:?}", error.kind()),
                )),
            }
        }
        (Named::Answer, Ok(Settled::Value(Answer::Squarefree(sqf)))) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let c = &mut wide();
            let (exp_lead, exp_factors) =
                parse_squarefree_expected(split_answer(answer).text, sqf.variable(), c)
                    .map_err(|msg| differ(&format!(", and {msg}")))?;
            if &exp_lead != sqf.leading() || exp_factors.len() != sqf.factors().len() {
                return Err(differ(""));
            }
            for ((exp_poly, exp_mult), found) in exp_factors.iter().zip(sqf.factors()) {
                if *exp_mult != found.multiplicity()
                    || exp_poly.degrees() != found.factor().degrees()
                    || exp_poly.coefficients() != found.factor().coefficients()
                {
                    return Err(differ(""));
                }
            }
            Ok(())
        }
        (Named::Answer, Ok(Settled::Value(Answer::RootCount(count)))) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let (exp_distinct, exp_mult) = parse_root_count_expected(split_answer(answer).text)
                .map_err(|msg| differ(&format!(", and {msg}")))?;
            if count.distinct() == exp_distinct && count.with_multiplicity() == exp_mult {
                Ok(())
            } else {
                Err(differ(""))
            }
        }
        (Named::Answer, Ok(Settled::Value(Answer::Roots(roots)))) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let c = &mut wide();
            verify_roots_answer(roots, split_answer(answer).text, refine_width, c)
                .map_err(|msg| differ(&format!(", and {msg}")))
        }
        (Named::Answer, Ok(Settled::Value(Answer::FunctionValue(fv)))) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let c = &mut wide();
            let exp = split_answer(answer);
            let exp_term = parse(exp.text, c).map_err(|error| {
                differ(&format!(
                    ", and the answer fails to parse with {:?}",
                    error.kind()
                ))
            })?;
            let exp_cond =
                parse_condition(exp.condition.unwrap_or("true"), c).map_err(|error| {
                    differ(&format!(
                        ", and the condition fails to parse with {:?}",
                        error.kind()
                    ))
                })?;
            let scope_text = expected_scope.or(exp.assumptions.as_deref());
            let exp_assumptions = match scope_text {
                Some(text) if !text.is_empty() => parse_scope(text, c).map_err(|error| {
                    differ(&format!(
                        ", and the scope fails to parse with {:?}",
                        error.kind()
                    ))
                })?,
                _ => Assumptions::new(),
            };
            let term_eq = fv.term().equals(&exp_term, c).map_err(|error| {
                differ(&format!(
                    ", and the term comparison failed with {:?}",
                    error.kind()
                ))
            })?;
            let cond_eq = fv.condition().equals(&exp_cond, c).map_err(|error| {
                differ(&format!(
                    ", and the condition comparison failed with {:?}",
                    error.kind()
                ))
            })?;
            if term_eq && cond_eq && fv.assumptions() == &exp_assumptions {
                Ok(())
            } else {
                Err(differ(""))
            }
        }
        (Named::Answer, Ok(Settled::Value(Answer::Factorization(fac)))) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let c = &mut wide();
            let (exp_lead, exp_factors) =
                parse_squarefree_expected(split_answer(answer).text, fac.variable(), c)
                    .map_err(|msg| differ(&format!(", and {msg}")))?;
            if &exp_lead != fac.leading() || exp_factors.len() != fac.factors().len() {
                return Err(differ(""));
            }
            for ((exp_poly, exp_mult), found) in exp_factors.iter().zip(fac.factors()) {
                if *exp_mult != found.multiplicity()
                    || exp_poly.degrees() != found.factor().degrees()
                    || exp_poly.coefficients() != found.factor().coefficients()
                {
                    return Err(differ(""));
                }
            }
            Ok(())
        }
        (Named::Answer, Ok(Settled::Value(Answer::PartialFractions(pf)))) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let c = &mut wide();
            let (exp_poly, exp_terms, exp_conds) =
                parse_partial_fractions_expected(split_answer(answer).text, pf.variable(), c)
                    .map_err(|msg| differ(&format!(", and {msg}")))?;
            if exp_poly.degrees() != pf.polynomial().degrees()
                || exp_poly.coefficients() != pf.polynomial().coefficients()
                || exp_terms.len() != pf.terms().len()
                || exp_conds.len() != pf.conditions().len()
            {
                return Err(differ(""));
            }
            for ((exp_num, exp_base, exp_pow), found) in exp_terms.iter().zip(pf.terms()) {
                if *exp_pow != found.power()
                    || exp_num.degrees() != found.numerator().degrees()
                    || exp_num.coefficients() != found.numerator().coefficients()
                    || exp_base.degrees() != found.denominator_base().degrees()
                    || exp_base.coefficients() != found.denominator_base().coefficients()
                {
                    return Err(differ(""));
                }
            }
            for (exp_cond, found_cond) in exp_conds.iter().zip(pf.conditions()) {
                if exp_cond.degrees() != found_cond.degrees()
                    || exp_cond.coefficients() != found_cond.coefficients()
                {
                    return Err(differ(""));
                }
            }
            Ok(())
        }
        (Named::Answer, Ok(Settled::Value(Answer::RationalFunction(rf)))) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let c = &mut wide();
            let (exp_rf, exp_conds) =
                parse_rational_function_expected(split_answer(answer).text, rf.variable(), c)
                    .map_err(|msg| differ(&format!(", and {msg}")))?;
            if exp_rf.numerator().degrees() != rf.numerator().degrees()
                || exp_rf.numerator().coefficients() != rf.numerator().coefficients()
                || exp_rf.denominator().degrees() != rf.denominator().degrees()
                || exp_rf.denominator().coefficients() != rf.denominator().coefficients()
                || exp_conds.len() != rf.conditions().len()
            {
                return Err(differ(""));
            }
            for (exp_cond, found_cond) in exp_conds.iter().zip(rf.conditions()) {
                if exp_cond.degrees() != found_cond.degrees()
                    || exp_cond.coefficients() != found_cond.coefficients()
                {
                    return Err(differ(""));
                }
            }
            Ok(())
        }
        (Named::Answer, Ok(Settled::Value(Answer::Query(q)))) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let exp_truth = match split_answer(answer).text {
                "true" | "True" => Truth::True,
                "false" | "False" => Truth::False,
                "unknown" | "Unknown" => Truth::Unknown,
                other => {
                    return Err(differ(&format!(", and `{other}` is not a truth keyword")));
                }
            };
            if q.truth() == exp_truth {
                Ok(())
            } else {
                Err(differ(""))
            }
        }
        (Named::Answer, Ok(Settled::Value(Answer::MultivariateRing(ring)))) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let (exp_vars, exp_order) = parse_multivariate_ring_expected(split_answer(answer).text)
                .map_err(|msg| differ(&format!(", and {msg}")))?;
            if ring.variables() == exp_vars && ring.order() == exp_order {
                Ok(())
            } else {
                Err(differ(""))
            }
        }
        (Named::Answer, Ok(Settled::Value(Answer::MultivariatePolynomial(mp)))) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let c = &mut wide();
            let term = parse(split_answer(answer).text, c).map_err(|error| {
                differ(&format!(
                    ", and the expected polynomial fails to parse with {:?}",
                    error.kind()
                ))
            })?;
            let exp_poly = mp.ring().expand(&term, c).map_err(|error| {
                differ(&format!(
                    ", and the expected polynomial fails to expand with {:?}",
                    error.kind()
                ))
            })?;
            if mpoly_structurally_equal(mp.polynomial(), &exp_poly) {
                Ok(())
            } else {
                Err(differ(""))
            }
        }
        (Named::Answer, Ok(Settled::Value(Answer::MultivariateDivision(mdiv)))) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let c = &mut wide();
            let (exp_quots, exp_rem) =
                parse_multivariate_division_expected(split_answer(answer).text, mdiv.ring(), c)
                    .map_err(|msg| differ(&format!(", and {msg}")))?;
            if exp_quots.len() != mdiv.quotients().len()
                || !mpoly_structurally_equal(mdiv.remainder(), &exp_rem)
            {
                return Err(differ(""));
            }
            for (found_q, exp_q) in mdiv.quotients().iter().zip(&exp_quots) {
                if !mpoly_structurally_equal(found_q, exp_q) {
                    return Err(differ(""));
                }
            }
            Ok(())
        }
        (Named::Answer, Ok(Settled::Value(Answer::MultivariateFactorization(mfac)))) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let c = &mut wide();
            let (exp_ring, exp_lead, exp_factors) =
                parse_multivariate_factorization_expected(split_answer(answer).text, c)
                    .map_err(|msg| differ(&format!(", and {msg}")))?;
            if exp_ring.variables() != mfac.ring().variables()
                || exp_ring.order() != mfac.ring().order()
                || &exp_lead != mfac.leading()
                || exp_factors.len() != mfac.factors().len()
            {
                return Err(differ(""));
            }
            for ((exp_poly, exp_mult), found) in exp_factors.iter().zip(mfac.factors()) {
                if *exp_mult != found.multiplicity()
                    || !mpoly_structurally_equal(found.factor(), exp_poly)
                {
                    return Err(differ(""));
                }
            }
            Ok(())
        }
        (Named::Answer, Ok(Settled::Value(Answer::Series(se)))) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let c = &mut wide();
            let parsed =
                parse_series_expected(answer, c).map_err(|msg| differ(&format!(", and {msg}")))?;
            if se.variable() != parsed.variable || se.order() != parsed.order {
                return Err(differ(""));
            }
            let center_eq = se.center().equals(&parsed.center, c).map_err(|error| {
                differ(&format!(
                    ", and the center comparison failed with {:?}",
                    error.kind()
                ))
            })?;
            if !center_eq {
                return Err(differ(""));
            }
            match (se.coefficients(), &parsed.coefficients) {
                (None, None) => {}
                (Some(got), Some(exp)) => {
                    if got.len() != exp.len() {
                        return Err(differ(""));
                    }
                    for ((k, coeff), (exp_k, exp_coeff)) in got.iter().zip(exp.iter()) {
                        if k != exp_k {
                            return Err(differ(""));
                        }
                        let coeff_eq = coeff.equals(exp_coeff, c).map_err(|error| {
                            differ(&format!(
                                ", and the coefficient comparison failed with {:?}",
                                error.kind()
                            ))
                        })?;
                        if !coeff_eq {
                            return Err(differ(""));
                        }
                    }
                }
                _ => return Err(differ("")),
            }
            let cond_eq = se
                .condition()
                .equals(&parsed.condition, c)
                .map_err(|error| {
                    differ(&format!(
                        ", and the condition comparison failed with {:?}",
                        error.kind()
                    ))
                })?;
            if cond_eq { Ok(()) } else { Err(differ("")) }
        }
        (Named::Answer, Ok(Settled::Value(Answer::RealAlgebraic(alg)))) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let c = &mut wide();
            let text = rewrite_frozen_algebraic_literals(split_answer(answer).text);
            let term = parse(&text, c).map_err(|error| {
                differ(&format!(
                    ", and the expected algebraic answer fails to parse with {:?}",
                    error.kind()
                ))
            })?;
            let expected_alg = evaluate_algebraic_term(&term, c).map_err(|error| {
                differ(&format!(
                    ", and the expected algebraic answer fails to evaluate with {:?}",
                    error.kind()
                ))
            })?;
            match alg.equals(&expected_alg, c) {
                Ok(true) => Ok(()),
                Ok(false) => Err(differ("")),
                Err(error) => Err(differ(&format!(
                    ", and the comparison failed with {:?}",
                    error.kind()
                ))),
            }
        }
        (Named::Answer, Ok(Settled::Value(Answer::ComplexAlgebraic(val)))) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let c = &mut wide();
            let text = rewrite_frozen_algebraic_literals(split_answer(answer).text);
            let term = parse(&text, c).map_err(|error| {
                differ(&format!(
                    ", and the expected complex algebraic answer fails to parse with {:?}",
                    error.kind()
                ))
            })?;
            let expected_val = evaluate_complex_term(&term, c).map_err(|error| {
                differ(&format!(
                    ", and the expected complex algebraic answer fails to evaluate with {:?}",
                    error.kind()
                ))
            })?;
            match val.equals(&expected_val, c) {
                Ok(Evidence::Proved) => Ok(()),
                Ok(_) => Err(differ("")),
                Err(error) => Err(differ(&format!(
                    ", and the comparison failed with {:?}",
                    error.kind()
                ))),
            }
        }
        (Named::Answer, Ok(Settled::Value(Answer::ComplexRoots(roots)))) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let c = &mut wide();
            verify_complex_roots_answer(roots, split_answer(answer).text, c)
                .map_err(|msg| differ(&format!(", and {msg}")))
        }
        (Named::Answer, Ok(Settled::Value(Answer::RealSet(set)))) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let c = &mut wide();
            let text = rewrite_frozen_algebraic_literals(split_answer(answer).text);
            let Some(translated) = translate_frozen_real_set(&text) else {
                return Err(differ(", and the expected real set cannot be translated"));
            };
            let expected_set = parse_real_set(&translated, c).map_err(|error| {
                differ(&format!(
                    ", and the expected real set fails to parse with {:?}",
                    error.kind()
                ))
            })?;
            match set.equals(&expected_set, c) {
                Ok(true) => Ok(()),
                Ok(false) => Err(differ("")),
                Err(error) => Err(differ(&format!(
                    ", and the real-set comparison failed with {:?}",
                    error.kind()
                ))),
            }
        }
        (Named::Answer, Ok(Settled::Value(Answer::RealRelation(rel)))) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let lines: Vec<&str> = answer.lines().collect();
            let [sol_line, dom_line] = lines.as_slice() else {
                return Err(differ(", and the expected relation must have two lines"));
            };
            let Some(sol_raw) = sol_line.strip_prefix("solutions: ") else {
                return Err(differ(", and missing `solutions: ` prefix"));
            };
            let Some(dom_raw) = dom_line.strip_prefix("domain: ") else {
                return Err(differ(", and missing `domain: ` prefix"));
            };
            let Some(sol_tr) =
                translate_frozen_real_set(&rewrite_frozen_algebraic_literals(sol_raw))
            else {
                return Err(differ(", and expected solutions cannot be translated"));
            };
            let Some(dom_tr) =
                translate_frozen_real_set(&rewrite_frozen_algebraic_literals(dom_raw))
            else {
                return Err(differ(", and expected domain cannot be translated"));
            };
            let c = &mut wide();
            let exp_sol = parse_real_set(&sol_tr, c).map_err(|error| {
                differ(&format!(
                    ", and expected solutions fail to parse with {:?}",
                    error.kind()
                ))
            })?;
            let exp_dom = parse_real_set(&dom_tr, c).map_err(|error| {
                differ(&format!(
                    ", and expected domain fails to parse with {:?}",
                    error.kind()
                ))
            })?;
            if rel.completeness() != Completeness::Complete || rel.residual().is_some() {
                return Err(differ(", and relation is not complete"));
            }
            let sol_eq = rel.solutions().equals(&exp_sol, c).map_err(|error| {
                differ(&format!(
                    ", and solution comparison failed with {:?}",
                    error.kind()
                ))
            })?;
            let dom_eq = rel.domain().equals(&exp_dom, c).map_err(|error| {
                differ(&format!(
                    ", and domain comparison failed with {:?}",
                    error.kind()
                ))
            })?;
            if sol_eq && dom_eq {
                Ok(())
            } else {
                Err(differ(""))
            }
        }
        (Named::Answer, Ok(Settled::Value(Answer::NumberField(field)))) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let text = split_answer(answer).text;
            let Some(rest) = text.strip_prefix("Q(a); minimal: ") else {
                return Err(differ(", and missing `Q(a); minimal: ` prefix"));
            };
            let Some((min_str, emb_str)) = rest.split_once("; embedding: ") else {
                return Err(differ(", and missing `; embedding: ` separator"));
            };
            let c = &mut wide();
            let ring = PolynomialRing::new(Rationals, "a", c).map_err(|error| {
                differ(&format!(
                    ", and minimal polynomial ring failed with {:?}",
                    error.kind()
                ))
            })?;
            let min_term = parse(min_str, c).map_err(|error| {
                differ(&format!(
                    ", and expected minimal polynomial fails to parse with {:?}",
                    error.kind()
                ))
            })?;
            let min_poly = ring.expand(&min_term, c).map_err(|error| {
                differ(&format!(
                    ", and expected minimal polynomial fails to expand with {:?}",
                    error.kind()
                ))
            })?;
            let emb_src = rewrite_frozen_algebraic_literals(emb_str);
            let emb_term = parse(&emb_src, c).map_err(|error| {
                differ(&format!(
                    ", and expected embedding fails to parse with {:?}",
                    error.kind()
                ))
            })?;
            let emb_val = evaluate_complex_term(&emb_term, c).map_err(|error| {
                differ(&format!(
                    ", and expected embedding fails to evaluate with {:?}",
                    error.kind()
                ))
            })?;
            let expected_field =
                number_field_from_embedding(&min_poly, &emb_val, c).map_err(|error| {
                    differ(&format!(
                        ", and expected number field failed with {:?}",
                        error.kind()
                    ))
                })?;
            match field.same_parent(&expected_field, c) {
                Ok(true) => Ok(()),
                Ok(false) => Err(differ("")),
                Err(error) => Err(differ(&format!(
                    ", and number field comparison failed with {:?}",
                    error.kind()
                ))),
            }
        }
        (Named::Answer, Ok(Settled::Value(Answer::FieldElement(element)))) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let c = &mut wide();
            let text = split_answer(answer).text;
            let expected_term = parse(text, c).map_err(|error| {
                differ(&format!(
                    ", and expected field element fails to parse with {:?}",
                    error.kind()
                ))
            })?;
            let expected_elem = FieldElement::from_term(element.field().clone(), &expected_term, c)
                .map_err(|error| {
                    differ(&format!(
                        ", and expected field element fails to reduce with {:?}",
                        error.kind()
                    ))
                })?;
            match element.equals(&expected_elem, c) {
                Ok(Evidence::Proved) => Ok(()),
                Ok(_) => Err(differ("")),
                Err(error) => Err(differ(&format!(
                    ", and field element comparison failed with {:?}",
                    error.kind()
                ))),
            }
        }
        (Named::Answer, Ok(Settled::Value(Answer::RoundedReal(rounded)))) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let c = &mut wide();
            let text = split_answer(answer).text;
            let parts: Vec<&str> = text.split("; ").collect();
            let [val_str, bits_part, rounding_part, rel_part] = parts.as_slice() else {
                return Err(differ(
                    ", and expected rounded-real must have four `; `-separated fields",
                ));
            };
            let expected_value = parse_rational_expected(val_str, c)
                .map_err(|msg| differ(&format!(", and {msg}")))?;
            let expected_bits: u32 = bits_part
                .strip_prefix("bits: ")
                .and_then(|s| s.parse().ok())
                .ok_or_else(|| differ(", and expected rounded-real has invalid `bits:` field"))?;
            let expected_rounding: Rounding = rounding_part
                .strip_prefix("rounding: ")
                .and_then(|s| s.parse().ok())
                .ok_or_else(|| {
                    differ(", and expected rounded-real has invalid `rounding:` field")
                })?;
            let expected_relation = match rel_part.strip_prefix("relation: ") {
                Some("Less") => Ordering::Less,
                Some("Equal") => Ordering::Equal,
                Some("Greater") => Ordering::Greater,
                _ => {
                    return Err(differ(
                        ", and expected rounded-real has invalid `relation:` field",
                    ));
                }
            };
            if rounded.value() == &expected_value
                && rounded.bits() == expected_bits
                && rounded.rounding() == expected_rounding
                && rounded.relation() == expected_relation
            {
                Ok(())
            } else {
                Err(differ(""))
            }
        }
        (Named::Answer, Ok(Settled::Value(Answer::RealBall(ans)))) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let c = &mut wide();
            let zero = Rational::from(0_i64);
            verify_approx_enclosure_answer(
                ans.guarantee(),
                ans.bits(),
                ans.method(),
                (ans.ball().lower(), ans.ball().upper()),
                (&zero, &zero),
                split_answer(answer).text,
                c,
            )
            .map_err(|msg| differ(&format!(", and {msg}")))
        }
        (Named::Answer, Ok(Settled::Value(Answer::ComplexBall(ans)))) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let c = &mut wide();
            verify_approx_enclosure_answer(
                ans.guarantee(),
                ans.bits(),
                ans.method(),
                (ans.ball().real().lower(), ans.ball().real().upper()),
                (
                    ans.ball().imaginary().lower(),
                    ans.ball().imaginary().upper(),
                ),
                split_answer(answer).text,
                c,
            )
            .map_err(|msg| differ(&format!(", and {msg}")))
        }
        (Named::Answer, Ok(Settled::State(found))) => {
            let Some(answer) = answer else {
                return Err(differ(""));
            };
            match parse_frozen_approx_expected(split_answer(answer).text, &mut wide()) {
                Ok(FrozenApproxExpected::State(expected_state)) if expected_state == *found => {
                    Ok(())
                }
                _ => Err(differ("")),
            }
        }
        (Named::Answer, Ok(Settled::Value(Answer::Truth(found)))) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let exp_truth = match answer {
                "true" | "True" => Truth::True,
                "false" | "False" => Truth::False,
                "unknown" | "Unknown" => Truth::Unknown,
                other => {
                    return Err(differ(&format!(", and `{other}` is not a truth keyword")));
                }
            };
            if *found == exp_truth {
                Ok(())
            } else {
                Err(differ(""))
            }
        }
        (
            Named::Answer,
            Ok(Settled::Value(
                Answer::Text(value)
                | Answer::List(value)
                | Answer::Tuple(value)
                | Answer::Record(value)
                | Answer::Map(value),
            )),
        ) => {
            let Some(answer) = answer else {
                return Err(differ(", and the row has no answer"));
            };
            let c = &mut wide();
            let expected = parse_literal(answer, c).map_err(|error| {
                differ(&format!(
                    ", and the expected collection fails to parse with {:?}",
                    error.kind()
                ))
            })?;
            match value.stored_eq(&expected, c) {
                Ok(true) => Ok(()),
                Ok(false) => Err(differ("")),
                Err(error) => Err(differ(&format!(
                    ", and the collection comparison failed with {:?}",
                    error.kind()
                ))),
            }
        }
        (Named::Answer, Ok(Settled::Value(_))) => Err(differ(
            ", and no comparison exists yet for this kind of value",
        )),
        (Named::State(state), Ok(Settled::State(found))) if state == *found => Ok(()),
        (Named::Error(kind), Err(error)) if error.kind() == kind => match field {
            Some(field)
                if kind == ErrorKind::ResourceLimit
                    && error.exceeded().map(LimitExceeded::id) != Some(&LimitId::Field(field)) =>
            {
                Err(differ(&format!(
                    ", where the row sets {}",
                    LimitId::Field(field).name()
                )))
            }
            _ => Ok(()),
        },
        _ => Err(differ("")),
    }
}

/// Parsed fields of a frozen `series(...)` expectation from the earlier
/// implementation.
struct ParsedSeriesExpected {
    variable: String,
    center: Term,
    order: u64,
    coefficients: Option<Vec<(i64, Term)>>,
    condition: Term,
}

/// Finds the byte offset of `needle` in `haystack` at parenthesis depth 0.
fn find_top_level(haystack: &str, needle: &str) -> Option<usize> {
    let mut depth = 0_usize;
    let bytes = haystack.as_bytes();
    let needle_bytes = needle.as_bytes();
    if needle_bytes.is_empty() || needle_bytes.len() > bytes.len() {
        return None;
    }
    let mut i = 0_usize;
    while i + needle_bytes.len() <= bytes.len() {
        if depth == 0 && &bytes[i..i + needle_bytes.len()] == needle_bytes {
            return Some(i);
        }
        match bytes[i] {
            b'(' => depth += 1,
            b')' => depth = depth.checked_sub(1)?,
            _ => {}
        }
        i += 1;
    }
    None
}

/// Splits `s` on `", "` strictly at parenthesis depth 0 so commas inside calls
/// such as `rootn(2, 256)` are not split.
fn split_top_level_commas(s: &str) -> Result<Vec<&str>, String> {
    let mut parts = Vec::new();
    let mut depth = 0_usize;
    let mut start = 0_usize;
    let bytes = s.as_bytes();
    let mut i = 0_usize;
    while i < bytes.len() {
        match bytes[i] {
            b'(' => depth += 1,
            b')' => {
                depth = depth.checked_sub(1).ok_or_else(|| {
                    "unbalanced close parenthesis in series coefficients".to_owned()
                })?;
            }
            b',' if depth == 0 => {
                if bytes.get(i + 1) != Some(&b' ') {
                    return Err("expected space after comma in series coefficients".to_owned());
                }
                parts.push(&s[start..i]);
                i += 2;
                start = i;
                continue;
            }
            _ => {}
        }
        i += 1;
    }
    if depth != 0 {
        return Err("unclosed parenthesis in series coefficients".to_owned());
    }
    parts.push(&s[start..]);
    Ok(parts)
}

/// Parses a frozen `series(...)` expectation string into its variable, center,
/// order, optional coefficient list, and source condition (ignoring the source
/// term text and any unconditional `assuming {…}` suffix on the source).
fn parse_series_expected(text: &str, c: &mut Context) -> Result<ParsedSeriesExpected, String> {
    let inner = text
        .strip_prefix("series(")
        .and_then(|s| s.strip_suffix(')'))
        .ok_or_else(|| "the expected series lacks `series(...)`".to_owned())?;
    let (var_str, rest) = inner
        .split_once(", center: ")
        .ok_or_else(|| "the expected series lacks `, center: `".to_owned())?;
    if var_str.is_empty() {
        return Err("the expected series has an empty variable".to_owned());
    }
    let order_sep = find_top_level(rest, ", order: ")
        .ok_or_else(|| "the expected series lacks `, order: `".to_owned())?;
    let center_str = &rest[..order_sep];
    let after_center = &rest[order_sep + ", order: ".len()..];
    let semi_pos = find_top_level(after_center, "; ")
        .ok_or_else(|| "the expected series lacks `; `".to_owned())?;
    let order_str = &after_center[..semi_pos];
    let body = &after_center[semi_pos + "; ".len()..];

    let order: u64 = order_str
        .parse()
        .map_err(|_| format!("the expected series order `{order_str}` is not a u64"))?;
    let center = parse(center_str, c).map_err(|error| {
        format!(
            "the expected series center `{center_str}` fails to parse with {:?}",
            error.kind()
        )
    })?;

    let (coefficients, source_str) = if let Some(src) = body.strip_prefix("unevaluated; source: ") {
        (None, src)
    } else if let Some(after_coeffs) = body.strip_prefix("coefficients: [") {
        let rem_sep = find_top_level(after_coeffs, "]; ")
            .ok_or_else(|| "the expected series lacks `]; ` after coefficients".to_owned())?;
        let coeffs_str = &after_coeffs[..rem_sep];
        let after_coeffs_end = &after_coeffs[rem_sep + "]; ".len()..];
        let src_sep = find_top_level(after_coeffs_end, "; source: ")
            .ok_or_else(|| "the expected series lacks `; source: `".to_owned())?;
        let rem_str = &after_coeffs_end[..src_sep];
        let expected_rem = format!("O(({var_str}-({center_str}))^{order_str})");
        if rem_str != expected_rem {
            return Err(format!(
                "the expected series remainder `{rem_str}` does not match `{expected_rem}`"
            ));
        }
        let src = &after_coeffs_end[src_sep + "; source: ".len()..];
        let mut parsed = Vec::new();
        if !coeffs_str.is_empty() {
            for entry in split_top_level_commas(coeffs_str)? {
                let (k_str, t_str) = entry
                    .split_once(": ")
                    .ok_or_else(|| format!("the expected series entry `{entry}` lacks `: `"))?;
                let k: i64 = k_str
                    .parse()
                    .map_err(|_| format!("the expected series power `{k_str}` is not an i64"))?;
                let term = parse(t_str, c).map_err(|error| {
                    format!(
                        "the expected series coefficient `{t_str}` fails to parse with {:?}",
                        error.kind()
                    )
                })?;
                parsed.push((k, term));
            }
        }
        (Some(parsed), src)
    } else {
        return Err(
            "the expected series body is neither `coefficients: [...]` nor `unevaluated`"
                .to_owned(),
        );
    };

    let cond_str = split_answer(source_str).condition.unwrap_or("true");
    let condition = parse_condition(cond_str, c).map_err(|error| {
        format!(
            "the expected series condition `{cond_str}` fails to parse with {:?}",
            error.kind()
        )
    })?;

    Ok(ParsedSeriesExpected {
        variable: var_str.to_owned(),
        center,
        order,
        coefficients,
        condition,
    })
}

/// Parses `"quotient: <q>\nremainder: <r>"` from a CLI case expectation.
fn parse_divrem_expected(text: &str, c: &mut Context) -> Result<(Term, Term), String> {
    let rest = text
        .strip_prefix("quotient: ")
        .ok_or_else(|| "the expected divrem lacks `quotient: `".to_owned())?;
    let (q_str, r_str) = rest
        .split_once("\nremainder: ")
        .ok_or_else(|| "the expected divrem lacks `\\nremainder: `".to_owned())?;
    let q =
        parse(q_str, c).map_err(|e| format!("expected quotient fails to parse: {:?}", e.kind()))?;
    let r = parse(r_str, c)
        .map_err(|e| format!("expected remainder fails to parse: {:?}", e.kind()))?;
    Ok((q, r))
}

/// Parses `"left: <s>\nright: <t>\ngcd: <g>"` from a CLI case expectation.
fn parse_gcdex_expected(text: &str, c: &mut Context) -> Result<(Term, Term, Term), String> {
    let rest = text
        .strip_prefix("left: ")
        .ok_or_else(|| "the expected gcdex lacks `left: `".to_owned())?;
    let (s_str, rest) = rest
        .split_once("\nright: ")
        .ok_or_else(|| "the expected gcdex lacks `\\nright: `".to_owned())?;
    let (t_str, g_str) = rest
        .split_once("\ngcd: ")
        .ok_or_else(|| "the expected gcdex lacks `\\ngcd: `".to_owned())?;
    let s = parse(s_str, c).map_err(|e| format!("expected left fails to parse: {:?}", e.kind()))?;
    let t =
        parse(t_str, c).map_err(|e| format!("expected right fails to parse: {:?}", e.kind()))?;
    let g = parse(g_str, c).map_err(|e| format!("expected gcd fails to parse: {:?}", e.kind()))?;
    Ok((s, t, g))
}

/// Parsed square-free decomposition: leading coefficient and `(factor, multiplicity)` list.
type ParsedSquarefree = (Rational, Vec<(Polynomial<Rationals>, u64)>);

/// Parses a `squarefree` expectation string into `(leading, Vec<(factor, multiplicity)>)`.
fn parse_squarefree_expected(
    text: &str,
    variable: &str,
    c: &mut Context,
) -> Result<ParsedSquarefree, String> {
    let ring = PolynomialRing::new(Rationals, variable, c)
        .map_err(|e| format!("variable fails: {:?}", e.kind()))?;
    let mut parts = Vec::new();
    let mut depth = 0_usize;
    let mut start = 0_usize;
    for (idx, ch) in text.char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => {
                if depth == 0 {
                    return Err("unbalanced `)` in expected squarefree".to_owned());
                }
                depth -= 1;
            }
            '*' if depth == 0 => {
                if start == idx {
                    return Err("empty factor in expected squarefree".to_owned());
                }
                parts.push(&text[start..idx]);
                start = idx + 1;
            }
            _ => {}
        }
    }
    if depth != 0 {
        return Err("unclosed `(` in expected squarefree".to_owned());
    }
    if start >= text.len() {
        return Err("trailing `*` or empty expected squarefree".to_owned());
    }
    parts.push(&text[start..]);

    let parse_factor =
        |seg: &str, c: &mut Context| -> Result<(Polynomial<Rationals>, u64), String> {
            let inner = seg
                .strip_prefix('(')
                .ok_or_else(|| format!("expected factor `(` in {seg:?}"))?;
            let mut d = 1_usize;
            let mut close = None;
            for (idx, ch) in inner.char_indices() {
                match ch {
                    '(' => d += 1,
                    ')' => {
                        d -= 1;
                        if d == 0 {
                            close = Some(idx);
                            break;
                        }
                    }
                    _ => {}
                }
            }
            let close = close.ok_or_else(|| format!("unclosed factor in {seg:?}"))?;
            let poly_str = &inner[..close];
            let tail = &inner[close + 1..];
            let mult = if tail.is_empty() {
                1
            } else if let Some(exp) = tail.strip_prefix('^') {
                let m = exp
                    .parse::<u64>()
                    .map_err(|_| format!("invalid multiplicity in {seg:?}"))?;
                if m == 0 {
                    return Err(format!("zero multiplicity in {seg:?}"));
                }
                m
            } else {
                return Err(format!("unexpected trailing text in {seg:?}"));
            };
            let term =
                parse(poly_str, c).map_err(|e| format!("factor fails to parse: {:?}", e.kind()))?;
            let poly = ring
                .expand(&term, c)
                .map_err(|e| format!("factor is not polynomial: {:?}", e.kind()))?;
            Ok((poly, mult))
        };

    if parts.len() == 1 {
        if text.starts_with('(') {
            let (factor, mult) = parse_factor(text, c)?;
            return Ok((Rational::from(1_i64), vec![(factor, mult)]));
        }
        let term = parse(text, c)
            .map_err(|e| format!("expected squarefree fails to parse: {:?}", e.kind()))?;
        if let Some(num) = term.as_number() {
            return Ok((num.clone(), Vec::new()));
        }
        let poly = ring
            .expand(&term, c)
            .map_err(|e| format!("expected squarefree is not polynomial: {:?}", e.kind()))?;
        return Ok((Rational::from(1_i64), vec![(poly, 1)]));
    }

    let first_is_factor = parts[0].starts_with('(');
    let any_factor_syntax = first_is_factor || parts[1..].iter().any(|seg| seg.starts_with('('));
    if !any_factor_syntax {
        let term = parse(text, c)
            .map_err(|e| format!("expected squarefree fails to parse: {:?}", e.kind()))?;
        let poly = ring
            .expand(&term, c)
            .map_err(|e| format!("expected squarefree is not polynomial: {:?}", e.kind()))?;
        return Ok((Rational::from(1_i64), vec![(poly, 1)]));
    }

    let (leading, factor_parts) = if first_is_factor {
        (Rational::from(1_i64), &parts[..])
    } else {
        let lead_term =
            parse(parts[0], c).map_err(|e| format!("leading fails to parse: {:?}", e.kind()))?;
        let lead = lead_term
            .as_number()
            .ok_or_else(|| "expected leading rational".to_owned())?
            .clone();
        (lead, &parts[1..])
    };
    let mut factors = Vec::with_capacity(factor_parts.len());
    for seg in factor_parts {
        factors.push(parse_factor(seg, c)?);
    }
    Ok((leading, factors))
}

/// Parsed multi-line `apart` expectation: polynomial part, proper terms
/// `(numerator, denominator_base, power)`, and monic domain conditions.
type ParsedPartialFractionsExpected = (
    Polynomial<Rationals>,
    Vec<(Polynomial<Rationals>, Polynomial<Rationals>, u64)>,
    Vec<Polynomial<Rationals>>,
);

/// Finds the byte index in `s` of the `)` closing a leading `(` already stripped.
fn matching_close_paren(s: &str) -> Option<usize> {
    let mut depth = 1_usize;
    for (idx, ch) in s.char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    return Some(idx);
                }
            }
            _ => {}
        }
    }
    None
}

/// Parses a multi-line `apart` CLI expectation:
/// ```text
/// polynomial: <q>
/// terms:
///   (<num>)/(<base>)^<exp>
/// domain: <p> != 0
/// ```
fn parse_partial_fractions_expected(
    text: &str,
    variable: &str,
    c: &mut Context,
) -> Result<ParsedPartialFractionsExpected, String> {
    let ring = PolynomialRing::new(Rationals, variable, c)
        .map_err(|e| format!("variable fails: {:?}", e.kind()))?;
    let mut lines = text.lines();
    let poly_line = lines
        .next()
        .ok_or_else(|| "expected apart output is empty".to_owned())?;
    let poly_str = poly_line
        .strip_prefix("polynomial: ")
        .ok_or_else(|| "expected apart lacks `polynomial: `".to_owned())?;
    let poly_term = parse(poly_str, c)
        .map_err(|e| format!("expected polynomial fails to parse: {:?}", e.kind()))?;
    let poly = ring
        .expand(&poly_term, c)
        .map_err(|e| format!("expected polynomial is not polynomial: {:?}", e.kind()))?;

    let terms_header = lines
        .next()
        .ok_or_else(|| "expected apart lacks `terms:` line".to_owned())?;
    let mut terms = Vec::new();
    let mut domain_line: Option<&str> = None;
    if terms_header == "terms: none" {
        domain_line = lines.next();
    } else if terms_header == "terms:" {
        for line in lines.by_ref() {
            if let Some(item) = line.strip_prefix("  ") {
                let after_num = item
                    .strip_prefix('(')
                    .ok_or_else(|| "expected apart term lacks `(`".to_owned())?;
                let num_close = matching_close_paren(after_num)
                    .ok_or_else(|| "unclosed numerator paren in apart term".to_owned())?;
                let num_str = &after_num[..num_close];
                let after_den = after_num[num_close + 1..]
                    .strip_prefix("/(")
                    .ok_or_else(|| "expected apart term lacks `/(`".to_owned())?;
                let den_close = matching_close_paren(after_den)
                    .ok_or_else(|| "unclosed denominator paren in apart term".to_owned())?;
                let base_str = &after_den[..den_close];
                let exp_str = after_den[den_close + 1..]
                    .strip_prefix('^')
                    .ok_or_else(|| "expected apart term lacks `^`".to_owned())?;
                let exp: u64 = exp_str
                    .parse()
                    .map_err(|_| "invalid apart term power".to_owned())?;
                if exp == 0 {
                    return Err("zero apart term power".to_owned());
                }
                let num_t = parse(num_str, c)
                    .map_err(|e| format!("apart numerator fails to parse: {:?}", e.kind()))?;
                let num_p = ring
                    .expand(&num_t, c)
                    .map_err(|e| format!("apart numerator not polynomial: {:?}", e.kind()))?;
                let base_t = parse(base_str, c)
                    .map_err(|e| format!("apart base fails to parse: {:?}", e.kind()))?;
                let base_p = ring
                    .expand(&base_t, c)
                    .map_err(|e| format!("apart base not polynomial: {:?}", e.kind()))?;
                terms.push((num_p, base_p, exp));
            } else {
                domain_line = Some(line);
                break;
            }
        }
    } else {
        return Err("expected apart lacks `terms:` header".to_owned());
    }

    if lines.next().is_some() {
        return Err("unexpected trailing line in expected apart output".to_owned());
    }

    let mut conditions = Vec::new();
    if let Some(dline) = domain_line {
        let rest = dline
            .strip_prefix("domain: ")
            .ok_or_else(|| "expected apart trailing line lacks `domain: `".to_owned())?;
        for part in rest.split(", ") {
            let lhs = part
                .strip_suffix(" != 0")
                .ok_or_else(|| "expected apart domain clause lacks ` != 0`".to_owned())?;
            let term = parse(lhs, c)
                .map_err(|e| format!("apart domain poly fails to parse: {:?}", e.kind()))?;
            let poly = ring
                .expand(&term, c)
                .map_err(|e| format!("apart domain poly not polynomial: {:?}", e.kind()))?;
            if poly.degree().is_some_and(|d| d >= 1) {
                let monic = ring
                    .monic(&poly, c)
                    .map_err(|e| format!("apart domain monic failed: {:?}", e.kind()))?;
                conditions.push(monic);
            }
        }
    }

    Ok((poly, terms, conditions))
}

/// Parses `"<expr>; domain: all"` or
/// `"<expr>; domain: (<p1>) != 0 and (<p2>) != 0"` into a canonical
/// [`RationalFunction`] and its canonical list of monic domain polynomials.
fn parse_rational_function_expected(
    text: &str,
    variable: &str,
    c: &mut Context,
) -> Result<(RationalFunction, Vec<Polynomial<Rationals>>), String> {
    let (expr_str, domain_str) = text
        .split_once("; domain: ")
        .ok_or_else(|| format!("expected rational function lacks `; domain: `: {text:?}"))?;
    let ring = PolynomialRing::new(Rationals, variable, c)
        .map_err(|e| format!("variable fails: {:?}", e.kind()))?;
    let expr_term = parse(expr_str, c).map_err(|e| {
        format!(
            "expected rational expression fails to parse: {:?}",
            e.kind()
        )
    })?;
    let exp_rf = RationalFunction::from_term(&ring, &expr_term, c).map_err(|e| {
        format!(
            "expected rational expression fails to build: {:?}",
            e.kind()
        )
    })?;
    let mut raw_conds = Vec::new();
    if domain_str != "all" {
        for part in domain_str.split(" and ") {
            let lhs = part
                .strip_suffix(" != 0")
                .ok_or_else(|| format!("expected domain clause lacks ` != 0`: {part:?}"))?;
            let term = parse(lhs, c)
                .map_err(|e| format!("expected domain poly fails to parse: {:?}", e.kind()))?;
            let poly = ring
                .expand(&term, c)
                .map_err(|e| format!("expected domain poly not polynomial: {:?}", e.kind()))?;
            raw_conds.push(poly);
        }
    }
    let zero = ring
        .zero(c)
        .map_err(|e| format!("zero polynomial failed: {:?}", e.kind()))?;
    let one = ring
        .one(c)
        .map_err(|e| format!("one polynomial failed: {:?}", e.kind()))?;
    let canonical_conds = RationalFunction::from_polynomials(&ring, &zero, &one, &raw_conds, c)
        .map_err(|e| format!("expected domain normalization failed: {:?}", e.kind()))?;
    Ok((exp_rf, canonical_conds.conditions().to_vec()))
}

/// Parses a canonical non-negative decimal `usize` without signs or leading zeros.
fn parse_canonical_usize(s: &str, label: &str) -> Result<usize, String> {
    if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) || (s.len() > 1 && s.starts_with('0'))
    {
        return Err(format!("invalid {label} {s:?}"));
    }
    s.parse::<usize>()
        .map_err(|_| format!("invalid {label} {s:?}"))
}

/// Parses `"distinct: <N>\nwith multiplicity: <M>"` from a CLI case expectation.
fn parse_root_count_expected(text: &str) -> Result<(usize, usize), String> {
    let rest = text
        .strip_prefix("distinct: ")
        .ok_or_else(|| "the expected root-count lacks `distinct: `".to_owned())?;
    let (d_str, m_str) = rest
        .split_once("\nwith multiplicity: ")
        .ok_or_else(|| "the expected root-count lacks `\\nwith multiplicity: `".to_owned())?;
    let distinct = parse_canonical_usize(d_str, "distinct count")?;
    let with_multiplicity = parse_canonical_usize(m_str, "multiplicity count")?;
    Ok((distinct, with_multiplicity))
}

/// Structural equality of two canonical multivariate polynomials in the same ring.
fn mpoly_structurally_equal(
    left: &MultivariatePolynomial<Rationals>,
    right: &MultivariatePolynomial<Rationals>,
) -> bool {
    left.monomials() == right.monomials() && left.coefficients() == right.coefficients()
}

/// Parses `"Q[<v1>,<v2>]; order: <order>"` into `(variables, MonomialOrder)`.
fn parse_multivariate_ring_expected(text: &str) -> Result<(Vec<String>, MonomialOrder), String> {
    let rest = text
        .strip_prefix("Q[")
        .ok_or_else(|| format!("expected multivariate ring lacks `Q[`: {text:?}"))?;
    let (vars_str, order_str) = rest
        .split_once("]; order: ")
        .ok_or_else(|| format!("expected multivariate ring lacks `]; order: `: {text:?}"))?;
    let vars = if vars_str.is_empty() {
        Vec::new()
    } else {
        vars_str
            .split(',')
            .map(|v| {
                let name = v.trim();
                if !is_name(name) {
                    return Err(format!("invalid ring variable {name:?}"));
                }
                Ok(name.to_owned())
            })
            .collect::<Result<Vec<_>, _>>()?
    };
    let order = match order_str {
        "lex" => MonomialOrder::Lex,
        "grlex" => MonomialOrder::GradedLex,
        "grevlex" => MonomialOrder::GradedReverseLex,
        other => return Err(format!("unknown expected monomial order {other:?}")),
    };
    Ok((vars, order))
}

/// Parsed multivariate division expectation: quotients and remainder in a ring.
type ParsedMultivariateDivision = (
    Vec<MultivariatePolynomial<Rationals>>,
    MultivariatePolynomial<Rationals>,
);

/// Parses `"quotients: [<q_1>; <q_2>]\nremainder: <r>"` (or single-line `"; remainder: "`)
/// into structural multivariate polynomials in `ring`.
fn parse_multivariate_division_expected(
    text: &str,
    ring: &MultivariateRing<Rationals>,
    c: &mut Context,
) -> Result<ParsedMultivariateDivision, String> {
    let rest = text
        .strip_prefix("quotients: [")
        .ok_or_else(|| format!("expected mdiv lacks `quotients: [`: {text:?}"))?;
    let (quots_str, rem_str) = rest
        .split_once("]\nremainder: ")
        .or_else(|| rest.split_once("]; remainder: "))
        .ok_or_else(|| format!("expected mdiv lacks remainder delimiter: {text:?}"))?;
    let mut quotients = Vec::new();
    if !quots_str.is_empty() {
        for piece in quots_str.split("; ") {
            let term = parse(piece, c)
                .map_err(|e| format!("expected mdiv quotient fails to parse: {:?}", e.kind()))?;
            let poly = ring
                .expand(&term, c)
                .map_err(|e| format!("expected mdiv quotient fails to expand: {:?}", e.kind()))?;
            quotients.push(poly);
        }
    }
    let rem_term = parse(rem_str, c)
        .map_err(|e| format!("expected mdiv remainder fails to parse: {:?}", e.kind()))?;
    let remainder = ring
        .expand(&rem_term, c)
        .map_err(|e| format!("expected mdiv remainder fails to expand: {:?}", e.kind()))?;
    Ok((quotients, remainder))
}

/// Parsed multivariate factorization expectation: ring, leading coefficient, and
/// `(factor, multiplicity)` pairs.
type ParsedMultivariateFactorization = (
    MultivariateRing<Rationals>,
    Rational,
    Vec<(MultivariatePolynomial<Rationals>, u64)>,
);

/// Parses a single `(<poly>)^<mult>` multivariate factor entry into `(poly, mult)`.
fn parse_multivariate_factor_item(
    item: &str,
    ring: &MultivariateRing<Rationals>,
    c: &mut Context,
) -> Result<(MultivariatePolynomial<Rationals>, u64), String> {
    let inner = item
        .strip_prefix('(')
        .ok_or_else(|| format!("expected multivariate factor lacks `(`: {item:?}"))?;
    let close = matching_close_paren(inner)
        .ok_or_else(|| format!("unclosed multivariate factor paren in {item:?}"))?;
    let poly_str = &inner[..close];
    let mult_str = inner[close + 1..]
        .strip_prefix('^')
        .ok_or_else(|| format!("expected multivariate factor lacks `^`: {item:?}"))?;
    let mult: u64 = mult_str
        .parse()
        .map_err(|_| format!("invalid multivariate factor multiplicity {mult_str:?}"))?;
    if mult == 0 {
        return Err(format!("zero multiplicity in {item:?}"));
    }
    let term = parse(poly_str, c).map_err(|e| {
        format!(
            "expected multivariate factor fails to parse: {:?}",
            e.kind()
        )
    })?;
    let poly = ring.expand(&term, c).map_err(|e| {
        format!(
            "expected multivariate factor fails to expand: {:?}",
            e.kind()
        )
    })?;
    Ok((poly, mult))
}

/// Parses a multi-line or single-line `mfactor` expectation into its ring,
/// leading rational coefficient, and canonical factor list.
fn parse_multivariate_factorization_expected(
    text: &str,
    c: &mut Context,
) -> Result<ParsedMultivariateFactorization, String> {
    let rest = text
        .strip_prefix("ring: ")
        .ok_or_else(|| format!("expected mfactor lacks `ring: `: {text:?}"))?;
    let (ring_str, after_ring, multiline) =
        if let Some((r, tail)) = rest.split_once("\ncoefficient: ") {
            (r, tail, true)
        } else if let Some((r, tail)) = rest.split_once("; coefficient: ") {
            (r, tail, false)
        } else {
            return Err(format!(
                "expected mfactor lacks coefficient separator: {text:?}"
            ));
        };
    let (vars, order) = parse_multivariate_ring_expected(ring_str)?;
    let var_refs: Vec<&str> = vars.iter().map(String::as_str).collect();
    let ring = MultivariateRing::new(Rationals, &var_refs, order, c)
        .map_err(|e| format!("expected mfactor ring failed: {:?}", e.kind()))?;
    let (coeff_str, factors_part) = if multiline {
        after_ring
            .split_once("\nfactors:")
            .ok_or_else(|| format!("expected mfactor lacks `\\nfactors:`: {text:?}"))?
    } else {
        after_ring
            .split_once("; factors: ")
            .ok_or_else(|| format!("expected mfactor lacks `; factors: `: {text:?}"))?
    };
    let leading = parse_rational_expected(coeff_str, c)?;
    let mut factors = Vec::new();
    let trimmed = factors_part.trim();
    if trimmed == "none" || trimmed.is_empty() {
        return Ok((ring, leading, factors));
    }
    if multiline {
        for line in factors_part.lines() {
            let item = line.trim();
            if item.is_empty() {
                continue;
            }
            factors.push(parse_multivariate_factor_item(item, &ring, c)?);
        }
    } else {
        for item in factors_part.split(", ") {
            factors.push(parse_multivariate_factor_item(item, &ring, c)?);
        }
    }
    Ok((ring, leading, factors))
}

enum ExpectedRootEntry {
    Rational(Rational, u64),
    Irrational(Polynomial<Rationals>, Rational, Rational, u64),
}

fn parse_rational_expected(text: &str, c: &mut Context) -> Result<Rational, String> {
    let term =
        parse(text, c).map_err(|e| format!("rational {text:?} fails to parse: {:?}", e.kind()))?;
    term.as_number()
        .cloned()
        .ok_or_else(|| format!("expected rational number, got {text:?}"))
}

pub struct FrozenApproxConverged {
    pub bits: u32,
    pub real_lower: Rational,
    pub real_upper: Rational,
    pub imag_lower: Rational,
    pub imag_upper: Rational,
}

pub enum FrozenApproxExpected {
    Converged(Box<FrozenApproxConverged>),
    State(MathState),
}

fn parse_bracket_pair(text: &str, c: &mut Context) -> Result<(Rational, Rational), String> {
    let inner = text
        .strip_prefix('[')
        .and_then(|s| s.strip_suffix(']'))
        .ok_or_else(|| format!("expected bracketed interval `[lo, hi]`, got {text:?}"))?;
    let (lo_s, hi_s) = inner
        .split_once(", ")
        .ok_or_else(|| format!("expected `, ` in interval {text:?}"))?;
    Ok((
        parse_rational_expected(lo_s.trim(), c)?,
        parse_rational_expected(hi_s.trim(), c)?,
    ))
}

pub fn parse_frozen_approx_expected(
    text: &str,
    c: &mut Context,
) -> Result<FrozenApproxExpected, String> {
    let parts: Vec<&str> = text.split("; ").collect();
    let Some(status) = parts.first().and_then(|p| p.strip_prefix("status: ")) else {
        return Err(format!(
            "missing `status: ` prefix in approx answer {text:?}"
        ));
    };
    match status {
        "indeterminate_domain" => return Ok(FrozenApproxExpected::State(MathState::Undecided)),
        "insufficient_precision" => {
            return Ok(FrozenApproxExpected::State(MathState::NotConverged));
        }
        "iteration_limit" => return Ok(FrozenApproxExpected::State(MathState::IterationLimit)),
        "no_bracket" => return Ok(FrozenApproxExpected::State(MathState::NotApplicable)),
        "converged" => {}
        other => return Err(format!("unknown frozen approx status `{other}`")),
    }
    let mut bits = None;
    let mut real_bounds = None;
    let mut imag_bounds = None;
    for part in &parts[1..] {
        if let Some(b) = part.strip_prefix("bits: ") {
            bits = Some(
                b.parse::<u32>()
                    .map_err(|_| format!("invalid frozen approx bits `{b}`"))?,
            );
        } else if let Some(rest) = part.strip_prefix("enclosure: (real: ") {
            real_bounds = Some(parse_bracket_pair(rest, c)?);
        } else if let Some(rest) = part.strip_prefix("imaginary: ") {
            let trimmed = rest
                .strip_suffix(')')
                .ok_or_else(|| format!("expected closing `)` in imaginary enclosure `{rest}`"))?;
            imag_bounds = Some(parse_bracket_pair(trimmed, c)?);
        }
    }
    let bits = bits.ok_or_else(|| format!("missing `bits:` in approx answer {text:?}"))?;
    let (real_lower, real_upper) =
        real_bounds.ok_or_else(|| format!("missing real enclosure in approx answer {text:?}"))?;
    let (imag_lower, imag_upper) =
        imag_bounds.ok_or_else(|| format!("missing imag enclosure in approx answer {text:?}"))?;
    Ok(FrozenApproxExpected::Converged(Box::new(
        FrozenApproxConverged {
            bits,
            real_lower,
            real_upper,
            imag_lower,
            imag_upper,
        },
    )))
}

fn intervals_intersect(
    a_lo: &Rational,
    a_hi: &Rational,
    b_lo: &Rational,
    b_hi: &Rational,
    c: &mut Context,
) -> Result<bool, String> {
    let a_le_b = a_lo
        .compare(b_hi, c)
        .map_err(|e| format!("interval compare failed: {:?}", e.kind()))?
        != Ordering::Greater;
    let b_le_a = b_lo
        .compare(a_hi, c)
        .map_err(|e| format!("interval compare failed: {:?}", e.kind()))?
        != Ordering::Greater;
    Ok(a_le_b && b_le_a)
}

fn verify_approx_enclosure_answer(
    guarantee: Guarantee,
    bits: u32,
    method: NumericMethod,
    got_real: (&Rational, &Rational),
    got_imag: (&Rational, &Rational),
    expected_text: &str,
    c: &mut Context,
) -> Result<(), String> {
    let FrozenApproxExpected::Converged(exp) = parse_frozen_approx_expected(expected_text, c)?
    else {
        return Err("expected non-converged state, observed converged ball".to_owned());
    };
    let FrozenApproxConverged {
        bits: exp_bits,
        real_lower,
        real_upper,
        imag_lower,
        imag_upper,
    } = *exp;
    if guarantee != Guarantee::Certified {
        return Err(format!("expected Certified guarantee, got {guarantee:?}"));
    }
    if bits != exp_bits {
        return Err(format!("expected {exp_bits} bits, got {bits}"));
    }
    if method != NumericMethod::Evaluation {
        return Err(format!("expected Evaluation method, got {method:?}"));
    }
    if !intervals_intersect(got_real.0, got_real.1, &real_lower, &real_upper, c)? {
        return Err(format!(
            "real enclosures are disjoint: got [{}, {}], expected [{}, {}]",
            got_real.0, got_real.1, real_lower, real_upper
        ));
    }
    if !intervals_intersect(got_imag.0, got_imag.1, &imag_lower, &imag_upper, c)? {
        return Err(format!(
            "imaginary enclosures are disjoint: got [{}, {}], expected [{}, {}]",
            got_imag.0, got_imag.1, imag_lower, imag_upper
        ));
    }
    Ok(())
}

/// Parses multi-line `roots`/`refine` CLI expectations (`"[]"` or newline-separated entries).
fn parse_roots_expected(
    text: &str,
    variable: &str,
    c: &mut Context,
) -> Result<Vec<ExpectedRootEntry>, String> {
    if text == "[]" {
        return Ok(Vec::new());
    }
    let ring = PolynomialRing::new(Rationals, variable, c)
        .map_err(|e| format!("variable fails: {:?}", e.kind()))?;
    let mut entries = Vec::new();
    for line in text.lines() {
        let (value_part, mult_str) = line
            .split_once("; multiplicity: ")
            .ok_or_else(|| format!("root line lacks `; multiplicity: `: {line:?}"))?;
        let mult = mult_str
            .parse::<u64>()
            .map_err(|_| format!("invalid multiplicity {mult_str:?}"))?;
        if mult == 0 {
            return Err(format!("zero multiplicity in {line:?}"));
        }
        if let Some(inner) = value_part.strip_prefix("root(") {
            let inner = inner
                .strip_suffix(')')
                .ok_or_else(|| format!("missing closing `)` in {value_part:?}"))?;
            let (poly_str, interval_str) = inner
                .rsplit_once(", (")
                .ok_or_else(|| format!("missing `, (` interval in {value_part:?}"))?;
            let interval_inner = interval_str
                .strip_suffix(')')
                .ok_or_else(|| format!("missing interval `)` in {value_part:?}"))?;
            let (lower_str, upper_str) = interval_inner
                .split_once(", ")
                .ok_or_else(|| format!("missing `, ` in interval {interval_inner:?}"))?;
            let poly_term = parse(poly_str, c)
                .map_err(|e| format!("defining polynomial fails to parse: {:?}", e.kind()))?;
            let poly = ring
                .expand(&poly_term, c)
                .map_err(|e| format!("defining polynomial is not polynomial: {:?}", e.kind()))?;
            let lower = parse_rational_expected(lower_str, c)?;
            let upper = parse_rational_expected(upper_str, c)?;
            entries.push(ExpectedRootEntry::Irrational(poly, lower, upper, mult));
        } else {
            let r = parse_rational_expected(value_part, c)?;
            entries.push(ExpectedRootEntry::Rational(r, mult));
        }
    }
    Ok(entries)
}

/// Verifies `roots` against parsed multi-line CLI expectations, checking counts,
/// multiplicities, monic squarefree defining polynomials, exact bracketing containment,
/// mathematical root equivalence, and optional refinement width bound.
fn verify_roots_answer(
    roots: &RealRoots,
    expected_text: &str,
    refine_width: Option<&str>,
    c: &mut Context,
) -> Result<(), String> {
    let expected = parse_roots_expected(expected_text, roots.variable(), c)?;
    if expected.len() != roots.roots().len() {
        return Err(format!(
            "expected {} distinct roots, found {}",
            expected.len(),
            roots.roots().len()
        ));
    }
    let width_bound = match refine_width {
        Some(width_str) => Some(parse_rational_expected(width_str, c)?),
        None => None,
    };
    let ring = PolynomialRing::new(Rationals, roots.variable(), c)
        .map_err(|e| format!("variable fails: {:?}", e.kind()))?;
    for (exp, found) in expected.iter().zip(roots.roots()) {
        let (found_l, found_u) = found.interval();
        if let Some(max_w) = &width_bound {
            let width = found_u
                .subtract(found_l, c)
                .map_err(|e| format!("width subtract failed: {:?}", e.kind()))?;
            if width
                .compare(max_w, c)
                .map_err(|e| format!("width compare failed: {:?}", e.kind()))?
                == std::cmp::Ordering::Greater
            {
                return Err(format!("refined width {width:?} exceeds {max_w:?}"));
            }
        }
        match exp {
            ExpectedRootEntry::Rational(exp_r, exp_mult) => {
                if found.multiplicity() != *exp_mult || found.rational() != Some(exp_r) {
                    return Err("rational root or multiplicity mismatch".to_owned());
                }
            }
            ExpectedRootEntry::Irrational(exp_poly, exp_l, exp_u, exp_mult) => {
                if found.multiplicity() != *exp_mult {
                    return Err("irrational root multiplicity mismatch".to_owned());
                }
                let Some(found_poly) = found.defining_polynomial() else {
                    return Err("expected irrational root, found rational".to_owned());
                };
                if !found_poly.degree().is_some_and(|d| d >= 2)
                    || found_poly.coefficients().last() != Some(&Rational::from(1_i64))
                {
                    return Err("defining polynomial is not monic of degree >= 2".to_owned());
                }
                let sqf = yun_squarefree(&ring, found_poly, c)
                    .map_err(|e| format!("yun_squarefree failed: {:?}", e.kind()))?;
                if sqf.factors().len() != 1 || sqf.factors()[0].multiplicity() != 1 {
                    return Err("defining polynomial is not squarefree".to_owned());
                }
                if found_poly.degrees() != exp_poly.degrees()
                    || found_poly.coefficients() != exp_poly.coefficients()
                {
                    return Err("defining polynomial mismatch".to_owned());
                }
                if found_l
                    .compare(found_u, c)
                    .map_err(|e| format!("interval compare failed: {:?}", e.kind()))?
                    != std::cmp::Ordering::Less
                    || exp_l
                        .compare(exp_u, c)
                        .map_err(|e| format!("expected interval compare failed: {:?}", e.kind()))?
                        != std::cmp::Ordering::Less
                {
                    return Err("open interval is not ordered".to_owned());
                }
                let found_count = count_real_roots(found_poly, Some(found_l), Some(found_u), c)
                    .map_err(|e| format!("count_real_roots failed: {:?}", e.kind()))?;
                let left_at = count_real_roots(found_poly, Some(found_l), Some(found_l), c)
                    .map_err(|e| format!("count_real_roots failed: {:?}", e.kind()))?;
                let right_at = count_real_roots(found_poly, Some(found_u), Some(found_u), c)
                    .map_err(|e| format!("count_real_roots failed: {:?}", e.kind()))?;
                if found_count.distinct() != 1
                    || left_at.distinct() != 0
                    || right_at.distinct() != 0
                {
                    return Err("found interval does not strictly bracket unique root".to_owned());
                }
                let overlap_l = if found_l
                    .compare(exp_l, c)
                    .map_err(|e| format!("overlap compare failed: {:?}", e.kind()))?
                    == std::cmp::Ordering::Greater
                {
                    found_l
                } else {
                    exp_l
                };
                let overlap_u = if found_u
                    .compare(exp_u, c)
                    .map_err(|e| format!("overlap compare failed: {:?}", e.kind()))?
                    == std::cmp::Ordering::Less
                {
                    found_u
                } else {
                    exp_u
                };
                if overlap_l
                    .compare(overlap_u, c)
                    .map_err(|e| format!("overlap compare failed: {:?}", e.kind()))?
                    != std::cmp::Ordering::Less
                {
                    return Err("found interval does not overlap expected bracket".to_owned());
                }
                let overlap_count = count_real_roots(exp_poly, Some(overlap_l), Some(overlap_u), c)
                    .map_err(|e| format!("overlap count failed: {:?}", e.kind()))?;
                if overlap_count.distinct() != 1 {
                    return Err("overlap does not uniquely bracket expected root".to_owned());
                }
                let exp_isolated = isolate_real_roots(&ring, exp_poly, c)
                    .map_err(|e| format!("isolate_real_roots failed: {:?}", e.kind()))?;
                let exp_l_root = RealRoot::from_rational(exp_l, c)
                    .map_err(|e| format!("from_rational failed: {:?}", e.kind()))?;
                let exp_u_root = RealRoot::from_rational(exp_u, c)
                    .map_err(|e| format!("from_rational failed: {:?}", e.kind()))?;
                let mut matched = 0_usize;
                for candidate in exp_isolated.roots() {
                    let gt_l = candidate
                        .compare(&exp_l_root, c)
                        .map_err(|e| format!("compare failed: {:?}", e.kind()))?
                        == std::cmp::Ordering::Greater;
                    let lt_u = candidate
                        .compare(&exp_u_root, c)
                        .map_err(|e| format!("compare failed: {:?}", e.kind()))?
                        == std::cmp::Ordering::Less;
                    if gt_l && lt_u {
                        if found
                            .compare(candidate, c)
                            .map_err(|e| format!("root compare failed: {:?}", e.kind()))?
                            != std::cmp::Ordering::Equal
                        {
                            return Err("isolated root is not mathematically equal".to_owned());
                        }
                        matched += 1;
                    }
                }
                if matched != 1 {
                    return Err("expected bracket did not isolate a unique root".to_owned());
                }
            }
        }
    }
    Ok(())
}

/// Verifies an isolated `ComplexRoots` answer against the expected frozen
/// newline-separated `<expr>; multiplicity: <N>` lines (or `"[]"`).
fn verify_complex_roots_answer(
    roots: &ComplexRoots,
    expected_text: &str,
    context: &mut Context,
) -> Result<(), String> {
    let trimmed = expected_text.trim();
    if trimmed == "[]" || trimmed.is_empty() {
        return if roots.roots().is_empty() {
            Ok(())
        } else {
            Err(format!("expected empty roots, got {}", roots.roots().len()))
        };
    }
    let mut expected_entries: Vec<(ComplexAlgebraic, u64)> = Vec::new();
    for line in trimmed.lines() {
        let (expr_str, mult_str) = line
            .rsplit_once("; multiplicity: ")
            .ok_or_else(|| format!("malformed expected complex root line `{line}`"))?;
        let mult: u64 = mult_str
            .trim()
            .parse()
            .map_err(|_| format!("invalid multiplicity `{mult_str}`"))?;
        let rewritten = rewrite_frozen_algebraic_literals(expr_str.trim());
        let term = parse(&rewritten, context)
            .map_err(|e| format!("failed to parse complex root `{expr_str}`: {:?}", e.kind()))?;
        let val = evaluate_complex_term(&term, context).map_err(|e| {
            format!(
                "failed to evaluate complex root `{expr_str}`: {:?}",
                e.kind()
            )
        })?;
        expected_entries.push((val, mult));
    }
    if roots.roots().len() != expected_entries.len() {
        return Err(format!(
            "expected {} complex roots, got {}",
            expected_entries.len(),
            roots.roots().len()
        ));
    }
    for (found, (exp_val, exp_mult)) in roots.roots().iter().zip(&expected_entries) {
        if found.multiplicity() != *exp_mult {
            return Err(format!(
                "expected multiplicity {exp_mult}, got {}",
                found.multiplicity()
            ));
        }
        match found.value().equals(exp_val, context) {
            Ok(Evidence::Proved) => {}
            Ok(_) => return Err("complex root value mismatch".to_owned()),
            Err(e) => return Err(format!("complex root comparison failed: {:?}", e.kind())),
        }
    }
    Ok(())
}
