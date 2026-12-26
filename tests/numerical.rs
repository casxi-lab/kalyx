//! Integration tests for `kalyx::numerical`:
//! - pure-rational (zero floating-point) verification of all 360 frozen
//!   reference rows across `mpmath-elementary.tsv` (220 rows),
//!   `mpmath-registry-random.tsv` (110 rows), and `dlmf-elementary.tsv`
//!   (30 rows) at `bits = 128` and `bits = 160`, covering all 19 elementary
//!   kernels plus `RealBall::abs` (20 kernels total);
//! - mechanical structural checks proving the crate contains strictly one
//!   precision-escalation loop (`escalate_precision`) and that in release 0.3
//!   only `approximate` (1 call site) calls it.

#![allow(
    clippy::expect_used,
    clippy::unwrap_used,
    clippy::panic,
    reason = "integration tests unwrap expected outcomes and panic on mismatch"
)]

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use kalyx::context::CancelFlag;
use kalyx::number::{Integer, Rational};
use kalyx::numerical::{
    ComplexBall, NumericMethod, NumericStatus, Precision, RealBall, Rounding, approximate,
};
use kalyx::{Context, Guarantee, Limits, Settled};

const MPMATH_ELEMENTARY: &str = include_str!("fixtures/mpmath-elementary.tsv");
const MPMATH_REGISTRY_RANDOM: &str = include_str!("fixtures/mpmath-registry-random.tsv");
const DLMF_ELEMENTARY: &str = include_str!("fixtures/dlmf-elementary.tsv");

fn ample_ctx() -> Context {
    Context::new(
        Limits::new()
            .with_max_work(500_000_000)
            .with_max_integer_bits(32_768)
            .with_max_nodes(65_536)
            .with_max_storage_bytes(4_194_304),
        CancelFlag::new(),
    )
}

/// Parses an exact signed integer or fraction `"a"` / `"a/b"` into a `Rational`
/// with zero floating-point arithmetic.
fn parse_exact_rational(text: &str, ctx: &mut Context) -> Rational {
    if let Some((num_s, den_s)) = text.split_once('/') {
        let num = parse_signed_int(num_s, ctx);
        let den = parse_signed_int(den_s, ctx);
        Rational::new(num, den, ctx).unwrap_or_else(|e| panic!("invalid rational {text:?}: {e}"))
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

/// Parses an ASCII decimal or scientific-notation string (such as `"0"`, `"1"`,
/// `"-2.2288e-1"`, `"3.14159..."`) into an exact `Rational` with zero
/// floating-point arithmetic.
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

/// Counts significant decimal digits in a decimal/scientific literal.
fn count_sig_digits(text: &str) -> usize {
    let rest = text.strip_prefix('-').unwrap_or(text);
    let mantissa = rest.split(['e', 'E']).next().unwrap_or(rest);
    let digits: String = mantissa.chars().filter(char::is_ascii_digit).collect();
    digits.trim_start_matches('0').len()
}

/// Checks in pure `Rational` arithmetic that the closed intervals
/// `[ball.lower(), ball.upper()]` and `[ref_lo, ref_hi]` intersect.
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

fn eval_real_row(
    function: &str,
    arg_re: &Rational,
    aux_param: &str,
    bits: u32,
    ctx: &mut Context,
) -> (RealBall, NumericMethod) {
    let precision = Precision::new(bits, Rounding::NearestEven, ctx)
        .unwrap()
        .with_guard_bits(16, 256, ctx)
        .unwrap();
    let max_iter = precision.max_iterations();
    let method = match function {
        "abs" => NumericMethod::Interval,
        "sqrt" | "rootn" => NumericMethod::IntegerRoot,
        "pi" => NumericMethod::MachinSeries,
        "exp" => NumericMethod::ExpSeries,
        "log" => NumericMethod::LogSeries,
        "atan" => NumericMethod::AtanSeries,
        "asin" => NumericMethod::AsinAtan,
        "acos" => NumericMethod::AcosAtan,
        "sin" | "cos" => NumericMethod::TrigSeries,
        "tan" => NumericMethod::TanQuotient,
        other => panic!("unexpected real function {other:?}"),
    };
    let result = approximate(
        &precision,
        method,
        |work_bits, c| {
            let arg = RealBall::from_rational(arg_re, work_bits, c)?;
            match function {
                "abs" => Ok(Settled::Value(arg.abs(work_bits, c)?)),
                "sqrt" => arg.root(2, work_bits, c),
                "rootn" => {
                    let deg: u32 = aux_param.parse().expect("valid rootn degree");
                    arg.root(deg, work_bits, c)
                }
                "pi" => RealBall::pi(work_bits, max_iter, c),
                "exp" => arg.enclose_exp(work_bits, max_iter, c),
                "log" => arg.enclose_log(work_bits, max_iter, c),
                "atan" => arg.enclose_atan(work_bits, max_iter, c),
                "asin" => arg.enclose_asin(work_bits, max_iter, c),
                "acos" => arg.enclose_acos(work_bits, max_iter, c),
                "sin" => arg.enclose_sin(work_bits, max_iter, c),
                "cos" => arg.enclose_cos(work_bits, max_iter, c),
                "tan" => arg.enclose_tan(work_bits, max_iter, c),
                other => panic!("unexpected real function {other:?}"),
            }
        },
        ctx,
    )
    .unwrap_or_else(|e| panic!("real {function} failed at {bits} bits: {e}"));

    assert_eq!(
        result.status(),
        NumericStatus::Converged,
        "real {function} did not converge at {bits} bits: {result:?}"
    );
    assert_eq!(result.guarantee(), Guarantee::Certified);
    assert_eq!(result.method(), method);
    (result.enclosure().unwrap().clone(), method)
}

fn eval_complex_row(
    function: &str,
    arg_re: &Rational,
    arg_im: &Rational,
    aux_param: &str,
    bits: u32,
    ctx: &mut Context,
) -> (RealBall, RealBall) {
    let precision = Precision::new(bits, Rounding::NearestEven, ctx)
        .unwrap()
        .with_guard_bits(16, 256, ctx)
        .unwrap();
    let max_iter = precision.max_iterations();

    if function == "abs" || function == "argument" {
        let method = if function == "abs" {
            NumericMethod::IntegerRoot
        } else {
            NumericMethod::ComplexArg
        };
        let res = approximate(
            &precision,
            method,
            |work_bits, c| {
                let re = RealBall::from_rational(arg_re, work_bits, c)?;
                let im = RealBall::from_rational(arg_im, work_bits, c)?;
                let z = ComplexBall::new(&re, &im, c)?;
                if function == "abs" {
                    Ok(Settled::Value(z.abs(work_bits, c)?))
                } else {
                    z.argument(work_bits, max_iter, c)
                }
            },
            ctx,
        )
        .unwrap_or_else(|e| panic!("complex {function} failed at {bits} bits: {e}"));
        assert_eq!(
            res.status(),
            NumericStatus::Converged,
            "complex {function} did not converge at {bits} bits"
        );
        assert_eq!(res.guarantee(), Guarantee::Certified);
        let zero = RealBall::from_rational(&Rational::from(0_i64), bits, ctx).unwrap();
        return (res.enclosure().unwrap().clone(), zero);
    }

    let method = match function {
        "exp" => NumericMethod::ComplexExp,
        "log" => NumericMethod::ComplexLog,
        "sqrt" | "rootn" => NumericMethod::ComplexRoot,
        "sin" | "cos" => NumericMethod::ComplexTrig,
        "tan" => NumericMethod::ComplexTan,
        "power" => NumericMethod::ComplexPower,
        other => panic!("unexpected complex function {other:?}"),
    };
    let pow_exp = if function == "power" {
        let (wr_s, wi_s) = aux_param
            .split_once(',')
            .expect("power aux_param must be re,im");
        Some((
            parse_exact_rational(wr_s, ctx),
            parse_exact_rational(wi_s, ctx),
        ))
    } else {
        None
    };

    let res = approximate(
        &precision,
        method,
        |work_bits, c| {
            let re = RealBall::from_rational(arg_re, work_bits, c)?;
            let im = RealBall::from_rational(arg_im, work_bits, c)?;
            let z = ComplexBall::new(&re, &im, c)?;
            match function {
                "exp" => z.enclose_exp(work_bits, max_iter, c),
                "log" => z.enclose_log(work_bits, max_iter, c),
                "sqrt" => z.root(2, work_bits, max_iter, c),
                "rootn" => {
                    let deg: u32 = aux_param.parse().expect("valid rootn degree");
                    z.root(deg, work_bits, max_iter, c)
                }
                "sin" => z.enclose_sin(work_bits, max_iter, c),
                "cos" => z.enclose_cos(work_bits, max_iter, c),
                "tan" => z.enclose_tan(work_bits, max_iter, c),
                "power" => {
                    let (wr, wi) = pow_exp.as_ref().unwrap();
                    let w_re = RealBall::from_rational(wr, work_bits, c)?;
                    let w_im = RealBall::from_rational(wi, work_bits, c)?;
                    let w = ComplexBall::new(&w_re, &w_im, c)?;
                    z.power(&w, work_bits, max_iter, c)
                }
                other => panic!("unexpected complex function {other:?}"),
            }
        },
        ctx,
    )
    .unwrap_or_else(|e| panic!("complex {function} failed at {bits} bits: {e}"));

    assert_eq!(
        res.status(),
        NumericStatus::Converged,
        "complex {function} did not converge at {bits} bits: {res:?}"
    );
    assert_eq!(res.guarantee(), Guarantee::Certified);
    assert_eq!(res.method(), method);
    let ball = res.enclosure().unwrap();
    (ball.real().clone(), ball.imaginary().clone())
}

fn check_four_header_lines(lines: &[&str], expected_license_substr: &str) {
    assert!(lines.len() >= 5, "fixture must have 4 # headers + col row");
    assert!(lines[0].starts_with("# source: "), "header 1: {}", lines[0]);
    assert!(
        lines[1].starts_with("# precision: "),
        "header 2: {}",
        lines[1]
    );
    assert!(
        lines[2].starts_with("# command: "),
        "header 3: {}",
        lines[2]
    );
    assert!(
        lines[3].starts_with("# license: "),
        "header 4: {}",
        lines[3]
    );
    assert!(
        lines[3].contains(expected_license_substr),
        "license header missing {expected_license_substr:?}: {}",
        lines[3]
    );
}

#[test]
fn mpmath_elementary_220_rows_enclosed_at_128_and_160_bits() {
    let lines: Vec<&str> = MPMATH_ELEMENTARY.lines().collect();
    check_four_header_lines(&lines, "BSD-3-Clause");
    assert!(lines[0].contains("mpmath==1.3.0"));
    assert_eq!(
        lines[4],
        "id\tfunction\tdomain\targ_re\targ_im\taux_param\tref_re_lo\tref_re_hi\tref_im_lo\tref_im_hi"
    );

    let data_lines = &lines[5..];
    assert_eq!(data_lines.len(), 220, "expected 220 rows");

    let mut seen_ids = BTreeSet::new();
    let mut real_counts: BTreeMap<&str, usize> = BTreeMap::new();
    let mut complex_counts: BTreeMap<&str, usize> = BTreeMap::new();

    for (idx, line) in data_lines.iter().enumerate() {
        let cols: Vec<&str> = line.split('\t').collect();
        let [
            id,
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
        assert!(seen_ids.insert(*id), "duplicate fixture id {id}");

        let mut ctx = ample_ctx();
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
            "{id}: ref_re_lo > ref_re_hi"
        );
        assert!(
            !matches!(
                ref_im_lo.compare(&ref_im_hi, &mut ctx).unwrap(),
                Ordering::Greater
            ),
            "{id}: ref_im_lo > ref_im_hi"
        );

        match *domain {
            "real" => {
                *real_counts.entry(*function).or_default() += 1;
                assert_eq!(*arg_im_s, "0", "{id}: real row must have arg_im = 0");
                assert_eq!(*ref_im_lo_s, "0", "{id}: real row must have ref_im_lo = 0");
                assert_eq!(*ref_im_hi_s, "0", "{id}: real row must have ref_im_hi = 0");
                for bits in [128_u32, 160_u32] {
                    let mut c = ample_ctx();
                    let (ball, _method) = eval_real_row(function, &arg_re, aux_param, bits, &mut c);
                    assert!(
                        real_ball_intersects_bracket(&ball, &ref_re_lo, &ref_re_hi, &mut c),
                        "{id} ({function} real at {bits} bits): enclosure {ball} failed to meet [{ref_re_lo_s}, {ref_re_hi_s}]"
                    );
                }
            }
            "complex" => {
                *complex_counts.entry(*function).or_default() += 1;
                for bits in [128_u32, 160_u32] {
                    let mut c = ample_ctx();
                    let (re_ball, im_ball) =
                        eval_complex_row(function, &arg_re, &arg_im, aux_param, bits, &mut c);
                    assert!(
                        real_ball_intersects_bracket(&re_ball, &ref_re_lo, &ref_re_hi, &mut c),
                        "{id} ({function} complex Re at {bits} bits): enclosure {re_ball} failed to meet [{ref_re_lo_s}, {ref_re_hi_s}]"
                    );
                    assert!(
                        real_ball_intersects_bracket(&im_ball, &ref_im_lo, &ref_im_hi, &mut c),
                        "{id} ({function} complex Im at {bits} bits): enclosure {im_ball} failed to meet [{ref_im_lo_s}, {ref_im_hi_s}]"
                    );
                }
            }
            other => panic!("{id}: unknown domain {other:?}"),
        }
    }

    // Verify all 11 real functions (>= 12 rows each), pi (>= 1), and all 10
    // complex kernels (>= 8 rows each), covering all 19 elementary kernels +
    // RealBall::abs = 20 kernels.
    for f in [
        "abs", "sqrt", "rootn", "exp", "log", "atan", "asin", "acos", "sin", "cos", "tan",
    ] {
        assert!(
            real_counts.get(f).copied().unwrap_or(0) >= 12,
            "real {f} has fewer than 12 rows"
        );
    }
    assert!(real_counts.get("pi").copied().unwrap_or(0) >= 1);
    for f in [
        "exp", "log", "sqrt", "rootn", "sin", "cos", "tan", "abs", "argument", "power",
    ] {
        assert!(
            complex_counts.get(f).copied().unwrap_or(0) >= 8,
            "complex {f} has fewer than 8 rows"
        );
    }
}

#[test]
fn mpmath_registry_random_110_rows_enclosed_at_128_and_160_bits() {
    let lines: Vec<&str> = MPMATH_REGISTRY_RANDOM.lines().collect();
    check_four_header_lines(&lines, "BSD-3-Clause");
    assert!(lines[0].contains("mpmath==1.3.0"));
    assert_eq!(
        lines[4],
        "id\tfunction\tdomain\targ_re\targ_im\taux_param\tref_re_lo\tref_re_hi\tref_im_lo\tref_im_hi"
    );

    let data_lines = &lines[5..];
    assert_eq!(data_lines.len(), 110, "expected 110 rows");

    let mut seen_ids = BTreeSet::new();
    let mut counts: BTreeMap<&str, usize> = BTreeMap::new();

    for (idx, line) in data_lines.iter().enumerate() {
        let cols: Vec<&str> = line.split('\t').collect();
        let [
            id,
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
        assert!(seen_ids.insert(*id), "duplicate fixture id {id}");
        assert_eq!(*domain, "real");
        assert_eq!(*arg_im_s, "0");
        assert_eq!(*ref_im_lo_s, "0");
        assert_eq!(*ref_im_hi_s, "0");
        *counts.entry(*function).or_default() += 1;

        let mut ctx = ample_ctx();
        let arg_re = parse_exact_rational(arg_re_s, &mut ctx);
        let ref_re_lo = parse_decimal_rational(ref_re_lo_s, &mut ctx);
        let ref_re_hi = parse_decimal_rational(ref_re_hi_s, &mut ctx);
        assert!(!matches!(
            ref_re_lo.compare(&ref_re_hi, &mut ctx).unwrap(),
            Ordering::Greater
        ));

        for bits in [128_u32, 160_u32] {
            let mut c = ample_ctx();
            let (ball, _method) = eval_real_row(function, &arg_re, aux_param, bits, &mut c);
            assert!(
                real_ball_intersects_bracket(&ball, &ref_re_lo, &ref_re_hi, &mut c),
                "{id} ({function} at {bits} bits): enclosure {ball} failed to meet [{ref_re_lo_s}, {ref_re_hi_s}]"
            );
        }
    }

    assert_eq!(counts.len(), 11);
    for f in [
        "sin", "cos", "tan", "asin", "acos", "atan", "exp", "log", "sqrt", "rootn", "abs",
    ] {
        assert_eq!(counts.get(f).copied().unwrap_or(0), 10, "{f} row count");
    }
}

#[test]
fn dlmf_elementary_30_rows_enclosed_at_128_and_160_bits() {
    let lines: Vec<&str> = DLMF_ELEMENTARY.lines().collect();
    check_four_header_lines(&lines, "17 U.S.C. Section 105");
    assert_eq!(
        lines[4],
        "id\tfunction\targ_re\targ_im\taux_param\tref_lo\tref_hi\tdlmf_citation"
    );

    let data_lines = &lines[5..];
    assert_eq!(data_lines.len(), 30, "expected 30 DLMF rows");

    let mut seen_ids = BTreeSet::new();
    for (idx, line) in data_lines.iter().enumerate() {
        let cols: Vec<&str> = line.split('\t').collect();
        let [
            id,
            function,
            arg_re_s,
            arg_im_s,
            aux_param,
            ref_lo_s,
            ref_hi_s,
            citation,
        ] = cols.as_slice()
        else {
            panic!("row {} must have 8 columns", idx + 1);
        };
        assert!(seen_ids.insert(*id), "duplicate DLMF id {id}");
        assert_eq!(*arg_im_s, "0");

        // Verify per-row citation format:
        // DLMF <chapter>.<section>.<item> (https://dlmf.nist.gov/<ch>.<sec>#<item>)
        let rest = citation
            .strip_prefix("DLMF ")
            .unwrap_or_else(|| panic!("{id}: bad citation prefix {citation:?}"));
        let (code, url_part) = rest
            .split_once(" (https://dlmf.nist.gov/")
            .unwrap_or_else(|| panic!("{id}: bad citation URL {citation:?}"));
        let url_tail = url_part
            .strip_suffix(')')
            .unwrap_or_else(|| panic!("{id}: citation missing ')': {citation:?}"));
        let code_parts: Vec<&str> = code.split('.').collect();
        assert_eq!(
            code_parts.len(),
            3,
            "{id}: expected ch.sec.item in {code:?}"
        );
        let expected_tail = format!("{}.{}#{}", code_parts[0], code_parts[1], code_parts[2]);
        assert_eq!(url_tail, expected_tail, "{id}: mismatched citation URL");

        // Non-exact rows must carry at least 40 significant decimal digits.
        if ref_lo_s != ref_hi_s {
            assert!(
                count_sig_digits(ref_lo_s) >= 40,
                "{id}: ref_lo has <40 sig digits: {ref_lo_s}"
            );
            assert!(
                count_sig_digits(ref_hi_s) >= 40,
                "{id}: ref_hi has <40 sig digits: {ref_hi_s}"
            );
        }

        let mut ctx = ample_ctx();
        let arg_re = parse_exact_rational(arg_re_s, &mut ctx);
        let ref_lo = parse_decimal_rational(ref_lo_s, &mut ctx);
        let ref_hi = parse_decimal_rational(ref_hi_s, &mut ctx);
        assert!(!matches!(
            ref_lo.compare(&ref_hi, &mut ctx).unwrap(),
            Ordering::Greater
        ));

        for bits in [128_u32, 160_u32] {
            let mut c = ample_ctx();
            let (ball, _method) = eval_real_row(function, &arg_re, aux_param, bits, &mut c);
            assert!(
                real_ball_intersects_bracket(&ball, &ref_lo, &ref_hi, &mut c),
                "{id} ({function} at {bits} bits): enclosure {ball} failed to meet [{ref_lo_s}, {ref_hi_s}]"
            );
        }
    }
}

// ---------------------------------------------------------------------------
// Mechanical structural checks (non-test production code under `src/`)

#[derive(Clone, Debug, PartialEq, Eq)]
enum Tok {
    Ident(String),
    Punct(char),
}

fn tokenize_rust(source: &str) -> Vec<Tok> {
    let chars: Vec<char> = source.chars().collect();
    let mut out = Vec::new();
    let mut i = 0;
    while i < chars.len() {
        let ch = chars[i];
        let next = chars.get(i + 1).copied();
        if ch.is_whitespace() {
            i += 1;
        } else if ch == '/' && next == Some('/') {
            while i < chars.len() && chars[i] != '\n' {
                i += 1;
            }
        } else if ch == '/' && next == Some('*') {
            let mut depth = 0_usize;
            while i + 1 < chars.len() {
                if chars[i] == '/' && chars[i + 1] == '*' {
                    depth += 1;
                    i += 2;
                } else if chars[i] == '*' && chars[i + 1] == '/' {
                    depth -= 1;
                    i += 2;
                    if depth == 0 {
                        break;
                    }
                } else {
                    i += 1;
                }
            }
        } else if ch == '"' {
            i += 1;
            while i < chars.len() {
                if chars[i] == '\\' {
                    i += 2;
                } else if chars[i] == '"' {
                    i += 1;
                    break;
                } else {
                    i += 1;
                }
            }
        } else if (ch == 'r' || ch == 'b') && is_raw_or_byte_string(&chars, i) {
            i = skip_raw_or_byte_string(&chars, i);
        } else if ch == '\'' {
            // Skip char literal `'a'` or `'\n'`; keep lifetime `'a` as punct + ident.
            if chars.get(i + 1) == Some(&'\\') {
                i += 2;
                while i < chars.len() && chars[i] != '\'' {
                    i += 1;
                }
                i = (i + 1).min(chars.len());
            } else if chars.get(i + 2) == Some(&'\'') {
                i += 3;
            } else {
                out.push(Tok::Punct('\''));
                i += 1;
            }
        } else if ch == '_' || ch.is_ascii_alphabetic() {
            let start = i;
            while i < chars.len() && (chars[i] == '_' || chars[i].is_ascii_alphanumeric()) {
                i += 1;
            }
            out.push(Tok::Ident(chars[start..i].iter().collect()));
        } else if ch.is_ascii_digit() {
            while i < chars.len() && (chars[i] == '_' || chars[i].is_ascii_alphanumeric()) {
                i += 1;
            }
        } else {
            out.push(Tok::Punct(ch));
            i += 1;
        }
    }
    out
}

fn is_raw_or_byte_string(chars: &[char], start: usize) -> bool {
    let mut i = start;
    if chars.get(i) == Some(&'b') {
        i += 1;
    }
    if chars.get(i) == Some(&'"') {
        return true;
    }
    if chars.get(i) == Some(&'r') {
        i += 1;
        while chars.get(i) == Some(&'#') {
            i += 1;
        }
        return chars.get(i) == Some(&'"');
    }
    false
}

fn skip_raw_or_byte_string(chars: &[char], start: usize) -> usize {
    let mut i = start;
    if chars.get(i) == Some(&'b') {
        i += 1;
    }
    if chars.get(i) == Some(&'"') {
        i += 1;
        while i < chars.len() {
            if chars[i] == '\\' {
                i += 2;
            } else if chars[i] == '"' {
                return i + 1;
            } else {
                i += 1;
            }
        }
        return chars.len();
    }
    // Raw string `r###"..."###`.
    i += 1;
    let mut hashes = 0_usize;
    while chars.get(i) == Some(&'#') {
        hashes += 1;
        i += 1;
    }
    i += 1; // opening '"'
    while i < chars.len() {
        if chars[i] == '"' {
            let mut matched = 0;
            while matched < hashes && chars.get(i + 1 + matched) == Some(&'#') {
                matched += 1;
            }
            if matched == hashes {
                return i + 1 + hashes;
            }
        }
        i += 1;
    }
    chars.len()
}

/// Strips `#[cfg(test)]` items/modules and `#[test]` functions from a token
/// stream so structural checks inspect non-test production code only.
fn strip_test_items(tokens: &[Tok]) -> Vec<Tok> {
    let mut out = Vec::with_capacity(tokens.len());
    let mut i = 0;
    while i < tokens.len() {
        if tokens[i] == Tok::Punct('#')
            && tokens.get(i + 1) == Some(&Tok::Punct('['))
            && let Some((attr_end, is_test_attr)) = parse_attribute(tokens, i)
        {
            if is_test_attr {
                // Skip any chained attributes and then the annotated item.
                let mut j = attr_end;
                while j < tokens.len()
                    && tokens[j] == Tok::Punct('#')
                    && tokens.get(j + 1) == Some(&Tok::Punct('['))
                    && let Some((next_end, _)) = parse_attribute(tokens, j)
                {
                    j = next_end;
                }
                i = skip_item(tokens, j);
                continue;
            }
            out.extend_from_slice(&tokens[i..attr_end]);
            i = attr_end;
            continue;
        }
        out.push(tokens[i].clone());
        i += 1;
    }
    out
}

fn parse_attribute(tokens: &[Tok], start: usize) -> Option<(usize, bool)> {
    // tokens[start] == '#', tokens[start+1] == '['
    let mut depth = 0_usize;
    let mut i = start + 1;
    while i < tokens.len() {
        match tokens[i] {
            Tok::Punct('[') => depth += 1,
            Tok::Punct(']') => {
                depth -= 1;
                if depth == 0 {
                    let inner = &tokens[start + 2..i];
                    let is_test = inner == [Tok::Ident("test".into())]
                        || (inner.len() == 4
                            && inner[0] == Tok::Ident("cfg".into())
                            && inner[1] == Tok::Punct('(')
                            && inner[2] == Tok::Ident("test".into())
                            && inner[3] == Tok::Punct(')'));
                    return Some((i + 1, is_test));
                }
            }
            _ => {}
        }
        i += 1;
    }
    None
}

fn skip_item(tokens: &[Tok], start: usize) -> usize {
    let mut i = start;
    while i < tokens.len() {
        match tokens[i] {
            Tok::Punct(';') => return i + 1,
            Tok::Punct('{') => {
                let mut depth = 0_usize;
                while i < tokens.len() {
                    match tokens[i] {
                        Tok::Punct('{') => depth += 1,
                        Tok::Punct('}') => {
                            depth -= 1;
                            if depth == 0 {
                                return i + 1;
                            }
                        }
                        _ => {}
                    }
                    i += 1;
                }
                return tokens.len();
            }
            _ => i += 1,
        }
    }
    tokens.len()
}

fn collect_non_test_src_files(dir: &Path, root: &Path, out: &mut Vec<(String, Vec<Tok>)>) {
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .collect();
    entries.sort();
    for path in entries {
        if path.is_dir() {
            collect_non_test_src_files(&path, root, out);
            continue;
        }
        if path.extension().and_then(|s| s.to_str()) != Some("rs") {
            continue;
        }
        let rel = path
            .strip_prefix(root)
            .unwrap()
            .to_string_lossy()
            .replace('\\', "/");
        let file_name = path.file_name().and_then(|s| s.to_str()).unwrap_or("");
        if file_name == "tests.rs" || file_name.ends_with("_tests.rs") {
            continue;
        }
        let text = fs::read_to_string(&path).unwrap();
        let prod_tokens = strip_test_items(&tokenize_rust(&text));
        out.push((rel, prod_tokens));
    }
}

fn load_production_src_tokens() -> Vec<(String, Vec<Tok>)> {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let mut files = Vec::new();
    collect_non_test_src_files(&root.join("src"), &root, &mut files);
    assert!(!files.is_empty(), "expected Rust source files under src/");
    files
}

/// Extracts the token slice of the body `{ ... }` of `fn <name>` in `tokens`.
fn find_fn_body<'a>(tokens: &'a [Tok], fn_name: &str) -> Option<&'a [Tok]> {
    let mut i = 0;
    while i + 1 < tokens.len() {
        if tokens[i] == Tok::Ident("fn".into()) && tokens[i + 1] == Tok::Ident(fn_name.into()) {
            let mut j = i + 2;
            while j < tokens.len() && tokens[j] != Tok::Punct('{') {
                if tokens[j] == Tok::Punct(';') {
                    break;
                }
                j += 1;
            }
            if tokens.get(j) == Some(&Tok::Punct('{')) {
                let start = j;
                let mut depth = 0_usize;
                while j < tokens.len() {
                    match tokens[j] {
                        Tok::Punct('{') => depth += 1,
                        Tok::Punct('}') => {
                            depth -= 1;
                            if depth == 0 {
                                return Some(&tokens[start..=j]);
                            }
                        }
                        _ => {}
                    }
                    j += 1;
                }
            }
        }
        i += 1;
    }
    None
}

/// The loop keywords in `tokens`.
fn count_loops(tokens: &[Tok]) -> usize {
    let is_loop =
        |tok: &&Tok| matches!(tok, Tok::Ident(kw) if kw == "loop" || kw == "while" || kw == "for");
    tokens.iter().filter(is_loop).count()
}

/// Mechanical structural check (single precision-escalation loop):
/// 1. `fn escalate_precision` is defined strictly once across all non-test
///    files under `src/` (in `src/numerical/driver.rs`).
/// 2. Its body contains strictly 1 loop (`loop`, `while`, or `for`).
/// 3. No other non-test module outside `src/numerical.rs` (`Precision`
///    definition) and `src/numerical/driver.rs` reads `initial_guard_bits` or
///    `max_guard_bits`, except `src/encoding/numerics.rs`, which writes the
///    fields of a stored `Precision` and contains no loop, proving no second
///    precision-escalation loop exists.
#[test]
fn crate_contains_exactly_one_precision_escalation_loop() {
    let files = load_production_src_tokens();
    let mut driver_defs = Vec::new();
    let mut stray_guard_uses = Vec::new();

    for (rel, tokens) in &files {
        for i in 0..tokens.len().saturating_sub(1) {
            if tokens[i] == Tok::Ident("fn".into())
                && tokens[i + 1] == Tok::Ident("escalate_precision".into())
            {
                driver_defs.push(rel.clone());
            }
        }
        if rel == "src/encoding/numerics.rs" {
            assert_eq!(count_loops(tokens), 0, "the encoder of the guards loops");
        } else if rel != "src/numerical.rs" && rel != "src/numerical/driver.rs" {
            for tok in tokens {
                if matches!(
                    tok,
                    Tok::Ident(name)
                        if name == "initial_guard_bits" || name == "max_guard_bits"
                ) {
                    stray_guard_uses.push(rel.clone());
                }
            }
        }
    }

    assert_eq!(
        driver_defs,
        vec!["src/numerical/driver.rs".to_owned()],
        "expected strictly 1 definition of escalate_precision in src/numerical/driver.rs"
    );
    assert!(
        stray_guard_uses.is_empty(),
        "guard-bit escalation fields must not be read outside src/numerical.rs, src/numerical/driver.rs and src/encoding/numerics.rs: {stray_guard_uses:?}"
    );

    let (_, driver_tokens) = files
        .iter()
        .find(|(rel, _)| rel == "src/numerical/driver.rs")
        .unwrap();
    let body =
        find_fn_body(driver_tokens, "escalate_precision").expect("escalate_precision body found");
    let loop_count = count_loops(body);
    assert_eq!(
        loop_count, 1,
        "escalate_precision must contain strictly 1 loop, found {loop_count}"
    );
}

/// Mechanical structural check (call-site count = 1 in release 0.3):
/// Across all non-test production code under `src/`, `escalate_precision` is
/// called at strictly 1 call site, and that sole call site is inside
/// `approximate` in `src/numerical/driver.rs`.
#[test]
fn only_approximate_calls_escalate_precision_in_release_0_3() {
    let files = load_production_src_tokens();
    let mut call_sites = Vec::new();

    for (rel, tokens) in &files {
        for i in 0..tokens.len().saturating_sub(1) {
            if tokens[i] == Tok::Ident("escalate_precision".into()) {
                let is_def = i > 0 && tokens[i - 1] == Tok::Ident("fn".into());
                let is_call = tokens[i + 1] == Tok::Punct('(')
                    || (tokens[i + 1] == Tok::Punct(':')
                        && tokens.get(i + 2) == Some(&Tok::Punct(':'))
                        && tokens.get(i + 3) == Some(&Tok::Punct('<')));
                if !is_def && is_call {
                    call_sites.push(rel.clone());
                }
            }
        }
    }

    assert_eq!(
        call_sites,
        vec!["src/numerical/driver.rs".to_owned()],
        "expected strictly 1 call site of escalate_precision in release 0.3, found {call_sites:?}"
    );

    let (_, driver_tokens) = files
        .iter()
        .find(|(rel, _)| rel == "src/numerical/driver.rs")
        .unwrap();
    let approx_body = find_fn_body(driver_tokens, "approximate").expect("approximate body found");
    let calls_in_approx = approx_body
        .windows(2)
        .filter(|w| w[0] == Tok::Ident("escalate_precision".into()) && w[1] == Tok::Punct('('))
        .count();
    assert_eq!(
        calls_in_approx, 1,
        "sole call site of escalate_precision must reside in approximate"
    );
}

/// Mechanical structural check: `NonConvergedStatus::InsufficientPrecision` is
/// constructed only in `src/numerical/result.rs` (convergence assessment).
#[test]
fn insufficient_precision_is_only_constructed_in_result_assessment() {
    let files = load_production_src_tokens();
    let mut non_result_sites = Vec::new();
    for (rel, tokens) in &files {
        if rel == "src/numerical/result.rs" {
            continue;
        }
        for tok in tokens {
            if tok == &Tok::Ident("InsufficientPrecision".into()) {
                non_result_sites.push(rel.clone());
            }
        }
    }
    assert!(
        non_result_sites.is_empty(),
        "InsufficientPrecision must only be constructed in src/numerical/result.rs, found in {non_result_sites:?}"
    );
}

/// Mechanical structural check (zero floating point in field-9 & command numerical
/// implementation):
/// 1. `src/command/numerical.rs` (and `src/numerical/framework.rs`) contain ZERO
///    floating-point type identifiers (`f32`, `f64`, `binary64`, `Binary64`) and
///    ZERO floating-point formatting traits (`LowerExp`, `UpperExp`) in
///    production tokens.
/// 2. `src/command/numerical.rs` contains ZERO floating-point format specifiers
///    (`{:.`, `{:e`, `{:E`, `{:.*`, `{:0.`, `{:+e`, `{:+E`) or float-to-decimal
///    formatting calls anywhere in its source.
#[test]
fn command_numerical_module_has_zero_floating_point_types_or_formatting() {
    let files = load_production_src_tokens();
    let forbidden_idents = [
        "f32",
        "f64",
        "binary64",
        "Binary64",
        "LowerExp",
        "UpperExp",
        "to_bits",
        "from_bits",
    ];
    for target in ["src/command/numerical.rs", "src/numerical/framework.rs"] {
        let (_, tokens) = files
            .iter()
            .find(|(rel, _)| rel == target)
            .unwrap_or_else(|| panic!("missing {target}"));
        let mut hits = Vec::new();
        for tok in tokens {
            if let Tok::Ident(name) = tok
                && forbidden_idents.contains(&name.as_str())
            {
                hits.push(name.clone());
            }
        }
        assert!(
            hits.is_empty(),
            "{target} must not reference floating-point types or formatting entries: {hits:?}"
        );
    }

    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let src = fs::read_to_string(root.join("src/command/numerical.rs")).unwrap();
    for forbidden_fmt in [
        "{:.",
        "{:e",
        "{:E",
        "{:.*",
        "{:0.",
        "{:+e",
        "{:+E",
        "format_args!(",
    ] {
        assert!(
            !src.contains(forbidden_fmt),
            "src/command/numerical.rs must not contain float formatting entry {forbidden_fmt:?}"
        );
    }
    // Also verify no floating-point literals (e.g. `1.0`, `1e-5`) appear in code
    // lines (outside comments and string literals).
    for (line_no, raw_line) in src.lines().enumerate() {
        let code = raw_line.split("//").next().unwrap_or("");
        let mut in_str = false;
        let mut escape = false;
        let bytes = code.as_bytes();
        let mut i = 0;
        while i < bytes.len() {
            let b = bytes[i];
            if in_str {
                if escape {
                    escape = false;
                } else if b == b'\\' {
                    escape = true;
                } else if b == b'"' {
                    in_str = false;
                }
                i += 1;
                continue;
            }
            if b == b'"' {
                in_str = true;
                i += 1;
                continue;
            }
            if b == b'.'
                && i > 0
                && bytes[i - 1].is_ascii_digit()
                && bytes.get(i + 1).is_some_and(u8::is_ascii_digit)
            {
                panic!(
                    "src/command/numerical.rs:{} contains a floating-point literal: {raw_line}",
                    line_no + 1
                );
            }
            i += 1;
        }
    }
}

// ---------------------------------------------------------------------------
// Ported numerical evaluation tests (13 adapted tests from the earlier
// implementation's `tests/numerics/evaluation.rs`; zero `f64`/libm, fake clock,
// and explicit iteration parameters).

mod evaluation {
    use std::cmp::Ordering;
    use std::process::Command;

    use kalyx::command::{Answer, serialize};
    use kalyx::context::{CancelFlag, Clock, StorageCost};
    use kalyx::number::{Integer, Rational};
    use kalyx::numerical::{
        ComplexBall, ComplexKernel, NumericMethod, NumericStatus, Precision, RealBall, Rounding,
        approximate, assess_real, dispatch_complex, round_rational,
    };
    use kalyx::session::Session;
    use kalyx::value::Value;
    use kalyx::{
        Context, ErrorKind, FaultKind, Guarantee, LimitField, LimitId, Limits, MathState, Request,
        Settled, execute,
    };

    #[derive(Clone, Copy)]
    struct FixedClock(u64);

    impl Clock for FixedClock {
        fn now(&mut self) -> u64 {
            self.0
        }

        fn fork(&self) -> Box<dyn Clock> {
            Box::new(*self)
        }
    }

    fn eval_ctx() -> Context {
        Context::new(Limits::new().with_max_work(500_000_000), CancelFlag::new())
    }

    fn q(num: i64, den: i64, ctx: &mut Context) -> Rational {
        Rational::new(Integer::from(num), Integer::from(den), ctx).unwrap()
    }

    fn pow2_rat(exp: i64, ctx: &mut Context) -> Rational {
        Rational::from(2_i64).power(exp, ctx).unwrap()
    }

    fn abs_rat(x: &Rational, ctx: &mut Context) -> Rational {
        if x.is_negative() {
            x.negate(ctx).unwrap()
        } else {
            x.clone()
        }
    }

    fn prec(bits: u32, ctx: &mut Context) -> Precision {
        Precision::new(bits, Rounding::NearestEven, ctx).unwrap()
    }

    fn approx_req(precision: &str, scope: &str, input: &str, bindings: &[&str]) -> Request {
        let mut req = Request::new("approx", "", input)
            .with_operand("precision", precision)
            .with_operand("scope", scope);
        for &binding in bindings {
            req = req.with_operand("binding", binding);
        }
        req
    }

    /// Independent pure-rational binary grid-search rounding oracle: finds the
    /// power of two `u` with `u <= |x| < 2*u`, places `|x|` between consecutive
    /// multiples of `u / 2^(bits - 1)`, and selects the rounded grid point.
    fn reference_round(x: &Rational, bits: u32, mode: Rounding, ctx: &mut Context) -> Rational {
        if x.is_zero() {
            return x.clone();
        }
        let negative = x.is_negative();
        let magnitude = abs_rat(x, ctx);
        let two = Rational::from(2_i64);
        let mut unit = Rational::from(1_i64);
        while magnitude.compare(&unit, ctx).unwrap() == Ordering::Less {
            unit = unit.divide(&two, ctx).unwrap();
        }
        loop {
            let twice = unit.multiply(&two, ctx).unwrap();
            if magnitude.compare(&twice, ctx).unwrap() == Ordering::Less {
                break;
            }
            unit = twice;
        }
        let step_scale = pow2_rat(i64::from(bits - 1), ctx);
        unit = unit.divide(&step_scale, ctx).unwrap();
        let scaled = magnitude.divide(&unit, ctx).unwrap();
        let floor_int = scaled
            .numerator()
            .divide_with_remainder(scaled.denominator(), ctx)
            .unwrap()
            .quotient()
            .clone();
        let floor_rat = Rational::from(floor_int.clone());
        let remainder = scaled.subtract(&floor_rat, ctx).unwrap();
        let odd = !floor_int
            .divide_with_remainder(&Integer::from(2_i64), ctx)
            .unwrap()
            .remainder()
            .is_zero();
        let half = q(1, 2, ctx);
        let increment = !remainder.is_zero()
            && match mode {
                Rounding::AwayFromZero => true,
                Rounding::Up => !negative,
                Rounding::Down => negative,
                Rounding::TowardZero => false,
                Rounding::NearestEven => match remainder.compare(&half, ctx).unwrap() {
                    Ordering::Greater => true,
                    Ordering::Equal => odd,
                    Ordering::Less => false,
                },
                _ => panic!("unexpected rounding mode"),
            };
        let integer = if increment {
            floor_rat.add(&Rational::from(1_i64), ctx).unwrap()
        } else {
            floor_rat
        };
        let rounded = integer.multiply(&unit, ctx).unwrap();
        if negative {
            rounded.negate(ctx).unwrap()
        } else {
            rounded
        }
    }

    mod examples {
        use super::*;

        #[test]
        fn ex1_rounding_modes_bracket_the_exact_value() {
            let c = &mut eval_ctx();
            for (num, den, mode, exp_num, exp_den) in [
                (7, 4, Rounding::NearestEven, 2, 1),
                (7, 4, Rounding::Down, 3, 2),
                (7, 4, Rounding::Up, 2, 1),
                (7, 4, Rounding::TowardZero, 3, 2),
                (7, 4, Rounding::AwayFromZero, 2, 1),
                (-7, 4, Rounding::NearestEven, -2, 1),
                (-7, 4, Rounding::Down, -2, 1),
                (-7, 4, Rounding::Up, -3, 2),
                (-7, 4, Rounding::TowardZero, -3, 2),
                (-7, 4, Rounding::AwayFromZero, -2, 1),
            ] {
                let value = q(num, den, c);
                let expected = q(exp_num, exp_den, c);
                let rounded = round_rational(&value, 2, mode, c).unwrap();
                assert_eq!(rounded.value(), &expected, "{value} {mode}");
                assert_eq!(rounded.relation(), expected.compare(&value, c).unwrap());
            }
            let third = round_rational(&q(1, 3, c), 4, Rounding::NearestEven, c).unwrap();
            assert_eq!(third.value(), &q(11, 32, c));
            assert_eq!(third.relation(), Ordering::Greater);

            let output = Command::new(env!("CARGO_BIN_EXE_kalyx"))
                .args([
                    "--operand",
                    "bits=2",
                    "--operand",
                    "rounding=nearest",
                    "round",
                    "7/4",
                ])
                .output()
                .unwrap();
            assert!(output.status.success());
            assert!(output.stderr.is_empty());
            let line = String::from_utf8(output.stdout).unwrap();
            let fields: Vec<&str> = line.trim_end_matches('\n').split('\t').collect();
            assert_eq!(fields.len(), 8);
            assert_eq!(fields[0], "answer");
            assert_eq!(fields[4], "rounded-real");
            assert_eq!(
                fields[5],
                "2; bits: 2; rounding: nearest; relation: Greater"
            );
        }

        #[test]
        fn ex2_inputs_are_enclosed_exactly_or_rounded_outward() {
            let c = &mut eval_ctx();
            let exact = q(3, 8, c);
            let point = RealBall::from_rational(&exact, 8, c).unwrap();
            assert!(point.is_singleton());
            assert_eq!(point.lower(), &exact);
            assert_eq!(point.upper(), &exact);

            let third_val = q(1, 3, c);
            let third = RealBall::from_rational(&third_val, 8, c).unwrap();
            assert!(!third.is_singleton());
            assert_eq!(
                (third.lower(), third.upper()),
                (&q(85, 256, c), &q(171, 512, c))
            );
            assert!(third.contains(&third_val, c).unwrap());

            assert_eq!(
                RealBall::from_bounds(&q(2, 1, c), &q(1, 1, c), 8, c)
                    .unwrap_err()
                    .kind(),
                ErrorKind::Fault(FaultKind::InvalidInterval)
            );
        }

        #[test]
        fn ex3_precision_defaults_follow_the_target_bits() {
            let c = &mut eval_ctx();
            let p = prec(53, c);
            assert_eq!(
                p.to_string(),
                "bits: 53; rounding: nearest; abs: 1/4503599627370496; \
                 rel: 1/4503599627370496; guards: 16..256; iterations: 4096"
            );
            let mut narrow =
                Context::new(Limits::new().with_max_integer_bits(64), CancelFlag::new());
            let clamped = Precision::new(53, Rounding::NearestEven, &mut narrow).unwrap();
            assert_eq!(
                (clamped.initial_guard_bits(), clamped.max_guard_bits()),
                (11, 11)
            );
            for error in [
                Precision::new(0, Rounding::NearestEven, c).unwrap_err(),
                p.with_tolerances(&q(0, 1, c), &q(0, 1, c), c).unwrap_err(),
                p.with_guard_bits(32, 16, c).unwrap_err(),
            ] {
                assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::OutsideDomain));
            }
            // Iteration caps are explicit request parameters, not derived from `max_nodes`.
            let raised = p.with_max_iterations(8_193, c).unwrap();
            assert_eq!(raised.max_iterations(), 8_193);
        }

        #[test]
        fn ex4_a_converged_result_can_certify_correct_rounding() {
            let c = &mut eval_ctx();
            let req = approx_req("53", "-", "sqrt(2)", &[]);
            let outcome = execute(&req, c);
            let Ok(Settled::Value(Answer::RealBall(ans))) = outcome.result() else {
                panic!("expected converged RealBall for sqrt(2)");
            };
            assert_eq!(ans.guarantee(), Guarantee::Certified);
            assert_eq!(ans.method(), NumericMethod::Evaluation);
            assert_eq!((ans.bits(), ans.working_bits()), (53, 69));

            let real = ans.ball();
            let two = q(2, 1, c);
            let lo_sq = real.lower().multiply(real.lower(), c).unwrap();
            let hi_sq = real.upper().multiply(real.upper(), c).unwrap();
            assert_ne!(lo_sq.compare(&two, c).unwrap(), Ordering::Greater);
            assert_ne!(hi_sq.compare(&two, c).unwrap(), Ordering::Less);

            // Pure-rational 53-bit nearest-even rounding of sqrt(2):
            // 6369051672525773 / 2^52, certified without f64 or libm.
            let expected_rounded = q(6_369_051_672_525_773, 4_503_599_627_370_496, c);
            let half_ulp = pow2_rat(-53, c);
            let below = expected_rounded.subtract(&half_ulp, c).unwrap();
            let above = expected_rounded.add(&half_ulp, c).unwrap();
            assert_eq!(
                below.multiply(&below, c).unwrap().compare(&two, c).unwrap(),
                Ordering::Less
            );
            assert_eq!(
                above.multiply(&above, c).unwrap().compare(&two, c).unwrap(),
                Ordering::Greater
            );

            let rounded_lo = round_rational(real.lower(), 53, Rounding::NearestEven, c).unwrap();
            let rounded_hi = round_rational(real.upper(), 53, Rounding::NearestEven, c).unwrap();
            assert_eq!(rounded_lo.value(), &expected_rounded);
            assert_eq!(rounded_hi.value(), &expected_rounded);

            let err_lo = abs_rat(&expected_rounded.subtract(real.lower(), c).unwrap(), c);
            let err_hi = abs_rat(&expected_rounded.subtract(real.upper(), c).unwrap(), c);
            let error = if err_lo.compare(&err_hi, c).unwrap() == Ordering::Greater {
                err_lo
            } else {
                err_hi
            };
            let ulp52 = pow2_rat(-52, c);
            let tolerance = ulp52
                .add(&ulp52.multiply(real.lower(), c).unwrap(), c)
                .unwrap();
            assert_ne!(error.compare(&tolerance, c).unwrap(), Ordering::Greater);

            let assessed = assess_real(
                real.clone(),
                &prec(53, c),
                NumericMethod::Evaluation,
                ans.working_bits(),
                1,
                c,
            )
            .unwrap();
            assert_eq!(assessed.status(), NumericStatus::Converged);

            let output = Command::new(env!("CARGO_BIN_EXE_kalyx"))
                .args([
                    "--limits",
                    "max_work=50000000",
                    "--operand",
                    "precision=53",
                    "--operand",
                    "scope=-",
                    "approx",
                    "sqrt(2)",
                ])
                .output()
                .unwrap();
            assert!(output.status.success());
            assert!(output.stderr.is_empty());
            let cli_line = String::from_utf8(output.stdout).unwrap();
            let lib_line = String::from_utf8(serialize(&outcome, c).unwrap()).unwrap();
            assert_eq!(cli_line, lib_line);
            assert!(cli_line.contains(
                "; guarantee: certified; bits: 53; working_bits: 69; method: evaluation\t"
            ));
        }

        #[test]
        fn ex5_input_uncertainty_is_retained() {
            let c = &mut eval_ctx();
            let req = approx_req("30", "-", "x", &["x = [1, 2]"]);
            let outcome = execute(&req, c);
            assert_eq!(
                outcome.result().as_ref().unwrap().state(),
                Some(MathState::NotConverged)
            );

            // Driver-level verification: enclosure [1, 2] is retained after all
            // 5 guard-bit attempts (16, 32, 64, 128, 256 -> working_bits = 286).
            let p30 = prec(30, c);
            let one = q(1, 1, c);
            let two = q(2, 1, c);
            let driven = approximate(
                &p30,
                NumericMethod::Evaluation,
                |bits, ctx| {
                    Ok(Settled::Value(RealBall::from_bounds(
                        &one, &two, bits, ctx,
                    )?))
                },
                c,
            )
            .unwrap();
            assert_eq!(driven.status(), NumericStatus::InsufficientPrecision);
            let real = driven.enclosure().unwrap();
            assert_eq!((real.lower(), real.upper()), (&one, &two));
            assert_eq!((driven.attempts(), driven.working_bits()), (5, 286));
            let mid = real.midpoint(c).unwrap();
            let rad = real.radius(c).unwrap();
            assert_eq!(mid, q(3, 2, c));
            assert_eq!(rad, q(1, 2, c));
            let r_lo = round_rational(real.lower(), 30, Rounding::NearestEven, c).unwrap();
            let r_hi = round_rational(real.upper(), 30, Rounding::NearestEven, c).unwrap();
            assert_ne!(r_lo.value(), r_hi.value());
        }

        #[test]
        fn ex6_unresolved_domains_are_statuses_and_violations_are_errors() {
            let c = &mut eval_ctx();

            let pole = execute(&approx_req("30", "-", "1/(x - 3/2)", &["x = [1, 2]"]), c);
            assert_eq!(
                pole.result().as_ref().unwrap().state(),
                Some(MathState::Undecided)
            );

            let guarded = execute(&approx_req("20", "x: positive", "0*x", &["x = -1"]), c);
            assert_eq!(
                guarded.result().as_ref().unwrap_err().kind(),
                ErrorKind::Fault(FaultKind::OutsideDomain)
            );

            let series_prec = prec(40, c).with_max_iterations(1, c).unwrap().to_string();
            let limited = execute(&approx_req(&series_prec, "-", "exp(1)", &[]), c);
            assert_eq!(
                limited.result().as_ref().unwrap().state(),
                Some(MathState::IterationLimit)
            );

            let mut empty = Context::new(Limits::new().with_max_work(0), CancelFlag::new());
            let exhausted = execute(&approx_req("40", "-", "pi", &[]), &mut empty);
            let err = exhausted.result().as_ref().unwrap_err();
            assert_eq!(err.kind(), ErrorKind::ResourceLimit);
            assert_eq!(
                err.exceeded().unwrap().id(),
                &LimitId::Field(LimitField::Work)
            );
        }

        // A cancelled part counts where it has no value itself. The pole beside a
        // `piecewise` is one also where a branch that is not selected holds it, and
        // the pole of such a branch is none of the whole. The bound `t` of a
        // `substitute` is not the `t` that a binding gives a value. A `piecewise` has
        // no value where its condition has no truth value, as `x > 0` at `x = i`.
        // `Undecided` stands where `approx` has no rule for a `substitute` or a
        // `derivative`: the values would be 1, 3, 4, 4 and 4, in the order of the rows.
        #[test]
        fn a_cancelled_call_has_the_domain_of_the_written_expression() {
            const SUM: &str = "x + 0/(x - 1) + piecewise(x > 0, 1, 1/(x - 1))";
            const DIFFERENCE: &str = "substitute(1/t, t = x) - substitute(1/t, t = x)";
            const JUMP: &str = "piecewise(x == 0, 1, 1/x)";
            let is_defined = |part: &str| format!("piecewise(defined({part}), 3, 4)");
            for (input, bindings, expected) in [
                (
                    String::from(SUM),
                    &["x = 1"][..],
                    "error\t0\t0\t0\tOutsideDomain\t",
                ),
                (
                    is_defined(SUM),
                    &["x = 1"],
                    "answer\t0\t0\t0\treal-ball\t[4, 4];",
                ),
                (
                    is_defined(&format!("0*{JUMP}")),
                    &["x = 0"],
                    "answer\t0\t0\t0\treal-ball\t[3, 3];",
                ),
                (
                    String::from("0*substitute(1/t, t = x) + 1"),
                    &["x = 3"],
                    "state\t0\t0\t0\tUndecided\n",
                ),
                (
                    is_defined(DIFFERENCE),
                    &["x = 3", "t = 0"],
                    "state\t0\t0\t0\tUndecided\n",
                ),
                (
                    is_defined("0*substitute(1/t, t = x)"),
                    &["x = 0", "t = 1"],
                    "state\t0\t0\t0\tUndecided\n",
                ),
                (
                    is_defined(&format!("0*derivative({JUMP}, x, 1)")),
                    &["x = 0"],
                    "state\t0\t0\t0\tUndecided\n",
                ),
                (
                    is_defined("0*derivative(piecewise(x > 0, 1/y, 2), y, 1)"),
                    &["x = i", "y = 1"],
                    "state\t0\t0\t0\tUndecided\n",
                ),
                (
                    is_defined("0*piecewise(x > 0, 1/y, 2)"),
                    &["x = i", "y = 1"],
                    "answer\t0\t0\t0\treal-ball\t[4, 4];",
                ),
                (
                    is_defined("0*piecewise(y > 0, 5, 1/piecewise(x > 0, 1, 2))"),
                    &["x = i", "y = 1"],
                    "answer\t0\t0\t0\treal-ball\t[3, 3];",
                ),
                (
                    is_defined("0*piecewise(defined(1/x), 5, 6)"),
                    &["x = 0"],
                    "answer\t0\t0\t0\treal-ball\t[3, 3];",
                ),
                (
                    is_defined("0*piecewise(defined(1/piecewise(x > 0, 1, 2)), 5, 6)"),
                    &["x = i"],
                    "answer\t0\t0\t0\treal-ball\t[3, 3];",
                ),
            ] {
                let c = &mut eval_ctx();
                let outcome = execute(&approx_req("24", "-", &input, bindings), c);
                let line = String::from_utf8(serialize(&outcome, c).unwrap()).unwrap();
                assert!(line.starts_with(expected), "{input}: {line}");
            }
        }
    }

    mod properties {
        use super::*;

        #[test]
        fn binary_rounding_modes_ties_and_exact_dyadic_inputs() {
            let c = &mut eval_ctx();
            for (n, d, bits, want) in [
                (5, 4, 2, 1),
                (7, 4, 2, 2),
                (9, 4, 2, 2),
                (11, 4, 2, 3),
                (15, 4, 2, 4),
            ] {
                for sign in [1, -1] {
                    let input = q(sign * n, d, c);
                    let expected = q(sign * want, 1, c);
                    let r = round_rational(&input, bits, Rounding::NearestEven, c).unwrap();
                    assert_eq!(r.value(), &expected);
                    assert_eq!(r.relation(), r.value().compare(&input, c).unwrap());
                }
            }
            for n in -100..=100 {
                for d in 1..=13 {
                    let x = q(n, d, c);
                    let down = round_rational(&x, 5, Rounding::Down, c).unwrap();
                    let up = round_rational(&x, 5, Rounding::Up, c).unwrap();
                    assert_ne!(down.value().compare(&x, c).unwrap(), Ordering::Greater);
                    assert_ne!(up.value().compare(&x, c).unwrap(), Ordering::Less);
                    let zero = round_rational(&x, 5, Rounding::TowardZero, c).unwrap();
                    let away = round_rational(&x, 5, Rounding::AwayFromZero, c).unwrap();
                    assert_eq!(zero.value(), if n < 0 { up.value() } else { down.value() });
                    assert_eq!(away.value(), if n < 0 { down.value() } else { up.value() });
                }
            }
            // Zero denominator is rejected at construction (kalyx has no unchecked rational).
            assert_eq!(
                Rational::new(Integer::from(1_i64), Integer::from(0_i64), c)
                    .unwrap_err()
                    .kind(),
                ErrorKind::Fault(FaultKind::DivisionByZero)
            );
            for exp in [-200_i64, 200_i64] {
                let x = Rational::from(3_i64)
                    .multiply(&pow2_rat(exp, c), c)
                    .unwrap();
                assert_eq!(
                    round_rational(&x, 2, Rounding::NearestEven, c)
                        .unwrap()
                        .value(),
                    &x
                );
            }
        }

        #[test]
        fn rounding_agrees_with_an_independent_grid_search() {
            let c = &mut eval_ctx();
            let inputs = [
                q(0, 1, c),
                q(1, 3, c),
                q(-1, 7, c),
                q(5, 4, c),
                q(-7, 4, c),
                pow2_rat(-151, c),
                Rational::from(3_i64)
                    .multiply(&pow2_rat(113, c), c)
                    .unwrap(),
                q(17, 29, c),
                q(-1_234_567, 10_000, c),
            ];
            for bits in [2_u32, 7, 31, 83] {
                for x in &inputs {
                    for mode in [
                        Rounding::NearestEven,
                        Rounding::Down,
                        Rounding::Up,
                        Rounding::TowardZero,
                        Rounding::AwayFromZero,
                    ] {
                        let rounded = round_rational(x, bits, mode, c).unwrap();
                        let expected = reference_round(x, bits, mode, c);
                        assert_eq!(rounded.value(), &expected, "{x} at {bits} bits, {mode}");
                        assert_eq!(
                            rounded.relation(),
                            expected.compare(x, c).unwrap(),
                            "{x} at {bits}, {mode}"
                        );
                    }
                }
            }
        }
    }

    mod boundaries {
        use super::*;

        #[test]
        fn a_cap_while_deciding_a_guard_is_an_iteration_limit() {
            let c = &mut eval_ctx();
            let limited = prec(32, c).with_max_iterations(1, c).unwrap().to_string();
            for source in ["1/(exp(x)-2)", "piecewise(defined(asin(exp(x))), 1, 2)"] {
                let out = execute(&approx_req(&limited, "-", source, &["x = 1"]), c);
                assert_eq!(
                    out.result().as_ref().unwrap().state(),
                    Some(MathState::IterationLimit),
                    "{source}"
                );
            }
            let out = execute(
                &approx_req(
                    "32",
                    "-",
                    "piecewise(defined(asin(exp(x))), 1, 2)",
                    &["x = 1"],
                ),
                c,
            );
            let Ok(Settled::Value(Answer::RealBall(ans))) = out.result() else {
                panic!("expected converged RealBall for piecewise guard");
            };
            assert!(ans.ball().contains(&q(2, 1, c), c).unwrap());
        }

        #[test]
        fn adaptive_precision_domain_uncertainty_and_algorithm_limits() {
            let c = &mut eval_ctx();
            let cancel_out = execute(
                &approx_req(
                    "40",
                    "-",
                    "(sqrt(2+1/1000000000000000000000000000000)-sqrt(2))*1000000000000000000000000000000",
                    &[],
                ),
                c,
            );
            let Ok(Settled::Value(Answer::RealBall(ans))) = cancel_out.result() else {
                panic!("expected cancellation expression to converge");
            };
            assert!(
                ans.working_bits() > 56,
                "expected guard escalation > 56, got {}",
                ans.working_bits()
            );

            let wide_x = execute(&approx_req("40", "-", "x", &["x = [1, 2]"]), c);
            assert_eq!(
                wide_x.result().as_ref().unwrap().state(),
                Some(MathState::NotConverged)
            );

            let pole = execute(&approx_req("40", "-", "1/(x - 3/2)", &["x = [1, 2]"]), c);
            assert_eq!(
                pole.result().as_ref().unwrap().state(),
                Some(MathState::Undecided)
            );

            let violated = execute(&approx_req("20", "x: positive", "0*x", &["x = -1"]), c);
            assert_eq!(
                violated.result().as_ref().unwrap_err().kind(),
                ErrorKind::Fault(FaultKind::OutsideDomain)
            );

            let cap_prec = prec(40, c).with_max_iterations(1, c).unwrap().to_string();
            let capped = execute(&approx_req(&cap_prec, "-", "exp(1)", &[]), c);
            assert_eq!(
                capped.result().as_ref().unwrap().state(),
                Some(MathState::IterationLimit)
            );

            let cut_out = execute(
                &approx_req("20", "-", "log(z)", &["z = ([-1, -1], [-1/100, 1/100])"]),
                c,
            );
            assert_eq!(
                cut_out.result().as_ref().unwrap().state(),
                Some(MathState::NotConverged)
            );
            let cut = ComplexBall::new(
                &RealBall::from_rational(&q(-1, 1, c), 80, c).unwrap(),
                &RealBall::from_bounds(&q(-1, 100, c), &q(1, 100, c), 80, c).unwrap(),
                c,
            )
            .unwrap();
            let log_cut = dispatch_complex(ComplexKernel::Log, &cut, &prec(20, c), 80, c).unwrap();
            assert_eq!(log_cut.status(), NumericStatus::InsufficientPrecision);
            assert_eq!(
                log_cut
                    .enclosure()
                    .unwrap()
                    .imaginary()
                    .lower()
                    .compare(&q(-3, 1, c), c)
                    .unwrap(),
                Ordering::Less
            );
            assert_eq!(
                log_cut
                    .enclosure()
                    .unwrap()
                    .imaginary()
                    .upper()
                    .compare(&q(3, 1, c), c)
                    .unwrap(),
                Ordering::Greater
            );
        }
    }

    mod resources {
        use super::*;

        #[test]
        fn numerical_limits_cancellation_and_deadline_are_errors() {
            let req = approx_req("24", "-", "sin(1)", &[]);

            let mut none = Context::new(Limits::new().with_max_work(0), CancelFlag::new());
            let out_none = execute(&req, &mut none);
            assert_eq!(
                out_none.result().as_ref().unwrap_err().kind(),
                ErrorKind::ResourceLimit
            );
            assert_eq!(
                out_none
                    .result()
                    .as_ref()
                    .unwrap_err()
                    .exceeded()
                    .unwrap()
                    .id(),
                &LimitId::Field(LimitField::Work)
            );

            let flag = CancelFlag::new();
            flag.cancel();
            let mut cancelled = Context::new(Limits::new(), flag);
            assert_eq!(
                execute(&req, &mut cancelled)
                    .result()
                    .as_ref()
                    .unwrap_err()
                    .kind(),
                ErrorKind::Cancelled
            );

            let mut expired = Context::with_observers(
                Limits::new(),
                Box::new(FixedClock(10)),
                Box::new(CancelFlag::new()),
            )
            .with_deadline(10);
            assert_eq!(
                execute(&req, &mut expired)
                    .result()
                    .as_ref()
                    .unwrap_err()
                    .kind(),
                ErrorKind::DeadlineExceeded
            );

            let c = &mut eval_ctx();
            let p24 = prec(24, c);
            let mut tight =
                Context::new(Limits::new().with_max_integer_bits(16), CancelFlag::new());
            assert_eq!(
                p24.with_guard_bits(0, 0, &mut tight).unwrap_err().kind(),
                ErrorKind::ResourceLimit
            );
            assert_eq!(
                Precision::new(0, Rounding::NearestEven, c)
                    .unwrap_err()
                    .kind(),
                ErrorKind::Fault(FaultKind::OutsideDomain)
            );
            assert_eq!(
                p24.with_tolerances(&q(0, 1, c), &q(0, 1, c), c)
                    .unwrap_err()
                    .kind(),
                ErrorKind::Fault(FaultKind::OutsideDomain)
            );
            assert_eq!(
                round_rational(&q(1, 3, c), 20, Rounding::Down, c)
                    .unwrap()
                    .relation(),
                Ordering::Less
            );
        }

        #[test]
        fn exact_facts_tight_rounding_and_request_budget_boundaries() {
            let c = &mut eval_ctx();
            let large_out = execute(
                &approx_req(
                    "20",
                    "x: integer",
                    "x",
                    &["x = 1267650600228229401496703205377"],
                ),
                c,
            );
            assert!(matches!(
                large_out.result(),
                Ok(Settled::Value(Answer::RealBall(_)))
            ));

            // Kalyx assesses enclosure width against tolerances: at `bits = 3`
            // with default guards (`16..256`), `working_bits = 19` already gives
            // width `2^-20 < 1/1_000_000` and certifies identical 3-bit endpoint
            // rounding; with `guards: 0..0`, the 3-bit enclosure width exceeds
            // `1/1_000_000` and settles to `NotConverged`.
            let tight_prec = prec(3, c)
                .with_tolerances(&q(1, 1_000_000, c), &q(0, 1, c), c)
                .unwrap();
            let third_out = execute(&approx_req(&tight_prec.to_string(), "-", "1/3", &[]), c);
            let Ok(Settled::Value(Answer::RealBall(third_ans))) = third_out.result() else {
                panic!("expected 1/3 enclosure to satisfy width tolerance at working_bits = 19");
            };
            assert_eq!(third_ans.working_bits(), 19);
            assert_ne!(
                third_ans
                    .ball()
                    .width(c)
                    .unwrap()
                    .compare(&q(1, 1_000_000, c), c)
                    .unwrap(),
                Ordering::Greater
            );
            let r_lo =
                round_rational(third_ans.ball().lower(), 3, Rounding::NearestEven, c).unwrap();
            let r_hi =
                round_rational(third_ans.ball().upper(), 3, Rounding::NearestEven, c).unwrap();
            assert_eq!(r_lo.value(), r_hi.value());

            let no_guard_prec = tight_prec.with_guard_bits(0, 0, c).unwrap();
            let unescalated = execute(&approx_req(&no_guard_prec.to_string(), "-", "1/3", &[]), c);
            assert_eq!(
                unescalated.result().as_ref().unwrap().state(),
                Some(MathState::NotConverged)
            );

            let req = approx_req("24", "-", "sin(1)", &[]);
            let mut measured =
                Context::new(Limits::new().with_max_work(50_000_000), CancelFlag::new());
            let expected = execute(&req, &mut measured);
            let expected_line = serialize(&expected, &mut eval_ctx()).unwrap();
            let work = measured.work_used();
            assert!(work > 0);

            let mut exact = Context::new(Limits::new().with_max_work(work), CancelFlag::new());
            let exact_out = execute(&req, &mut exact);
            assert_eq!(exact.work_used(), work);
            assert_eq!(
                serialize(&exact_out, &mut eval_ctx()).unwrap(),
                expected_line
            );

            let mut short = Context::new(Limits::new().with_max_work(work - 1), CancelFlag::new());
            let short_err = execute(&req, &mut short).into_result().unwrap_err();
            assert_eq!(short_err.kind(), ErrorKind::ResourceLimit);
            assert_eq!(
                short_err.exceeded().unwrap().id(),
                &LimitId::Field(LimitField::Work)
            );

            let zero = RealBall::from_rational(&q(0, 1, c), 8, c).unwrap();
            let mut tight_exp = Context::new(Limits::new().with_max_exponent(1), CancelFlag::new());
            let root_err = zero.root(2, 8, &mut tight_exp).unwrap_err();
            assert_eq!(root_err.kind(), ErrorKind::ResourceLimit);
            assert_eq!(
                root_err.exceeded().unwrap().id(),
                &LimitId::Field(LimitField::Exponent)
            );
        }

        /// Binds `name` in `session` to the value of `request` and returns it.
        fn store(session: &mut Session, name: &str, request: Request) -> Value {
            let request = request.with_context_version(session.version());
            let outcome = session.define(name, &request, &mut eval_ctx());
            let version = session.version();
            assert_eq!(outcome.committed_context_version(), Some(version), "{name}");
            let value = session.get(name, version, &mut eval_ctx()).unwrap();
            value.unwrap()
        }

        // The values of kalyx have no equality, so the copy is compared with the
        // original by its kind, its storage and its text.
        #[test]
        fn precise_and_approximate_domains_are_explicit_and_owned() {
            let c = &mut eval_ctx();
            let mut session = Session::new();
            let precision = Request::new("precision", "", "32").with_operand("rounding", "nearest");
            store(&mut session, "P", precision);
            store(&mut session, "a", Request::new("alg", "", "sqrt(2)"));
            store(&mut session, "z", Request::new("complex", "", "1 + i"));

            // Only a converged result is a value that a name can be bound to.
            let original = store(&mut session, "n", approx_req("P", "-", "sin(a) + z", &[]));
            assert_eq!(original.kind_name(), "complex-ball");
            let copy = store(&mut session, "copy", Request::new("simplify", "", "n"));
            assert_eq!(copy.kind_name(), original.kind_name());
            assert_eq!(copy.storage(), original.storage());
            assert_eq!(copy.display(c).unwrap(), original.display(c).unwrap());

            // An enclosure is no exact number, so only `approx` computes with it.
            let version = session.version();
            let exact = Request::new("eval", "", "n + 1").with_context_version(version);
            let error = session.execute(&exact, c).into_result().unwrap_err();
            assert_eq!(error.kind(), ErrorKind::Fault(FaultKind::Unsupported));
            let approximate = approx_req("P", "-", "n + 1", &[]).with_context_version(version);
            let outcome = session.execute(&approximate, c);
            assert!(matches!(
                outcome.result(),
                Ok(Settled::Value(Answer::ComplexBall(_)))
            ));

            // A definition that fails leaves the session as it was.
            let again = approx_req("P", "-", "sin(a) + z", &[]);
            let current = again.clone().with_context_version(version);
            let twice =
                approx_req("P", "-", "a", &["a = 1", "a = 2"]).with_context_version(version);
            let stale = again.with_context_version(version - 1);
            let none = Limits::new().with_max_work(0);
            for (request, limits, kind) in [
                (
                    &twice,
                    Limits::new(),
                    ErrorKind::Fault(FaultKind::InvalidBinding),
                ),
                (&current, none, ErrorKind::ResourceLimit),
                (
                    &stale,
                    Limits::new(),
                    ErrorKind::Fault(FaultKind::StaleEnvironment),
                ),
            ] {
                let c = &mut Context::new(limits, CancelFlag::new());
                let outcome = session.define("n", request, c);
                assert_eq!(outcome.committed_context_version(), None);
                assert_eq!(outcome.into_result().unwrap_err().kind(), kind);
                assert_eq!(session.version(), version);
            }
            let kept = session.get("n", version, c).unwrap().unwrap();
            assert_eq!(kept.display(c).unwrap(), original.display(c).unwrap());

            // A read checks the storage of the value and not the width of its
            // integers: the tolerances of `P` have denominators of 32 bits.
            let narrow = Limits::new().with_max_integer_bits(16);
            let c = &mut Context::new(narrow, CancelFlag::new());
            let precision = session.get("P", version, c).unwrap().unwrap();
            let short = Limits::new().with_max_nodes(precision.storage().nodes - 1);
            let c = &mut Context::new(short, CancelFlag::new());
            let error = session.get("P", version, c).unwrap_err();
            assert_eq!(error.kind(), ErrorKind::ResourceLimit);
        }
    }
}
