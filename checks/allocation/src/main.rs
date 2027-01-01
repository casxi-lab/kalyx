//! The allocation check of kalyx: every case of the answer vectors in
//! `vectors/r02.tsv`, and a request with an operand table, run 100 times
//! through the command entry under a counting global allocator, leave the
//! live bytes at their baseline after every run. The same program measures
//! the resource profile of the library, `docs/resource-profile.md`, when it
//! is run with `profile`.
//!
//! The counting allocator forwards every allocation to the system allocator,
//! adds the size of each block that it hands out to the live bytes and
//! subtracts the size of each block that it takes back. The program embeds
//! the vector file when it is built, reads its 58 cases with the limits of
//! each and builds their requests first, with one more case, `eval` of `1`
//! with an entry of the operand table whose role `eval` does not read, which
//! fails with `Unsupported` and writes an `error-at` line with the cause
//! frame of its entry; the live bytes after that are the baseline. Each run
//! then creates a context with the limits of its case, executes the
//! request, writes the line of its outcome as a host does, with the
//! fallback step of the command contract for an error whose line does not
//! fit its own context, and drops all of them; the live bytes must be back
//! at the baseline, so a run leaves 0 bytes behind. Every run must end with
//! the result kind of its case and write a line, the same line as the first
//! run of its case, which the check compares by its length and a checksum,
//! so that it keeps no block across runs. Nothing is printed before the last
//! run, since the first print allocates the buffer of standard output for
//! the rest of the process. The program prints a summary and exits with 0
//! when it ran every case `RUNS` times and every run passes, and with 1
//! otherwise.
//!
//! Before it takes the baseline, the program tests its own measurement: a
//! job that keeps a block of 19 bytes must leave exactly 19 bytes behind,
//! and a job that frees all that it allocates must leave 0, so that a
//! measurement that always gives 0 fails the check instead of passing it.
//!
//! Then, still before these cases, it checks the encoding of values, which
//! `checks/allocation/src/encoding.rs` describes: mutated encodings are decoded
//! within a bound on the live bytes, and a value of every kind is encoded and
//! decoded, also with a failure on the way. Its summary is printed with the
//! others at the end.
//!
//! `profile` prints, for each case of the vector file, the peak of the live
//! bytes above the baseline during one run, the blocks that the run
//! allocates and the stack that the run uses; and the same for deep inputs
//! at several values of `max_depth`. The stack is measured without any
//! `unsafe` code. The program runs the request again in a child process,
//! `probe`, on a thread with a stack of 1 MiB, below a number of padding
//! frames that fill the stack before the request runs, and searches for the
//! most padding frames under which the child still exits normally; a stack
//! overflow ends the child with a signal. The padding frames that the
//! request displaces, compared with a thread that runs nothing, times the
//! bytes of one frame, are the stack that it uses, to within one frame.
//!
//! This crate is not part of the kalyx package: the package forbids `unsafe`
//! code in every target, and a global allocator implements an unsafe trait.
//! The allocator wrapper is the only `unsafe` code here.

mod encoding;
#[allow(
    clippy::panic,
    dead_code,
    reason = "the module is shared with the mutation tests of the package, which use all of it, and it stops the check when the seed table is wrong"
)]
#[path = "../../../tests/support/encoding_mutations.rs"]
mod encoding_mutations;
#[allow(
    clippy::unwrap_used,
    dead_code,
    reason = "the module is shared with the integration tests of the package, which use all of it and unwrap setup values"
)]
#[path = "../../../tests/support/mod.rs"]
mod support;

use std::alloc::{GlobalAlloc, Layout, System};
use std::collections::BTreeSet;
use std::io::Read;
use std::process::{Command, ExitCode, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

use kalyx::algebra::factor_univariate;
use kalyx::binary64::Binary64;
use kalyx::coefficient::{Integers, NumberField, PrimeField, Rationals, ResidueRing};
use kalyx::command::serialize;
use kalyx::context::{CancelFlag, CancelProbe, Clock, StorageCost};
use kalyx::dependencies::{CompiledUnit, extract_dependencies, free_read_names};
use kalyx::encoding::{decode_value, encode_value};
use kalyx::number::{Integer, Rational};
use kalyx::numerical::{
    ComplexBall, ComplexBallTarget, ComplexKernel, EvalTarget, NumericMethod, NumericResult,
    NumericStatus, Precision, RealBall, RealBallTarget, RealKernel, Rounding, approximate,
    dispatch_complex, dispatch_complex_power, dispatch_real, dispatch_real_pi,
};
use kalyx::polynomial::PolynomialRing;
use kalyx::random::RandomStream;
use kalyx::session::Session;
use kalyx::syntax::{UserCallTable, parse_program, parse_scope, parse_with_calls};
use kalyx::value::{
    Binary64Value, ErasedPolynomial, IteratorForecast, IteratorValue, List, Map, MapKey, Record,
    Text, Tuple, Value, find_kind, truth_from_bool,
};
use kalyx::{
    Context, Error, ErrorKind, FaultKind, Guarantee, Limits, MathState, Outcome, Request, Settled,
    Truth, execute, parse,
};

/// The case of a request with an operand table, which the check runs after
/// the cases of the vector file: `eval` of `1` with the entry `scope` of
/// `x: real`, a role that `eval` does not read, so that the request fails
/// with `Unsupported` at the index 1 of its entry, with that cause frame,
/// and writes an `error-at` line.
fn table_case() -> Case<'static> {
    Case {
        id: "unknown_role_1",
        request: Request::new("eval", "x", "1").with_operand("scope", "x: real"),
        result: "Unsupported",
        limits: Limits::new(),
    }
}

/// Number-field command cases checked for zero leaked bytes across `RUNS`
/// repeated runs alongside `vectors/r02.tsv`.
fn number_field_cases() -> [Case<'static>; 5] {
    [
        Case {
            id: "number_field_gaussian",
            request: Request::new("number-field", "x", "x^2 + 1").with_operand("embedding", "i"),
            result: "ok",
            limits: Limits::new(),
        },
        Case {
            id: "number_field_cubic_real",
            request: Request::new("number-field", "x", "x^3 - 2")
                .with_operand("embedding", "root(x^3 - 2, 0)"),
            result: "ok",
            limits: Limits::new().with_max_work(1_000_000),
        },
        Case {
            id: "field_element_inverse",
            request: Request::new("field-element", "", "(a^2 + a + 1)^(-1)")
                .with_operand("field", "field(x^3 - 2, 2)"),
            result: "ok",
            limits: Limits::new().with_max_work(1_000_000),
        },
        Case {
            id: "field_value_quadratic",
            request: Request::new("field-value", "", "1 + 2*a")
                .with_operand("field", "field(x^2 - 2, 1)"),
            result: "ok",
            limits: Limits::new().with_max_work(1_000_000),
        },
        Case {
            id: "field_element_div_zero",
            request: Request::new("field-element", "", "1/(a^2 + 1)")
                .with_operand("field", "field(x^2 + 1, 1)"),
            result: "DivisionByZero",
            limits: Limits::new(),
        },
    ]
}

/// Numerical command cases covering all four numeric value kinds (`precision`,
/// `real-ball`, `complex-ball`, and `rounded-real`) and `approx` converged,
/// non-converged, and domain-fault paths via `execute` + `serialize`, checked
/// for zero leaked bytes across `RUNS` repeated runs.
fn numerical_command_cases() -> [Case<'static>; 8] {
    [
        Case {
            id: "numerical_cmd_precision",
            request: Request::new("precision", "", "40")
                .with_operand("rounding", "nearest")
                .with_operand("abs_tolerance", "1/1000")
                .with_operand("rel_tolerance", "1/10000")
                .with_operand("initial_guard_bits", "12")
                .with_operand("max_guard_bits", "48")
                .with_operand("max_iterations", "250"),
            result: "ok",
            limits: Limits::new(),
        },
        Case {
            id: "numerical_cmd_real_ball",
            request: Request::new("ball", "", "53")
                .with_operand("real_lower", "1/3")
                .with_operand("real_upper", "2/3"),
            result: "ok",
            limits: Limits::new(),
        },
        Case {
            id: "numerical_cmd_complex_ball",
            request: Request::new("ball", "", "53")
                .with_operand("real_lower", "-3/4")
                .with_operand("real_upper", "5/4")
                .with_operand("imag_lower", "1/5")
                .with_operand("imag_upper", "7/5"),
            result: "ok",
            limits: Limits::new(),
        },
        Case {
            id: "numerical_cmd_rounded_real",
            request: Request::new("round", "", "7/4")
                .with_operand("bits", "2")
                .with_operand("rounding", "nearest"),
            result: "ok",
            limits: Limits::new(),
        },
        Case {
            id: "numerical_cmd_approx_real",
            request: Request::new("approx", "", "sin(x) + cos(x)")
                .with_operand("precision", "32")
                .with_operand("scope", "x: positive")
                .with_operand("binding", "x = 1/2"),
            result: "ok",
            limits: Limits::new().with_max_work(5_000_000),
        },
        Case {
            id: "numerical_cmd_approx_complex",
            request: Request::new("approx", "", "sqrt(-4) + rootn(z, 3)")
                .with_operand("precision", "32")
                .with_operand("scope", "-")
                .with_operand("binding", "z = -8"),
            result: "ok",
            limits: Limits::new().with_max_work(5_000_000),
        },
        Case {
            id: "numerical_cmd_approx_state",
            request: Request::new("approx", "", "x")
                .with_operand(
                    "precision",
                    "bits: 30; rounding: nearest; abs: 1/1000000; rel: 1/1000000; guards: 0..16; iterations: 100",
                )
                .with_operand("scope", "-")
                .with_operand("binding", "x = [1, 2]"),
            result: "state",
            limits: Limits::new().with_max_work(5_000_000),
        },
        Case {
            id: "numerical_cmd_approx_outside_domain",
            request: Request::new("approx", "", "x")
                .with_operand("precision", "32")
                .with_operand("scope", "x: positive")
                .with_operand("binding", "x = -1"),
            result: "OutsideDomain",
            limits: Limits::new(),
        },
    ]
}

/// One library-level numerical allocation case checked for zero leaked bytes
/// across `RUNS` repeated runs.
struct NumericCase {
    id: &'static str,
    expected: &'static str,
    limits: Limits,
    job: fn(&mut Context) -> (&'static str, Option<Vec<u8>>),
}

/// Evaluates `x^2 + 3*x - 1` generically over any [`EvalTarget`].
fn eval_poly<T: EvalTarget>(
    target: &T,
    x: &T::Element,
    context: &mut Context,
) -> kalyx::Result<T::Element> {
    let x2 = target.power_u64(x, 2, context)?;
    let three = target.from_integer(&Integer::from(3_i64), context)?;
    let one = target.one(context)?;
    let term = target.multiply(&three, x, context)?;
    let sum = target.add(&x2, &term, context)?;
    target.subtract(&sum, &one, context)
}

fn numeric_real_exp_converged(context: &mut Context) -> (&'static str, Option<Vec<u8>>) {
    let Ok(precision) = Precision::new(53, Rounding::NearestEven, context) else {
        return ("error", None);
    };
    let Ok(half) = Rational::new(Integer::from(1_i64), Integer::from(2_i64), context) else {
        return ("error", None);
    };
    let Ok(arg) = RealBall::from_rational(&half, 69, context) else {
        return ("error", None);
    };
    let Ok(result) = dispatch_real(RealKernel::Exp, &arg, &precision, 69, context) else {
        return ("error", None);
    };
    if result.status() != NumericStatus::Converged
        || result.guarantee() != Guarantee::Certified
        || result.method() != NumericMethod::ExpSeries
    {
        return ("mismatch", None);
    }
    let summary = format!(
        "{}:{}:{}:{}",
        result.status(),
        result.method(),
        result.requested_bits(),
        result.working_bits()
    );
    match result.into_settled() {
        Settled::Value(_) => ("converged", Some(summary.into_bytes())),
        _ => ("state", None),
    }
}

fn numeric_real_pi_and_eval_target(context: &mut Context) -> (&'static str, Option<Vec<u8>>) {
    let Ok(precision) = Precision::new(40, Rounding::NearestEven, context) else {
        return ("error", None);
    };
    let Ok(pi_res) = dispatch_real_pi(&precision, 56, context) else {
        return ("error", None);
    };
    let Ok(half) = Rational::new(Integer::from(1_i64), Integer::from(2_i64), context) else {
        return ("error", None);
    };
    let Ok(exact) = eval_poly(&Rationals, &half, context) else {
        return ("error", None);
    };
    let Ok(rt) = RealBallTarget::new(56, context) else {
        return ("error", None);
    };
    let Ok(r_half) = rt.from_rational(&half, context) else {
        return ("error", None);
    };
    let Ok(r_val) = eval_poly(&rt, &r_half, context) else {
        return ("error", None);
    };
    let Ok(ct) = ComplexBallTarget::new(56, context) else {
        return ("error", None);
    };
    let Ok(c_half) = ct.from_real(&r_half, context) else {
        return ("error", None);
    };
    let Ok(c_val) = eval_poly(&ct, &c_half, context) else {
        return ("error", None);
    };
    let Ok(contains) = r_val.contains(&exact, context) else {
        return ("error", None);
    };
    if !contains
        || pi_res.guarantee() != Guarantee::Certified
        || pi_res.method() != NumericMethod::MachinSeries
        || !c_val.is_real()
    {
        return ("mismatch", None);
    }
    let summary = format!("{}:{}:{}", pi_res.status(), pi_res.method(), exact);
    ("converged", Some(summary.into_bytes()))
}

fn numeric_complex_power_converged(context: &mut Context) -> (&'static str, Option<Vec<u8>>) {
    let Ok(precision) = Precision::new(32, Rounding::NearestEven, context) else {
        return ("error", None);
    };
    let Ok(half) = Rational::new(Integer::from(1_i64), Integer::from(2_i64), context) else {
        return ("error", None);
    };
    let Ok(part) = RealBall::from_rational(&half, 64, context) else {
        return ("error", None);
    };
    let Ok(z) = ComplexBall::new(&part, &part, context) else {
        return ("error", None);
    };
    let Ok(exp_val) = ComplexBall::from_rational(&Rational::from(2_i64), 64, context) else {
        return ("error", None);
    };
    let Ok(sin_res) = dispatch_complex(ComplexKernel::Sin, &z, &precision, 64, context) else {
        return ("error", None);
    };
    let Ok(pow_res) = dispatch_complex_power(&z, &exp_val, &precision, 64, context) else {
        return ("error", None);
    };
    if sin_res.method() != NumericMethod::ComplexTrig
        || pow_res.method() != NumericMethod::ComplexPower
        || pow_res.guarantee() != Guarantee::Certified
        || !pow_res.is_converged()
    {
        return ("mismatch", None);
    }
    let summary = format!(
        "{}:{}:{}",
        sin_res.method(),
        pow_res.method(),
        pow_res.status()
    );
    ("converged", Some(summary.into_bytes()))
}

fn numeric_status_insufficient_precision(context: &mut Context) -> (&'static str, Option<Vec<u8>>) {
    let Ok(precision) = Precision::new(32, Rounding::NearestEven, context) else {
        return ("error", None);
    };
    let Ok(wide) =
        RealBall::from_bounds(&Rational::from(0_i64), &Rational::from(1_i64), 64, context)
    else {
        return ("error", None);
    };
    let Ok(result) = dispatch_real(RealKernel::Exp, &wide, &precision, 64, context) else {
        return ("error", None);
    };
    if result.status() != NumericStatus::InsufficientPrecision
        || result.guarantee() != Guarantee::Certified
        || result.enclosure().is_none()
    {
        return ("mismatch", None);
    }
    let summary = format!("{}:{}", result.status(), result.method());
    match result.into_settled() {
        Settled::State(MathState::NotConverged) => ("not_converged", Some(summary.into_bytes())),
        _ => ("mismatch", None),
    }
}

fn numeric_status_indeterminate_domain(context: &mut Context) -> (&'static str, Option<Vec<u8>>) {
    let Ok(precision) = Precision::new(32, Rounding::NearestEven, context) else {
        return ("error", None);
    };
    let Ok(straddling) =
        RealBall::from_bounds(&Rational::from(-1_i64), &Rational::from(1_i64), 64, context)
    else {
        return ("error", None);
    };
    let Ok(result) = dispatch_real(RealKernel::Log, &straddling, &precision, 64, context) else {
        return ("error", None);
    };
    if result.status() != NumericStatus::IndeterminateDomain || result.enclosure().is_some() {
        return ("mismatch", None);
    }
    let summary = format!("{}:{}", result.status(), result.method());
    match result.into_settled() {
        Settled::State(MathState::Undecided) => ("undecided", Some(summary.into_bytes())),
        _ => ("mismatch", None),
    }
}

fn numeric_status_iteration_limit_and_no_bracket(
    context: &mut Context,
) -> (&'static str, Option<Vec<u8>>) {
    let Ok(base_precision) = Precision::new(32, Rounding::NearestEven, context) else {
        return ("error", None);
    };
    let Ok(low_iter) = base_precision.with_max_iterations(1, context) else {
        return ("error", None);
    };
    let Ok(one) = RealBall::from_rational(&Rational::from(1_i64), 64, context) else {
        return ("error", None);
    };
    let Ok(iter_res) = dispatch_real(RealKernel::Exp, &one, &low_iter, 64, context) else {
        return ("error", None);
    };
    let Ok(no_bracket_res) = NumericResult::<RealBall>::non_converged(
        NumericStatus::NoBracket,
        None,
        NumericMethod::Evaluation,
        32,
        32,
        1,
        context,
    ) else {
        return ("error", None);
    };
    let summary = format!(
        "{}:{}:{}",
        iter_res.status(),
        no_bracket_res.status(),
        iter_res.method()
    );
    match (iter_res.into_settled(), no_bracket_res.into_settled()) {
        (Settled::State(MathState::IterationLimit), Settled::State(MathState::NotApplicable)) => {
            ("states", Some(summary.into_bytes()))
        }
        _ => ("mismatch", None),
    }
}

/// Numerical result-type, evaluation-framework, and precision-driver cases
/// checked for zero leaked bytes across `RUNS` repeated runs.
fn numeric_driver_escalate_converged(context: &mut Context) -> (&'static str, Option<Vec<u8>>) {
    let Ok(base) = Precision::new(32, Rounding::NearestEven, context) else {
        return ("error", None);
    };
    let Ok(precision) = base.with_guard_bits(0, 64, context) else {
        return ("error", None);
    };
    let one = Rational::from(1_i64);
    let two = Rational::from(2_i64);
    let Ok(result) = approximate(
        &precision,
        NumericMethod::Evaluation,
        |bits, c| {
            if bits < 64 {
                Ok(Settled::Value(RealBall::from_bounds(&one, &two, bits, c)?))
            } else {
                Ok(Settled::Value(RealBall::from_rational(&one, bits, c)?))
            }
        },
        context,
    ) else {
        return ("error", None);
    };
    if result.status() != NumericStatus::Converged
        || result.attempts() != 3
        || result.working_bits() != 64
        || result.guarantee() != Guarantee::Certified
    {
        return ("mismatch", None);
    }
    let summary = format!(
        "{}:{}:{}:{}",
        result.status(),
        result.method(),
        result.attempts(),
        result.working_bits()
    );
    match result.into_settled() {
        Settled::Value(_) => ("converged", Some(summary.into_bytes())),
        _ => ("mismatch", None),
    }
}

fn numeric_driver_insufficient_precision(context: &mut Context) -> (&'static str, Option<Vec<u8>>) {
    let Ok(base) = Precision::new(32, Rounding::NearestEven, context) else {
        return ("error", None);
    };
    let Ok(precision) = base.with_guard_bits(0, 16, context) else {
        return ("error", None);
    };
    let Ok(wide) =
        RealBall::from_bounds(&Rational::from(0_i64), &Rational::from(1_i64), 32, context)
    else {
        return ("error", None);
    };
    let Ok(result) = approximate(
        &precision,
        NumericMethod::ExpSeries,
        |bits, c| wide.enclose_exp(bits, precision.max_iterations(), c),
        context,
    ) else {
        return ("error", None);
    };
    if result.status() != NumericStatus::InsufficientPrecision
        || result.attempts() != 2
        || result.enclosure().is_none()
    {
        return ("mismatch", None);
    }
    let summary = format!(
        "{}:{}:{}",
        result.status(),
        result.attempts(),
        result.working_bits()
    );
    match result.into_settled() {
        Settled::State(MathState::NotConverged) => ("not_converged", Some(summary.into_bytes())),
        _ => ("mismatch", None),
    }
}

fn numeric_driver_iteration_limit(context: &mut Context) -> (&'static str, Option<Vec<u8>>) {
    let Ok(base) = Precision::new(32, Rounding::NearestEven, context) else {
        return ("error", None);
    };
    let Ok(guarded) = base.with_guard_bits(16, 256, context) else {
        return ("error", None);
    };
    let Ok(precision) = guarded.with_max_iterations(1, context) else {
        return ("error", None);
    };
    let Ok(one) = RealBall::from_rational(&Rational::from(1_i64), 48, context) else {
        return ("error", None);
    };
    let Ok(result) = approximate(
        &precision,
        NumericMethod::ExpSeries,
        |bits, c| one.enclose_exp(bits, precision.max_iterations(), c),
        context,
    ) else {
        return ("error", None);
    };
    if result.status() != NumericStatus::IterationLimit
        || result.attempts() != 1
        || result.working_bits() != 48
    {
        return ("mismatch", None);
    }
    let summary = format!(
        "{}:{}:{}",
        result.status(),
        result.attempts(),
        result.working_bits()
    );
    match result.into_settled() {
        Settled::State(MathState::IterationLimit) => {
            ("iteration_limit", Some(summary.into_bytes()))
        }
        _ => ("mismatch", None),
    }
}

fn numeric_driver_indeterminate_domain(context: &mut Context) -> (&'static str, Option<Vec<u8>>) {
    let Ok(base) = Precision::new(32, Rounding::NearestEven, context) else {
        return ("error", None);
    };
    let Ok(precision) = base.with_guard_bits(0, 16, context) else {
        return ("error", None);
    };
    let Ok(straddling) =
        RealBall::from_bounds(&Rational::from(-1_i64), &Rational::from(1_i64), 32, context)
    else {
        return ("error", None);
    };
    let Ok(result) = approximate(
        &precision,
        NumericMethod::LogSeries,
        |bits, c| straddling.enclose_log(bits, precision.max_iterations(), c),
        context,
    ) else {
        return ("error", None);
    };
    if result.status() != NumericStatus::IndeterminateDomain || result.attempts() != 2 {
        return ("mismatch", None);
    }
    let summary = format!(
        "{}:{}:{}",
        result.status(),
        result.attempts(),
        result.working_bits()
    );
    match result.into_settled() {
        Settled::State(MathState::Undecided) => ("undecided", Some(summary.into_bytes())),
        _ => ("mismatch", None),
    }
}

fn numeric_cases() -> [NumericCase; 10] {
    let limits = Limits::new().with_max_work(5_000_000);
    [
        NumericCase {
            id: "numeric_real_exp_converged",
            expected: "converged",
            limits,
            job: numeric_real_exp_converged,
        },
        NumericCase {
            id: "numeric_real_pi_and_eval_target",
            expected: "converged",
            limits,
            job: numeric_real_pi_and_eval_target,
        },
        NumericCase {
            id: "numeric_complex_power_converged",
            expected: "converged",
            limits,
            job: numeric_complex_power_converged,
        },
        NumericCase {
            id: "numeric_status_insufficient_precision",
            expected: "not_converged",
            limits,
            job: numeric_status_insufficient_precision,
        },
        NumericCase {
            id: "numeric_status_indeterminate_domain",
            expected: "undecided",
            limits,
            job: numeric_status_indeterminate_domain,
        },
        NumericCase {
            id: "numeric_status_iteration_limit_and_no_bracket",
            expected: "states",
            limits,
            job: numeric_status_iteration_limit_and_no_bracket,
        },
        NumericCase {
            id: "numeric_driver_escalate_converged",
            expected: "converged",
            limits,
            job: numeric_driver_escalate_converged,
        },
        NumericCase {
            id: "numeric_driver_insufficient_precision",
            expected: "not_converged",
            limits,
            job: numeric_driver_insufficient_precision,
        },
        NumericCase {
            id: "numeric_driver_iteration_limit",
            expected: "iteration_limit",
            limits,
            job: numeric_driver_iteration_limit,
        },
        NumericCase {
            id: "numeric_driver_indeterminate_domain",
            expected: "undecided",
            limits,
            job: numeric_driver_indeterminate_domain,
        },
    ]
}

/// One run of a library-level numerical, value-model or session allocation
/// case under its limits.
fn run_numeric(case: &NumericCase, baseline: u64) -> Run {
    measure(baseline, || {
        let mut context = Context::new(case.limits, CancelFlag::new());
        (case.job)(&mut context)
    })
}

fn value_truth_and_term(context: &mut Context) -> (&'static str, Option<Vec<u8>>) {
    let Ok(v_true) = Value::from_truth(Truth::True, context) else {
        return ("error", None);
    };
    let Ok(v_bool) = Value::from_truth(truth_from_bool(true), context) else {
        return ("error", None);
    };
    let Ok(v_unk) = Value::from_truth(Truth::Unknown, context) else {
        return ("error", None);
    };
    let Ok(term_a) = parse("x^2 + 2*x + 1", context) else {
        return ("error", None);
    };
    let Ok(term_b) = parse("1 + 2*x + x^2", context) else {
        return ("error", None);
    };
    let Ok(v_ta) = Value::from_term(term_a, context) else {
        return ("error", None);
    };
    let Ok(v_tb) = Value::from_term(term_b, context) else {
        return ("error", None);
    };
    let Ok(v_ta_clone) = v_ta.clone_checked(context) else {
        return ("error", None);
    };
    let Ok(eq_t) = v_true.equal(&v_bool, context) else {
        return ("error", None);
    };
    let Ok(eq_u) = v_unk.equal(&v_unk, context) else {
        return ("error", None);
    };
    let Ok(seq_u) = v_unk.stored_eq(&v_unk, context) else {
        return ("error", None);
    };
    let Ok(eq_term) = v_ta_clone.equal(&v_tb, context) else {
        return ("error", None);
    };
    if eq_t != Truth::True || eq_u != Truth::Unknown || !seq_u || eq_term != Truth::True {
        return ("mismatch", None);
    }
    let summary = format!(
        "truth:{}:{};term:{}:{}",
        v_true.storage().nodes,
        v_true.storage().bytes,
        v_ta.storage().nodes,
        v_ta.storage().bytes
    );
    ("ok", Some(summary.into_bytes()))
}

fn value_binary64_display_and_equality(context: &mut Context) -> (&'static str, Option<Vec<u8>>) {
    let Ok(pos_zero) = Binary64Value::from_bits(0x0000_0000_0000_0000, context) else {
        return ("error", None);
    };
    let Ok(neg_zero) = Binary64Value::from_bits(0x8000_0000_0000_0000, context) else {
        return ("error", None);
    };
    let Ok(one_half) =
        Binary64Value::from_scalar(Binary64::from_bits(0x3ff8_0000_0000_0000), context)
    else {
        return ("error", None);
    };
    let Err(nan_err) = Binary64Value::from_bits(0x7FF8_0000_0000_0000, context) else {
        return ("mismatch", None);
    };
    if nan_err.kind() != ErrorKind::Fault(FaultKind::InvalidEncoding) {
        return ("mismatch", None);
    }
    let Ok(v_pos) = Value::from_binary64(pos_zero, context) else {
        return ("error", None);
    };
    let Ok(v_neg) = Value::from_binary64(neg_zero, context) else {
        return ("error", None);
    };
    let Ok(v_half) = Value::from_binary64(one_half, context) else {
        return ("error", None);
    };
    let Ok(v_half_clone) = v_half.clone_checked(context) else {
        return ("error", None);
    };
    let Ok(zeros_eq) = v_pos.equal(&v_neg, context) else {
        return ("error", None);
    };
    let Ok(half_eq) = v_half.stored_eq(&v_half_clone, context) else {
        return ("error", None);
    };
    if zeros_eq != Truth::False || !half_eq {
        return ("mismatch", None);
    }
    let Ok(d_pos) = pos_zero.display(context) else {
        return ("error", None);
    };
    let Ok(d_neg) = neg_zero.display(context) else {
        return ("error", None);
    };
    let Ok(d_half) = one_half.display(context) else {
        return ("error", None);
    };
    let summary = format!("{d_pos}|{d_neg}|{d_half}");
    ("ok", Some(summary.into_bytes()))
}

/// Makes a stream from a seed, forks it and takes two blocks, as values that are
/// displayed, encoded, decoded and compared, and asks a used-up stream for a
/// block.
fn value_random_stream(context: &mut Context) -> (&'static str, Option<Vec<u8>>) {
    let run = |context: &mut Context| -> kalyx::Result<(bool, String)> {
        let root = RandomStream::from_seed(&Integer::from(-42_i64), context)?;
        let first = root.next_block(context)?;
        let child = first.stream.fork(7, context)?.fork(0, context)?;
        let second = child.next_block(context)?;
        let value = Value::from_random_stream(second.stream, context)?;
        let bytes = encode_value(&value, context)?;
        let copy = decode_value(&bytes, context)?;
        let other = Value::from_random_stream(child, context)?;
        // The key `00 … 00`, the counter 2^64 - 1 and no labels.
        let spent = [
            &[0x01, 0x4D, 0x01][..],
            &[0; 32],
            &[
                0x00, 0x08, 0x1C, 0x38, 0x46, 0x38, 0x1C, 0x08, 0x01, 0xFF, 0xFF,
            ],
        ];
        let spent = decode_value(&spent.concat(), context)?;
        let is_refused = spent
            .as_random_stream()
            .is_some_and(|stream| stream.next_block(context).is_err());
        let is_right = is_refused
            && copy.stored_eq(&value, context)?
            && value.equal(&other, context)? == Truth::False
            && first.value != second.value;
        Ok((is_right, value.display(context)?))
    };
    match run(context) {
        Ok((true, text)) => ("ok", Some(text.into_bytes())),
        Ok((false, _)) => ("mismatch", None),
        Err(_) => ("error", None),
    }
}

fn value_erased_polynomial_all_five_rings(
    context: &mut Context,
) -> (&'static str, Option<Vec<u8>>) {
    let Ok(qx) = PolynomialRing::new(Rationals, "x", context) else {
        return ("error", None);
    };
    let Ok(qt) = parse("x + 1/2", context) else {
        return ("error", None);
    };
    let Ok(qp) = qx.expand(&qt, context) else {
        return ("error", None);
    };
    let Ok(e_q) = ErasedPolynomial::from_rationals(qx.clone(), qp, context) else {
        return ("error", None);
    };

    let Ok(f7) = PrimeField::new(7, context) else {
        return ("error", None);
    };
    let Ok(f7x) = PolynomialRing::new(f7, "x", context) else {
        return ("error", None);
    };
    let Ok(x_f7) = f7x.generator(context) else {
        return ("error", None);
    };
    let Ok(e_f7) = ErasedPolynomial::from_prime_field(f7x, x_f7, context) else {
        return ("error", None);
    };

    let Ok(zx) = PolynomialRing::new(Integers, "x", context) else {
        return ("error", None);
    };
    let Ok(x_z) = zx.generator(context) else {
        return ("error", None);
    };
    let Ok(e_z) = ErasedPolynomial::from_integers(zx, x_z, context) else {
        return ("error", None);
    };

    let Ok(z12) = ResidueRing::new(&Integer::from(12_i64), context) else {
        return ("error", None);
    };
    let Ok(z12x) = PolynomialRing::new(z12, "x", context) else {
        return ("error", None);
    };
    let Ok(x_r) = z12x.generator(context) else {
        return ("error", None);
    };
    let Ok(e_r) = ErasedPolynomial::from_residue_ring(z12x, x_r, context) else {
        return ("error", None);
    };

    let Ok(min_t) = parse("x^2 - 2", context) else {
        return ("error", None);
    };
    let Ok(min_p) = qx.expand(&min_t, context) else {
        return ("error", None);
    };
    let Ok(Settled::Value(fac)) = factor_univariate(&qx, &min_p, context) else {
        return ("error", None);
    };
    let Ok(nf) = NumberField::with_embedding(fac.factors()[0].certificate(), 0, context) else {
        return ("error", None);
    };
    let Ok(nfx) = PolynomialRing::new(nf, "x", context) else {
        return ("error", None);
    };
    let Ok(x_nf) = nfx.generator(context) else {
        return ("error", None);
    };
    let Ok(e_nf) = ErasedPolynomial::from_number_field(nfx, x_nf, context) else {
        return ("error", None);
    };

    let Err(mm_err) = e_q.add(&e_f7, context) else {
        return ("mismatch", None);
    };
    if mm_err.kind() != ErrorKind::Fault(FaultKind::VariableMismatch) {
        return ("mismatch", None);
    }

    let Ok(v_q) = Value::from_polynomial(e_q.clone(), context) else {
        return ("error", None);
    };
    let Ok(v_f7) = Value::from_polynomial(e_f7.clone(), context) else {
        return ("error", None);
    };
    let Ok(v_z) = Value::from_polynomial(e_z.clone(), context) else {
        return ("error", None);
    };
    let Ok(v_r) = Value::from_polynomial(e_r.clone(), context) else {
        return ("error", None);
    };
    let Ok(v_nf) = Value::from_polynomial(e_nf.clone(), context) else {
        return ("error", None);
    };
    let Ok(cross_eq) = v_q.equal(&v_f7, context) else {
        return ("error", None);
    };
    if cross_eq != Truth::False {
        return ("mismatch", None);
    }
    let Ok(dq) = e_q.display(context) else {
        return ("error", None);
    };
    let Ok(df) = e_f7.display(context) else {
        return ("error", None);
    };
    let summary = format!(
        "{dq}|{df}|{}:{}:{}",
        v_z.storage().bytes,
        v_r.storage().bytes,
        v_nf.storage().bytes
    );
    ("ok", Some(summary.into_bytes()))
}

fn value_limit_and_rollback(context: &mut Context) -> (&'static str, Option<Vec<u8>>) {
    let Ok(b64) = Binary64Value::from_bits(0x3fb9_9999_9999_999a, context) else {
        return ("error", None);
    };
    let mut out = String::new();
    let mut tight = Context::new(Limits::new().with_max_output_bytes(27), CancelFlag::new());
    let Err(err) = b64.write_display(&mut out, &mut tight) else {
        return ("mismatch", None);
    };
    if err.kind() != ErrorKind::ResourceLimit || !out.is_empty() {
        return ("mismatch", None);
    }
    let Ok(text) = b64.display(context) else {
        return ("error", None);
    };
    ("ok", Some(text.into_bytes()))
}

/// The elements of the collection cases: a truth value, a string and a list
/// of both.
fn collection_elements(context: &mut Context) -> kalyx::Result<[Value; 3]> {
    let truth = Value::from_truth(Truth::True, context)?;
    let text = Value::from_text(Text::new("aé中😀b", context)?, context)?;
    let list = List::from_values(&[truth.clone(), text.clone()], context)?;
    let list = Value::from_list(list, context)?;
    Ok([truth, text, list])
}

fn text_value(context: &mut Context) -> kalyx::Result<Value> {
    Value::from_text(Text::new("aé中😀b", context)?, context)
}

fn list_value(context: &mut Context) -> kalyx::Result<Value> {
    let list = List::from_values(&collection_elements(context)?, context)?;
    Value::from_list(list, context)
}

fn tuple_value(context: &mut Context) -> kalyx::Result<Value> {
    let tuple = Tuple::from_values(&collection_elements(context)?, context)?;
    Value::from_tuple(tuple, context)
}

fn record_value(context: &mut Context) -> kalyx::Result<Value> {
    let [truth, text, list] = collection_elements(context)?;
    let entries = [("c", list), ("a", truth), ("b", text)];
    let entries = entries.map(|(name, value)| (name.to_owned(), value));
    Value::from_record(Record::from_entries(&entries, context)?, context)
}

fn map_value(context: &mut Context) -> kalyx::Result<Value> {
    let [truth, text, list] = collection_elements(context)?;
    let entries = [
        (MapKey::Text("c".to_owned()), list),
        (MapKey::Integer(Integer::from(2_i64)), text),
        (MapKey::Bool(true), truth),
    ];
    Value::from_map(Map::from_entries(&entries, context)?, context)
}

/// Copies of the values inside a collection value; a string has none.
fn collection_parts(value: &Value, context: &mut Context) -> kalyx::Result<Vec<Value>> {
    if let Some(list) = value.as_list() {
        return Ok(list.iter(context)?.collect());
    }
    if let Some(tuple) = value.as_tuple() {
        return Ok(tuple.iter(context)?.collect());
    }
    if let Some(record) = value.as_record() {
        return record.values(context);
    }
    if let Some(map) = value.as_map() {
        return map.values(context);
    }
    Ok(Vec::new())
}

/// Constructs a collection value twice, copies it, compares the values, reads
/// their parts, lets one construction fail at a limit, and releases all.
fn collection_case(
    context: &mut Context,
    construct: fn(&mut Context) -> kalyx::Result<Value>,
) -> (&'static str, Option<Vec<u8>>) {
    let steps = |context: &mut Context| -> kalyx::Result<(bool, String)> {
        let value = construct(context)?;
        let other = construct(context)?;
        let copy = value.clone_checked(context)?;
        let same =
            copy.equal(&other, context)? == Truth::True && copy.stored_eq(&other, context)?;
        let parts = collection_parts(&copy, context)?;
        let cost = value.storage();
        let nodes = Limits::new().with_max_nodes(cost.nodes - 1);
        let refused = construct(&mut Context::new(nodes, CancelFlag::new())).is_err();
        let summary = format!(
            "{}:{}:{}:{}",
            value.kind_name(),
            cost.nodes,
            cost.bytes,
            parts.len()
        );
        Ok((same && refused, summary))
    };
    match steps(context) {
        Ok((true, summary)) => ("ok", Some(summary.into_bytes())),
        Ok((false, _)) => ("mismatch", None),
        Err(_) => ("error", None),
    }
}

/// One iterator by each constructor.
fn iterators(context: &mut Context) -> kalyx::Result<[IteratorValue; 8]> {
    let integer = |n: i64| Integer::from(n);
    let list = list_value(context)?;
    let range = IteratorValue::range(integer(0), integer(5), integer(2), context)?;
    let count = IteratorValue::counter(integer(0), integer(1), context)?;
    Ok([
        range.zip(&count, context)?,
        range,
        count,
        IteratorValue::repeat(&list, context)?,
        IteratorValue::list(&list, context)?,
        IteratorValue::product(&[list.clone(), list.clone()], context)?,
        IteratorValue::permutations(&list, 2, context)?,
        IteratorValue::combinations(&list, 2, context)?,
    ])
}

/// The iterator after one step.
fn stepped(iterator: &IteratorValue, context: &mut Context) -> kalyx::Result<IteratorValue> {
    match iterator.step(context)? {
        Settled::Value(advance) => Ok(advance.next),
        _ => Ok(iterator.clone()),
    }
}

/// The result of an iterator case or of the case of a scope: `ok` with its
/// summary when `run` answers true.
fn iterator_result(
    run: impl FnOnce() -> kalyx::Result<(bool, String)>,
) -> (&'static str, Option<Vec<u8>>) {
    match run() {
        Ok((true, summary)) => ("ok", Some(summary.into_bytes())),
        Ok((false, _)) => ("mismatch", None),
        Err(_) => ("error", None),
    }
}

/// Steps an iterator of each constructor, copies it, compares it with one made
/// apart, displays it, and makes the list of its elements, which an iterator that
/// never ends refuses.
fn value_iterator(context: &mut Context) -> (&'static str, Option<Vec<u8>>) {
    iterator_result(|| {
        let mut passed = true;
        let mut summary = String::new();
        for (iterator, other) in iterators(context)?.iter().zip(&iterators(context)?) {
            let next = Value::from_iterator(stepped(iterator, context)?, context)?;
            let other = Value::from_iterator(stepped(other, context)?, context)?;
            let copy = next.clone_checked(context)?;
            passed &= copy.equal(&other, context)? == Truth::True;
            passed &= copy.stored_eq(&other, context)?;
            summary.push_str(&next.display(context)?);
            let list = iterator.materialize(context);
            passed &= list.is_err() == (iterator.forecast() == &IteratorForecast::Never);
            if let Ok(Settled::Value(list)) = list {
                summary.push_str(&list.display(context)?);
            }
        }
        Ok((passed, summary))
    })
}

/// Steps, copies, compares, displays and releases 1,000 zips inside each other,
/// and 1,000 levels of lists and iterators in turn.
fn value_iterator_nested(context: &mut Context) -> (&'static str, Option<Vec<u8>>) {
    let zips = |context: &mut Context| -> kalyx::Result<IteratorValue> {
        let integer = |n: i64| Integer::from(n);
        let count = IteratorValue::counter(integer(0), integer(1), context)?;
        let mut iterator = count.clone();
        for _ in 0..1_000 {
            iterator = iterator.zip(&count, context)?;
        }
        Ok(iterator)
    };
    let turns = |context: &mut Context| -> kalyx::Result<IteratorValue> {
        let mut iterator = IteratorValue::repeat(&text_value(context)?, context)?;
        for _ in 0..500 {
            let value = Value::from_iterator(iterator, context)?;
            let list = Value::from_list(List::from_values(&[value], context)?, context)?;
            iterator = IteratorValue::repeat(&list, context)?;
        }
        Ok(iterator)
    };
    type Make<'a> = &'a dyn Fn(&mut Context) -> kalyx::Result<IteratorValue>;
    let makes: [Make; 2] = [&zips, &turns];
    iterator_result(|| {
        let mut passed = true;
        let mut summary = String::new();
        for make in makes {
            let next = Value::from_iterator(stepped(&make(context)?, context)?, context)?;
            let other = Value::from_iterator(stepped(&make(context)?, context)?, context)?;
            let copy = next.clone_checked(context)?;
            passed &= copy.stored_eq(&other, context)?;
            summary.push_str(&copy.display(context)?);
        }
        Ok((passed, summary))
    })
}

/// A clock that stands still.
#[derive(Clone)]
struct Still;

impl Clock for Still {
    fn now(&mut self) -> u64 {
        0
    }

    fn fork(&self) -> Box<dyn Clock> {
        Box::new(self.clone())
    }
}

/// A probe that reports cancellation once it has been read this often.
#[derive(Clone)]
struct CancelAfter(u64);

impl CancelProbe for CancelAfter {
    fn is_cancelled(&mut self) -> bool {
        self.0 = self.0.saturating_sub(1);
        self.0 == 0
    }

    fn fork(&self) -> Box<dyn CancelProbe> {
        Box::new(self.clone())
    }
}

/// Lets the lists of the elements that have an end fail on the way, by a
/// cancellation and at a limit of the work and of the nodes.
fn value_iterator_refused(context: &mut Context) -> (&'static str, Option<Vec<u8>>) {
    iterator_result(|| {
        let mut passed = true;
        let mut summary = String::new();
        for iterator in &iterators(context)? {
            if iterator.forecast() == &IteratorForecast::Never {
                continue;
            }
            let mut whole = Context::new(Limits::new(), CancelFlag::new());
            iterator.materialize(&mut whole).map(drop)?;
            let probe = Box::new(CancelAfter(40));
            let work = Limits::new().with_max_work(whole.work_used() - 1);
            let nodes = Limits::new().with_max_nodes(iterator.storage().nodes + 3);
            for mut context in [
                Context::with_observers(Limits::new(), Box::new(Still), probe),
                Context::new(work, CancelFlag::new()),
                Context::new(nodes, CancelFlag::new()),
            ] {
                match iterator.materialize(&mut context) {
                    Ok(_) => passed = false,
                    Err(error) => summary.push_str(&format!("{:?} ", error.kind())),
                }
                passed &= context.work_used() > 0;
            }
        }
        Ok((passed, summary))
    })
}

/// The scope of three symbols, merged from two scopes that both hold `x`, as a
/// value of its own.
fn scope_value(context: &mut Context) -> kalyx::Result<Value> {
    let Some(kind) = find_kind("assumption-scope") else {
        return Err(Error::new(FaultKind::Internal, None, "no such value kind"));
    };
    let first = parse_scope("a: integer, x: positive", context)?;
    let second = parse_scope("x: !integer, y: !real", context)?;
    Value::from_atom(kind, first.merge(&second, context)?, context)
}

/// Makes a scope twice as a value, copies, compares and displays it, and lets
/// two merges fail at their last symbol, after they copied the others: at a
/// limit of the nodes and at a contradiction.
fn value_assumption_scope(context: &mut Context) -> (&'static str, Option<Vec<u8>>) {
    iterator_result(|| {
        let value = scope_value(context)?;
        let other = scope_value(context)?;
        let copy = value.clone_checked(context)?;
        let mut passed = copy.equal(&other, context)? == Truth::True;
        passed &= copy.stored_eq(&other, context)?;
        let nodes = Limits::new().with_max_nodes(value.storage().nodes - 1);
        passed &= scope_value(&mut Context::new(nodes, CancelFlag::new())).is_err();
        let positive = parse_scope("a: integer, x: positive", context)?;
        let negative = parse_scope("b: integer, x: negative", context)?;
        passed &= positive.merge(&negative, context).is_err();
        Ok((passed, copy.display(context)?))
    })
}

/// Runs stateless collection, literal and iterator command requests, including
/// error and fallback-line paths and a tight `max_output_bytes` path that
/// writes no line, verifying each result kind and publishing every line into
/// one deterministic byte summary.
fn value_collection_and_iterator_commands(
    context: &mut Context,
) -> (&'static str, Option<Vec<u8>>) {
    let limits = *context.limits();
    let steps: [(Request, Limits, &str, bool); 27] = [
        (
            Request::new("literal", "", "list(1, \"a\", true)"),
            limits,
            "ok",
            true,
        ),
        (
            Request::new("col-len", "", "list(1, 2, 3)"),
            limits,
            "ok",
            true,
        ),
        (
            Request::new("col-elem", "", "list(5, 7, \"a\")").with_operand("position", "1"),
            limits,
            "ok",
            true,
        ),
        (
            Request::new("col-slice", "", "\"abcde\"")
                .with_operand("start", "1")
                .with_operand("end", "4"),
            limits,
            "ok",
            true,
        ),
        (
            Request::new("col-concat", "", "list(1)").with_operand("right", "list(2)"),
            limits,
            "ok",
            true,
        ),
        (
            Request::new("col-equal", "", "list(5)").with_operand("right", "list(5)"),
            limits,
            "ok",
            true,
        ),
        (
            Request::new("col-field", "", "record(z: 7, a: list(1, 2))").with_operand("field", "a"),
            limits,
            "ok",
            true,
        ),
        (
            Request::new("col-lookup", "", "map(\"k\": 3, 2: \"two\", true: 9)")
                .with_operand("key", "2"),
            limits,
            "ok",
            true,
        ),
        (
            Request::new("col-contains", "", "map(false: 0, -3: 1)").with_operand("key", "false"),
            limits,
            "ok",
            true,
        ),
        (
            Request::new("iter-range", "", "0")
                .with_operand("end", "7")
                .with_operand("step", "3"),
            limits,
            "ok",
            true,
        ),
        (
            Request::new("iter-counter", "", "-2").with_operand("step", "3"),
            limits,
            "ok",
            true,
        ),
        (
            Request::new("iter-repeat", "", "tuple(1, \"a\")"),
            limits,
            "ok",
            true,
        ),
        (
            Request::new("iter-list", "", "list(1, \"x\", true)"),
            limits,
            "ok",
            true,
        ),
        (Request::new("iter-product", "", ""), limits, "ok", true),
        (
            Request::new("iter-product", "", "")
                .with_operand("source", "[0, 1]")
                .with_operand("source", "[2, 3]"),
            limits,
            "ok",
            true,
        ),
        (
            Request::new("iter-permutations", "", "list(1, 2, 3)").with_operand("count", "2"),
            limits,
            "ok",
            true,
        ),
        (
            Request::new("iter-combinations", "", "list(1, 2, 3)").with_operand("count", "2"),
            limits,
            "ok",
            true,
        ),
        (
            Request::new("iter-zip", "", "list(1)").with_operand("right", "list(2)"),
            limits,
            "Unsupported",
            true,
        ),
        (
            Request::new("iter-collect", "", "list(1)"),
            limits,
            "Unsupported",
            true,
        ),
        (
            Request::new("iter-step", "", "list(1)"),
            limits,
            "Unsupported",
            true,
        ),
        (
            Request::new("iter-range", "", "0")
                .with_operand("end", "2")
                .with_operand("step", "0"),
            limits,
            "InvalidInterval",
            true,
        ),
        (
            Request::new("col-len", "", "missing"),
            limits,
            "UnknownSymbol",
            true,
        ),
        (
            Request::new("encode-value", "", "[1, {a: \"x\"}, (2, true)]"),
            limits,
            "ok",
            true,
        ),
        (
            Request::new("value-digest", "", "[1, {a: \"x\"}, (2, true)]"),
            limits,
            "ok",
            true,
        ),
        (
            Request::new("decode-value", "", "\"014402ff6869\""),
            limits,
            "ok",
            true,
        ),
        (
            Request::new("decode-value", "", "\"014403ff6869\""),
            limits,
            "InvalidEncoding",
            true,
        ),
        (
            Request::new("literal", "", "[1, 2, 3]"),
            limits.with_max_output_bytes(8),
            "ok",
            false,
        ),
    ];
    let mut lines = Vec::new();
    for (request, step_limits, expected, expect_line) in &steps {
        let mut step_context = Context::new(*step_limits, CancelFlag::new());
        let outcome = execute(request, &mut step_context);
        if result_kind(&outcome) != *expected {
            return ("mismatch", None);
        }
        match (publish(&outcome, &mut step_context), *expect_line) {
            (Some(line), true) => lines.extend_from_slice(&line),
            (None, false) => lines.extend_from_slice(b"no line\n"),
            _ => return ("mismatch", None),
        }
    }
    ("ok", Some(lines))
}

fn value_model_cases() -> [NumericCase; 15] {
    let limits = Limits::new().with_max_work(5_000_000);
    [
        NumericCase {
            id: "value_truth_and_term",
            expected: "ok",
            limits,
            job: value_truth_and_term,
        },
        NumericCase {
            id: "value_binary64_display_and_equality",
            expected: "ok",
            limits,
            job: value_binary64_display_and_equality,
        },
        NumericCase {
            id: "value_random_stream",
            expected: "ok",
            limits,
            job: value_random_stream,
        },
        NumericCase {
            id: "value_erased_polynomial_all_five_rings",
            expected: "ok",
            limits,
            job: value_erased_polynomial_all_five_rings,
        },
        NumericCase {
            id: "value_limit_and_rollback",
            expected: "ok",
            limits,
            job: value_limit_and_rollback,
        },
        NumericCase {
            id: "value_text",
            expected: "ok",
            limits,
            job: |context| collection_case(context, text_value),
        },
        NumericCase {
            id: "value_list",
            expected: "ok",
            limits,
            job: |context| collection_case(context, list_value),
        },
        NumericCase {
            id: "value_tuple",
            expected: "ok",
            limits,
            job: |context| collection_case(context, tuple_value),
        },
        NumericCase {
            id: "value_record",
            expected: "ok",
            limits,
            job: |context| collection_case(context, record_value),
        },
        NumericCase {
            id: "value_map",
            expected: "ok",
            limits,
            job: |context| collection_case(context, map_value),
        },
        NumericCase {
            id: "value_iterator",
            expected: "ok",
            limits,
            job: value_iterator,
        },
        NumericCase {
            id: "value_iterator_nested",
            expected: "ok",
            // Every level is charged the cost of all levels below it.
            limits: limits.with_max_work(100_000_000),
            job: value_iterator_nested,
        },
        NumericCase {
            id: "value_iterator_refused",
            expected: "ok",
            limits,
            job: value_iterator_refused,
        },
        NumericCase {
            id: "value_assumption_scope",
            expected: "ok",
            limits,
            job: value_assumption_scope,
        },
        NumericCase {
            id: "value_collection_and_iterator_commands",
            expected: "ok",
            limits,
            job: value_collection_and_iterator_commands,
        },
    ]
}

/// One request of a session case with its limits and the result kind that it
/// must end with. The case gives it the version of its session.
type SessionStep = (Request, Limits, &'static str);

/// The request of `session-set` that binds `name` to the value of `operation`
/// on `input` in the variable `x`.
fn assign(name: &str, operation: &str, input: &str) -> Request {
    Request::new("session-set", "x", input)
        .with_operand("name", name)
        .with_operand("operation", operation)
}

/// Runs `steps` one after another in a new session, each in a context of its
/// own, and returns the lines that a host publishes, `no line` for a value
/// whose line does not fit. The session, which must end with `bindings`
/// bindings, is dropped with them.
fn session_case(steps: &[SessionStep], bindings: usize) -> (&'static str, Option<Vec<u8>>) {
    let mut session = Session::new();
    let mut lines = Vec::new();
    for (request, limits, expected) in steps {
        let request = request.clone().with_context_version(session.version());
        let mut context = Context::new(*limits, CancelFlag::new());
        let outcome = session.execute(&request, &mut context);
        if result_kind(&outcome) != *expected {
            return ("mismatch", None);
        }
        match publish(&outcome, &mut context) {
            Some(line) => lines.extend_from_slice(&line),
            None => lines.extend_from_slice(b"no line\n"),
        }
    }
    if session.len() != bindings {
        return ("mismatch", None);
    }
    ("ok", Some(lines))
}

/// A session that assigns, replaces, reads, lists, exceeds a limit and clears.
fn session_sequence(context: &mut Context) -> (&'static str, Option<Vec<u8>>) {
    let limits = *context.limits();
    let read = |name| Request::new("session-get", "", "").with_operand("name", name);
    let division = assign("p", "divrem", "x^2 - 1").with_operand("divisor", "x - 1");
    session_case(
        &[
            (assign("a", "eval", "1/3"), limits, "ok"),
            (assign("a", "simplify", "(a + x)^2"), limits, "ok"),
            (division, limits, "ok"),
            (read("a"), limits, "ok"),
            (read("p"), limits, "ok"),
            (read("q"), limits, "UnknownSymbol"),
            (Request::new("simplify", "x", "a + 1"), limits, "ok"),
            (Request::new("eval", "x", "p + 1"), limits, "Unsupported"),
            (Request::new("session-vars", "", ""), limits, "ok"),
            (
                assign("b", "eval", "1"),
                limits.with_max_nodes(2),
                "ResourceLimit",
            ),
            (
                Request::new("session-clear", "", "").with_operand("name", "p"),
                limits,
                "ok",
            ),
            (Request::new("session-clear", "", ""), limits, "ok"),
        ],
        0,
    )
}

/// A commit whose line does not fit its limits: the binding stays, and the
/// session is dropped with it.
fn session_line_failure(context: &mut Context) -> (&'static str, Option<Vec<u8>>) {
    let limits = *context.limits();
    let small = limits.with_max_output_bytes(20);
    session_case(
        &[
            (assign("p", "factor", "x^2 - 1"), small, "ok"),
            (
                Request::new("session-get", "", "").with_operand("name", "p"),
                limits,
                "ok",
            ),
        ],
        1,
    )
}

/// An assignment that fails at the commit, where the byte of the name does
/// not fit next to the 5 bytes of the number 1.
fn session_commit_failure(context: &mut Context) -> (&'static str, Option<Vec<u8>>) {
    let limits = context.limits().with_max_storage_bytes(5);
    session_case(
        &[
            (assign("a", "eval", "1"), limits, "ResourceLimit"),
            (
                assign("a", "eval", "1"),
                limits.with_max_storage_bytes(6),
                "ok",
            ),
        ],
        1,
    )
}

/// The request of `assume` of `facts`, in place of the assumptions of the
/// session.
fn assume_only(facts: &str) -> Request {
    Request::new("assume", "", facts).with_operand("mode", "replace")
}

/// A session that adds to its assumptions, reads and replaces them, fails to
/// change them, lets two operations use them, and reads a scope and a series
/// that it binds by their names.
fn session_assumptions(context: &mut Context) -> (&'static str, Option<Vec<u8>>) {
    let limits = *context.limits();
    let assume = |facts| Request::new("assume", "", facts);
    let read = || Request::new("assumptions", "", "");
    let series = assign("t", "f-series", "sin(x)")
        .with_operand("center", "0")
        .with_operand("order", "5");
    let refine = Request::new("f-refine", "x", "sqrt(x^2)").with_operand("scope", "s");
    let number = Request::new("approx", "x", "x")
        .with_operand("precision", "16")
        .with_operand("scope", "-")
        .with_operand("binding", "x = 2");
    session_case(
        &[
            (series, limits, "ok"),
            (
                Request::new("series-coeff", "", "t").with_operand("power", "3"),
                limits,
                "ok",
            ),
            (assume("x: positive"), limits, "ok"),
            (assume("y: real"), limits, "ok"),
            (assume("x: negative"), limits, "ContradictoryAssumptions"),
            (assume("x: prime"), limits, "Syntax"),
            (assume("s"), limits, "UnknownSymbol"),
            (assume("t"), limits, "Unsupported"),
            (read(), limits, "ok"),
            (
                assign("s", "assumptions", "").with_operand("scope", "z: real"),
                limits,
                "ok",
            ),
            (assume("s"), limits, "ok"),
            (refine, limits, "ok"),
            (number, limits, "ok"),
            (assume_only("-"), limits, "ok"),
            (read(), limits, "ok"),
        ],
        2,
    )
}

/// Two replacements of the assumptions that fail before the commit: at the charge
/// of the copy of the new scope, the last one of the request, and because the
/// empty scope of 8 bytes, once it is read, does not fit next to the 10 bytes of
/// `x: real`. A change of the assumptions cannot fail at the storage check of the commit, which counts the
/// new scope without the old one and so no more than the copy did.
fn session_assume_commit_failure(context: &mut Context) -> (&'static str, Option<Vec<u8>>) {
    let limits = *context.limits();
    let mut whole = Context::new(limits, CancelFlag::new());
    let outcome = Session::new().execute(&assume_only("y: real"), &mut whole);
    if result_kind(&outcome) != "ok" {
        return ("mismatch", None);
    }
    let short = limits.with_max_work(whole.work_used().saturating_sub(1));
    session_case(
        &[
            (assume_only("x: real"), limits, "ok"),
            (assume_only("y: real"), short, "ResourceLimit"),
            (
                assume_only("-"),
                limits.with_max_storage_bytes(17),
                "ResourceLimit",
            ),
            (Request::new("assumptions", "", ""), limits, "ok"),
            (assume_only("-"), limits.with_max_storage_bytes(18), "ok"),
        ],
        0,
    )
}

/// The work of `request` in `session`, when it ends with a value.
fn whole_work(session: &mut Session, request: &Request, limits: Limits) -> Option<u64> {
    let request = request.clone().with_context_version(session.version());
    let mut whole = Context::new(limits, CancelFlag::new());
    let outcome = session.execute(&request, &mut whole);
    (result_kind(&outcome) == "ok").then(|| whole.work_used())
}

/// The steps of `request` with an eighth to seven eighths of its work, with all of
/// it but one unit, and with all of it, so that they stop at places from its start
/// to its end. Runs it in `session` to measure its work.
fn stopped_steps(
    session: &mut Session,
    request: Request,
    limits: Limits,
) -> Option<Vec<SessionStep>> {
    let work = whole_work(session, &request, limits)?;
    let parts = (1..8).map(|part| work * part / 8).chain([work - 1]);
    let stopped = parts.map(|part| (request.clone(), limits.with_max_work(part), "ResourceLimit"));
    let mut steps: Vec<SessionStep> = stopped.collect();
    steps.push((request, limits, "ok"));
    Some(steps)
}

/// A session whose requests name its values: as whole operands, inside
/// expressions, one that has no place there and one that is not bound. Three of
/// them, which put a rational function, a function value with a condition and
/// assumptions, and a ball into their operands, also run with an eighth to seven
/// eighths of their work and with all of it but one unit, so that they stop at
/// places from their start to their end.
fn session_stored_names(context: &mut Context) -> (&'static str, Option<Vec<u8>>) {
    let limits = *context.limits();
    let ask = |operation, input| Request::new(operation, "x", input);
    let at = |point| ask("at", "0*f + a").with_operand("point", point);
    let ball = assign("B", "ball", "16")
        .with_operand("real_lower", "1")
        .with_operand("real_upper", "10001/10000");
    let approx = ask("approx", "g + B^2")
        .with_operand("precision", "P")
        .with_operand("scope", "-")
        .with_operand("binding", "x = B + 1");
    let mut session = Session::new();
    let mut steps: Vec<SessionStep> = Vec::new();
    for request in [
        assign("f", "rat-diff", "((x^2 - 1)/(x - 1))^2/2"),
        assign("a", "simplify", "x + 1"),
        assign("g", "fexpr", "x + 0*log(x)").with_operand("scope", "x: nonnegative"),
        ball,
        assign("P", "precision", "8").with_operand("rounding", "nearest"),
    ] {
        if whole_work(&mut session, &request, limits).is_none() {
            return ("mismatch", None);
        }
        steps.push((request, limits, "ok"));
    }
    for request in [at("3"), ask("fexpr", "sqrt(g^2) + a"), approx] {
        let Some(stopped) = stopped_steps(&mut session, request, limits) else {
            return ("mismatch", None);
        };
        steps.extend(stopped);
    }
    let refine = ask("refine", "r").with_operand("width", "1/100");
    let positive = ask("set-intersect", "s").with_operand("right", "q");
    let negative = ask("fexpr", "g + 1").with_operand("scope", "x: negative");
    steps.extend([
        (at("1"), limits, "OutsideDomain"),
        (negative, limits, "ContradictoryAssumptions"),
        (assign("r", "roots", "x^2 - 2"), limits, "ok"),
        (assign("s", "set", "Icc(0, 1)"), limits, "ok"),
        (assign("q", "ineq", "x > 0"), limits, "ok"),
        (assign("p", "factor", "x^2 - 1"), limits, "ok"),
        (refine, limits, "ok"),
        (positive, limits, "ok"),
        (ask("simplify", "r"), limits, "ok"),
        (ask("simplify", "f"), limits, "ok"),
        (ask("expand", "p + 1"), limits, "ok"),
        (ask("eval", "0*r"), limits, "Unsupported"),
        (ask("set", "n"), limits, "UnknownSymbol"),
        (assign("f", "rat-diff", "f^2/2"), limits, "ok"),
        (Request::new("session-clear", "", ""), limits, "ok"),
    ]);
    session_case(&steps, 0)
}

/// A session that binds every collection kind, calls all nine collection and
/// literal commands by bound name, exceeds `max_nodes` while a `col-concat`
/// builds its list and `max_work` at the unit for binding the finished list,
/// and clears its bindings.
fn session_collection_commands(context: &mut Context) -> (&'static str, Option<Vec<u8>>) {
    let limits = *context.limits();
    session_case(
        &[
            (assign("lst", "literal", "list(5, 7, \"a\")"), limits, "ok"),
            (assign("tup", "literal", "tuple(1, 2)"), limits, "ok"),
            (
                assign("rec", "literal", "record(z: 7, a: lst)"),
                limits,
                "ok",
            ),
            (
                assign("mp", "literal", "map(\"k\": 3, 2: \"two\", true: 9)"),
                limits,
                "ok",
            ),
            (assign("txt", "literal", "\"abcde\""), limits, "ok"),
            (
                assign("tr", "col-contains", "mp").with_operand("key", "true"),
                limits,
                "ok",
            ),
            (Request::new("col-len", "", "lst"), limits, "ok"),
            (
                Request::new("col-elem", "", "lst").with_operand("position", "1"),
                limits,
                "ok",
            ),
            (
                Request::new("col-slice", "", "txt")
                    .with_operand("start", "1")
                    .with_operand("end", "4"),
                limits,
                "ok",
            ),
            (
                assign("joined", "col-concat", "tup").with_operand("right", "tuple(3)"),
                limits,
                "ok",
            ),
            (
                Request::new("col-equal", "", "joined").with_operand("right", "tuple(1, 2, 3)"),
                limits,
                "ok",
            ),
            (
                Request::new("col-field", "", "rec").with_operand("field", "a"),
                limits,
                "ok",
            ),
            (
                Request::new("col-lookup", "", "mp").with_operand("key", "2"),
                limits,
                "ok",
            ),
            (
                Request::new("col-contains", "", "mp").with_operand("key", "99"),
                limits,
                "ok",
            ),
            (
                Request::new("col-equal", "", "tr").with_operand("right", "true"),
                limits,
                "ok",
            ),
            // Both operands (`lst` and `list(9)`) are read; building the
            // concatenated list stops at `Required(28)` nodes (28 succeeds).
            (
                assign("fail_rb", "col-concat", "lst").with_operand("right", "list(9)"),
                limits.with_max_nodes(27),
                "ResourceLimit",
            ),
            // The full request takes 116 work units; 115 finishes building the
            // concatenated list and stops at the last unit, the one for
            // binding it, before the commit.
            (
                assign("fail_rb", "col-concat", "lst").with_operand("right", "list(9)"),
                limits.with_max_work(115),
                "ResourceLimit",
            ),
            (Request::new("session-clear", "", ""), limits, "ok"),
        ],
        0,
    )
}

/// A session that binds iterators from the eight constructors without a function, steps
/// a range (`yield`, `done`) and a zip (`skip`, `yield`, `done`), materializes
/// finite iterators, refuses infinite ones, exceeds `max_work` in the middle of
/// an `iter-collect` and again at the unit for binding its finished list, and
/// clears its bindings. Then it binds user functions, steps and materializes a
/// map and a filter by them, ends in an error and in a state in the middle of a
/// materialization, and clears its bindings again.
fn session_iterator_commands(context: &mut Context) -> (&'static str, Option<Vec<u8>>) {
    let limits = *context.limits();
    session_case(
        &[
            (
                assign("r", "iter-range", "0")
                    .with_operand("end", "5")
                    .with_operand("step", "2"),
                limits,
                "ok",
            ),
            (assign("c", "iter-counter", "1"), limits, "ok"),
            (assign("rp", "iter-repeat", "\"a\""), limits, "ok"),
            (assign("l", "iter-list", "[10, 20]"), limits, "ok"),
            (
                assign("z", "iter-zip", "r").with_operand("right", "l"),
                limits,
                "ok",
            ),
            (
                assign("p", "iter-product", "")
                    .with_operand("source", "[0, 1]")
                    .with_operand("source", "[2, 3]"),
                limits,
                "ok",
            ),
            (
                assign("pm", "iter-permutations", "[1, 2, 3]").with_operand("count", "2"),
                limits,
                "ok",
            ),
            (
                assign("cb", "iter-combinations", "[1, 2, 3]").with_operand("count", "2"),
                limits,
                "ok",
            ),
            (assign("rs0", "iter-step", "r"), limits, "ok"),
            (
                assign("r1", "col-field", "rs0").with_operand("field", "next"),
                limits,
                "ok",
            ),
            (assign("rs1", "iter-step", "r1"), limits, "ok"),
            (
                assign("r2", "col-field", "rs1").with_operand("field", "next"),
                limits,
                "ok",
            ),
            (assign("rs2", "iter-step", "r2"), limits, "ok"),
            (
                assign("r3", "col-field", "rs2").with_operand("field", "next"),
                limits,
                "ok",
            ),
            (Request::new("iter-step", "", "r3"), limits, "ok"),
            (assign("zs0", "iter-step", "z"), limits, "ok"),
            (
                assign("z1", "col-field", "zs0").with_operand("field", "next"),
                limits,
                "ok",
            ),
            (assign("zs1", "iter-step", "z1"), limits, "ok"),
            (
                assign("z2", "col-field", "zs1").with_operand("field", "next"),
                limits,
                "ok",
            ),
            (assign("zs2", "iter-step", "z2"), limits, "ok"),
            (
                assign("z3", "col-field", "zs2").with_operand("field", "next"),
                limits,
                "ok",
            ),
            (assign("zs3", "iter-step", "z3"), limits, "ok"),
            (
                assign("z4", "col-field", "zs3").with_operand("field", "next"),
                limits,
                "ok",
            ),
            (assign("zs4", "iter-step", "z4"), limits, "ok"),
            (
                assign("z5", "col-field", "zs4").with_operand("field", "next"),
                limits,
                "ok",
            ),
            (Request::new("iter-step", "", "z5"), limits, "ok"),
            (Request::new("iter-collect", "", "r"), limits, "ok"),
            (Request::new("iter-collect", "", "l"), limits, "ok"),
            (Request::new("iter-collect", "", "z"), limits, "ok"),
            (Request::new("iter-collect", "", "p"), limits, "ok"),
            (Request::new("iter-collect", "", "pm"), limits, "ok"),
            (Request::new("iter-collect", "", "cb"), limits, "ok"),
            (
                Request::new("iter-collect", "", "c"),
                limits,
                "ResourceLimit",
            ),
            (
                Request::new("iter-collect", "", "rp"),
                limits,
                "ResourceLimit",
            ),
            // Reading `p` takes 15 work units; 400 stops in the middle of the
            // collection, so the elements already collected are released.
            (
                assign("rolled", "iter-collect", "p"),
                limits.with_max_work(400),
                "ResourceLimit",
            ),
            // The full request takes 658 work units; 657 finishes collecting
            // the list and stops at the last unit, the one for binding it,
            // before the commit.
            (
                assign("rolled", "iter-collect", "p"),
                limits.with_max_work(657),
                "ResourceLimit",
            ),
            (Request::new("session-clear", "", ""), limits, "ok"),
            (
                assign("s", "iter-range", "0").with_operand("end", "4"),
                limits,
                "ok",
            ),
            (
                Request::new("fn", "", "fn half(x) = 1/(x - 2)"),
                limits,
                "ok",
            ),
            (
                Request::new("fn", "", "fn pair(x) := { [x, x^2] }"),
                limits,
                "ok",
            ),
            (
                Request::new("fn", "", "fn last(x) := { run col-equal(x, 3) }"),
                limits,
                "ok",
            ),
            (
                Request::new("fn", "", "fn open(x) := { run col-equal(x, w) }"),
                limits,
                "ok",
            ),
            (
                assign("m", "iter-map", "s").with_operand("function", "pair"),
                limits,
                "ok",
            ),
            (
                assign("o", "iter-filter", "s").with_operand("function", "last"),
                limits,
                "ok",
            ),
            (
                assign("h", "iter-map", "s").with_operand("function", "half"),
                limits,
                "ok",
            ),
            (
                assign("u", "iter-filter", "s").with_operand("function", "open"),
                limits,
                "ok",
            ),
            (Request::new("iter-step", "", "m"), limits, "ok"),
            (Request::new("iter-step", "", "o"), limits, "ok"),
            (Request::new("iter-collect", "", "m"), limits, "ok"),
            (Request::new("iter-collect", "", "o"), limits, "ok"),
            (
                Request::new("iter-collect", "", "h"),
                limits,
                "DivisionByZero",
            ),
            (Request::new("iter-collect", "", "u"), limits, "state"),
            (
                Request::new("iter-collect", "", "m"),
                limits.with_max_work(400),
                "ResourceLimit",
            ),
            (Request::new("session-clear", "", ""), limits, "ok"),
        ],
        0,
    )
}

/// A session that makes and forks random streams, samples integers with rejected
/// words and a permutation, takes the stream out of a record, asks for an empty
/// range and for another kind of stream, exceeds `max_work` between two blocks
/// and clears its bindings.
fn session_random_commands(context: &mut Context) -> (&'static str, Option<Vec<u8>>) {
    let limits = *context.limits();
    let integers = |name: &str, high: &str| {
        assign(name, "rand-int", "s")
            .with_operand("low", "0")
            .with_operand("high", high)
            .with_operand("count", "12")
    };
    session_case(
        &[
            (assign("s", "rand-stream", "42"), limits, "ok"),
            (
                assign("f", "rand-fork", "s").with_operand("label", "1"),
                limits,
                "ok",
            ),
            (integers("r", "9223372036854775808"), limits, "ok"),
            (
                assign("t", "col-field", "r").with_operand("field", "stream"),
                limits,
                "ok",
            ),
            (
                assign(
                    "p",
                    "rand-permute",
                    "[[1, 2], x, \"a\", 4, 5, 6, 7, 8, 9, 10]",
                )
                .with_operand("stream", "t"),
                limits,
                "ok",
            ),
            (integers("r", "-1"), limits, "OutsideDomain"),
            (
                Request::new("rand-permute", "", "[1, 2]").with_operand("stream", "r"),
                limits,
                "Unsupported",
            ),
            // 234 work units are charged when the eight words of the first block
            // are taken, and the second block would take 64 more.
            (
                integers("r", "9223372036854775808"),
                limits.with_max_work(260),
                "ResourceLimit",
            ),
            (Request::new("session-clear", "", ""), limits, "ok"),
        ],
        0,
    )
}

/// A session that defines functions and runs calls and programs: a recursion, a
/// chain of functions that each hold the one before, a chain of maps that a loop
/// builds, commands, and calls in the operands of other operations. Each of these
/// also runs with parts of its work, so that frames, arguments, loops and
/// half-built values are released wherever it stops. Then calls and programs fail:
/// at the limits of the frames and of the storage, in a loop, in a function that a
/// command applies, with a wrong number of arguments and when they are read; and
/// one ends in a state.
fn session_functions_and_programs(context: &mut Context) -> (&'static str, Option<Vec<u8>>) {
    let limits = context.limits().with_max_work(10_000_000);
    let ask = |operation, input| Request::new(operation, "x", input);
    let chain = "{ fn wrap(g) := { fn next(x) := { let y = call g(x); y + 1 }; next }; \
         let f = twice; for k in run iter-range(0, 12) do { let f = call wrap(f) }; f }";
    let maps = "{ let m = run iter-range(0, 3); \
         for k in run iter-range(0, 12) do { let m = run iter-map(m, twice) }; m }";
    let inner = "{ fn add(a, b) = a + b; let t = 0; \
         for p in [[1, 2], [3, 4]] do { for v in p do { let t = call add(t, v) } }; \
         let s = run col-concat(\"a\", \"b\"); \
         if t > 9 then { record(sum: t, text: s) } else { 1/0 } }";
    let mut session = Session::new();
    let mut steps: Vec<SessionStep> = Vec::new();
    for request in [
        ask("fn", "fn twice(x) = 2*x"),
        ask(
            "fn",
            "fn fact(n) := { if n == 0 then { 1 } else { let p = call fact(n - 1); n*p } }",
        ),
        assign("chain", "program", chain),
        assign("maps", "program", maps),
        ask("fn", "fn held(x) := { call chain(x) }"),
        ask("call", "call fact(6)"),
        ask("call", "call held(1)"),
        ask("iter-collect", "maps"),
        ask("program", inner),
        ask("expand", "(x + twice(3))*fact(3)"),
        ask("col-concat", "[fact(3)]").with_operand("right", "[held(1), chain]"),
    ] {
        let Some(stopped) = stopped_steps(&mut session, request, limits) else {
            return ("mismatch", None);
        };
        steps.extend(stopped);
    }
    let grow =
        "{ let s = \"ab\"; for k in run iter-range(0, 20) do { let s = run col-concat(s, s) }; s }";
    let fail =
        "{ fn bad(x) = 1/(x - 2); run iter-collect(run iter-map(run iter-range(0, 4), bad)) }";
    steps.extend([
        (ask("call", "call fact(40)"), limits, "ResourceLimit"),
        (
            ask("program", grow),
            limits.with_max_storage_bytes(20_000),
            "ResourceLimit",
        ),
        (
            ask("program", "{ for k in [2, 1, 0] do { let q = [k, 1/k] } }"),
            limits,
            "DivisionByZero",
        ),
        (ask("program", fail), limits, "DivisionByZero"),
        (
            ask("program", "{ fn one(x) = x; call one(1, 2) }"),
            limits,
            "InvalidBinding",
        ),
        (ask("call", "call twice()"), limits, "Syntax"),
        (ask("program", "{ let a = [1, 2]; for }"), limits, "Syntax"),
        (ask("fn", "fn twice(x, x) = x"), limits, "InvalidBinding"),
        (ask("eval", "twice(1) + fact(1/2)"), limits, "ResourceLimit"),
        (
            ask("program", "{ let a = [1]; if w > 0 then { a } else { 2 } }"),
            limits,
            "state",
        ),
        (Request::new("session-clear", "", ""), limits, "ok"),
    ]);
    session_case(&steps, 0)
}

/// Exercises `free_read_names`, `extract_dependencies`, `DependencySet::encode`,
/// stateless `deps` and session `deps` (across `expr`, `fn`, `program`, `call`,
/// invalid `kind`, and `max_work` failure) for zero leaked bytes across repeated
/// runs.
fn session_dependencies(context: &mut Context) -> (&'static str, Option<Vec<u8>>) {
    let limits = *context.limits();
    let mut table = UserCallTable::new();
    table.insert("f", 1);
    let Ok(expr) = parse_with_calls("a*x + f(b)", &table, context) else {
        return ("error", None);
    };
    let Ok(prog) = parse_program(
        "program { let n = run col-len(xs); run iter-range(0, n) }",
        &table,
        context,
    ) else {
        return ("error", None);
    };
    let Ok(free_expr) = free_read_names(CompiledUnit::Expr(&expr), context) else {
        return ("error", None);
    };
    let bound: BTreeSet<String> = ["a", "b", "f", "xs", "unused"]
        .into_iter()
        .map(String::from)
        .collect();
    let Ok(deps_expr) = extract_dependencies(CompiledUnit::Expr(&expr), &bound, context) else {
        return ("error", None);
    };
    let Ok(deps_prog) = extract_dependencies(CompiledUnit::Program(&prog), &bound, context) else {
        return ("error", None);
    };
    let Ok(wire_expr) = deps_expr.encode(context) else {
        return ("error", None);
    };
    let Ok(wire_prog) = deps_prog.encode(context) else {
        return ("error", None);
    };
    let stateless_outcome = execute(&Request::new("deps", "", "a + b"), context);
    let Ok(stateless_line) = serialize(&stateless_outcome, context) else {
        return ("error", None);
    };
    let (status, Some(mut summary)) = session_case(
        &[
            (assign("a", "eval", "3"), limits, "ok"),
            (assign("b", "literal", "[1, 2]"), limits, "ok"),
            (Request::new("fn", "", "fn f(x) = x + a"), limits, "ok"),
            (Request::new("deps", "", "f(b) + a + u"), limits, "ok"),
            (
                Request::new("deps", "", "fn g(x) = x + a").with_operand("kind", "fn"),
                limits,
                "ok",
            ),
            (
                Request::new("deps", "", "{ let a = a + 1; [a, b] }")
                    .with_operand("kind", " program "),
                limits,
                "ok",
            ),
            (
                Request::new("deps", "", "call f(b)").with_operand("kind", "call"),
                limits,
                "ok",
            ),
            (
                Request::new("deps", "", "a + b").with_operand("kind", "bad"),
                limits,
                "Syntax",
            ),
            (
                Request::new("deps", "", "f(b) + a"),
                limits.with_max_work(3),
                "ResourceLimit",
            ),
            (Request::new("session-clear", "", ""), limits, "ok"),
        ],
        0,
    ) else {
        return ("mismatch", None);
    };
    summary.extend_from_slice(&stateless_line);
    summary.extend_from_slice(&wire_expr);
    summary.extend_from_slice(&wire_prog);
    summary.push(free_expr.len() as u8);
    (status, Some(summary))
}

/// The session cases checked for zero leaked bytes across `RUNS` repeated
/// runs.
fn session_cases() -> [NumericCase; 11] {
    let limits = Limits::new();
    [
        NumericCase {
            id: "session_sequence",
            expected: "ok",
            limits,
            job: session_sequence,
        },
        NumericCase {
            id: "session_line_failure",
            expected: "ok",
            limits,
            job: session_line_failure,
        },
        NumericCase {
            id: "session_commit_failure",
            expected: "ok",
            limits,
            job: session_commit_failure,
        },
        NumericCase {
            id: "session_assumptions",
            expected: "ok",
            limits,
            job: session_assumptions,
        },
        NumericCase {
            id: "session_assume_commit_failure",
            expected: "ok",
            limits,
            job: session_assume_commit_failure,
        },
        NumericCase {
            id: "session_stored_names",
            expected: "ok",
            limits,
            job: session_stored_names,
        },
        NumericCase {
            id: "session_collection_commands",
            expected: "ok",
            limits,
            job: session_collection_commands,
        },
        NumericCase {
            id: "session_iterator_commands",
            expected: "ok",
            limits,
            job: session_iterator_commands,
        },
        NumericCase {
            id: "session_random_commands",
            expected: "ok",
            limits,
            job: session_random_commands,
        },
        NumericCase {
            id: "session_functions_and_programs",
            expected: "ok",
            limits,
            job: session_functions_and_programs,
        },
        NumericCase {
            id: "session_dependencies",
            expected: "ok",
            limits,
            job: session_dependencies,
        },
    ]
}

/// The answer vectors, embedded when the program is built.
const VECTORS: &str = include_str!("../../../vectors/r02.tsv");

/// The header row of the vector file.
const HEADER: &str = "id\toperation\tvariable\tinput\tresult\tanswer\tlimits";

/// The cases of the vector file.
const CASES: usize = 58;

/// The runs of each case.
const RUNS: usize = 100;

/// The stack of the thread of a child process of the profile: 1 MiB, far
/// more than any probe needs.
const PROBE_STACK: usize = 1 << 20;

/// The most padding frames that the search of the profile tries: more than
/// fit on `PROBE_STACK`, since a frame holds at least 256 bytes.
const PADDING_CAP: u64 = 8_192;

/// The time that one child process of the search may take.
const PROBE_TIMEOUT: Duration = Duration::from_secs(60);

/// The runs that must all complete under the headroom of a probe.
const CONFIRMATIONS: usize = 10;

/// The values of `max_depth` of the deep inputs of the profile.
const DEPTHS: [u64; 4] = [128, 1_024, 8_192, 65_536];

/// The bytes of the blocks handed out and not yet taken back.
static LIVE: AtomicU64 = AtomicU64::new(0);

/// The largest value that `LIVE` reached since it was last reset.
static PEAK: AtomicU64 = AtomicU64::new(0);

/// The blocks handed out so far.
static BLOCKS: AtomicU64 = AtomicU64::new(0);

/// The system allocator, counting the bytes of the blocks it hands out and
/// takes back. The other methods of the trait keep their default bodies,
/// which call these two, so a reallocation counts as an allocation and a
/// deallocation.
struct Counting;

#[allow(
    unsafe_code,
    reason = "a global allocator implements the unsafe trait `GlobalAlloc`; this wrapper is the only unsafe code of the crate"
)]
// SAFETY: both methods pass their arguments unchanged to the system
// allocator and return what it returns, so every block and every layout
// meets the contract of `GlobalAlloc` as it does for `System`. The counts
// are atomics outside the blocks and never touch their memory.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        // SAFETY: the caller of `alloc` guarantees that `layout` has a
        // nonzero size, and the system allocator receives the same layout.
        let block = unsafe { System.alloc(layout) };
        if !block.is_null() {
            let size = layout.size() as u64;
            // The live bytes never come near `u64::MAX`; the addition cannot
            // panic inside the allocator in any case.
            let live = LIVE.fetch_add(size, Ordering::SeqCst).wrapping_add(size);
            PEAK.fetch_max(live, Ordering::SeqCst);
            BLOCKS.fetch_add(1, Ordering::SeqCst);
        }
        block
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        // SAFETY: the caller of `dealloc` guarantees that `block` was handed
        // out by this allocator with `layout`, and every such block came from
        // the system allocator with the same layout.
        unsafe { System.dealloc(block, layout) };
        LIVE.fetch_sub(layout.size() as u64, Ordering::SeqCst);
    }
}

#[global_allocator]
static ALLOCATOR: Counting = Counting;

// ---------------------------------------------------------------------------
// The cases

/// One case of the vector file: its id, its request, the result kind that it
/// must end with and its limits.
struct Case<'a> {
    id: &'a str,
    request: Request,
    result: &'a str,
    limits: Limits,
}

/// Reads the cases of a vector file: the header row, then one case per
/// line with seven tab-separated columns. `tests/vectors.rs` in the package
/// checks the format itself; this reader only rejects what it cannot use.
fn cases(text: &str) -> Result<Vec<Case<'_>>, String> {
    let mut lines = text.lines();
    if lines.next() != Some(HEADER) {
        return Err("line 1: expected the header row".to_owned());
    }
    let mut cases = Vec::new();
    for (index, line) in lines.enumerate() {
        let at = index + 2;
        let columns: Vec<&str> = line.split('\t').collect();
        let [id, operation, variable, input, result, _answer, limits] = columns.as_slice() else {
            return Err(format!("line {at}: {} columns instead of 7", columns.len()));
        };
        let limits = case_limits(limits).map_err(|message| format!("line {at}: {message}"))?;
        cases.push(Case {
            id,
            request: Request::new(operation, variable, input),
            result,
            limits,
        });
    }
    Ok(cases)
}

/// The limits of the `limits` column: the defaults, with the `field=value`
/// settings of the column, separated by `;`, applied on top; `-` for none.
fn case_limits(column: &str) -> Result<Limits, String> {
    let mut limits = Limits::new();
    if column == "-" {
        return Ok(limits);
    }
    for setting in column.split(';') {
        let Some((field, value)) = setting.split_once('=') else {
            return Err(format!("limit setting without '=': {setting}"));
        };
        let Ok(value) = value.parse::<u64>() else {
            return Err(format!("limit value is not a u64: {setting}"));
        };
        limits = match field {
            "max_work" => limits.with_max_work(value),
            "max_input_bytes" => limits.with_max_input_bytes(value),
            "max_output_bytes" => limits.with_max_output_bytes(value),
            "max_depth" => limits.with_max_depth(value),
            "max_nodes" => limits.with_max_nodes(value),
            "max_storage_bytes" => limits.with_max_storage_bytes(value),
            "max_integer_bits" => limits.with_max_integer_bits(value),
            "max_exponent" => limits.with_max_exponent(value),
            "max_frames" => limits.with_max_frames(value),
            _ => return Err(format!("unknown Limits field: {field}")),
        };
    }
    Ok(limits)
}

/// The result kind of an outcome, as the `result` column of the vector file
/// names it: `ok` for a value, `state` for a state, and the kind of an
/// error.
fn result_kind(outcome: &Outcome) -> &'static str {
    match outcome.result() {
        Ok(Settled::Value(_)) => "ok",
        Ok(_) => "state",
        Err(error) => match error.kind() {
            ErrorKind::ResourceLimit => "ResourceLimit",
            ErrorKind::Cancelled => "Cancelled",
            ErrorKind::DeadlineExceeded => "DeadlineExceeded",
            ErrorKind::Fault(FaultKind::Syntax) => "Syntax",
            ErrorKind::Fault(FaultKind::UnknownSymbol) => "UnknownSymbol",
            ErrorKind::Fault(FaultKind::DivisionByZero) => "DivisionByZero",
            ErrorKind::Fault(FaultKind::NonIntegerExponent) => "NonIntegerExponent",
            ErrorKind::Fault(FaultKind::NotPolynomial) => "NotPolynomial",
            ErrorKind::Fault(FaultKind::Unsupported) => "Unsupported",
            ErrorKind::Fault(FaultKind::Internal) => "Internal",
            ErrorKind::Fault(FaultKind::OutsideDomain) => "OutsideDomain",
            ErrorKind::Fault(FaultKind::InvalidInterval) => "InvalidInterval",
            ErrorKind::Fault(FaultKind::InvalidBinding) => "InvalidBinding",
            ErrorKind::Fault(FaultKind::InvalidEncoding) => "InvalidEncoding",
            ErrorKind::Fault(FaultKind::ContradictoryAssumptions) => "ContradictoryAssumptions",
            _ => "another kind",
        },
    }
}

/// The line that a host publishes for `outcome`, written under `own`, the
/// context of its request; when that fails and the outcome is an error, the
/// line written under a fresh context, by the fallback step of the command
/// contract. A value or a state is never written again.
fn publish(outcome: &Outcome, own: &mut Context) -> Option<Vec<u8>> {
    match serialize(outcome, own) {
        Ok(line) => Some(line),
        Err(_) => match outcome.result() {
            Err(_) => {
                let mut fresh = Context::new(Limits::new(), CancelFlag::new());
                serialize(outcome, &mut fresh).ok()
            }
            Ok(_) => None,
        },
    }
}

// ---------------------------------------------------------------------------
// The runs and their verdict

/// What one run left behind and wrote.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Run {
    /// The live bytes after the run, less the baseline.
    left: i128,
    /// The result kind of the outcome.
    result: &'static str,
    /// The length of the published line, or `None` when it has none.
    length: Option<usize>,
    /// The FNV-1a checksum of the line.
    checksum: u64,
    /// The largest number of live bytes above the baseline during the run.
    peak: u64,
}

/// The FNV-1a checksum of `bytes`, computed without allocating.
fn checksum(bytes: &[u8]) -> u64 {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for byte in bytes {
        hash ^= u64::from(*byte);
        hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
    }
    hash
}

/// Measures `job` against `baseline`: `job` returns a result kind and the
/// line that it published, if any; the line is dropped before the live bytes
/// are read, so the run leaves behind only what `job` kept.
fn measure(baseline: u64, job: impl FnOnce() -> (&'static str, Option<Vec<u8>>)) -> Run {
    PEAK.store(LIVE.load(Ordering::SeqCst), Ordering::SeqCst);
    let (result, length, sum) = match job() {
        (result, Some(line)) => (result, Some(line.len()), checksum(&line)),
        (result, None) => (result, None, 0),
    };
    Run {
        left: i128::from(LIVE.load(Ordering::SeqCst)) - i128::from(baseline),
        result,
        length,
        checksum: sum,
        peak: PEAK.load(Ordering::SeqCst).saturating_sub(baseline),
    }
}

/// One run of `request` under `limits`, in a context of its own, measured
/// against `baseline`.
fn run(request: &Request, limits: Limits, baseline: u64) -> Run {
    measure(baseline, || {
        let mut context = Context::new(limits, CancelFlag::new());
        let outcome = execute(request, &mut context);
        (result_kind(&outcome), publish(&outcome, &mut context))
    })
}

/// The bytes of the block that the self-test keeps.
const KEPT: usize = 19;

/// The self-test of the measurement, run on one thread before the baseline:
/// a job that keeps a block of `KEPT` bytes leaves `KEPT` bytes behind, and
/// a job that frees the block that it allocates leaves 0; both reach a peak
/// of at least `KEPT` bytes. The kept block stays allocated for the rest of
/// the process, below the baseline.
fn self_test() -> bool {
    let kept = measure(LIVE.load(Ordering::SeqCst), || {
        std::mem::forget(Vec::<u8>::with_capacity(KEPT));
        ("ok", None)
    });
    let freed = measure(LIVE.load(Ordering::SeqCst), || {
        ("ok", Some(Vec::with_capacity(KEPT)))
    });
    let kept_bytes = i128::try_from(KEPT).unwrap_or(i128::MAX);
    let at_least = u64::try_from(KEPT).unwrap_or(u64::MAX);
    kept.left == kept_bytes && freed.left == 0 && kept.peak >= at_least && freed.peak >= at_least
}

/// The indices of the runs of one case that fail: a run fails when it left
/// bytes behind, ended with another result kind than `expected`, published
/// no line or wrote another line than the first run.
fn failures(runs: &[Run], expected: &str) -> Vec<usize> {
    let Some(first) = runs.first() else {
        return Vec::new();
    };
    let mut failed = Vec::new();
    for (index, found) in runs.iter().enumerate() {
        if found.left != 0
            || found.result != expected
            || found.length.is_none()
            || (found.length, found.checksum) != (first.length, first.checksum)
        {
            failed.push(index);
        }
    }
    failed
}

/// The exit status of the check: 0 when no run failed, 1 otherwise.
fn status(failures: usize) -> u8 {
    if failures == 0 { 0 } else { 1 }
}

/// The runs that the check recorded beyond or short of `RUNS` runs for each
/// of the `CASES` cases and the case with an operand table: 0 when it ran
/// every case `RUNS` times.
fn shortfall(runs: usize) -> usize {
    ((CASES + 1) * RUNS).abs_diff(runs)
}

/// The check: every case, `RUNS` times.
fn check() -> ExitCode {
    let mut cases = match cases(VECTORS) {
        Ok(cases) if cases.len() == CASES => cases,
        Ok(cases) => {
            eprintln!(
                "allocation: vectors/r02.tsv has {} cases instead of {CASES}",
                cases.len()
            );
            return ExitCode::from(1);
        }
        Err(message) => {
            eprintln!("allocation: vectors/r02.tsv: {message}");
            return ExitCode::from(1);
        }
    };
    cases.push(table_case());
    let nf_cases = number_field_cases();
    let num_cmd_cases = numerical_command_cases();
    let num_cases = numeric_cases();
    let val_cases = value_model_cases();
    let session_cases = session_cases();
    if !self_test() {
        eprintln!("allocation: the leak self-test failed");
        return ExitCode::from(1);
    }
    let (encoding_failures, encoding_summary) = encoding::check();
    // Every run is recorded in room allocated before the baseline, so that
    // recording it allocates nothing.
    let mut runs: Vec<Run> = Vec::with_capacity(cases.len() * RUNS);
    let mut nf_runs: Vec<Run> = Vec::with_capacity(nf_cases.len() * RUNS);
    let mut num_cmd_runs: Vec<Run> = Vec::with_capacity(num_cmd_cases.len() * RUNS);
    let mut num_runs: Vec<Run> = Vec::with_capacity(num_cases.len() * RUNS);
    let mut val_runs: Vec<Run> = Vec::with_capacity(val_cases.len() * RUNS);
    let mut session_runs: Vec<Run> = Vec::with_capacity(session_cases.len() * RUNS);
    let baseline = LIVE.load(Ordering::SeqCst);
    let blocks = BLOCKS.load(Ordering::SeqCst);
    for case in &cases {
        for _ in 0..RUNS {
            runs.push(run(&case.request, case.limits, baseline));
        }
    }
    for case in &nf_cases {
        for _ in 0..RUNS {
            nf_runs.push(run(&case.request, case.limits, baseline));
        }
    }
    for case in &num_cmd_cases {
        for _ in 0..RUNS {
            num_cmd_runs.push(run(&case.request, case.limits, baseline));
        }
    }
    for case in &num_cases {
        for _ in 0..RUNS {
            num_runs.push(run_numeric(case, baseline));
        }
    }
    for case in &val_cases {
        for _ in 0..RUNS {
            val_runs.push(run_numeric(case, baseline));
        }
    }
    for case in &session_cases {
        for _ in 0..RUNS {
            session_runs.push(run_numeric(case, baseline));
        }
    }
    let allocated = BLOCKS.load(Ordering::SeqCst) - blocks;
    if shortfall(runs.len()) != 0 {
        eprintln!(
            "allocation: {} runs instead of {}",
            runs.len(),
            (CASES + 1) * RUNS
        );
        return ExitCode::from(1);
    }

    let mut failed = 0;
    let mut peak = (0, "");
    for (id, expected, found) in cases
        .iter()
        .zip(runs.chunks(RUNS))
        .map(|(c, r)| (c.id, c.result, r))
        .chain(
            nf_cases
                .iter()
                .zip(nf_runs.chunks(RUNS))
                .map(|(c, r)| (c.id, c.result, r)),
        )
        .chain(
            num_cmd_cases
                .iter()
                .zip(num_cmd_runs.chunks(RUNS))
                .map(|(c, r)| (c.id, c.result, r)),
        )
        .chain(
            num_cases
                .iter()
                .zip(num_runs.chunks(RUNS))
                .map(|(c, r)| (c.id, c.expected, r)),
        )
        .chain(
            val_cases
                .iter()
                .zip(val_runs.chunks(RUNS))
                .map(|(c, r)| (c.id, c.expected, r)),
        )
        .chain(
            session_cases
                .iter()
                .zip(session_runs.chunks(RUNS))
                .map(|(c, r)| (c.id, c.expected, r)),
        )
    {
        for index in failures(found, expected) {
            let run = found[index];
            eprintln!(
                "{id} run {}: {} bytes left behind, result {} (expected {expected}), line length {:?}, checksum {:016x}",
                index + 1,
                run.left,
                run.result,
                run.length,
                run.checksum
            );
            failed += 1;
        }
        for run in found {
            if run.peak > peak.0 {
                peak = (run.peak, id);
            }
        }
    }
    let total = runs.len()
        + nf_runs.len()
        + num_cmd_runs.len()
        + num_runs.len()
        + val_runs.len()
        + session_runs.len();
    println!(
        "allocation: {} cases of vectors/r02.tsv, 1 with an operand table, {} number-field cases, {} numerical command cases, {} numerical result cases, {} value-model cases, and {} session cases, {RUNS} runs each, {total} runs, {allocated} blocks",
        runs.len() / RUNS - 1,
        nf_cases.len(),
        num_cmd_cases.len(),
        num_cases.len(),
        val_cases.len(),
        session_cases.len()
    );
    println!(
        "allocation: the largest peak {} bytes above the baseline of {baseline} bytes, in {}",
        peak.0, peak.1
    );
    if failed == 0 {
        println!(
            "allocation: every run left 0 bytes behind, ended with the result of its case and wrote the same line as the first run of its case"
        );
    } else {
        eprintln!("allocation: {failed} of {total} runs failed");
    }
    for line in encoding_summary {
        println!("allocation: {line}");
    }
    ExitCode::from(status(failed + encoding_failures))
}

// ---------------------------------------------------------------------------
// The resource profile

/// The deep inputs of the profile, each a nesting of some levels.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Shape {
    /// `eval` of `((…(1)…))`.
    Parentheses,
    /// `eval` of `1+(1+(…(1)…))`.
    RightSums,
    /// `diff` in `x` of `x+(x+(…(x)…))`.
    RightSumsOfX,
}

impl Shape {
    const ALL: [Self; 3] = [Self::Parentheses, Self::RightSums, Self::RightSumsOfX];

    fn name(self) -> &'static str {
        match self {
            Self::Parentheses => "parentheses",
            Self::RightSums => "right-sums",
            Self::RightSumsOfX => "right-sums-of-x",
        }
    }

    fn from_name(name: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|shape| shape.name() == name)
    }

    /// The request of `levels` levels of this shape.
    fn request(self, levels: u64) -> Request {
        let levels = usize::try_from(levels).unwrap_or(usize::MAX);
        let (operation, open, leaf) = match self {
            Self::Parentheses => ("eval", "(", "1"),
            Self::RightSums => ("eval", "1+(", "1"),
            Self::RightSumsOfX => ("diff", "x+(", "x"),
        };
        let mut input = open.repeat(levels);
        input.push_str(leaf);
        input.push_str(&")".repeat(levels));
        Request::new(operation, "x", &input)
    }

    /// The levels of the deepest input of this shape that `max_depth`
    /// accepts.
    fn levels(self, max_depth: u64) -> u64 {
        match self {
            Self::Parentheses => max_depth.saturating_sub(1),
            Self::RightSums | Self::RightSumsOfX => max_depth.saturating_sub(1) / 2,
        }
    }
}

/// Limits wide enough for the deep inputs: `max_depth` as given, and every
/// other field far beyond what the inputs of the profile need.
fn deep_limits(max_depth: u64) -> Limits {
    Limits::new()
        .with_max_depth(max_depth)
        .with_max_work(1 << 40)
        .with_max_input_bytes(1 << 30)
        .with_max_output_bytes(1 << 30)
        .with_max_nodes(1 << 30)
        .with_max_storage_bytes(1 << 40)
}

/// What a child process runs: one case of the vectors, a deep input of some
/// levels under a `max_depth`, or nothing at all, which measures the stack
/// that a thread needs by itself.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Probe {
    Case(usize),
    Deep(Shape, u64, u64),
    Empty,
}

impl Probe {
    /// The arguments of the child process after `probe` and the number of
    /// padding frames.
    fn arguments(&self) -> Vec<String> {
        match self {
            Self::Case(index) => vec!["case".to_owned(), index.to_string()],
            Self::Deep(shape, levels, max_depth) => vec![
                "deep".to_owned(),
                shape.name().to_owned(),
                levels.to_string(),
                max_depth.to_string(),
            ],
            Self::Empty => vec!["empty".to_owned()],
        }
    }

    fn parse(arguments: &[String]) -> Result<Self, String> {
        let number = |text: &str| {
            text.parse::<u64>()
                .map_err(|_| format!("not a number: {text}"))
        };
        match arguments {
            [kind, index] if kind == "case" => {
                let index = number(index)?;
                usize::try_from(index)
                    .map(Self::Case)
                    .map_err(|_| format!("not an index: {index}"))
            }
            [kind, shape, levels, max_depth] if kind == "deep" => {
                let Some(shape) = Shape::from_name(shape) else {
                    return Err(format!("unknown shape: {shape}"));
                };
                Ok(Self::Deep(shape, number(levels)?, number(max_depth)?))
            }
            [kind] if kind == "empty" => Ok(Self::Empty),
            _ => Err(format!("unknown probe: {arguments:?}")),
        }
    }
}

/// The bytes of the buffer of one padding frame.
const PADDING_BYTES: usize = 256;

/// The addresses of the buffers of the first and the last padding frame,
/// 0 before they are filled.
#[derive(Clone, Copy, Debug, Default)]
struct Ends {
    first: usize,
    last: usize,
}

impl Ends {
    /// The mean stack that one of `frames` padding frames below the first
    /// takes: the distance between the first and the last buffer divided by
    /// `frames`, rounded down; 0 for no frames.
    fn stride(self, frames: u64) -> u64 {
        let span = u64::try_from(self.first.abs_diff(self.last)).unwrap_or(u64::MAX);
        span.checked_div(frames).unwrap_or(0)
    }
}

/// Fills `frames + 1` frames of the stack, each holding a buffer of
/// `PADDING_BYTES` bytes, then runs `job` below them and returns what it
/// returns; `ends` receives the addresses of the first and the last buffer.
#[inline(never)]
fn pad<T>(frames: u64, ends: &mut Ends, job: &mut dyn FnMut() -> T) -> T {
    let buffer = std::hint::black_box([0u8; PADDING_BYTES]);
    let here = std::ptr::from_ref(&buffer).addr();
    if ends.first == 0 {
        ends.first = here;
    }
    ends.last = here;
    let result = if frames == 0 {
        job()
    } else {
        pad(frames - 1, ends, job)
    };
    std::hint::black_box(&buffer);
    result
}

/// The child process: on a thread with a stack of `PROBE_STACK` bytes,
/// fills `frames` padding frames and runs `probe` below them, then prints
/// the result kind, the heap peak and the line length of the run and the
/// mean stride of a padding frame. When the padding and the run do not fit the
/// stack, the stack overflows and the process ends with a signal.
fn child(frames: u64, probe: &Probe) -> ExitCode {
    let job = match probe {
        Probe::Case(index) => match cases(VECTORS) {
            Ok(mut cases) if *index < cases.len() => {
                let case = cases.swap_remove(*index);
                Some((case.request, case.limits))
            }
            Ok(_) => {
                eprintln!("allocation: no case {index}");
                return ExitCode::from(2);
            }
            Err(message) => {
                eprintln!("allocation: vectors/r02.tsv: {message}");
                return ExitCode::from(2);
            }
        },
        Probe::Deep(shape, levels, max_depth) => {
            Some((shape.request(*levels), deep_limits(*max_depth)))
        }
        Probe::Empty => None,
    };
    let thread = std::thread::Builder::new()
        .stack_size(PROBE_STACK)
        .spawn(move || {
            let mut ends = Ends::default();
            let mut work = || match &job {
                Some((request, limits)) => {
                    let baseline = LIVE.load(Ordering::SeqCst);
                    let found = run(request, *limits, baseline);
                    (found.result, found.peak, found.length)
                }
                None => ("none", 0, None),
            };
            let found = pad(frames, &mut ends, &mut work);
            (found, ends.stride(frames))
        });
    let Ok(thread) = thread else {
        eprintln!("allocation: the thread could not be created");
        return ExitCode::from(2);
    };
    match thread.join() {
        Ok(((result, peak, length), stride)) => {
            let length = length.map_or_else(|| "-".to_owned(), |length| length.to_string());
            println!("{result} {peak} {length} {stride}");
            ExitCode::SUCCESS
        }
        Err(_) => ExitCode::from(2),
    }
}

/// What a child process reported: the result kind, the heap peak, the
/// length of the line, `-` for none, and the stride of a padding frame.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Report {
    result: String,
    peak: u64,
    line: String,
    stride: u64,
}

/// Runs `probe` in a child process below `frames` padding frames: the
/// report of the child when it exits normally, `None` when it ends with a
/// signal or another status, as a stack overflow does, and an error when it
/// cannot run or takes longer than `PROBE_TIMEOUT`.
fn fits(frames: u64, probe: &Probe) -> Result<Option<Report>, String> {
    let program = std::env::current_exe().map_err(|error| error.to_string())?;
    let mut child = Command::new(program)
        .arg("probe")
        .arg(frames.to_string())
        .args(probe.arguments())
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .map_err(|error| error.to_string())?;
    let started = Instant::now();
    let status = loop {
        if let Some(status) = child.try_wait().map_err(|error| error.to_string())? {
            break status;
        }
        if started.elapsed() > PROBE_TIMEOUT {
            // The child is killed and collected; a failure of either leaves
            // nothing that the profile could use.
            let _ = child.kill();
            let _ = child.wait();
            return Err(format!("{probe:?} below {frames} frames timed out"));
        }
        std::thread::sleep(Duration::from_millis(2));
    };
    if !status.success() {
        return Ok(None);
    }
    let mut output = String::new();
    if let Some(mut stdout) = child.stdout.take() {
        stdout
            .read_to_string(&mut output)
            .map_err(|error| error.to_string())?;
    }
    report(&output).map(Some)
}

/// Reads the report line of a child process.
fn report(output: &str) -> Result<Report, String> {
    let fields: Vec<&str> = output.split_whitespace().collect();
    let [result, peak, line, stride] = fields.as_slice() else {
        return Err(format!("malformed report: {output:?}"));
    };
    let (Ok(peak), Ok(stride)) = (peak.parse(), stride.parse()) else {
        return Err(format!("malformed report: {output:?}"));
    };
    Ok(Report {
        result: (*result).to_owned(),
        peak,
        line: (*line).to_owned(),
        stride,
    })
}

/// The largest `k` from 0 to `cap` for which `fits` gives a value, found by
/// bisection on the assumption that `fits` gives a value for every number
/// below one for which it gives one; `None` when it gives none for 0.
/// Returns `k` with the value that `fits` gave for it.
fn largest<T>(
    cap: u64,
    mut fits: impl FnMut(u64) -> Result<Option<T>, String>,
) -> Result<Option<(u64, T)>, String> {
    let Some(mut found) = fits(0)? else {
        return Ok(None);
    };
    if let Some(at_cap) = fits(cap)? {
        return Ok(Some((cap, at_cap)));
    }
    let (mut low, mut high) = (0, cap);
    while high - low > 1 {
        let middle = low + (high - low) / 2;
        match fits(middle)? {
            Some(at_middle) => {
                low = middle;
                found = at_middle;
            }
            None => high = middle,
        }
    }
    Ok(Some((low, found)))
}

/// The most padding frames under which `probe` completes in each of
/// `CONFIRMATIONS` runs, with the report of the search. The search by
/// bisection gives a number of frames under which one run completed; the
/// number is lowered until every one of `CONFIRMATIONS` runs completes,
/// since the stack that one run uses can exceed that of another by a frame
/// or two, as the system allocator takes a longer path now and then.
fn headroom(probe: &Probe) -> Result<(u64, Report), String> {
    let (mut frames, report) = match largest(PADDING_CAP, |frames| fits(frames, probe))? {
        Some((frames, _)) if frames == PADDING_CAP => {
            return Err(format!(
                "{probe:?} completes below {PADDING_CAP} frames, so the stack never overflowed"
            ));
        }
        Some(found) => found,
        None => {
            return Err(format!(
                "{probe:?} does not complete on {PROBE_STACK} bytes"
            ));
        }
    };
    let mut confirmed = 0;
    while confirmed < CONFIRMATIONS {
        if fits(frames, probe)?.is_some() {
            confirmed += 1;
        } else if frames == 0 {
            return Err(format!("{probe:?} does not complete reliably"));
        } else {
            frames -= 1;
            confirmed = 0;
        }
    }
    Ok((frames, report))
}

/// The stack that `probe` uses beyond a thread that runs nothing, in bytes:
/// the padding frames that it displaces, times the stride of a frame.
fn stack_use(probe: &Probe, empty: u64, stride: u64) -> Result<(u64, Report), String> {
    let (frames, report) = headroom(probe)?;
    Ok((empty.saturating_sub(frames).saturating_mul(stride), report))
}

/// The profile: the heap peak, the blocks and the stack of every case of the
/// vector file, then the heap peak and the stack of the deep inputs at each
/// value of `DEPTHS`, printed as the Markdown tables of the resource profile.
fn profile() -> Result<(), String> {
    let cases = cases(VECTORS)?;
    let (empty, report) = headroom(&Probe::Empty)?;
    let stride = report.stride;
    if stride == 0 {
        return Err("the stride of a padding frame was not measured".to_owned());
    }
    println!(
        "A thread of {PROBE_STACK} bytes that runs nothing holds {empty} padding frames of {stride} bytes."
    );
    println!();
    println!("| Case | Result | Heap peak (bytes) | Blocks | Stack (bytes) |");
    println!("| --- | --- | ---: | ---: | ---: |");
    for (index, case) in cases.iter().enumerate() {
        let baseline = LIVE.load(Ordering::SeqCst);
        let blocks = BLOCKS.load(Ordering::SeqCst);
        let found = run(&case.request, case.limits, baseline);
        let blocks = BLOCKS.load(Ordering::SeqCst) - blocks;
        let (stack, child) = stack_use(&Probe::Case(index), empty, stride)?;
        if child.result != case.result || found.result != case.result {
            return Err(format!(
                "{}: ended with {} and {}, expected {}",
                case.id, found.result, child.result, case.result
            ));
        }
        println!(
            "| `{}` | {} | {} | {blocks} | {stack} |",
            case.id, case.result, found.peak
        );
    }
    println!();
    println!("| Input | `max_depth` | Levels | Result | Heap peak (bytes) | Stack (bytes) |");
    println!("| --- | ---: | ---: | --- | ---: | ---: |");
    for shape in Shape::ALL {
        for max_depth in DEPTHS {
            let levels = shape.levels(max_depth);
            let (stack, child) = stack_use(&Probe::Deep(shape, levels, max_depth), empty, stride)?;
            println!(
                "| {} | {max_depth} | {levels} | {} | {} | {stack} |",
                shape.name(),
                child.result,
                child.peak
            );
        }
    }
    Ok(())
}

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    match arguments.as_slice() {
        [] => check(),
        [mode] if mode == "profile" => match profile() {
            Ok(()) => ExitCode::SUCCESS,
            Err(message) => {
                eprintln!("allocation: profile: {message}");
                ExitCode::from(1)
            }
        },
        [mode, frames, rest @ ..] if mode == "probe" => {
            match (frames.parse::<u64>(), Probe::parse(rest)) {
                (Ok(frames), Ok(probe)) => child(frames, &probe),
                (_, Err(message)) => {
                    eprintln!("allocation: {message}");
                    ExitCode::from(2)
                }
                (Err(_), _) => {
                    eprintln!("allocation: not a number of frames: {frames}");
                    ExitCode::from(2)
                }
            }
        }
        _ => {
            eprintln!("usage: kalyx-allocation-check [profile]");
            ExitCode::from(2)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{
        CASES, Ends, PADDING_BYTES, Probe, RUNS, Run, Shape, VECTORS, case_limits, cases, checksum,
        deep_limits, failures, largest, pad, report, run, shortfall, status, table_case,
    };
    use kalyx::command::serialize;
    use kalyx::context::CancelFlag;
    use kalyx::{Context, Limits, Request, execute};

    // The check runs every case 100 times, and exits with 1 when a run
    // fails, so that the step that runs it fails.
    #[test]
    fn the_check_runs_100_times_and_fails_on_a_failed_run() {
        assert_eq!(RUNS, 100);
        assert_eq!(status(0), 0);
        assert_eq!(status(1), 1);
        assert_eq!(status(RUNS), 1);
    }

    // The check fails unless it ran every one of the 58 cases and the case
    // with an operand table 100 times: the runs of 58 cases, one run short
    // or one run over are a shortfall.
    #[test]
    fn the_check_fails_unless_every_case_ran_100_times() {
        assert_eq!(CASES, 58);
        assert_eq!(shortfall(5_900), 0);
        assert_eq!(shortfall(58 * 100), 100);
        assert_eq!(shortfall(5_899), 1);
        assert_eq!(shortfall(5_901), 1);
        assert_eq!(shortfall(0), 5_900);
    }

    // The case with an operand table is `eval` of `1` with an entry of the
    // role `scope`, which `eval` does not read: a run ends with
    // `Unsupported`, with the cause frame of the entry, and publishes the
    // `error-at` line whose location is the index 1 of the entry.
    #[test]
    fn the_check_runs_a_request_with_an_operand_table() {
        let case = table_case();
        assert_eq!(
            case.request,
            Request::new("eval", "x", "1").with_operand("scope", "x: real")
        );
        assert_eq!((case.result, case.limits), ("Unsupported", Limits::new()));
        let found = run(&case.request, case.limits, 0);
        assert_eq!(found.result, "Unsupported");
        let c = &mut Context::new(Limits::new(), CancelFlag::new());
        let outcome = execute(&case.request, c);
        let error = outcome.result().as_ref().unwrap_err();
        let frames: Vec<(&str, u64)> = error
            .frames()
            .iter()
            .map(|frame| (frame.name(), frame.operand_index()))
            .collect();
        assert_eq!(frames, [("eval", 1)]);
        let line = serialize(&outcome, c).unwrap();
        assert!(line.starts_with(b"error-at\t0\t0\t0\tUnsupported\t-\t"));
        assert!(line.ends_with(b"\t1\n"));
        assert_eq!(
            (found.length, found.checksum),
            (Some(line.len()), checksum(&line))
        );
    }

    // The embedded vector file has its 58 cases, each with the limits of
    // its column: the four `ResourceLimit` cases set the field that they
    // exceed, two of them to its default, and the others keep the defaults.
    #[test]
    fn the_check_reads_the_58_cases_with_their_limits() {
        let cases = cases(VECTORS).unwrap();
        assert_eq!(cases.len(), CASES);
        let limited: Vec<(&str, &str, Limits)> = cases
            .iter()
            .filter(|case| case.result == "ResourceLimit" || case.limits != Limits::new())
            .map(|case| (case.id, case.result, case.limits))
            .collect();
        assert_eq!(
            limited,
            [
                (
                    "degree_limit_1",
                    "ResourceLimit",
                    Limits::new().with_max_exponent(256)
                ),
                (
                    "bit_limit_1",
                    "ResourceLimit",
                    Limits::new().with_max_integer_bits(4096)
                ),
                (
                    "depth_limit_1",
                    "ResourceLimit",
                    Limits::new().with_max_depth(128)
                ),
                (
                    "right_depth_limit_1",
                    "ResourceLimit",
                    Limits::new().with_max_depth(32)
                ),
            ]
        );
        assert_eq!(
            case_limits("max_work=7;max_frames=2").unwrap(),
            Limits::new().with_max_work(7).with_max_frames(2)
        );
    }

    // A file without its header row, a line without seven columns and an
    // unknown limit field are rejected.
    #[test]
    fn the_reader_rejects_what_it_cannot_use() {
        assert!(cases("a\teval\tx\t1\tok\t1\t-\n").is_err());
        let header = "id\toperation\tvariable\tinput\tresult\tanswer\tlimits\n";
        assert!(cases(&format!("{header}a\teval\tx\t1\tok\t1\n")).is_err());
        assert!(cases(&format!("{header}a\teval\tx\t1\tok\t1\tmax_degree=3\n")).is_err());
        assert!(case_limits("max_work").is_err());
        assert!(case_limits("max_work=-1").is_err());
    }

    // A run publishes the line of a value under its own context, and the
    // line of an error that does not fit its own context by the fallback
    // step: `eval` of `0*(1/0)` under `max_work = 24` has no line under its
    // own context and still publishes one.
    #[test]
    fn a_run_publishes_the_fallback_line_of_an_error() {
        let found = run(&Request::new("eval", "x", "1"), Limits::new(), 0);
        assert_eq!((found.result, found.length), ("ok", Some(14)));
        let request = Request::new("eval", "x", "0*(1/0)");
        let found = run(&request, Limits::new().with_max_work(24), 0);
        assert_eq!(found.result, "DivisionByZero");
        assert!(found.length.is_some());
    }

    /// A run that passes: nothing left behind, a value and a line.
    fn passing() -> Run {
        Run {
            left: 0,
            result: "ok",
            length: Some(12),
            checksum: checksum(b"value\t1\t2\t3\n"),
            peak: 100,
        }
    }

    // Runs that each leave nothing behind, end with the result of their case
    // and write the same line pass, whatever their peaks.
    #[test]
    fn equal_runs_without_leftovers_pass() {
        assert!(failures(&[passing(); 100], "ok").is_empty());
        assert!(failures(&[], "ok").is_empty());
        let mut runs = [passing(); 3];
        runs[1].peak = 7;
        assert!(failures(&runs, "ok").is_empty());
    }

    // A run that leaves bytes behind fails, also when every run leaves the
    // same amount, as a block that the first run keeps would; so does a run
    // that takes back more than it handed out.
    #[test]
    fn a_run_that_leaves_bytes_behind_fails() {
        let mut runs = [passing(); 4];
        runs[2].left = 19;
        assert_eq!(failures(&runs, "ok"), [2]);
        let leaking = Run {
            left: 19,
            ..passing()
        };
        assert_eq!(failures(&[leaking; 3], "ok"), [0, 1, 2]);
        runs[2].left = -8;
        assert_eq!(failures(&runs, "ok"), [2]);
    }

    // A run with another result kind than its case fails, and so does a run
    // without a line.
    #[test]
    fn a_run_with_another_result_or_without_a_line_fails() {
        let mut runs = [passing(); 3];
        runs[1].result = "ResourceLimit";
        assert_eq!(failures(&runs, "ok"), [1]);
        assert_eq!(failures(&[passing(); 2], "DivisionByZero"), [0, 1]);
        let mut runs = [passing(); 3];
        runs[2].length = None;
        assert_eq!(failures(&runs, "ok"), [2]);
        let unwritten = Run {
            length: None,
            ..passing()
        };
        assert_eq!(failures(&[unwritten; 2], "ok"), [0, 1]);
    }

    // A run whose line differs from the line of the first run fails, by its
    // length or by its checksum.
    #[test]
    fn a_run_with_another_line_fails() {
        let mut runs = [passing(); 3];
        runs[1].length = Some(13);
        runs[2].checksum = checksum(b"value\t1\t2\t4\n");
        assert_eq!(failures(&runs, "ok"), [1, 2]);
    }

    // The search finds the largest number for which the closure gives a
    // value, at 0, inside and at the cap, gives up when 0 gives none and
    // passes an error on.
    #[test]
    fn the_search_finds_the_largest_fitting_number() {
        for threshold in [0, 1, 100, 4_095, 8_191, 8_192] {
            let mut tried = 0;
            let found = largest(8_192, |frames| {
                tried += 1;
                Ok((frames <= threshold).then_some(frames))
            })
            .unwrap();
            assert_eq!(found, Some((threshold, threshold)), "{threshold}");
            assert!(tried <= 16, "{tried}");
        }
        let never = largest(8_192, |_| Ok(None::<()>)).unwrap();
        assert!(never.is_none());
        let error = largest(8_192, |_| Err::<Option<()>, _>("x".into()));
        assert!(error.is_err());
    }

    // Padding runs the job below its frames and measures the mean stride
    // of a frame, which holds at least the buffer of the frame.
    #[test]
    fn padding_runs_the_job_and_measures_the_stride_of_a_frame() {
        let mut ends = Ends::default();
        let mut calls = 0;
        let found = pad(50, &mut ends, &mut || {
            calls += 1;
            7
        });
        assert_eq!((found, calls), (7, 1));
        let stride = ends.stride(50);
        assert!(stride >= PADDING_BYTES as u64, "{stride}");
        assert!(stride < 4 * PADDING_BYTES as u64, "{stride}");
        assert_eq!(Ends::default().stride(0), 0);
    }

    // The arguments of a probe read back as the same probe, and the report
    // of a child reads back as its fields.
    #[test]
    fn probes_and_reports_read_back() {
        for probe in [
            Probe::Case(57),
            Probe::Deep(Shape::RightSumsOfX, 32_767, 65_536),
            Probe::Empty,
        ] {
            assert_eq!(Probe::parse(&probe.arguments()).unwrap(), probe);
        }
        let zigzag = ["deep", "zigzag", "1", "2"].map(String::from);
        assert!(Probe::parse(&zigzag).is_err());
        let found = report("ok 1234 17 288\n").unwrap();
        assert_eq!(
            (found.result.as_str(), found.peak, found.line.as_str()),
            ("ok", 1234, "17")
        );
        assert_eq!(found.stride, 288);
        assert!(report("ok\n").is_err());
    }

    // The deep inputs have the levels that their `max_depth` accepts, and
    // one level more is rejected by depth.
    #[test]
    fn the_deep_inputs_reach_their_depth_limit() {
        for shape in Shape::ALL {
            for max_depth in [16, 128] {
                let levels = shape.levels(max_depth);
                let accepted = run(&shape.request(levels), deep_limits(max_depth), 0);
                assert_eq!(accepted.result, "ok", "{shape:?} {max_depth}");
                let deeper = run(&shape.request(levels + 1), deep_limits(max_depth), 0);
                assert_eq!(deeper.result, "ResourceLimit", "{shape:?} {max_depth}");
            }
        }
    }

    // Verifies the five number-field cases produce their expected results and
    // deterministic lines (zero-leak accounting runs in the single-threaded
    // `kalyx-allocation-check` binary).
    #[test]
    fn checks_allocation_number_field_requests_zero_leaked_bytes() {
        for case in super::number_field_cases() {
            let first = run(&case.request, case.limits, 0);
            assert_eq!(first.result, case.result, "{}", case.id);
            assert!(first.length.is_some(), "{}", case.id);
            let second = run(&case.request, case.limits, 0);
            assert_eq!(second.result, case.result, "{}", case.id);
            assert_eq!(
                (second.length, second.checksum),
                (first.length, first.checksum),
                "{} non-deterministic line",
                case.id
            );
        }
    }

    // Verifies the four numerical command cases cover all four numeric value
    // kinds (`Precision`, `RealBall`, `ComplexBall`, `RoundedReal`) and produce
    // deterministic serialized lines (zero-leak accounting runs in the
    // single-threaded `kalyx-allocation-check` binary).
    #[test]
    fn checks_allocation_numerical_command_cases_are_deterministic() {
        use kalyx::command::Answer;
        use kalyx::context::CancelFlag;
        use kalyx::{Context, ErrorKind, FaultKind, Settled, execute};

        let cases = super::numerical_command_cases();
        assert_eq!(cases.len(), 8);
        let expected_kinds = [
            "precision",
            "real-ball",
            "complex-ball",
            "rounded-real",
            "real-ball",
            "complex-ball",
            "state",
            "outside-domain",
        ];
        for (case, expected_kind) in cases.iter().zip(expected_kinds) {
            let mut ctx = Context::new(case.limits, CancelFlag::new());
            let outcome = execute(&case.request, &mut ctx);
            match (expected_kind, outcome.result()) {
                ("precision", Ok(Settled::Value(Answer::Precision(_))))
                | ("real-ball", Ok(Settled::Value(Answer::RealBall(_))))
                | ("complex-ball", Ok(Settled::Value(Answer::ComplexBall(_))))
                | ("rounded-real", Ok(Settled::Value(Answer::RoundedReal(_))))
                | ("state", Ok(Settled::State(_))) => {}
                ("outside-domain", Err(err))
                    if err.kind() == ErrorKind::Fault(FaultKind::OutsideDomain) => {}
                other => panic!("{} returned unexpected outcome: {other:?}", case.id),
            }
            let first = run(&case.request, case.limits, 0);
            assert_eq!(first.result, case.result, "{}", case.id);
            assert!(first.length.is_some(), "{}", case.id);
            let second = run(&case.request, case.limits, 0);
            assert_eq!(second.result, case.result, "{}", case.id);
            assert_eq!(
                (second.length, second.checksum),
                (first.length, first.checksum),
                "{} non-deterministic line",
                case.id
            );
        }
    }

    // Verifies the numerical result-type and evaluation-framework cases
    // produce their expected statuses and deterministic summaries (zero-leak
    // accounting runs in the single-threaded `kalyx-allocation-check` binary).
    #[test]
    fn checks_allocation_numeric_result_cases_are_deterministic() {
        for case in super::numeric_cases() {
            let first = super::run_numeric(&case, 0);
            assert_eq!(first.result, case.expected, "{}", case.id);
            assert!(first.length.is_some(), "{}", case.id);
            let second = super::run_numeric(&case, 0);
            assert_eq!(second.result, case.expected, "{}", case.id);
            assert_eq!(
                (second.length, second.checksum),
                (first.length, first.checksum),
                "{} non-deterministic summary",
                case.id
            );
        }
    }

    // Verifies the value-model cases (`Value`, `Binary64Value`, `RandomStream`,
    // `ErasedPolynomial`, `Truth`, the five collection kinds, iterators,
    // collection and iterator commands, `Assumptions`) produce deterministic
    // summaries (zero-leak accounting runs in the single-threaded
    // `kalyx-allocation-check` binary).
    #[test]
    fn checks_allocation_value_model_cases_are_deterministic() {
        for case in super::value_model_cases() {
            let first = super::run_numeric(&case, 0);
            assert_eq!(first.result, case.expected, "{}", case.id);
            assert!(first.length.is_some(), "{}", case.id);
            let second = super::run_numeric(&case, 0);
            assert_eq!(second.result, case.expected, "{}", case.id);
            assert_eq!(
                (second.length, second.checksum),
                (first.length, first.checksum),
                "{} non-deterministic summary",
                case.id
            );
        }
    }

    // Verifies the session cases end as each of their requests must and publish
    // the same lines in every run (zero-leak accounting runs in the
    // single-threaded `kalyx-allocation-check` binary).
    #[test]
    fn checks_allocation_session_cases_are_deterministic() {
        for case in super::session_cases() {
            let first = super::run_numeric(&case, 0);
            assert_eq!(first.result, case.expected, "{}", case.id);
            assert!(first.length.is_some(), "{}", case.id);
            let second = super::run_numeric(&case, 0);
            assert_eq!(second.result, case.expected, "{}", case.id);
            assert_eq!(
                (second.length, second.checksum),
                (first.length, first.checksum),
                "{} non-deterministic lines",
                case.id
            );
        }
    }
}
