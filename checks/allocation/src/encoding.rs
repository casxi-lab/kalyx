//! The part of the allocation check for the encoding of values.
//!
//! - **Mutations.** 2,000 mutations of the seeds of `tests/support/` are each
//!   decoded under the default and under the tight limits. The live bytes that
//!   decoding adds never exceed [`bound`], decoding gives a value whose encoding
//!   is the input again or an error of the contract, and nothing is left behind.
//! - **Values.** A value of every kind is encoded, decoded and encoded again;
//!   encoded with one byte of output too few; cancelled in the middle and at
//!   the end of either direction; and hashed into a cache key, cancelled at the
//!   same two places and then whole, 100 times each. Nothing is left behind.
//! - **Declared counts.** Inputs of a few bytes that declare a count, a list of
//!   $2^{64} - 1$ elements among them, and have nothing behind it are refused
//!   within [`REFUSED_BYTES`]: no room is made for elements that are not read.
//!
//! The module prints failures only and returns the lines of its summary, since the
//! first print keeps a buffer for the rest of the process.
//!
//! The bound follows from the sizes of the types of the library and the growth
//! of its buffers. It is a bound of this check and no promise to a caller: the
//! limits of a request bound its logical costs, not the bytes that it allocates.

use std::sync::atomic::Ordering;

use kalyx::context::{CancelFlag, CancelProbe, Storage};
use kalyx::encoding::{
    CacheKey, CacheKeyInput, EnvironmentAnchor, compute_cache_key, decode_value, encode_value,
};
use kalyx::value::{VALUE_KINDS, Value};
use kalyx::{Context, Error, ErrorKind, Limits, Request};

use crate::encoding_mutations::{
    Plan, SEEDS, Seed, Spelling, Verdict, judged, mutated, seeds, tight_limits,
};
use crate::{CancelAfter, LIVE, PEAK, RUNS, Run, Still, failures, measure};

/// The mutations.
const MUTATIONS: u64 = 2_000;

/// The seed of the generated mutations.
const RUN: u64 = 0x5EED_0000_0014_0200;

/// The most live bytes that refusing an input that only declares a count may add.
const REFUSED_BYTES: u64 = 16_384;

/// The seeds that declare a count without its elements: one beyond every limit,
/// and the sources of a product, as many as the default `max_nodes` admits.
const COUNT_SEEDS: [&str; 2] = ["list-count-2-to-the-64-less-1", "sources-within-the-nodes"];

/// Containers, an iterator, a function and a program that declare 8,000 entries,
/// which the default limits admit, without any.
const COUNTS: [(&str, &str); 7] = [
    ("list", "01 t45 n5F1FFF"),
    ("tuple", "01 t46 n5F1FFF"),
    ("record", "01 t47 n5F1FFF"),
    ("map", "01 t48 n5F1FFF"),
    ("iterator", "01 t49 n5F1FFF"),
    (
        "user-function",
        "01 t4A n01FF 66 c00 nFF t00 n01FF n01FF n5F1FFF",
    ),
    ("program", "01 t4B n5F1FFF"),
];

/// The most live bytes that decoding `length` bytes under `limits` may add.
fn bound(length: usize, limits: &Limits) -> u64 {
    65_536
        + 8 * length as u64
        + 1_024 * limits.max_nodes
        + 8 * limits.max_storage_bytes
        + 16 * limits.max_work
}

// ---------------------------------------------------------------------------
// The mutations

/// What decoding one input under some limits took and left.
#[derive(Clone, Copy, Debug)]
struct Decoding {
    /// The largest number of live bytes above those before it.
    peak: u64,
    /// The most that `peak` may be.
    bound: u64,
    /// The live bytes after it, less those before it.
    left: i128,
    /// Whether the result is one that the contract and the check allow and the
    /// context retains nothing.
    is_sound: bool,
}

impl Decoding {
    const fn is_failed(&self) -> bool {
        self.peak > self.bound || self.left != 0 || !self.is_sound
    }

    /// The peak in thousandths of the bound.
    const fn share(&self) -> u64 {
        self.peak * 1_000 / self.bound
    }
}

/// Decodes `input` under `limits`, with a result that `accepts` holds for. The peak
/// is read before the result is judged, since encoding a value again has another
/// bound.
fn decoding(
    input: &[u8],
    limits: Limits,
    bound: u64,
    accepts: impl Fn(Verdict) -> bool,
) -> Decoding {
    let before = LIVE.load(Ordering::SeqCst);
    PEAK.store(before, Ordering::SeqCst);
    let mut context = Context::new(limits, CancelFlag::new());
    let result = decode_value(input, &mut context);
    let peak = PEAK.load(Ordering::SeqCst).saturating_sub(before);
    let is_sound =
        context.retained() == Storage::default() && judged(input, &result).is_ok_and(accepts);
    drop(result);
    drop(context);
    Decoding {
        peak,
        bound,
        left: i128::from(LIVE.load(Ordering::SeqCst)) - i128::from(before),
        is_sound,
    }
}

/// The number of failed ones among `decodings`, and of those that are missing or
/// beyond `expected`.
fn failed(decodings: &[Decoding], expected: usize) -> usize {
    let failed = decodings.iter().filter(|d| d.is_failed()).count();
    failed + decodings.len().abs_diff(expected)
}

/// Reports a failed decoding of `input` with its bytes.
fn report(name: &str, input: &[u8], limits: Limits, decoding: &Decoding) {
    let mut context = Context::new(limits, CancelFlag::new());
    let verdict = judged(input, &decode_value(input, &mut context));
    eprintln!("allocation: {name}: {decoding:?}, {verdict:?}, input {input:02X?}");
}

/// Decodes the mutations under both limits and adds a summary to `lines`; returns
/// the number of failures.
fn check_mutations(seeds: &[Seed], lines: &mut Vec<String>) -> usize {
    let mut decodings = Vec::new();
    let mut used = [false; SEEDS];
    // For the default and the tight limits, the decoding with the largest share
    // of its bound, and its index.
    let mut largest: [Option<(Decoding, u64)>; 2] = [None, None];
    for index in 0..MUTATIONS {
        let plan = Plan::new(index);
        let input = mutated(seeds, RUN, index);
        used[plan.seed] = true;
        for (limits, largest) in [Limits::new(), tight_limits()]
            .into_iter()
            .zip(&mut largest)
        {
            // Only the entries with a digest or a class of storage verify a value.
            let found = decoding(&input, limits, bound(input.len(), &limits), |verdict| {
                verdict != Verdict::VerificationFailure
            });
            if found.is_failed() {
                let name = format!("mutation {index} of {}", seeds[plan.seed].name);
                report(&name, &input, limits, &found);
            }
            if largest.is_none_or(|(most, _)| found.share() > most.share()) {
                *largest = Some((found, index));
            }
            decodings.push(found);
        }
    }
    let unused = seeds.iter().zip(used).filter(|(_, is_used)| !is_used);
    let unused: Vec<&str> = unused.map(|(seed, _)| seed.name).collect();
    if !unused.is_empty() {
        eprintln!("allocation: no mutation of the seeds {unused:?}");
    }
    let kinds = seeds
        .iter()
        .zip(used)
        .filter(|(seed, is_used)| *is_used && seed.group == "G01");
    lines.push(format!(
        "{MUTATIONS} mutations of encoded values of {} kinds, each decoded under 2 sets of limits",
        kinds.count()
    ));
    for (name, largest) in ["default", "tight"].into_iter().zip(largest) {
        if let Some((most, index)) = largest {
            lines.push(format!(
                "under the {name} limits the largest peak of a mutation is {} of {} bytes, {} thousandths, in mutation {index}",
                most.peak,
                most.bound,
                most.share()
            ));
        }
    }
    failed(&decodings, 2 * MUTATIONS as usize) + unused.len()
}

/// Decodes the inputs that only declare a count, under both limits, and adds a
/// summary to `lines`; returns the number of failures.
fn check_declared_counts(seeds: &[Seed], lines: &mut Vec<String>) -> usize {
    let mut decodings = Vec::new();
    let named = seeds.iter().filter(|seed| COUNT_SEEDS.contains(&seed.name));
    let named = named.map(|seed| (seed.name, seed.fields));
    for (name, fields) in named.chain(COUNTS) {
        let input = Spelling::read(fields).bytes;
        // The default limits admit every count but that of the first seed, so that
        // the missing entries and not the count end the decoding.
        let ending = if name == COUNT_SEEDS[0] {
            Verdict::ResourceLimit
        } else {
            Verdict::InvalidEncoding
        };
        for (limits, expected) in [
            (Limits::new(), ending),
            (tight_limits(), Verdict::ResourceLimit),
        ] {
            let found = decoding(&input, limits, REFUSED_BYTES, |verdict| verdict == expected);
            if found.is_failed() {
                report(name, &input, limits, &found);
            }
            decodings.push(found);
        }
    }
    let peak = decodings.iter().map(|decoding| decoding.peak).max();
    lines.push(format!(
        "{} inputs that only declare a count, up to 2^64 - 1, are refused with a peak of {} bytes",
        COUNT_SEEDS.len() + COUNTS.len(),
        peak.unwrap_or(0)
    ));
    failed(&decodings, 2 * (COUNT_SEEDS.len() + COUNTS.len()))
}

// ---------------------------------------------------------------------------
// The values

/// A value with its encoding, and the reads of the cancellation probe during a
/// whole encoding and a whole decoding of it and during a whole key of a
/// request that depends on it.
struct ValueCase {
    name: &'static str,
    value: Value,
    bytes: Vec<u8>,
    reads: [u64; 3],
}

/// What one of the jobs of a value does.
type ValueJob = fn(&ValueCase) -> (&'static str, Option<Vec<u8>>);

/// The jobs of each value, with the result that each must have.
const JOBS: [(&str, &str, ValueJob); 4] = [
    ("round trip", "ok", round_trip),
    ("cache key", "ok", cache_key),
    ("output one byte short", "ResourceLimit", short_output),
    ("cancelled", "Cancelled", cancelled),
];

/// A context that is cancelled when its probe is read for the `reads`-th time.
fn cancelled_after(reads: u64) -> Context {
    let probe: Box<dyn CancelProbe> = Box::new(CancelAfter(reads));
    Context::with_observers(Limits::new(), Box::new(Still), probe)
}

/// The error kinds that the jobs meet.
fn error_name(error: &Error) -> &'static str {
    match error.kind() {
        ErrorKind::ResourceLimit => "ResourceLimit",
        ErrorKind::Cancelled => "Cancelled",
        _ => "another error",
    }
}

/// How often `job` reads the cancellation probe when nothing stops it: one less
/// than the least number of reads after which a cancellation comes too late.
///
/// # Errors
///
/// The error of `job` without a cancellation.
fn reads(job: impl Fn(&mut Context) -> kalyx::Result<()>) -> kalyx::Result<u64> {
    job(&mut Context::new(Limits::new(), CancelFlag::new()))?;
    let is_whole = |reads| job(&mut cancelled_after(reads)).is_ok();
    let mut above = 1;
    while !is_whole(above) {
        above *= 2;
    }
    let mut below = above / 2;
    while above - below > 1 {
        let middle = below + (above - below) / 2;
        if is_whole(middle) {
            above = middle;
        } else {
            below = middle;
        }
    }
    Ok(above - 1)
}

/// The values of the seeds of all kinds.
///
/// # Errors
///
/// The errors of decoding a seed and of encoding its value.
fn value_cases(seeds: &[Seed]) -> kalyx::Result<Vec<ValueCase>> {
    let kinds = seeds.iter().filter(|seed| seed.group == "G01");
    let cases = kinds.map(|seed| -> kalyx::Result<ValueCase> {
        let bytes = Spelling::read(seed.fields).bytes;
        let mut context = Context::new(Limits::new(), CancelFlag::new());
        let value = decode_value(&bytes, &mut context)?;
        let reads = [
            reads(|context| encode_value(&value, context).map(drop))?,
            reads(|context| decode_value(&bytes, context).map(drop))?,
            reads(|context| key_of(&value, context).map(drop))?,
        ];
        Ok(ValueCase {
            name: seed.name,
            value,
            bytes,
            reads,
        })
    });
    cases.collect()
}

/// Encodes, decodes and encodes again, and gives the last encoding.
fn round_trip(case: &ValueCase) -> (&'static str, Option<Vec<u8>>) {
    let fresh = || Context::new(Limits::new(), CancelFlag::new());
    let result = encode_value(&case.value, &mut fresh())
        .and_then(|bytes| decode_value(&bytes, &mut fresh()))
        .and_then(|copy| encode_value(&copy, &mut fresh()));
    match result {
        Ok(bytes) if bytes == case.bytes => ("ok", Some(bytes)),
        Ok(bytes) => ("another encoding", Some(bytes)),
        Err(error) => (error_name(&error), None),
    }
}

/// The key of a request that depends on `value`.
fn key_of(value: &Value, context: &mut Context) -> kalyx::Result<Option<CacheKey>> {
    let request = Request::new("session-get", "", "").with_operand("name", "v");
    let dependencies = [("v", value)];
    let input = CacheKeyInput::new(&request)
        .with_dependencies(&dependencies)
        .with_anchor(EnvironmentAnchor::CallTable(&[]));
    compute_cache_key(&input, context)
}

/// Gives the key of a request that depends on the value, after two that are
/// cancelled in the middle and at the last read of the probe, at which the
/// buffer holds all of the preimage but its last byte.
fn cache_key(case: &ValueCase) -> (&'static str, Option<Vec<u8>>) {
    let [_, _, whole] = case.reads;
    for reads in [whole.div_ceil(2), whole] {
        let stopped = refused(key_of(&case.value, &mut cancelled_after(reads)));
        if stopped.0 != "Cancelled" {
            return ("not cancelled", None);
        }
    }
    let mut context = Context::new(Limits::new(), CancelFlag::new());
    match key_of(&case.value, &mut context) {
        Ok(Some(key)) => ("ok", Some(key.as_bytes().to_vec())),
        Ok(None) => ("no key", None),
        Err(error) => (error_name(&error), None),
    }
}

/// The result of a job that must fail, with the message of its error.
fn refused<T>(result: kalyx::Result<T>) -> (&'static str, Option<Vec<u8>>) {
    match result {
        Ok(_) => ("ok", None),
        Err(error) => (
            error_name(&error),
            Some(error.message().as_bytes().to_vec()),
        ),
    }
}

/// Encodes with an output limit of one byte less than the encoding has.
fn short_output(case: &ValueCase) -> (&'static str, Option<Vec<u8>>) {
    let limits = Limits::new().with_max_output_bytes(case.bytes.len() as u64 - 1);
    let mut context = Context::new(limits, CancelFlag::new());
    let result = encode_value(&case.value, &mut context);
    if context.output_used() != 0 {
        return ("output of a failure", None);
    }
    refused(result)
}

/// Encodes and decodes with a cancellation in the middle and at the last read of
/// the probe, at which the buffer holds the whole encoding.
fn cancelled(case: &ValueCase) -> (&'static str, Option<Vec<u8>>) {
    let [encoding, decoding, _] = case.reads;
    let mut last = ("ok", None);
    for reads in [encoding.div_ceil(2), encoding] {
        last = refused(encode_value(&case.value, &mut cancelled_after(reads)));
        if last.0 != "Cancelled" {
            return last;
        }
    }
    for reads in [decoding.div_ceil(2), decoding] {
        last = refused(decode_value(&case.bytes, &mut cancelled_after(reads)));
        if last.0 != "Cancelled" {
            return last;
        }
    }
    last
}

/// Runs the jobs of every value and adds a summary to `lines`; returns the number
/// of failures.
fn check_values(seeds: &[Seed], lines: &mut Vec<String>) -> usize {
    let cases = match value_cases(seeds) {
        Ok(cases) => cases,
        Err(error) => {
            eprintln!("allocation: a seed has no value: {error}");
            return 1;
        }
    };
    let kinds = cases.iter().zip(&VALUE_KINDS);
    let is_complete = cases.len() == VALUE_KINDS.len()
        && kinds
            .clone()
            .all(|(case, kind)| case.value.descriptor().tag() == kind.tag());
    if !is_complete {
        eprintln!("allocation: the values are not one of each kind");
        return 1;
    }
    // The room is allocated before the baseline, so that recording a run
    // allocates nothing.
    let mut runs: Vec<Run> = Vec::with_capacity(cases.len() * JOBS.len() * RUNS);
    let baseline = LIVE.load(Ordering::SeqCst);
    for case in &cases {
        for (_, _, job) in &JOBS {
            for _ in 0..RUNS {
                runs.push(measure(baseline, || job(case)));
            }
        }
    }
    let mut failed = runs.len().abs_diff(cases.len() * JOBS.len() * RUNS);
    let jobs = cases
        .iter()
        .flat_map(|case| JOBS.iter().map(move |job| (case, job)));
    for ((case, (name, expected, _)), found) in jobs.zip(runs.chunks(RUNS)) {
        for index in failures(found, expected) {
            let (value, run) = (case.name, found[index]);
            eprintln!("allocation: {value}, {name}, run {}: {run:?}", index + 1);
            failed += 1;
        }
    }
    lines.push(format!(
        "values of {} kinds, encoded, decoded and encoded again, in a cache key, encoded with one byte of output too few, and cancelled, {RUNS} runs each, {} runs",
        cases.len(),
        runs.len()
    ));
    failed
}

/// The checks of the encoding; returns the number of failures and the lines of the
/// summary.
pub(crate) fn check() -> (usize, Vec<String>) {
    let (seeds, mut lines) = (seeds(), Vec::new());
    let failed = check_mutations(&seeds, &mut lines)
        + check_declared_counts(&seeds, &mut lines)
        + check_values(&seeds, &mut lines);
    lines.push(if failed == 0 {
        String::from(
            "every encoding and decoding left 0 bytes behind, and every one of the mutations and the declared counts stayed within its bound",
        )
    } else {
        format!("{failed} failures of encoding and decoding")
    });
    (failed, lines)
}

#[cfg(test)]
mod tests {
    use super::{Decoding, MUTATIONS, bound, failed};
    use crate::encoding_mutations::tight_limits;
    use kalyx::Limits;

    const SOUND: Decoding = Decoding {
        peak: 811_520,
        bound: 811_520,
        left: 0,
        is_sound: true,
    };

    #[test]
    fn the_bound_of_the_peak_follows_from_the_limits() {
        assert_eq!(bound(0, &tight_limits()), 778_752);
        assert_eq!(bound(4_096, &tight_limits()), 811_520);
        assert_eq!(bound(65_536, &Limits::new()), 12_675_584);
    }

    // One byte above the bound, one byte left behind, a result that the contract
    // does not allow, and one decoding too few or too many are a failure each.
    #[test]
    fn a_decoding_beyond_its_bound_or_with_a_byte_left_or_missing_fails() {
        let expected = 2 * MUTATIONS as usize;
        assert_eq!(expected, 4_000);
        let mut decodings = vec![SOUND; expected];
        assert_eq!(failed(&decodings, expected), 0);
        for wrong in [
            Decoding {
                peak: SOUND.bound + 1,
                ..SOUND
            },
            Decoding { left: 1, ..SOUND },
            Decoding { left: -1, ..SOUND },
            Decoding {
                is_sound: false,
                ..SOUND
            },
        ] {
            decodings[17] = wrong;
            assert_eq!(failed(&decodings, expected), 1, "{wrong:?}");
        }
        decodings[17] = SOUND;
        assert_eq!(failed(&decodings[1..], expected), 1);
        decodings.push(SOUND);
        assert_eq!(failed(&decodings, expected), 1);
    }
}
