//! The options: those that the program is started with, and the values that
//! the options of a line share with them.

use std::ffi::OsString;

use kalyx::Limits;

/// The problem of every invalid value of `--work`, a missing one included.
pub(crate) const WORK: &str = "--work needs a whole number of 64 bits, in decimal digits only";

/// The problem of every invalid value of `--limits`, a missing one included.
pub(crate) const LIMITS: &str = "--limits needs settings `field=value`";

/// The problem of every invalid value of `--deadline`, a missing one
/// included.
pub(crate) const DEADLINE: &str = "--deadline needs a whole number and a unit, ns, us, ms or s, \
                                    such as 500ms, of at most 2^64 - 1 nanoseconds";

/// The problem of `--work` beside a `--limits` that sets the same limit.
pub(crate) const BOTH: &str = "--work and --limits both set max_work";

/// `limits` with one of its fields set.
type Set = fn(Limits, u64) -> Limits;

/// The fields of [`Limits`], in its order, each with the function that sets
/// it. The first is `max_work`, which `--limits` may also name `work`.
const FIELDS: [(&str, Set); 9] = [
    ("max_work", Limits::with_max_work),
    ("max_input_bytes", Limits::with_max_input_bytes),
    ("max_output_bytes", Limits::with_max_output_bytes),
    ("max_depth", Limits::with_max_depth),
    ("max_nodes", Limits::with_max_nodes),
    ("max_storage_bytes", Limits::with_max_storage_bytes),
    ("max_integer_bits", Limits::with_max_integer_bits),
    ("max_exponent", Limits::with_max_exponent),
    ("max_frames", Limits::with_max_frames),
];

/// The value of a `--limits`: for each of [`FIELDS`] the value that it sets.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Settings([Option<u64>; FIELDS.len()]);

impl Settings {
    /// The settings `field=value` of `spec`, separated by `;`: none for `-`,
    /// and `None` when one has no `=`, names no field or one that is set
    /// already, or has a value that is not a `u64` in decimal digits.
    pub(crate) fn read(spec: &str) -> Option<Self> {
        let mut settings = Self::default();
        if spec == "-" {
            return Some(settings);
        }
        for setting in spec.split(';') {
            let (name, digits) = setting.split_once('=')?;
            let name = if name == "work" { "max_work" } else { name };
            let index = FIELDS.iter().position(|(field, _)| *field == name)?;
            let slot = &mut settings.0[index];
            if slot.replace(decimal(digits)?).is_some() {
                return None;
            }
        }
        Some(settings)
    }

    /// Whether `max_work` is set.
    pub(crate) fn sets_work(&self) -> bool {
        self.0[0].is_some()
    }

    /// `limits` with the fields set that these settings name.
    pub(crate) fn applied(&self, limits: Limits) -> Limits {
        let set = FIELDS.iter().zip(self.0);
        set.fold(limits, |limits, ((_, set), value)| match value {
            Some(value) => set(limits, value),
            None => limits,
        })
    }
}

/// What the program is started with: the limits of a request and, when
/// `--deadline` gives it, the time that a request may take, in nanoseconds.
/// The options of a line change them for its request.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Startup {
    /// The limits of a request.
    pub limits: Limits,
    /// The nanoseconds that a request may take.
    pub deadline: Option<u64>,
}

impl Startup {
    /// Reads the arguments of the program: `--limits`, `--work` and
    /// `--deadline`, each at most once and with its value after it.
    ///
    /// # Errors
    ///
    /// The usage problem of an argument that is none of the three options, of
    /// a missing or an invalid value, of an option given twice, or of a
    /// `--work` beside a `--limits` that sets the same limit.
    pub fn read(arguments: Vec<OsString>) -> Result<Self, String> {
        let mut settings = None;
        let mut work = None;
        let mut deadline = None;
        let mut rest = arguments.into_iter();
        while let Some(option) = rest.next() {
            let option = option.to_string_lossy().into_owned();
            let value = match option.as_str() {
                "--limits" | "--work" | "--deadline" => rest.next(),
                _ => return Err(format!("unknown argument `{option}`")),
            };
            // A value that is not UTF-8 is as invalid as a missing one.
            let value = value.and_then(|value| value.into_string().ok());
            let value = value.as_deref();
            let repeated = match option.as_str() {
                "--limits" => {
                    // The empty text sets nothing, as `-` does.
                    let spec = value.map(|spec| if spec.is_empty() { "-" } else { spec });
                    let read = spec.and_then(Settings::read).ok_or(LIMITS)?;
                    settings.replace(read).is_some()
                }
                "--work" => work.replace(value.and_then(decimal).ok_or(WORK)?).is_some(),
                _ => {
                    let read = value.and_then(nanoseconds).ok_or(DEADLINE)?;
                    deadline.replace(read).is_some()
                }
            };
            if repeated {
                return Err(format!("{option} may not be repeated"));
            }
        }
        let settings: Settings = settings.unwrap_or_default();
        if work.is_some() && settings.sets_work() {
            return Err(BOTH.to_string());
        }
        let limits = settings.applied(Limits::new());
        Ok(Self {
            limits: work.map_or(limits, |units| limits.with_max_work(units)),
            deadline,
        })
    }
}

/// The `u64` that `digits` writes in decimal: one or more ASCII digits,
/// without a sign.
pub(crate) fn decimal(digits: &str) -> Option<u64> {
    if digits.bytes().all(|byte| byte.is_ascii_digit()) {
        digits.parse().ok()
    } else {
        None
    }
}

/// The nanoseconds of `duration`, the decimal digits of a `u64` followed by a
/// unit, `ns`, `us`, `ms` or `s`; `None` for any other text and beyond
/// `u64::MAX` nanoseconds.
pub(crate) fn nanoseconds(duration: &str) -> Option<u64> {
    // `s` ends the other three units, so it comes last.
    let units = [
        ("ns", 1),
        ("us", 1_000),
        ("ms", 1_000_000),
        ("s", 1_000_000_000),
    ];
    let (digits, scale) = units
        .iter()
        .find_map(|(unit, scale)| Some((duration.strip_suffix(unit)?, *scale)))?;
    decimal(digits)?.checked_mul(scale)
}

#[cfg(test)]
mod tests {
    use kalyx::LimitField;

    use super::*;

    #[test]
    fn the_settings_name_every_field_of_the_limits() {
        let names: Vec<&str> = FIELDS.iter().map(|(name, _)| *name).collect();
        let fields: Vec<&str> = LimitField::ALL.iter().map(|field| field.name()).collect();
        assert_eq!(names, fields);
        for (index, field) in LimitField::ALL.iter().enumerate() {
            let limits = Settings::read(&format!("{}=7", names[index]))
                .unwrap()
                .applied(Limits::new());
            assert_eq!(limits.get(*field), 7);
            for other in LimitField::ALL.iter().filter(|other| *other != field) {
                assert_eq!(limits.get(*other), Limits::new().get(*other));
            }
        }
    }

    /// The rows of the fixture that the tests of `kalyx` read too: arguments,
    /// each after a `|`, then the limits and the nanoseconds, or `usage` when
    /// they are not options that the session is started with.
    const FIXTURE: &str = include_str!("../../tests/fixtures/startup_options.tsv");

    #[test]
    fn the_startup_options_read_as_the_fixture_says() {
        let mut rows = 0;
        for row in FIXTURE.lines().skip(1) {
            let [arguments, limits, deadline] = row.split('\t').collect::<Vec<_>>()[..] else {
                panic!("{row}");
            };
            let read = |arguments: &str| {
                Startup::read(arguments.split('|').skip(1).map(OsString::from).collect())
            };
            let found = read(arguments);
            rows += 1;
            if limits == "usage" {
                assert!(found.is_err(), "{row}: {found:?}");
                continue;
            }
            let found = found.unwrap();
            let written: Vec<String> = LimitField::ALL
                .iter()
                .map(|field| format!("{}={}", field.name(), found.limits.get(*field)))
                .collect();
            assert_eq!(written.join(";"), limits, "{row}");
            let nanos = found
                .deadline
                .map_or("-".to_string(), |nanos| nanos.to_string());
            assert_eq!(nanos, deadline, "{row}");
            // The limits in full, as `kalyx repl` hands them on, read back.
            let again = match found.deadline {
                Some(nanos) => read(&format!("|--limits|{limits}|--deadline|{nanos}ns")),
                None => read(&format!("|--limits|{limits}")),
            };
            assert_eq!(again, Ok(found), "{row}");
        }
        assert_eq!(rows, 44);
    }

    #[test]
    fn other_arguments_are_usage_errors() {
        for (argument, problem) in [
            ("--var", "unknown argument `--var`"),
            ("--help", "unknown argument `--help`"),
            ("eval", "unknown argument `eval`"),
            ("", "unknown argument ``"),
        ] {
            let arguments = vec![OsString::from(argument), OsString::from("x")];
            assert_eq!(Startup::read(arguments), Err(problem.to_string()));
        }
    }
}
