//! The key of a pure computation: a SHA-256 digest of everything that the
//! result of a request depends on.
//!
//! [`compute_cache_key`] writes the seven field classes that the contract of
//! the dependencies states into one preimage, in their fixed order, and hashes
//! it. It reads no session: the caller gives the values of the bindings that
//! the request reads, the assumptions in force and the functions that it calls.

use super::codes::VERSION;
use super::unreturned_encoding;
use super::writer::Writer;
use crate::assumptions::Assumptions;
use crate::command::Request;
use crate::digest::sha256;
use crate::numerical::Precision;
use crate::value::{AtomPayload, Value, find_kind};
use crate::{Context, Error, FaultKind, LimitField, LimitScope, Result};

/// What every preimage begins with, so that no other digest of the library is
/// a key.
const PREFIX: &[u8] = b"kalyx-cache-key-v1\0";

/// The version of the field classes and their order.
const KEY_SCHEMA: u8 = 0x01;

/// The versions that a key depends on: a key of another engine version is
/// another key.
///
/// Two builds of one development version have the same engine version, so a
/// host that changes the library between releases drops its stored results.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EngineVersion {
    pub(super) package: &'static str,
    pub(super) wire_format: u8,
    pub(super) key_schema: u8,
}

/// The engine version of this library.
pub const ENGINE_VERSION: EngineVersion = EngineVersion {
    package: env!("CARGO_PKG_VERSION"),
    wire_format: VERSION,
    key_schema: KEY_SCHEMA,
};

impl EngineVersion {
    /// The version of the package.
    #[must_use]
    pub const fn package(&self) -> &'static str {
        self.package
    }

    /// The version byte of the value encoding.
    #[must_use]
    pub const fn wire_format(&self) -> u8 {
        self.wire_format
    }

    /// The version of the fields of a key.
    #[must_use]
    pub const fn key_schema(&self) -> u8 {
        self.key_schema
    }
}

/// The key of a pure computation: 32 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CacheKey([u8; 32]);

impl CacheKey {
    /// The bytes of the key.
    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

/// What a name in the input of a request stands for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum VariableBinding {
    /// A free symbol.
    FreeSymbolic,
    /// A binding of the session.
    SessionBound,
}

/// The mode of a request: `approx` is approximate, and every other operation
/// is exact, `round` and `ball` included, and `program` and `call` also when an
/// `approx` runs in them.
#[derive(Clone, Copy, Debug)]
#[non_exhaustive]
pub enum EvaluationMode<'a> {
    /// Every operation but `approx`.
    Exact,
    /// The operation `approx`, with the settings that it uses.
    Approximate(&'a Precision),
}

/// A user function that a request calls.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct CalledFunction<'a> {
    /// The name that the request calls.
    pub name: &'a str,
    /// The number of its parameters.
    pub arity: u64,
    /// The content digest of the function, as
    /// [`value_digest`](super::value_digest) gives it.
    pub digest: [u8; 32],
}

impl<'a> CalledFunction<'a> {
    /// The function `name` with `arity` parameters and the content digest
    /// `digest`.
    #[must_use]
    pub const fn new(name: &'a str, arity: u64, digest: [u8; 32]) -> Self {
        Self {
            name,
            arity,
            digest,
        }
    }
}

/// What ties a key to a session.
#[derive(Clone, Copy, Debug)]
#[non_exhaustive]
pub enum EnvironmentAnchor<'a> {
    /// A request without a session.
    Stateless,
    /// A request of a session whose dependencies are all listed, with the user
    /// functions that it calls. Every session can use the key.
    CallTable(&'a [CalledFunction<'a>]),
    /// A request of a session whose dependencies may not all be listed. Only
    /// the session that has this version can use the key.
    SessionVersion {
        /// The version of the session.
        version: u64,
        /// The user functions that the request calls, when they are known.
        call_table: Option<&'a [CalledFunction<'a>]>,
    },
}

/// Whether the result depends on something outside the request and its
/// session.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum ExternalDependency {
    /// It does not.
    None,
    /// It depends on a file, a device, a clock or other input, so it has no key.
    FileOrDevice,
}

/// Everything that the result of a request depends on.
///
/// [`new`](Self::new) describes an exact request without a session, and each
/// `with_` method replaces one part.
#[derive(Clone, Debug)]
pub struct CacheKeyInput<'a> {
    request: &'a Request,
    compiled_input: Option<&'a Value>,
    dependencies: &'a [(&'a str, &'a Value)],
    bound_variables: &'a [(&'a str, VariableBinding)],
    explicit_domain: Option<&'a str>,
    assumptions: Option<&'a Assumptions>,
    mode: EvaluationMode<'a>,
    anchor: EnvironmentAnchor<'a>,
    io_dependency: ExternalDependency,
}

impl<'a> CacheKeyInput<'a> {
    /// The operation, the variable, the input text and the operands of
    /// `request`, as an exact request without a session, a dependency, a listed
    /// variable, a domain or an assumption. The versions of the request do not
    /// enter the key.
    #[must_use]
    pub const fn new(request: &'a Request) -> Self {
        Self {
            request,
            compiled_input: None,
            dependencies: &[],
            bound_variables: &[],
            explicit_domain: None,
            assumptions: None,
            mode: EvaluationMode::Exact,
            anchor: EnvironmentAnchor::Stateless,
            io_dependency: ExternalDependency::None,
        }
    }

    /// Takes `value`, of the kind `term`, `user-function` or `program`, as the
    /// input in place of the text. A function brings the values that it has
    /// captured. What a program reads and calls is listed as for its text.
    #[must_use]
    pub const fn with_compiled_input(mut self, value: &'a Value) -> Self {
        self.compiled_input = Some(value);
        self
    }

    /// The bindings that the request reads, with their values, in ascending
    /// order of the bytes of their names.
    ///
    /// Nothing checks that the list is complete. Without a binding that the
    /// request reads, the key stays the same when that binding changes, and a
    /// host takes the result of another value. When in doubt, list every
    /// binding of the session.
    #[must_use]
    pub const fn with_dependencies(mut self, list: &'a [(&'a str, &'a Value)]) -> Self {
        self.dependencies = list;
        self
    }

    /// The free names of the expressions of the request and the names that stand
    /// for whole operands, in ascending order of their bytes.
    #[must_use]
    pub const fn with_bound_variables(mut self, list: &'a [(&'a str, VariableBinding)]) -> Self {
        self.bound_variables = list;
        self
    }

    /// The label of a domain that the host gives the request.
    #[must_use]
    pub const fn with_explicit_domain(mut self, label: &'a str) -> Self {
        self.explicit_domain = Some(label);
        self
    }

    /// The assumptions of the session merged with the `scope` of the request.
    #[must_use]
    pub const fn with_assumptions(mut self, scope: &'a Assumptions) -> Self {
        self.assumptions = Some(scope);
        self
    }

    /// The mode: [`EvaluationMode::Approximate`] for `approx`, and
    /// [`EvaluationMode::Exact`] for every other operation, also for a `program` or a
    /// `call` in which an `approx` runs. The settings of that one depend on
    /// `max_integer_bits` when its precision is a number, and the key does not show it.
    #[must_use]
    pub const fn with_mode(mut self, mode: EvaluationMode<'a>) -> Self {
        self.mode = mode;
        self
    }

    /// What ties the key to a session.
    #[must_use]
    pub const fn with_anchor(mut self, anchor: EnvironmentAnchor<'a>) -> Self {
        self.anchor = anchor;
        self
    }

    /// Whether the result depends on something outside.
    #[must_use]
    pub const fn with_io_dependency(mut self, dependency: ExternalDependency) -> Self {
        self.io_dependency = dependency;
        self
    }
}

/// The key of the computation that `input` describes, or `None` when it depends
/// on a file or a device.
///
/// Equal inputs have equal keys in every process and on every host. The limits
/// of `context` are not part of the key, though the result of a request can
/// depend on them. Computing a key charges the work of writing its preimage and
/// no output; the preimage must still fit in the output that is left.
///
/// A request of a session that reads the binding `a`:
///
/// ```
/// use kalyx::context::CancelFlag;
/// use kalyx::encoding::{
///     CacheKeyInput, EnvironmentAnchor, VariableBinding, compute_cache_key,
/// };
/// use kalyx::syntax::parse_literal;
/// use kalyx::value::Value;
/// use kalyx::{Context, Limits, Request};
///
/// let mut context = Context::new(Limits::new(), CancelFlag::new());
/// let two = parse_literal("2", &mut context)?;
/// let three = parse_literal("3", &mut context)?;
/// let request = Request::new("eval", "", "a + 1");
/// let mut key = |a: &Value| {
///     let dependencies = [("a", a)];
///     let variables = [("a", VariableBinding::SessionBound)];
///     let input = CacheKeyInput::new(&request)
///         .with_dependencies(&dependencies)
///         .with_bound_variables(&variables)
///         .with_anchor(EnvironmentAnchor::CallTable(&[]));
///     compute_cache_key(&input, &mut context)
/// };
/// assert!(key(&two)?.is_some());
/// assert_ne!(key(&two)?, key(&three)?);
/// # Ok::<(), kalyx::Error>(())
/// ```
///
/// # Errors
///
/// `Fault(InvalidBinding)` when the names of the dependencies, the variables or
/// the called functions are not in strictly ascending order;
/// `Fault(Unsupported)` for a compiled input of another kind than `term`,
/// `user-function` and `program`; the errors of
/// [`encode_value`](super::encode_value) for a value; `ResourceLimit` naming the
/// exceeded field; and the request failures of the charges.
pub fn compute_cache_key(
    input: &CacheKeyInput<'_>,
    context: &mut Context,
) -> Result<Option<CacheKey>> {
    match preimage(ENGINE_VERSION, input, context)? {
        Some(bytes) => Ok(Some(CacheKey(sha256(&bytes)))),
        None => Ok(None),
    }
}

/// The bytes that the key of `input` is the digest of, under the engine version
/// `engine`, and `None` when there is no key.
pub(super) fn preimage(
    engine: EngineVersion,
    input: &CacheKeyInput<'_>,
    context: &mut Context,
) -> Result<Option<Vec<u8>>> {
    if input.io_dependency == ExternalDependency::FileOrDevice {
        return Ok(None);
    }
    let mut writer = Writer::new();
    write_bytes(PREFIX, &mut writer, context)?;
    write_string(engine.package, &mut writer, context)?;
    write_bytes(
        &[engine.wire_format, engine.key_schema],
        &mut writer,
        context,
    )?;
    write_source(input, &mut writer, context)?;
    write_variables(input.bound_variables, &mut writer, context)?;
    write_domain(input, &mut writer, context)?;
    write_mode(input.mode, &mut writer, context)?;
    // No setting exists in this release: `Settings` has no field.
    writer.size(0, context)?;
    write_anchor(input.anchor, &mut writer, context)?;
    Ok(Some(writer.into_bytes()))
}

/// Appends `bytes` for one work unit each.
fn write_bytes(bytes: &[u8], writer: &mut Writer, context: &mut Context) -> Result<()> {
    // `usize` is 64 bits wide on every target of the library.
    context.charge(bytes.len() as u64)?;
    writer.append(bytes, context)
}

/// Writes the length and the bytes of `text`.
fn write_string(text: &str, writer: &mut Writer, context: &mut Context) -> Result<()> {
    writer.size(text.len() as u64, context)?;
    write_bytes(text.as_bytes(), writer, context)
}

/// Writes `text`, which the caller gave, after comparing its length with
/// `max_input_bytes`.
fn write_text(text: &str, writer: &mut Writer, context: &mut Context) -> Result<()> {
    context.check(LimitField::InputBytes, text.len() as u64)?;
    write_string(text, writer, context)
}

/// Writes the canonical encoding of `value`.
fn write_value(value: &Value, writer: &mut Writer, context: &mut Context) -> Result<()> {
    let bytes = unreturned_encoding(value, context)?;
    writer.append(&bytes, context)
}

/// The value of the kind named `kind` that holds a copy of `payload`, whose cost
/// is checked and charged before it is made.
fn held<T: AtomPayload + Clone>(kind: &str, payload: &T, context: &mut Context) -> Result<Value> {
    let Some(descriptor) = find_kind(kind) else {
        return Err(Error::new(
            FaultKind::Internal,
            None,
            "a kind of a cache key is not registered",
        ));
    };
    let cost = payload.atom_storage();
    context.check_storage(cost, LimitScope::Value)?;
    context.charge(cost.nodes.saturating_add(cost.bytes))?;
    Value::from_atom(descriptor, payload.clone(), context)
}

/// Whether `value` can stand for the text of an input.
fn is_compiled(value: &Value) -> bool {
    value.as_term().is_some() || value.as_user_function().is_some() || value.as_program().is_some()
}

/// Class 2: the operation, the variable, the input, the operands and the values
/// of the bindings.
fn write_source(
    input: &CacheKeyInput<'_>,
    writer: &mut Writer,
    context: &mut Context,
) -> Result<()> {
    write_text(&input.request.operation, writer, context)?;
    write_text(&input.request.variable, writer, context)?;
    match input.compiled_input {
        None => {
            write_bytes(&[0x00], writer, context)?;
            write_text(&input.request.input, writer, context)?;
        }
        Some(value) if is_compiled(value) => {
            write_bytes(&[0x01], writer, context)?;
            write_value(value, writer, context)?;
        }
        Some(_) => {
            return Err(Error::new(
                FaultKind::Unsupported,
                None,
                "a compiled input of a cache key is a term, a user function or a program",
            ));
        }
    }
    write_operands(input.request, writer, context)?;
    write_dependencies(input.dependencies, writer, context)
}

/// The operands of `request`, in the order of their entries.
fn write_operands(request: &Request, writer: &mut Writer, context: &mut Context) -> Result<()> {
    writer.size(request.operands.len() as u64, context)?;
    for operand in &request.operands {
        write_text(&operand.role, writer, context)?;
        write_text(&operand.text, writer, context)?;
    }
    Ok(())
}

/// The names and the values of the bindings that the request reads.
fn write_dependencies(
    list: &[(&str, &Value)],
    writer: &mut Writer,
    context: &mut Context,
) -> Result<()> {
    writer.size(list.len() as u64, context)?;
    let mut previous = None;
    for (name, value) in list {
        write_name_after(previous, name, writer, context)?;
        write_value(value, writer, context)?;
        previous = Some(*name);
    }
    Ok(())
}

/// Class 3: the names of the input and what each stands for.
fn write_variables(
    list: &[(&str, VariableBinding)],
    writer: &mut Writer,
    context: &mut Context,
) -> Result<()> {
    writer.size(list.len() as u64, context)?;
    let mut previous = None;
    for (name, binding) in list {
        write_name_after(previous, name, writer, context)?;
        let code = match binding {
            VariableBinding::FreeSymbolic => 0x00,
            VariableBinding::SessionBound => 0x01,
        };
        write_bytes(&[code], writer, context)?;
        previous = Some(*name);
    }
    Ok(())
}

/// Writes `name`, which stands after `previous` in a list.
fn write_name_after(
    previous: Option<&str>,
    name: &str,
    writer: &mut Writer,
    context: &mut Context,
) -> Result<()> {
    write_text(name, writer, context)?;
    match previous {
        Some(previous) if previous.as_bytes() >= name.as_bytes() => Err(Error::new(
            FaultKind::InvalidBinding,
            None,
            "the names of a cache key are not in strictly ascending order",
        )),
        Some(_) | None => Ok(()),
    }
}

/// Class 4: the label of a domain and the assumptions.
fn write_domain(
    input: &CacheKeyInput<'_>,
    writer: &mut Writer,
    context: &mut Context,
) -> Result<()> {
    match input.explicit_domain {
        None => write_bytes(&[0x00], writer, context)?,
        Some(label) => {
            write_bytes(&[0x01], writer, context)?;
            write_text(label, writer, context)?;
        }
    }
    let scope = match input.assumptions {
        Some(scope) => held("assumption-scope", scope, context)?,
        None => held("assumption-scope", &Assumptions::new(), context)?,
    };
    write_value(&scope, writer, context)
}

/// Class 5: whether the result is exact, and the settings when it is not.
fn write_mode(mode: EvaluationMode<'_>, writer: &mut Writer, context: &mut Context) -> Result<()> {
    match mode {
        EvaluationMode::Exact => write_bytes(&[0x00], writer, context),
        EvaluationMode::Approximate(precision) => {
            write_bytes(&[0x01], writer, context)?;
            let value = held("precision", precision, context)?;
            write_value(&value, writer, context)
        }
    }
}

/// Class 7: what ties the key to a session.
fn write_anchor(
    anchor: EnvironmentAnchor<'_>,
    writer: &mut Writer,
    context: &mut Context,
) -> Result<()> {
    match anchor {
        EnvironmentAnchor::Stateless => write_bytes(&[0x00], writer, context),
        EnvironmentAnchor::CallTable(table) => {
            write_bytes(&[0x01], writer, context)?;
            write_call_table(table, writer, context)
        }
        EnvironmentAnchor::SessionVersion {
            version,
            call_table,
        } => {
            write_bytes(&[0x02], writer, context)?;
            write_bytes(&version.to_le_bytes(), writer, context)?;
            match call_table {
                None => write_bytes(&[0x00], writer, context),
                Some(table) => {
                    write_bytes(&[0x01], writer, context)?;
                    write_call_table(table, writer, context)
                }
            }
        }
    }
}

/// The user functions that the request calls.
fn write_call_table(
    table: &[CalledFunction<'_>],
    writer: &mut Writer,
    context: &mut Context,
) -> Result<()> {
    writer.size(table.len() as u64, context)?;
    let mut previous = None;
    for function in table {
        write_name_after(previous, function.name, writer, context)?;
        writer.size(function.arity, context)?;
        write_bytes(&function.digest, writer, context)?;
        previous = Some(function.name);
    }
    Ok(())
}
