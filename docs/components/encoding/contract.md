# Stable value encoding and digests

This contract specifies the canonical binary value encoding, stored value
classification, content digests, receiving limit checks, error mapping, and
mutation testing obligations for release 0.3 of kalyx. It fixes the wire
format, version byte, disjoint 1-byte tag space, shared enum code ranges,
composite canonical forms, and digest crate requirements. The **Status** paragraph
below lists what the code covers, and the section [Not yet](#not-yet) what is planned.

The [architecture](../../architecture.md#later-foundations) places stable value
encoding and digests among the foundations of release 0.3 at tier A2
(specification checked), and the
[public API conventions](../../conventions/public-api.md) govern every public
interface. Request accounting and limits belong to the
[context](../context/contract.md), errors (`InvalidEncoding`,
`VerificationFailure`, `Unsupported`, `ResourceLimit`) and `MathState` to
[errors and result states](../errors/contract.md), shared result enums to
[shared result types](../shared-results/contract.md), and the value-kind
registry, `ErasedPolynomial`, `MapKey`, `binary64`, and collection/iterator
semantics to [value model and collection values](../value/contract.md). The
pure-computation cache key and its library entry `compute_cache_key` are
specified in
[dependency extraction and pure-computation cache keys](../dependencies/contract.md#pure-computation-cache-key-specification).

**Status.** Implemented (`src/encoding.rs` and `src/encoding/`): the [public
entries](#public-entries) `encode_value`, `decode_value` and `value_digest`, the
[operations](#the-operations-of-the-command-entry) `encode-value`, `decode-value` and
`value-digest` of the command entry, the carrier primitives, the version byte, the tag
dispatch, the five shared enum code tables, the framing of the three stored classes, the
content digest, and all 53 value kinds that the [value-kind
registry](../value/contract.md#value-kind-registry-table) holds. These are the 44
kinds of the [first part](#formal-specification-partition): `number` (`0x17`), `binary64`
(`0x4C`), the four [numerical values](#numerical-values-0x40-to-0x43) (`0x40` to `0x43`),
[`polynomial`](#erased-polynomials-0x4e-and-algebraic-numbers) (`0x4E`),
[`assumption-scope`](#assumption-scopes-0x4f) (`0x4F`), and the 36 kinds of [terms, algebra,
roots and sets](#payload-layouts-of-terms-algebra-roots-and-sets) (`0x00` to `0x16`, `0x18`
to `0x24`); the six kinds of the second part: the [strings and
containers](#strings-and-containers-0x44-to-0x48) (`0x44` to `0x48`) and
[`iterator`](#composite-iterators-user-functions-and-programs) (`0x49`) with all its
stages, `0x00` to `0x07`; and the three kinds of the third part, `user-function` (`0x4A`)
and `program` (`0x4B`), with their [syntax](#syntax-of-functions-and-programs), and
[`random-stream`](#random-streams-0x4d) (`0x4D`). The
functions for stored values are inside the crate, and no public entry calls them yet.
The internal SHA-256 wrapper (`src/digest.rs`, exposing crate-internal `sha256` and
`Sha256Hasher`) is implemented and verified against NIST CAVP test vectors. The
requirement IDs `ENC-R01` through `ENC-R12` are carried from the reference
stable-encoding contract at
`cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:docs/domains/cross-cutting/stable-encoding/requirements.md`
and are never renumbered or reused.

## Scope

- **Included in release 0.3.**
  - Canonical binary data-value encoding and decoding for the 53 constructible
    value kinds of the
    [value-kind registry table](../value/contract.md#value-kind-registry-table).
    All of them are implemented, among them the collections, `iterator`,
    `user-function`, `program`, `binary64`, `random-stream`, `polynomial` and
    `assumption-scope`.
  - Recognition and deterministic `FaultKind::Unsupported` rejection of the 4
    reserved non-constructible value tags (`0xC0..=0xC3`).
  - Stored-value framing for the three stored classes (`Data`,
    `VerifiableResult`, and `ExpensiveResult`) with receiver re-verification of
    `VerifiableResult` payloads.
  - Content digests over canonical data-value encodings using SHA-256
    (FIPS 180-4) through a single internal wrapper module over pinned
    `sha2 = "=0.11.1"`.
  - Context-accounted encoding and decoding entry points enforcing receiving
    `Limits` before allocation, [tested](#testing-obligations) with deterministic
    mutations on the stable toolchain, also under a counting allocator.
- **Deferred to later releases.**
  - Exact matrices (`0x60..=0xBF` range): release 0.4.
  - Multidimensional arrays: release 0.5.
  - Typed columns, data tables, and constructible `distribution` (`0xC2`):
    release 0.6.
  - Constructible `quantity` (`0xC0`), `date` (`0xC1`), and `geometry` (`0xC3`):
    release 0.7.
  - Environment snapshot format (`ENC-R10`, format byte `0xE0`): release 1.0.

## Public entries

The module `kalyx::encoding` has three public functions for values:

```rust
pub fn encode_value(value: &Value, context: &mut Context) -> Result<Vec<u8>>
pub fn decode_value(bytes: &[u8], context: &mut Context) -> Result<Value>
pub fn value_digest(value: &Value, context: &mut Context) -> Result<[u8; 32]>
```

- `encode_value` returns the canonical encoding of `value`, from the version byte on, and
  charges every byte of it as output. A failure returns no bytes and charges no output.
- `decode_value` returns the value whose canonical encoding is `bytes`, and accepts no
  other bytes. It takes no digest and no stored value, so it never fails with
  `FaultKind::VerificationFailure`: a stored-value class byte (`0xD0` to `0xD2`) fails
  with `FaultKind::InvalidEncoding`.
- `value_digest` returns the [content digest](#content-digests) of `value`. It checks
  and charges as `encode_value` does, but charges the bytes of the encoding as work only,
  since it returns none of them; the encoding must still fit in the output that is left.

A fourth, `compute_cache_key`, hashes a request with the values that it depends on; the
[dependencies contract](../dependencies/contract.md#pure-computation-cache-key-specification)
states it and its types.

The three check the limits and charge the context in the [order stated
below](#order-of-checks-and-charges), and fail with the errors of the [error
mapping](#receiving-checks-limits-and-error-mapping).

**The value of an answer.** A `Value` also comes from the result of a request, by the
method of `kalyx::command::Answer`

```rust
pub fn to_value(&self, context: &mut Context) -> Result<Value>
```

It is the value that a session stores for the answer, and the session binds it with the
same function. The kind of the value is that of the variant. A term, a truth value, a
collection, an iterator, a user function and a program are shared or copied for the
charge of constructing a value; any other payload is copied after its cost is checked
against `max_nodes` and `max_storage_bytes` and one work unit per node and byte of it is
charged. The variants `Text`, `List`, `Tuple`, `Record`, `Map`, `Iterator`,
`UserFunction` and `Program` hold a `Value`, which the caller can build with any kind:
`to_value` returns it as it is.

**Coverage.** An integrator that receives typed values from this release can rely on the
following kinds. The values of a later release have tags or ranges of their own in the
[tag space](#tag-space), so no encoding of this release changes its meaning.

| Values | Release 0.3 |
| --- | --- |
| Terms, with numbers, symbols, constants, calls, conditions; truth values and evidence | Encoded |
| Results of the algebra, real and complex algebraic numbers, number fields, lists of roots, real sets and relations | Encoded |
| Values of functions with their conditions, series, and answers of queries | Encoded |
| Approximate values: real and complex balls, rounded numbers, precisions, binary64 numbers | Encoded |
| Strings, lists, tuples, records, maps; iterators; assumptions; erased polynomials | Encoded |
| User functions with the values that they have captured; programs | Encoded |
| Random streams | Encoded |
| Matrices; arrays of more dimensions; data columns and tables | Releases 0.4, 0.5 and 0.6; `InvalidEncoding` until then |
| Distributions; quantities with units, dates and geometry | Releases 0.6 and 0.7; `Unsupported` until then |

### The operations of the command entry

Three operations of the [dispatch table](../command/contract.md#the-dispatch-table) give
these functions to a host that sends requests. None has a role, none reads the variable,
and none needs a session or changes one. Each reads `input` with `literal_input`, and in a
[session](../session/contract.md#bound-names-in-operands) the whole input can be a bound
name, which gives its stored value of any kind.

| Operation | Reads | Returns |
| --- | --- | --- |
| `encode-value` | any value | `Answer::Text`: the bytes of `encode_value` |
| `decode-value` | a `text` | the `Answer` of the value of `decode_value` |
| `value-digest` | any value | `Answer::Text`: the 32 bytes of `value_digest` |

- **Bytes in text.** Two digits stand for each byte, from `0` to `9` and from `a` to `f`,
  without a prefix or spaces. `decode-value` accepts nothing else: an odd number of
  characters, an uppercase letter or any other character fails with
  `FaultKind::InvalidEncoding`, so that an encoding has one text. The output of
  `encode-value` is, with its quotation marks, an input of `decode-value`.
- **The input of `decode-value`.** A value of another kind than `text` fails with
  `FaultKind::Unsupported`. An encoding without its quotation marks begins with the digits
  `01`, so it is no string: it fails with `FaultKind::Syntax` at its first letter, and with
  `FaultKind::Unsupported` when it has none, since it is then a number. A name without a
  binding fails with `FaultKind::UnknownSymbol`, as for `col-len`.
- **The answer of `decode-value`.** Every kind has an `Answer`. A value of one of the 12
  kinds of a single term shape (`0x17` to `0x22`) becomes `Answer::Term`, whose value has
  the kind `term` (`0x00`): encoding the answer again gives the encoding of the kind
  `term` and not the bytes that were read. The other 41 kinds give back their bytes. Inside
  a collection a value keeps its kind, so a decoded list with an element of the kind
  `number` is encoded as it was. It displays like the list that a literal with this number
  writes, whose element has the kind `term`, and `col-equal` of the two is false.
- **What the answer claims.** The answer is what the bytes state. Evidence, a guarantee or a
  completeness in it is the claim of whoever wrote the bytes: decoding [checks the fields
  of a value](#common-rules-of-the-payloads) and computes no result again, and the line of
  the answer, or a binding of it, does not show that the value was decoded. A host decodes
  only bytes whose origin it trusts, or computes the result again.
- **Errors.** A malformed input fails with `FaultKind::Syntax` and its span. The errors
  of encoding, decoding and digits have no span. All of them carry the entry frame of the
  operation with the index 0.
- **Charges.** After the input is read, `encode-value` charges what `value_digest` does,
  then one unit per digit and the cost of the string; `value-digest` charges
  `value_digest`, the 64 digits and the string. `decode-value` charges one unit per digit
  before it reads the first, then what `decode_value` does, then the conversion to an
  answer. No operation charges output: a line charges its own bytes when it is written. An
  encoding has two digits per byte, so its line needs more than twice its bytes of
  `max_output_bytes`. Under the default limits `max_work` ends first. Of the strings without
  escapes, the longest that one context reads as a literal, encodes and writes as a line is
  a string of 11101 bytes, and its encoding has 11106 bytes. A host that exchanges longer
  encodings uses the functions of the library or raises the limits.

### Conversion of large integers

Encoding writes an integer in base 255, and decoding reads it back. Each of these
conversions is one primitive operation: it is charged before it begins, in proportion to
the length of the integer, and it polls neither the cancellation nor the deadline until it
ends. Its time grows faster than the length. Under the default `max_integer_bits` of 4,096
this does not show. A caller that raises the limit should count on it: a release build on
one development machine took about 0.01 s to encode, and as long to decode, a number of
250,000 bits, 0.12 s for 1,000,000 bits and 1.6 s for 4,000,000 bits.

## Wire format and primitives

### Carrier primitives and version byte

- **Custom canonical binary format.** The wire carrier is the custom byte
  format of the reference encoding (not CBOR):
  - **Unsigned integers (base-255 varint):** little-endian base-255 digits in
    `0x00..=0xFE`, terminated by `0xFF`. Zero is encoded as the empty digit
    sequence followed by `0xFF` (`[0xFF]`). Trailing zero digits (`0x00`
    immediately before `0xFF`) are non-canonical and rejected with
    `FaultKind::InvalidEncoding`, unless the number has more digits than its
    bound can need ([order of the
    checks](#receiving-checks-limits-and-error-mapping)).
  - **Signed integers:** 1 sign byte (`0x00` for non-negative, `0x01` for
    strictly negative; any byte `>= 0x02` is invalid) followed by the base-255
    magnitude. Negative zero (`[0x01, 0xFF]`) is non-canonical and rejected
    with `FaultKind::InvalidEncoding`.
  - **Strings and identifiers:** base-255 UTF-8 byte length followed by raw
    UTF-8 bytes (no Unicode normalization). Invalid UTF-8 fails with
    `FaultKind::InvalidEncoding`; identifier positions additionally validate
    the symbol grammar.
- **Fixed version byte `0x01`.** Every top-level encoded byte string begins
  with the version byte `0x01`. Any version byte `!= 0x01` (or an empty input)
  fails with `FaultKind::InvalidEncoding` under all limits.

### Tag space

The byte immediately following the version byte `0x01` lies in a partitioned,
disjoint 1-byte space so data values, reserved slots, stored-value classes,
envelopes, and the escape sentinel never collide:

| Byte range | Count | Partition | Assignments and decoding rules |
| --- | --- | --- | --- |
| `0x00..=0x3F` | 64 | Data values (releases 0.1 and 0.2) | `0x00..=0x24` assigned to the 37 existing value kinds ([value-kind table](../value/contract.md#existing-kinds-from-releases-01-and-02-37-kinds-tags-0x000x24)); `0x25..=0x3F` unassigned (`InvalidEncoding`). |
| `0x40..=0x5F` | 32 | Data values (release 0.3) | `0x40..=0x4F` assigned to the 16 new release 0.3 value kinds ([value-kind table](../value/contract.md#new-constructible-kinds-in-release-03-16-kinds-tags-0x400x4f)); `0x50..=0x5F` unassigned (`InvalidEncoding`). |
| `0x60..=0xBF` | 96 | Data values (releases 0.4 through 1.0) | Reserved for future constructible data kinds (such as matrices, arrays, and data tables); unassigned in 0.3 (`InvalidEncoding`). |
| `0xC0..=0xCF` | 16 | Reserved non-constructible value slots | `0xC0 = quantity` (0.7), `0xC1 = date` (0.7), `0xC2 = distribution` (0.6), `0xC3 = geometry` (0.7): decode fails with `FaultKind::Unsupported`. Unassigned `0xC4..=0xCF`: decode fails with `FaultKind::InvalidEncoding`. |
| `0xD0..=0xDF` | 16 | Stored-value class bytes | `0xD0 = Data`, `0xD1 = VerifiableResult`, `0xD2 = ExpensiveResult`; unassigned `0xD3..=0xDF` fail with `FaultKind::InvalidEncoding`. |
| `0xE0..=0xEF` | 16 | Envelope and snapshot format bytes | `0xE0 = EnvironmentSnapshot` (deferred to release 1.0); unassigned bytes and out-of-domain envelope bytes fail with `FaultKind::InvalidEncoding`. |
| `0xF0..=0xFE` | 15 | Unassigned | Always fail with `FaultKind::InvalidEncoding`. |
| `0xFF` | 1 | Reserved multibyte escape sentinel | As a top-level tag in version `0x01`, always fails with `FaultKind::InvalidEncoding`. |

This partitioned layout supersedes the earlier draft bytes `16..=18` (stored
classes) and `32` (snapshot) from
`cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:docs/domains/cross-cutting/stable-encoding/contract.md`,
eliminating collisions with the 53 constructible data-value tags while keeping
every first byte after the version disjoint.

### Shared result enum code ranges

Inside payloads, the five shared result enums use fixed, non-overlapping
16-code byte ranges so variant codes from different enums can never be
confused. Variant codes are never renumbered or reused, and any unassigned code
in a payload fails with `FaultKind::InvalidEncoding`:

| Enum | Reserved range | Assigned codes |
| --- | --- | --- |
| `MathState` | `0x00..=0x0F` | `0x00 NotConverged`, `0x01 Unevaluated`, `0x02 NotApplicable`, `0x03 Undecided`, `0x04 IterationLimit` |
| `Truth` | `0x10..=0x1F` | `0x10 False`, `0x11 True`, `0x12 Unknown` |
| `Evidence` | `0x20..=0x2F` | `0x20 Proved`, `0x21 Refuted`, `0x22 NumericEvidence`, `0x23 Unknown` |
| `Completeness` | `0x30..=0x3F` | `0x30 Complete`, `0x31 PartialWithResidual`, `0x32 Unsolved` |
| `Guarantee` | `0x40..=0x4F` | `0x40 Exact`, `0x41 Certified`, `0x42 Estimated`, `0x43 Heuristic` |

### Payload code tables

A code that only one field uses belongs to that field and not to the shared
ranges above. The same rules hold: a code is never renumbered or reused, new
variants follow the assigned ones, and any unassigned code fails with
`FaultKind::InvalidEncoding`. The codes of the fields of terms,
sets and rings are [listed with their payloads](#codes-of-these-payloads), and those of
the nodes and the fields of functions and programs [with their
syntax](#syntax-of-functions-and-programs).

| Field | Assigned codes |
| --- | --- |
| Named constant (`0x18`) | `0x00 pi`, `0x01 i` |
| Rounding mode (`0x40`, `0x43`) | `0x00 NearestEven`, `0x01 Up`, `0x02 Down`, `0x03 TowardZero`, `0x04 AwayFromZero` |
| Relation of a rounded value to its exact value (`0x43`) | `0x00` less, `0x01` equal, `0x02` greater |
| Numerical method (`0x41`, `0x42`), in the declaration order of `NumericMethod` | `0x00 Ball`, `0x01 Interval`, `0x02 Evaluation`, `0x03 IntegerRoot`, `0x04 MachinSeries`, `0x05 ExpSeries`, `0x06 LogSeries`, `0x07 AtanSeries`, `0x08 AsinAtan`, `0x09 AcosAtan`, `0x0A TrigSeries`, `0x0B TanQuotient`, `0x0C ComplexExp`, `0x0D ComplexArg`, `0x0E ComplexLog`, `0x0F ComplexRoot`, `0x10 ComplexTrig`, `0x11 ComplexTan`, `0x12 ComplexPower` |
| Coefficient ring (`0x4E`) | `0x00 Rationals`, `0x01 PrimeField`, `0x02 NumberField`, `0x03 Integers`, `0x04 ResidueRing` |
| Embedding of a number field (`0x15`, `0x16`, `0x4E`) | `0x00` for none, `0x01` followed by the root index |
| Kind of an enumeration (stage `0x04` of `0x49`) | `0x00` product, `0x01` permutation, `0x02` combination |
| Pending value of a `Zip` (stage `0x03` of `0x49`) | `0x00` for none, `0x01` followed by the value body |
| `done` of an enumeration (stage `0x04` of `0x49`) | `0x00` false, `0x01` true |
| Algorithm of a `random-stream` (`0x4D`) | `0x01 chacha20` |

## Payload rules for key release 0.3 value kinds

### Values that the library can hold

Decoding returns only values that meet every condition which their types state of
their own fields. An input with a canonical spelling that breaks one of these
conditions fails with `FaultKind::InvalidEncoding`. Some things are not such
conditions, and decoding does not check them:

- whether a result follows from the operands that it was computed from, where the
  [common rules](#common-rules-of-the-payloads) say what is left to the receiver;
- whether an iterator reaches the pending value of a `Zip`, as described at the end
  of this section;
- whether the key of a `random-stream` [belongs to its path](#random-streams-0x4d);
- which names a user function captures, whether a user function takes the number of
  arguments that a call or a stage gives it, and whether any text compiles to the
  [syntax of a function or a program](#syntax-of-functions-and-programs).

The following is rejected only after every limit that decoding
[reaches](#checks-of-these-payloads) has been checked:

- a symbol, a polynomial variable or a key of an assumption scope named `pi`,
  `i` or `undefined`;
- a composite modulus of a prime field, a reducible minimal polynomial, a root
  index that names no root of the kind, or an embedding index that is not below
  the degree of the number field;
- a `query` whose truth value is not the one that its evidence establishes, or a
  `relation` that is `Complete` with a residual, incomplete without one, or
  `Unsolved` with a solution;
- a numerical value outside those [conditions](#numerical-values-0x40-to-0x43) of
  its constructor that are checked last;
- a function or a program outside the conditions in the last column of the [table of
  its syntax](#syntax-of-functions-and-programs): a function with a built-in name, a
  call (`0x08`, `0x21`) that gives a built-in name to a user function, a variable or a
  parameter with a reserved name, a registered function with a wrong number of
  arguments, or a command that a program may not run;
- a payload of any other kind that can be read but is not the canonical payload of a
  value. One that cannot be read is rejected [where reading
  stops](#checks-of-these-payloads), or, when it has a length and stands inside another
  value, [after the rest of the input](#a-payload-inside-another-value).

Other conditions show in the fields themselves and are checked where these are
read, before the limits that come later: the modulus of a prime field is at least
2 and that of a residue ring at least 1, a residue lies strictly between zero and
its modulus, and a numerical value meets the conditions that are checked while its
fields are read.

A `text`, `list`, `tuple`, `record`, `map` or `random-stream` adds no condition that is
checked last; the values inside a container and the captured values of a function have
theirs. For an iterator, decoding checks the conditions of
[its stages](#composite-iterators-user-functions-and-programs) where it reads them, and
then those of the values and of the user functions inside them that are checked last,
and no others. The
pending value of a `Zip` is any value that can be decoded: that it is the one that
the left stage gave last is not checked, so an encoding can hold a pending value that
no iterator of the library has reached.

### Strings and containers (`0x44` to `0x48`)

The payloads of these kinds have no length in front of them. `body` is a value inside
another one: its tag and what follows it, without a version byte. `uint` and `name` are
written as in the [payload layouts](#payload-layouts-of-terms-algebra-roots-and-sets)
below.

| Kind | Payload | Storage cost of the kind itself |
| --- | --- | --- |
| `text` (`0x44`) | the number of its UTF-8 bytes: `uint`, the bytes | $(1, 8 + b)$ for $b$ bytes |
| `list` (`0x45`) | `n: uint`, `n x body` | $(1, 8)$ |
| `tuple` (`0x46`) | `n: uint`, `n x body` | $(1, 8)$ |
| `record` (`0x47`) | `n: uint`, `n x (name, body)` | $(1, 8)$, and $(0, \ell)$ for a name of $\ell$ bytes |
| `map` (`0x48`) | `n: uint`, `n x (key, body)` | $(1, 8)$, and $(0, k)$ for the $k$ [bytes of a key](../value/contract.md#storage-cost-formulas) |

- A text is any UTF-8 string and is not normalized. Bytes that are not UTF-8 fail with
  `FaultKind::InvalidEncoding`.
- The names of a `record` are identifiers in strictly ascending order of their UTF-8
  bytes. They may be `pi`, `i` and `undefined`, since they name no symbol. A name that
  is not above the one before it fails with `FaultKind::InvalidEncoding`.
- The keys of a `map` are [stated below](#maps-0x48-and-typed-keys).

| Value | Bytes |
| --- | --- |
| the text `aé` | `01 44 03 FF 61 C3 A9` |
| the list of the `number` 1/2 and `true` | `01 45 02 FF 17 00 01 FF 02 FF 23 11` |
| the record `{B: 1, a: "x"}` | `01 47 02 FF 01 FF 42 17 00 01 FF 01 FF 01 FF 61 44 01 FF 78` |

### Maps (`0x48`) and typed keys

- A `map` payload encodes its entry count (base-255) followed by entries of the
  form `[key_tag: u8][key_payload][value_body]`:
  - `0x00` (`Bool`): followed by `0x00` (`false`) or `0x01` (`true`); any other
    payload byte fails with `FaultKind::InvalidEncoding`. `Truth::Unknown` has
    no map key encoding and is rejected on construction with
    `FaultKind::Unsupported`.
  - `0x01` (`Integer`): followed by a canonical wire signed integer.
  - `0x02` (`Text`): followed by a canonical wire UTF-8 string.
  - Any `key_tag >= 0x03` fails with `FaultKind::InvalidEncoding`.
- Entries MUST be in strictly ascending `MapKey` order (`0x00 < 0x01 < 0x02`,
  then `false < true`, mathematical integer order, or UTF-8 byte order).
  Duplicate or out-of-order entries fail with `FaultKind::InvalidEncoding`.

### IEEE 754 `binary64` (`0x4C`)

- **Fixed 8-byte big-endian payload.** A `binary64` body (`0x4C`) is exactly 8
  bytes encoding the IEEE 754 binary64 `u64` bit pattern in big-endian order
  (sign bit in the most significant bit of byte 0).
- **Finite-only validity.** `+0.0` (`0x0000000000000000`) and `-0.0`
  (`0x8000000000000000`) are distinct valid encodings. Any bit pattern whose
  11-bit exponent field is `0x7FF` (NaN, `+inf`, `-inf`) fails decoding with
  `FaultKind::InvalidEncoding`.
- **Host-independent integer decoding.** Decoding validates the 8 bytes using
  pure `u64` integer operations (zero floating-point instructions) and succeeds
  identically on every host, including softfloat targets and hosts without
  hardware FMA.

### Composite iterators, user functions, and programs

- **Iterator (`0x49`) -- pruned canonical post-order stage tree with cursor.**
  - This clears the deviation in
    `cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:docs/domains/cross-cutting/collections/contract.md`
    that iterators have no stable encoding.
  - An iterator is encoded as a non-empty array of reachable stages emitted as
    a rooted tree in deterministic left-before-right depth-first post-order
    from the root (matching the owned tree layout of
    `cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:src/environment/collection/iteration/mod.rs`),
    with the root stage last (`stages.len() - 1`):
    - Every non-root stage is referenced by exactly one parent (no shared or
      aliased stage references, and no unreachable stages).
    - Every child reference satisfies `child_idx < self_idx`, enforcing
      acyclicity by construction.
    - For unary stages (`0x05 Map`, `0x06 Filter`), the source subtree occupies
      the contiguous slice ending at `src_idx == self_idx - 1`.
    - For `0x03 Zip(left_idx, right_idx, Option<pending_left>)`, the `left`
      subtree precedes the `right` subtree in contiguous post-order
      (`left_idx < right_idx == self_idx - 1`).
    - The derived `forecast` is omitted from the wire payload and recomputed
      during decoding so a sender cannot forge an inconsistent forecast. It is a
      number of values, or says that the stage never finishes or that its state does
      not tell; what each of them says about the values that the stage still gives is
      stated with the [iterators](../value/contract.md#iterators). The number is
      `source_len - index` for a cursor, the integers of a range from `next` to its
      end, and the position lists of an enumeration from `positions` on, or 0 when it
      is `done`. A `Count` and a `Repeat` never finish. A `Map` has the forecast of its
      source. A `Filter` has it when the source has 0 or never finishes, and
      otherwise its state does not tell. A `Zip` compares its two sides, the left one
      plus 1 when a value is pending: when one side has 0, so has the `Zip`;
      otherwise, when the state of one side does not tell, neither does that of the
      `Zip`; and otherwise it has the smaller forecast.
  - Stage tags:
    - `0x00 CollectionCursor(source, index)` with `index <= source_len`. The
      source is the body of a `list`; any other tag in its place fails with
      `FaultKind::InvalidEncoding`, apart from the four reserved tags;
    - `0x01 Range(next, end, step)` with `step != 0`. `next` may be at or beyond
      `end` from the start: such a range gives nothing, and each spelling is the
      one of its own state;
    - `0x02 Count(next, step)` with `step != 0` (infinite iterator);
    - `0x03 Zip(left_idx, right_idx, Option<pending_left>)` with
      `left_idx < right_idx == self_idx - 1`;
    - `0x04 Enumeration(kind, sources, k, positions, done)`:
      - every source is the body of a `list`, with the failures of a cursor for any
        other tag in its place; the number of sources is written before them;
      - a product has `k = 0` and one position for each source; a permutation or a
        combination has exactly one source, `1 <= k <= source_len`, and `k`
        positions. The number of positions is not written;
      - every position is below the length of its source; the positions of a
        permutation are distinct and those of a combination strictly ascending.
        An enumeration that gives nothing therefore has no encoding of this stage;
      - `done` is true only at the last position list, at which a finished
        enumeration stays;
    - `0x05 Map(src_idx, UserFunction)` with `src_idx == self_idx - 1`, which
      gives the result of the function for each value of its source;
    - `0x06 Filter(src_idx, UserFunction)` with `src_idx == self_idx - 1`, which
      gives the values of its source for which the result is `true`. In this stage
      and in a `Map` the function is written like a `user-function` value without its
      tag `0x4A`, since the stage fixes the kind;
    - `0x07 Repeat(value)`, which gives the value body that it holds forever.
  - `next`, `index` and `positions` name what the stage gives next. There is no stage
    for "finished": a finished stage is written in its last state, a range that has
    stepped to or beyond its end with `next = end`, and a `Zip` that finishes because
    its right side has no more values keeps its pending value.
  - Any unknown stage tag, out-of-bounds or cyclic stage index, non-canonical
    stage ordering, index permutation, shared/aliased stage reference, unpruned
    unreachable stage, out-of-range cursor, zero step, or invalid enumeration
    state fails decoding with `FaultKind::InvalidEncoding`, guaranteeing a
    unique wire spelling (`ENC-R05`). Decoding produces an iterator whose
    remaining output sequence is identical to the original when user functions are
    applied in the same way.
- **User function (`0x4A`).** Encoded as `(name, mode, parameter_list,
  canonical_body_ast, frozen_captures)`: `name`, the code of the mode, `n: uint`,
  `n x name`, the body, `m: uint`, `m x (name, value_body)`, in the [notation of the
  payloads](#payload-layouts-of-terms-algebra-roots-and-sets).
  - `mode` is `0x00` for `Immediate` and `0x01` for `Delayed`. `canonical_body_ast` is
    the compiled canonical AST (no raw source text, spans, or whitespace), a tree of the
    [syntax below](#syntax-of-functions-and-programs): an expression when the mode is
    `Immediate` and a block when it is `Delayed`.
  - `parameter_list` holds valid identifiers that differ from each other and from the
    name of the function, and `frozen_captures` stands in strictly ascending UTF-8 key
    order. A parameter that repeats an earlier one or the name of the function, a
    capture key that is not behind the one before it, and a node that cannot stand in
    its place fail with `FaultKind::InvalidEncoding` where they are read. The name and
    the parameters meet the conditions of a local function (`0x1D`) below, those on
    built-in and reserved names last.
  - **The captures are not compared with the body.** A captured value is accepted
    although the body does not read it, also when its key is the name of a parameter
    or of a delayed function itself or a [built-in
    name](../program/contract.md#definition-rules-and-built-in-shadowing-prohibitions),
    and a free name of the body needs no captured value. This leaves no doubt about
    what the body means. By the
    [program contract](../program/contract.md#capture-by-freeze-closure-semantics) a
    function captures neither a parameter nor, when it is delayed, its own name, and no
    symbol has one of the three reserved names, so none of these names ever stands for a
    captured value. A symbol with any other built-in name can: it is not a call of that
    name.
- **Program (`0x4B`).** Encoded as the compiled canonical statement-block AST
  without raw source text, spans, or whitespace: a block of the same syntax.

#### Syntax of functions and programs

The body of a function and the block of a program are trees of nodes. A node is the
code of its shape, its own data, and its child nodes in the order of the table; a block
has no code, since its place already says what it is. The codes are neither tags of
values nor [shapes of terms](#term-nodes). They are never renumbered or reused, and a
new shape takes the next one. Which codes can stand in a place depends on the place:

| Place | Node |
| --- | --- |
| `expr`: an expression inside another one, or an operand of a condition | `0x00` to `0x13` |
| the body of an `Immediate` function, and every `expr` below it at any depth | `0x00` to `0x0D` |
| `cond`: a condition | `0x14` to `0x1A` |
| `prog`: the value of a `let`, the source of a `for`, an expression as a statement, the value of a `return`, an argument of `call f(...)`, or a value among the operands of a command | `0x00` to `0x13`, `0x21`, `0x22` |
| `branch`: the condition of an `if` | what a `cond` and what a `prog` takes |
| `stmt`: a statement of a block | `0x1B` to `0x1E`, and as the last one also `0x1F` and `0x20` |
| `block`: the block of a program or of a `Delayed` function, the body of a `for`, and both branches of an `if` | a block |

In the table of the shapes, `uint` and `name` are those of the [payload
layouts](#payload-layouts-of-terms-algebra-roots-and-sets), and *names* are the names
in the own data of the node. The cost is that of the node without its child nodes:
$\ell$ is the number of bytes of all its names, which for a command are its own name and
its words, $\lvert n \rvert$ and $\lvert d \rvert$ are the bit lengths of a numerator
and a denominator, $b$ is the number of UTF-8 bytes of a text, and $k$ that of the [bytes
of the keys of a map](../value/contract.md#storage-cost-formulas).

| Code | Shape | Own data | Child nodes | Cost | Checked while reading | Checked last |
| --- | --- | --- | --- | --- | --- | --- |
| `0x00` | number | numerator: `uint`, denominator: `uint` | none | $(1, \lvert n \rvert + \lvert d \rvert + 3)$ | in lowest terms; the denominator has no prime factor but 2 and 5 | - |
| `0x01` | named constant | [constant code](#payload-code-tables) | none | $(1, 2)$ for `pi`, $(1, 1)$ for `i` | - | - |
| `0x02` | `undefined` | none | none | $(1, 9)$ | - | - |
| `0x03` | symbol | `name` | none | $(1, \ell)$ | - | the name is not reserved |
| `0x04` | negation | none | `expr` | $(1, 0)$ | - | - |
| `0x05` | power | none | base, exponent (`expr`) | $(1, 0)$ | - | - |
| `0x06` | sum | `n: uint`, `n - 1` operators | `n x expr` | $(1, n)$ | `n >= 2` | - |
| `0x07` | product | `n: uint`, `n - 1` operators | `n x expr` | $(1, n)$ | `n >= 2` | - |
| `0x08` | call `f(...)` of a registered function or a user function | `name` of the function, `n: uint` | `n x expr` | $(1, \ell)$ | - | a registered function has its number of arguments, 2 for `rootn` and 1 for each of the others; any other name is not built in |
| `0x09` | `piecewise` | none | `cond`, `expr` where it holds, `expr` where it does not | $(1, 0)$ | - | - |
| `0x0A` | `derivative` | `name` of the variable | the function, the order (`expr`) | $(1, \ell)$ | - | the name is not reserved |
| `0x0B` | `substitute` | `n: uint`, `n x name` | the target, then the `n` bound values in the order of the names (`expr`) | $(1, \ell)$ | `n >= 1`; no name repeats | no name is reserved |
| `0x0C` | `root` | none | the polynomial, the index (`expr`) | $(1, 0)$ | - | - |
| `0x0D` | `croot` | none | the polynomial, the index (`expr`) | $(1, 0)$ | - | - |
| `0x0E` | truth value | truth byte | none | $(1, 1)$ | - | - |
| `0x0F` | text | number of its bytes: `uint`, the bytes | none | $(1, 8 + b)$ | UTF-8 | - |
| `0x10` | list | `n: uint` | `n x expr` | $(1, 8)$ | - | - |
| `0x11` | tuple | `n: uint` | `n x expr` | $(1, 8)$ | - | - |
| `0x12` | record | `n: uint`, `n x name` | the `n` values in the order of the names (`expr`) | $(1, 8 + \ell)$ | no name repeats | - |
| `0x13` | map | `n: uint`, `n` [keys](#maps-0x48-and-typed-keys) | the `n` values in the order of the keys (`expr`) | $(1, 8 + k)$ | no key repeats | - |
| `0x14` | `true` or `false` as a condition | truth byte | none | $(1, 0)$ | - | - |
| `0x15` | comparison | relation code | left side, right side (`expr`) | $(1, 1)$ | - | - |
| `0x16` | property | property code | the operand (`expr`) | $(1, 1)$ | - | - |
| `0x17` | `defined` | none | the operand (`expr`) | $(1, 0)$ | - | - |
| `0x18` | `not` | none | `cond` | $(1, 0)$ | - | - |
| `0x19` | `and` | `n: uint` | `n x cond` | $(1, 0)$ | `n >= 2` | - |
| `0x1A` | `or` | `n: uint` | `n x cond` | $(1, 0)$ | `n >= 2` | - |
| `0x1B` | an expression as a statement | none | `prog` | $(1, 0)$ | - | - |
| `0x1C` | `let` | `name` | `prog` | $(1, \ell)$ | - | the name is not reserved |
| `0x1D` | local `fn` | `name`, mode, `n: uint`, `n x name` of the parameters | the body: `expr` or `block`, as the mode says | $(1 + n, 8 + \ell)$ | the parameters differ from each other and from the name | the name is not built in; no parameter is reserved |
| `0x1E` | `for` | `name` of the variable | the source (`prog`), `block` | $(1, \ell)$ | - | the name is not reserved |
| `0x1F` | `return` | none | `prog` | $(1, 0)$ | the last statement of its block | - |
| `0x20` | `if` | none | `branch`, `block` where it holds, `block` where it does not | $(1, 0)$ | the last statement of its block | - |
| `0x21` | `call f(...)` | `name` of the function, `n: uint` | `n x prog` | $(1, \ell)$ | - | the name is not built in |
| `0x22` | command | the name of the command, `n: uint`, `n` operands | `prog` for each operand that is a value | $(1 + w, \ell)$ for $w$ words | the spelling of the name and of the words | a program may run the command with these operands |
| none | block | `n: uint` | `n x stmt` | $(1, 0)$ | `n >= 1` | - |

- **Codes of the fields.** A truth byte is `0x00` for false and `0x01` for true. The
  operators of a sum are `0x00` for `+` and `0x01` for `-`, and those of a product
  `0x00` for `*` and `0x01` for `/`. The mode is that of a user function, and an
  operand is `0x00` for a value or `0x01` and the `name` of a word. The codes of
  relations and properties are [those of the conditions](#codes-of-these-payloads) in
  terms.
- **One node for a chain.** The operands of a chain of additions and subtractions are
  the child nodes of one sum, and the operators stand between them: `a + b - c` is a
  sum of three operands and holds no negation. Products and quotients are written in
  the same way. Parentheses are not written, but a chain inside parentheses is a node
  of its own, so `(a + b) + c` and `a + b + c` are two trees.
- **Numbers.** A number is a decimal without a sign, written as its reduced fraction,
  so `1.50` and `1.5` have one encoding. A negative number is a negation.
- **Order of the source.** The names of a record and of a `substitute` and the keys of
  a map stand in the order of the source and are not sorted: another order is another
  tree. The values of records and maps have sorted keys all the same.
- **Literals.** `0x0E` to `0x13` are the literals that a term expression does not have.
  Where an expression can be one of them, so can the operands and the arguments below
  it, also those of `piecewise`, `derivative`, `substitute`, `root` and `croot`.
- **Commands.** The name of a command is written as a string: an identifier and then
  any number of parts of a hyphen and at least one letter, digit or underscore. Its
  operands stand in the order of the source. A value is a child node, and a word is an
  identifier in the own data, which no condition compares with the built-in or the
  reserved names. Which commands a program may run, with how many operands and with
  which words at which position, is an open table, which the [syntax
  contract](../syntax/contract.md#commands-that-a-program-may-run) states. A further
  command changes no bytes.
- **The built-in names are a part of this format.** They are the 38 names of the [five
  categories](../program/contract.md#definition-rules-and-built-in-shadowing-prohibitions)
  that a user function cannot have, and the reserved ones among them are `pi`, `i` and
  `undefined`. A release that adds a built-in name would turn valid encodings into
  invalid ones, so it changes this format.
- **Every tree that meets these conditions is accepted.** Decoding does not ask whether
  some text compiles to it. The word `true` as the condition of an `if` is both a
  condition and an expression in the grammar, so `0x14` and `0x0E` are both accepted
  there, as two values with two encodings; and a symbol named `true` may stand anywhere
  in a block, although in the text of a program the word is a literal outside the body of
  an `Immediate` function. The number of arguments of a user function is not checked
  either, in a call or in a stage.

### Random streams (`0x4D`)

The fields of a `random-stream` and their limits are stated in [its
contract](../random-stream/contract.md#canonical-display-and-wire-encoding). The code
of the algorithm is written although this release has one algorithm only, since the byte
keeps room for others. Decoding does not check that the key belongs to the path: the
seed is not a part of the value.

### Numerical values (`0x40` to `0x43`)

A numerical value writes every field that its type compares, in this order; a
fraction is a signed numerator followed by its denominator, in lowest terms:

| Kind | Fields in wire order |
| --- | --- |
| `precision` (`0x40`) | bits, rounding mode, absolute tolerance, relative tolerance, initial guard bits, maximum guard bits, maximum iterations |
| `real-ball` (`0x41`) | lower and upper endpoint, guarantee, requested bits, working bits, bits of the ball, method |
| `complex-ball` (`0x42`) | lower and upper endpoint of the real part and then of the imaginary part, guarantee, requested bits, working bits, bits of the real and of the imaginary ball, method |
| `rounded-real` (`0x43`) | value, rounding mode, bits, relation |

- **Bits of a ball.** A ball keeps the precision that its endpoints were rounded
  to, which differs from the working bits when evaluation returns an enclosure
  that the caller bound; `RealBall::bits` reads it, so it is encoded.
- **Conditions checked while the fields are read.** The bits of a `precision` and
  of a `rounded-real` and the requested bits of a ball are positive. The lower
  endpoint of a ball, in each part of a `complex-ball`, is at most the upper one,
  where a `complex-ball` reads all four endpoints before it compares those of a
  part, and its working bits are at least its requested bits.
- **Conditions checked last.** The tolerances of a `precision` are not negative and
  not both zero, and its initial guard is at most its maximum guard. The bits of a
  ball are positive and its endpoints are representable in them. A `rounded-real` is
  representable in its bits, and its relation is one that its rounding mode can
  give: a zero is always equal, since the exponent has no lower bound; `Down`
  never gives a greater value and `Up` never a smaller one; `TowardZero` never
  moves away from zero and `AwayFromZero` never towards it; `NearestEven` allows
  every relation.
- **Read and not rounded.** Decoding takes the fields as they are: it rounds no
  endpoint and gives no option a default first, as the public constructors of these
  types do. Whether a number is representable in $b$ bits follows from its parts:
  the denominator is a power of two, and the numerator without the zero bits at its
  end has at most $b$ bits. Comparing two endpoints multiplies them, which is
  charged as work and has no limit on the bits of the products. So decoding needs no
  wider integers and no more storage than the value has: a ball of 64 bits with the
  endpoints $\frac12$ and 1 decodes under a `max_integer_bits` of 64, and a
  `precision` with the tolerances 0 and $\frac12$ needs its own cost, $(3, 11)$.

### Assumption scopes (`0x4F`)

- An `assumption-scope` encodes its entry count and then the entries in strictly
  ascending UTF-8 order of their names, each a name followed by its class mask
  as one byte.
- **Only 26 masks exist.** A mask arises by intersecting the masks of the
  [nine properties](../assumptions/contract.md#six-class-partition-and-properties)
  and their complements, so it is one of 1 to 8, 10, 11, 16, 20, 21, 24, 30 to
  33, 40, 42, 43, 48, 52, 53, 56 and 62. Every other byte, `0` (a contradiction)
  and `63` (no assumption) among them, fails with `FaultKind::InvalidEncoding`.

### Erased polynomials (`0x4E`) and algebraic numbers

- `polynomial` (`0x4E`) encodes the parent coefficient-ring domain header (one
  of the five base scalar rings of `ErasedPolynomial`), the variable
  identifier, and the sparse nonzero `(degree, coefficient)` pairs in strictly
  ascending degree order. Zero coefficients or duplicate/unsorted degrees fail
  with `FaultKind::InvalidEncoding`.
  - **Ring headers.** The rationals and the integers write nothing after the ring
    code. A prime field and a residue ring write the modulus, which is at least 1
    for a residue ring; modulo 1 only the zero polynomial exists. A number field
    writes its minimal polynomial and its optional embedding, the fields of
    [`number-field`](#fields-of-the-kinds). The name of its generator is always `a`
    and is not written.
  - **Coefficients.** A rational coefficient is a `frac` and an integer one an
    `int`. A residue modulo $m$ is written as its least nonnegative representative,
    an unsigned integer below $m$. An element of a number field is written as its
    canonical remainder: a count and its `(degree, coefficient)` pairs in the
    generator, as in [`field-element`](#fields-of-the-kinds).
  - **Variable-name storage accounting for erased polynomials.** In the value
    layer and wire decoder (`0x4E`), an `ErasedPolynomial` charges the variable
    name UTF-8 byte length `l` for both zero polynomials (`(1, 4 + l)` plus
    the parent ring header cost) and constant polynomials (plus the parent ring
    header cost), matching positive-degree polynomials and preserving an
    `O(cost)` upper bound on wire length. The header costs nothing for the
    rationals and the integers, and otherwise what the
    [value contract](../value/contract.md#heterogeneous-polynomial-erasure-erasedpolynomial)
    says. Bare univariate polynomial storage
    (`PolynomialRing::storage` in the polynomials component) remains `(1, 4)`
    for the zero polynomial and is untouched.
- `real-algebraic` (`0x10`) and `complex-algebraic` (`0x11`) encode only their
  canonical identity (minimal polynomial and canonical root index), never
  transient isolating intervals or root boxes.
  - **Root index of a `complex-algebraic`.** The index on the wire always counts
    all roots of the minimal polynomial in ascending `(Re, Im)` order. The library
    keeps the index among the real roots for a real value, so the encoder converts
    it to the index among all roots and the decoder converts it back; written
    unconverted, the real root of $x^3 - 2$ and one of its non-real roots would
    share an encoding.
  - **Isolating data.** Decoding isolates the root again, and the interval or box
    that it finds may differ from the one of the encoded value. Its endpoints are
    part of the storage cost, so the cost of the decoded value may differ from
    that of the encoded one, and decoding charges the former. The same holds for
    an algebraic number inside a `complex-roots`, `real-set` or `relation`
    payload. The endpoints of `roots` are part of the value: they are encoded, and
    decoding checks them.
- `algebraic-constant` (`0x19`) and `complex-algebraic-constant` (`0x1A`) write
  the same two fields and are one term node each. The index counts the real roots
  for `0x19` and all roots for `0x1A`, which holds non-real roots only. A root that
  the library writes in closed form is neither kind: every root of degree 1 or 2,
  every real root of a binomial $x^n + c$, and the principal root of a binomial
  with positive $c$ (index $n - 1$).

### Payload layouts of terms, algebra, roots and sets

This section fixes the payload bytes of 36 kinds: `term` (`0x00`) and the forms
of a term other than a number (`0x18` to `0x22`), the results made of terms
(`0x01`, `0x02`, `0x06`, `0x0A`, `0x0F`), the results of the algebra (`0x03`,
`0x07` to `0x09`, `0x0B` to `0x0E`), the lists of roots (`0x04`, `0x05`, `0x12`),
the algebraic numbers (`0x10`, `0x11`), `real-set` (`0x13`), `relation` (`0x14`),
the number fields and their elements (`0x15`, `0x16`), and `truth` and `evidence`
(`0x23`, `0x24`). The [common rules](#common-rules-of-the-payloads) do not bind the
containers and iterators of [part 2](#formal-specification-partition) and the kinds of
part 3: a value inside one of these is written with its tag and, when its kind has one,
its length, but without the version byte; the function of a `Map` or a `Filter` has no
tag either. The [syntax of functions and
programs](#syntax-of-functions-and-programs) follows rules 2 to 5 and 7. What rule 4
says of a term node holds for a node of the syntax too: every count, number and name of
the node stands before its first child node.

Below, `uint` is an unsigned integer, `int` a signed one, `frac` a signed
numerator followed by its denominator in lowest terms, and `name` an identifier,
all as in [carrier primitives](#carrier-primitives-and-version-byte). `node` is
a [term node](#term-nodes), `value` and `cond` are nodes of the two classes, and
`scope` is an [assumption scope](#assumption-scopes-0x4f). `n: uint, n x name`
is a count and then that many names. `[...]` marks an
[optional field](#codes-of-these-payloads).

`poly` is a polynomial in the variable whose name the payload has written before:
`n: uint, n x (degree: uint, coefficient: frac)`. `ring` is the fields of
`multivariate-ring`, and `mpoly` a polynomial in its variables:
`n: uint, n x (m: uint, m x (index: uint, exponent: uint), coefficient: frac)`,
where an index is the position of a variable in the ring, from 0. `set` is the
fields of `real-set`. `real` and `complex` are the fields of `real-algebraic` and
`complex-algebraic`.

#### Common rules of the payloads

1. **Length of the payload.** The kinds that the specification calls structured
   write the length of their payload in bytes as a `uint` between the tag and
   the payload: `01 <tag> <length> <payload>`. `query` writes its truth and
   evidence codes and `relation` its completeness code between the tag and the
   length. The other kinds of [part 1](#formal-specification-partition) have no
   length; in this section these are `constant`, `symbol`, `algebraic-constant`,
   `complex-algebraic-constant`, `real-algebraic`, `complex-algebraic`, `truth`
   and `evidence`. A payload that ends before its last field, or has bytes after
   it, is not canonical.
2. **Own data first, then the parts.** The fields of one kind are in one fixed
   order. The data that are not parts, such as names, orders and codes, come
   first, and then the parts, each complete before the next. An entry of a table
   keeps its number and its part together, as the exponent and the coefficient
   of a series.
3. **Nested values have no length and no version.** A nested term begins with a
   byte that names its shape. A part whose type the kind already fixes, such as
   a scope or the polynomial of an algebraic number, begins with its first
   field.
4. **A count stands directly before its table**, and so does the option byte of
   an optional part. Both follow the parts that come earlier and are not
   collected at the front of the payload, so a kind with several tables writes
   each count with its own table. A [term node](#term-nodes) has one table only,
   its child nodes, and writes the count and every number and name that goes
   with a child before the first child.
5. **Order.** Where the order belongs to the value, as for the arguments of a
   call, or is the canonical order of a term, as for the factors of a product,
   the parts are written in the order in which the value holds them, and
   decoding compares it last. Where the parts have a key, as the names of a
   scope, the bindings of a substitution, the degrees of a polynomial and the
   exponents of a series, the keys are strictly ascending, and reading checks
   it. Names are ordered by their UTF-8 bytes. In the
   [syntax of functions and programs](#syntax-of-functions-and-programs) the fields of
   a `record`, the entries of a `map` and the bindings of a `substitute` have the order
   of the source, which belongs to the tree. They are written in it, and reading only
   checks that no key repeats.
6. **A name that all parts share is written once**, before the first part that
   uses it. A polynomial in that name is then a count and its nonzero
   `(degree, coefficient)` pairs in strictly ascending order of the degree, with
   the rules of [`0x4E`](#erased-polynomials-0x4e-and-algebraic-numbers); a
   polynomial in several shared names writes the exponents of a term as pairs of
   a variable index and a positive exponent.
7. **Nothing that follows from other fields is written**: no storage cost, no
   depth, no isolating data, no second copy of a scope. A rational root in `roots`
   has no polynomial, which its equal endpoints show, so no option byte is written.
   The endpoints of `roots` do not follow from its other fields and are written.

   **A field with only one possible value is not written** either: the name of the
   generator of a number field, which is always `a`, and the completeness of
   `roots` and `complex-roots`, which is always `Complete`. Should a release add
   another completeness to these two kinds, the code becomes a
   [later addition](#codes-of-these-payloads) with the default `Complete`, and
   today's bytes stay valid. This is about fields, not about the entries of a
   table: a monic `poly` or `mpoly` writes its leading coefficient 1 like every
   other coefficient.

   **A field that other fields fix only in special cases is always written**: the
   index 0 of a rational `real-algebraic`, the denominator 1 of a
   `rational-function` that is 0, the count 0 of the factors after a leading
   coefficient 0, or the second number 0 of a `root-count` whose first is 0.

   Some fields are written although other fields always fix them:

   - the truth value of a `query`, which its evidence fixes. The specification puts
     it in front of the length;
   - the number of arguments of a `call`, which the registry fixes for every
     function. So a payload can be read without the registry;
   - the kinds of the operands of a command in the
     [syntax](#syntax-of-functions-and-programs) of a program, and for many commands
     also their number, which the table of the commands fixes. So a payload can be read
     without this table;
   - the option byte of the residual of a `relation`, which its completeness fixes.
     So a payload can be read without the codes in front of its length;
   - in `complex-roots` the index of every root and, for every root whose polynomial
     has an earlier entry, also the polynomial and the multiplicity: the different
     polynomials and their multiplicities fix the whole list. It is written in full
     so that a short payload never stands for a long list, whose cost would be known
     only after all roots have been isolated, and so that every number in it has the
     fields of rule 8 and can be read by itself.

   Whether these fields agree with the others is
   [checked last](#checks-of-these-payloads).
8. **A nested algebraic number** has the fields of `real-algebraic` or
   `complex-algebraic`, without a tag.
9. **Decoding checks what a value says of its own fields, not what it was
   computed from.** It checks the conditions that the type of the value states
   of its own fields. The lists under
   [checks of these payloads](#checks-of-these-payloads) name them for each
   kind, and a condition that they do not name is not checked. Decoding does not
   check that a quotient belongs to some division, that the cofactors of a
   `gcdex` can belong to its gcd, for which they would have no common factor or,
   for the gcd 0, both be 0, or that a `series` is the one of its source. Nor does
   it check that no term of the remainder of a `multivariate-division` is divisible
   by the leading monomial of a divisor: the divisors are no fields of the value. A
   `divrem`, a `gcdex` and a `multivariate-division` do not record their operands,
   and repeating a computation would tie old encodings to the present algorithm. A
   receiver that needs the claim checked stores the value as a `VerifiableResult`.

The reference encoding
(`cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:docs/domains/cross-cutting/stable-encoding/contract.md`)
has layouts for rationals, univariate polynomials, matrices, strings and lists
only, so the layouts of this section are new. Rule 3 is taken from its lists.
This section differs from the reference in two points. The length of rule 1 is
added because the specification reads the payload of these kinds as one byte
sequence. The factor 2 of the bound on the length becomes
[3](#length-of-these-encodings), since a sum writes the coefficient 1 and the
constant 0, which its storage cost does not count.

#### Term nodes

A `node` is its shape byte, the own data of the shape, and its child nodes in
the order of the table. The shape byte is the wire tag of the kind that has this
shape, so terms need no second table of codes; the [syntax of functions and
programs](#syntax-of-functions-and-programs) has its own. A node of shape `0x22` is a
condition and every other node is a value; the table states which class each
child has, and a byte outside `0x17..=0x22` or of the other class is not
canonical.

| Shape | Own data | Child nodes |
| --- | --- | --- |
| `0x17` number | `frac` | none |
| `0x18` named constant | constant code | none |
| `0x19` real algebraic constant | `degree: uint, n: uint, n x (uint, frac), index: uint` | none |
| `0x1A` complex algebraic constant | as `0x19` | none |
| `0x1B` symbol | `name` | none |
| `0x1C` call of a registered function | `name` of the function, `n: uint` | `n` arguments (`value`), `n >= 1` |
| `0x1D` piecewise | none | `cond`, `value` where it holds, `value` where it does not |
| `0x1E` derivative | head code `0x00`, `name` of the variable, `order: uint`, `order >= 1` | the function (`value`) |
| `0x1E` substitution | head code `0x01`, `n: uint`, `n x name` strictly ascending, `n >= 1` | the target (`value`), then the `n` bound values (`value`) in the order of the names |
| `0x1F` power | exponent: `int` | the base (`value`) |
| `0x20` product | coefficient: `frac`, `n: uint` | `n` factors (`value`), `n >= 1` |
| `0x21` sum | constant: `frac`, `n: uint`, `n x frac` coefficients | the `n` cores (`value`) in the order of the coefficients, `n >= 1` |
| `0x22` `false`, `true` | form code `0x00`, `0x01` | none |
| `0x22` comparison | form code `0x02`, relation code | left side, right side (`value`) |
| `0x22` property | form code `0x03`, property code | the operand (`value`) |
| `0x22` `defined` | form code `0x04` | the operand (`value`) |
| `0x22` `not` | form code `0x05` | the operand (`cond`) |
| `0x22` `and`, `or` | form code `0x06`, `0x07`, `n: uint` | `n` operands (`cond`), `n >= 2` |

- **Algebraic constants.** `degree` is at least 1. The `n` pairs are the nonzero
  coefficients of the monic minimal polynomial below the leading one, in
  strictly ascending order of the degree and all below `degree`. The leading
  coefficient 1 is not written.
- **Product and sum.** The coefficient of a product and the constant of a sum
  are always written, also when they are 1 and 0, and so is every coefficient of
  a sum. The coefficients come before all cores, so the own data of a node are
  contiguous.
- **Formal calls.** The library holds the variable of a derivative and the names
  of a substitution as symbol nodes, and the order as a number node. They are
  written as a name and a `uint`, since no other node can stand there; their
  depth and storage cost still count.
- **Function names.** A call writes the name of the function and the number of
  its arguments, although the registry fixes this number for every function. The
  name is what identifies a function and what the storage cost counts, and the
  bytes can be read without the registry.

#### Codes of these payloads

These codes follow the rules of the [payload code tables](#payload-code-tables):
they are never renumbered or reused, new variants follow the assigned ones, and
an unassigned code fails with `FaultKind::InvalidEncoding`.

| Field | Assigned codes |
| --- | --- |
| Head of a formal call (`0x1E`) | `0x00 derivative`, `0x01 substitute` |
| Form of a condition (`0x22`) | `0x00 false`, `0x01 true`, `0x02` comparison, `0x03` property, `0x04 defined`, `0x05 not`, `0x06 and`, `0x07 or` |
| Relation of a comparison (`0x22`) | `0x00` `==`, `0x01` `!=`, `0x02` `<`, `0x03` `<=`, `0x04` `>`, `0x05` `>=` |
| Property (`0x22`) | `0x00 complex`, `0x01 real`, `0x02 integer`, `0x03 positive`, `0x04 negative`, `0x05 nonnegative`, `0x06 nonpositive`, `0x07 zero`, `0x08 nonzero` |
| Endpoint of an interval (`0x13`, `0x14`) | `0x00` $-\infty$, `0x01` finite and not in the interval (open), `0x02` finite and in the interval (closed), `0x03` $+\infty$; `0x01` and `0x02` are followed by the number (`real`) |
| Monomial order (`0x0B` to `0x0E`) | `0x00 Lex`, `0x01 GradedLex`, `0x02 GradedReverseLex`, `0x03 Block`, followed by the number of variables in its first block (`uint`) |
| Optional field | `0x00` absent, `0x01` present and followed by the field |

**Later additions.** A new shape or kind takes an unassigned tag, a new head or
form the next code of its table. Fields that are added to a kind with a length
stand after the last field of the payload, in the order in which they were added.
They are written up to the last one that does not have its default value, those
before it also when they have theirs, so the bytes of the values that exist today
stay the same and a reader knows which field it reads. An added field that is the
last one written and has its default value fails with
`FaultKind::InvalidEncoding`. The kinds without a length and the values nested in
a payload cannot grow in this way.

#### Fields of the kinds

| Kind | Bytes after the tag |
| --- | --- |
| `term` (`0x00`) | length, one `node` of either class |
| `divrem` (`0x01`) | length, quotient (`value`), remainder (`value`) |
| `gcdex` (`0x02`) | length, left cofactor (`value`), right cofactor (`value`), gcd (`value`) |
| `squarefree` (`0x03`) | length, `name`, leading coefficient (`frac`), `n: uint`, `n x (multiplicity: uint, factor (poly))` |
| `roots` (`0x04`) | length, `name`, `n: uint`, `n x (multiplicity: uint, lower: frac, upper: frac, defining polynomial (poly))`; the polynomial only where `lower` and `upper` differ |
| `root-count` (`0x05`) | length, number of distinct roots (`uint`), number with multiplicity (`uint`) |
| `function-value` (`0x06`) | length, term (`value`), condition (`cond`), `scope` |
| `factorization` (`0x07`) | as `squarefree` |
| `partial-fractions` (`0x08`) | length, `name`, polynomial part (`poly`), `n: uint`, `n x (power: uint, numerator (poly), base (poly))`, `k: uint`, `k x condition (poly)` |
| `rational-function` (`0x09`) | length, `name`, numerator (`poly`), denominator (`poly`), `k: uint`, `k x condition (poly)` |
| `query` (`0x0A`) | truth code, evidence code, length, `[condition (cond)]`, `scope` |
| `multivariate-ring` (`0x0B`) | length, `n: uint`, `n x name`, order code, size of the first block (`uint`) after the code `0x03` |
| `multivariate-polynomial` (`0x0C`) | length, `ring`, `mpoly` |
| `multivariate-division` (`0x0D`) | length, `ring`, `n: uint`, `n x quotient (mpoly)`, remainder (`mpoly`) |
| `multivariate-factorization` (`0x0E`) | length, `ring`, leading coefficient (`frac`), `n: uint`, `n x (multiplicity: uint, factor (mpoly))` |
| `series` (`0x0F`) | length, `name` of the variable, `order: uint`, the three fields of the source `function-value`, center (`value`), `[n: uint, n x (exponent: int, coefficient (value))]`, condition (`cond`) |
| `real-algebraic` (`0x10`) | the own data of `0x19` |
| `complex-algebraic` (`0x11`) | the own data of `0x1A` |
| `complex-roots` (`0x12`) | length, `name`, `n: uint`, `n x (multiplicity: uint, root (complex))` |
| `real-set` (`0x13`) | length, `n: uint`, `n x (lower endpoint, upper endpoint)` |
| `relation` (`0x14`) | completeness code, length, `name`, solutions (`set`), domain (`set`), `[residual (cond)]` |
| `number-field` (`0x15`) | length, `degree: uint`, `n: uint`, `n x (degree: uint, coefficient: frac)`, embedding code, `index: uint` after the code `0x01` |
| `field-element` (`0x16`) | length, the fields of `number-field`, `n: uint`, `n x (degree: uint, coefficient: frac)` |
| `constant` (`0x18`), `algebraic-constant` (`0x19`), `complex-algebraic-constant` (`0x1A`), `symbol` (`0x1B`) | the own data of the shape with this byte |
| `call` (`0x1C`), `piecewise` (`0x1D`), `formal-call` (`0x1E`), `power` (`0x1F`), `product` (`0x20`), `sum` (`0x21`), `condition` (`0x22`) | length, the own data and the child nodes of the shape with this byte |
| `truth` (`0x23`), `evidence` (`0x24`) | the code of the [shared range](#shared-result-enum-code-ranges) |

- **The shape byte appears once.** In the kinds `0x18` to `0x22` the tag is the
  shape byte of the outermost node, which is not repeated. A `term` writes it,
  since its tag does not say which shape follows. A `term` that is the number 2
  and a `number` 2 are values of two kinds and have two encodings.
- **`scope`** is the entry count, then for each entry its name and its class
  mask, as the payload of [`0x4F`](#assumption-scopes-0x4f).
- **`series`.** The optional field is absent for an unevaluated expansion; an
  evaluated one without coefficients writes the count 0. The exponents are
  strictly ascending and less than the order, and may be negative. The expansion
  always carries the scope of its source, so its scope is not written a second
  time, although its storage cost counts both.
- **Root index.** The index of `0x10` and `0x19` counts the real roots, that of
  `0x11` and `0x1A` all roots, as stated for the
  [algebraic numbers](#erased-polynomials-0x4e-and-algebraic-numbers).
- **Number fields.** The fields of `number-field` are those of the header of a
  [`polynomial`](#erased-polynomials-0x4e-and-algebraic-numbers) over a number
  field: the monic minimal polynomial, whose leading coefficient 1 is not
  written, as in `0x19`, and the embedding, whose index counts all roots of the
  polynomial in ascending `(Re, Im)` order. A field may have no embedding. The
  generator is called `a` whatever the variable was in which the polynomial was
  factored (see "Fixed generator and canonical remainder convention" under
  [number fields](../numbers/contract.md#number-fields)). The name is not
  written, so two fields that were made from the same polynomial in variables of
  different names have the same encoding. The second table of a `field-element` is
  its canonical remainder, a polynomial in `a` of a degree below that of the
  field; the element 0 has the count 0.
- **Shared names.** The `name` is that of the variable of the polynomials, of the
  polynomial whose roots are listed, or of the relation. The names of a ring stand
  in the order of its variables, which belongs to the value, as does the order of
  the quotients, which is that of the divisors. A ring may have no variables.
- **Terms of an `mpoly`** stand in strictly ascending monomial order of the ring,
  so the leading term is the last one. The pairs of a term have strictly ascending
  indices; a constant term has none.
- **Orders.** `Block` with a first block of 0 or of all variables orders monomials
  as `GradedReverseLex` does. The three are different values and have different
  encodings.
- **Endpoints.** The code says whether an endpoint is open, so no spelling exists
  for a closed infinite endpoint. A number that ends one interval and begins the
  next is written twice.
- **`complex-roots`.** The index counts all roots of the polynomial, as in `0x11`,
  also for a real root, for which the library holds the index among the real roots.
  Since the list holds all roots of each polynomial in ascending order, the index
  is the number of earlier entries with the same polynomial, and encoding isolates
  nothing.
- **`roots`.** The defining polynomial is the one that the value holds. It is
  square-free and need not be irreducible, and two roots of one source may have
  different ones.
- **Rational values.** In `0x10` and `0x11` a rational number $q$ is the root of
  $x - q$ with the index 0: `01 10 01 FF 01 FF FF 01 01 FF 02 FF FF` is
  $\frac{1}{2}$, and `01 10 01 FF FF FF` is 0, whose polynomial $x$ has no lower
  coefficient.

#### Checks of these payloads

Decoding goes through a payload from left to right, with an explicit stack of open
nodes, and stops at the first check that fails; only step 5 leaves a failure to a later
step. Inside another value, a payload with a length that fails with `InvalidEncoding` in
step 3 or 4 ends only its own reading, as [stated
below](#a-payload-inside-another-value). The kinds without a length skip steps 1, 2 and
4, and add their cost in step 6 only.

1. The length is compared with `max_input_bytes` (`InputBytes`), and then with
   the bytes that are left (`InvalidEncoding`).
2. The least cost of a value, $(1, 1)$, is compared with `max_nodes` and
   `max_storage_bytes`, so that a payload under a limit of 0 fails with that
   limit, also when it is malformed.
3. For each node: the shape byte and its class; the own data in wire order; the
   depth of the node against `max_depth`; then the storage cost of the node
   without its children is added, and the sum is compared with `max_nodes` and
   then with `max_storage_bytes`. The depth is here the level of the node, 1 for
   the outermost one, and one more for a formal call, whose symbol and number
   nodes lie one level below it. A child is read only after its parent has
   passed these checks, so deep nesting ends at the limit. A scope adds $(1, 8)$
   after its count and $(1, \ell + 1)$ after each whole entry, its name of $\ell$
   bytes and its mask. A series adds $\ell$ bytes after the name of its variable,
   and $(1, 16)$ after the exponent of each coefficient has been read and compared
   with the order and with the exponent before it. A query adds $(1, 1)$ at its
   start. The scope that a series does not repeat is added again after the last
   field. Costs come from the formulas of the component contracts. A number field
   adds the cost of its leading term after the degree, that of each lower term and
   of the addition that joins it after the pair, and $(1, \lvert j \rvert + 4)$
   after an embedding index $j$. A `field-element` adds $(1, 4)$ at its start, then
   the field, then each term of the element after its pair; the element 0 adds
   $(1, 4)$ after its count, and an element that is a nonzero constant adds the one
   byte of the name `a` after its pair. The other
   kinds add their fields as [stated below](#cost-of-the-algebra-roots-and-sets).
4. Bytes that are left in the payload after its last field fail with
   `InvalidEncoding`.
5. The value is [validated again](#receiving-checks-limits-and-error-mapping).
   Its nodes are rebuilt by the constructors of the library, a node after its
   children and otherwise in wire order. As soon as the outermost node of a term
   is rebuilt, and before the next term of the payload begins, the term is compared
   with the fields that were read. A canonical term consists of canonical terms, so
   this one pass over the term finds a difference at any node. The minimal
   polynomial of an algebraic number is factored when its degree is at least 2, and
   then the root is isolated. That of a number field is factored whatever its degree,
   and no root is isolated: an embedding index only has to be below the degree. A
   polynomial of degree 1 is irreducible and opens no frame. Validating can need more
   than the value itself: rebuilding $x + y$ needs a `max_exponent` of at least 1
   ([TRM-R02](../terms/contract.md#trm-r02)).
   - The bytes alone decide which nodes are rebuilt and compared and in which
     order, and the first step that fails decides the outcome. So a larger limit
     never turns a rejected input into one that exceeds a limit.
   - An exceeded limit, that of the work included, fails with `ResourceLimit` at
     once.
   - `Cancelled` and `DeadlineExceeded` are returned at once, here as in every
     step. So is `FaultKind::Internal`: it reports a defect of the library,
     which no input is meant to reach, and is not turned into `InvalidEncoding`.
   - Any other fault of a constructor, a term that differs from the one that was
     read, a reducible polynomial, an index that names no root and an embedding
     index that is not below the degree end step 5. Nothing else is validated
     again, and step 7 reports the failure. A limit that only the skipped rest
     would exceed is not reached; one that a node of the differing term exceeds is.
   - Comparing every node as soon as it is built would read its children again at
     each level above them, since a charge must not depend on [pointer
     identity](../../conventions/public-api.md#8-determinism). Comparing whole terms
     reads each node once.
6. The storage cost of the decoded value and trailing bytes after the payload
   are checked. A number that step 5 rejected has no isolating data and counts
   with the fields that were read.
7. The conditions that are checked last, listed below, decide whether the
   library can hold the value.

Encoding makes the checks of steps 1 to 3 on the value in the same order, so it
needs the length of the payload before it writes the payload. Only the bits of an
algebraic number that is a rational other than 0 are compared [before these
steps](#order-of-checks-and-charges).

**Limits of single fields.**

A field is read by its primitive, which checks the spelling and the limit, and
only then the conditions on it are checked, such as its least value, its order
among other fields or the form of a name. The numerator and the denominator of a
fraction are two such fields. Each condition that is checked while reading is
checked as soon as the last field that it needs has been read, after the limits of
this field and before the cost that the field completes is added.

| Field | Bound | `LimitField` |
| --- | --- | --- |
| Numerators and denominators | `max_integer_bits` bits | `IntegerBits` |
| Degree and root index of an algebraic number, degree and embedding index of a number field, degrees of their lower coefficients and of an element | `min(max_exponent, 2^63 - 1)` | `Exponent` |
| Magnitude of the exponent of a power, order of a derivative | `min(max_exponent, 2^63 - 1)` | `Exponent` |
| Order of a derivative, after the row above: its bits, since it is a number node | `max_integer_bits` | `IntegerBits` |
| Order of a series, magnitude of the exponents of its coefficients | `min(max_exponent, floor((2^63 - 1) / 8))` | `Exponent` |
| Degrees of a `poly`, multiplicities, powers, the two numbers of a `root-count` | `min(max_exponent, 2^63 - 1)` | `Exponent` |
| Exponents of an `mpoly`, and after each pair the total degree of the term so far | `min(max_exponent, 2^32 - 1)` | `Exponent` |
| Index of a variable, size of the first block | `max_nodes` | `Nodes` |
| Bytes of a name | `max_input_bytes` | `InputBytes` |
| Count of lower coefficients of `0x19` and `0x1A`, nested or not | `max_input_bytes` | `InputBytes` |
| Count of lower coefficients of `0x10`, `0x11`, `0x15` and `0x16`; every other count | the nodes that `max_nodes` leaves after the cost added so far | `Nodes` |

- Every counted item other than a coefficient of `0x19` or `0x1A` costs at least
  one node, so a count beyond the nodes that are left could not succeed. It is
  compared before anything is allocated for the items. No list is allocated by
  its declared count: the items are stored as they are read, so an input of a few
  bytes that declares many items allocates nothing for them.
- The library holds a term of an `mpoly` with one exponent for each variable of the
  ring. When the count of the pairs of a term has been read, and before this form is
  allocated, one unit is charged for each variable, so the product of the number of
  terms and the number of variables is bounded by `max_work`.
- An algebraic constant holds its minimal polynomial with all $d + 1$
  coefficients. Their cost, at least $8 (d + 1)$ bytes, is compared with
  `max_storage_bytes` before the dense form is allocated, so a large degree with
  few coefficients allocates nothing.
- **Depth.** A number, a constant and a symbol have depth 1 and every other node
  one more than its deepest child, the symbol and number nodes of a formal call
  included. The depth of a value with several terms is the largest of theirs; a
  scope adds none. A `relation` has the depth of its residual, or 0 without one.
  Every other kind of this section without a term has depth 0.

**Checked where the field is read**, with `InvalidEncoding`, besides the [conditions
of the algebra, roots and sets](#conditions-of-the-algebra-roots-and-sets): the
spelling of every primitive; unassigned codes; a shape byte outside the table or of
the wrong class; a count below the minimum of its shape; the ascending order of the
names of a scope or a substitution, of the degrees of a minimal polynomial, and of
the exponents of a series; a minimal polynomial of degree 0, and in it a lower
degree that is not below the degree or a lower coefficient of 0, which is rejected
when its numerator has been read, without reading the denominator; a mask that is
none of the 26; the order 0 of a derivative; an exponent of a series that is not
less than its order; an embedding code other than `0x00` and `0x01`; and in the
element of a number field a degree that is not above the one before it or not below
the degree of the field, which is compared with its limit first, and a coefficient
0, which is rejected when its numerator has been read, without reading the
denominator. The coefficients of a product and of a sum may be 0, as in the
canonical term $0 \cdot x^{-1}$.

**Checked last**, after every limit that decoding reaches (step 5 says where it
stops), also with `InvalidEncoding`:

- the conditions listed in the [next
  subsection](#conditions-of-the-algebra-roots-and-sets) for the results of the
  algebra, the roots, the sets and the relations;
- the fields of a node that its constructor does not give back. The constructors
  return the canonical term, so operands out of order, like terms that are not
  collected, a product inside a product, a sum inside a sum, a coefficient that
  the constructor would merge, the exponent 1, a double negation, a `piecewise`
  with a literal condition and every other spelling that is not canonical show
  as a term that differs from the one that was read;
- a symbol, a variable, a bound name or a name of a scope that is `pi`, `i` or
  `undefined`, also in the scope of a `function-value`, a `query` or a `series`;
- a function name that the registry does not hold, a wrong number of arguments,
  and arguments that the constructor of the call rejects;
- a reducible minimal polynomial, also of a number field, an index that names no
  root of the kind, an embedding index that is not below the degree of the field,
  and an algebraic constant that the library writes in closed form;
- a part of a `divrem` or a `gcdex` that is neither a number nor an expanded
  polynomial, two parts in different variables, and a gcd that is neither monic
  nor 0;
- the literal condition `false` in a `function-value`, a `query` or a `series`;
- a center of a `series` with a free symbol, and a coefficient that is the
  number 0 or a product with the coefficient 0, such as the zero witness
  $0 \cdot y^{-1}$;
- a `query` whose truth value is not the one that its evidence establishes.

Two of these conditions need a definition or a reason:

- **Expanded polynomials.** An expanded polynomial in $v$ is a term that
  `PolynomialRing::to_term` returns for a polynomial of positive degree: the
  symbol $v$, a power of $v$ with a positive exponent, a product of a
  coefficient and one of these two, or a sum whose cores are all of these two
  forms. It is monic when its term of the highest degree has the coefficient 1,
  and the only monic number is 1. The library makes both results from
  polynomials in one variable, and the type of a `gcdex` states that its gcd is
  monic or 0. The check reads the shapes and computes nothing, so it has no
  limit of its own.
- **The condition of a query.** `QueryAnswer` states that its condition is the
  domain condition of the expression that was asked about, and the domain
  condition of a `function-value` is never `false`. Its constructor does not
  check this, but no operation of the library makes a query with the condition
  `false`.

So a payload whose fields cannot be read is rejected where reading stops, or, when it
has a length and stands inside another value, [after the rest of the
input](#a-payload-inside-another-value). A payload that can be read but is not the
payload of a value is rejected after every limit that decoding reaches.

##### A payload inside another value

The length says where the bytes after a payload begin. When a value of a kind with a
length stands inside a container or a stage and its payload cannot be read to its end,
decoding goes on after the payload: what follows is read, validated and charged, and can
fail first. When the whole input has passed, decoding fails with `InvalidEncoding`. A
limit that the payload exceeds before it stops ends the decoding at once, and so does a
failure in the codes or the length in front of the payload. The nodes of such a payload
are not validated again. For what follows, it counts with

- the cost of what was read, at least $(1, 1)$. When a count that is compared with the
  nodes that are left has been read, the payload has at least the nodes that were used
  before the count plus the count, also when fewer items follow. A count of $d \geq 1$
  digits that breaks off or ends in a zero digit stands for $255^{d - 1}$, the least
  number with $d$ digits;
- the largest depth of the nodes that were read, or 0 without one.

The nodes and the bytes of a value inside another one are compared together with the
cost of everything that was read before it. A payload with a length compares them [while
its fields are read](#checks-of-these-payloads), and so does a `polynomial`; a
`real-algebraic` and a `complex-algebraic` compare the count of their lower coefficients
with the nodes that are left, and an `assumption-scope` the count of its entries. So
`Nodes` or `StorageBytes` can be reported there before the limit of a later field or of
the depth, and before a limit of validating the value again, although the value by
itself would stay within these two limits: decoding
`[true, true, sin(sin(2^100))]` with `max_nodes` 4 and `max_integer_bits` 64 fails with
`Nodes`, while the last element alone fails with `IntegerBits`.

#### Cost of the algebra, roots and sets

The results of the algebra, the lists of roots, the sets and the relations add their
cost field by field. What a field adds is added when the field has been read and its
[conditions](#conditions-of-the-algebra-roots-and-sets) have been checked, and before
the next field, such as a count, is read:

- **Names.** `roots` and `complex-roots` add $(1, \ell)$ after their name and
  `relation` $(1, \ell + 8)$. A ring adds $(1, \ell)$ after each of its names, and a
  `multivariate-ring` also $(1, 1)$ after its order and the size of the first block.
  `squarefree`, `factorization`, `partial-fractions` and `rational-function` add
  nothing after their name, which their polynomials count. When `squarefree` or
  `factorization` has no factor, and when all three parts of `partial-fractions` are
  empty, $(0, \ell)$ is added after the last count.
- **Numbers.** A leading coefficient and each endpoint $q$ of `roots` add
  $(1, \mathrm{rb}(q))$, a multiplicity and a power $m$ add
  $(1, \lvert m \rvert + 4)$, and the two numbers $d$ and $w$ of a `root-count`
  together $(1, \lvert d \rvert + \lvert w \rvert + 8)$ after the second one.
- **Polynomials.** A `poly` and an `mpoly` add $(1, 4)$ after a count of 0. In every
  other one each term adds its cost after its coefficient, with the addition that
  joins it to the term before; in an `mpoly` each pair has added its share of this
  cost after its exponent. The only term of a nonzero constant also adds the bytes of
  the name, or of all names of the ring. The polynomial 0 adds no name here, unlike
  the 0 of a [`polynomial`](#erased-polynomials-0x4e-and-algebraic-numbers)
  (`0x4E`). The polynomials of `roots` and those of algebraic numbers count without a
  name.
- **Sets.** A set and an interval add $(1, 4)$ at their start, and an endpoint
  $(1, 4)$ after its code.
- **Nested algebraic numbers.** Such a number adds its
  [cost](../real-roots/contract.md#resource-bounds) without the isolating data when
  its last field has been read, in `complex-roots` also without the bits of its index,
  since the library may hold a smaller one.

Step 6 compares the cost of the whole value; a value that step 5 rejected counts with
what was added here.

#### Conditions of the algebra, roots and sets

For every `poly` and `mpoly`, reading checks that the degrees or the monomials
ascend strictly, that no coefficient is 0, which is rejected when its numerator has
been read, without reading the denominator, and that the pairs of a monomial have
ascending indices below the number of variables and exponents of at least 1. A
*monic* polynomial has 1 as its last coefficient, so it is not 0. Multiplicities and
powers are at least 1.

The [rule for the conditions of single fields](#checks-of-these-payloads) decides when
a condition is checked while reading: after the limits of the last field that it needs
and before the cost that this field adds. For a monomial and its place in the order
this field is the last exponent, or the count of the pairs when that is 0, so the
coefficient has not been read. A condition on a whole polynomial needs the last
coefficient, or the count of the terms when that is 0: that it is monic, that it is
not 0, that it is 1, that it has a least degree, and that its degree is above that of
an earlier one. So a polynomial 0 in the place of a monic one is rejected before its
$(1, 4)$ is added.

A name has the form of an identifier when it is read; that it is not a reserved one
is the first condition that is checked last. The conditions checked last belong to
step 5, in the order given here, except for two of `relation`, and the first one that
fails ends the step. Whether a condition is computed depends on the bytes only and
never on a limit. The *canonical order* of polynomials compares the degrees and then
the coefficients from the constant term upwards, an absent one counting as 0. Two
polynomials are different when their fields are.

| Kind | Checked while reading | Checked last, in this order | Left to the receiver |
| --- | --- | --- | --- |
| `squarefree` | every factor is monic and of degree at least 1; the multiplicities ascend strictly; the leading coefficient 0 has no factor | the product of all factors is square-free, that is, every factor is square-free and no two have a common factor | the degree of the whole product, which may exceed `max_exponent` |
| `factorization` | as `squarefree`, but the multiplicities have no order | for each factor: it comes after the one before in the canonical order; factoring it gives this factor alone | as `squarefree` |
| `partial-fractions` | every numerator is not 0 and of a smaller degree than its base; every base and every condition is monic and of degree at least 1 | for each term: its base comes after that of the term before, or is the same and the power is larger; a base that differs from the one before is irreducible. The conditions ascend strictly in the canonical order. Every base divides a condition | conditions that no base needs |
| `rational-function` | the denominator is monic; it is 1 when the numerator is 0; every condition is monic and of degree at least 1 | numerator and denominator have no common factor; the conditions ascend strictly in the canonical order; every root of the denominator is a root of a condition | conditions that the denominator does not need, which cancelled factors leave behind |
| `multivariate-ring` | the first block has at most as many variables as the ring | no name is reserved and none occurs twice | - |
| `multivariate-polynomial` | - | the ring | - |
| `multivariate-division` | - | the ring | whether a term of the remainder is divisible by the leading monomial of a divisor |
| `multivariate-factorization` | every factor is monic and of total degree at least 1; the leading coefficient 0 has no factor | the ring; then for each factor: it comes after the one before in ascending total degree and then in the order of the terms from the leading one down, by monomial, then by coefficient, a list that ends first coming first; factoring it gives this factor alone | as `squarefree` |
| `roots` | `lower` is at most `upper`; `lower` is greater than the `upper` of the root before; a polynomial is monic and of degree at least 2 | for each different polynomial, in the order of the first entries: it is square-free, which is tested once; then for each entry with this polynomial: neither endpoint is a root of it, and exactly one root lies between them. After all polynomials: every real root of a polynomial of the list is a root of the list | whether the roots of one polynomial have equal multiplicities, and whether a polynomial is irreducible, which the type does not claim |
| `root-count` | the second number is at least the first, and 0 when the first is 0 | - | - |
| `complex-roots` | the fields of each number, as in `0x11` | [the list is that of its polynomials](#the-list-of-complex-roots) | - |
| `real-set` | $+\infty$ is no lower and $-\infty$ no upper endpoint; $-\infty$ stands only in the first and $+\infty$ only in the last interval, all decided at the code of the endpoint; the fields of each number, as in `0x10` | for each interval: every endpoint names a root of an irreducible polynomial, which is factored for each endpoint anew; the lower endpoint is greater than the upper one of the interval before, or equal to it with both open; the lower endpoint is less than the upper one, or equal to it with both closed | - |
| `relation` | those of its two sets and of its residual, which is a node of the class `cond` | the two sets; the residual is canonical; the solutions lie in the domain; and in step 7, `Complete` exactly without a residual, and `Unsolved` only with an empty set of solutions | whether the residual has no symbol but the variable, whether it is a literal, and whether it and the sets follow from a source |

- **Roots of a denominator.** Every root of the denominator is a root of a
  condition exactly when dividing it by its common factors with the conditions,
  one condition after the other and each as often as it goes, leaves 1. The
  condition need not be the denominator itself: the derivative of
  $\frac{1}{x - 1}$ has the denominator $(x - 1)^2$ and the condition $x - 1$. The
  constructor `RationalFunction::from_polynomials` always adds the denominator to
  the conditions, so comparing its result with the fields would reject such a
  value.
- **Complete lists.** The completeness `Complete` is not written, so decoding does
  not fill it in where the list itself contradicts it: a list with
  $\sqrt 2$ as a root of $x^2 - 2$ and without $-\sqrt 2$ is that of no
  polynomial. The check counts the real roots of the least common multiple of all
  polynomials of the list and of $x - r$ for each rational root $r$, and compares
  their number with that of the entries. A list of rational roots only needs no
  check.

##### The list of complex roots

The boxes of the roots are not written, and the type asks for boxes that are
pairwise disjoint. Isolating each root by itself would not give this for roots of
different polynomials. Decoding therefore makes the list again:

1. The number of entries is the sum of the degrees of the different polynomials of
   the list. In any other list a root is missing or an entry names no further root,
   and nothing is factored or isolated for it.
2. The different polynomials, in the order of their first entries, are irreducible.
   The multiplicity of a polynomial is that of its first entry.
3. The polynomials, sorted in the canonical order and with their multiplicities,
   take the place of the factorization in `isolate_complex_roots`: the roots of
   each are isolated, the boxes of different polynomials are separated, and the
   roots are sorted by real and then imaginary part, by the same code.
4. The result has, entry by entry, the polynomial, the index and the multiplicity
   that were read. This decides the order, the indices, the equal multiplicities
   of the roots of one polynomial and that no root is missing.

The decoded value has the boxes of this list and is charged for them in step 6,
after they have been separated. The boxes and the cost are those that
`isolate_complex_roots` gives for the product of the polynomials with their
multiplicities.

##### Limits of validating these kinds again

Every step needs `Work`. Beyond it:

| Computation | Kinds | Limits |
| --- | --- | --- |
| Comparing two fractions or two polynomials, for `roots` already while reading | all with an order or endpoints | `IntegerBits`, for the products of numerators and denominators |
| Products, common factors, square-free test | `0x03`, `0x04`, `0x08`, `0x09` | `IntegerBits`, `Exponent`, `Nodes`, `StorageBytes`; one frame (`Frames`) when both polynomials have a positive degree |
| Factorization in one variable | `0x07`, `0x08`, `0x12`, `0x13`, `0x14` | the same, with one frame from degree 2 on |
| Factorization in several variables | `0x0E` | the same, and its frames may be nested |
| Counting and isolating roots, comparing algebraic numbers | `0x04`, `0x12`, `0x13`, `0x14` | the same |
| The set of the solutions outside the domain | `0x14` | the same |
| Rebuilding the residual | `0x14` | those of the constructors of terms, `Depth` among them |

A factorization that gives up without an answer does not show that a polynomial is
irreducible, so the value is rejected as one with a reducible polynomial, also for
`0x0E`.

#### One spelling for each value

1. Every primitive has one spelling for each value and says where it ends. The
   shape byte, the codes and the counts say which field comes next. So a byte
   string can be read as fields in at most one way, and the fields, written
   again, give the same bytes.
2. The value is accepted only when the nodes that the constructors return have
   the fields that were read, and when every other part passes its checks. The
   encoding of the accepted value is therefore the byte string that was read.
3. The fields are a function of the canonical form that a value holds. Equal
   values have the same canonical form, so they have the same encoding, whatever
   the order in which they were built. Isolating data, which can differ between
   two copies of one number, are not written.
4. Different values have different fields, since the fields determine the value:
   the constructors rebuild it from them, and what is not written follows from
   what is.

**The canonical form of terms is a part of this format.** Decoding accepts a
node only when its constructor returns the same node. A constructor that
simplified a term which it keeps today, such as $\sin(\pi/6)$, or that wrote one
more algebraic constant in closed form would turn valid encodings into invalid
ones. Such a change needs another version byte or a reader for the older form.

#### Length of these encodings

Let $\lvert x \rvert$ be the bit length of $x$, $\ell$ the bytes of a name and
$\mathrm{rb}(q) = \lvert n \rvert + \lvert d \rvert + 3$ the bytes that a
rational $q = n/d$ costs.

- A `uint` $x$ takes at most $\lceil \lvert x \rvert / 7 \rceil + 1$ bytes,
  since $255 \ge 2^7$: at most $\lvert x \rvert + 1$, and at most 10 for a
  degree, an index or an exponent, which is below $2^{63}$. A `frac` $q$ takes
  at most $\mathrm{rb}(q)$ bytes, and a `name` at most $2 \ell + 1$.
- A node that costs $(N, B)$ in total takes at most $3 (N + B) - 2$ bytes. For a
  leaf this follows from the first item: a symbol takes at most
  $2 \ell + 2 \le 3 (1 + \ell) - 2$. In an algebraic constant a lower
  coefficient $c$ takes at most $10 + \mathrm{rb}(c)$ bytes with its degree and
  costs $\mathrm{rb}(c) + 4 \ge 9$; the shape byte, the degree, the count and
  the index $j$ take at most $22 + \lvert j \rvert$ bytes, and the rest of the
  constant costs at least $17 + \lvert j \rvert$. In every other shape the bound
  of each child leaves 2 bytes over, which pay for its share of the count and
  part of its coefficient, and the node itself and its operators pay for the
  rest. The tightest case is a sum of $m \ge 2$ cores with the constant 0 and
  all coefficients 1: with $v$ for the bytes of the count, the shape byte and
  the own data take $5 + v + 5 m$ bytes, the node costs $(1, 4 (m - 1))$, and
  the bound reads $16 + v \le 9 m$, with equality at $m = 2$, where $v = 2$.
- A scope and the other fields of a result take at most 3 times their cost. The
  order of a series, at most 9 bytes, and its option byte have no cost of their
  own; the second scope, which is counted and not written, covers them. The
  fields of `0x10` and `0x11` take at most 3 times the cost of the number, since
  every pair is a term of the minimal polynomial and the index is less than the
  degree.
- The fields of `0x15` take at most the cost of the field, and those of `0x16` at
  most twice the cost of the element: a pair takes at most
  $\lvert k \rvert + 1 + \mathrm{rb}(c)$ bytes, which the cost of its term
  covers, and the cost of the additions and of the leading term covers the
  degree, the counts and the embedding.
- A pair of a `poly` takes at most as many bytes as its term costs in nodes and
  bytes, without the name, and the count of $n$ pairs at most $n + 1$ bytes, less
  than the $6 n$ that the coefficients cost at least. So a `poly` takes at most
  twice its cost without the bytes of the name. The same holds for an `mpoly`: a
  pair with the exponent 1 takes at most 12 bytes and costs at least $(2, 5)$, and
  one with a larger exponent $e$ takes at most $11 + \lvert e \rvert$ bytes and
  costs at least $(4, 13 + \lvert e \rvert)$.
  The name of $\ell$ bytes, which takes at most $2 \ell + 1 \le 3 \ell$ bytes, is
  charged at least once in every kind. Multiplicities, powers and fractions take
  fewer bytes than they cost. A `multivariate-ring` of $n$ variables takes at most
  $2 \sum \ell_i + 2 n + 3 + \lvert n \rvert$ bytes and costs
  $(n + 1, \sum \ell_i + 1)$; in the other multivariate kinds, whose cost of the
  ring is $(n, \sum \ell_i)$, this is at most 3 bytes more than 3 times that cost,
  which the polynomials and fractions beside it cover. An endpoint takes one byte
  and its number. The completeness code of a `relation`, which stands before the
  length, and its option byte are covered by the cost $(1, \ell + 8)$ of its
  header.

The version, the tag and the length take at most 12 bytes, the length being
below $2^{64}$. **Every encoding of this section therefore has at most
$3 (N + B) + 12$ bytes for a value that costs $(N, B)$.**

#### Examples

Every line is a complete encoding; $(N, B)$ is the storage cost, which for
`real-algebraic`, `complex-algebraic` and `complex-roots`, and for a set with an
irrational endpoint, depends on isolating data.

| Kind | Value | Bytes | Cost |
| --- | --- | --- | --- |
| `term` | the symbol $x$ | `01 00 04 FF 1B 01 FF 78` | $(1, 1)$ |
| `divrem` | $x^2 + 1$ divided by $x$: quotient $x$, remainder 1 | `01 01 0A FF 1B 01 FF 78 17 00 01 FF 01 FF` | $(2, 6)$ |
| `gcdex` | $x$ and $x + 1$: cofactors $-1$ and 1, gcd 1 | `01 02 12 FF 17 01 01 FF 01 FF 17 00 01 FF 01 FF 17 00 01 FF 01 FF` | $(3, 15)$ |
| `squarefree` | $2 (x + 1) x^2$: multiplicity 1 for $x + 1$, 2 for $x$ | `01 03 26 FF 01 FF 78 00 02 FF 01 FF 02 FF 01 FF 02 FF FF 00 01 FF 01 FF 01 FF 00 01 FF 01 FF 02 FF 01 FF 01 FF 00 01 FF 01 FF` | $(11, 46)$ |
| `roots` | $x^2 (x^2 - 2)$: $-\sqrt 2$ in $(-2, -1)$, 0 twice, $\sqrt 2$ in $(1, 2)$ | `01 04 45 FF 01 FF 78 03 FF 01 FF 01 02 FF 01 FF 01 01 FF 01 FF 02 FF FF 01 02 FF 01 FF 02 FF 00 01 FF 01 FF 02 FF 00 FF 01 FF 00 FF 01 FF 01 FF 00 01 FF 01 FF 00 02 FF 01 FF 02 FF FF 01 02 FF 01 FF 02 FF 00 01 FF 01 FF` | $(24, 105)$ |
| `root-count` | 2 distinct roots, 3 with multiplicity | `01 05 04 FF 02 FF 03 FF` | $(1, 12)$ |
| `function-value` | `log(x)` where `x != 0`, with $x$ positive | `01 06 1E FF 1C 03 FF 6C 6F 67 01 FF 1B 01 FF 78 22 02 01 1B 01 FF 78 17 00 FF 01 FF 01 FF 01 FF 78 0A` | $(7, 29)$ |
| `factorization` | $3 (x - 1)^2 (x + 1)$ | `01 07 2C FF 01 FF 78 00 03 FF 01 FF 02 FF 02 FF 02 FF FF 01 01 FF 01 FF 01 FF 00 01 FF 01 FF 01 FF 02 FF FF 00 01 FF 01 FF 01 FF 00 01 FF 01 FF` | $(13, 55)$ |
| `partial-fractions` | $x + \frac{1}{(x - 1)^2}$ with the condition $x - 1$ | `01 08 38 FF 01 FF 78 01 FF 01 FF 00 01 FF 01 FF 01 FF 02 FF 01 FF FF 00 01 FF 01 FF 02 FF FF 01 01 FF 01 FF 01 FF 00 01 FF 01 FF 01 FF 02 FF FF 01 01 FF 01 FF 01 FF 00 01 FF 01 FF` | $(15, 60)$ |
| `rational-function` | $\frac{x^2 - 1}{x - 1}$: $x + 1$ over 1 with the condition $x - 1$ | `01 09 2B FF 01 FF 78 02 FF FF 00 01 FF 01 FF 01 FF 00 01 FF 01 FF 01 FF FF 00 01 FF 01 FF 01 FF 02 FF FF 01 01 FF 01 FF 01 FF 00 01 FF 01 FF` | $(11, 44)$ |
| `rational-function` | 0: the numerator 0 over 1 without a condition | `01 09 0D FF 01 FF 78 FF 01 FF FF 00 01 FF 01 FF FF` | $(2, 10)$ |
| `query` | true and proved, no condition, with $x$ positive | `01 0A 11 20 07 FF 00 01 FF 01 FF 78 0A` | $(3, 11)$ |
| `query` | unknown, with the condition `x != 0` and an empty scope | `01 0A 12 23 0E FF 01 22 02 01 1B 01 FF 78 17 00 FF 01 FF FF` | $(5, 20)$ |
| `multivariate-ring` | $x$, $y$ with `block(1)` | `01 0B 0B FF 02 FF 01 FF 78 01 FF 79 03 01 FF` | $(3, 3)$ |
| `multivariate-ring` | no variables, `lex` | `01 0B 02 FF FF 00` | $(1, 1)$ |
| `multivariate-polynomial` | $x y^2 + 2$ in $x$, $y$ with `grevlex` | `01 0C 1F FF 02 FF 01 FF 78 01 FF 79 02 02 FF FF 00 02 FF 01 FF 02 FF FF 01 FF 01 FF 02 FF 00 01 FF 01 FF` | $(11, 37)$ |
| `multivariate-division` | $x y + 1$ divided by $x$ with `lex`: quotient $y$, remainder 1 | `01 0D 20 FF 02 FF 01 FF 78 01 FF 79 00 01 FF 01 FF 01 FF 01 FF 01 FF 00 01 FF 01 FF 01 FF FF 00 01 FF 01 FF` | $(6, 19)$ |
| `multivariate-factorization` | $2 x^2 (x + y)$ with `lex` | `01 0E 37 FF 02 FF 01 FF 78 01 FF 79 00 00 02 FF 01 FF 02 FF 02 FF 01 FF 01 FF FF 01 FF 00 01 FF 01 FF 01 FF 02 FF 01 FF 01 FF 01 FF 00 01 FF 01 FF 01 FF FF 01 FF 00 01 FF 01 FF` | $(15, 53)$ |
| `series` | `exp(x)` at 0 to order 2: $1 + x$, condition `true` | `01 0F 2F FF 01 FF 78 02 FF 1C 03 FF 65 78 70 01 FF 1B 01 FF 78 22 01 FF 17 00 FF 01 FF 01 02 FF 00 FF 17 00 01 FF 01 FF 00 01 FF 17 00 01 FF 01 FF 22 01` | $(11, 79)$ |
| `real-algebraic` | $\sqrt{2}$: $x^2 - 2$, index 1 | `01 10 02 FF 01 FF FF 01 02 FF 01 FF 01 FF` | - |
| `complex-algebraic` | the real root of $x^3 - 2$, index 2 of all roots | `01 11 03 FF 01 FF FF 01 02 FF 01 FF 02 FF` | - |
| `complex-roots` | $x^2 (x^2 + 1)$: $-i$, 0 twice, $i$ | `01 12 26 FF 01 FF 78 03 FF 01 FF 02 FF 01 FF FF 00 01 FF 01 FF FF 02 FF 01 FF FF FF 01 FF 02 FF 01 FF FF 00 01 FF 01 FF 01 FF` | - |
| `real-set` | $[0, 1) \cup (2, +\infty)$ | `01 13 20 FF 02 FF 02 01 FF FF FF 01 01 FF 01 FF FF 01 01 FF 01 FF FF 01 01 FF 01 FF FF 01 02 FF 01 FF FF 03` | $(13, 55)$ |
| `relation` | `or(x > 0, sin(x) > 0)`: solutions $(0, +\infty)$, domain $\mathbb{R}$, partial with the residual `sin(x) > 0` | `01 14 31 24 FF 01 FF 78 01 FF 01 01 FF FF FF 03 01 FF 00 03 01 22 02 04 1C 03 FF 73 69 6E 01 FF 1B 01 FF 78 17 00 FF 01 FF` | $(15, 66)$ |
| `number-field` | $\mathbb{Q}(\sqrt 2)$: $x^2 - 2$ with the embedding 1, the root $\sqrt 2$ | `01 15 0D FF 02 FF 01 FF FF 01 02 FF 01 FF 01 01 FF` | $(8, 35)$ |
| `number-field` | $x^2 + 1$ without an embedding | `01 15 0B FF 02 FF 01 FF FF 00 01 FF 01 FF 00` | $(7, 29)$ |
| `field-element` | $1 + a$ in $\mathbb{Q}(\sqrt 2)$ as above | `01 16 1C FF 02 FF 01 FF FF 01 02 FF 01 FF 01 01 FF 02 FF FF 00 01 FF 01 FF 01 FF 00 01 FF 01 FF` | $(14, 58)$ |
| `constant` | $\pi$ | `01 18 00` | $(1, 2)$ |
| `algebraic-constant` | the real root of $x^3 - x - 1$ | `01 19 03 FF 02 FF FF 01 01 FF 01 FF 01 FF 01 01 FF 01 FF FF` | $(1, 43)$ |
| `complex-algebraic-constant` | root 1 of $x^3 - x - 1$ | `01 1A 03 FF 02 FF FF 01 01 FF 01 FF 01 FF 01 01 FF 01 FF 01 FF` | $(1, 45)$ |
| `symbol` | $x$ | `01 1B 01 FF 78` | $(1, 1)$ |
| `call` | `sin(x)` | `01 1C 0B FF 03 FF 73 69 6E 01 FF 1B 01 FF 78` | $(2, 8)$ |
| `piecewise` | `piecewise(x > 0, x, 0)` | `01 1D 15 FF 22 02 04 1B 01 FF 78 17 00 FF 01 FF 1B 01 FF 78 17 00 FF 01 FF` | $(6, 36)$ |
| `formal-call` | `derivative(sin(x), x, 2)` | `01 1E 12 FF 00 01 FF 78 02 FF 1C 03 FF 73 69 6E 01 FF 1B 01 FF 78` | $(5, 37)$ |
| `formal-call` | `substitute(y, x = 1)` | `01 1E 10 FF 01 01 FF 01 FF 78 1B 01 FF 79 17 00 01 FF 01 FF` | $(4, 29)$ |
| `power` | $x^{-2}$ | `01 1F 07 FF 01 02 FF 1B 01 FF 78` | $(2, 11)$ |
| `product` | $2 x y$ | `01 20 0F FF 00 02 FF 01 FF 02 FF 1B 01 FF 78 1B 01 FF 79` | $(3, 16)$ |
| `sum` | $3 + x + 2 y$ | `01 21 19 FF 00 03 FF 01 FF 02 FF 00 01 FF 01 FF 00 02 FF 01 FF 1B 01 FF 78 1B 01 FF 79` | $(3, 26)$ |
| `condition` | `and(x > 0, is_integer(x))` | `01 22 16 FF 06 02 FF 22 02 04 1B 01 FF 78 17 00 FF 01 FF 22 03 02 1B 01 FF 78` | $(6, 36)$ |
| `truth` | unknown | `01 23 12` | $(1, 1)$ |
| `evidence` | proved | `01 24 20` | $(1, 1)$ |

The payload of the `sum` reads as follows: `00 03 FF 01 FF` is the constant 3;
`02 FF` the count; `00 01 FF 01 FF` and `00 02 FF 01 FF` the coefficients 1 and
2; `1B 01 FF 78` and `1B 01 FF 79` the cores $x$ and $y$. Its length is `19 FF`,
25 bytes. If the two coefficients and the two cores are exchanged, the fields
can still be read, but the constructor returns the cores in the order $x$, $y$
again, so the input fails with `InvalidEncoding`.

In the first row of `number-field` and in that of `field-element` the minimal
polynomial $x^2 - 2$ costs $(1, 6)$ for $-2$, $(5, 20)$ for $x^2$ and
$(1, 4)$ for the addition, the embedding $(1, 5)$; the element costs $(5, 19)$ and
the pair of the two $(1, 4)$.

#### Rejected inputs

The limits are the default ones unless the table names another. The fields of
the first four rows can be read, so these inputs are rejected last.

| Bytes | Other limits | Result | Reason |
| --- | --- | --- | --- |
| `01 01 0E FF 18 00 1C 03 FF 73 69 6E 01 FF 1B 01 FF 78` | - | `InvalidEncoding` | a `divrem` with the quotient $\pi$ and the remainder $\sin x$ |
| `01 02 14 FF 1B 01 FF 78 1B 01 FF 78 20 00 02 FF 01 FF 01 FF 1B 01 FF 78` | - | `InvalidEncoding` | a `gcdex` with the gcd $2 x$ |
| `01 0A 12 23 04 FF 01 22 00 FF` | - | `InvalidEncoding` | a `query` with the condition `false` |
| `01 06 0D FF 1B 01 FF 78 22 01 01 FF 02 FF 70 69 0A` | - | `InvalidEncoding` | a scope with the name `pi` |
| `01 18 05` | `max_depth` 0 | `InvalidEncoding` | the code is read before the depth is checked |
| `01 1B 01 FF 31` | `max_depth` 0 | `InvalidEncoding` | the name `1` is read before the depth is checked |
| `01 18 00` | `max_depth` 0 | `ResourceLimit(Depth)` | $\pi$ has depth 1 |
| `01 10 02 FF 01 FF 9B 13 FF 01 02 FF 01 FF FF` | - | `ResourceLimit(Exponent)` | the degree 5000 of a lower coefficient exceeds 4096 before it is compared with the degree 2 |
| `01 15 0B FF 02 FF 01 FF FF 01 01 FF 01 FF 00` | - | `InvalidEncoding` | $x^2 - 1$ is reducible, rejected last |
| `01 15 0B FF 02 FF 01 FF FF 01 01 FF 01 FF 00` | `max_frames` 0 | `ResourceLimit(Frames)` | the same input: the polynomial is factored before the value is judged |
| `01 15 0D FF 02 FF 01 FF FF 01 02 FF 01 FF 01 02 FF` | - | `InvalidEncoding` | the embedding 2 in a field of degree 2, rejected last |
| `01 15 0E FF 02 FF 01 FF FF 01 02 FF 01 FF 01 9B 13 FF` | - | `ResourceLimit(Exponent)` | the embedding 5000 exceeds 4096 before it is compared with the degree |
| `01 15 0B FF 02 FF 01 FF FF 01 02 FF 01 FF 02` | - | `InvalidEncoding` | `0x02` is no embedding code |
| `01 16 16 FF 02 FF 01 FF FF 01 02 FF 01 FF 01 01 FF 01 FF 02 FF 00 01 FF 01 FF` | - | `InvalidEncoding` | the element $a^2$ in a field of degree 2, rejected when its degree is read |
| `01 16 14 FF 02 FF 01 FF FF 01 02 FF 01 FF 01 01 FF 01 FF FF 00 FF 04 FF` | `max_integer_bits` 2 | `InvalidEncoding` | the element has the coefficient 0, rejected before the 3 bits of its denominator 4 are read |
| `01 00 19 FF 21 00 FF 01 FF 02 FF 00 01 FF 01 FF 00 01 FF 01 FF 1B 01 FF 78 1B 01 FF 79` | `max_nodes` 2, `max_exponent` 0 | `ResourceLimit(Nodes)` | $x + y$ costs $(3, 6)$, which is checked before it is rebuilt |
| `01 03 20 FF 01 FF 78 00 01 FF 01 FF 02 FF 01 FF 01 FF 01 FF 00 01 FF 01 FF 02 FF 01 FF 01 FF 00 01 FF 01 FF` | - | `InvalidEncoding` | a `squarefree` with the factor $x$ twice, for the multiplicities 1 and 2, rejected last |
| `01 03 14 FF 01 FF 78 00 FF 01 FF 01 FF 01 FF 01 FF 01 FF 00 01 FF 01 FF` | - | `InvalidEncoding` | a factor of the zero polynomial, rejected when the count is read |
| `01 03 14 FF 01 FF 78 00 FF 01 FF 01 FF 01 FF 01 FF 01 FF 00 01 FF 01 FF` | `max_nodes` 1 | `ResourceLimit(Nodes)` | the same input: the leading coefficient 0 has added its node, so no node is left for the count 1 |
| `01 07 1B FF 01 FF 78 00 01 FF 01 FF 01 FF 01 FF 02 FF FF 01 01 FF 01 FF 02 FF 00 01 FF 01 FF` | - | `InvalidEncoding` | a `factorization` with the factor $x^2 - 1$, rejected last |
| `01 07 1B FF 01 FF 78 00 01 FF 01 FF 01 FF 01 FF 02 FF FF 01 01 FF 01 FF 02 FF 00 01 FF 01 FF` | `max_frames` 0 | `ResourceLimit(Frames)` | the same input: the factor is factored before the value is judged |
| `01 08 20 FF 01 FF 78 FF 01 FF 01 FF 01 FF FF 00 01 FF 01 FF 02 FF FF 01 01 FF 01 FF 01 FF 00 01 FF 01 FF FF` | - | `InvalidEncoding` | $\frac{1}{x - 1}$ without the condition $x - 1$, rejected last |
| `01 09 20 FF 01 FF 78 01 FF 01 FF 00 01 FF 01 FF 01 FF 01 FF 00 01 FF 01 FF 01 FF 01 FF 01 FF 00 01 FF 01 FF` | - | `InvalidEncoding` | $\frac{x}{x}$ is not reduced, rejected last |
| `01 09 15 FF 01 FF 78 01 FF FF 00 01 FF 01 FF 01 FF 01 FF 00 01 FF 01 FF FF` | - | `InvalidEncoding` | $\frac{1}{x}$ without the condition $x$, rejected last |
| `01 09 06 FF 01 FF 78 FF FF FF` | `max_nodes` 1 | `InvalidEncoding` | the denominator 0 is not monic, rejected at its count, before its cost would exceed the limit |
| `01 09 13 FF 01 FF 78 01 FF FF 00 FF 04 FF 01 FF FF 00 01 FF 01 FF FF` | `max_integer_bits` 2 | `InvalidEncoding` | the numerator has the coefficient 0, rejected before the 3 bits of its denominator 4 are read |
| `01 0B 0B FF 02 FF 01 FF 78 01 FF 79 03 03 FF` | - | `InvalidEncoding` | a first block of 3 variables in a ring of 2 |
| `01 0B 09 FF 02 FF 01 FF 78 01 FF 78 00` | - | `InvalidEncoding` | the variable $x$ twice, rejected last |
| `01 0C 1F FF 02 FF 01 FF 78 01 FF 79 02 02 FF 02 FF FF 01 FF 01 FF 02 FF 00 01 FF 01 FF FF 00 02 FF 01 FF` | - | `InvalidEncoding` | the terms of $x y^2 + 2$ in descending order, rejected when the second one is read |
| `01 0C 0D FF 01 FF 01 FF 78 00 01 FF FF 00 FF 04 FF` | `max_integer_bits` 2 | `InvalidEncoding` | a constant polynomial in $x$ with the coefficient 0, rejected before its denominator 4 is read |
| `01 0D 19 FF 02 FF 01 FF 78 01 FF 79 00 01 FF 01 FF 01 FF 02 FF 01 FF 00 01 FF 01 FF FF` | - | `InvalidEncoding` | a quotient with the variable index 2 in a ring of 2 |
| `01 0E 1E FF 02 FF 01 FF 78 01 FF 79 00 00 01 FF 01 FF 01 FF 01 FF 01 FF 01 FF FF 02 FF 00 01 FF 01 FF` | - | `InvalidEncoding` | the factor $x^2$ with the multiplicity 1, rejected last |
| `01 04 20 FF 01 FF 78 01 FF 01 FF 00 01 FF 01 FF 00 02 FF 01 FF 02 FF FF 01 02 FF 01 FF 02 FF 00 01 FF 01 FF` | - | `InvalidEncoding` | $\sqrt 2$ without $-\sqrt 2$, rejected last |
| `01 04 1E FF 01 FF 78 01 FF 01 FF 00 FF 01 FF 00 FF 01 FF 02 FF FF 01 02 FF 01 FF 02 FF 00 01 FF 01 FF` | - | `InvalidEncoding` | the root 0 with equal endpoints and the bytes of a polynomial after them, which no field reads |
| `01 05 04 FF 03 FF 02 FF` | - | `InvalidEncoding` | 3 distinct roots among 2 |
| `01 05 06 FF 9B 13 FF 9B 13 FF` | - | `ResourceLimit(Exponent)` | 5000 roots exceed 4096 |
| `01 12 13 FF 01 FF 78 01 FF 01 FF 02 FF 01 FF FF 00 01 FF 01 FF 01 FF` | - | `InvalidEncoding` | $i$ without $-i$, rejected last |
| `01 12 13 FF 01 FF 78 01 FF 01 FF 02 FF 01 FF FF 00 01 FF 01 FF 01 FF` | `max_frames` 0 | `InvalidEncoding` | the same input: 1 entry for a polynomial of degree 2, so nothing is factored, rejected last |
| `01 13 2B FF 02 FF 02 01 FF FF FF 01 01 FF 01 FF FF 01 01 FF 01 FF FF 02 01 FF 01 FF FF 01 01 FF 01 FF FF 02 01 FF 01 FF FF 01 02 FF 01 FF FF` | - | `InvalidEncoding` | $[0, 1) \cup [1, 2]$ is one interval, rejected last |
| `01 13 04 FF 01 FF 03 03` | - | `InvalidEncoding` | $+\infty$ as a lower endpoint |
| `01 13 06 FF 02 FF 00 03 00 03` | `max_nodes` 3 | `InvalidEncoding` | $+\infty$ ends the first of two intervals, rejected at its code, before its cost would exceed the limit |
| `01 14 30 24 FF 01 FF 78 01 FF 01 01 FF FF FF 03 01 FF 00 03 01 22 02 04 1C 03 FF 73 69 6E 01 FF 1B 01 FF 78 17 00 FF 01 FF` | - | `InvalidEncoding` | the example above as `Complete` with its residual, rejected last |
| `01 14 30 09 FF 01 FF 78 01 FF 00 03 FF 00` | - | `InvalidEncoding` | the solutions $\mathbb{R}$ in an empty domain, rejected last |

### Wire length and storage cost

The wire length of a value is at most a constant times its storage cost plus a
constant for its fields of fixed width; for the kinds of the
[payload layouts](#payload-layouts-of-terms-algebra-roots-and-sets) the constants are
[3 and 12](#length-of-these-encodings). Two rules of the payloads make this hold:

- The multivariate kinds (`0x0C`, `0x0D`, `0x0E`) write the exponents of a term
  as pairs of a variable index and a positive exponent, never a full vector: the
  cost of a term counts its positive exponents only.
- A variable name that all parts of a value share is written once and charged at
  least once, also when no part has a term of positive degree.

## Content digests

- **Algorithm.** Content digests are 32-byte **SHA-256** (FIPS 180-4) digests
  computed strictly over the canonical data-value encoding bytes (`[0x01,
  <tag>, <body...>]`). Two values with equal canonical data encodings always
  produce identical digests, and decoding then re-encoding preserves the
  digest.
- **Expected digest.** The digest is not a part of the encoding. A receiver
  that was given a digest together with the bytes passes it to the decoder,
  which first decodes the bytes and then compares: canonical bytes with
  another digest fail with `FaultKind::VerificationFailure`, and bytes that do
  not decode keep the error of their decoding.
- **Dependency and build constraints.** SHA-256 is isolated behind the sole
  internal wrapper module `src/digest.rs` (crate-internal `pub(crate) mod digest`
  exposing `sha256` and `Sha256Hasher`, with no crate-root re-export), backed by
  the exact-pinned crate `sha2 = "=0.11.1"` with `default-features = false`:
  - Full `#![no_std]` library path; entire transitive closure licensed under
    `MIT OR Apache-2.0`.
  - Single-caller enforcement: the `guard` step of `cargo xtask check` rejects
    any non-test reference, import, path, macro token, or `extern crate` naming
    `sha2` outside `src/digest.rs`.
  - Zero runtime CPU feature probing or hardware SHA-256 backend symbols in
    compiled artifacts: host builds pass `--cfg sha2_backend="soft"` via
    `.cargo/config.toml` (compiling out all hardware SHA-256 backends and
    runtime probes), the `kalyx-symbols` step of `cargo xtask check` scans both
    `libkalyx*.rlib` and `libsha2-*.rlib` (in both `dev` and `release` profiles)
    to fail on any runtime CPU-probing (`cpufeatures`, `getauxval`,
    `elf_aux_info`, `sysctlbyname`, `hwcap`) or hardware backend (`aarch64_sha2`,
    `aarch64_sha3`, `x86_sha`, `x86_avx2`, `loongarch64_asm`, `riscv_zknh`)
    symbol, and bare-metal `aarch64-unknown-none` /
    `aarch64-unknown-none-softfloat` targets statically disable runtime probing
    without host `libc`.
  - Zero non-test `std` paths or disallowed runtime APIs (`std::thread`,
    `HashMap`, `HashSet`, `RandomState`, `SystemTime`, `thread_local!`,
    `catch_unwind`) in the target library code closure.
  - Adding `sha2 = "=0.11.1"` and its transitive closure to `Cargo.toml`,
    `Cargo.lock`, and `guard/crates.txt` is a dedicated reviewed dependency
    change; `src/digest.rs` is verified against NIST CAVP FIPS 180-4 SHA-256
    known-answer vectors and streaming chunk-equivalence tests.

### Digest dependency audit

The exact-pinned digest dependency `sha2 = { version = "=0.11.1", default-features = false }`
adds 9 registry packages to `Cargo.lock` and `guard/crates.txt` (8 compiled on
`x86_64-linux` and bare-metal `aarch64-unknown-none` /
`aarch64-unknown-none-softfloat` targets, where `libc` is excluded by `cfg`).
All 9 packages were audited against their locked `crates.io` sources and the
RustSec Advisory Database on `2026-12-18` (code-only `unsafe` counts exclude
comments and doc-tests):

| Package | Version | Source | License | Advisory check (`2026-12-18`) | `unsafe` in `src/` (code-only) | Runtime CPU detection |
| --- | --- | --- | --- | --- | --- | --- |
| `sha2` | `0.11.1` | `crates.io` | `MIT OR Apache-2.0` | None affecting `0.11.1` (`RUSTSEC-2021-0100` affected `0.9.7` only, patched `>= 0.9.8`) | 39 occurrences across 14 files: 37 in hardware/SIMD backends compiled out under `--cfg sha2_backend="soft"`, plus 2 bounded round-constant reads (`src/sha256/soft/unroll.rs:39-42` `K32` with `i < 64`, and `src/sha512/soft/unroll.rs:33-36` `K64` with `i < 80`) | Disabled at compile time in repository builds via `--cfg sha2_backend="soft"` in `.cargo/config.toml` |
| `block-buffer` | `0.12.3` | `crates.io` | `MIT OR Apache-2.0` | None | 25 occurrences in `src/lib.rs`, `src/read.rs`, `src/sealed.rs` (slice/pointer block-buffer framing) | None |
| `cfg-if` | `1.0.5` | `crates.io` | `MIT OR Apache-2.0` | None | None (0 occurrences) | None |
| `cpufeatures` | `0.3.2` | `crates.io` | `MIT OR Apache-2.0` | None | 6 occurrences in `src/aarch64.rs`, `src/loongarch64.rs`, `src/x86.rs` (OS/ISA probe helpers; `build.rs` inspects `rustc` target features) | Unused in repository builds under `--cfg sha2_backend="soft"` (and statically `false` on `target_os = "none"`) |
| `crypto-common` | `0.2.2` | `crates.io` | `MIT OR Apache-2.0` | None | None (0 occurrences) | None |
| `digest` | `0.11.3` | `crates.io` | `MIT OR Apache-2.0` | None | None (0 occurrences) | None |
| `hybrid-array` | `0.4.16` | `crates.io` | `MIT OR Apache-2.0` | None | 37 occurrences in `src/lib.rs`, `src/flatten.rs`, `src/from_fn.rs`, `src/sizes.rs`, `src/traits.rs` (fixed-length `no_std` array casts and initialization) | None |
| `libc` | `0.2.191` | `crates.io` | `MIT OR Apache-2.0` | None | 799 occurrences across 68 source files (OS FFI definitions; `build.rs` probes `rustc` version/target); pulled in by `cpufeatures` only on `aarch64` Linux/Android/Apple and `loongarch64` Linux targets, excluded on `x86_64-linux` and bare-metal `target_os = "none"` | None |
| `typenum` | `1.20.1` | `crates.io` | `MIT OR Apache-2.0` | None | None (0 occurrences) | None |

Verified build properties on the locked closure:

- Every package is fetched exclusively from `registry+https://github.com/rust-lang/crates.io-index`
  with exact versions and SHA-256 checksums pinned in `Cargo.lock` and crate
  names listed in `guard/crates.txt`.
- `.cargo/config.toml` sets `rustflags = ["--cfg", "sha2_backend=\"soft\""]` so
  repository builds (including tests, CI, and formal runs, which clear
  `RUSTFLAGS`) compile the pure-software SHA-256 path without hardware assembly
  backends or runtime CPU feature detection. Cargo ignores `build.rustflags`
  when `RUSTFLAGS`, `CARGO_ENCODED_RUSTFLAGS`, or `target.*.rustflags` is set,
  and downstream crates do not inherit `.cargo/config.toml` (which is excluded
  from the published package).
- Offline builds succeed across all 14 locked crates when sources are unpacked
  and verified with `cargo xtask formal vendor --out <dir>` and checked with
  `cargo check --lib --locked --offline` using the vendored directory-source
  `--config` overrides and an empty `CARGO_HOME`.
- Bare-metal `no_std` checks pass for `sha2` on both
  `aarch64-unknown-none` and `aarch64-unknown-none-softfloat`
  (`cargo check -p sha2 --locked --target aarch64-unknown-none` and
  `cargo check -p sha2 --locked --target aarch64-unknown-none-softfloat`,
  compiling the 8-crate closure without `libc`).

### Transitive closure verification

To reproduce the non-test `std` path export and disallowed runtime API scan
over the locked 9-crate `sha2` closure (`block-buffer`, `cfg-if`,
`cpufeatures`, `crypto-common`, `digest`, `hybrid-array`, `libc`, `sha2`,
`typenum`), unpack the locked sources with `cargo xtask formal vendor` and
inspect every `.rs` file outside `tests/`, `benches/`, `examples/`, and
`#[cfg(test)]` items:

```sh
cargo xtask formal vendor --out <vendor-dir>
python3 - <vendor-dir> <<'PY'
import os, pathlib, re, sys

vendor = pathlib.Path(sys.argv[1])
crates = [
    "block-buffer-0.12.3", "cfg-if-1.0.5", "cpufeatures-0.3.2",
    "crypto-common-0.2.2", "digest-0.11.3", "hybrid-array-0.4.16",
    "libc-0.2.191", "sha2-0.11.1", "typenum-1.20.1",
]
disallowed = re.compile(
    r"\b(?:std::thread|HashMap|HashSet|RandomState|SystemTime|catch_unwind)\b"
    r"|\bthread_local\s*!"
)
std_path = re.compile(r"\b(?:use\s+)?(?:::)?std::[A-Za-z0-9_:{}*,\s]+")
for crate in crates:
    for root, dirs, files in os.walk(vendor / crate):
        dirs[:] = sorted(d for d in dirs if d not in {"tests", "benches", "examples"})
        for fname in sorted(files):
            if not fname.endswith(".rs"):
                continue
            path = pathlib.Path(root) / fname
            text = path.read_text(encoding="utf-8")
            # Strip line comments and #[cfg(all(..., test, ...))] / #[cfg(test)] mod tests.
            lines = [ln for ln in text.splitlines() if not ln.lstrip().startswith("//")]
            body = "\n".join(lines)
            body = re.sub(r"#\[cfg\([^\n]*\btest\b[^\n]*\)\]\s*mod\s+\w+\s*\{[\s\S]*?\n\}", "", body)
            rel = path.relative_to(vendor).as_posix()
            for m in std_path.finditer(body):
                print("STD:", rel, " ".join(m.group(0).split()))
            for m in disallowed.finditer(body):
                print("DISALLOWED:", rel, m.group(0))
PY
```

Across the locked 9-crate closure, all compiled target library sources (`src/`,
516 files) report `0` non-test `std` paths and `0` disallowed runtime API hits
(`std::thread`, `HashMap`, `HashSet`, `RandomState`, `SystemTime`,
`thread_local!`, `catch_unwind`). The only `std` paths in the closure appear in
the two host-only Cargo build scripts (`cpufeatures-0.3.2/build.rs` and
`libc-0.2.191/build.rs`, neither linked into target artifacts, with `0`
disallowed runtime API hits); `cpufeatures-0.3.2/src/aarch64.rs` uses
`extern crate std` and `std::panic::catch_unwind` solely inside
`#[cfg(all(test, target_vendor = "apple"))] mod tests`.

## Receiving checks, limits, and error mapping

- **Check-before-allocate and depth boundary.** Encoding and decoding enforce
  the receiving 9-field `Limits` through `Context`:
  - Input byte length is checked against `max_input_bytes`, encoded output bytes against
    `max_output_bytes`, work is charged against `max_work` (with the charged amount
    independent of the `max_work` limit value), linearly in the input/output size apart
    from [validating a value again](#receiving-checks-limits-and-error-mapping), from the
    [number of the remaining values](#order-of-checks-and-charges) of a `Range`, an
    `Enumeration` or a `Zip`, from the terms of polynomials in several variables, which
    charge one unit per variable of the ring, in decoding from
    [deciding whether a number is a decimal](#order-of-checks-and-charges) in a function or
    a program, which grows with the square of the number of its digits, and in encoding
    from finding the index of a real irrational root, integer widths against `max_integer_bits`, exponents/degrees
    against `max_exponent`, and retained storage against `max_nodes` and
    `max_storage_bytes` before allocating variable-length containers.
  - Nesting depth across terms, collection containers, iterator stages, user
    functions with their captures, and the [syntax of functions and
    programs](#syntax-of-functions-and-programs) is enforced at the encode/decode
    boundary against `max_depth` (default `128`), failing with
    `ErrorKind::ResourceLimit` naming `LimitField::Depth`. A leaf term (a number,
    a constant, a symbol or an algebraic constant) has depth 1. A container and an
    iterator stage each count 1 more than the deepest value, source or child stage
    inside, so a list that holds a number has depth 2 and an empty list depth 1. A
    `text` has depth 0, and map keys, record keys and the envelope of an iterator
    count nothing.
  - In the syntax of a function or a program every expression (`call f(...)` and a
    command among them), condition and block, and every local function, counts 1 more
    than its deepest child node, and 1 when it has none. The other statements count
    nothing of their own, and neither do the words of a command. A user function counts
    1 more than the deepest of its body and its captured values, also when it captures
    nothing, and a `Map` or a `Filter` 1 more than the deeper of its source and its
    function. A program has the depth of its block: `{ x^2*3 + 1 }` has depth 5. A
    `random-stream` has depth 0; the number of labels in its path is compared with
    `max_depth` by itself.
  - The bits of a numerical value are compared with `max_integer_bits`, as its
    constructors do, and so are the numerators and denominators of its tolerances,
    endpoints and value.
  - All traversals inside encoders and decoders use explicit heap stacks
    (constant native stack depth).
- **Fixed widths.** The library holds some integers in fixed-width types. A
  larger integer on the wire fails under every `Limits` with
  `ErrorKind::ResourceLimit`, so a larger limit never changes the outcome:

  | Integer | Bound | `LimitField` |
  | --- | --- | --- |
  | Degree, root index, embedding index, exponent of a power, order of a derivative | `min(max_exponent, 2^63 - 1)` | `Exponent` |
  | Degrees of a polynomial in one variable inside a [result of the algebra or a list of roots](#fields-of-the-kinds), multiplicities, powers of partial fractions, the two numbers of a `root-count` | `min(max_exponent, 2^63 - 1)` | `Exponent` |
  | Exponents and total degrees of a polynomial in several variables | `min(max_exponent, 2^32 - 1)` | `Exponent` |
  | Order of a series and the exponents of its coefficients | `min(max_exponent, floor((2^63 - 1) / 8))` | `Exponent` |
  | Modulus of a prime field | `min(max_integer_bits, 32)` bits | `IntegerBits` |
  | Requested, working and ball bits; the bits of a `precision` plus its maximum guard | `min(max_integer_bits, 2^32 - 1)` | `IntegerBits` |
  | Initial guard of a `precision` | `2^32 - 1` | `IntegerBits` |
  | Maximum iterations of a `precision` | `2^64 - 1` | `IntegerBits` |
  | Counter of a `random-stream` | `2^64 - 1` | `IntegerBits` |
  | Each label in the path of a `random-stream` | `2^64 - 1` | `IntegerBits` |

  Inside a value of the [first part](#formal-specification-partition), sums of
  storage costs saturate at `2^64 - 1` in the library; a cost is read as the
  smaller of the exact sum and that bound. The sums of containers, iterators, functions,
  programs and random streams are exact, and one beyond `2^64 - 1` fails with
  `ErrorKind::ResourceLimit`.
- **Validating a value again.** Decoding repeats the checks that made the value: a
  primality test, a factorization that shows a minimal polynomial irreducible, the
  isolation of a root, and the checks of a payload. They are subject to the same
  `Limits` and may need more than the value itself: the
  [primality test](../numbers/contract.md#prime-fields) of $p$ works with integers
  of $\max(6, 2 \lvert p \rvert)$ bits, so the field modulo 7 needs
  `max_integer_bits` of at least 6, and the factorization of a polynomial of
  degree 2 or more opens a frame, so a minimal polynomial of such a degree needs
  `max_frames` of at least 1. A limit exceeded there is an
  `ErrorKind::ResourceLimit` like any other and is reported before the value is
  judged. The work of these checks is that of their computation and not linear in
  the size of the input. Encoding does not repeat them, with one exception: the
  library holds a real irrational `complex-algebraic` with the index among the real
  roots, so encoding isolates all roots of its polynomial to find the
  [index of the wire](#erased-polynomials-0x4e-and-algebraic-numbers). This too is
  subject to the `Limits` and opens a frame. An encoding made under some `Limits` and no
  longer than their `max_input_bytes` therefore decodes under them when their `max_work`
  covers the decoding, and validating the value again and the storage cost of the
  decoded value stay within them. The last two always do when no part of the value is
  validated again or carries isolating data. The work of decoding can exceed that of
  encoding: for an unfinished `Enumeration` it includes the [number of the remaining
  values](#order-of-checks-and-charges), which for 200 positions spread evenly over a
  source of 8,000 elements alone takes more than the default `max_work`, and for a
  program with many decimals of hundreds of digits it is that of deciding that each
  of them is one. The work of
  encoding can exceed that of reading a [literal](../syntax/contract.md#charges): the
  default limits admit reading a list of 5,000 times the integer 1, but not encoding it.
- **Order of the checks.** Within one value, decoding checks its fields, the
  limits of validating it again, its storage cost, trailing bytes, and last
  whether the library can hold it. Polynomials, the kinds that write the length of
  their payload, containers, iterators, functions, programs and streams are charged
  earlier, while their fields are read. For the kinds that the code covers, the
  [order of checks and charges](#order-of-checks-and-charges) adds the charges.
  - **Polynomials.** A `polynomial` (`0x4E`) is charged as it is read, since its number
    of terms is not fixed: the ring header, the limits of validating the prime modulus
    or the minimal polynomial again, the cost of the header, then the variable, then
    each term with its cost before the next one, and the name of the variable when no
    term has charged it. The number of the terms is compared with the nodes that are
    left as soon as it is read, since every term costs at least one, and so is the
    number of the entries of an `assumption-scope` (`0x4F`). Trailing bytes and the
    conditions checked last follow. With `max_integer_bits` of 5, a polynomial modulo 7
    with a zero coefficient fails with `ResourceLimit`, since validating the modulus
    comes first, and with 6 it fails with `InvalidEncoding`.
  - **Kinds with a length.** The storage cost of each node and of each entry of a
    table is compared with `max_nodes` and `max_storage_bytes` before the next one
    is read, so that a declared size allocates nothing beyond the limits. These two
    limits therefore come before those of validating the value again: `x + y` under
    a `max_nodes` of 2 and a `max_exponent` of 0 fails with `Nodes`. Isolating data
    are charged after the root has been isolated. The
    [steps](#checks-of-these-payloads) are listed with the payloads.
  - **Containers and iterators.** They are charged as they are read, containers in the
    order of their constructors. First the depth is checked and `(1, 8)` charged; then
    the number of entries or stages is read, which is at most the nodes that are left.
    Each value inside is read and charged before the next one. An entry of a `record`
    or a `map` checks the order of its key when it is read, then charges the bytes of
    the key, then reads the value. An iterator stage reads its fields and charges the
    values inside; then its state and its children are checked, then its depth, and
    last its own cost is charged. The number of the sources belongs to this state: a
    permutation with two sources fails only after both have been read and charged. Three
    fields have a bound that is checked where they are read, before the values that
    follow them: a child index of a `Zip` and the source index of a `Map` or a `Filter`
    that are greater than the number of stages before the stage fail with
    `InvalidEncoding`, while any other wrong index fails after the pending value or the
    function has been charged; and more sources of an enumeration than nodes are left
    fail with `ResourceLimit` naming `LimitField::Nodes`, since every source costs at
    least one. Whether the stages are one tree is checked when all of them have been
    read, checked and charged, and before anything after the iterator is read: a table
    without stages, and one with a stage that is left over because no later stage names
    it, fail with `InvalidEncoding` only then. So two stages `Range(0, 2, 1)` that
    nothing joins fail with `ResourceLimit` naming `LimitField::Nodes` under a
    `max_nodes` of 8 and with `InvalidEncoding` under 9. A later `Zip`, `Map` or
    `Filter` that passes over a stage has a wrong index, which fails as stated above. A
    value of the [first part](#formal-specification-partition) inside is read, validated
    and charged as on its own, the outermost node of a term at the level 1, and then its
    depth is compared with the levels that `max_depth` leaves. The section on [a payload
    inside another value](#a-payload-inside-another-value) states what is different
    there. The [conditions checked last](#values-that-the-library-can-hold) of the
    values inside are checked after every limit of the whole value: a value that the
    library cannot hold ends only its own validation, and the values after it are still
    read, validated and charged.
  - **Functions and programs.** They are charged as they are read too, and first the
    depth is checked. A program then charges `(1, 8)`, and its block is read. Of a
    function the name, the mode, the number of the parameters, which is at most the
    nodes that are left, and the parameters are read; a parameter that repeats an earlier
    one or the name of the function fails at once. Then the cost of all these is
    charged in one step, since it depends on the names, then the body is read, then the
    number of the captures, which is at most the nodes that are left, and then each
    capture like an entry of a `record`. A function inside a stage is read in the same
    way.
  - **Syntax of functions and programs.** The code of a node is checked first, against
    the place where the node stands, and then its depth, so a code that cannot stand
    there fails with `InvalidEncoding` also at a depth beyond `max_depth`. A block has
    no code and begins with its depth. A statement stands at the level of its block, and
    the level that a local function adds is checked when its body begins, before the
    code of the body. The own data of the node are read next, in the order of the wire:
    an integer is compared with `max_integer_bits`, also one that stands as an exponent,
    an order or an index, since nothing in the syntax is compared with `max_exponent`;
    the length of a name or a text is compared with `max_input_bytes`, and a number of
    parts with the nodes that are left, before anything is allocated for them. A
    spelling or a code that is not valid, and a name or a key that repeats an earlier
    one, fail where they are read, and the other [conditions that are checked while
    reading](#syntax-of-functions-and-programs) are checked when all own data have been
    read. Then the cost of the node is charged in one step, and its child nodes are read
    one after the other. The conditions of the last column of the table come after every
    limit of the whole value.
  - **Streams.** The algorithm, the key and the counter of a `random-stream` are read,
    then the number of its labels, which is compared with `max_depth`. Then its cost is
    charged, before the labels are read.
  - **Digits of a number.** Every base-255 integer, also a count, a length and the
    magnitude of a signed integer, is read digit by digit, and reading stops at the
    first digit beyond those that its bound can need: as many as the bound itself has,
    or $\lceil b / 7 \rceil$ for a bound of $b$ bits. Such a number fails like one above
    its bound, and its spelling is not judged: with 5 nodes left, the count `05 00 FF`
    fails with `ResourceLimit` naming `LimitField::Nodes`. Within these digits, a
    missing terminator and a last digit `0x00` fail with `InvalidEncoding` before the
    number is compared with its bound. A number with two bounds takes its digits from
    the first: the order of a derivative in a [term](#term-nodes) is read as an
    exponent, and its bits are compared afterwards. The child indices of a stage, the
    index of a cursor, and `k` and the positions of an enumeration are bounded by the
    value itself and not by a limit, so they give `InvalidEncoding` in both cases.
  - **Fields and their limits.** In every kind, a field is compared with its own limit
    as soon as it is read: before the next field is read, and before its order among
    other fields is checked. This includes each integer of a `Range` or a `Count`, an
    integer key of a `map`, and the counter and each label of a `random-stream`. So a
    field above its limit fails with `ResourceLimit` also when a later field is
    malformed. A storage cost is compared with `max_nodes` first and then with
    `max_storage_bytes`.
  - **Texts and names.** The length of every text and of every name on the wire is
    compared with `max_input_bytes` (`InputBytes`) before it is compared with the bytes
    that are left (`InvalidEncoding`), like the length of a payload. This includes a
    text key of a `map`, the names of a function and the name and the words of a
    command. The whole input keeps the same limit, so the bytes of a longer text are
    always missing, and `ResourceLimit` is what is reported. The form of the bytes is
    checked next, before anything after them is read; that a name is not a reserved one
    is a [condition checked last](#values-that-the-library-can-hold).
  - **Encoding a value of parts 2 and 3.** Encoding a `text`, a container, an iterator,
    a function, a program or a `random-stream` first goes through the whole value in the
    order of the wire and compares the integers, the texts and the names with the limits
    of their own fields, and the number of labels of a stream with `max_depth`. A value
    of the [first part](#formal-specification-partition) inside makes the checks of its
    own fields at its place: a payload with a length makes its [steps 1 to
    3](#checks-of-these-payloads), by itself and without what stands around it, and a
    real irrational `complex-algebraic` isolates its roots. A count that decoding
    compares with the nodes that are left is not compared by itself, since it shows in
    the nodes of the value. Then the depth of the whole value is compared, then its
    nodes, then its bytes, and last the length of the output. Decoding compares depth
    and cost while it reads, so a value that exceeds two limits can name one
    `LimitField` when it is encoded and another when its bytes are decoded: a list that
    holds the list of $2^{64}$ fails under a `max_depth` of 1 and a `max_integer_bits`
    of 64 with `IntegerBits` when it is encoded, and with `Depth` when it is decoded.
  - **Tags inside a value.** Where a value stands inside another one, its tag is
    checked first, as at the top: a reserved tag fails with `Unsupported` and an
    unassigned one with `InvalidEncoding`, also at a depth beyond `max_depth`. In the
    place of a source, a tag that is neither reserved nor that of a `list` counts as
    unassigned. The nodes inside a term are not values with a tag: a [shape
    byte](#term-nodes) that the table does not list fails with `InvalidEncoding`, also
    when it is a reserved tag. The same holds for the code of a node in the [syntax of a
    function or a program](#syntax-of-functions-and-programs).
  - **Two failures in one input.** A spelling that is not canonical and a condition that
    shows in the fields fail with `InvalidEncoding` where they are read, also when a
    later field exceeds a limit: a `real-ball` with the endpoints 1 and 0 and 100
    working bits does so under `max_integer_bits` of 64. The spelling of a number is
    judged only within the digits that its bound can need, as "Digits of a number"
    states. In a [payload with a length inside another
    value](#a-payload-inside-another-value) such a failure waits for the end of the
    input. An input that exceeds a limit and otherwise only breaks a [condition checked
    after every limit](#values-that-the-library-can-hold) fails with `ResourceLimit`.
    Validating one value of the [first part](#formal-specification-partition) again
    stops at the first term, number or number field that the library cannot hold. A
    limit that only the rest of this value would exceed is not reached, so an input with
    this value alone fails with `InvalidEncoding`, under every larger limit too. A
    `polynomial` validates its ring before it reads the variable and the terms, and a
    composite modulus or a number field that does not exist does not stop reading them:
    a term beyond a limit is still reported.
- **Exact error mapping.** Decoder rejections map strictly to four library
  error outcomes (never panicking and never returning `FaultKind::Internal`):
  - `ErrorKind::ResourceLimit` (with the corresponding `LimitField`): declared
    size, byte count, node count, storage bytes, integer bit width, exponent,
    nesting depth, or work budget exceeded.
  - `ErrorKind::Fault(FaultKind::InvalidEncoding)`: empty input, unknown
    version byte (`!= 0x01`), unknown or unassigned tag/class/enum/stage/key
    byte, truncated stream, trailing bytes, non-canonical spelling, unsorted or
    duplicate keys, cyclic or invalid iterator graph, malformed syntax of a function or
    a program, non-finite `binary64`, or a
    [value that the library cannot hold](#values-that-the-library-can-hold).
  - `ErrorKind::Fault(FaultKind::VerificationFailure)`: a `VerifiableResult`
    (`0xD1`) payload whose receiver re-verification check fails, or canonical
    bytes whose digest is not the [expected digest](#content-digests).
  - `ErrorKind::Fault(FaultKind::Unsupported)`: decoding one of the four reserved
    non-constructible value tags (`0xC0..=0xC3`), at the top or inside a value, and
    encoding a value of a kind that a caller has registered, or one that holds such a
    value.
  - Context interruption (`ErrorKind::Cancelled` or
    `ErrorKind::DeadlineExceeded`) propagates immediately when observed by a
    charge point.
- **Monotonicity.** Any decode outcome other than `ResourceLimit`, `Cancelled`,
  or `DeadlineExceeded` stays unchanged under any strictly larger `Limits`:
  accepted values stay equal, `InvalidEncoding` stays `InvalidEncoding`,
  `VerificationFailure` stays `VerificationFailure`, and `Unsupported` stays
  `Unsupported`. Conversely, any `ResourceLimit` outcome remains
  `ResourceLimit` under any strictly smaller `Limits` (absent `Cancelled` or
  `DeadlineExceeded`).

### Order of checks and charges

The implemented entries check and charge in a fixed order, so the same input
under the same limits gives the same outcome. Within one value, decoding follows
the [order for every kind](#receiving-checks-limits-and-error-mapping), which also
states the order for functions, programs and streams:

- **Decoding** reads the version byte, the class byte of a stored value, and
  the tag; a fault there does not depend on any limit and charges nothing. It
  then checks the input length against `max_input_bytes`, charges one work
  unit per input byte, and reads the payload:
  - A `number` reads the numerator and the denominator. A varint stops at the
    first digit beyond the $\lceil b / 7 \rceil$ digits that $b$ =
    `max_integer_bits` bits can need, before anything is allocated for it;
    the exact bit length is checked after the conversion. Then the zero
    denominator is rejected, `Rational::new` reduces for one unit, and an
    unreduced fraction is rejected. `Term::number` and `Value::from_atom`
    check the bits, the depth 1 against `max_depth`, and the storage
    $(1, \lvert n \rvert + \lvert d \rvert + 3)$, for one unit each.
  - A `binary64` reads its eight bytes, rejects a non-finite pattern, and
    checks the storage $(1, 8)$, for one unit in `Binary64Value::from_bits`
    and one in `Value::from_binary64`.
  - A [`random-stream`](#random-streams-0x4d) reads its fields and compares its storage,
    for no other unit. `Value::from_random_stream` then checks the storage again, for one
    unit.
  - A [numerical value](#numerical-values-0x40-to-0x43) reads its fields, for one
    unit for the reduction of each fraction and the work of comparing the endpoints
    of a ball. `Value::from_atom` then checks its storage, for one unit.
  - A `polynomial` reads its fields in the
    [order stated above](#receiving-checks-limits-and-error-mapping), for one unit
    for the reduction of each fraction, the primality test of a prime modulus and the
    validation of a number field, whose charges are listed below. After the last byte
    the constructors of the coefficients, of the ring and of the polynomial build the
    value, with their own charges.
  - An `assumption-scope` reads its entries for no other unit and compares their cost.
    `Assumptions::from_entries` then builds the scope, for one unit per entry, and
    `Value::from_atom` checks its storage, for one unit.
  - A kind of the [payload layouts](#checks-of-these-payloads) follows the steps
    listed there. Reading its fields charges one unit for the
    reduction of each fraction. Validating charges one unit per node, the charges of
    the constructor of the node, and, for comparing each term with the bytes when it
    is complete, those of writing it. A scope charges one unit per entry. A
    `field-element` adds one unit per term of its remainder and one for each of its
    two constructors. `Value::from_atom` then checks the storage, for one unit.
    `truth` and `evidence` are one code byte and charge only this unit.
  - **Results of the algebra, roots, sets and relations.** Reading them charges, next
    to the reduction of each fraction, one unit per variable of the ring for each term
    of a polynomial in several variables, and the comparisons of the endpoints of
    `roots`. Validating builds the ring, except for `root-count`, `real-set` and
    `relation`, and then, except for `complex-roots`, each polynomial, with the charges
    of their constructors: a polynomial in one variable takes one unit per term and one
    for the result, and one in several variables is sorted again. It then computes the
    [conditions](#conditions-of-the-algebra-roots-and-sets) in their order, with the
    charges of the operations of the library: the products, divisions, remainders and
    derivatives of polynomials, their common factors, factorizations and comparisons,
    and the Sturm sequences and the evaluations at a rational. These kinds add to them:
    - A `squarefree` starts the product of its factors at the constant 1, for two units,
      also without a factor.
    - A `rational-function` adds one unit for each common factor of the denominator and
      a condition that is looked for.
    - `roots` adds one unit for each entry from the first one of a polynomial on, for
      each different polynomial, and one for each pair of terms when it compares their
      polynomials. For each rational root $r$ that the least common multiple does not
      have yet, it adds the negation of $r$, unless it is 0, and the construction of
      $x - r$.
    - `complex-roots` first compares the polynomials of the entries, for one unit for
      each comparison of two and one for each pair of terms that it compares. When the
      number of entries is not the sum of the degrees, it ends there and builds no
      polynomial. Otherwise it builds the different polynomials one after the other; it
      factors each of degree at least 2, and compares each with those already built to
      sort it among them. The roots are then isolated, separated, sorted and checked
      with the charges that `isolate_complex_roots` makes after its factorization.
    - Last, `complex-roots` compares the list with the fields that were read. Taking the
      polynomial out of each root charges one unit per term for an irrational root and
      one for the negation of a rational one, and none for 0. The index of a real
      irrational root is counted by comparing its polynomial with those of all entries
      before it. Then the polynomial of each entry, up to the first one that differs, is
      compared with the one that was read. These comparisons charge as the first ones.
    - The endpoints of a set charge as an algebraic number does, and their comparisons
      are added. A `relation` charges for its two sets, for its residual as a term does,
      and for the difference of the solutions and the domain.
  - **Minimal polynomials.** The minimal polynomial of a number field, and that of an
    algebraic number or constant when its degree is at least 2, is built before it is
    factored: two units for its ring, one per term with the leading one, and one for
    the polynomial. Then its factorization charges.
    - A number field that exists adds the same amount again for its constructor: two
      units for the ring of the generator, one per term and one for the field.
    - An algebraic number or constant adds the isolation of the roots, when the
      polynomial is irreducible, and, when the index names a root, one unit for
      comparing the endpoints of a real root or two for the box of a non-real one.
    - The polynomial of an algebraic number or constant of degree 1 is neither built
      nor factored, and no root is isolated: with the index 0 its rational charges one
      unit for the negation of the lower coefficient, none when the number is 0, one
      for the real number, and one more when the kind is a complex one.
  - **Strings, containers and iterators.** The [order of the
    checks](#receiving-checks-limits-and-error-mapping) of containers and iterators is
    stated above. A string charges one unit when it is read, and a container or an
    iterator one when it is opened and one when it is closed. Each key of a `record` or
    a `map` but the first is compared with the one before it, for one unit and one for
    each byte that the cheaper of the two keys
    [costs](../value/contract.md#storage-cost-formulas). A value of the first part
    inside charges what it charges as the whole value, and one that the library cannot
    hold one unit more for the `truth` that takes its place until the end.
    - A stage charges one unit, and one for each position that it reads. The function of
      a `Map` or a `Filter` charges what the next item says. An
      `Enumeration` then charges one unit per position to check its state, for a
      permutation also one per 64 elements of the source, and when it is `done` one more
      per position.
    - The number of the remaining values is computed after the depth and after the rest
      of the cost of the stage have been compared with their limits, with the charges of
      the operations on integers. That of a `Range` takes a constant number of
      operations, one of them a quotient; that of a `Zip` at most one comparison, one
      addition when a value is pending, and one unit per byte of the smaller number; and that
      of a `Map` or a `Filter` one unit per byte of its number.
      That of a product or a permutation takes one product and one sum per position, and
      for a permutation also one unit for each 64 elements of the source at the start,
      and at each position one for each 64 elements of the source from that position on.
      For a combination each position takes a sum and the steps of one binomial
      coefficient, a product and a quotient each: those from the coefficient of the
      position behind it, or those of a new one, whichever are fewer.
    - A value that a stage holds, and the whole value at the end, are made by the
      constructors of the value model, whose charges are linear in the number of the
      parts and keys of the value, where an iterator inside counts as one part.

  - **Functions and programs.** Each node of the [syntax](#syntax-of-functions-and-programs)
    charges one unit when it is opened, and a number one more for the reduction of its
    fraction and, unless it is an integer, the charges of the power $10^k$ and of its
    quotient by the denominator, which decide whether it is a decimal. Here $k$ is the
    larger of $a$ and $b$, where the denominator ends in $a$ zero bits and $b$ is the
    least number for which $5^b$ has at least as many bits as what is before them. A name of a parameter, of a field of a record literal or of a variable that a
    `substitute` binds must differ from those before it in its list, and a key of a map
    literal from those before it: each of them charges one unit and one for each byte that
    it [costs](../value/contract.md#storage-cost-formulas).
    - A function charges one unit when its tag was read and one when it is closed, and
      compares the names of its captured values as a `record` does.
      `UserFunction::new` then charges one unit for each node of the body and, for each
      captured value, one for it, one for each byte of its name and the walk over its
      levels. The value of the function, and that of each captured value, are made by the
      constructors of the value model.
    - A program charges one unit when its tag was read. `Value::from_program` then charges
      one unit for each node of its block and one for the value.

  Then bytes after the payload are rejected. The last step compares a given
  digest, for one more unit per byte, or verifies a verifiable result; an error
  of the verifier, such as a request failure, is returned as it is.
- **Encoding** makes the checks of the fields first, and then those of the depth and the
  storage. For a string, a container, an iterator, a function and a program, "Encoding a
  value of parts 2 and 3" in the [order of the
  checks](#receiving-checks-limits-and-error-mapping) states the
  order. For a kind of the payload layouts and for a numerical value it writes the
  payload into a buffer of its own, which `max_input_bytes` bounds when the payload has
  a length, and reads the fields once as the decoder does, so both sides make the same
  checks in the same order. There are three exceptions. An algebraic number that is a
  rational other than 0 is negated before it is written, so its bits are compared before
  the fields in front of it and before the length of its payload. The code of a `truth`
  and an `evidence`, and the codes that a `query` and a `relation` have before the
  length, are neither read again nor charged here. The fields of a `complex-algebraic`
  are written and read twice, with the charges of both passes, and between the two a
  real irrational one isolates all roots of its polynomial to find the index of the
  wire, for two units for the ring and the charges of the isolation.
  Writing charges one unit per node and per entry of a scope, one per variable of the
  ring for each term of a polynomial in several variables, and $W(x)$, stated below,
  for each integer. For a real irrational root of `complex-roots` the index is counted
  by comparing its polynomial with those of the entries before it, for the charges of
  these comparisons in decoding.
  Taking the minimal polynomial out of an irrational algebraic number charges one unit
  per term with the leading one; a rational one charges one unit for a negation, and
  none when it is 0. Reading charges one unit per byte and what the decoder charges
  for the fractions, for the terms of polynomials in several variables and for the
  endpoints.
  A `polynomial` is not written twice: each field is compared with its limit in the
  order of the wire, for one unit per written term, also in a minimal polynomial and
  in a coefficient over a number field. Encoding validates no modulus and no minimal
  polynomial again. An `assumption-scope` is not read again either: the length of each
  name is compared with `max_input_bytes` in the order of the wire, for no unit, before
  the payload is written. Neither is a `random-stream`: the number of its labels is
  compared with `max_depth` first, and the counter, this number and each label take one
  unit each.

  A string, a container, an iterator, a function or a program is gone through once
  before anything is written,
  for one unit per step: one for each value, one for the end of each sequence of values
  and of each stage table, two for each stage, and one for each part of the state of a
  stage that stands behind its values (the position of a cursor, and `k`, the positions
  and `done` of an enumeration). The captured values of a
  function are a sequence of values too, and each node of the syntax of a function or a
  program takes one unit more. Then the check of the [levels of a
  value](../value/contract.md#depth-enforcement-and-explicit-stack-traversals) charges
  its steps. A value of the first part inside charges as the whole value does, except
  that the fields of a `real-algebraic` or a `complex-algebraic` are compared one by one
  and not read again, for one unit per lower coefficient each time that they are
  written. The stages of an iterator can be shared in memory, and each is written
  wherever it stands: when a stage is paired with itself and the pairs again with
  themselves, $n$ times in all, the table has $2^{n + 1} - 1$ stages. `max_work` bounds
  this walk, and when the storage cost of the whole value is above its limits, nothing
  is kept for writing.

  Encoding then writes into a buffer that never grows beyond the output that is
  left. Before it converts an integer $x$, it checks that the
  $\lceil \lvert x \rvert / 8 \rceil + 1$ bytes that $x$ needs at least fit in
  `max_output_bytes`, or for a payload with a length in `max_input_bytes`, and then
  charges $W(x) = \max(1, \lceil \lvert x \rvert / 64 \rceil)$ units. At the end it
  charges every byte as output, which also charges one work unit per byte. A
  failure returns no bytes and charges no output. The value digest does the
  same but charges its bytes as work only.
- A value whose payload does not have the shape of its kind, which `Value::from_atom`
  does not rule out, is not encoded: `FaultKind::InvalidEncoding`. Inside another value
  this fault, and the `FaultKind::Unsupported` of a kind that a caller has registered,
  is reported where the value stands: after the limits of the fields before it, and
  before those of the fields behind it, of the depth and of the storage.
- The costs of decoded values come from the `StorageCost` of their types; the
  code of the encoding has no cost formula of its own. The entries open no frame of
  their own and reserve no temporary, and what validating or isolating an algebraic
  number holds is given back, so `Context::retained()` is the same after every outcome.
- **What the caller holds.** The formal specification and its statements are about a
  context that holds nothing. Open frames and reserved temporaries count toward
  `max_nodes` and `max_storage_bytes` ([frames and
  temporaries](../context/contract.md#frames-and-temporaries)), so an entry that is
  called while they cost $(N, B)$ behaves as the specification says for `max_nodes`
  less $N$ and `max_storage_bytes` less $B$. In the same way `max_frames` counts
  without the frames that are open, and `max_work` and `max_output_bytes` without
  what was charged before. The other limits are compared as they are.

## Implementation to Lean specification mapping

The definitions of `verification/Kalyx/Spec/Encoding/` for [part
1](#formal-specification-partition) correspond to the functions of `src/encoding.rs` and
`src/encoding/`; the code covers all 44 kinds of part 1:

| Specification | Rust | Notes |
| --- | --- | --- |
| `Rejection.invalid`, `.unverified`, `.unsupported`, `.resourceLimit` | `FaultKind::InvalidEncoding`, `VerificationFailure`, `Unsupported`; `ErrorKind::ResourceLimit` with its `LimitField` | |
| `Byte`, `Dec`, `need`, `rejection`, `Rejection.isResourceLimit`, `isResourceLimitDec` | `u8`, `Result`, `invalid` | A byte of the specification is a natural number, so its decoder also checks that it is below 256. |
| `charge`, `budgetLe`, `exceeds`, `firstExceeded`, `firstLimitFailure`, `within` | `Context::check_storage` in `Term::number`, `Binary64Value::from_bits`, `Value::from_atom` and `CostMeter::add`, at the start of `read_payload` and in `started`, and in `rejected_number` and `join_leaf`; `check_beside`, `Standing::admit` and `Input::take` inside another value, and `check_beside` also for an `assumption-scope` that is a value of its own; `check_cost` of `src/encoding/streams.rs` for a `random-stream` | The nodes are reported before the bytes. `read_payload` and `started` begin with the least cost of a value, and `CostMeter::add` compares the sum of what was read, in a payload and in a `polynomial`. `rejected_number` and `join_leaf` serve a leaf that no value has. Inside another value the cost of what was read before is added to each comparison. |
| `sentinel`, `digitBase` | `TERMINATOR`, `RADIX` | |
| `encodeNat` | `Writer::natural`, `Writer::size`, `Integer::to_base255_digits` | |
| `digitCount`, `bitCap` | `digit_count`, `digit_cap` | |
| `readDigits`, `readCapped` | `scan_digits`, `Reader::digits` | |
| `readField`, `readSize` | `Reader::size`, `Reader::bounded_size`, `Reader::count`, `FieldReader::count`, `FieldReader::power_above`, `Reader::index` | `bounded_size` adds a fixed width, and `count` leaves out the nodes that are in use. `index` has a bound that no limit sets, so a larger number is `InvalidEncoding`. |
| `readNatBits` | `Reader::natural`, `Reader::bounded_natural`, `Integer::from_base255_digits` | `bounded_natural` adds the 32 bits of a prime modulus. |
| `encodeInt`, `decodeInt`, `ofSign` | `Writer::integer`, `Reader::integer`, `Reader::coefficient`, `check_sign` | `coefficient` reads the numerator with the flag `nonzero`, for a minimal polynomial, an element of a number field, a `polynomial` and the polynomials of the [results of the algebra](#fields-of-the-kinds). |
| `encodeFraction`, `decodeFraction`, `RawFraction.reduce`, `RawFraction.Reduced`, `RawFraction.isReduced`, `RawFraction.toRat`, `RawFraction.toRat_reduce`, `RawFraction.reduced_reduce` | `Writer::rational`, `Reader::rational`, `Rational::new` | A `Rational` is always reduced. The last three names are the number that a fraction denotes and two theorems about it. |
| `NatFits`, `ratBits`, `FractionFits`, `fracFitsBool`, `checkFracFits` | `Integer::bits`, `Context::check` | The two integers of a rational are compared one after the other. |
| `encodeU64BE`, `decodeU64BE`, `readBytes` | `Writer::u64_big_endian`, `Reader::u64_big_endian`, `Reader::take` | |
| `Ident`, `Ident.bytes`, `identStart`, `identChar`, `validIdent`, `encodeIdent`, `decodeIdent`, `utf8`, `toBytes?`, `decodeUtf8` | `is_identifier`, `Writer::identifier`, `Reader::identifier` | An identifier is ASCII, so the bytes are checked before they become a string. |
| `reservedNames`, `Ident.isFree` | `check_name` of `src/term/symbol.rs` | Left to the kinds that hold a name. |
| `encodeByteSeq`, `decodeByteSeq` | `write_content`; `Reader::size`, `Reader::take` | The length and the payload of the kinds with a length. |
| `version`, `snapshotFormatByte`, `escapeSentinel` | `VERSION`, `resolve_constructible_tag` | The format byte of a snapshot and the escape are no tags of a value. |
| `Evidence`, `Completeness`, `Guarantee`, `encodeMathState`, `decodeMathStateByte`, `encodeTruth`, `decodeTruthByte`, `encodeEvidence`, `decodeEvidenceByte`, `encodeCompleteness`, `decodeCompletenessByte`, `encodeGuarantee`, `decodeGuaranteeByte`, `readEnumByte` | `math_state_code`, `math_state_from_code`, and the pairs `truth_*`, `evidence_*`, `completeness_*` and `guarantee_*` | The completeness is that of a `relation`. |
| `allMathStates`, `allTruths`, `allEvidences`, `allCompletenesses`, `allGuarantees`, `NumericMethod.all`, `StoredKind.all`, `ReservedSlot.all`, `StructuredKind.all` | none; the tables of the tests, and `RESERVED_SLOTS` for the slots | The lists over which the specification states its tables. |
| `StoredKind.byte`, `StoredKind.ofByte` | `StoredClass::code`, `stored_class_from_code` | |
| `ReservedSlot.ofTag?`, `ReservedSlot.tag`, `isPart1DataTag`, `TopTagClass`, `classifyTopTag` | `resolve_constructible_tag`, `covered_kind`, `RESERVED_SLOTS` | The registry holds the 44 kinds of part 1. |
| `EncodingPart`, `encodingPartOf`, `kindsInPart` | `covered_kind` | The registry holds the kinds of all three parts. |
| `AlgFlavor`, `AlgFlavor.valueKind`, `AlgFlavor.tag`, `AlgFlavor.ofTag?`, `StructuredKind`, `StructuredKind.valueKind`, `StructuredKind.tag`, `StructuredKind.ofTag?`, `Part1Value.kind`, `Part1Value.tag` | `LeafKind`, `StructuredKind`, `AnswerKind` and the shapes of `src/encoding/terms.rs`; `KindDescriptor` | The Rust `StructuredKind` has the kinds whose fields are terms, and `AnswerKind` those of the [results of the algebra](#fields-of-the-kinds). |
| `Part1Value.checkClassFits`, `Part1Value.checkFields`, `Part1Value.classFits`, `ErasedPoly.classFits`, `ErasedPoly.checkClassFits`, `Part1Value.FitsBody`, `checkAlgMinPolyFits`, `algMinPolyFitsBool` | `admitted_payload`, `checked_payload`, `checked_number`, `write_payload`, `write_leaf`, `write_answer`; in decoding `Reader::natural`, `Term::number`, `read_payload`, `read_leaf`, `read_fields` and `read_relation` | Both sides check the bits and the depth. A `number` has depth 1, so it needs `max_depth` $\ge 1$; a `binary64` has depth 0. For the kinds of the payload layouts and the numerical values both sides run the same functions. For a `polynomial`, `check_polynomial` compares its fields in the order in which `read_polynomial` reads them. `checked_payload` leaves the depth and the cost of a kind without a length to its caller. Apart from [isolating the roots](#order-of-checks-and-charges) of a real irrational `complex-algebraic`, the code can name another limit than the specification when it encodes, always with `ResourceLimit`, in these cases. It reads the fields of a whole `real-algebraic` or `complex-algebraic` again as decoding does, so it compares the count of the lower coefficients with `max_nodes` before the coefficients; the specification does not compare this count, and neither does the code for such a number inside another value. For the two algebraic constants the code compares the degree before the count, as on the wire, and the specification the count first: with `max_input_bytes` 1 and `max_exponent` 2 the real root of $x^3 - x - 1$ fails with `Exponent` in the code and with `InputBytes` in the specification. An algebraic number that is a rational other than 0 is negated before it is written, so its bits are compared before the degree 1, and inside a `real-set`, a `relation` or a `complex-roots` also before the fields in front of it and before the length, the nodes and the bytes of the whole payload: with `max_input_bytes` 5 and `max_integer_bits` 1 the set of 1/2 alone fails with `IntegerBits` in the code and with `InputBytes` in the specification. The counts of a `polynomial` and of an `assumption-scope` are compared with the nodes that are left only when they are decoded; for encoding they show in the nodes of the value. |
| `WireLimits`, `WireLimits.fields`, `wireLimits` | `Reader::bounded_size`, `Reader::amount`, `Reader::degree`, `Reader::exponent` with `EXPONENT_WIDTH` and `MAX_SERIES_POWER`; `BITS_WIDTH`, `PRIME_WIDTH` | The [fixed widths](#receiving-checks-limits-and-error-mapping). The maximum guard of a `precision` counts on top of its bits. |
| `readPrecision`, `readRealBall`, `readComplexBall`, `readRoundedReal`, `readBits` | `read_precision`, `read_real_ball`, `read_complex_ball`, `read_rounded_real`, `read_bits`, `read_positive_bits` | |
| `RawFraction.representable`, `RoundingMode.allows` | `Rational::is_dyadic_within`, `Rounding::allows` | |
| `FiniteBinary64`, `NamedConstant`, `NamedConstant.byte`, `NamedConstant.ofByte` | `Binary64Value`, `NamedConstant` and its [code](#codes-of-these-payloads) | |
| `RoundingMode.byte`, `RoundingMode.ofByte`, `NumericMethod.byte`, `NumericMethod.ofByte`, `relationByte`, `decodeRelationByte` | `rounding_from_code`, `method_from_code`, `ordering_from_code`, and the functions `*_code` | |
| `ErasedPoly`, `ErasedPoly.ring`, `ErasedPoly.var`, `baseRingByte`, `decodeBaseRingByte` | `ErasedPolynomial`; `RingHeader`, `WirePolynomial` | The two last while a payload is read. |
| `encodeErasedPoly`, `encodePolyTerms`, `encodeNfCoeff` | `write_polynomial`, `write_pairs`, `write_terms` | |
| `decodeErasedPoly`, `decodePolyTail`, `decodePolyTerms`, `decodeModCoeff`, `decodeNfCoeff`, `degreeAbove`, `checkSortedTerms` | `read_polynomial`, `read_ring`, `WirePolynomial::read_pairs`, `WirePolynomial::read_coefficient`, `check_ascending_degree` | The cost is compared after the header, after each term and after the name of a variable that no term has charged. |
| `AlgMinPoly`, `AlgNumber`, `NfCoeff` | `NumberField` and `RootIdentity`; `RealAlgebraic` and `ComplexAlgebraic`; `FieldElement` | |
| `encodeAlgMinPoly`, `decodeAlgMinPoly`, `decodeNfTerms`, `encodeEmbedding`, `decodeEmbedding`, `readAlgebraic` | `write_monic`, `write_terms`, `write_embedding`, `read_field`, `read_terms` | Shared by `polynomial`, `number-field` and `field-element`; the algebraic numbers use the first two, `read_terms` and `read_identity`. |
| `propertyMasks`, `PropertyMask`, `PropertyMask.ofByte`, `encodeScopeEntries`, `identAbove`, `decodeScopeEntries`, `readScope`, `scopeCost` | `Assumptions::mask_basis`, `write_scope`, `write_scope_entries`, `check_ascending_name`, `read_scope` | For an `assumption-scope`, and for the scope of a `query` and of the other kinds that carry one. The cost of an `assumption-scope` is compared when all its entries have been read. |
| `PayloadKind`, `RevalItem`, `Part1Value.revalItem`, `Isolation`, `IsolatingBox` | `ReadPayload`, `PlainFields`, `AnswerFields`, `RelationFields`, `RootIdentity`; the endpoints that `RealAlgebraic` and `ComplexAlgebraic` hold | The payloads that the specification leaves opaque have fields in Rust. Isolating data is never written. |
| `Reval.accept` | `rebuild`, `PlainFields::validate`, `is_acceptable` and the constructors that `join_structured` calls; `AnswerFields::join`, `join_relation` and `is_consistent` | The [parameter](#parameter-for-the-parts-outside-the-specification) has no part in `number` and `binary64`. |
| `Reval.cost`, `Reval.depth`, `Part1Value.depth` | `TermPart::cost`, `TermPart::levels`, `PayloadReader`; `FieldReader::add` | Sums of the node formulas of the terms, and of the [costs of the other fields](#cost-of-the-algebra-roots-and-sets), while the payload is read. They equal `Value::storage`, less any isolating data, and the depth of the value. |
| `Reval.over` | `read_payload`, `AnswerFields::read`, `read_relation`; `Standing::admit`, `CostMeter::add` and `Reader::count` inside another value | The first limit that a field, a depth or a cost exceeds, and for `roots` also the one that [comparing two endpoints](#limits-of-validating-these-kinds-again) exceeds, in encoding too. Inside another value the specification compares a payload with all limits by itself first, then validates it again, and charges it from what is left last. The code adds the cost of what was read before to each comparison while it reads the payload. Both fail with `ResourceLimit`, and the code can name `Nodes` or `StorageBytes` where the specification names the limit of a later field, of the depth or of the validation. |
| `Reval.recheck` | `rebuild`, `RealAlgebraic::from_identity`, `ComplexAlgebraic::from_identity`, `decoded_number_field`, `PrimeField::new`; `AnswerFields::join`, `join_relation` | `decoded_number_field` and `PrimeField::new` for the header of a `polynomial`, and the first also for `number-field` and `field-element`. Validating again includes comparing the cost of an algebraic number or constant by itself with `max_nodes` and `max_storage_bytes`, which the constructors make. |
| `Reval.irreducible`, `Reval.root` | `RootIdentity::irreducible_polynomial`, `decoded_number_field`; the two `from_identity` | `None` for a reducible polynomial, for an index without a root and for an embedding index that is not below the degree. |
| `Reval.isolate` | `isolate_real_roots`, `isolate_irreducible_complex_roots` | The endpoints that they find are charged by `RealAlgebraic::storage` and `ComplexAlgebraic::storage`. |
| `Part1Value.checkRecheck`, `Part1Value.RecheckFits` | `rebuild`, `read_leaf_value`, `read_answer` | Nothing of a `number` or a `binary64` is validated again. |
| `Accepted`, `ErasedPoly.Accepted`, `instDecidableAccepted`, `instDecidableErasedPolyAccepted` | `accepted`, `settled`, `NumericAtom::is_acceptable`, `WirePolynomial::join` | It holds for every `number` and every `binary64`. A part that no value has is kept as `None` until the limits have been checked. |
| `IsPrime`, `instDecidableIsPrime` | `PrimeField::new` | |
| `Evidence.truth` | `Evidence::truth` in `is_consistent` | |
| `AlgMinPoly.binomialConstant`, `closedForm` | `src/term/algebraic.rs`, in `join_leaf` | |
| `Part1Value.cost`, `ErasedPoly.cost`, `AlgNumber.cost`, `ratCost`, `algMinPolyCost`, `ratBytes`, `intBytes`, `natBytes`, `opCost`, `polyTermCost`, `polyTermsCost`, `nameCost`, `nfCoeffCost`, `fieldCost`, `ringHeaderCost`, `AlgMinPoly.constantBytes`, `AlgMinPoly.denseBytes`, `NamedConstant.nameBytes`, `joinCost`, `emptyPolyCost` | `StorageCost` of `Rational`, `Term`, `Binary64Value`, of the numerical types, of `ErasedPolynomial`, `NumberField` and `FieldElement`, of the results of the algebra, the lists of roots, the sets and the relations, and of `Value`; `RootIdentity::storage`; `added_cost` and `power_cost` while terms are read | `RootIdentity::storage` is the cost without isolating data, for a number that is rejected or inside a set; `storage_without_index` leaves out the index too, for `complex-roots`. |
| `encodeBody`, `encode`, `encodeChecked`, `encodeIn` | `write_content`, `checked_payload`, `write_pieces`, `write_encoding`, `encode_value` | The parameter `held`, the storage cost of the value at hand, is `Value::storage`. `encodeChecked` compares the fields and this cost. Encoding a real irrational `complex-algebraic` also [isolates the roots](#order-of-checks-and-charges) of its polynomial, whose limits and work the specification does not have. |
| `encodeStored`, `encodeStoredChecked`, `encodeStoredIn` | `write_encoding`, `encode_stored` | The parameter `held` is `Value::storage` of the payload. |
| `Stored`, `Stored.verified` | the class and the value that `encode_stored` takes and `decode_stored` returns | |
| `decodeValue`, `decodeBody`, `readFields`, `admit`, `decode`, `decodeIn` | `read_version`, `read_value`, `read_atom` of `src/encoding.rs`, `read_structured`, `read_answer`, `decode_value` | `Standing` says whether the value is the whole input. |
| `decodeStored`, `decodeStoredIn` | `decode_stored` with a `ResultVerifier` | |
| `digest` | `value_digest`, `decode_value_with_digest` | The specification has the digest function as a parameter; here it is `sha256`. |
| `Schedule`, `chargeMany`, `withObs`, `runIn`, `EncOutcome`, `EncOutcome.ofDec`, `contextLimitsToValue` | `Context::charge`, `Error`, `Limits` | The schedule of a call is the sequence of its [charges](#order-of-checks-and-charges). Its amounts depend on the input, so for an input that breaks a rule it ends with the last charge before the rejection. |
| `canonRatTerms`, `canonModTerms`, `canonIntTerms`, `canonNfTerms`, `canonicalize`, `Canonical` and `Same` of `AlgMinPoly`, `AlgNumber`, `NfCoeff`, `ErasedPoly`, `Part1Value` and `Stored`, `pairwise_map_filter_deg`, `pairwise_canonRatTerms`, `belowDeg_canonRatTerms`, `Fits`, `StoredFits`, `LimitsLe`, `limitsGenerous`, `quietObs`, `Reval.permissive`, `instDecidableStringLt` | none | Used by the statements, the proofs and the examples of the specification. A value of the library is always in canonical form. |

The definitions for the kinds of part 2 correspond to the following. They are in
`Stages.lean`, `Collections.lean` and `CollectionCodec.lean`, those of strings, keys and
flags in `ProgramCodec.lean`, and those of the entry points in
`CompositeEntryPoints.lean`; the names for costs and for the order of keys are those of
the value model.

| Specification | Rust | Notes |
| --- | --- | --- |
| `DataValue`, `Stage`, `LeafStage`, `StageRow`, `EnumKind`, `Forecast` | `Value` with `Tree`, `UserFunction`, `CompiledProgram`, `RandomStream`, `Stage`, `OpenRow`, `EnumerationKind`, `IteratorForecast` | The variant `apply` is `Stage::Map` or `Stage::Filter`. |
| `Measure`, `DataValue.fold`, `foldList`, `foldFields`, `foldEntries`, `foldSources`, `foldLeaf`, `foldPending`, `foldStage`, `LeafStage.map`, `LeafStage.held`, `Stage.held`, `Stage.subtrees`, `Stage.size` | `Walk` of `src/encoding/pieces.rs`; `NestedReader` and `StageTable` | The walk of the encoder and the stack of the decoder replace the recursion. |
| `DataValue.kind`, `DataValue.tag`, `isNestingTag`, `isDataTag` | `covered_kind`, `NestingKind`, `resolve_constructible_tag` | |
| `DataValue.encodeBody`, `encodeParts`, `encodeRow`, `encodeLeaf`, `Stage.rows` | `list_pieces`, `write_pieces`, `RowTable` | The walk lists the pieces of the encoding, and the number of the rows is filled in when the table ends. |
| `encodeMapKey`, `decodeMapKey`, `MapKey.ltDec`, `Ident.ltDec`, `readEntries` | `write_key`, `read_key_after`, `read_name_after`, `check_ascending` | |
| `encodeText`, `decodeText` | `Writer::text`, `Reader::text` | |
| `LeafStage.tag`, `zipTag`, `EnumKind.byte`, `EnumKind.ofByte`, `flagByte`, `flagOfByte` | the constants `*_STAGE`, `enumeration_code`, `enumeration_from_code`, `flag_from_code` | |
| `Reader`, `readMany`, `storageSum` | `Input`, `Input::take`, `grow` | The specification passes on what is left of the limits, and the code adds up what was used. |
| `DataValue.decodeAt`, `readParts` | `NestedReader` in `read_nested` | An explicit stack replaces the recursion; `around` is what `maxDepth` has lost. |
| `readSource` | `Wanted::Source` in `NestedReader::read` | |
| `readRow`, `readEnumeration`, `readPositions` | `StageTable::begin_row`, `StageTable::place`, `read_choice`, `read_positions` | |
| `readStages`, `pushRow`, `rowsOf`, `stageOfRows` | `StageTable::complete`, `StageTable::join`, `StageTable::close` | |
| `EnumKind.axes`, `EnumKind.maxChosen`, `EnumKind.allows`, `EnumKind.admits`, `LeafStage.legal`, `Stage.rootLegal` | `is_choice`, `is_last_choice`, `read_choice`, `check_step` of `src/encoding/stages.rs` | |
| `EnumKind.tuples`, `EnumKind.onward`, `LeafStage.forecast`, `Stage.forecast`, `rangeCount`, `Forecast.min`, `Forecast.succ` | `remaining_choices`, `forecast_of`, `range_count`, `zip_forecast` | The number of the tuples that are left follows from the positions, without a list of them. |
| `Stage.own`, `stageCost`, `LeafStage.slots`, `Forecast.bytes`, `DataValue.cost`, `containerOverhead`, `stringCost`, `keyExtra`, `MapKey.storedBytes` | `own_cost` of the stages, `container`, `Key::logical_bytes`, `Value::storage` | |
| `DataValue.depth`, `Stage.depth`, `deepest` | `check_depth` and the levels of the atoms in `Walk`; `OpenValue::close` and `StageTable::complete` | The value model counts no level for an atom, so the encoder adds that of a term. |
| `DataValue.checkFields`, `DataValue.fields`, `DataValue.checkClassFits`, `WireField`, `WireField.check`, `MapKey.wireFields`, `Ident.wireField`, `utf8Size`, `LeafStage.numbers`, `Stage.numbers` | `list_pieces`, `check_key`; `Walk::add_text`, `Walk::add_integer` | |
| `DataValue.Accepted`, `DataValue.checkRecheck`, `DataValue.atoms` | `NestedReader::is_rejected`, `read_atom` of `src/encoding.rs`; `is_accepted_head` and `SyntaxRead::is_accepted` of `src/encoding/programs.rs` | The table of the commands that a program may run is that of the [syntax contract](../syntax/contract.md#commands-that-a-program-may-run), a parameter in the specification. |
| `DataValue.ofInt`, `integerTerm`, `Reval.AcceptsIntegers` | `integer_value` of `src/value/collection/iteration/driver.rs`; `write_term`, `read_part`, `rebuild` | The integers of a range and of a count are values of the kind `term`. That the code [accepts](#parameter-for-the-parts-outside-the-specification) every one of them has no proof yet; `src/encoding/collection_tests.rs` tests it on examples. |
| `DataValue.encode`, `DataValue.checkOutput`, `DataValue.encodeChecked`, `DataValue.encodeIn` | `list_pieces`, `write_pieces`, `write_encoding`, `encode_value` | `held` is `Value::storage`. The walk compares the fields, then come the depth and `held`, and the output while the bytes are written. Encoding a real irrational `complex-algebraic`, by itself or inside another value, also [isolates the roots](#order-of-checks-and-charges) of its polynomial, whose limits and work the specification [does not have](#registered-part-3-statements). |
| `StoredValue.encode`, `StoredValue.encodeChecked`, `StoredValue.encodeIn` | `write_encoding` with a `StoredClass`, `encode_stored` | `held` is `Value::storage` of the payload. The [isolation of roots](#registered-part-3-statements) that the specification does not have is made here too. |
| `StoredValue`, `StoredValue.verified` | the class and the value that `encode_stored` takes and `decode_stored` returns | |
| `DataValue.decodeBody`, `DataValue.decode`, `DataValue.decodeIn` | `read_version`, `read_value`, `read_nested`, `accepted`, `decode_value` | |
| `StoredValue.decode`, `StoredValue.decodeIn` | `decode_stored` with a `ResultVerifier` | |
| `DataValue.digest` | `value_digest`, `decode_value_with_digest` | |
| `DataValue.canonicalize`, `Stage.sorted`, `sortKeyed`, `DataValue.Canonical`, `DataValue.keysAscend`, `ascending`, `DataValue.Same`, `DataValue.WellFormed`, `DataValue.everywhere`, `DataValue.Spelled`, `LeafStage.spelled`, `DataValue.Fits`, `DataValue.FitsBody`, `DataValue.toVal`, `StoredValue.Same`, `StoredValue.Fits`, `EncOutcome.map`, `StageRow.map`, `StageRow.held`, `StageRow.names`, `Stage.filterless`, `encodeTable`, `instDecidableDataValueAccepted` | none | Used by the statements, the proofs and the examples. A value of the library is always in canonical form. |

The steps of `Stepping.lean` are those of the [value
model](../value/contract.md#steps-and-materialization) and not of the encoding. Of part
3 the code has the functions and programs, the random streams, the stored values and the
entry points that charge a context. `src/encoding/programs.rs` and `src/program/measure.rs` are the
counterpart of `Programs.lean` and of the readers and writers of syntax in
`ProgramCodec.lean`, with one loop over a stack of open nodes in place of the recursion,
and `NestedReader::begin_function` and `Visit::Captures` that of `readFunction` and
`encodeFunction`; `OpenRow::Applied` and `Walk::visit_applied` are that of `readApply` and
of the rows of `Map` and `Filter`. `src/encoding/streams.rs` is the counterpart of the
reader and the writer of streams in `ProgramCodec.lean`.

## Requirements disposition (`ENC-R01` through `ENC-R12`)

Every requirement identifier from
`cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:docs/domains/cross-cutting/stable-encoding/requirements.md`
is accounted for below without renumbering or reuse.

The files of the last column are in `src/encoding/` unless their path says otherwise; the
[testing obligations](#testing-obligations) describe the suites.

| Requirement | Summary | Release 0.3 status | Notes and disposition | Tests |
| --- | --- | --- | --- | --- |
| `ENC-R01` | Classes and sameness | Active (adapted) | Covers the 53 constructible data-value kinds of releases 0.1 to 0.3 (plus 4 reserved slots), and stored classes `Data` (`0xD0`), `VerifiableResult` (`0xD1`), and `ExpensiveResult` (`0xD2`). Exact matrices deferred to 0.4, arrays to 0.5, typed tables and `distribution` to 0.6, `quantity`/`date`/`geometry` to 0.7. | `tests.rs::every_kind_of_the_library_is_covered_and_a_registered_kind_is_unsupported`, `tests.rs::every_kind_of_one_value_can_be_stored_and_encoded`, `tests.rs::the_class_bytes_of_stored_values_are_fixed`, `tests.rs::stored_values_have_a_class_byte_and_round_trip`, `tests.rs::the_reserved_quantity_tag_is_unsupported`, `tests.rs::the_reserved_date_tag_is_unsupported`, `tests.rs::the_reserved_distribution_tag_is_unsupported`, `tests.rs::the_reserved_geometry_tag_is_unsupported` |
| `ENC-R02` | Canonical encoder | Active | Total canonical encoder for the 53 constructible value kinds; equal canonical values produce byte-identical codes and equal codes imply equal values. | `tests.rs::equal_numbers_have_equal_encodings_however_they_were_built`, `tests.rs::a_binary64_value_from_its_bits_and_from_a_scalar_has_one_encoding`, `term_tests.rs::two_orders_of_construction_have_one_encoding` (one for each of 42 kinds), `collection_tests.rs::equal_values_have_equal_bytes_however_they_were_made`, `program_tests.rs::every_shape_has_its_bytes_and_reads_back`, `program_tests.rs::a_function_is_written_with_its_captures` |
| `ENC-R03` | Three formats | Active (partial; snapshots deferred to 1.0) | Version byte fixed at `0x01`; disjoint 1-byte second-byte space (`0x00..=0xBF` data values, `0xC0..=0xCF` reserved slots, `0xD0..=0xDF` stored classes, `0xE0..=0xEF` envelopes/snapshots, `0xFF` reserved escape). Supersedes earlier draft bytes `16..=18` and `32`. | `tests.rs::the_byte_after_the_version_has_one_meaning`, `tests.rs::an_unknown_version_is_rejected`, `tests.rs::an_unassigned_tag_of_the_first_releases_is_rejected`, `tests.rs::a_tag_of_a_later_release_is_rejected`, `tests.rs::an_unassigned_reserved_slot_is_rejected`, `tests.rs::a_stored_class_byte_is_not_a_value_tag`, `tests.rs::an_unassigned_stored_class_byte_is_rejected`, `tests.rs::the_environment_snapshot_byte_is_rejected`, `tests.rs::the_multibyte_escape_byte_is_rejected`, `collection_tests.rs::reserved_and_unassigned_tags_inside_a_value_are_told_apart` |
| `ENC-R04` | Round trip | Active | Every canonical value within receiving `Limits` decodes to an equal value; prefix-free body decoding preserves trailing bytes. | `round_trip_tests.rs::random_values_round_trip` (a module with one test for each of 53 kinds), `round_trip_tests.rs::the_plans_are_the_registered_kinds_and_draw_3508_values`, `program_tests.rs::seeded_2000_written_units_read_back_from_their_bytes`, `seed_tests.rs::every_valid_seed_is_the_encoding_of_its_value`, `term_tests.rs::a_value_round_trips` (one for each of 42 kinds), `collection_tests.rs::decoded_iterators_go_on_like_the_encoded_ones` |
| `ENC-R05` | Unique spelling | Active | Every accepted byte string equals the canonical re-encoding of the decoded value byte for byte; all non-canonical spellings are rejected, with `FaultKind::InvalidEncoding` unless a limit is exceeded first. | `tests.rs::every_proper_prefix_of_an_encoding_is_rejected`, `tests.rs::a_byte_after_the_value_is_rejected`, `tests.rs::a_number_with_a_zero_as_last_digit_is_rejected`, `tests.rs::a_negative_zero_is_rejected`, `tests.rs::a_fraction_with_a_common_factor_is_rejected`, `term_tests.rs::a_term_that_its_constructor_does_not_return_is_rejected`, `term_tests.rs::every_proper_prefix_and_every_longer_input_is_rejected`, `collection_tests.rs::keys_out_of_order_or_of_an_unknown_form_are_rejected`, `collection_tests.rs::states_that_no_iterator_has_are_rejected_as_no_encoding`, `collection_tests.rs::a_stage_table_is_the_post_order_of_one_tree`, `program_tests.rs::captures_out_of_order_and_bytes_behind_a_value_are_rejected`, `seed_tests.rs::every_malformed_seed_fails_with_the_error_of_its_row`, and the tests of `ENC-R06` |
| `ENC-R06` | Rejection without panics | Active | Total panic-free decoder using checked constructors. The tests decode 10,000 deterministic mutations of 150 seeds, and the allocation check 2,000 others under a counting allocator, with a bound on the live bytes of each decoding and none left behind. | `tests/encoding_mutations.rs::mutations_0_to_2499_give_a_value_or_a_known_error`, `tests/encoding_mutations.rs::mutations_2500_to_4999_give_a_value_or_a_known_error`, `tests/encoding_mutations.rs::mutations_5000_to_7499_give_a_value_or_a_known_error`, `tests/encoding_mutations.rs::mutations_7500_to_9999_give_a_value_or_a_known_error`, `boundary_tests.rs::random_values_round_trip_and_random_mutations_are_rejected_without_a_panic`, `term_boundary_tests.rs::random_values_of_every_kind_round_trip_and_mutations_never_panic`, `collection_boundary_tests.rs::random_collections_round_trip_and_random_mutations_are_rejected_without_a_panic`, `checks/allocation/src/encoding.rs::check_mutations` and `checks/allocation/src/encoding.rs::check_declared_counts` (run by the program of the check) |
| `ENC-R07` | Receiving limits | Active (adapted) | Enforces receiving bounds strictly through kalyx's 9-field `Limits` (`max_input_bytes`, `max_output_bytes`, `max_depth`, `max_nodes`, `max_storage_bytes`, `max_integer_bits`, `max_exponent`, `max_work`) before allocation. Encoders and decoders use explicit stacks and open no frame, so `max_frames` bounds only [validating a value again](#receiving-checks-limits-and-error-mapping) and the isolation that finds the index of a real irrational `complex-algebraic`. | `boundary_tests.rs::a_wide_number_needs_exactly_its_resources_and_is_cancelled_at_every_charge`, `boundary_tests.rs::a_wide_integer_without_room_for_its_least_bytes_fails_before_its_charge`, `numeric_tests.rs::the_fixed_widths_of_numerical_fields_hold_under_every_limit`, `term_boundary_tests.rs::a_term_of_every_layer_needs_exactly_its_resources_and_is_cancelled_at_every_charge`, `term_boundary_tests.rs::a_sum_at_the_depth_limit_round_trips_and_a_deeper_one_fails_on_a_two_mebibyte_stack`, `term_boundary_tests.rs::the_encoder_the_decoder_and_the_value_model_use_one_storage_cost`, `collection_tests.rs::decoding_reports_the_first_limit_that_a_part_exceeds`, `collection_tests.rs::an_encoding_reports_all_fields_and_then_the_depth_the_nodes_the_bytes_and_the_output`, `collection_tests.rs::every_literal_that_the_default_depth_admits_is_encoded_and_read_back`, `collection_tests.rs::a_literal_one_level_deeper_is_refused_by_the_reader_and_by_the_encoding`, `collection_tests.rs::a_large_declared_count_ends_at_the_nodes`, `collection_boundary_tests.rs::a_value_of_most_kinds_needs_exactly_its_resources_and_is_cancelled_at_every_charge`, `collection_boundary_tests.rs::a_hundred_thousand_levels_round_trip_on_a_two_mebibyte_stack`, `program_tests.rs::a_condition_that_is_checked_last_comes_after_the_limits`, `program_tests.rs::the_depth_goes_through_functions_and_containers`, `program_tests.rs::a_chain_of_100000_functions_is_written_and_read_on_a_2_mib_stack` |
| `ENC-R08` | Re-verification of results | Active | Decoding a `VerifiableResult` (`0xD1`) runs the receiver's verifier; verification failure returns `FaultKind::VerificationFailure`, distinct from `InvalidEncoding` and `ResourceLimit`. | `tests.rs::only_a_verifiable_result_is_verified_and_its_failure_is_reported`, `tests.rs::malformed_stored_values_are_rejected_before_verification`, `tests.rs::an_error_of_the_verifier_ends_the_decoding_as_it_is`, `round_trip_tests.rs::changed_bytes_fail_with_the_expected_digest_and_as_stored_values` |
| `ENC-R09` | Content digests | Active | Fixed to SHA-256 (FIPS 180-4) over canonical data-value encoding bytes via the sole internal wrapper `src/digest.rs` (`sha256`, `Sha256Hasher`) over pinned `sha2 = "=0.11.1"` (`default-features = false`, compile-time software backend on hosts, enforced by `guard` and `kalyx-symbols`). | `tests.rs::value_digests_are_the_sha_256_of_the_encoding_through_the_one_wrapper`, `tests.rs::a_canonical_value_with_another_digest_fails_verification`, `round_trip_tests.rs::changed_bytes_fail_with_the_expected_digest_and_as_stored_values`, `src/digest.rs::nist_cavp_sha256_empty`, `src/digest.rs::nist_cavp_sha256_abc`, `src/digest.rs::nist_cavp_sha256_448_bit`, `src/digest.rs::nist_cavp_sha256_896_bit`, `src/digest.rs::nist_cavp_sha256_one_million_a`, `src/digest.rs::incremental_streaming_matches_one_shot_across_chunk_boundaries` |
| `ENC-R10` | Snapshot format | Deferred (release 1.0) | Format byte `0xE0` is reserved in the disjoint tag space; environment snapshot encoding and decoding land in release 1.0 ([Not yet](#not-yet)). | - |
| `ENC-R11` | Context-accounted encode and decode | Active (adapted) | Context-taking encode and decode entry points for data values and stored values (those for data values are [public](#public-entries), those for stored values inside the crate) with deterministic work charging, linear apart from [validating a value again](#receiving-checks-limits-and-error-mapping), the [number of the remaining values](#order-of-checks-and-charges) of a `Range`, an `Enumeration` or a `Zip`, the terms of polynomials in several variables, which charge one unit per variable of the ring, in decoding [deciding whether a number is a decimal](#order-of-checks-and-charges) in a function or a program, the isolation named under `ENC-R07`, and, when a `complex-roots` is encoded, comparing the polynomial of each real irrational root with those of the entries before it; snapshot context entry points deferred to release 1.0 with `ENC-R10`. | `boundary_tests.rs::encoding_and_decoding_charge_by_the_size_of_the_encoding`, `boundary_tests.rs::output_that_was_charged_before_counts_against_an_encoding`, `term_boundary_tests.rs::encoding_a_real_value_of_the_complex_kind_isolates_its_roots`, `term_boundary_tests.rs::the_work_that_is_left_changes_no_other_check`, `term_boundary_tests.rs::a_context_with_an_open_frame_decodes_as_one_with_smaller_limits`, `collection_tests.rs::the_choices_left_of_a_wide_combination_take_little_work`, `collection_boundary_tests.rs::every_representative_value_fills_the_output_exactly`, `checks/allocation/src/encoding.rs::check_values` (run by the program of the check) |
| `ENC-R12` | Error kinds and monotonicity | Active (adapted) | Maps rejections to `ResourceLimit`, `InvalidEncoding`, `VerificationFailure`, and `Unsupported` (for the reserved tags `0xC0..=0xC3`, and in encoding for a kind that a caller has registered) with strict limit monotonicity and check-order determinism. | `term_boundary_tests.rs::outcomes_are_monotone_in_every_limit`, `term_boundary_tests.rs::more_work_never_turns_a_rejected_term_into_an_exceeded_limit`, `term_boundary_tests.rs::a_rejected_term_needs_the_same_work_whatever_exponent_the_next_one_needs`, `collection_tests.rs::encoding_and_decoding_report_different_limits_of_one_value`, `tests.rs::every_kind_of_the_library_is_covered_and_a_registered_kind_is_unsupported`, `tests/encoding_mutations.rs::the_seeds_decode_to_a_value_or_to_the_error_of_their_row` |

## Testing obligations

The unit tests in `src/encoding/tests.rs` and `src/encoding/boundary_tests.rs` cover
what is implemented: the byte examples of
`verification/Kalyx/SpecTests/Encoding/Tests.lean` for the primitives, `number`,
`binary64` and stored values; one test per rejected spelling; the code tables
of the shared types and of the payload fields; one value of each of the 48 kinds other than
the collections, each with a round trip; and, for a `number` of 4,000 bits and the
`binary64` value $-0.0$, the exact limits and one less, cancellation at every charge, a
passed deadline, the state after a failure, and 256 fixed-seed random values with
mutated encodings.

`src/encoding/term_tests.rs` covers the kinds of the payload layouts, the numerical
values, `polynomial` and `assumption-scope`: for each of these 42 kinds two orders of
construction with one encoding and a round trip. For the terms, the algebraic numbers and
the results made of terms it has every example and every rejected input of
[their layouts](#payload-layouts-of-terms-algebra-roots-and-sets), and
one test per condition that is checked last. `src/encoding/numeric_tests.rs`,
`src/encoding/polynomial_tests.rs` and `src/encoding/answer_tests.rs` do the same for
the numerical values, for polynomials over each of the five rings, number fields and
their elements, and for the results of the algebra, the lists of roots, the sets and
the relations, and add the
[order of the checks](#receiving-checks-limits-and-error-mapping). The last one also
opens all 32 frames of the default limits on a stack of 2 MiB.
`src/encoding/term_boundary_tests.rs` holds the boundaries of a term with every compound
shape, of a sum of the largest depth, of a real and a complex root, of a series, of a
polynomial of three terms over $\mathbb{Q}(\sqrt 2)$, of a complex enclosure, of an
element of a number field, of a list of complex roots, of a factorization in two
variables, of a relation and of an assumption scope with entries and without; the work
of encoding and of decoding a scope, and when its count, its names and its cost are
compared with the limits; the storage cost that the encoder, the decoder and the
value model share for each of the 44 kinds of part 1, also for polynomials that are 0 or
constant and for results without a part; the [laws of
`Reval`](#parameter-for-the-parts-outside-the-specification); inputs with a term that is
not canonical under every amount of work; decoding while a frame is open; and 256
fixed-seed random values of these kinds with mutated encodings.

`src/encoding/collection_tests.rs` covers the strings, the containers and the iterators:
bytes, costs and depths of examples of
`verification/Kalyx/SpecTests/Encoding/CollectionTests.lean`; rejected keys, tags,
states and tables; each of the 44 kinds of part 1, and a random stream, inside a list and inside a stage, with
its cost and its depth; for every kind with a length a payload that no value has inside
a list, with what may follow it; the limit that is reported when a part exceeds two of
them; the states of all products of one to three sources with one to four elements each
and of all permutations and combinations of up to six, each decoded and compared with
the count and with the steps; iterators that go on after each step like the ones that
were encoded; two orders of construction with one encoding; the order of the limits, and
a table of inputs and values that holds the order of the checks limit by limit; the
integers that a range and a count give, as pending values and as elements of a list,
each read back; literals of exactly the default `max_depth` and one more; and a list of
as many numbers as the default `max_nodes` admits.
`src/encoding/collection_boundary_tests.rs` holds the boundaries of 21 representative
values, a function with two captured values, a program and a random stream among them, in
all six entries, chains of 100,000 levels and of 20,000 mixed levels on a stack of 2 MiB, and
256 fixed-seed random values with mutated encodings.

`src/encoding/program_tests.rs` has the syntax of functions and programs: the bytes of
each of its 35 shapes and of a block, the spellings, places and names that are rejected, the
exact limits, 2,000 random units of a fixed seed, and a body of 20,000 levels on a stack of
2 MiB; and the values of both kinds: captured values behind the body, the conditions that
are checked last behind the limits that the input reaches, the depth through functions and
containers, and a chain of 100,000 functions on a stack of 2 MiB.

`tests/random_streams.rs` has the streams: one input for each field that is missing, that
no stream has or that is above its limit, the storage that is compared before the first
label is read, alone and inside a list, a path longer than `max_depth` in both directions,
and the exact limits and the cancellation at every charge; and the work of both
directions.

Of the following suites, 1, 4 and 5 cover all 53 kinds. Their lists are compared with
`VALUE_KINDS`, so they fail when a kind is registered without its tests.

1. **Full value-kind round trip and unique spelling.**
   `src/encoding/round_trip_tests.rs` draws 3,508 random values, 8 to 256 of each kind.
   The seed of a kind is `0x4B41_4C59_5856_0000` plus its tag.
   - Each value is encoded, decoded and encoded again. The copy equals the value and has
     its kind and its cost, the two encodings are the same bytes, and their number is at
     most three times the sum of the nodes and the bytes of the cost, plus 12.
   - The cost has one exception. The interval around an irrational real root counts in the
     cost and is not written. `RealAlgebraic::from_root` isolates the root in the
     polynomial that it is given, which can be reducible, and the copy is isolated in the
     minimal polynomial, so the copy can cost
     [another number of bytes](#receiving-checks-limits-and-error-mapping). The two kinds
     with roots from this function here, `real-algebraic` and `real-set` (`ISOLATED` in
     the file), are compared by the nodes of the cost only.
   - Neither the encoding nor equality shows that interval, nor the rectangle around a root
     that is not real, so they are compared too: every irrational real root of a copy lies
     between the ends of the interval of the value, and the rectangles are the same.
   - A draw that gives no value of the kind is repeated, up to 64 draws, and never
     replaced by a fixed value. For each kind the test states how many different
     encodings there are at least and which variants occur, such as the five rings of a
     `polynomial`, the ten constructors of an iterator and the four monomial orders.
     The parts of a `divrem` and of a `gcdex` are expanded polynomials in one variable,
     as these kinds require, and not terms of any shape.
   - Four times for one value of each kind, a byte of its encoding is changed, and the
     result is read with the digest of the value and as a stored value of each class.
     `VerificationFailure` occurs only for bytes that are the encoding of another value.
   - Each value is displayed twice with the same bytes. A display charges each of them as
     output, and fails with `ResourceLimit` under a limit of one byte less.
   - `every_kind_of_the_table_is_registered_encoded_read_back_and_displayed` takes the
     kinds from the table of [value kinds](../../semantics.md#value-kinds). They are those
     of the registry, each is covered by the encoding, and one more random value of each
     round-trips and is displayed as above.
   - `src/encoding/tests.rs` has the two zeros, a subnormal and the largest finite
     `binary64`, and `FaultKind::Unsupported` for each tag from `0xC0` to `0xC3`.
2. **Enum code tables.** `src/encoding/tests.rs` fixes every assigned code in the five
   16-code ranges (`MathState`, `Truth`, `Evidence`, `Completeness`, `Guarantee`), in the
   [payload code tables](#payload-code-tables), among the [codes of the
   payloads](#codes-of-these-payloads) and among the class bytes of stored values, and
   tries every other byte, which fails with `FaultKind::InvalidEncoding`.
3. **SHA-256 known-answer tests.** `src/digest.rs` has the NIST CAVP SHA-256 test vectors
   (the empty message, one block, several blocks and a million bytes) and compares a
   message given in parts with the whole one. `src/encoding/tests.rs` compares the digest
   of a value with that of its encoding, computed outside the library.
4. **Deterministic mutations on the stable toolchain.** `tests/encoding_mutations.rs`
   changes the 150 seeds of `tests/support/encoding_seeds.tsv`: 84 encodings, with one of
   each kind, the other rings of a `polynomial`, a `random-stream` with the greatest
   numbers, the stages and states of iterators, empty
   and nested containers, functions that have captured functions, and values of depth 128;
   and 66 malformed inputs. `src/encoding/seed_tests.rs` compares each of the 84 with the
   encoding of a value that it constructs, and each of the 66 with its error.
   `tests/support/encoding_mutations.rs` has the six operators:
   1. flip a bit, or replace a byte;
   2. truncate, half of the time at the start of a field;
   3. append one to four bytes, or the whole input once more;
   4. overwrite the version, a tag or a code, also with reserved and unassigned ones;
   5. overwrite a base-255 integer, such as a count or a length, with one next to it, with
      one at the bounds of the limits and of machine integers, with one of up to 1,000
      digits, or with a spelling that no integer has;
   6. exchange or repeat the entries of a table, such as the keys of a `record` or a
      `map`, put the end of another seed behind the start of this one, or put another
      seed in the place of a value inside.

   Half of the mutations of a seed first put it inside one to three containers, iterator
   stages or functions that have captured it, when it can stand there, and a seed
   without a part that its operator needs is put in a list. When an operator changes a
   payload that has a length, it corrects the length half of the time, but for operators
   1 and 4, which keep the number of bytes.
   - The random choices of mutation $i$ depend on the seed of the run plus $i$ only. It
     uses operator $i \bmod 6 + 1$ and row $\lfloor i / 6 \rfloor \bmod 150 + 1$ of the
     seeds. It is decoded under the tight limits when $\lfloor i / 6 \rfloor + \lfloor i /
     900 \rfloor$ is odd, and otherwise under the default ones, so every 1,800 mutations in
     a row go through all operators with all seeds under both. The tight limits are the
     default ones but for these:

     | Limit | Default | Tight |
     | --- | --- | --- |
     | `max_work` | 100,000 | 20,000 |
     | `max_input_bytes` | 65,536 | 4,096 |
     | `max_nodes` | 8,192 | 256 |
     | `max_storage_bytes` | 262,144 | 16,384 |
     | `max_integer_bits` | 4,096 | 1,024 |
     | `max_exponent` | 4,096 | 256 |

   - `cargo test --locked` decodes the 10,000 mutations with the indices 0 to 9,999 of the
     run with the seed `0x5EED_0000_0004_0200`, in four tests.
   - Four ignored tests decode the next 100,000, with the indices 10,000 to 109,999:
     `cargo test --locked --test encoding_mutations -- --ignored`.
   - Every mutation gives either a value whose encoding is the mutated input byte for
     byte, or an error of the kind `ResourceLimit`, `InvalidEncoding` or `Unsupported`,
     the last one only when the input has a byte from `0xC0` to `0xC3`. None panics or
     ends with `FaultKind::Internal`, and `Context::retained()` is 0 after each. The value
     is encoded again with a `max_work` of 10,000,000, since [encoding can take more work
     than decoding](#receiving-checks-limits-and-error-mapping).
5. **Vectors and the public entries.** `vectors/value_encoding.tsv` has the 150 seeds as
   plain bytes, each with its error or with the SHA-256 digest, computed outside the
   library. `tests/encoding_commands.rs` reproduces every row by the functions of the
   library and by the three operations in a session, encodes an answer of every variant of
   `Answer`, and checks the inputs of `decode-value`, the parts of a decoded list, a number
   of 1,000,000 bits, exact limits and cancellation at every charge point, values of the
   greatest depth on a thread stack of 2 MiB, and 3,000 random requests of a fixed seed.
6. **Allocation check.** The program in `checks/allocation/`, which has a counting global
   allocator, decodes and encodes too (`checks/allocation/src/encoding.rs`).
   - It decodes 2,000 mutations of the same seeds, those with the indices 0 to 1,999 of
     the run with the seed `0x5EED_0000_0014_0200`, each under the default and under the
     tight limits. The live bytes that decoding an input of $\ell$ bytes adds are at no
     time more than

     ```math
     65536 + 8 \ell + 1024 N + 8 B + 16 W
     ```

     for a `max_nodes` of $N$, a `max_storage_bytes` of $B$ and a `max_work` of $W$, and
     after every decoding 0 bytes are left. The factors follow from the sizes of the types
     of the library and the growth of its buffers. This is a bound of the check and no
     promise to a caller: `Limits` bound the logical costs of a request, not the bytes
     that it allocates.
   - Seven inputs that declare a count and have nothing behind it are refused under both
     limits with at most 16,384 live bytes more than before: a list of $2^{64} - 1$
     elements; a list, a tuple, a record, a map and the stages of an iterator with 8,000
     entries; and a product of 8,191 sources. The default limits admit the last six
     counts, and these inputs fail with `InvalidEncoding` at the first missing entry, so no
     room is made for entries that are not read.
   - One value of each kind is encoded, decoded and encoded again; encoded with a
     `max_output_bytes` of one less than it needs, which fails with `ResourceLimit` and
     charges no output; cancelled in the middle and at the last check of its encoding
     and of its decoding; and hashed into a cache key as a dependency, cancelled at the
     same two places and then whole. Each of the four runs 100 times and leaves 0 bytes.

## Formal specification partition

The tier A2 Lean formal specification (`Kalyx.Spec.Encoding.*`,
`Kalyx.Statements.Encoding.*`, `Kalyx.SpecTests.Encoding.*`) partitions all 53
constructible release 0.3 value kinds plus the 4 reserved non-constructible
slots (57 disjoint slots total) across three parts, excluding environment
snapshots (`0xE0`, deferred to release 1.0) and exact matrices (`0x60..=0xBF`,
deferred to release 0.4):

| Part | Constructible kinds | Wire tags and scope |
| --- | --- | --- |
| Part 1 | 44 | All 37 release 0.1-0.2 kinds (`0x00..=0x24`), 7 release 0.3 kinds (`0x40..=0x43`, `0x4C`, `0x4E`, `0x4F`), the 4 reserved slots (`0xC0..=0xC3` -> `FaultKind::Unsupported`), stored-value classes (`0xD0..=0xD2`), reserved snapshot marker (`0xE0`), escape sentinel (`0xFF`), carrier primitives, five shared enum 16-code tables, parameterized content digests, receiving limits, and context-accounted entry points. |
| Part 2 | 6 | Collection kinds (`0x44` `text`, `0x45` `list`, `0x46` `tuple`, `0x47` `record`, `0x48` `map` with typed `MapKey`) and base iterator (`0x49`, stage tags `0x00..=0x04` and `0x07`) with boundary `max_depth` enforcement. |
| Part 3 | 3 | Session and procedural kinds (`0x4A` `user-function`, `0x4B` `program`, `0x4D` `random-stream`), higher-order iterator stages (`0x05 Map`, `0x06 Filter`), and the stored values and context-accounted entry points for the kinds of all parts. |

Parts 2 and 3 keep the definitions and the statements of Part 1 as they are. They share
one codec, `DataValue.encode` and `DataValue.decode`, which covers the kinds of all three
parts and agrees with the codec of Part 1 on every input whose tag is not one of their
nine. The codec of Part 1 fails on those nine with `InvalidEncoding`. Part 3 adds its
kinds and stages to the definitions of Part 2, so the statements of Part 2 speak of them
as well.

### Parameter for the parts outside the specification

Part 1 writes the storage cost, the fields and the acceptance conditions of 16
kinds in full. The payloads of the other 28 (the 26 structured kinds, `query` and
`relation`) stay opaque bytes, and irreducibility, roots and isolating data stay
outside. The specification takes them as a parameter, `Reval`
(`Kalyx.Spec.Encoding.Values`), whose functions say of a payload whether it is
acceptable, what it costs, how deep it is and which limit a field inside it
exceeds; of a minimal polynomial and an index, whether they name a root of the
kind and how the root is isolated; and of anything that decoding validates again,
which limit that exceeds. Its laws ask for positive costs, for answers that a
larger limit never turns into an exceeded one, and for independence of `max_work`.
The statements quantify over every such parameter. An implementation of the
encoding supplies one and shows the laws for it, by proof or by test, with the
cost formulas that the component contracts give for the 28 kinds.

For the kinds of the
[payload layouts](#payload-layouts-of-terms-algebra-roots-and-sets)
the code supplies it, and tests in `src/encoding/term_boundary_tests.rs` show the
laws on one value of each kind and on rejected inputs:

| Law | Test |
| --- | --- |
| `cost_pos`, and the cost and the depth of a payload are those of its value | `the_fields_of_a_payload_cost_and_reach_what_their_value_does` |
| `over_mono`, `recheck_mono` | `outcomes_are_monotone_in_every_limit`, `a_rejected_term_needs_the_same_work_whatever_exponent_the_next_one_needs` |
| `over_work`, `recheck_work` | `the_work_that_is_left_changes_no_other_check` |

Part 3 has two more parameters, on which Part 1 does not depend:

- `CommandTable` (`Kalyx.Spec.Encoding.Programs`) is the table of the commands that a
  program may run, with the numbers of their operands and the words that may stand at
  each position. The specification lists no command. Its statements quantify over every
  table, and another table changes neither the bytes of a value nor an error other than
  `InvalidEncoding`.
- `Applying` (`Kalyx.Spec.Encoding.Stepping`) says what a user function gives for an
  argument, a value or nothing. It is only a parameter of the steps of an iterator. What
  the statements about steps need of it is `ApplyLaws`: the results are values that the
  library can hold, and they depend on the function and the argument only up to
  canonical form.

`IteratorResumption` needs more of `Reval` than its laws. An integer that a range or a
count yields is a `term`, whose payload is opaque to the specification, so a `Reval` may
refuse it, and then a `Zip` that waits with such an integer has a state that does not
decode. Where the statement says that a state decodes, or that the library can hold what
a step yields, it asks for `Reval.AcceptsIntegers` (`Kalyx.Spec.Encoding.Stepping`): for
every integer the payload that is its one [node](#term-nodes) is accepted.
`SessionKindWitnesses` gives a `Reval` that meets this. That the code meets it has no
proof yet; it is left to a later refinement of the iterators and of this codec.

`Kalyx.Spec.Encoding.Acceptance` defines
[the values that the library can hold](#values-that-the-library-can-hold), apart
from the canonical spelling that every value has. `DataValue.Accepted` in
`Kalyx.Spec.Encoding.Collections` adds the conditions on functions and programs.

### Registered Part 1 statements

Part 1 registers 15 statements in `verification/statements.json` under the
`encoding` lane in `verification/lanes.json`. All 15 are proved:

1. `Kalyx.Statements.Encoding.Base255VarintCodec`
2. `Kalyx.Statements.Encoding.SignedIntAndFractionCodec`
3. `Kalyx.Statements.Encoding.Binary64U64AndIdentifierCodec`
4. `Kalyx.Statements.Encoding.DisjointTagSpaceAndThreePartPartition`
5. `Kalyx.Statements.Encoding.SharedEnumSixteenCodeTables`
6. `Kalyx.Statements.Encoding.Binary64AndAlgebraicCanonicalIdentity`
7. `Kalyx.Statements.Encoding.CanonicalizationAndErasedPolyCost`
8. `Kalyx.Statements.Encoding.DataValueRoundTripAndSoundness`
9. `Kalyx.Statements.Encoding.DataValueInjectivityAndDigests`
10. `Kalyx.Statements.Encoding.StrictRejectionAndReservedSlots`
11. `Kalyx.Statements.Encoding.StoredValueCodecAndVerification`
12. `Kalyx.Statements.Encoding.LimitMonotonicity`
13. `Kalyx.Statements.Encoding.ContextAccountedEntryPoints`
14. `Kalyx.Statements.Encoding.CoreCodecAndErasedPolyCostWitnesses`
15. `Kalyx.Statements.Encoding.RejectionStoredAndLimitEdgeWitnesses`

### Registered Part 2 statements

Part 2 registers 12 statements in `verification/statements.json` under the same lane.
With Part 3 they cover its kinds and stages too, and all of them are proved so. Like
those of Part 1 they hold for every
[parameter](#parameter-for-the-parts-outside-the-specification) `Reval`, and those about
decoding for every table of commands, but for `CompositeWitnesses`, which gives
examples:

| Statement of `Kalyx.Statements.Encoding` | Content |
| --- | --- |
| `CompositeCanonicalization` | The canonical form, in which atoms are canonical and the keys of records and maps and the names of captures ascend, is idempotent and keeps kind, tag and well-formedness; sameness is an equivalence; costs are positive. |
| `CompositeRoundTripAndSoundness` | `decode` accepts an input exactly when it is the encoding of a canonical, well-formed value that the library can hold and that fits the limits; the encoding of a value over the limits fails with `ResourceLimit`, and one within them that the library cannot hold, for an atom or for a condition of a program or a function that is checked last, with `InvalidEncoding`. |
| `CompositeInjectivityAndDigests` | Encodings are equal exactly for the same value, and digests follow. |
| `CompositeStrictRejection` | Empty, truncated, prolonged and too long input, wrong versions, and reserved and unknown tags at the top and inside a value. |
| `MapKeyTagAndCanonicalOrder` | The three kinds of map keys and their encodings; the order of keys; entries given in another order encode alike; unordered or repeated keys or names of captures, unknown key tags and other bytes than `0x00` and `0x01` of a truth key fail with `InvalidEncoding`. |
| `CompositeLimitMonotonicity` | Larger limits change no result other than a `ResourceLimit`. |
| `CompositeDepthBoundary` | The depth of every kind and stage, that of a function and a program from the depth of their syntax, and `max_depth` as a sharp boundary of decoding. |
| `CompositeExtendsPartOne` | On the kinds and tags of Part 1 this codec is the one of Part 1. |
| `CompositeCostAgreement` | The costs are those of the value model; the costs of iterators and programs; an iterator with the forecast $n$ gives at most $n$ values, and exactly $n$ when it is done, and one that never finishes is never done. Without a `Filter`, and when no function stops it, it gives exactly $n$ values, or values without end. |
| `IteratorCanonicalStages` | A stage tree has exactly one table and a table at most one tree; every other table, every illegal state, syntax that does not fit its place and every unknown stage tag fails with `InvalidEncoding`, and so does a cursor or an enumeration whose first source is not a `list`, unless the tag there is reserved. |
| `IteratorResumption` | A decoded iterator gives, skips, stops and ends like the one that was encoded, from any state and for any number of steps, for user functions that meet `ApplyLaws`; that its state decodes, and that the library can hold what it yields, holds for each `Reval` that [accepts the integers of ranges and counts](#parameter-for-the-parts-outside-the-specification); one that is done or stops keeps its state. |
| `CompositeWitnesses` | Bytes, costs and depths of a value of each kind of Part 2, each kind of key and each stage without a function, and one refusal for each main rule. |

### Registered Part 3 statements

Part 3 registers the statements of this table in `verification/statements.json` under
the same lane, and all of them are proved. They are about every parameter `Reval` and
every table of commands, but for the last one, which gives examples:

| Statement of `Kalyx.Statements.Encoding` | Content |
| --- | --- |
| `ProgramShapeTable` | The [table of the syntax](#syntax-of-functions-and-programs), row by row: the code of each shape, the places of its child nodes, the conditions on its own data that are checked while reading and last, its cost and its depth. |
| `ProgramSyntaxCodec` | Which codes stand in which place; reading syntax gives exactly the trees that fit their place and the limits, from their own bytes; any other code and an empty block fail with `InvalidEncoding`; the table of commands decides last, and only which values are accepted; the 38 built-in names, and the codes of constants, truth values, relations, properties and modes, one by one. |
| `UserFunctionEncoding` | The bytes, the cost and the conditions of a function; decoding changes only the captured values, to their canonical form and order; a repeated parameter and a capture out of order fail where they are read. |
| `RandomStreamEncoding` | The bytes, the cost and the depth of a stream; the bounds of its counter, of the length of its path and of its labels, in this order; another algorithm fails with `InvalidEncoding`. |
| `HigherOrderStages` | The forecasts, the rows and the steps of a `Map` and a `Filter`, the conditions of their function, and a `Zip` with a side whose state does not tell or that stops. |
| `StoredCompositeValues` | The stored form of every data value: equal encodings exactly for the same class and value, round trip, the verification of a `VerifiableResult` after every other check, the limits, agreement with Part 1 on its values, and that a stored value counts as verified in every class but `ExpensiveResult`. |
| `CompositeContextEntryPoints` | The four entry points that charge a context, for every data value and stored value: their outcome is that of the encoder or the decoder and does not depend on `max_work` once it suffices; what a checked encoder returns for a value that the library can hold decodes to the canonical value when decoding stays within the limits; for every value, a checked encoder returns the encoding when the fields and the depth of the canonical value, the cost at hand and the length of the output stay within the limits, and fails with a `ResourceLimit` otherwise; agreement with Part 1 on its values; and for every value and input, whatever is observed and with or without a deadline, the context afterwards is the one that the charges leave, and the outcome is the failure of the charge that fails or, when none fails, that of the encoder or the decoder. |
| `SessionKindWitnesses` | Bytes, costs and depths of programs in which every code stands, of functions, of a stream and of a `Map` and a `Filter`, one refusal for each main rule, and the limits that are exceeded first; functions that meet `ApplyLaws`, a `Reval` that accepts the integers of ranges and counts, and a `Zip` that waits with such an integer, whose state decodes. |

One clause of `CompositeContextEntryPoints` is not claimed of the code. The checked
encoder of the specification fails only when a field, the depth, the cost at hand or the
length of the output exceeds its limit. That of the code also isolates the roots of the
polynomial of every real irrational `complex-algebraic` in the value, to find its [index
on the wire](#erased-polynomials-0x4e-and-algebraic-numbers), and fails with
`ResourceLimit` when the isolation exceeds a limit. With a `max_frames` of 0 and the
other limits at their defaults, the specification encodes $\sqrt 2$ as a
`complex-algebraic` in 14 bytes, and the code fails with `LimitField::Frames`. A value
without such a number is encoded as the clause says. The next version of the
specification is to add this step. The other clauses speak,
for the code, of its own encoder.

## Extractability

The encoding modules follow the
[provable Rust subset](../../conventions/provable-subset.md) and are checked by
the `subset` step of `cargo xtask check`:

```paths
src/encoding.rs
src/encoding
```

`src/digest.rs` isolates the external `sha2` dependency outside the pure
specification core, and the conversion between integers and base-255 digits is
in the `number` module, which wraps the arbitrary-precision integers; neither
is in the block. `src/encoding/cache_key.rs` is in the block and keeps to the subset, but
it is at tier A1 and outside the specification, as the
[dependencies contract](../dependencies/contract.md#extractability) states. The rest of
the component is specified at tier A2 (specification checked;
not part of the tier A3 coverage ratchet), covering carrier primitives, tag
dispatch, canonical round trip, unique spelling, receiving limit checks, and
error-kind monotonicity.

## Not yet

| Capability | Planned release | Notes |
| --- | --- | --- |
| Environment snapshots (`ENC-R10`, format byte `0xE0`) | 1.0 | The byte is reserved. Until then it fails with `InvalidEncoding`. |
| Saving and restoring the random streams of a session | 1.0 | The state of a stream is one `random-stream` value (`0x4D`): its algorithm, key, counter and path. Its encoding is implemented, and `src/encoding/tests.rs::a_stream_that_is_read_back_continues_where_it_stood` tests it. |
| Saving and restoring the bindings and the version of a session | 1.0 | Each binding holds one value. The encoding of a value of every answer is implemented, and `tests/encoding_commands.rs::an_answer_of_every_variant_is_encoded_as_the_value_that_a_session_stores` tests it. The names, their order and the version counter are not values; how they are written belongs to the snapshot format. |
| Saving and restoring the user functions and the programs of a session | 1.0 | Each is one value, a `user-function` (`0x4A`) with the values that it has captured or a `program` (`0x4B`). Their encodings are implemented, and `src/encoding/program_tests.rs::a_function_is_written_with_its_captures` and `src/encoding/program_tests.rs::every_container_holds_a_function_and_a_program` test them. |
| Saving and restoring the session-scoped assumptions | 1.0 | The state is one `assumption-scope` value (`0x4F`), the empty scope for a session without assumptions. Its encoding is implemented, and `src/encoding/term_tests.rs::a_scope_with_each_of_the_masks_round_trips` tests it; its place in a saved session belongs to the snapshot format. |
| Public entries for stored values, and decoding with an expected digest | 1.0 | The environment snapshots are the first format that stores values. Until then `encode_stored`, `decode_stored` and `decode_value_with_digest` are implemented and tested inside the crate, and no production code calls them. |

A snapshot has no history of the interactive session to keep: release 0.3 has none.

## Current deviations

None: the code and the tests follow every rule above. The formal specification leaves
out one step of the encoder, which the paragraph after the [statements of Part
3](#registered-part-3-statements) describes.

Every value kind has an exact storage cost formula in its component contract, so the
storage-cost constant deviation of
`cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:docs/domains/cross-cutting/stable-encoding/contract.md`
does not apply to kalyx.
