# Stable value encoding and digests

This contract specifies the canonical binary value encoding, stored value
classification, content digests, receiving limit checks, error mapping, and
mutation testing obligations for release 0.3 of kalyx. It fixes the wire
format, version byte, disjoint 1-byte tag space, shared enum code ranges,
composite canonical forms, and digest crate requirements. The value kinds that
the code covers so far are listed below; the rest is planned.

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
pure-computation cache key specification and planned public `kalyx::encoding`
and command entry names (`encode_value`, `decode_value`, `value_digest`,
`compute_cache_key`, `encode-value`, `decode-value`, `value-digest`) are
specified in
[dependency extraction and pure-computation cache keys](../dependencies/contract.md#pure-computation-cache-key-specification).

**Status.** Implemented, inside the crate only (`src/encoding.rs` and
`src/encoding/`): the carrier primitives, the version byte, the tag dispatch,
the five shared enum code tables, the framing of the three stored classes, the
content digest, and 30 value kinds: `number` (`0x17`), `binary64` (`0x4C`), the
four [numerical values](#numerical-values-0x40-to-0x43) (`0x40` to `0x43`),
[`polynomial`](#erased-polynomials-0x4e-and-algebraic-numbers) (`0x4E`), and 23
kinds of
[terms, algebra, roots and sets](#payload-layouts-of-terms-algebra-roots-and-sets)
(`0x00` to `0x02`, `0x06`, `0x0A`, `0x0F` to `0x11`, `0x15`, `0x16`, `0x18` to
`0x24`). The other kinds of the
[value-kind registry](../value/contract.md#value-kind-registry-table), 13 of the
[first part](#formal-specification-partition), the five collections and `iterator`,
fail with `FaultKind::Unsupported` in both directions until their payloads are
implemented. No public entry point calls these functions yet. The internal SHA-256
wrapper (`src/digest.rs`, exposing crate-internal `sha256` and `Sha256Hasher`) is
implemented and verified against NIST CAVP test vectors. The requirement IDs
`ENC-R01` through `ENC-R12` are carried from the reference stable-encoding
contract at
`cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:docs/domains/cross-cutting/stable-encoding/requirements.md`
and are never renumbered or reused.

## Scope

- **Included in release 0.3 (planned).**
  - Canonical binary data-value encoding and decoding for all 53 constructible
    value kinds registered in the
    [value-kind registry table](../value/contract.md#value-kind-registry-table),
    including collections, iterators, user functions, programs, `binary64`,
    `random-stream`, `polynomial`, and `assumption-scope`.
  - Recognition and deterministic `FaultKind::Unsupported` rejection of the 4
    reserved non-constructible value tags (`0xC0..=0xC3`).
  - Stored-value framing for the three stored classes (`Data`,
    `VerifiableResult`, and `ExpensiveResult`) with receiver re-verification of
    `VerifiableResult` payloads.
  - Content digests over canonical data-value encodings using SHA-256
    (FIPS 180-4) through a single internal wrapper module over pinned
    `sha2 = "=0.11.1"`.
  - Context-accounted encoding and decoding entry points enforcing receiving
    `Limits` before allocation, with deterministic stable-toolchain mutation
    and counting-allocator fuzzing.
- **Deferred to later releases.**
  - Exact matrices (`0x60..=0xBF` range): release 0.4.
  - Multidimensional arrays: release 0.5.
  - Typed columns, data tables, and constructible `distribution` (`0xC2`):
    release 0.6.
  - Constructible `quantity` (`0xC0`), `date` (`0xC1`), and `geometry` (`0xC3`):
    release 0.7.
  - Environment snapshot format (`ENC-R10`, format byte `0xE0`): release 1.0.

## Wire format and primitives

### Carrier primitives and version byte

- **Custom canonical binary format.** The wire carrier is the custom byte
  format of the reference encoding (not CBOR):
  - **Unsigned integers (base-255 varint):** little-endian base-255 digits in
    `0x00..=0xFE`, terminated by `0xFF`. Zero is encoded as the empty digit
    sequence followed by `0xFF` (`[0xFF]`). Trailing zero digits (`0x00`
    immediately before `0xFF`) are non-canonical and rejected with
    `FaultKind::InvalidEncoding`.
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
`FaultKind::InvalidEncoding`. The codes of the fields of terms are
[listed with their payloads](#codes-of-these-payloads).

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

## Payload rules for key release 0.3 value kinds

### Values that the library can hold

Decoding returns only values that meet every condition which their types state of
their own fields. An input with a canonical spelling that breaks one of these
conditions fails with `FaultKind::InvalidEncoding`. Two things are not such
conditions: whether a result follows from the operands that it was computed from,
where the [common rules](#common-rules-of-the-payloads) say what is left to the
receiver, and whether an iterator reaches the pending value of a `Zip`, as described
at the end of this section. The following is rejected only after every limit that
decoding [reaches](#checks-of-these-payloads) has been checked:

- a symbol, a polynomial variable or a key of an assumption scope named `pi`,
  `i` or `undefined`;
- a composite modulus of a prime field, a reducible minimal polynomial, a root
  index that names no root of the kind, or an embedding index that is not below
  the degree of the number field;
- a `query` whose truth value is not the one that its evidence establishes, or a
  `relation` that is `Complete` with a residual or incomplete without one;
- a numerical value outside those [conditions](#numerical-values-0x40-to-0x43) of
  its constructor that are checked last;
- a payload of any other kind that can be read but is not the canonical payload of
  a value. One that cannot be read is rejected
  [where reading stops](#checks-of-these-payloads).

Other conditions show in the fields themselves and are checked where these are
read, before the limits that come later: the modulus of a prime field is at least
2 and that of a residue ring at least 1, a residue lies strictly between zero and
its modulus, and a numerical value meets the conditions that are checked while its
fields are read.

A `text`, `list`, `tuple`, `record` or `map` adds no condition that is checked last;
the values inside it have theirs. For an iterator, decoding checks the conditions of
[its stages](#composite-iterators-user-functions-and-programs) and no others. The
pending value of a `Zip` is any value that can be decoded: that it is the one that
the left stage gave last is not checked, so an encoding can hold a pending value that
no iterator of the library has reached.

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
      during decoding so a sender cannot forge an inconsistent forecast. It is
      the number of values that the stage still gives: `source_len - index` of a
      cursor, the integers of a range from `next` to its end, and the position
      lists of an enumeration from `positions` on, or 0 when it is `done`. A
      `Count` and a `Repeat` never finish. A `Zip` has the smaller forecast of its
      two sides, the left one plus 1 when a value is pending.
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
    - `0x05 Map(src_idx, UserFunction)` with `src_idx == self_idx - 1`
      (reserved for higher-order iteration);
    - `0x06 Filter(src_idx, UserFunction)` with `src_idx == self_idx - 1`
      (reserved for higher-order iteration);
    - `0x07 Repeat(value)`, which gives the value body that it holds forever.
  - `next`, `index` and `positions` name what the stage gives next. There is no
    stage for "finished": a finished stage is written in its last state, a range
    that has stepped to or beyond its end with `next = end`, and a finished `Zip`
    keeps a pending value.
  - Any unknown stage tag, out-of-bounds or cyclic stage index, non-canonical
    stage ordering, index permutation, shared/aliased stage reference, unpruned
    unreachable stage, out-of-range cursor, zero step, or invalid enumeration
    state fails decoding with `FaultKind::InvalidEncoding`, guaranteeing a
    unique wire spelling (`ENC-R05`). Decoding produces an iterator whose
    remaining output sequence is identical to the original.
- **User function (`0x4A`).** Encoded as `(name, mode, parameter_list,
  canonical_body_ast, frozen_captures)` where `mode` is `Immediate` or
  `Delayed`, `parameter_list` holds distinct valid identifiers,
  `canonical_body_ast` is the compiled canonical AST (no raw source text,
  spans, or whitespace), and `frozen_captures` is a sequence of `(name,
  value_body)` pairs in strictly ascending UTF-8 key order. Duplicate
  parameters, unsorted or duplicate capture keys, or malformed AST nodes fail
  with `FaultKind::InvalidEncoding`.
- **Program (`0x4B`).** Encoded as the compiled canonical statement-block AST
  without raw source text, spans, or whitespace.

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

This section fixes the payload bytes of 23 kinds: `term` (`0x00`) and the forms
of a term other than a number (`0x18` to `0x22`), the results made of terms
(`0x01`, `0x02`, `0x06`, `0x0A`, `0x0F`), the algebraic numbers (`0x10`,
`0x11`), the number fields and their elements (`0x15`, `0x16`), and `truth` and
`evidence` (`0x23`, `0x24`). The [common rules](#common-rules-of-the-payloads)
also bind the kinds of [part 1](#formal-specification-partition) whose fields are
not written out yet: the other results of the algebra, the lists of roots, the
real sets and the relations. They do not bind the containers and iterators of
part 2: a value inside one of these is written with its tag and, when its kind
has one, its length, but without the version byte.

Below, `uint` is an unsigned integer, `int` a signed one, `frac` a signed
numerator followed by its denominator in lowest terms, and `name` an identifier,
all as in [carrier primitives](#carrier-primitives-and-version-byte). `node` is
a [term node](#term-nodes), `value` and `cond` are nodes of the two classes, and
`scope` is an [assumption scope](#assumption-scopes-0x4f). `n: uint, n x name`
is a count and then that many names. `[...]` marks an
[optional field](#codes-of-these-payloads).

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
   it. Names are ordered by their UTF-8 bytes.
6. **A name that all parts share is written once**, before the first part that
   uses it. A polynomial in that name is then a count and its nonzero
   `(degree, coefficient)` pairs in strictly ascending order of the degree, with
   the rules of [`0x4E`](#erased-polynomials-0x4e-and-algebraic-numbers); a
   polynomial in several shared names writes the exponents of a term as pairs of
   a variable index and a positive exponent.
7. **Nothing that follows from other fields is written**: no storage cost, no
   depth, no isolating data, no second copy of a scope. **A field with only one
   possible value is not written** either, such as the name of the generator of a
   number field, which is always `a`. A field that other fields fix only in special
   cases is always written, such as the index 0 of a rational `real-algebraic`.
   Three fields are exceptions: the truth value of a `query`, which its evidence
   fixes; the number of arguments of a `call`, which the registry fixes for every
   function; and the option byte of the residual of a `relation`, which its
   completeness fixes. The specification puts the first in front of the length; the
   other two let a payload be read without the registry and without the codes in
   front of its length. Whether such a field agrees with the others is
   [checked last](#checks-of-these-payloads). The endpoints of `roots` do not
   follow from its other fields and are written.
8. **A nested algebraic number** has the fields of `real-algebraic` or
   `complex-algebraic`, without a tag.
9. **Decoding checks what a value says of its own fields, not what it was
   computed from.** It checks the conditions that the type of the value states
   of its own fields. The lists under
   [checks of these payloads](#checks-of-these-payloads) name them for each
   kind, and a condition that they do not name is not checked. Decoding does not
   check that a quotient belongs to some division, that the cofactors of a
   `gcdex` can belong to its gcd, for which they would have no common factor or,
   for the gcd 0, both be 0, or that a `series` is the one of its source. A
   `divrem` and a `gcdex` do not record their operands, and repeating a
   computation would tie old encodings to the present algorithm. A receiver that
   needs the claim checked stores the value as a `VerifiableResult`.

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
shape, so there is no second table of codes. A node of shape `0x22` is a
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
| `function-value` (`0x06`) | length, term (`value`), condition (`cond`), `scope` |
| `query` (`0x0A`) | truth code, evidence code, length, `[condition (cond)]`, `scope` |
| `series` (`0x0F`) | length, `name` of the variable, `order: uint`, the three fields of the source `function-value`, center (`value`), `[n: uint, n x (exponent: int, coefficient (value))]`, condition (`cond`) |
| `real-algebraic` (`0x10`) | the own data of `0x19` |
| `complex-algebraic` (`0x11`) | the own data of `0x1A` |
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
- **Rational values.** In `0x10` and `0x11` a rational number $q$ is the root of
  $x - q$ with the index 0: `01 10 01 FF 01 FF FF 01 01 FF 02 FF FF` is
  $\frac{1}{2}$, and `01 10 01 FF FF FF` is 0, whose polynomial $x$ has no lower
  coefficient.

#### Checks of these payloads

Decoding goes through a payload from left to right, with an explicit stack of
open nodes, and stops at the first check that fails; only step 5 leaves a
failure to a later step. The kinds without a length skip steps 1, 2 and 4, and
add their cost in step 6 only.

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
   byte of the name `a` after its pair.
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
needs the length of the payload before it writes the payload.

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
| Bytes of a name | `max_input_bytes` | `InputBytes` |
| Count of lower coefficients of `0x19` and `0x1A`, nested or not | `max_input_bytes` | `InputBytes` |
| Count of lower coefficients of `0x10`, `0x11`, `0x15` and `0x16`; every other count | the nodes that `max_nodes` leaves after the cost added so far | `Nodes` |

- Every counted item other than a coefficient of `0x19` or `0x1A` costs at least
  one node, so a count beyond the nodes that are left could not succeed. It is
  compared before anything is allocated for the items. No list is allocated by
  its declared count: the items are stored as they are read, so an input of a few
  bytes that declares many items allocates nothing for them.
- An algebraic constant holds its minimal polynomial with all $d + 1$
  coefficients. Their cost, at least $8 (d + 1)$ bytes, is compared with
  `max_storage_bytes` before the dense form is allocated, so a large degree with
  few coefficients allocates nothing.
- **Depth.** A number, a constant and a symbol have depth 1 and every other node
  one more than its deepest child, the symbol and number nodes of a formal call
  included. The depth of a value with several terms is the largest of theirs; a
  scope adds none. `truth`, `evidence`, `real-algebraic`, `complex-algebraic`,
  `number-field` and `field-element` have depth 0.

**Checked where the field is read**, with `InvalidEncoding`: the spelling of
every primitive; unassigned codes; a shape byte outside the table or of the
wrong class; a count below the minimum of its shape; the ascending order of the
names of a scope or a substitution, of the degrees of a minimal polynomial, and
of the exponents of a series; a minimal polynomial of degree 0, and in it a lower
degree that is not below the degree or a lower coefficient of 0, which is
rejected when its numerator has been read, without reading the denominator; a mask
that is none of the 26; the order 0 of a derivative; an exponent of a series
that is not less than its order; an embedding code other than `0x00` and `0x01`;
and in the element of a number field a degree that is not above the one before it
or not below the degree of the field, which is compared with its limit first, and a
coefficient 0, which is rejected when its numerator has been read, without reading
the denominator. The coefficients of a product and of a sum may be 0, as in the
canonical term $0 \cdot x^{-1}$.

**Checked last**, after every limit that decoding reaches (step 5 says where it
stops), also with `InvalidEncoding`:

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

So a payload whose fields cannot be read is rejected where reading stops, and a
payload that can be read but is not the payload of a value is rejected after
every limit that decoding reaches.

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

The version, the tag and the length take at most 12 bytes, the length being
below $2^{64}$. **Every encoding of this section therefore has at most
$3 (N + B) + 12$ bytes for a value that costs $(N, B)$.**

#### Examples

Every line is a complete encoding; $(N, B)$ is the storage cost, which for
`real-algebraic` and `complex-algebraic` depends on their isolating data.

| Kind | Value | Bytes | Cost |
| --- | --- | --- | --- |
| `term` | the symbol $x$ | `01 00 04 FF 1B 01 FF 78` | $(1, 1)$ |
| `divrem` | $x^2 + 1$ divided by $x$: quotient $x$, remainder 1 | `01 01 0A FF 1B 01 FF 78 17 00 01 FF 01 FF` | $(2, 6)$ |
| `gcdex` | $x$ and $x + 1$: cofactors $-1$ and 1, gcd 1 | `01 02 12 FF 17 01 01 FF 01 FF 17 00 01 FF 01 FF 17 00 01 FF 01 FF` | $(3, 15)$ |
| `function-value` | `log(x)` where `x != 0`, with $x$ positive | `01 06 1E FF 1C 03 FF 6C 6F 67 01 FF 1B 01 FF 78 22 02 01 1B 01 FF 78 17 00 FF 01 FF 01 FF 01 FF 78 0A` | $(7, 29)$ |
| `query` | true and proved, no condition, with $x$ positive | `01 0A 11 20 07 FF 00 01 FF 01 FF 78 0A` | $(3, 11)$ |
| `query` | unknown, with the condition `x != 0` and an empty scope | `01 0A 12 23 0E FF 01 22 02 01 1B 01 FF 78 17 00 FF 01 FF FF` | $(5, 20)$ |
| `series` | `exp(x)` at 0 to order 2: $1 + x$, condition `true` | `01 0F 2F FF 01 FF 78 02 FF 1C 03 FF 65 78 70 01 FF 1B 01 FF 78 22 01 FF 17 00 FF 01 FF 01 02 FF 00 FF 17 00 01 FF 01 FF 00 01 FF 17 00 01 FF 01 FF 22 01` | $(11, 79)$ |
| `real-algebraic` | $\sqrt{2}$: $x^2 - 2$, index 1 | `01 10 02 FF 01 FF FF 01 02 FF 01 FF 01 FF` | - |
| `complex-algebraic` | the real root of $x^3 - 2$, index 2 of all roots | `01 11 03 FF 01 FF FF 01 02 FF 01 FF 02 FF` | - |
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

### Wire length and storage cost

The wire length of a value is at most a constant times its storage cost plus a
constant for its fields of fixed width; for the payload layouts the constants are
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
  - Input byte length is checked against `max_input_bytes`, encoded output
    bytes against `max_output_bytes`, work is charged linearly in input/output
    size against `max_work` (with the charged amount independent of the
    `max_work` limit value), integer widths against `max_integer_bits`,
    exponents/degrees against `max_exponent`, and retained storage against
    `max_nodes` and `max_storage_bytes` before allocating variable-length
    containers.
  - Nesting depth across terms, collection containers, iterator stages, and
    closure capture layers is enforced at the encode/decode boundary against
    `max_depth` (default `128`), failing with
    `ErrorKind::ResourceLimit` naming `LimitField::Depth`. A leaf term (a number,
    a constant, a symbol or an algebraic constant) has depth 1. A container and an
    iterator stage each count 1 more than the deepest value, source or child stage
    inside, so a list that holds a number has depth 2 and an empty list depth 1. A
    `text` has depth 0, and map keys, record keys and the envelope of an iterator
    count nothing.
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
  | Order of a series and the exponents of its coefficients | `min(max_exponent, floor((2^63 - 1) / 8))` | `Exponent` |
  | Modulus of a prime field | `min(max_integer_bits, 32)` bits | `IntegerBits` |
  | Requested, working and ball bits; the bits of a `precision` plus its maximum guard | `min(max_integer_bits, 2^32 - 1)` | `IntegerBits` |
  | Initial guard of a `precision` | `2^32 - 1` | `IntegerBits` |
  | Maximum iterations of a `precision` | `2^64 - 1` | `IntegerBits` |

  Inside a value of the [first part](#formal-specification-partition), sums of
  storage costs saturate at `2^64 - 1` in the library; a cost is read as the
  smaller of the exact sum and that bound. The sums of containers and iterators are
  exact, and one beyond `2^64 - 1` fails with `ErrorKind::ResourceLimit`.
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
  subject to the `Limits` and opens a frame. An encoding made under some
  `Limits` and no longer than their `max_input_bytes` therefore decodes under them
  when validating the value again and the storage cost of the decoded value stay
  within them, and in any case when the kind of the value is neither validated
  again nor carries isolating data.
- **Order of the checks.** Within one value, decoding checks its fields, the
  limits of validating it again, its storage cost, trailing bytes, and last
  whether the library can hold it. Polynomials, the kinds that write the length of
  their payload, containers and iterators are charged earlier, while their fields
  are read. For the kinds that the code covers, the
  [order of checks and charges](#order-of-checks-and-charges) adds the charges.
  - **Polynomials.** A `polynomial` (`0x4E`) is charged as it is read, since its
    number of terms is not fixed: the ring header, the limits of validating the
    prime modulus or the minimal polynomial again, the cost of the header, then the
    variable, then each term with its cost before the next one, and the name of the
    variable when no term has charged it. Trailing bytes and the conditions checked
    last follow. With `max_integer_bits` of 5, a polynomial modulo 7 with a zero
    coefficient fails with `ResourceLimit`, since validating the modulus comes
    first, and with 6 it fails with `InvalidEncoding`.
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
    last its own cost is charged. Two fields have a bound that is checked where they
    are read, before the values that follow them: a child index of a `Zip` that is
    greater than the number of stages before the `Zip` fails with `InvalidEncoding`,
    while any other wrong index fails after the pending value has been charged; and
    more sources of an enumeration than nodes are left fail with `ResourceLimit`
    naming `LimitField::Nodes`, since every source costs at least one. A value
    of the [first part](#formal-specification-partition) inside is read as on its own,
    the outermost node of a term at the level 1, and then its depth is compared with
    the levels that `max_depth` leaves. The [conditions checked
    last](#values-that-the-library-can-hold) of the values inside are checked after
    every limit of the whole value: a value that the library cannot hold ends only its
    own validation, and the values after it are still read, validated and charged.
  - **Tags inside a value.** Where a value stands inside another one, its tag is
    checked first, as at the top: a reserved tag fails with `Unsupported` and an
    unassigned one with `InvalidEncoding`, also at a depth beyond `max_depth`. In the
    place of a source, a tag that is neither reserved nor that of a `list` counts as
    unassigned. The nodes inside a term are not values with a tag: a [shape
    byte](#term-nodes) that the table does not list fails with `InvalidEncoding`, also
    when it is a reserved tag.
  - **Two failures in one input.** A spelling that is not canonical and a condition
    that shows in the fields fail with `InvalidEncoding` where they are read, also
    when a later field exceeds a limit: a `real-ball` with the endpoints 1 and 0 and
    100 working bits does so under `max_integer_bits` of 64. An input that exceeds
    a limit and otherwise only breaks a
    [condition checked after every limit](#values-that-the-library-can-hold) fails
    with `ResourceLimit`. Validating one value of the [first
    part](#formal-specification-partition) again stops at the first term, number or
    number field that the library cannot hold. A limit that only the rest of this
    value would exceed is not reached, so an input with this value alone fails with
    `InvalidEncoding`, under every larger limit too. A `polynomial` validates its
    ring before it reads the variable and the terms, and a composite modulus or a
    number field that does not exist does not stop reading them: a term beyond a
    limit is still reported.
- **Exact error mapping.** Decoder rejections map strictly to four library
  error outcomes (never panicking and never returning `FaultKind::Internal`):
  - `ErrorKind::ResourceLimit` (with the corresponding `LimitField`): declared
    size, byte count, node count, storage bytes, integer bit width, exponent,
    nesting depth, or work budget exceeded.
  - `ErrorKind::Fault(FaultKind::InvalidEncoding)`: empty input, unknown
    version byte (`!= 0x01`), unknown or unassigned tag/class/enum/stage/key
    byte, truncated stream, trailing bytes, non-canonical spelling, unsorted or
    duplicate keys, cyclic or invalid iterator graph, non-finite `binary64`, or a
    [value that the library cannot hold](#values-that-the-library-can-hold).
  - `ErrorKind::Fault(FaultKind::VerificationFailure)`: a `VerifiableResult`
    (`0xD1`) payload whose receiver re-verification check fails, or canonical
    bytes whose digest is not the [expected digest](#content-digests).
  - `ErrorKind::Fault(FaultKind::Unsupported)`: decoding one of the four
    reserved non-constructible value tags (`0xC0..=0xC3`), or, until its
    payload is implemented, the tag of a registered kind that the **Status**
    paragraph does not list. Encoding a value of such a kind fails in the same way.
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
the [order for every kind](#receiving-checks-limits-and-error-mapping):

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
  - A [numerical value](#numerical-values-0x40-to-0x43) reads its fields, for one
    unit for the reduction of each fraction and the work of comparing the endpoints
    of a ball. `Value::from_atom` then checks its storage, for one unit.
  - A `polynomial` reads its fields in the
    [order stated above](#receiving-checks-limits-and-error-mapping), for one unit
    for the reduction of each fraction, the primality test of a prime modulus and the
    validation of a number field, whose charges are listed below. After the last byte
    the constructors of the coefficients, of the ring and of the polynomial build the
    value, with their own charges.
  - A kind of the [payload layouts](#checks-of-these-payloads) follows the steps
    listed there. Reading its fields charges one unit for the
    reduction of each fraction. Validating charges one unit per node, the charges of
    the constructor of the node, and, for comparing each term with the bytes when it
    is complete, those of writing it. A scope charges one unit per entry. A
    `field-element` adds one unit per term of its remainder and one for each of its
    two constructors.
  - **Minimal polynomials.** The minimal polynomial of a number field, and that of an
    algebraic number or constant when its degree is at least 2, is built before it is
    factored: two units for its ring, one per term with the leading one, and one for
    the polynomial. Then its factorization charges.
    - A number field that exists adds the same amount again for its constructor: two
      units for the ring of the generator, one per term and one for the field.
    - An algebraic number or constant adds the isolation of the roots, when the
      polynomial is irreducible, and one unit for comparing the endpoints of a real
      root or two for the box of a non-real one.
    - The polynomial of an algebraic number or constant of degree 1 is neither built
      nor factored, and no root is isolated: its rational charges one unit for the
      negation of the lower coefficient, none when the number is 0, one for the real
      number, and one more when the kind is a complex one.

  Then bytes after the payload are rejected. The last step compares a given
  digest, for one more unit per byte, or verifies a verifiable result; an error
  of the verifier, such as a request failure, is returned as it is.
- **Encoding** makes the checks of the bits, the depth and the storage first.
  For a kind of the payload layouts and for a numerical value it writes the payload
  into a buffer of its own, which `max_input_bytes` bounds when the payload has a
  length, and reads the fields once as the decoder does, so both sides make the same
  checks in the same order. A `complex-algebraic` is the exception: its fields are
  written and read twice, with the charges of both passes, and between the two a real
  irrational one isolates all roots of its polynomial to find the index of the wire,
  for two units for the ring and the charges of the isolation. Writing charges one
  unit per node and per entry of a scope, and $W(x)$, stated below, for each integer.
  Taking the minimal polynomial out of an irrational algebraic number charges one unit
  per term with the leading one; a rational one charges one unit for a negation, and
  none when it is 0. Reading charges one unit per byte and what the decoder charges
  for the fractions and the endpoints.
  A `polynomial` is not written twice: each field is compared with its limit in the
  order of the wire, for one unit per written term, also in a minimal polynomial and
  in a coefficient over a number field. Encoding validates no modulus and no minimal
  polynomial again.

  Encoding then writes into a buffer that never grows beyond the output that is
  left. Before it converts an integer $x$, it checks that the
  $\lceil \lvert x \rvert / 8 \rceil + 1$ bytes that $x$ needs at least fit in
  `max_output_bytes`, or for a payload with a length in `max_input_bytes`, and then
  charges $W(x) = \max(1, \lceil \lvert x \rvert / 64 \rceil)$ units. At the end it
  charges every byte as output, which also charges one work unit per byte. A
  failure returns no bytes and charges no output. The value digest does the
  same but charges its bytes as work only.
- A value whose payload does not have the shape of its kind, which
  `Value::from_atom` does not rule out, is not encoded:
  `FaultKind::InvalidEncoding`.
- The costs of decoded values come from the `StorageCost` of their types; the
  encoding has no cost formula of its own. The entries open no frame of their own
  and reserve no temporary, and what validating or isolating an algebraic number
  holds is given back, so `Context::retained()` is the same after every outcome.
- **What the caller holds.** The formal specification and its statements are about a
  context that holds nothing. Open frames and reserved temporaries count toward
  `max_nodes` and `max_storage_bytes` ([frames and
  temporaries](../context/contract.md#frames-and-temporaries)), so an entry that is
  called while they cost $(N, B)$ behaves as the specification says for `max_nodes`
  less $N$ and `max_storage_bytes` less $B$. In the same way `max_frames` counts
  without the frames that are open, and `max_work` and `max_output_bytes` without
  what was charged before. The other limits are compared as they are.

## Implementation to Lean specification mapping

The definitions of `verification/Kalyx/Spec/Encoding/` for
[part 1](#formal-specification-partition) correspond to the functions of
`src/encoding.rs` and `src/encoding/`; the code covers 30 of the 44 kinds of part 1
and nothing of part 2 yet:

| Specification | Rust | Notes |
| --- | --- | --- |
| `Rejection.invalid`, `.unverified`, `.unsupported`, `.resourceLimit` | `FaultKind::InvalidEncoding`, `VerificationFailure`, `Unsupported`; `ErrorKind::ResourceLimit` with its `LimitField` | |
| `charge` | `Context::check_storage` in `Term::number`, `Binary64Value::from_bits`, `Value::from_atom` and `CostMeter::add`, at the start of `read_payload`, and in `rejected_number` and `join_leaf` | The nodes are reported before the bytes. `read_payload` starts with the least cost of a value, and `CostMeter::add` compares the sum of what was read, in a payload and in a `polynomial`. The last two serve a leaf that no value has. |
| `sentinel`, `digitBase` | `TERMINATOR`, `RADIX` | |
| `encodeNat` | `Writer::natural`, `Writer::size`, `Integer::to_base255_digits` | |
| `digitCount`, `bitCap` | `digit_count`, `digit_cap` | |
| `readDigits`, `readCapped` | `scan_digits`, `Reader::digits` | |
| `readField`, `readSize` | `Reader::size`, `Reader::bounded_size`, `Reader::count` | `bounded_size` adds a fixed width, and `count` leaves out the nodes that are in use. |
| `readNatBits` | `Reader::natural`, `Reader::bounded_natural`, `Integer::from_base255_digits` | `bounded_natural` adds the 32 bits of a prime modulus. |
| `encodeInt`, `decodeInt` | `Writer::integer`, `Reader::integer`, `Reader::coefficient` | `coefficient` reads the numerator with the flag `nonzero`, for a minimal polynomial, an element of a number field and a `polynomial`. |
| `encodeFraction`, `decodeFraction`, `RawFraction.reduce` | `Writer::rational`, `Reader::rational`, `Rational::new` | A `Rational` is always reduced. |
| `encodeU64BE`, `decodeU64BE`, `readBytes` | `Writer::u64_big_endian`, `Reader::u64_big_endian`, `Reader::take` | |
| `validIdent`, `encodeIdent`, `decodeIdent` | `is_identifier`, `Writer::identifier`, `Reader::identifier` | The reserved names are left to the kinds that hold a name. |
| `encodeByteSeq`, `decodeByteSeq` | `write_content`; `Reader::size`, `Reader::take` | The length and the payload of the kinds with a length. |
| `version` | `VERSION` | |
| `encodeMathState`, `decodeMathStateByte`, and the pairs of `Truth`, `Evidence`, `Completeness` and `Guarantee` | `math_state_code`, `math_state_from_code`, and the pairs `truth_*`, `evidence_*`, `completeness_*` and `guarantee_*` | |
| `StoredKind.byte`, `StoredKind.ofByte` | `StoredClass::code`, `stored_class_from_code` | |
| `ReservedSlot.ofTag?`, `isPart1DataTag`, `classifyTopTag` | `resolve_constructible_tag`, `covered_kind` | `0x4F` (`assumption-scope`) is a tag of the specification that the Rust registry does not hold until the session environment registers it; until then it is unassigned, `FaultKind::InvalidEncoding`. |
| `Part1Value.checkClassFits`, `Part1Value.FitsBody` | `admitted_payload`, `admitted_number`, `write_payload`, `write_leaf`; in decoding `Reader::natural`, `Term::number`, `read_payload` and `read_leaf` | Both sides check the bits and the depth. A `number` has depth 1, so it needs `max_depth` $\ge 1$; a `binary64` has depth 0. For the kinds of the payload layouts and the numerical values both sides run the same functions. For a `polynomial`, `check_polynomial` compares its fields in the order in which `read_polynomial` reads them. |
| `wireLimits` | `Reader::bounded_size`, `Reader::amount`, `Reader::degree`, `Reader::exponent` with `EXPONENT_WIDTH` and `MAX_SERIES_POWER`; `BITS_WIDTH`, `PRIME_WIDTH` | The [fixed widths](#receiving-checks-limits-and-error-mapping). The maximum guard of a `precision` counts on top of its bits. |
| `readPrecision`, `readRealBall`, `readComplexBall`, `readRoundedReal`, `readBits` | `read_precision`, `read_real_ball`, `read_complex_ball`, `read_rounded_real`, `read_bits`, `read_positive_bits` | |
| `RawFraction.representable`, `RoundingMode.allows` | `Rational::is_dyadic_within`, `Rounding::allows` | |
| `RoundingMode.ofByte`, `NumericMethod.ofByte`, `decodeRelationByte` and their encoders | `rounding_from_code`, `method_from_code`, `ordering_from_code`, and the functions `*_code` | |
| `encodeErasedPoly`, `encodePolyTerms` | `write_polynomial`, `write_pairs` | |
| `decodeErasedPoly`, `decodePolyTail`, `decodePolyTerms`, `decodeModCoeff`, `decodeNfCoeff` | `read_polynomial`, `read_ring`, `WirePolynomial::read_pairs`, `WirePolynomial::read_coefficient` | The cost is compared after the header, after each term and after the name of a variable that no term has charged. |
| `encodeAlgMinPoly`, `decodeAlgMinPoly`, `decodeNfTerms`, `encodeEmbedding`, `decodeEmbedding` | `write_monic`, `write_terms`, `write_embedding`, `read_field`, `read_terms` | Shared by `polynomial`, `number-field` and `field-element`; the algebraic numbers use the first two and `read_terms`. |
| `Reval.accept` | `rebuild`, `PlainFields::validate`, `is_acceptable` and the constructors that `join_structured` calls | The [parameter](#parameter-for-the-parts-outside-the-specification) has no part in `number` and `binary64`. |
| `Reval.cost`, `Reval.depth` | `TermPart::cost`, `TermPart::levels`, `PayloadReader` | Sums of the node formulas of the terms while the payload is read. They equal `Value::storage` and the depth of the value. |
| `Reval.over` | `read_payload` | The first limit that a field, a depth or a cost exceeds. |
| `Reval.recheck` | `rebuild`, `RealAlgebraic::from_identity`, `ComplexAlgebraic::from_identity`, `decoded_number_field`, `PrimeField::new` | The last two for the header of a `polynomial`, and `decoded_number_field` also for `number-field` and `field-element`. |
| `Reval.irreducible`, `Reval.root` | `RootIdentity::irreducible_polynomial`, `decoded_number_field`; the two `from_identity` | `None` for a reducible polynomial, for an index without a root and for an embedding index that is not below the degree. |
| `Reval.isolate` | `isolate_real_roots`, `isolate_irreducible_complex_roots` | The endpoints that they find are charged by `RealAlgebraic::storage` and `ComplexAlgebraic::storage`. |
| `Part1Value.checkRecheck`, `Part1Value.RecheckFits` | `rebuild`, `read_leaf_value` | Nothing of a `number` or a `binary64` is validated again. |
| `Accepted` | `accepted`, `settled`, `NumericAtom::is_acceptable`, `WirePolynomial::join` | It holds for every `number` and every `binary64`. A part that no value has is kept as `None` until the limits have been checked. |
| `Part1Value.cost`, `ratCost`, `algMinPolyCost` | `StorageCost` of `Rational`, `Term`, `Binary64Value`, of the numerical types, of `ErasedPolynomial`, `NumberField` and `FieldElement`, and of `Value`; `RootIdentity::storage`; `added_cost` while terms are read | `RootIdentity::storage` is the cost without isolating data, for a number that is rejected. |
| `encodeBody`, `encode`, `encodeChecked`, `encodeIn` | `write_content`, `write_encoding`, `encode_value` | The parameter `held`, the storage cost of the value at hand, is `Value::storage`. |
| `encodeStored`, `encodeStoredChecked`, `encodeStoredIn` | `write_encoding`, `encode_stored` | The parameter `held` is `Value::storage` of the payload. |
| `decodeValue`, `decodeBody`, `decode`, `decodeIn` | `read_version`, `read_value`, `read_structured`, `decode_value` | |
| `decodeStored`, `decodeStoredIn` | `decode_stored` with a `ResultVerifier` | |
| `digest` | `value_digest`, `decode_value_with_digest` | The specification has the digest function as a parameter; here it is `sha256`. |

## Requirements disposition (`ENC-R01` through `ENC-R12`)

Every requirement identifier from
`cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:docs/domains/cross-cutting/stable-encoding/requirements.md`
is accounted for below without renumbering or reuse.

| Requirement | Summary | Release 0.3 status | Notes and disposition |
| --- | --- | --- | --- |
| `ENC-R01` | Classes and sameness | Active (adapted) | Covers all 53 constructible data-value kinds of releases 0.1 to 0.3 (plus 4 reserved slots) and stored classes `Data` (`0xD0`), `VerifiableResult` (`0xD1`), and `ExpensiveResult` (`0xD2`). Exact matrices deferred to 0.4, arrays to 0.5, typed tables and `distribution` to 0.6, `quantity`/`date`/`geometry` to 0.7. |
| `ENC-R02` | Canonical encoder | Active | Total canonical encoder for all 53 constructible value kinds; equal canonical values produce byte-identical codes and equal codes imply equal values. |
| `ENC-R03` | Three formats | Active (partial; snapshots deferred to 1.0) | Version byte fixed at `0x01`; disjoint 1-byte second-byte space (`0x00..=0xBF` data values, `0xC0..=0xCF` reserved slots, `0xD0..=0xDF` stored classes, `0xE0..=0xEF` envelopes/snapshots, `0xFF` reserved escape). Supersedes earlier draft bytes `16..=18` and `32`. |
| `ENC-R04` | Round trip | Active | Every canonical value within receiving `Limits` decodes to an equal value; prefix-free body decoding preserves trailing bytes. |
| `ENC-R05` | Unique spelling | Active | Every accepted byte string equals the canonical re-encoding of the decoded value byte for byte; all non-canonical spellings are rejected with `FaultKind::InvalidEncoding`. |
| `ENC-R06` | Rejection without panics | Active | Total panic-free decoder using checked constructors, verified by deterministic mutation tests and counting-allocator bounds tests. |
| `ENC-R07` | Receiving limits | Active (adapted) | Enforces receiving bounds strictly through kalyx's 9-field `Limits` (`max_input_bytes`, `max_output_bytes`, `max_depth`, `max_nodes`, `max_storage_bytes`, `max_integer_bits`, `max_exponent`, `max_work`) before allocation. Encoders and decoders use explicit stacks and open no frame, so `max_frames` bounds only [validating a value again](#receiving-checks-limits-and-error-mapping) and the isolation that finds the index of a real irrational `complex-algebraic`. |
| `ENC-R08` | Re-verification of results | Active | Decoding a `VerifiableResult` (`0xD1`) runs the receiver's verifier; verification failure returns `FaultKind::VerificationFailure`, distinct from `InvalidEncoding` and `ResourceLimit`. |
| `ENC-R09` | Content digests | Active | Fixed to SHA-256 (FIPS 180-4) over canonical data-value encoding bytes via the sole internal wrapper `src/digest.rs` (`sha256`, `Sha256Hasher`) over pinned `sha2 = "=0.11.1"` (`default-features = false`, compile-time software backend on hosts, enforced by `guard` and `kalyx-symbols`). |
| `ENC-R10` | Snapshot format | Deferred (release 1.0) | Format byte `0xE0` is reserved in the disjoint tag space; environment snapshot encoding and decoding land in release 1.0. |
| `ENC-R11` | Context-accounted encode and decode | Active (adapted) | Context-taking encode and decode entry points for data values and stored values with deterministic work charging, linear apart from [validating a value again](#receiving-checks-limits-and-error-mapping) and the isolation named under `ENC-R07`; snapshot context entry points deferred to release 1.0 with `ENC-R10`. |
| `ENC-R12` | Error kinds and monotonicity | Active (adapted) | Maps rejections to `ResourceLimit`, `InvalidEncoding`, `VerificationFailure`, and `Unsupported` (for the reserved tags `0xC0..=0xC3` and, until their payloads are implemented, for the registered kinds that the **Status** paragraph does not list) with strict limit monotonicity and check-order determinism. |

## Testing obligations (planned)

The unit tests in `src/encoding/tests.rs` and
`src/encoding/boundary_tests.rs` cover what is implemented: the byte examples
of `verification/Kalyx/SpecTests/Encoding/Tests.lean` for the primitives,
`number`, `binary64` and stored values; one test per rejected spelling; the
five shared code tables and those of the numerical fields; one value of each of the
44 kinds other than the collections, of which 30 round trip and 14 are
`Unsupported`; and, for a `number` of 4,000 bits and the `binary64` value
$-0.0$, the exact limits and one less, cancellation at every charge, a passed
deadline, the state after a failure, and 256 fixed-seed random values with
mutated encodings.

`src/encoding/term_tests.rs` covers the kinds of the payload layouts, the numerical
values and `polynomial`: for each of these 28 kinds two orders of construction with
one encoding and a round trip. For the terms, the algebraic numbers and the results
made of terms it has every example and every rejected input of
[their layouts](#payload-layouts-of-terms-algebra-roots-and-sets), and
one test per condition that is checked last. `src/encoding/numeric_tests.rs` and
`src/encoding/polynomial_tests.rs` do the same for the numerical values, and for
polynomials over each of the five rings, number fields and their elements, and add
the [order of the checks](#receiving-checks-limits-and-error-mapping).
`src/encoding/term_boundary_tests.rs` holds the boundaries of a term with every
compound shape, of a sum of the largest depth, of a real and a complex root, of
a series, of a polynomial of three terms over $\mathbb{Q}(\sqrt 2)$, of a complex
enclosure and of an element of a number field; the storage cost that the encoder,
the decoder and the value model share for the numerical values, the number fields
and polynomials with and without terms; the
[laws of `Reval`](#parameter-for-the-parts-outside-the-specification); inputs with a
term that is not canonical under every amount of work; decoding while a frame is
open; and 256 fixed-seed random values of these kinds with mutated encodings.

When all value kinds are implemented, the test suites must cover:

1. **Full value-kind round trip and unique spelling.** Canonical encode,
   decode, and re-encode byte-identity round-trip tests covering all 53
   constructible value kinds (including finite and infinite iterators, user
   functions with sorted captures, programs, `binary64` `+0.0`/`-0.0`/normal/
   subnormal, `ErasedPolynomial` across all five base rings, and
   `assumption-scope`), plus `FaultKind::Unsupported` checks for `0xC0..=0xC3`.
2. **Enum code table invariance.** Tests pinning every assigned code in the
   five 16-code ranges (`MathState`, `Truth`, `Evidence`, `Completeness`,
   `Guarantee`) and in the payload code tables, and rejecting unassigned codes
   with `FaultKind::InvalidEncoding`.
3. **SHA-256 known-answer tests.** Official NIST CAVP SHA-256 test vectors
   (including empty, single-block, multi-block, and long messages) plus
   digest invariance across decode/re-encode.
4. **Deterministic stable-toolchain mutation fuzzing.** Driven by a crate-local
   fixed-seed PRNG over a seed corpus covering all 53 valid value encodings and
   malformed boundary inputs, applying six mutation operators:
   1. single-bit and single-byte flips;
   2. prefix truncation;
   3. trailing-byte appending;
   4. version, tag, reserved-slot, and enum-code overwrites;
   5. base-255 varint and declared-size bombs;
   6. cross-seed splicing and record/map/capture key-order corruption.
   - Standard `cargo test --locked` (`tests/`): `10,000` deterministic mutations.
   - Ignored soak test (`#[ignore]`): `100,000` deterministic mutations.
   - Allocation check (`checks/allocation/` under the counting global
     allocator): `2,000` deterministic mutations asserting bounded peak live
     allocation under `Limits` and `0` leaked bytes after every run.
   - Every mutation must return either `Ok(v)` whose re-encoding is
     byte-for-byte identical to the mutated input, or `Err` with kind in
     `{ResourceLimit, InvalidEncoding, VerificationFailure, Unsupported}`, with
     `0` panics and `0` `FaultKind::Internal`.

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
| Part 3 | 3 | Session and procedural kinds (`0x4A` `user-function`, `0x4B` `program`, `0x4D` `random-stream`) and higher-order iterator stages (`0x05 Map`, `0x06 Filter`). |

Each part keeps the definitions and the statements of the ones before it. Part 2 has a
codec of its own, `DataValue.encode` and `DataValue.decode`, which covers the kinds of
the first two parts and agrees with the codec of Part 1 on every input whose tag is not
one of its six. The codec of Part 1 fails on those six with `InvalidEncoding`, and that
of Part 2 on the three kinds and the two stage tags of Part 3, at the top and inside a
value, until Part 3 covers them.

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

`Kalyx.Spec.Encoding.Acceptance` defines
[the values that the library can hold](#values-that-the-library-can-hold), apart
from the canonical spelling that every value has.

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
Nine are proved; `CompositeCostAgreement`, `IteratorCanonicalStages` and
`IteratorResumption` are planned. Like those of Part 1 they hold for every
[parameter](#parameter-for-the-parts-outside-the-specification) `Reval`:

| Statement of `Kalyx.Statements.Encoding` | Content |
| --- | --- |
| `CompositeCanonicalization` | The canonical form, in which atoms are canonical and keys ascend, is idempotent and keeps kind, tag and well-formedness; sameness is an equivalence; costs are positive. |
| `CompositeRoundTripAndSoundness` | `decode` accepts an input exactly when it is the encoding of a canonical, well-formed value that the library can hold and that fits the limits; the encoding of a value over the limits fails with `ResourceLimit`, and one that only holds an atom outside the library with `InvalidEncoding`. |
| `CompositeInjectivityAndDigests` | Encodings are equal exactly for the same value, and digests follow. |
| `CompositeStrictRejection` | Empty, truncated, prolonged and too long input, wrong versions, and reserved and unknown tags at the top and inside a value. |
| `MapKeyTagAndCanonicalOrder` | The three kinds of map keys and their encodings; the order of keys; entries given in another order encode alike; unordered or repeated keys, unknown key tags and other bytes than `0x00` and `0x01` of a truth key fail with `InvalidEncoding`. |
| `CompositeLimitMonotonicity` | Larger limits change no result other than a `ResourceLimit`. |
| `CompositeDepthBoundary` | The depth of every kind and stage, and `max_depth` as a sharp boundary of decoding. |
| `CompositeExtendsPartOne` | On the kinds and tags of Part 1 this codec is the one of Part 1. |
| `CompositeCostAgreement` | The costs are those of the value model; the costs of iterators; the forecast is the number of values that an iterator still gives. |
| `IteratorCanonicalStages` | A stage tree has exactly one table and a table at most one tree; every other table, every illegal state and every unknown stage tag fails with `InvalidEncoding`, and so does a cursor or an enumeration whose first source is not a `list`, unless the tag there is reserved. |
| `IteratorResumption` | A decoded iterator gives, skips and ends like the one that was encoded, from any state and for any number of steps. |
| `CompositeWitnesses` | Bytes, costs and depths of a value of each kind, each kind of key and each stage, and one refusal for each main rule. |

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
is in the block. The component is specified at tier A2 (specification checked;
not part of the tier A3 coverage ratchet), covering carrier primitives, tag
dispatch, canonical round trip, unique spelling, receiving limit checks, and
error-kind monotonicity.

## Current deviations

None. Every value kind has an exact storage cost formula in its component contract,
so the storage-cost constant deviation of
`cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78:docs/domains/cross-cutting/stable-encoding/contract.md`
does not apply to kalyx.
