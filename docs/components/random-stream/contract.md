# Reproducible random streams

This contract specifies the explicit, deterministic, reproducible random streams
of release 0.3 of kalyx (`kalyx::random`). It fixes the in-crate generator
algorithm, extensible algorithm enumeration, key and counter widths,
domain-separated stream forking, canonical display and wire encoding, unbiased
integer sampling, list permutation, pure-function command surface, and
known-answer test (KAT) obligations.

The [architecture](../../architecture.md#later-foundations) places reproducible
randomness among the foundations of release 0.3, and the
[public API conventions](../../conventions/public-api.md) govern every public
interface. Request accounting, depth bounds, and cancellation belong to the
[context](../context/contract.md), errors to
[errors and result states](../errors/contract.md), the `random-stream`
(`0x4D`), `list` (`0x45`), and `record` (`0x47`) value kinds to
[value model and collection values](../value/contract.md#value-kind-registry-table),
and canonical wire serialization and the single SHA-256 wrapper to
[stable value encoding and digests](../encoding/contract.md).

**Status.** Implemented: the generator, the streams with their seeds, keys, blocks and
forks, and their display (`src/random.rs`, `src/random/chacha.rs`), their value kind
with the variant `Answer::RandomStream`, and their encoding
(`src/encoding/streams.rs`). [Sampling and
permutation](#sampling-and-permutation-algorithms) and the [four
commands](#command-interface-planned) are planned for release 0.3. Until they are
implemented, no operation of the command entry makes a stream: a program makes one
with the functions of `kalyx::random`, and a request reads one with `decode-value`.

## Scope

- **Included in release 0.3 (sampling, permutation and the commands planned).**
  - In-crate pure-safe-Rust ChaCha20 (IETF RFC 8439, 20 rounds) block function
    and stream generator with zero external PRNG crates, zero `unsafe`, zero
    floating-point operations, and explicit little-endian byte order.
  - Public extensible algorithm enumeration `kalyx::random::RandomAlgorithm`
    (`#[non_exhaustive]`) with initial variant `RandomAlgorithm::ChaCha20`.
  - Immutable stream value `RandomStream` (`random-stream`, wire tag `0x4D`)
    carrying a 256-bit key, a 64-bit block counter, and a `Vec<u64>` fork path,
    plus strongly typed library output `SampleResult<T>`.
  - Root-key derivation from arbitrary-precision integer seeds via kalyx's
    single internal SHA-256 wrapper (`sha2 = "=0.11.1"`), plus a direct
    32-byte key constructor for dependency-free KAT verification.
  - Cryptographically independent, non-commutative pure-function stream forking
    using a domain-separated nonce disjoint from block generation.
  - Unbiased uniform integer sampling on `[low, high]` (Lemire 2019 rejection
    sampling for range sizes `2 <= S <= 2^64` and bit-mask rejection sampling
    for `S > 2^64`) and Durstenfeld / Fisher-Yates permutation on `list`
    (`0x45`).
  - Four pure-function commands (`rand-stream`, `rand-fork`, `rand-int`,
    `rand-permute`) reusing the frozen 53 constructible value kinds
    (`random-stream` `0x4D` and `record` `0x47`).
- **Deferred to later releases.**
  - Constructible probability distributions (`distribution`, reserved wire tag
    `0xC2`) and higher-level statistical or sampling user layers: release 0.6.

## Generator, algorithm enum, and stream state

### In-crate ChaCha20 block function (RFC 8439)

- **Zero external PRNG dependencies.** The 20-round ChaCha20 block function
  `chacha20_block(key: &[u8; 32], counter: u32, nonce: &[u8; 12]) -> [u8; 64]`
  is implemented directly inside `kalyx` in safe Rust using pure `u32` ARX
  operations (`wrapping_add`, `^`, `rotate_left`) and explicit little-endian
  conversions, with zero `unsafe`, zero external PRNG crates, zero runtime CPU
  probing, and zero floating-point arithmetic.
- **Cross-platform bit identity.** Outputs are bit-for-bit identical across
  all host and target architectures.

### Extensible algorithm enumeration (`RandomAlgorithm`)

- Defined in `kalyx::random` as `#[non_exhaustive]` and deriving `Clone`,
  `Copy`, `Debug`, `PartialEq`, `Eq`, and `Hash`; registered in
  `api/public-enums.txt`.
- Release 0.3 defines one variant:
  - `RandomAlgorithm::ChaCha20`: fixed lowercase ASCII keyword `"chacha20"`,
    wire algorithm code `0x01`.
- **Stability rule.** Any future change that alters what a stream gives MUST
  introduce a new `RandomAlgorithm` variant and a new wire algorithm code. This
  holds for the blocks, and as well for the way from a seed to a key, for forking,
  and for how sampling and permutation take their words and turn them into results:
  the same stream with the algorithm `chacha20` and the same operation give the same
  result in every later release.

### Stream state (`RandomStream`) and `SampleResult<T>`

A `RandomStream` (value-kind registry name `random-stream`, wire tag `0x4D`)
holds four logical fields:

- `algorithm: RandomAlgorithm` (`ChaCha20` in release 0.3);
- `key: [u8; 32]` (256-bit stream key, interpreted as eight little-endian
  `u32` words);
- `counter: u64` (64-bit monotonic block counter starting at `0`; each 64-byte
  block yields eight little-endian `u64` words and advances `counter` by `1`);
- `fork_path: Vec<u64>` (fork label path from the root stream; `[]` for a root
  stream; length bounded by `Limits::max_depth` and storage limits).

A `random-stream` with $p$ labels in its path costs $(1, 48 + 8 p)$: one node, 32
bytes for the key, and 8 bytes each for the counter, the path and every label.
Its depth as a value is 0. The length of the path is compared with
`Limits::max_depth` by itself, in `fork` and in wire encoding and decoding, and adds
nothing to the depth of a value that holds the stream.

Two streams are equal when all four fields are: a stream stands for its state, so
`Value::equal` of two values in different states is `Truth::False`. A `RandomStream` is
immutable. No operation changes the stream that it is given, and one that takes blocks
returns the stream that goes on after them, so an error or a cancellation leaves nothing
to undo. Comparing two values that are streams charges one work unit for the values, one
for the streams and one per label of the longer path.

The methods `algorithm`, `key`, `counter` and `fork_path` of a stream give its fields,
and `display` its [text](#canonical-display-and-wire-encoding).
`RandomAlgorithm::keyword` is the name of the algorithm in the text. A stream becomes a
value by `Value::from_random_stream`, and `Value::as_random_stream` gives it back.

The Rust library module `kalyx::random` also exposes:

```rust
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct SampleResult<T> {
    pub algorithm: RandomAlgorithm,
    pub stream: RandomStream,
    pub consumed: u64,
    pub value: T,
}
```

so every library operation that takes blocks returns the algorithm identifier, the
advanced stream, the number of 64-byte blocks consumed, and the value.

### Block generation and counter exhaustion

- To generate 64-byte block `c: u64`, invoke RFC 8439 Section 2.3
  `chacha20_block(key, block_counter, nonce)` with:
  - `block_counter = (c & 0xFFFF_FFFF) as u32`;
  - 12-byte domain-separated nonce
    `nonce = [b'G', b'E', b'N', 0, b0, b1, b2, b3, 0, 0, 0, 0]`, where
    `[b0, b1, b2, b3] = ((c >> 32) as u32).to_le_bytes()`.
- Attempting to generate a block when `counter == u64::MAX` (64-bit block
  counter exhaustion) fails with `FaultKind::OutsideDomain`.
- `RandomStream::next_block` returns the block of the counter as a
  `SampleResult<[u8; 64]>` with `consumed = 1`. It tests the counter, checks the
  storage of the new stream, and charges one work unit per byte of the block, 64, and
  one per label of the path, which the new stream has too, before it computes.

### Root-seed derivation and direct key construction

- **`from_seed(&Integer)`.** Derives the 32-byte root `key` by hashing the
  fixed ASCII domain tag `"kalyx-m5-seed-v1"` together with the canonical
  signed little-endian byte encoding of the integer seed through kalyx's
  single internal SHA-256 wrapper
  ([content digests](../encoding/contract.md#content-digests)), returning a
  root stream with `algorithm = RandomAlgorithm::ChaCha20`, `counter = 0`, and
  `fork_path = []`.
  - The input of the hash is the 16 bytes of the tag, followed by the seed in two's
    complement with the least significant byte first, in the fewest bytes that hold it
    with its sign: `00` for $0$, `ff` for $-1$, `7f` for $127$, `80 00` for $128$, `80`
    for $-128$ and `7f ff` for $-129$. The tag has a fixed length and an integer has one
    shortest spelling, so different seeds give different inputs.
  - It checks the storage of the stream and charges one work unit per byte of this input.
- **`from_key_bytes([u8; 32])`.** Constructs a root stream directly from a
  32-byte key (`counter = 0`, `fork_path = []`), allowing known-answer tests
  to exercise `chacha20_block` and stream generation directly without hash
  indirection.

### Pure-function stream forking (`fork`)

- `fork(stream, label: u64)` is a pure function that leaves the parent stream
  unchanged.
- Before allocating, it checks `fork_path.len() + 1 <= Limits::max_depth` and
  checks the resulting storage via `Context::check_storage`, and charges through
  `Context` the 64 work units of a block and one per label of the new path.
- It forms a 12-byte domain-separated nonce disjoint from block generation
  (first four bytes `"FORK"` != `"GEN\0"`):
  `nonce_fork = [b'F', b'O', b'R', b'K', l0, l1, l2, l3, l4, l5, l6, l7]`, where
  `[l0, l1, l2, l3, l4, l5, l6, l7] = label.to_le_bytes()`.
- It computes `child_block = chacha20_block(parent.key, 0, nonce_fork)` and
  sets `child_key = child_block[0..32]`.
- It returns a new `RandomStream` with `algorithm: parent.algorithm`,
  `key: child_key`, `counter: 0`, and
  `fork_path: parent.fork_path ++ [label]`.
- **Independence guarantees.** Sibling streams with distinct labels from the
  same parent are cryptographically independent; a child stream is independent
  of its parent regardless of how many blocks the parent consumed before or
  after forking; and forking is non-commutative (`[1, 2] != [2, 1]`).
  Independence makes no stream fit for secrets ([not for secrets](#not-for-secrets)).

### Not for secrets

A random stream is for results that can be reproduced. It must not be used to make
keys, passwords, tokens or anything else that has to stay secret: the same seed gives
the same bytes to everyone, a seed that can be guessed gives its whole stream away, and
the [display and the encoding](#canonical-display-and-wire-encoding) of a stream show its
key as it is. The constant first bytes of the nonces only keep blocks and forks apart.

## Canonical display and wire encoding

- **Canonical text display.** Pure printable ASCII with zero floating point:
  `random-stream(chacha20, key=0x<64-lower-hex>, counter=<u64>, path=[<u64>, ...])`
  (matching row 51 of the
  [value-kind registry table](../value/contract.md#new-constructible-kinds-in-release-03-16-kinds-tags-0x400x4f)).
  The bytes of the text are charged as output before any of it is written. There is no
  input syntax for a stream.
- **Canonical wire encoding (tag `0x4D`).** Following the carrier primitives
  and receiving limit checks of
  [stable value encoding and digests](../encoding/contract.md#wire-format-and-primitives),
  the `random-stream` payload encodes:
  `alg_code (u8) || key ([u8; 32]) || counter || path_len || path[0..len]`,
  where `alg_code = 0x01` identifies `RandomAlgorithm::ChaCha20`, and the counter, the
  length and every label are unsigned integers of the carrier primitives, base-255
  varints and not eight bytes each. Any unknown algorithm code or malformed payload
  fails decoding with `FaultKind::InvalidEncoding`.
  - **Bounds.** A counter or a label above `2^64 - 1` fails with
    `ErrorKind::ResourceLimit` naming `LimitField::IntegerBits`. This is the width of
    their type, and `max_integer_bits` is not compared with them. A path longer than
    `max_depth` fails with `LimitField::Depth` before its labels are read.
  - **Key and path.** Decoding does not check that the key is the one that the path
    gives, since neither the seed nor the parent stream is a part of the value.

## Sampling and permutation algorithms

This section is planned for release 0.3; no code of it exists yet.

### Unbiased uniform integer sampling on `[low, high]`

- Inputs are exact integers `low` and `high` (inclusive bounds). If
  `low > high`, the operation fails with `FaultKind::OutsideDomain`.
- Let $S = \text{high} - \text{low} + 1 \ge 1$.
  - **$S = 1$:** returns `low` immediately, consuming `0` blocks.
  - **$2 \le S \le 2^{64}$ (Lemire 2019 unbiased rejection sampling):** if
    $S = 2^{64}$, draws one little-endian `u64` word $x$ directly as the
    unbiased offset in $[0, 2^{64} - 1]$ (zero rejections); for
    $2 \le S < 2^{64}$ (where `S` fits in `u64`), draws one little-endian
    `u64` word $x$, computes $m = \text{u128::from}(x) \cdot \text{u128::from}(S)$,
    and if the low 64 bits $l < (-S) \bmod S$ (`S.wrapping_neg() % S`),
    rejects and retries; each rejection round charges `1` work unit and polls
    cancellation and deadline. The accepted offset is the high 64 bits of $m$.
  - **$S > 2^{64}$ (exact bit-mask rejection sampling):** lets
    $k = \operatorname{bit\_len}(S - 1)$, draws $\lceil k / 64 \rceil$
    little-endian `u64` words to assemble a non-negative integer, masks to the
    low $k$ bits, and rejects while the candidate is $\ge S$; each rejection
    round charges `1` work unit and polls cancellation and deadline.

### Random permutation (Durstenfeld / Fisher-Yates)

- Operates strictly on `list` values (wire tag `0x45`). Any operand whose
  value kind is not `list` fails with `FaultKind::OutsideDomain`.
- For a list of length $n \le 1$, returns an equal list consuming `0` blocks.
- For a list of length $n \ge 2$, iterates $i$ from $n - 1$ down to $1$:
  charges `1` work unit (polling cancellation and deadline), draws an unbiased
  index $j \in [0, i]$ via Lemire rejection sampling, and swaps positions $i$
  and $j$.

## Command interface (planned)

Four pure-function commands expose random streams without modifying any stream
in place and without adding value kinds beyond the 53 constructible kinds of
release 0.3:

| Command | Inputs and role operands | Target value kind | Result value kind (wire tag) | Result structure and notes |
| --- | --- | --- | --- | --- |
| `rand-stream` | `input`: integer seed; optional `algorithm` (default `chacha20`) | integer (`Term`) | `random-stream` (`0x4D`) | Root stream `random-stream(chacha20, key=0x<64-lower-hex>, counter=0, path=[])` |
| `rand-fork` | `input`: `random-stream` (or session binding); required `label` (non-negative `u64`) | `random-stream` | `random-stream` (`0x4D`) | Child stream (`counter=0`, `path` appends `label`), leaving parent unchanged |
| `rand-int` | `input`: `random-stream` (or session binding); required `low`, `high` (integers); optional `count` (non-negative integer, default `1`) | `random-stream` | `record` (`0x47`) | `record(algorithm: "chacha20", consumed: <u64>, stream: <new_stream>, values: list(<int>...))` |
| `rand-permute` | `input`: list to permute (literal or session binding); required `stream` (`random-stream` or session binding) | `list` (`0x45`) | `record` (`0x47`) | `record(algorithm: "chacha20", consumed: <u64>, stream: <new_stream>, value: list(<elem>...))` |

- **Purity and rollback.** None of the four commands mutates a stream in place.
  Every command checks storage before allocating and charges work monotonically
  through `Context`; on any argument error, resource limit, deadline, or
  cancellation, the command returns `Err` and leaves the caller's stream and
  any session binding unchanged.

## Testing obligations

1. **Official IETF RFC 8439 known-answer tests (9 vectors).**
   `src/random/tests.rs` holds the vectors of IETF RFC 8439 (Nir and Langley,
   June 2018, *ChaCha20 and Poly1305 for IETF Protocols*), each with the place
   that states it:
   - Section 2.1.1 (Quarter Round test vector, 1 vector);
   - Section 2.2.1 (ChaCha state Quarter Round test vector, 1 vector);
   - Section 2.3.2 (ChaCha20 block function test vector: key `000102...1f`,
     counter `1`, nonce `000000090000004a00000000`, full 64-byte output, 1
     vector);
   - Section 2.4.2 (first two encryption keystream blocks, counters `1` and
     `2`, nonce `000000000000004a00000000`, 114-byte output, 1 vector);
   - Appendix A.1 (Test Vectors 1 through 5: the key of zeros with two counters, two
     keys with one byte that is not zero, and a nonce that is not zero, 5 vectors).
2. **End-to-end deterministic regression vectors.**
   [`vectors/random_stream.tsv`](../../../vectors/README.md#random-streams) holds
   24 vectors of `from_seed`, of blocks, of `fork` and of values, which were
   computed outside the library. `src/random/tests.rs` reproduces each of them.
   Vectors of sampling and permutation join them with their code: `rand-int`
   ($S = 1$, $2 \le S \le 2^{64}$, and $S > 2^{64}$), and `rand-permute` ($n = 0$,
   $n = 1$, and $n \ge 2$).
3. **Properties of forks.** `tests/random_streams.rs` checks on 256 streams of a
   fixed seed each that a child does not depend on the blocks that its parent
   gave, that two labels give two keys and different blocks, and that the order of
   two labels matters.
4. **Domain, limit, cancellation, and purity tests.** In the same file and in
   `src/random/tests.rs`: the end of the counter (`FaultKind::OutsideDomain`),
   `Limits::max_depth` on `fork`, the exact `max_work`, `max_nodes` and
   `max_storage_bytes` of every operation and one less, cancellation at every charge
   point, no charge when a storage limit fails, and unchanged streams after success or
   failure. Those of `low > high`, of a
   non-`list` operand to `rand-permute` and of the rejection rounds join them with
   their code.
5. **Extensible enum, display, and wire tests.** The `compile_fail,E0004`
   documentation test on `RandomAlgorithm` and the check of `api/public-enums.txt`;
   the display in `tests/value.rs`; the encoding and its errors as the
   [encoding contract](../encoding/contract.md#testing-obligations) states; and in
   `tests/cache_key.rs` `the_state_of_a_random_stream_is_in_the_key`.
6. **The sequences of the tests stay in the tests.** Tests draw their inputs from
   small generators of their own, which are no random streams and may be biased.
   `no_generator_of_the_tests_is_in_the_library` in `tests/root_names.rs` reads every
   file under `src/` and fails when code that a build without tests compiles has one of
   the constants of these generators.

## Extractability

The generator, the streams and their forks, in `src/random.rs` and
`src/random/chacha.rs`, are at tier A1 (tested with a written contract and the nine
official RFC 8439 known-answer tests) with no upgrade to tier A3 planned, so these files
are no proof targets and this contract has no `paths` block. Sampling and permutation are
planned for the same tier. The canonical wire encoding of `random-stream` (`0x4D`), in
`src/encoding/streams.rs`, is part of the tier A2 specification of [stable value encoding
and digests](../encoding/contract.md#extractability).

## Current deviations

None.
