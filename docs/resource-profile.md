# Resource profile

This profile records the memory that the requests of kalyx use on one host:
the heap peak of each of the 58 [answer vectors](../vectors/README.md), and
the native stack of each of them and of deep inputs at several values of
`max_depth`. It is a measurement on the host named below, not a bound that
the library guarantees; a host that runs kalyx, such as the calculator
worker that krepi plans, is to size its stack and heap from it with a
margin of its own. The context of a
request bounds work and logical sizes, not the bytes that a request
allocates or the stack it uses
([Table 2 of the command entry](components/command/contract.md#table-2-the-limits-and-who-enforces-them)).

## How it was measured

**Host.** Apple M2 Pro, 10 cores, 16 GiB of memory, macOS 26.5.2 (Darwin
25.5.0, arm64, 16 KiB pages); `rustc 1.99.0 (b940084d7 2026-09-28)` and
`cargo 1.99.0`, the toolchain of `rust-toolchain.toml`; the system
allocator.

**Tool.** The allocation check in `checks/allocation/`, the program that
`cargo xtask check` runs to show that every case of the vectors, run 100
times, leaves the live bytes of the process at their baseline
([the allocation check](components/command/contract.md#the-allocation-check)).
Run with `profile`, it prints the tables below. The profile is measured by
hand and is not part of `cargo xtask check`:

```sh
cargo run --locked --release --manifest-path checks/allocation/Cargo.toml -- profile
```

It takes about 10 seconds on the host above. The release profile of the
check, like that of the package, keeps overflow checks. The tables below
come from one build. Runs of one build can move a row by one frame, and
another build of the same source by up to two frames, 608 bytes (for
example `rational_sum_512`).

**Heap.** The counting allocator of the check adds the size of every block
that it hands out to the live bytes and subtracts the size of every block
that it takes back. For each case, the profile runs the request once as a
host does: a context with the limits of the case, `execute`, the line of
the outcome under that context, and for an error whose line does not fit,
the line under a fresh context. The heap peak is the largest number of live
bytes above the level before the run, and the blocks are those that the run
allocates. The allocation check measures the same peaks in its 10,800 runs
of these and other cases and reports the largest, 1,196,280 bytes.

**Stack.** The stack is measured without `unsafe` code in the package or in
the check. The program runs the request again in a child process, on a
thread with a stack of 1 MiB, below a number of padding frames that fill
the stack first. Each padding frame holds a buffer of 256 bytes and takes
304 bytes of stack on this host, the mean distance between the buffers of
the first and the last frame. A bisection finds the most padding frames
under which the child still exits normally; a stack overflow ends it with a
signal. That number is then lowered until ten runs in a row complete, since
one run can use a frame or two more than another when the system allocator
takes a longer path. The stack of a request is the number of padding frames
that it displaces, compared with a thread that runs nothing, times 304
bytes. The figure is within one frame, 304 bytes, of what one run
measures, and includes the frames of the check that run the request and those of the
system allocator. A thread that asks for 1 MiB and runs nothing holds
3,484 padding frames, 1,059,136 bytes: the thread has somewhat more usable
stack than it asks for, so the figures use only differences in padding
frames, never the size of the thread.

## How to read it

- **The stack does not grow with depth.** Every case uses about 10,600 to
  12,200 bytes of stack, the most for `dense_product_32` and
  `dense_product_64`. Inputs of 127 to 65,535 levels of parentheses all use
  the same 10,944 bytes, and right-nested sums of 63 to 32,767 levels 11,552
  or 11,856 bytes, one frame apart, to evaluate and to differentiate: the
  parser, the term core and the expansion walk their inputs with stacks on the
  heap and never recurse natively ([traversal and
  drop](architecture.md#traversal-and-drop)). So the native stack does not
  depend on `max_depth`: on this host, the requests measured here need at most
  12,160 bytes beyond the stack that a thread takes by itself.
- **The heap grows with depth and size.** The heap peak of a deep input
  grows linearly with its levels: 348 bytes per level of parentheses, and
  857 bytes per level of right-nested sums, which give 22.8 MB and 28.1 MB at
  `max_depth = 65536`. `max_depth`, with `max_input_bytes`, `max_nodes`
  and `max_storage_bytes`, is what bounds this part of the heap. Among the
  cases, the largest heap peak is 1,196,280 bytes, for `flat_sum_2048`, the
  sum of 2,048 numbers; `balanced_sum_2048` peaks at 1,083,752 bytes, every
  other case stays below 150,000 bytes, and 46 of the 58 below 30,000 bytes.
- **Errors are cheap.** The seven non-depth error cases peak below 4,700 bytes
  of heap, `right_depth_limit_1` and `depth_limit_1` stop at `max_depth` with
  12,752 and 44,592 bytes respectively, and all nine error cases use at most
  11,856 bytes of stack; a request that exceeds a limit stops before it builds
  what the limit forbids.
- **A power is computed before its size is stored.** `max_integer_bits`
  bounds a power of numbers before it is computed, and its work is charged
  before it is computed too, by the machine words of the operands of its
  squarings and multiplications, as a product or a quotient of numbers is
  charged by the words of its operands. Under the default limits a number
  holds at most 4,096 bits, and `max_exponent` (4,096) rejects an exponent
  such as 4294967023 first. With both `max_exponent` and `max_integer_bits`
  raised far beyond their defaults, the charge of a power such as
  $3^{4294967023}$, about $4.7 \cdot 10^{15}$ units, exceeds the default
  `max_work`, and the power fails before it runs. With `max_work` raised as
  well, the power is computed in full before any limit can stop it: on the
  host above it was still running after more than 100 seconds when it was
  stopped. A sum, a difference, a negation, an inverse, a comparison and
  `Rational::new` charge one unit whatever the size of their operands, and
  the reduction of a fraction is not charged by its steps, so with
  `max_integer_bits` raised far beyond its default their CPU time grows
  with the size of the numbers and their work does not. A host that raises
  these limits bounds the memory and the CPU time of a request itself.
- **Other hosts differ.** Another operating system, page size, allocator or
  compiler version changes the figures, and the stack of a thread that runs
  nothing is not included. On another host, run the command above.

## The cases of the vectors

Each case runs under the limits of its `limits` column. The result is that
of the vector; blocks are the allocations of one run.

| Case | Result | Heap peak (bytes) | Blocks | Stack (bytes) |
| --- | --- | ---: | ---: | ---: |
| `rational_sum` | ok | 3280 | 43 | 11248 |
| `exact_decimal` | ok | 1496 | 28 | 11552 |
| `wide_integer` | ok | 1392 | 27 | 11248 |
| `negative_power` | ok | 2520 | 33 | 11248 |
| `precedence` | ok | 3424 | 36 | 11248 |
| `binomial` | ok | 3778 | 192 | 11856 |
| `factor_product` | ok | 5164 | 162 | 11856 |
| `rational_coefficients` | ok | 3850 | 171 | 11856 |
| `derivative` | ok | 4163 | 170 | 11552 |
| `named_variable` | ok | 4219 | 125 | 11552 |
| `cancellation` | ok | 6572 | 141 | 11856 |
| `integer_product_32` | ok | 1496 | 26 | 11248 |
| `rational_sum_32` | ok | 3280 | 47 | 11248 |
| `integer_product_64` | ok | 1512 | 28 | 11248 |
| `rational_sum_64` | ok | 3280 | 52 | 11248 |
| `integer_product_128` | ok | 1568 | 31 | 11248 |
| `rational_sum_128` | ok | 3344 | 80 | 11248 |
| `integer_product_256` | ok | 1648 | 34 | 11248 |
| `rational_sum_256` | ok | 3440 | 86 | 11248 |
| `integer_product_512` | ok | 1792 | 35 | 11248 |
| `rational_sum_512` | ok | 3688 | 95 | 11248 |
| `integer_product_1024` | ok | 4422 | 74 | 11248 |
| `rational_sum_1024` | ok | 5920 | 177 | 11248 |
| `flat_sum_32` | ok | 18936 | 66 | 11248 |
| `balanced_sum_32` | ok | 18040 | 213 | 11856 |
| `flat_sum_256` | ok | 149752 | 299 | 11552 |
| `balanced_sum_256` | ok | 137576 | 1561 | 11856 |
| `flat_sum_2048` | ok | 1196280 | 2100 | 11552 |
| `balanced_sum_2048` | ok | 1083752 | 12317 | 11856 |
| `right_nested_16` | ok | 17200 | 125 | 11856 |
| `right_nested_63` | ok | 54184 | 412 | 11856 |
| `dense_rational_8` | ok | 5338 | 324 | 11856 |
| `derivative_8` | ok | 6347 | 256 | 11552 |
| `coefficient_cancellation_8` | ok | 5163 | 82 | 11856 |
| `dense_rational_32` | ok | 20506 | 1116 | 11856 |
| `derivative_32` | ok | 24107 | 964 | 11552 |
| `coefficient_cancellation_32` | ok | 5163 | 82 | 11856 |
| `dense_rational_64` | ok | 44146 | 9336 | 11856 |
| `derivative_64` | ok | 48555 | 2033 | 11552 |
| `coefficient_cancellation_64` | ok | 5163 | 82 | 11856 |
| `dense_rational_128` | ok | 100530 | 99425 | 11856 |
| `derivative_128` | ok | 104027 | 12784 | 11552 |
| `coefficient_cancellation_128` | ok | 5163 | 82 | 11856 |
| `dense_product_8` | ok | 19009 | 712 | 11856 |
| `dense_product_32` | ok | 74929 | 2888 | 12160 |
| `dense_product_64` | ok | 149489 | 5976 | 12160 |
| `sparse_product_8` | ok | 4739 | 144 | 11856 |
| `sparse_product_32` | ok | 4739 | 152 | 11856 |
| `sparse_product_128` | ok | 4739 | 160 | 11856 |
| `zero_division_1` | DivisionByZero | 2224 | 34 | 11248 |
| `fractional_power_1` | NonIntegerExponent | 2256 | 36 | 11248 |
| `unknown_symbol_1` | UnknownSymbol | 1931 | 50 | 11552 |
| `rational_function_1` | NotPolynomial | 4659 | 93 | 11856 |
| `degree_limit_1` | ResourceLimit | 1297 | 35 | 11856 |
| `bit_limit_1` | ResourceLimit | 1296 | 33 | 11248 |
| `depth_limit_1` | ResourceLimit | 44592 | 31 | 10944 |
| `right_depth_limit_1` | ResourceLimit | 12752 | 48 | 11856 |
| `invalid_syntax_1` | Syntax | 253 | 20 | 10640 |

## Deep inputs

Each input runs under `max_depth` as given and every other limit far above
what it needs; its levels are the most that `max_depth` accepts, and one
level more fails with `ResourceLimit` naming `max_depth`. `parentheses` is
`eval` of $((\ldots(1)\ldots))$, `right-sums` is `eval` of
$1+(1+(\ldots(1)\ldots))$, and `right-sums-of-x` is `diff` in $x$ of
$x+(x+(\ldots(x)\ldots))$.

| Input | `max_depth` | Levels | Result | Heap peak (bytes) | Stack (bytes) |
| --- | ---: | ---: | --- | ---: | ---: |
| parentheses | 128 | 127 | ok | 44592 | 10944 |
| parentheses | 1024 | 1023 | ok | 356400 | 10944 |
| parentheses | 8192 | 8191 | ok | 2850864 | 10944 |
| parentheses | 65536 | 65535 | ok | 22806576 | 10944 |
| right-sums | 128 | 63 | ok | 54184 | 11856 |
| right-sums | 1024 | 511 | ok | 437672 | 11856 |
| right-sums | 8192 | 4095 | ok | 3505576 | 11856 |
| right-sums | 65536 | 32767 | ok | 28048808 | 11856 |
| right-sums-of-x | 128 | 63 | ok | 54247 | 11552 |
| right-sums-of-x | 1024 | 511 | ok | 438183 | 11552 |
| right-sums-of-x | 8192 | 4095 | ok | 3509671 | 11552 |
| right-sums-of-x | 65536 | 32767 | ok | 28081575 | 11856 |
