# Provable Rust subset

Code in kalyx that is to become a proof target is written in the subset of Rust
that the pinned Charon and Aeneas tools translate into Lean 4. kalyx follows
the
[krepi provable Rust subset convention](https://github.com/casxi-lab/krepi/blob/1d8ba6f3f3080cfd0cf92491cd7f382aadf93464/docs/conventions/provable-subset.md),
pinned to commit `1d8ba6f3f3080cfd0cf92491cd7f382aadf93464`, for the
translatable constructs, loop shapes, and design rules.

See [formal verification](../formal-verification.md#provable-subset-and-design-rules)
for how kalyx applies those design rules, including accepted kalyx deviations
and the [module list](../formal-verification.md#module-list) in component
contracts.

## Enumeration names across targets (R6)

Under
[rule R6 of the krepi convention](https://github.com/casxi-lab/krepi/blob/1d8ba6f3f3080cfd0cf92491cd7f382aadf93464/docs/conventions/provable-subset.md#r6-enumeration-names-across-targets),
every enumeration in the proof-target modules must have a name that is unique
across all proof targets. Aeneas generates a `Discriminant` instance named
after the last path segment of the enumeration outside the target's generated
namespace, so two targets defining enumerations with the same short name clash
in Lean even when no proof imports both.

## Mechanical checks

The `subset` step of `cargo xtask check` (implemented in `xtask/src/subset.rs`)
enforces the mechanical checks defined in the
[Mechanical checks section of the krepi convention](https://github.com/casxi-lab/krepi/blob/1d8ba6f3f3080cfd0cf92491cd7f382aadf93464/docs/conventions/provable-subset.md#mechanical-checks)
over the files listed in the kalyx [module list](../formal-verification.md#module-list):
forbidding `static mut`, interior-mutability types (`Cell`, `RefCell`,
`UnsafeCell`, `OnceCell`, `cell::*`, `atomic::*`), `cfg` attributes other than
`#[cfg(test)]` on a module, and macros whose tokens contain those names, plus
running any compile-fail cases for the root package. See
[checks in `cargo xtask check`](../formal-verification.md#checks-in-cargo-xtask-check)
for how the step runs in kalyx.
