# Provable Rust subset

Code in kalyx that is to become a proof target is written in the subset of Rust
that the pinned Charon and Aeneas tools translate into Lean 4. kalyx follows
the
[krepi provable Rust subset convention](https://github.com/casxi-lab/krepi/blob/d2d42f229ed197124d1d77c559520203ba2787a9/docs/conventions/provable-subset.md),
pinned to commit `d2d42f229ed197124d1d77c559520203ba2787a9`, for the
translatable constructs, loop shapes, and design rules.

See [formal verification](../formal-verification.md#provable-subset-and-design-rules)
for how kalyx applies those design rules, including accepted kalyx deviations
and the [module list](../formal-verification.md#module-list) in component
contracts.

## Enumeration names across targets (R6)

[Rule R6 of the krepi convention](https://github.com/casxi-lab/krepi/blob/d2d42f229ed197124d1d77c559520203ba2787a9/docs/conventions/provable-subset.md#r6-enumeration-names-across-targets)
states what several proof targets may have in common:

- **Enumerations.** Two targets may each define an enumeration of the same
  name, and two targets may extract the same enumeration: a Lean module can
  import the generated definitions of both, as long as the two share no
  external item. The reviewed patch of the pinned Aeneas names the
  `Discriminant` instance of every enumeration
  `<enumeration>.instDiscriminant`, inside the generated namespace of its
  target.
- **External items.** Two targets may not both reach one external item, that
  is, a function or a type that the generated Lean of a target declares
  without a definition: an item of the standard library that the Aeneas
  library does not model, a function of a dependency, a type of a dependency
  with private fields, such as `num_bigint::BigInt`, or an item of kalyx that
  the target cuts. Each target declares it at the root, under a name that
  does not depend on the target, so a Lean module that imports both
  declarations fails, and the merge of the gate reports the two declarations
  even when no proof imports both.

kalyx keeps one rule of its own, which is stricter than R6: two different
enumerations that proof targets extract have different names, that is,
different last components of their paths. The rule allows several targets to
extract the same enumeration, and it does not cover enumerations that no proof
target extracts. Review checks this rule; the `subset` step does not.

## Mechanical checks

The `subset` step of `cargo xtask check` (implemented in `xtask/src/subset.rs`)
enforces the mechanical checks defined in the
[Mechanical checks section of the krepi convention](https://github.com/casxi-lab/krepi/blob/d2d42f229ed197124d1d77c559520203ba2787a9/docs/conventions/provable-subset.md#mechanical-checks)
over the files listed in the kalyx [module list](../formal-verification.md#module-list):
forbidding `static mut`, interior-mutability types (`Cell`, `RefCell`,
`UnsafeCell`, `OnceCell`, `cell::*`, `atomic::*`), `cfg` attributes other than
`#[cfg(test)]` on a module, and macros whose tokens contain those names, plus
running any compile-fail cases for the root package. See
[checks in `cargo xtask check`](../formal-verification.md#checks-in-cargo-xtask-check)
for how the step runs in kalyx.
