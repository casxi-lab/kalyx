# Provable Rust subset

Code in kalyx that is to become a proof target is written in the subset of Rust
that the pinned Charon and Aeneas tools translate into Lean 4. kalyx follows
the
[krepi provable Rust subset convention](https://github.com/casxi-lab/krepi/blob/40e8b82ca22a3a18fa66c8bbf954d25ee79b2484/docs/conventions/provable-subset.md),
pinned to commit `40e8b82ca22a3a18fa66c8bbf954d25ee79b2484`, for the
translatable constructs, loop shapes, and design rules.

See [formal verification](../formal-verification.md#provable-subset-and-design-rules)
for how kalyx applies those design rules, including accepted kalyx deviations
and the [module list](../formal-verification.md#module-list) in component
contracts.

## Enumeration names across targets (R6)

[Rule R6 of the krepi convention](https://github.com/casxi-lab/krepi/blob/40e8b82ca22a3a18fa66c8bbf954d25ee79b2484/docs/conventions/provable-subset.md#r6-enumeration-names-across-targets)
states what several proof targets may have in common:

- **Enumerations.** Two targets may each define an enumeration of the same
  name, and two targets may extract the same enumeration: a Lean module can
  import the generated definitions of both, as long as the two share no
  external item. The reviewed patch of the pinned Aeneas names the
  `Discriminant` instance of every enumeration
  `<enumeration>.instDiscriminant`, inside the generated namespace of its
  target.
- **External items.** Two targets may not both reach one external item, that
  is, an item that the generated Lean of a target declares without a
  definition: an item of kalyx that the target cuts, or, unless the Aeneas
  library models it, a function, a constant, a static or a type with private
  fields of the standard library or of a dependency, such as
  `num_bigint::BigInt`. Each target declares it at the root, under a name that
  does not depend on the target, so a Lean module that imports both
  declarations fails, and the merge of the gate reports the two declarations
  even when no proof imports both.

The qualification case `r6-same-enum-name` imports two modules that each define
an enumeration of one name, and `enum-in-two-parts` two extractions of one
enumeration.

kalyx keeps one rule of its own, which is stricter than R6: two different
enumerations that proof targets extract have different names, that is,
different last components of their paths. The rule allows several targets to
extract the same enumeration, and it does not cover enumerations that no proof
target extracts. Review checks this rule; the `subset` step does not.

## Names that Lean takes for its own (R8, R9)

New code gives no variant of an enumeration the name `Bool` or `Result`
([rule R8](https://github.com/casxi-lab/krepi/blob/40e8b82ca22a3a18fa66c8bbf954d25ee79b2484/docs/conventions/provable-subset.md#r8-variants-named-like-a-type-of-lean)),
and no binding a keyword of Lean such as `at`, `end` or `open`
([rule R9](https://github.com/casxi-lab/krepi/blob/40e8b82ca22a3a18fa66c8bbf954d25ee79b2484/docs/conventions/provable-subset.md#r9-bindings-named-like-a-keyword-of-lean)).
Merged code that the tools translate keeps its names. No mechanical check looks
for them; the gate rejects a target whose generated Lean does not type-check.

## Mechanical checks

The `subset` step of `cargo xtask check` (implemented in `xtask/src/subset.rs`)
enforces the mechanical checks defined in the
[Mechanical checks section of the krepi convention](https://github.com/casxi-lab/krepi/blob/40e8b82ca22a3a18fa66c8bbf954d25ee79b2484/docs/conventions/provable-subset.md#mechanical-checks)
over the files listed in the kalyx [module list](../formal-verification.md#module-list):
forbidding `static mut`, interior-mutability types (`Cell`, `RefCell`,
`UnsafeCell`, `OnceCell`, `cell::*`, `atomic::*`), `cfg` attributes other than
`#[cfg(test)]` on a module, and macros whose tokens contain those names, plus
running any compile-fail cases for the root package. See
[checks in `cargo xtask check`](../formal-verification.md#checks-in-cargo-xtask-check)
for how the step runs in kalyx.
