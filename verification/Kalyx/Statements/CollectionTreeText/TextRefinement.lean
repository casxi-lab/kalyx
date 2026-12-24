module

public import Kalyx.Statements.CollectionTreeText.Representation

/-!
# Collection text scans: refinement statements

Registered A3 statements about the three functions of
`src/value/collection/text.rs`: each, as extracted into
`KalyxGen.CollectionTreeText`, returns normally with the whole result of the
function of the same name in `Kalyx.Spec.Value.TreeText`, a failed charge
included.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open KalyxGen.CollectionTreeText
open Kalyx.Spec.Value

namespace Kalyx.Statements.CollectionTreeText

/-- `starts_character` returns normally on every byte, with `startsCharacter` of
it. It rejects the test `byte & 0x40 != 0x80`, which every byte passes, so that the
continuation bytes `0x80` to `0xbf` would start characters too. -/
def StartsCharacterRefines : Prop :=
  forall b : Std.U8,
    value.collection.text.starts_character b = ok (startsCharacter (byteOf b))

/-- `char_count` returns normally with the whole result of `charCount` on the bytes
that `as_bytes` returned: the count and the context after one charge for each byte,
or the first failed charge and the context after it. The bytes need not be valid
UTF-8. It rejects a scan that charges once for the whole text. -/
def CharCountRefines : Prop :=
  forall (S E : Type) (M : ChargeModel S E) (R : Reading S E), ChargeRefines chargeFn M R ->
    forall (text : Str) (bytes : Slice Std.U8), BytesOf asBytesFn text bytes ->
      forall (c : Ctx) (s : S), R.sees c s ->
        Gives R (fun n => n.val) (value.collection.text.char_count text c)
          (charCount M (bytes.val.map byteOf) s)

/-- `char_offset` returns normally with the whole result of `charOffset` on the
bytes that `as_bytes` returned, for every position: the offset of that character, or
the number of bytes when there are fewer, and the context after one charge for each
byte up to that offset, included. It rejects a scan that returns the position
itself. -/
def CharOffsetRefines : Prop :=
  forall (S E : Type) (M : ChargeModel S E) (R : Reading S E), ChargeRefines chargeFn M R ->
    forall (text : Str) (bytes : Slice Std.U8), BytesOf asBytesFn text bytes ->
      forall (position : Std.Usize) (c : Ctx) (s : S), R.sees c s ->
        Gives R (fun n => n.val) (value.collection.text.char_offset text position c)
          (charOffset M (bytes.val.map byteOf) position.val s)

end Kalyx.Statements.CollectionTreeText

end
