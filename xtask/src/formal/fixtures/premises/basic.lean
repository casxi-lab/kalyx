module

public meta import Lean

@[expose] public section

namespace Kalyx.Statements

-- A name below the generated namespace of `Q`, whose stage shows its value all the same.
def _root_.KalyxGen.Q.limit : Nat := 7
def limit : Nat := KalyxGen.Q.limit
def Low.bound : Nat := 1
def High.bound : Nat := 2
notation:50 a:51 " ≼o" b:51 => Nat.le a b
def Two.{a, b} : Prop := ∀ (_ : Sort a) (_ : Sort b), True
def Seen.{u} {α : Sort u} (_ : α) : Prop := True
-- The compiler adds this name to `Init`, so Lean refuses a documentation comment here.
inductive _root_.List.map._redArg : Prop

open Lean Elab

/-- 1 in the stage of `P` and 2 in that of `Q`, which both build this module. -/
elab "here" : term => return mkRawNatLit (if ← System.FilePath.pathExists "KalyxGen/P" then 1 else 2)
def stage : Nat := here

/-- Names that could show alike, each pair for `P` and for `Q`. -/
meta def names : List (Name × Name) :=
  let one := Name.str .anonymous
  let below n := Name.str (.str n "3\", \"") "_inaccessible"
  [(one "\x010", one "\n"), (.str (one "a.b") "c", `a.b.c), (.num `a 7, .str `a "7"),
    (one "«a b»", one "a b"), (`KalyxGen.P.charge.Never, `charge.Never),
    (below `Kalyx.Statements.P, below `Kalyx.Statements.Q),
    (below `Kalyx.Statements.P, below (.str (.str (one "copy of Kalyx") "Statements") "P"))]

run_cmd Command.liftCoreM do
  for n in names.flatMap fun (p, q) => [p, q] do
    unless [`KalyxGen, `Kalyx.Statements.P].any (·.isPrefixOf n) do
      addDecl (.axiomDecl { name := n, levelParams := [], type := mkSort 0, isUnsafe := false })

/-- The string of `bytes`, whether they are UTF-8 or not. -/
meta unsafe def madeOf (bytes : ByteArray) : String := String.ofByteArray bytes lcProof
@[implemented_by madeOf] meta opaque ofBytes (bytes : ByteArray) : String

/-- What `P` and what `Q` has of each of these pairs and of those of a generated name, two levels,
the levels of a constant and two times two strings. -/
elab "odds" : term => do
  let u := fun s => Level.param (.str .anonymous s)
  let more := [(mkConst `KalyxGen.P.charge.width, mkConst `charge.width),
    (.sort (u "?u + 1"), .sort (.succ (u "?u"))), (.sort (u "u\nv"), .sort (u "u\\10v")),
    (.const ``Two [u "?u, ?v", u "?w"], .const ``Two [u "?u", u "?v, ?w"]),
    (mkStrLit "\n", mkStrLit "\\10;"), (mkStrLit (ofBytes ⟨#[0xC0, 0x41]⟩), mkStrLit "A")]
  let first := (← getCurrNamespace) == `Kalyx.Statements.P
  (names.map (fun (p, q) => (mkConst p, mkConst q)) ++ more).foldrM (init := mkConst ``True)
    fun (p, q) rest => return mkAnd (← Meta.mkAppM ``Seen #[if first then p else q]) rest

end Kalyx.Statements
