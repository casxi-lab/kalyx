module

@[expose] public section

namespace KalyxGen.P

inductive charge.Kind where
  | Ordinary
  | Control (level : Nat)

structure charge.Record where
  amount : Nat
  kind : charge.Kind

inductive charge.Never : Prop
-- The compiler adds this name to `Init`.
inductive _root_.Option.all._redArg : Prop
def charge.width : Nat := 1
def _root_.charge.width : Nat := 2

def charge.add (r : charge.Record) (n : Nat) : Except charge.Kind charge.Record :=
  if n < 4 then .ok { r with amount := r.amount + n } else .error .Ordinary

end KalyxGen.P
