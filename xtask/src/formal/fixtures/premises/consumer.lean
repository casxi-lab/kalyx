module

public import KalyxGen.Q.Funs
public import Kalyx.Statements.Basic

@[expose] public section

open KalyxGen.Q

namespace Kalyx.Statements.Q

def levelOf : charge.Kind → Nat
  | .Ordinary => 0
  | .Control n => n

def «3", "» : Fin 5 := ⟨3, by decide⟩

structure Stands (r : charge.Record) (a l : Nat) : Prop where
  amount : a = r.amount
  level : l = levelOf r.kind

def Agrees (r : Except charge.Kind charge.Record) (a l : Nat) : Prop :=
  match r with
  | .ok s => Stands s a l
  | .error k => levelOf k = 0 ∧ a = «3", "».val

/-- A faithful premise, beside a constant with the name of what it binds. -/
def Adds {readings : charge.Record → Nat} : Prop :=
  ∀ (r : charge.Record) (n a l : Nat), Stands r a l →
    Agrees (charge.add r n) (readings r) l
structure _root_.Kalyx.Statements.P where readings : Nat

/-- The text of each premise below is that of its statement. -/
def typed (indices : Nat → id Nat) : Prop := ∀ n, n = indices n

section
open Kalyx.Statements.High
def opened : Prop := ∀ n, n = bound
end
section
variable (limit : Nat)
def varied : Prop := ∀ n, n = limit
end
section
local macro_rules | `($a + $b) => `(Nat.mul $a $b)
def expanded : Prop := ∀ n : Nat, n + n = n
end
section
local infixl:65 (priority := high) " + " => Nat.mul
def notated : Prop := ∀ n : Nat, n + n = n
end
section
local instance : Add Nat := ⟨Nat.mul⟩
def scaled : Prop := ∀ n : Nat, n + n = n
end

def counts (i : Nat) : Nat := i + 1
def joined : Prop := ∀ n, n ≼ocounts n
def staged : Prop := ∀ n, n = stage

inductive Never : Prop
def kept : Prop := Never → List.map._redArg → Option.all._redArg → limit = 7

local notation "secret" => 2
opaque hidden : Nat := secret
opaque hidden.kind : Nat := 1
local notation "same" => hidden.kind
def odd : Prop := «3", "».val = hidden ∧ same = 1 ∧ core.width = 1 ∧ odds

end Kalyx.Statements.Q
