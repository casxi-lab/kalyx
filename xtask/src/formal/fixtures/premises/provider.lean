module

public import KalyxGen.P.Funs
public import Kalyx.Statements.Basic

@[expose] public section

open KalyxGen.P Kalyx.Statements.Low

namespace Kalyx.Statements.P

/-- Lean takes the matcher of `levelOf` and the proof in `«3", "»` from here. -/
def earlier : charge.Kind → Nat × Fin 5
  | .Ordinary => (1, ⟨3, by decide⟩)
  | .Control n => (n, 0)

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

def readings (r : charge.Record) : Nat := r.amount
def indices (i : Nat) : Nat := i
def counts (i : Nat) : Nat := i

def Adds : Prop :=
  ∀ (r : charge.Record) (n a l : Nat), Stands r a l →
    Agrees (charge.add r n) (readings r) l

def Opened : Prop := ∀ n, n = bound
def Varied : Prop := ∀ n, n = limit
def Summed : Prop := ∀ n : Nat, n + n = n
def Staged : Prop := ∀ n, n = stage
def Joined : Prop := ∀ n, n ≼ocounts n
def Indexed : Prop := ∀ n, n = indices n

inductive Never : Prop
def Kept : Prop := Never → List.map._redArg → Option.all._redArg → limit = 7

local notation "secret" => 1
opaque hidden : Nat := secret
def hidden.kind : Nat := 1
local notation "same" => hidden.kind
inductive «3", "»._inaccessible : Prop
def Odd : Prop := «3", "».val = hidden ∧ same = 1 ∧ core.width = 1 ∧ odds

end Kalyx.Statements.P
