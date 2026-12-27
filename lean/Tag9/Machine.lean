module

public import Tag9.Statement

@[expose] public section

namespace Tag9

/-- A finite, duplicate-free enumeration of all elements of a type. -/
structure Enum (X : Type) where
  items : List X
  unique : items.Nodup
  complete : ∀ i, i ∈ items

/-- Counter instructions, including non-destructive zero and positivity tests. -/
inductive Op (R : Type) where
  | inc (r : R) | dec (r : R) | testZ (r : R) | testP (r : R) | nop

/-- A machine configuration consists of its control state and its counters. -/
structure Config (Q R : Type) where
  pc : Q
  data : File R

/-- A directed edge labelled with a single counter instruction. -/
structure Edge (Q R : Type) where
  src : Q
  op : Op R
  dest : Q

/-- A finite counter program with designated entry and halt states. -/
structure Machine (Q R E : Type) where
  states : Enum Q
  regs : Enum R
  edges : Enum E
  entry : Q
  halt : Q
  instruction : E → Edge Q R

variable {Q R E : Type}

/-- Replace the value of just one register. -/
def put [DecidableEq R] (x : File R) (r : R) (n : Nat) : File R :=
  fun j => if j = r then n else x j

/-- A decrement requires a positive register. Tests require their indicated condition. -/
def Op.ready (x : File R) : Op R → Bool
  | .testZ i => x i == 0
  | .dec i | .testP i => x i != 0
  | .inc _ | .nop => true

/-- Register update of an enabled instruction. The tests and skip leave data intact. -/
def Op.act [DecidableEq R] (x : File R) : Op R → File R
  | .inc i => put x i (x i+1)
  | .dec i => put x i (x i-1)
  | _ => x

/-- The current state must be the edge source and the instruction must be enabled. -/
def Edge.enabled (u : Edge Q R) (c : Config Q R) : Prop :=
  c.pc = u.src ∧ u.op.ready c.data = true

/-- Apply the instruction and enter the destination state. -/
def Edge.target [DecidableEq R] (u : Edge Q R) (c : Config Q R) : Config Q R :=
  ⟨u.dest,u.op.act c.data⟩

/-- Exactly one enabled edge at each nonterminal configuration and no outgoing
edge at the halt state. No backward determinism is required. -/
structure Standard (m : Machine Q R E) : Prop where
  terminal : ∀ i, (m.instruction i).src ≠ m.halt
  deterministic : ∀ c i j, (m.instruction i).enabled c → (m.instruction j).enabled c → i = j
  total : ∀ c : Config Q R, c.pc ≠ m.halt → ∃ i, (m.instruction i).enabled c

/-- A finite path of enabled source instructions, allowing a path of length zero. -/
inductive Steps [DecidableEq R] (m : Machine Q R E) : Config Q R → Config Q R → Prop
  | refl (c) : Steps m c c
  | push {c d} (i : E) : (m.instruction i).enabled c →
      Steps m ((m.instruction i).target c) d → Steps m c d

/-- A terminating run from the entry with the specified initial file. -/
def Halts [DecidableEq R] (m : Machine Q R E) (x : File R) : Prop :=
  ∃ y, Steps m ⟨m.entry,x⟩ ⟨m.halt,y⟩

/-- A terminating run yielding v in the designated output register. -/
def Outputs [DecidableEq R] (m : Machine Q R E) (x : File R) (o : R) (v : Nat) : Prop :=
  ∃ y, Steps m ⟨m.entry,x⟩ ⟨m.halt,y⟩ ∧ y o = v

end Tag9
