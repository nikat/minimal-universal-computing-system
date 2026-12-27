module

public import Tag9.Base

@[expose] public section

namespace Tag9

variable {Q R E : Type} [DecidableEq R]

/-- Two additional counters for a reversible history and a scratch transfer. -/
inductive Slot (R : Type) where
  | orig (r : R)
  | hist
  | work
  deriving DecidableEq

def Op.inv : Op R → Op R
  | .inc i => .dec i
  | .dec i => .inc i
  | other => other

def Edge.inverse (u : Edge Q R) : Edge Q R := ⟨u.dest,u.op.inv,u.src⟩

/-- Unique predecessor and successor whenever they exist. The program is
allowed to be partial outside its reachable configurations. -/
structure Reversible (m : Machine Q R E) : Prop where
  terminal : ∀ i, (m.instruction i).src ≠ m.halt
  deterministic : ∀ c i j, (m.instruction i).enabled c → (m.instruction j).enabled c → i = j
  backward : ∀ c i j, (m.instruction i).inverse.enabled c → (m.instruction j).inverse.enabled c → i = j

theorem Edge.can_reverse {u : Edge Q R} {c} (h : u.enabled c) :
    u.inverse.enabled (u.target c) := by
  refine ⟨rfl,?_⟩
  obtain ⟨src,op,dest⟩ := u
  cases op <;> simp [inverse,Op.inv,Op.ready,Op.act,Edge.target,put,enabled] at h ⊢
  all_goals exact h.2

/-- A finite prefix of at least the requested number of proper transitions. -/
def Active (m : Machine Q R E) : Nat → Config Q R → Prop
  | 0, _ => True
  | k+1, c => ∃ e, (m.instruction e).enabled c ∧ Active m k ((m.instruction e).target c)

def Forever (m : Machine Q R E) (x : File R) :=
  ∀ k, Active m k ⟨m.entry,x⟩

theorem Active.shorten {m : Machine Q R E} {k c} (h : Active m (k+1) c) : Active m k c := by
  induction k generalizing c with
  | zero => trivial
  | succ k ih =>
    obtain ⟨e,a,b⟩ := h
    exact ⟨e,a,ih b⟩

theorem Active.pre {m : Machine Q R E} {k c d} (h : Active m k d) (s : Steps m c d) :
    Active m k c := by
  induction s with
  | refl => exact h
  | push i a _ ih => exact Active.shorten (m:=m) (k:=k) ⟨i,a,ih h⟩

end Tag9
