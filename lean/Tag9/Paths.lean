module

public import Tag9.Packing

@[expose] public section

namespace Tag9

variable {Q R E : Type} [DecidableEq R]

variable {m : Machine Q R E} {c d e : Config Q R}

theorem Steps.one (i : E) (h : (m.instruction i).enabled c) (eq : (m.instruction i).target c = d) :
    Steps m c d := eq ▸ .push i h (.refl _)

theorem Steps.trans (a : Steps m c d) (b : Steps m d e) : Steps m c e := by
  induction a with
  | refl => exact b
  | push i h _ ih => exact .push i h (ih b)

theorem Steps.terminal (h : Steps m c d) (rev : Reversible m) (stop : c.pc = m.halt) : c = d := by
  cases h with
  | refl => rfl
  | push i he _ => exact (rev.terminal i (he.1.symm.trans stop)).elim

namespace Packing
variable [DecidableEq Q] [DecidableEq E] {m : Machine Q (Slot R) E} (r : R)

def embed (c : Config Q (Slot R)) : Config (Q ⊕ State) (Slot R) := ⟨.inl c.pc,c.data⟩

theorem lift_steps {c d} (h : Steps m c d) :
    Steps (extend m r) (embed c) (embed d) := by
  induction h with
  | refl => exact .refl _
  | push i he _ ih => exact .push (.inl i) ⟨congrArg Sum.inl he.1,he.2⟩ ih

theorem lift_forever {x} (h : Forever m x) : Forever (extend m r) x := by
  have aux {c} (k : Nat) (a : Active m k c) : Active (extend m r) k (embed c) := by
    induction k generalizing c with
    | zero => trivial
    | succ n ih =>
      obtain ⟨i,e,b⟩ := a
      exact ⟨.inl i,⟨congrArg Sum.inl e.1,e.2⟩,ih b⟩
  exact fun k => aux k (h k)

end Packing
end Tag9
