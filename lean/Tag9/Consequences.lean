module

public import Tag9.Evaluator

@[expose] public section

namespace Tag9

def inputs (p x : Nat) : File (Fin 2) := fun i => if i = 0 then p else x

/-- The two-argument statement from the paper. It suffices that the joint
evaluation graph is partial recursive. No universality or parameterization
property of the numbering is needed. The same finite template works for
every program number and argument. -/
theorem numbering (φ : Nat → Nat → Nat → Prop)
    (h : PartialRecursive (n:=2) (fun s v => φ (s 0) (s 1) v)) :
    ∃ t : Template (Fin 2), ∀ p x,
      (∀ v, FirstReport (t.render (inputs p x)) v ↔ φ p x v) ∧
      (Diverges (t.render (inputs p x)) ↔ ¬∃ v, φ p x v) := by
  obtain ⟨t,ht⟩ := partial_recursive h
  exact ⟨t,fun p x => ht (inputs p x)⟩

theorem PartialRecursive.single {n : Nat} {g : Graph n} (h : PartialRecursive g)
    {x u v} (a : g x u) (b : g x v) : u = v := by
  obtain ⟨_,ht⟩ := partial_recursive h
  exact ((ht x).1 u |>.mpr a).unique ((ht x).1 v |>.mpr b)

/-- Halting at either of the two possible terminal lengths, with no
reference to the decoder. -/
def TagHalts (w : Nine.Word) : Prop :=
  ∃ t z, run t w = some z ∧ z.length < 2

theorem terminal_word (z : Nine.Word) : Nine.step z = none ↔ z.length < 2 := by
  cases z with
  | nil => decide
  | cons _ z =>
    cases z with
    | nil => simp [Nine.step]
    | cons => simp [Nine.step]

/-- A bounded test for the existence of a terminal configuration at or
before time t. The bound counts deletions of pairs. -/
def stopsBy (w : Nine.Word) (t : Nat) : Bool := (run (t+1) w).isNone

theorem stopsBy_iff (w : Nine.Word) (t : Nat) :
    stopsBy w t = true ↔ ∃ k z, k ≤ t ∧ run k w = some z ∧ z.length < 2 := by
  constructor
  · intro test
    induction t with
    | zero =>
      refine ⟨0,w,Nat.le_refl _,rfl,(terminal_word w).mp ?_⟩
      cases e : Nine.step w <;> simp_all [stopsBy,run]
    | succ t ih =>
      rw [stopsBy,run_add] at test
      cases e : run (t+1) w with
      | none =>
        obtain ⟨k,z,le,hit,short⟩ := ih (by simp [stopsBy,e])
        exact ⟨k,z,by omega,hit,short⟩
      | some z =>
        refine ⟨t+1,z,Nat.le_refl _,e,(terminal_word z).mp ?_⟩
        rw [e] at test
        cases h : Nine.step z <;> simp_all [run]
  · rintro ⟨k,z,le,hit,short⟩
    rw [stopsBy,show t+1 = k + ((t-k)+1) by omega,run_add,hit]
    simp [run,(terminal_word z).mpr short]

theorem halting_test (w : Nine.Word) : TagHalts w ↔ ∃ t, stopsBy w t = true := by
  constructor
  · rintro ⟨t,z,hit,short⟩
    exact ⟨t,(stopsBy_iff w t).mpr ⟨t,z,Nat.le_refl _,hit,short⟩⟩
  · rintro ⟨t,test⟩
    obtain ⟨k,z,_,hit,short⟩ := (stopsBy_iff w t).mp test
    exact ⟨k,z,hit,short⟩

theorem Diverges.not_halted {w} (d : Diverges w) (h : TagHalts w) : False := by
  obtain ⟨t,test⟩ := (halting_test w).mp h
  obtain ⟨u,atTime,_⟩ := d (t+1)
  simp [stopsBy,atTime] at test

/-- Every domain of a partial recursive function reduces to ordinary
length-based tag halting by filling a fixed template. -/
theorem halting_reduction {n : Nat} {g : Graph n} (h : PartialRecursive g) :
    ∃ t : Template (Fin n), ∀ x, TagHalts (t.render x) ↔ ∃ v, g x v := by
  obtain ⟨t,ht⟩ := partial_recursive h
  refine ⟨t,fun x => ⟨fun halt => ?_,?_⟩⟩
  · by_cases existsV : ∃ v, g x v
    · exact existsV
    · exact (((ht x).2.mpr existsV).not_halted halt).elim
  · rintro ⟨v,hv⟩
    obtain ⟨_,s,_,_,_,_,endAt,_⟩ := ((ht x).1 v).mpr hv
    exact ⟨s,_,endAt,by decide⟩

end Tag9
