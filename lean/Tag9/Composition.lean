module

public import Tag9.Spec

@[expose] public section

namespace Tag9.While

variable {m n : Nat}

/-- Consecutive registers for intermediate results of a composition. -/
def row (k : Nat) (m : Nat) : Wires m := fun i => k + i.val

theorem row_below (k m : Nat) : Below (row k m) (k+m) :=
  fun i => Nat.add_lt_add_left i.isLt _

theorem row_tail (k : Nat) (i : Fin m) : row k (m+1) i.succ = row (k+1) m i := by
  simp [row]; omega

structure Batch (g : Fin m → Graph n) (r : Wires n) (k : Nat) (c : Cmd) : Prop where
  sound : ∀ {x y}, Exec c x y →
    (∀ i, g i (fetch r x) (y (row k m i))) ∧ Keeps k x y
  complete : ∀ {x v}, (∀ i, g i (fetch r x) (v i)) →
    ∃ y, Exec c x y ∧ fetch (row k m) y = v

theorem batch (g : Fin m → Graph n) (h : ∀ i, Realizable (g i)) (r : Wires n)
    (k : Nat) (lt : Below r k) : ∃ c, Batch g r k c := by
  induction m generalizing k with
  | zero =>
    refine ⟨erase k,?_,?_⟩
    · intro x y e
      cases e.unique (erased k x)
      exact ⟨fun i => Fin.elim0 i, keeps_put _ _ _⟩
    · intro x v _
      exact ⟨_,erased k x,funext (fun i => Fin.elim0 i)⟩
  | succ m ih =>
    obtain ⟨a,first⟩ := h 0 r k lt
    obtain ⟨b,rest⟩ := ih (fun i => g i.succ) (fun i => h i.succ) (k+1) (lt.weak (by omega))
    refine ⟨.seq a b,?_,?_⟩
    · intro x y e
      obtain ⟨z,ea,eb⟩ := e.parts
      obtain ⟨v,ka⟩ := first.sound ea
      obtain ⟨w,kb⟩ := rest.sound eb
      rw [ka.fetch_eq lt] at w
      refine ⟨?_,ka.thenKeeps (kb.lower (by omega))⟩
      intro i
      cases i using Fin.cases with
      | zero =>
        change g 0 (fetch r x) (y k)
        rw [kb k (by omega)]
        exact v
      | succ j => rw [row_tail]; exact w j
    · intro x v hv
      obtain ⟨z,ea,va⟩ := first.complete (hv 0)
      have eq := (first.sound ea).2.fetch_eq lt
      obtain ⟨y,eb,vb⟩ := rest.complete (x:=z) (v:=fun i => v i.succ)
        (fun i => by rw [eq]; exact hv i.succ)
      refine ⟨y,.seq ea eb,?_⟩
      funext i
      cases i using Fin.cases with
      | zero => exact ((rest.sound eb).2 k (by omega)).trans va
      | succ j =>
        change y (row k (m+1) j.succ) = _
        rw [row_tail]; exact congrFun vb j

theorem composition {f : Graph m} {g : Fin m → Graph n}
    (hf : Realizable f) (hg : ∀ i, Realizable (g i)) :
    Realizable (n:=n) (fun x v => ∃ y, (∀ i, g i x (y i)) ∧ f y v) := by
  intro r k lt
  let j := k+1+m
  obtain ⟨a,sa⟩ := batch g hg r (k+1) (lt.weak (by omega))
  obtain ⟨b,sb⟩ := hf _ _ (row_below (k+1) m)
  have gt : k < j := by unfold j; omega
  have move := copied (i:=j) (j:=k) (t:=j+1) (by omega) (by omega) (by omega)
  refine ⟨.seq a (.seq b (copy j k (j+1))),?_,?_⟩
  · intro x y e
    obtain ⟨z,ea,e'⟩ := e.parts
    obtain ⟨w,eb,ec⟩ := e'.parts
    obtain ⟨va,ka⟩ := sa.sound ea
    obtain ⟨vb,kb⟩ := sb.sound eb
    obtain ⟨t,run,eq,keep⟩ := move w
    cases ec.unique run
    rw [eq]
    exact ⟨⟨fetch (row (k+1) m) z, va, vb⟩,
      ((ka.lower (by omega : k ≤ k+1)).thenKeeps (kb.lower (by omega))).thenKeeps
        (fun i h => keep i (by omega) (by omega))⟩
  · rintro x v ⟨u,hu,hv⟩
    obtain ⟨z,ea,va⟩ := sa.complete hu
    obtain ⟨w,eb,vb⟩ := sb.complete (x:=z) (v:=v) (by rw [va]; exact hv)
    obtain ⟨t,run,eq,_⟩ := move w
    exact ⟨t,.seq ea (.seq eb run),eq.trans vb⟩

end Tag9.While
