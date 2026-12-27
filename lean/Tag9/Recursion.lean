module

public import Tag9.Spec

@[expose] public section

/-!
Primitive recursion uses four consecutive registers for the accumulator,
index, remaining iteration count, and result of the next step.
-/

namespace Tag9.While

variable {n : Nat} {f : Graph n} {g : Graph (n+2)}
variable {r : Wires n} {k i : Nat} {a b : Cmd} {x y : Store} {v : Nat}

def init (i k : Nat) (a : Cmd) :=
  Cmd.seq a (.seq (erase (k+1)) (copy i (k+2) (k+3)))

def update (k : Nat) (b : Cmd) :=
  Cmd.seq b (.seq (copy (k+3) k (k+4)) (.seq (.inc (k+1)) (.dec (k+2))))

def args (r : Wires n) (k : Nat) := prepend k (prepend (k+1) r)

def Initialized (i k : Nat) (x y : Store) :=
  Keeps k x y ∧ y (k+1) = 0 ∧ y (k+2) = x i

def Updated (k : Nat) (x y : Store) :=
  Keeps k x y ∧ y (k+1) = x (k+1) + 1 ∧ y (k+2) = x (k+2) - 1

theorem begin_rec (s : Spec f r k a) (hi : i < k) (h : f (fetch r x) v) :
    ∃ y, Exec (init i k a) x y ∧ Initialized i k x y ∧ y k = v := by
  obtain ⟨z,e,val⟩ := s.complete h
  have keep := (s.sound e).2
  obtain ⟨y,ec,cnt,rest⟩ := copied (i:=i) (j:=k+2) (t:=k+3)
    (by omega) (by omega) (by omega) (put z (k+1) 0)
  refine ⟨y,.seq e (.seq (erased _ _) ec),⟨?_,?_,?_⟩,?_⟩
  · intro j hj
    rw [rest j (by omega) (by omega)]
    simp [put,show j ≠ k+1 by omega,keep j hj]
  · rw [rest (k+1) (by omega) (by omega)]
    simp [put]
  · rw [cnt]
    simp [put,show i ≠ k+1 by omega,keep i hi]
  · rw [rest k (by omega) (by omega)]
    simp [put,val]

theorem initialized (s : Spec f r k a) (hi : i < k) (e : Exec (init i k a) x y) :
    Initialized i k x y ∧ f (fetch r x) (y k) := by
  obtain ⟨z,run,_⟩ := e.parts
  have v := (s.sound run).1
  obtain ⟨w,ew,p,eq⟩ := begin_rec s hi v
  cases e.unique ew
  exact ⟨p,eq.symm ▸ v⟩

theorem changed (s : Spec g (args r k) (k+3) b) (h : g (fetch (args r k) x) v) :
    ∃ y, Exec (update k b) x y ∧ Updated k x y ∧ y k = v := by
  obtain ⟨z,e,val⟩ := s.complete h
  have keep := (s.sound e).2
  obtain ⟨w,ec,cop,rest⟩ := copied (i:=k+3) (j:=k) (t:=k+4)
    (by omega) (by omega) (by omega) z
  refine ⟨_,.seq e (.seq ec (.seq .inc .dec)),⟨?_,?_,?_⟩,?_⟩
  · intro j hj
    simp [down,up,put,show j ≠ k+2 by omega,show j ≠ k+1 by omega,
      rest j (by omega) (by omega),keep j (by omega)]
  · simp [down,up,put,rest (k+1) (by omega) (by omega),keep (k+1) (by omega)]
  · simp [down,up,put,rest (k+2) (by omega) (by omega),keep (k+2) (by omega)]
  · simp [down,up,put,cop,val]

theorem updated (s : Spec g (args r k) (k+3) b) (e : Exec (update k b) x y) :
    Updated k x y ∧ g (fetch (args r k) x) (y k) := by
  obtain ⟨z,run,_⟩ := e.parts
  have v := (s.sound run).1
  obtain ⟨w,ew,p,eq⟩ := changed s v
  cases e.unique ew
  exact ⟨p,eq.symm ▸ v⟩

end Tag9.While
