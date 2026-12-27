module

public import Tag9.Copy
public import Tag9.Statement

@[expose] public section

namespace Tag9.While

variable {n : Nat} {x y z : Store} {k : Nat}
abbrev Wires (n : Nat) := Fin n → Nat

def Below (r : Wires n) (k : Nat) := ∀ i, r i < k
def fetch (r : Wires n) (x : Store) : File (Fin n) := fun i => x (r i)
def Keeps (k : Nat) (x y : Store) := ∀ i, i < k → y i = x i

theorem Keeps.refl (k : Nat) (x : Store) : Keeps k x x := fun _ _ => rfl
theorem Keeps.thenKeeps (a : Keeps k x y) (b : Keeps k y z) :
    Keeps k x z := fun j h => (b j h).trans (a j h)
theorem Keeps.lower {j} (h : Keeps k x y) (hj : j ≤ k) : Keeps j x y :=
  fun _ hi => h _ (Nat.lt_of_lt_of_le hi hj)

theorem Keeps.fetch_eq {r : Wires n} (h : Keeps k x y) (hr : Below r k) :
    fetch r y = fetch r x := funext fun i => h _ (hr i)

theorem keeps_put (x : Store) (v k : Nat) : Keeps k x (put x k v) :=
  fun i hi => by simp [put,Nat.ne_of_lt hi]

theorem Below.weak {r : Wires n} {k' : Nat} (h : Below r k) (hk : k ≤ k') :
    Below r k' := fun i => Nat.lt_of_lt_of_le (h i) hk

theorem Below.push {r : Wires n} {j} (h : Below r k) (hj : j < k) :
    Below (prepend j r) k := by
  intro i
  cases i using Fin.cases
  · exact hj
  · exact h _

theorem fetch_prepend (j : Nat) (r : Wires n) (x : Store) :
    fetch (prepend j r) x = prepend (x j) (fetch r x) := by
  funext i
  cases i using Fin.cases <;> rfl

/-- The output is placed in register k. Smaller registers are preserved,
and the contents of the scratch space above k can be arbitrary. -/
structure Spec (g : Graph n) (r : Wires n) (k : Nat) (c : Cmd) : Prop where
  sound : ∀ {x y}, Exec c x y → g (fetch r x) (y k) ∧ Keeps k x y
  complete : ∀ {x v}, g (fetch r x) v → ∃ y, Exec c x y ∧ y k = v

def Realizable (g : Graph n) :=
  ∀ r k, Below r k → ∃ c, Spec g r k c

theorem const_zero : Realizable (n:=n) (fun _ v => v = 0) := by
  intro r k _
  refine ⟨erase k,?_,?_⟩
  · intro x y e
    cases e.unique (erased k x)
    exact ⟨by simp [put], keeps_put _ _ _⟩
  · rintro x v rfl
    exact ⟨_,erased k x,by simp [put]⟩

theorem projection (i : Fin n) : Realizable (fun x v => v = x i) := by
  intro r k h
  have hex := copied (Nat.ne_of_lt (h i)) (Nat.lt_succ_of_lt (h i)) (Nat.lt_succ_self k)
  refine ⟨copy (r i) k (k+1),?_,?_⟩
  · intro x y e
    obtain ⟨z,run,value,keep⟩ := hex x
    cases e.unique run
    exact ⟨value,fun j hj => keep j (by omega) (by omega)⟩
  · rintro x v rfl
    obtain ⟨z,run,value,_⟩ := hex x
    exact ⟨z,run,value⟩

theorem successor : Realizable (n:=1) (fun x v => v = x 0 + 1) := by
  intro r k h
  obtain ⟨c,s⟩ := projection 0 r k h
  refine ⟨.seq c (.inc k),?_,?_⟩
  · intro x y e
    obtain ⟨z,run,inc⟩ := e.parts
    obtain ⟨eq,keep⟩ := s.sound run
    cases inc
    exact ⟨by simp [up,put,eq],keep.thenKeeps (keeps_put _ _ _)⟩
  · rintro x v rfl
    obtain ⟨y,run,val⟩ := s.complete (x:=x) rfl
    exact ⟨_,.seq run .inc,by simp [up,put,val]⟩

end Tag9.While
