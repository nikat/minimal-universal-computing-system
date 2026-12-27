module

public import Tag9.Recursion
public import Tag9.Search
public import Tag9.Composition

@[expose] public section

namespace Tag9.While

variable {n : Nat} {f : Graph n} {g : Graph (n+2)}
variable {r : Wires n} {k i : Nat} {a b : Cmd} {x y : Store} {v : Nat}

def recurse (i k : Nat) (a b : Cmd) :=
  Cmd.seq (init i k a) (.loop (k+2) (update k b))

theorem recursion_sound (sa : Spec f r k a) (sb : Spec g (args r k) (k+3) b)
    (hi : i < k) (lt : Below r k) (e : Exec (recurse i k a b) x y) :
    Iteration f g (fetch r x) (x i) (y k) ∧ Keeps k x y := by
  obtain ⟨z,first,tail⟩ := e.parts
  obtain ⟨⟨kz,iz,cz⟩,vz⟩ := initialized sa hi first
  obtain ⟨iter,stop⟩ := tail.rounds
  have inv {u} (steps : Rounds (k+2) (update k b) z u) :
      Keeps k x u ∧ u (k+1) + u (k+2) = x i ∧
      Iteration f g (fetch r x) (u (k+1)) (u k) := by
    induction steps with
    | nil => rw [iz,cz]; exact ⟨kz,by omega,.start vz⟩
    | @step u t _ pos body ih =>
      obtain ⟨ku,cnt,prev⟩ := ih
      obtain ⟨⟨kt,it,ct⟩,val⟩ := updated sb body
      rw [args,fetch_prepend,fetch_prepend,ku.fetch_eq lt] at val
      rw [it]
      exact ⟨ku.thenKeeps kt,by omega,.next prev val⟩
  obtain ⟨keep,cnt,val⟩ := inv iter
  rw [show y (k+1) = x i by omega] at val
  exact ⟨val,keep⟩

theorem recursion_complete (sa : Spec f r k a) (sb : Spec g (args r k) (k+3) b)
    (hi : i < k) (lt : Below r k) (h : Iteration f g (fetch r x) (x i) v) :
    ∃ y, Exec (recurse i k a b) x y ∧ y k = v := by
  have reach {j w} (it : Iteration f g (fetch r x) j w) (le : j ≤ x i) :
      ∃ z u, Exec (init i k a) x z ∧ Rounds (k+2) (update k b) z u ∧
        Keeps k x u ∧ u (k+1) = j ∧ u (k+2) = x i - j ∧ u k = w := by
    induction it with
    | start base =>
      obtain ⟨z,e,⟨kz,iz,cz⟩,vz⟩ := begin_rec sa hi base
      exact ⟨z,z,e,.nil,kz,iz,cz,vz⟩
    | @next _ _ w _ val ih =>
      obtain ⟨z,u,e,iter,ku,iu,cu,vu⟩ := ih (by omega)
      have gv : g (fetch (args r k) u) w := by
        rw [args,fetch_prepend,fetch_prepend,ku.fetch_eq lt,iu,vu]
        exact val
      obtain ⟨t,step,⟨kt,it,ct⟩,vt⟩ := changed sb gv
      exact ⟨z,t,e,.step iter (by omega) step,ku.thenKeeps kt,by omega,by omega,vt⟩
  obtain ⟨z,y,e,iter,_,_,cnt,vy⟩ := reach h (Nat.le_refl _)
  exact ⟨y,.seq e (iter.done (by omega)),vy⟩

theorem primitive (hf : Realizable f) (hg : Realizable g) :
    Realizable (n:=n+1) (fun x v => Iteration f g (fun i => x i.succ) (x 0) v) := by
  intro r k hr
  let l : Wires n := fun j => r j.succ
  have lt : Below l k := fun j => hr j.succ
  have ha : Below (args l k) (k+3) :=
    ((lt.weak (by omega)).push (by omega : k+1 < k+3)).push (by omega)
  obtain ⟨a,sa⟩ := hf l k lt
  obtain ⟨b,sb⟩ := hg _ _ ha
  exact ⟨recurse (r 0) k a b,recursion_sound sa sb (hr 0) lt,recursion_complete sa sb (hr 0) lt⟩

/-- Compilation of all six defining schemes, with the same register
contract even inside a recursive step or a repeated search test. -/
theorem realizable (h : PartialRecursive f) : Realizable f := by
  induction h with
  | zero => exact const_zero
  | succ => exact successor
  | proj i => exact projection i
  | comp _ _ ih jh => exact composition ih jh
  | prec _ _ ih jh => exact primitive ih jh
  | mu _ ih => exact minimization ih

end Tag9.While
