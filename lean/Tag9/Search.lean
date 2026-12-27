module

public import Tag9.Spec

@[expose] public section

namespace Tag9.While

variable {n : Nat} {f : Graph (n+1)} {r : Wires n} {k : Nat} {c : Cmd}

/-- The search evaluates the test at zero, then increments its candidate
only after a completed test with a positive result. -/
def search (k : Nat) (c : Cmd) :=
  Cmd.seq (erase k) (.seq c (.loop (k+1) (.seq (.inc k) c)))

def positiveBefore (f : Graph (n+1)) (x : File (Fin n)) (v : Nat) :=
  ∀ i, i < v → ∃ w, 0 < w ∧ f (prepend i x) w

theorem search_sound (sp : Spec f (prepend k r) (k+1) c) (lt : Below r k)
    {x y} (e : Exec (search k c) x y) :
    (f (prepend (y k) (fetch r x)) 0 ∧ positiveBefore f (fetch r x) (y k)) ∧
      Keeps k x y := by
  obtain ⟨z,init,rest⟩ := e.parts
  cases init.unique (erased k x)
  obtain ⟨w,first,tail⟩ := rest.parts
  obtain ⟨rounds,stop⟩ := tail.rounds
  have inv {u} (h : Rounds (k+1) (.seq (.inc k) c) w u) :
      Keeps k x u ∧ f (prepend (u k) (fetch r x)) (u (k+1)) ∧
        positiveBefore f (fetch r x) (u k) := by
    induction h with
    | nil =>
      obtain ⟨v,kw⟩ := sp.sound first
      have ki := keeps_put x 0 k
      rw [fetch_prepend,ki.fetch_eq lt] at v
      rw [kw k (by omega)]
      refine ⟨ki.thenKeeps (kw.lower (by omega)),v,?_⟩
      simp [positiveBefore,put]
    | @step u t _ pos body ih =>
      obtain ⟨ku,vu,past⟩ := ih
      obtain ⟨s,inc,eval⟩ := body.parts
      cases inc
      obtain ⟨vt,kt⟩ := sp.sound eval
      have ks : Keeps k x (up u k) := ku.thenKeeps (keeps_put _ _ _)
      rw [fetch_prepend,ks.fetch_eq lt] at vt
      rw [kt k (by omega)]
      refine ⟨ks.thenKeeps (kt.lower (by omega)),vt,?_⟩
      intro i hi
      have us : up u k k = u k + 1 := by simp [up,put]
      by_cases eq : i = u k
      · subst i; exact ⟨_,Nat.pos_of_ne_zero pos,vu⟩
      exact past i (by omega)
  obtain ⟨keep,val,past⟩ := inv rounds
  rw [stop] at val
  exact ⟨⟨val,past⟩,keep⟩

theorem search_complete (sp : Spec f (prepend k r) (k+1) c) (lt : Below r k)
    {x v} (hit : f (prepend v (fetch r x)) 0) (past : positiveBefore f (fetch r x) v) :
    ∃ y, Exec (search k c) x y ∧ y k = v := by
  have reach {j t} (hj : positiveBefore f (fetch r x) j)
      (val : f (prepend j (fetch r x)) t) :
      ∃ w y, Exec c (put x k 0) w ∧ Rounds (k+1) (.seq (.inc k) c) w y ∧
        Keeps k x y ∧ y k = j ∧ y (k+1) = t := by
    induction j generalizing t with
    | zero =>
      have ki := keeps_put x 0 k
      have hv : f (fetch (prepend k r) (put x k 0)) t := by
        rw [fetch_prepend,ki.fetch_eq lt]; simpa [put] using val
      obtain ⟨w,run,vw⟩ := sp.complete hv
      have kw := (sp.sound run).2
      exact ⟨w,w,run,.nil,ki.thenKeeps (kw.lower (by omega)),
        (kw k (by omega)).trans (by simp [put]),vw⟩
    | succ j ih =>
      obtain ⟨t',pos,prev⟩ := hj j (by omega)
      obtain ⟨w,u,first,iter,ku,uj,ut⟩ := ih (fun i hi => hj i (by omega)) prev
      have ks : Keeps k x (up u k) := ku.thenKeeps (keeps_put _ _ _)
      have hv : f (fetch (prepend k r) (up u k)) t := by
        rw [fetch_prepend,ks.fetch_eq lt]; simpa [up,put,uj] using val
      obtain ⟨y,run,yt⟩ := sp.complete hv
      have ky := (sp.sound run).2
      exact ⟨w,y,first,.step iter (by omega) (.seq .inc run),ks.thenKeeps (ky.lower (by omega)),
        (ky k (by omega)).trans (by simp [up,put,uj]),yt⟩
  obtain ⟨w,y,first,iter,_,yk,stop⟩ := reach past hit
  exact ⟨y,.seq (erased k x) (.seq first (iter.done stop)),yk⟩

theorem minimization (hf : Realizable f) :
    Realizable (n:=n) (fun x v => f (prepend v x) 0 ∧ positiveBefore f x v) := by
  intro r k lt
  obtain ⟨c,sp⟩ := hf _ (k+1) ((lt.weak (by omega)).push (j:=k) (by omega))
  exact ⟨search k c,search_sound sp lt,fun h => search_complete sp lt h.1 h.2⟩

end Tag9.While
