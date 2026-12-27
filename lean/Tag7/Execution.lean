module

public import Tag7.Trace

@[expose] public section

namespace Tag7
open Seven (Word step)

def Returns (w : Word) (v : Nat) :=
  ∃ a b, a < b ∧ (∃ u, run a w = some u ∧ decode u = some v) ∧
    run b w = some [Seven.Letter.b] ∧ run (b+1) w = none ∧
    ∀ n u, run n w = some u → n ≠ a → decode u = none

theorem run_add (n k : Nat) (w : Word) :
    run (n+k) w = (run n w).bind (run k) := by
  induction n generalizing w with
  | zero => simp [run]
  | succ n ih =>
    rw [Nat.succ_add,run,run]
    cases step w <;> simp [ih]

theorem Walk.real {q : Word → Prop} {w x} (p : Walk q w x) :
    ∃ n, run n w = some x ∧ ∀ j, j < n → ∃ a, run j w = some a ∧ q a := by
  induction p with
  | refl => exact ⟨0,rfl,by simp⟩
  | @push v y z h hs _ ih =>
    obtain ⟨n,hn,hq⟩ := ih
    refine ⟨n+1,by simp [run,hs,hn],?_⟩
    intro j hj
    cases j with
    | zero => exact ⟨v,rfl,h⟩
    | succ j => simpa [run,hs] using hq j (by omega)

theorem Reports.real {w v} (p : Reports w v) : Returns w v := by
  obtain ⟨x,y,h1,hv,hy,h2⟩ := p
  obtain ⟨a,ha,qa⟩ := h1.real
  obtain ⟨b,hb,qb⟩ := h2.real
  have ha1 : run (a+1) w = some y := by rw [run_add,ha]; simp [run,hy]
  have ab : run (a+1+b) w = some [Seven.Letter.b] := by rw [run_add,ha1];exact hb
  have stop (j : Nat) : run (a+1+b+(j+1)) w = none := by rw [run_add,ab]; rfl
  refine ⟨a,a+1+b,by omega,⟨x,ha,hv⟩,ab,stop 0,?_⟩
  intro j u hu ne
  by_cases h : j<a
  · obtain ⟨v,hv,hq⟩ := qa j h
    rw [Option.some.inj (hu.symm.trans hv)]; exact hq
  rcases Nat.lt_trichotomy j (a+1+b) with hj|hj|hj
  · have ht : run (j-(a+1)) y = some u := by
      rw [show j=a+1+(j-(a+1)) by omega,run_add,ha1] at hu
      exact hu
    obtain ⟨v,hn,hq⟩ := qb (j-(a+1)) (by omega)
    rw [Option.some.inj (ht.symm.trans hn)];exact hq
  · subst j;rw [Option.some.inj (hu.symm.trans ab)];rfl
  · rw [show j=a+1+b+(j-(a+1+b)-1+1) by omega,stop] at hu
    contradiction

def SafeFor (n : Nat) (w : Word) := ∀ j, j ≤ n → ∃ v, run j w = some v ∧ quietWord v

theorem Walk.extend {w w'} (h : Walk quietWord w w') {n} (hs : SafeFor n w') : SafeFor n w := by
  induction h with
  | refl => exact hs
  | @push x y z hx hxy _ ih =>
    intro j hj
    cases j with
    | zero => exact ⟨x,rfl,hx⟩
    | succ j => simpa [run,hxy] using ih hs j (by omega)

theorem Move.extend {w w'} (h : Move quietWord w w') (hw : quietWord w)
    {n} (hs : SafeFor n w') : SafeFor (n+1) w := by
  obtain ⟨x,hx,hp⟩ := h
  intro j hj
  cases j with
  | zero => exact ⟨w,rfl,hw⟩
  | succ j => simpa [run,hx] using hp.extend hs j (by omega)

theorem incompatible {w v} (d : Diverges w) (r : Returns w v) : False := by
  obtain ⟨a,_,_,⟨x,hx,hh⟩,_⟩ := r
  obtain ⟨z,hz,hs⟩ := d a
  rw [show x = z from Option.some.inj (hx.symm.trans hz),hs] at hh; contradiction

theorem Returns.unique {w v v'} (r : Returns w v) (r' : Returns w v') : v = v' := by
  obtain ⟨a,_,_,⟨x,hx,hh⟩,_⟩ := r
  obtain ⟨b,_,_,⟨y,hy,hv⟩,_,_,h⟩ := r'
  have eq : a=b := by
    apply Classical.byContradiction; intro ne
    rw [h a x hx ne] at hh;contradiction
  subst b
  rw [Option.some.inj (hx.symm.trans hy)] at hh
  exact Option.some.inj (hh.symm.trans hv)
theorem Returns.first {w : Word} {y : Nat} (h : Returns w y) : FirstReport w y := by
  obtain ⟨a,b,lt,⟨u,hu,du⟩,last,stop,ok⟩ := h
  have off (j) (ne : j ≠ a) : observe w j=none := by
    unfold observe
    cases e : run j w with
    | none => rfl
    | some v => exact ok j v e ne
  have yes : observe w a=some y := by simp [observe,hu,du]
  refine ⟨a,b,lt,yes,off,?_,last,stop⟩
  intro j z hj
  by_cases e : j=a
  · subst j;exact Option.some.inj (hj.symm.trans yes)
  · rw [off _ e] at hj;contradiction

end Tag7
