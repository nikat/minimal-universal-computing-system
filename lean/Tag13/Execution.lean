import Tag13.Lap
namespace Tag13

-- No stuttering at a halt. Any later observation has no configuration.
def run : Nat → Word → Option Word
 | 0,w => some w
 | n+1,w => (step w).bind (run n)

def Diverges (w : Word) := ∀ n, ∃ v, run n w = some v ∧ decode v = none

def Returns (w : Word) (v : Nat) :=
  ∃ a b, a < b ∧ (∃ u, run a w = some u ∧ decode u = some v) ∧
    run b w = some [Sym.e] ∧ run (b+1) w = none ∧
    ∀ n u, run n w = some u → sound v u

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
  obtain ⟨x,h1,hv,h2⟩ := p
  obtain ⟨a,ha,_⟩ := h1.real
  obtain ⟨b,hb,_⟩ := h2.real
  obtain ⟨n,hn,hq⟩ := (h1.trans h2).real
  have ab : run (a+b) w = some [Sym.e] := by rw [run_add,ha]; exact hb
  have bn : b ≠ 0 := by
    intro h; subst b
    have he : x = [Sym.e] := Option.some.inj hb
    subst x; contradiction
  have stop (j : Nat) (t : Nat) (ht : run t w = some [Sym.e]) : run (t+(j+1)) w = none := by
    rw [run_add,ht];rfl
  refine ⟨a,a+b,by omega,⟨x,ha,hv⟩,ab,stop 0 _ ab,?_⟩
  intro j u hu
  rcases Nat.lt_trichotomy j n with hj | hj | hj
  · obtain ⟨u',hu',hgood⟩ := hq j hj
    rwa [show u = u' from Option.some.inj (hu.symm.trans hu')]
  · subst j
    rw [show u = [Sym.e] from Option.some.inj (hu.symm.trans hn)]
    exact .inl rfl
  · rw [show j = n+(j-n-1+1) by omega,stop _ _ hn] at hu; contradiction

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
  obtain ⟨_,_,_,_,_,_,h⟩ := r'
  rcases h a x hx with he | he
  · rw [he] at hh; contradiction
  · exact Option.some.inj (hh.symm.trans he)

end Tag13
