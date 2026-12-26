import Tag12.Execution
import ReversibleCounter

namespace Tag12
open SixSymbol (Machine Reversible File Config Edge Code Executes Reg clean registerEnum one_period program)
open ReversibleCounter (Standard rev liftInput rev_reversible rev_live rev_of_halt halt_of_rev
  path_invariant track_step assoc Slot)

variable {Q R E : Type} [DecidableEq Q] [DecidableEq R] [DecidableEq E]
variable (m : Machine Q R E) (input : File R) (o : R)
set_option linter.unusedSectionVars false

def Halted (n : Nat) := (m.path input n).pc = m.halt
def Halts := ∃ n, Halted m input n
def Outputs (v : Nat) := ∃ n, Halted m input n ∧ (m.path input n).data o = v

theorem stopped (term : ∀ i, (m.instruction i).src ≠ m.halt)
    (n : Nat) (h : Halted m input n) : m.path input (n+1) = m.path input n := by
  change (m.next (m.path input n)).getD _ = _
  cases he : m.next (m.path input n) with
  | none => rfl
  | some c =>
    obtain ⟨i,hi,_⟩ := Machine.next_edge he
    exact (term i (hi.1.symm.trans h)).elim

theorem stays (term : ∀ i, (m.instruction i).src ≠ m.halt)
    {n : Nat} (h : Halted m input n) {j : Nat} (le : n ≤ j) : m.path input j = m.path input n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc,stopped m input term (n+k) (by unfold Halted; rw [ih]; exact h),ih]

theorem outputs_unique (term : ∀ i, (m.instruction i).src ≠ m.halt)
    {v v' : Nat} (h : Outputs m input o v) (h' : Outputs m input o v') : v = v' := by
  obtain ⟨n,hn,rfl⟩ := h
  obtain ⟨k,hk,rfl⟩ := h'
  rcases Nat.le_total n k with le|le
  · rw [stays m input term hn le]
  · rw [stays m input term hk le]

def sourceOrder := registerEnum m.states m.regs m.edges
def dataAt (n : Nat) : File (Reg Q R E) := clean (m.path input n)
def sourceCode : Code (Reg Q R E) :=
  if m.entry = m.halt then [] else (program m.edges m.instruction).map some

def revWord (short : Bool := false) : Word :=
  initWord (sourceOrder m) (.data o) (sourceCode m) (.pc m.halt) (dataAt m input 0) short

def Checkpoint (n : Nat) (w : Word) :=
  Here (sourceOrder m) (.data o) (sourceCode m) (.pc m.halt) n (dataAt m input n) w

theorem begin_run (short : Bool) :
    ∃ w, Checkpoint m input o 0 w ∧ Walk quietWord (revWord m input o short) (cut true w) := by
  let ls := layout (sourceOrder m) (.data o)
  let script := M (sourceCode m) (.pc m.halt)
  let x := zeroed (dataAt m input 0)
  let xs := seed short script x (SixSymbol.zeroMask _) ls
  refine ⟨xs.flatMap prod,?_,?_⟩
  · unfold Checkpoint Here time
    simp only [Nat.zero_mul,Int.natCast_zero]
    exact seed_fits ..
  · change Walk quietWord (if short then pack xs else cut true (xs.flatMap prod)) _
    split
    · have head : ∃ v, xs = Sym.G::v := seed_head short script x _ ls rfl
      have last : ∃ v, xs = v ++ [Sym.t] := seed_last short script x _ ls
      exact (boot head last).map (fun _ hh => hidden_off hh)
    · exact .refl _

theorem one_step (revh : Reversible m) (live : m.live input) (n : Nat)
    (hn : n = 0 ∨ ¬Halted m input n) :
    Executes (sourceCode m) (dataAt m input n) (dataAt m input (n+1)) := by
  unfold sourceCode dataAt
  split
  · next hi =>
    have h0 : Halted m input 0 := hi
    rw [stays m input revh.terminal h0 (Nat.zero_le n),
        stays m input revh.terminal h0 (Nat.zero_le (n+1))]
    exact .nil _
  · next hi =>
    have nh : ¬Halted m input n := hn.elim (fun e => by subst n; exact hi) id
    obtain ⟨i,he⟩ := live n nh
    rw [ReversibleCounter.path_succ revh.deterministic he]
    exact one_period m.edges m.instruction _ i he
      (fun j hj => revh.deterministic _ j i hj he)
      (fun j hj => revh.backward _ j i hj (SixSymbol.edge_reverse _ _ he).1)

theorem go (revh : Reversible m) (live : m.live input) (n : Nat)
    (hn : n = 0 ∨ ¬Halted m input n) (hn' : ¬Halted m input (n+1))
    {w} (hw : Checkpoint m input o n w) :
    ∃ w', Checkpoint m input o (n+1) w' ∧ quietWord (cut true w) ∧
      Move quietWord (cut true w) (cut true w') := by
  apply next_lap (one_step m input revh live n hn) _ hw
  unfold Halted at hn'
  simp [dataAt,clean,SixSymbol.pack,Ne.symm hn']

theorem reversible_diverges (revh : Reversible m) (live : m.live input) (nh : ¬Halts m input) (short : Bool := false) :
    Diverges (revWord m input o short) := by
  have non (n : Nat) : ¬Halted m input n := fun h => nh ⟨_,h⟩
  have safe (t : Nat) : ∀ n w, Checkpoint m input o n w → SafeFor t (cut true w) := by
    induction t with
    | zero =>
      intro n w hw
      obtain ⟨_,_,hq,_⟩ := go m input o revh live n (.inr (non _)) (non _) hw
      intro j hj; have : j=0 := by omega
      subst j; exact ⟨_,rfl,hq⟩
    | succ t ih =>
      intro n w hw
      obtain ⟨_,h1,hq,hp⟩ := go m input o revh live n (.inr (non _)) (non _) hw
      exact hp.extend hq (ih _ _ h1)
  obtain ⟨w,hw,he⟩ := begin_run m input o short
  exact fun n => he.extend (safe n 0 w hw) n (Nat.le_refl _)

theorem reversible_returns (revh : Reversible m) (live : m.live input) (h : Halts m input) (short : Bool := false) :
    ∃ v, Outputs m input o v ∧ Returns (revWord m input o short) v := by
  have claim (n : Nat) :
      (∃ k, Halted m input k ∧ Reports (revWord m input o short) ((m.path input k).data o)) ∨
      (∃ w, Checkpoint m input o n w ∧ Walk quietWord (revWord m input o short) (cut true w) ∧
        (n = 0 ∨ ¬Halted m input n)) := by
    induction n with
    | zero =>
      obtain ⟨w,hw,he⟩ := begin_run m input o short
      exact .inr ⟨w,hw,he,.inl rfl⟩
    | succ n ih =>
      rcases ih with done | ⟨w,hw,hp,hn⟩
      · exact .inl done
      by_cases hz : Halted m input (n+1)
      · have hf : dataAt m input (n+1) (.pc m.halt) = 0 := by
          unfold Halted at hz
          simp [dataAt,clean,SixSymbol.pack,hz]
        have hf' := final_lap (one_step m input revh live n hn) hf (by simp) hw
        exact .inl ⟨_,hz,hf'.pre hp⟩
      · obtain ⟨w',hw',hq,h1⟩ := go m input o revh live n hn hz hw
        obtain ⟨_,hs,hr⟩ := h1
        exact .inr ⟨w',hw',hp.trans (.push hq hs hr),.inr hz⟩
  obtain ⟨n,hn⟩ := h
  rcases claim (n+1) with ⟨k,hk,hr⟩ | ⟨_,_,_,hbad⟩
  · exact ⟨_,⟨k,hk,rfl⟩,hr.real⟩
  · have hh : Halted m input (n+1) := by
      unfold Halted; rw [stopped m input revh.terminal n hn]; exact hn
    exact (hbad.resolve_left (Nat.succ_ne_zero _) hh).elim

/-- Both inputs use the same step and decoder. Set short to true to
trim the clocks and unpack a list of preimages in one silent sweep. -/
def encode (std : Standard m) (short : Bool := false) : Word :=
  revWord (rev m std.fresh) (liftInput input) (.orig o) short

theorem transfer (std : Standard m) {v : Nat}
    (out : Outputs (rev m std.fresh) (liftInput input) (.orig o) v) : Outputs m input o v := by
  obtain ⟨s,hs,hv⟩ := out
  have inv := path_invariant (rev m std.fresh) (liftInput input)
    (fun c => ∃ n, assoc m c = m.path input n) ⟨0,rfl⟩
    (fun c i hc h => track_step std input c i hc h)
  obtain ⟨n,hn⟩ := inv s
  unfold Halted at hs
  generalize (rev m std.fresh).path (liftInput input) s = c at hs hv hn
  obtain ⟨pc,f⟩ := c
  simp only [ReversibleCounter.rev_halt] at hs
  subst pc
  refine ⟨n,?_,?_⟩
  · unfold Halted; rw [← hn]; rfl
  · rw [← hn]; exact hv

theorem computed (std : Standard m) (h : Halts m input) (short : Bool := false) :
    ∃ v, Outputs m input o v ∧ Returns (encode m input o std short) v := by
  obtain ⟨v,hv,hr⟩ := reversible_returns _ _ (.orig o) (rev_reversible std) (rev_live std input)
    (rev_of_halt std input h) short
  exact ⟨v,transfer m input o std hv,hr⟩

theorem infinite (std : Standard m) (nh : ¬Halts m input) (short : Bool := false) :
    Diverges (encode m input o std short) :=
  reversible_diverges _ _ _ (rev_reversible std) (rev_live std input)
    (fun h => nh (halt_of_rev std input h)) short

theorem universal (std : Standard m) (short : Bool := false) :
    (∀ v, Returns (encode m input o std short) v ↔ Outputs m input o v) ∧
    (Diverges (encode m input o std short) ↔ ¬Halts m input) := by
  constructor
  · intro v
    constructor
    · intro hv
      by_cases h : Halts m input
      · obtain ⟨v',h',r⟩ := computed m input o std h short
        exact hv.unique r ▸ h'
      · exact (incompatible (infinite m input o std h short) hv).elim
    · intro hv
      obtain ⟨v',h',r⟩ := computed m input o std ⟨hv.choose,hv.choose_spec.1⟩ short
      rw [outputs_unique m input o std.terminal hv h']; exact r
  · constructor
    · intro hd h
      obtain ⟨_,_,r⟩ := computed m input o std h short
      exact incompatible hd r
    · exact fun h => infinite m input o std h short
end Tag12
