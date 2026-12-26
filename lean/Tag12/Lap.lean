import Tag12.Read
import Tag12.Seed
namespace Tag12
open Idx
open SixSymbol (Enum Matches File Code Table periodMask zeroMask tableOf Executes)
variable {α : Type} [DecidableEq α]

def layout (ls : Enum α) (o : α) : List (Idx α) :=
  mark :: reg o :: aux :: (ls.items.filter (fun a => decide (a ≠ o))).map reg

theorem placed (ls : Enum α) (o : α) : Order (layout ls o) := by
  refine ⟨?_,?_,by simp [layout],rfl⟩
  · have nd : ((ls.items.filter (fun a => decide (a ≠ o))).map reg).Nodup := by
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp _ (List.Pairwise.filter _ ls.unique)
      exact fun hn e => hn (Idx.reg.inj e)
    simp [layout]; simpa using nd
  · intro a ne
    cases a with
    | reg i => by_cases he : i=o <;> simp [layout,he,ls.complete]
    | _ => simp_all [layout]

def M (gs : Code α) (j : α) : Script α (power gs j) := tableOf (period gs j)
def time (gs : Code α) (j : α) (n : Nat) : Int := ↑(n * 2^power gs j : Nat)
def Here (ls : Enum α) (o : α) (gs : Code α) (j : α) (n : Nat) (x : File α) (w : Word) :=
  Ready (M gs j) (time gs j n) (zeroed x) (layout ls o) w
def initWord (ls : Enum α) (o : α) (gs : Code α) (j : α) (x : File α) (short : Bool) : Word :=
  let xs := seed short (M gs j) (zeroed x) (zeroMask _) (layout ls o)
  if short then pack xs else cut true (xs.flatMap prod)

def quietWord (w : Word) := decode w = none
def sound (v : Nat) (w : Word) := decode w = none ∨ decode w = some v

def Reports (w : Word) (v : Nat) :=
  ∃ atOutput, Walk (sound v) w atOutput ∧ decode atOutput = some v ∧
    Walk (sound v) atOutput [Sym.e]

theorem Reports.pre {w w' : Word} {v} (h : Reports w' v) (p : Walk quietWord w w') :
    Reports w v := by
  obtain ⟨r,a,b,c⟩ := h
  exact ⟨r,(p.map (fun _ q => Or.inl q)).trans a,b,c⟩

omit [DecidableEq α] in
theorem allows_quiet {r} (m : Script α r) (o : α) (js : List (Idx α)) :
    Allows m (mark :: reg o :: aux :: js) silent quietWord := by
  refine ⟨fun _ h => hidden_off h, ?_⟩
  intro tm x w u hw ok
  unfold quietWord
  rw [readout hw u]
  cases h : value _ _ with
  | none => rfl
  | some n => exact (ok mark rfl (value_some _ _ _ h).1).elim

omit [DecidableEq α] in
theorem allows_result {r} (m : Script α r) (o : α) (v : Nat) (js : List (Idx α)) :
    Allows m (mark :: reg o :: aux :: js) (result o v) (sound v) := by
  refine ⟨fun _ h => .inl (hidden_off h), ?_⟩
  intro tm x w u hw ok
  unfold sound
  rw [readout hw u]
  cases h : value _ _ with
  | none => exact .inl rfl
  | some n =>
    have he := (value_some _ _ _ h).2
    have bound := ok (reg o) rfl
    unfold exponent at he bound
    right; congr 1; omega

theorem next_lap {ls : Enum α} {o j : α} {gs : Code α} {x z : File α} {n : Nat} {w}
    (exec : Executes gs x z) (go : z j ≠ 0) (hw : Here ls o gs j n x w) :
    ∃ w', Here ls o gs j (n+1) z w' ∧ quietWord (cut true w) ∧
      Move quietWord (cut true w) (cut true w') := by
  have seq := ((compileG_ok exec).append (continue_ok z j go)).append (pads_ok z (extra gs j))
  have mt : Matches (M gs j) (time gs j n) (period gs j) :=
    SixSymbol.table_matches _ (period_size gs j) n
  have pr : Allows (M gs j) (layout ls o) silent quietWord := allows_quiet _ _ _
  obtain ⟨w', h', _, hp⟩ := run_sequence (placed ls o) pr seq mt hw
  have eq : time gs j n + ((period gs j).length : Int) = time gs j (n+1) := by
    rw [period_size]; unfold time; rw [Nat.succ_mul,Int.natCast_add]
  refine ⟨w',?_,pr.2 _ _ _ _ hw ?_,hp ?_⟩
  · unfold Here; rw [← eq]; exact h'
  · intro a ha; subst a; exact (by decide : 0 ≠ 4)
  · change period gs j ≠ []
    intro he
    have h := period_size gs j
    rw [he,List.length_nil] at h
    have := power_two gs j; omega

theorem last_command {r : Nat} {ls : Enum α} {o : α} {m : Script α r} {tm : Int}
    {x : File α} {w} {fs : Frames α}
    (mt : Matches m tm (line true false :: line false true :: fs))
    (h : Ready m tm (prep (vec x 1 0 0)) (layout ls o) w) :
    decode (cut true w) = some (x o) ∧ Walk (sound (x o)) (cut true w) [Sym.e] := by
  have hd : decode (cut true w) = some (x o) := (readout h true).trans (report _)
  obtain ⟨a,b,_⟩ := mt
  have up : ∀ i ∈ layout ls o, (true ^^ periodMask r (m i) tm) = false := by
    intro i hi
    have ne : i ≠ fin := fun he => (placed ls o).stop (he ▸ hi)
    rw [a]; simp [line,ne]
  have dn : (true ^^ periodMask r (m fin) tm) = true := by rw [a];rfl
  obtain ⟨out,ht,he,hodd⟩ := h.wipe true up dn rfl
  have odd := hodd false
  rw [b] at odd
  obtain ⟨n,hn⟩ := unary_odd out he odd
  -- Destruction has no final cut. The first two sweeps are hidden,
  -- and the third cannot report even after its last foreign letter is gone.
  have tr : Triple true true false w true false out := ht
  have p := first_two tr (h.front rfl) h.back
  have h12 : Walk (sound (x o)) (cut true w) (F true (F true w)) :=
    Walk.move p (fun _ hh => .inl (hidden_off hh)) (.inr hd)
  have clean : Sym.b ∉ w := by
    intro hb
    have hb' := List.any_eq_true.mpr (show Hidden w from ⟨Sym.b,hb,rfl⟩)
    exact Bool.false_ne_true (h.clean.symm.trans hb')
  have old := no_a_second w true true clean
  have new : Sym.a ∉ [] ++ F false (F true (F true w)) := by
    rw [tr.result,hn]; simp
  have h3 : Walk (fun v => Sym.a ∉ v) (F true (F true w)) (List.replicate (2*n+1) Sym.e) := by
    simpa only [tr.result,hn,List.nil_append,List.append_nil] using
      no_data _ [] tr.last old new
  exact ⟨hd,(h12.trans (h3.map (fun _ hh => .inl (no_a_off hh)))).trans
    (erase _ (fun j => .inl (empty_off j)) n)⟩

theorem final_lap {ls : Enum α} {o j : α} {gs : Code α} {x z : File α} {n : Nat} {w}
    (exec : Executes gs x z) (halt : z j = 0) (ne : j ≠ o) (hw : Here ls o gs j n x w) :
    Reports (cut true w) (z o) := by
  have mt : Matches (M gs j) (time gs j n)
      (compileG gs ++ (testCode j ++ (tail6 ++ pads (extra gs j)))) := by
    simpa only [period,body,List.append_assoc] using
      (show Matches (M gs j) (time gs j n) (period gs j) from
        SixSymbol.table_matches _ (period_size gs j) n)
  obtain ⟨m1,mrest⟩ := (match_cat ..).mp mt
  obtain ⟨m2,m3⟩ := (match_cat ..).mp mrest
  have ho := placed ls o
  obtain ⟨w1,h1,p1,_⟩ := run_sequence ho (allows_quiet _ _ _) (compileG_ok exec) m1 hw
  obtain ⟨w2,h2,p2,_⟩ := run_sequence ho (allows_result _ _ _ _) (return_ok z j o ne halt) m2 h1
  have h3 := last_command (fs:= [line false true,line false false,line true false,line false false] ++
    pads (extra gs j)) (ls:=ls) (o:=o) m3 h2
  exact Reports.pre ⟨_,p2,h3.1,h3.2⟩ p1

end Tag12
