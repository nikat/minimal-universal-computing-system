module

public import Tag10.Seed

@[expose] public section

namespace Tag10
open Ten
open Plan (normal)
set_option linter.unusedSectionVars false

variable {α : Type} [DecidableEq α]

def order (ls : Enum α) (o : α) : Enum (Option α) where
  items := none :: some o :: (ls.items.filter (fun j => decide (j≠o))).map some
  unique := by
    have nd : ((ls.items.filter (fun j => decide (j≠o))).map some).Nodup := by
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp _ (List.Pairwise.filter _ ls.unique)
      exact fun hn e => hn (Option.some.inj e)
    simp; simpa using nd
  complete := by
    intro a
    cases a with
    | none => simp
    | some i => by_cases h : i=o <;> simp [h,ls.complete]

def withMark (x : File α) (v : Nat) : File (Option α)
 | none => v
 | some i => x i

def liftGate (g : Gate α) : Gate (Option α) :=
  ⟨some g.test,fun i => i.elim .stay g.changes⟩

def finish (q : α) : Gate (Option α) :=
  ⟨some q,fun i => i.elim .down (fun _ => .stay)⟩

def power (gs : Code α) := if gs.length=0 then 0 else gs.length.log2+1
def extend (gs : Code α) := gs ++ List.replicate (2^(power gs)-1-gs.length) none
def table (gs : Code α) (q : α) := (extend gs).map (Option.map liftGate) ++ [some (finish q)]

def plan (ls : Enum α) (o : α) (gs : Code α) (q : α) : Plan (Option α) where
  keys := order ls o
  mark := none
  out := some o
  rest := (ls.items.filter (fun j => decide (j≠o))).map some
  order := rfl
  gates := table gs q
  logR := power gs
  size := by
    have h : gs.length < 2^power gs := by
      unfold power; split
      · next h => simp [h]
      · exact Nat.lt_log2_self
    simp [table,extend]; omega

theorem extra {gs : Code α} {x z : File α} (h : Executes gs x z) : Executes (extend gs) x z := by
  unfold extend
  generalize 2^power gs - 1 - gs.length = n
  induction h with
  | nil x =>
    simp only [List.nil_append]
    induction n with
    | zero => exact .nil _
    | succ n ih => rw [List.replicate_succ];exact .idle ih
  | idle _ ih => exact .idle ih
  | gate v _ ih => exact .gate v ih

theorem update (g : Gate α) (x : File α) :
    (liftGate g).update (withMark x 1) = withMark (g.update x) 1 := by
  funext i; cases i <;> by_cases h : x g.test = 0 <;> simp [Gate.update,liftGate,withMark,Option.elim,applyChange,h] <;> rfl

theorem allowed {g : Gate α} {x} (h : g.valid x) :
    (liftGate g).valid (withMark x 1) := by
  intro i
  cases i with
  | none => simp [withMark]
  | some j => exact h j

theorem stop_update (q : α) (x : File α) :
    (finish q).update (withMark x 1) = withMark x (if x q=0 then 0 else 1) := by
  funext i
  cases i <;> by_cases h : x q = 0 <;> simp [Gate.update,finish,withMark,Option.elim,applyChange,h]

theorem stop_allowed (q : α) (x : File α) : (finish q).valid (withMark x 1) := by
  intro i; cases i <;> simp [withMark,finish,Option.elim]

theorem drop_head {β : Type} {l : List β} {b a r} (h : l.drop b = a::r) :
    b < l.length ∧ l[b]? = some a ∧ l.drop (b+1) = r := by
  have len := congrArg List.length h
  simp only [List.length_drop,List.length_cons] at len
  refine ⟨by omega,?_,?_⟩
  · have h1 := congrArg (fun z => z[0]?) h
    simpa using h1
  · rw [← List.drop_drop,h];rfl

theorem program {gs : Code α} {x z : File α} (exec : Executes gs x z)
    (P : Plan (Option α)) (mark : P.mark = none) (q : α)
    (b : Nat) (rem : P.gates.drop b = gs.map (Option.map liftGate) ++ [some (finish q)]) :
    P.Runs (P.time b) (P.time P.rounds) (normal (withMark x 1))
      (normal (withMark z (if z q=0 then 0 else 1))) := by
  have len : P.gates.length = P.rounds := P.size
  have pos (x : File α) : 0 < withMark x 1 P.mark := by rw [mark];exact Nat.zero_lt_succ _
  induction exec generalizing b with
  | nil x =>
    simp only [List.map_nil,List.nil_append] at rem
    obtain ⟨hb,act,_⟩ := drop_head rem
    have h := congrArg List.length rem
    simp only [List.length_drop,List.length_cons,List.length_nil] at h
    have he := P.execute_round _ (pos x) (show b < P.rounds by omega) _ act (stop_allowed q x)
    rw [show b+1=P.rounds by omega,stop_update] at he
    exact he
  | idle _ ih =>
    simp only [List.map_cons,Option.map_none,List.cons_append] at rem
    obtain ⟨hb,act,rest⟩ := drop_head rem
    exact (P.skip_round _ (pos _) (by rw [← len];exact hb) act).thenRun (ih _ rest)
  | @gate g x gs z hv _ ih =>
    simp only [List.map_cons,Option.map_some,List.cons_append] at rem
    obtain ⟨hb,act,rest⟩ := drop_head rem
    have he := P.execute_round _ (pos _) (show b < P.rounds by omega) _ act (allowed hv)
    rw [update] at he
    exact he.thenRun (ih _ rest)

def initWord (ls : Enum α) (o : α) (gs : Code α) (q : α) (x : File α) :=
  (plan ls o gs q).seed (withMark x 1)
def Here (ls : Enum α) (o : α) (gs : Code α) (q : α) (x : File α) (w : Word) :=
  (plan ls o gs q).Here 0 false (normal (withMark x 1)) w

theorem start_run (ls : Enum α) (o : α) (gs : Code α) (q : α) (x : File α) :
    Here ls o gs q x (initWord ls o gs q x) := Plan.begin_run ..

variable {ls : Enum α} {o q : α} {gs : Code α} {x z : File α} {w : Word}

theorem lap (ex : Executes gs x z) (h : Here ls o gs q x w) :
    ∃ v, (plan ls o gs q).Here 0 false (normal (withMark z (if z q=0 then 0 else 1))) v ∧ Goes w v := by
  let P := plan ls o gs q
  have h1 := program (extra ex) P rfl q 0 rfl
  rw [show P.time 0 = 0 by simp [Plan.time]] at h1
  obtain ⟨v,hv,g⟩ := h1 _ h
  exact ⟨_,P.wrap hv,g⟩

theorem next_lap (ex : Executes gs x z) (nz : z q ≠ 0) (h : Here ls o gs q x w) :
    ∃ v, Here ls o gs q z v ∧ Goes w v := by
  have he := lap ex h
  rwa [ite_eq_right nz] at he

theorem final_lap (ex : Executes gs x z) (hz : z q=0) (h : Here ls o gs q x w) :
    Reports w (z o) := by
  obtain ⟨v,hv,g⟩ := lap ex h
  rw [ite_eq_left hz] at hv
  let P := plan ls o gs q
  have off (a : Gate (Option α)) (ha : P.action 1=some a) : a.test ≠ P.mark := by
    have hm : some a ∈ P.gates := by
      unfold Plan.action at ha
      cases h1 : P.gates[P.row 1]? with
      | none => rw [h1] at ha;contradiction
      | some v =>
        rw [h1] at ha
        change v=some a at ha
        subst v;exact List.mem_of_getElem? h1
    change some a ∈ table gs q at hm
    simp only [table,List.mem_append,List.mem_map,List.mem_singleton] at hm
    rcases hm with ⟨b,_,hb⟩|hb
    · cases b with
      | none => contradiction
      | some t => cases Option.some.inj hb; simp [P,plan,liftGate]
    · cases Option.some.inj hb; simp [P,plan,finish]
  exact (P.end_run hv rfl off).pre g.walk
end Tag10
