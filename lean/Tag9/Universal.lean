module

public import Tag9.Compile

@[expose] public section

namespace Tag9

theorem FirstReport.unique {w : Nine.Word} {u v} (a : FirstReport w u)
    (b : FirstReport w v) : u = v := by
  obtain ⟨t,_,_,hit,_⟩ := a
  obtain ⟨_,_,_,_,_,only,_⟩ := b
  exact only t u hit

theorem FirstReport.finite {w : Nine.Word} {v} (a : FirstReport w v) (d : Diverges w) : False := by
  obtain ⟨_,t,_,_,_,_,_,stop⟩ := a
  obtain ⟨_,here,_⟩ := d (t+1)
  rw [stop] at here
  contradiction

variable {Q R E : Type} [DecidableEq Q] [DecidableEq R] [DecidableEq E]
    (m : Machine Q R E) (std : Standard m) (o : R)

/-- Both directions of the reduction, including every literal time in the queue. -/
theorem universal (std : Standard m) (x : File R) :
    (∀ v, FirstReport (encode m o x) v ↔ Outputs m x o v) ∧
    (Diverges (encode m o x) ↔ ¬Halts m x) := by
  constructor
  · intro v
    refine ⟨fun h => ?_,fun out => (computed m o std out).first⟩
    by_cases done : Halts m x
    · obtain ⟨y,run⟩ := done
      have out : Outputs m x o (y o) := ⟨y,run,rfl⟩
      exact ⟨y,run,((computed m o std out).first).unique h⟩
    · exact (h.finite (infinite m o std done)).elim
  · refine ⟨fun d done => ?_,infinite m o std⟩
    obtain ⟨y,run⟩ := done
    exact (computed m o std (show Outputs m x o (y o) from ⟨y,run,rfl⟩)).first.finite d

/-- A single input format suffices for all initial register values. -/
theorem reduction (std : Standard m) :
    ∃ u : Template R, ∀ x : File R,
      (∀ v, FirstReport (u.render x) v ↔ Outputs m x o v) ∧
      (Diverges (u.render x) ↔ ¬Halts m x) :=
  ⟨compile m o,universal m o std⟩

/-- Two specified registers hold the program number and its argument. -/
def loadPair (p i : R) (code arg : Nat) : File R :=
  fun r => if r=p then code else if r=i then arg else 0

/-- Transfer any graph realized by a fixed two-input counter machine.
The source hypothesis mentions neither a tag word nor a tag computation. -/
theorem evaluation (std : Standard m) (p i : R) (graph : Nat → Nat → Nat → Prop)
    (realizes : ∀ code arg v, graph code arg v ↔ Outputs m (loadPair p i code arg) o v) :
    ∃ u : Template R, ∀ code arg,
      (∀ v, FirstReport (u.render (loadPair p i code arg)) v ↔ graph code arg v) ∧
      (Diverges (u.render (loadPair p i code arg)) ↔ ¬∃ v, graph code arg v) := by
  refine ⟨compile m o,fun code arg => ?_⟩
  have pair := universal m o std (loadPair p i code arg)
  refine ⟨fun v => (pair.1 v).trans (realizes code arg v).symm,pair.2.trans ?_⟩
  apply not_congr
  constructor
  · rintro ⟨y,h⟩
    exact ⟨y o,(realizes code arg _).mpr ⟨y,h,rfl⟩⟩
  · rintro ⟨v,h⟩
    obtain ⟨y,run,_⟩ := (realizes _ _ _).mp h
    exact ⟨y,run⟩

end Tag9
