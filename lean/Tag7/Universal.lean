module

public import Tag7.Compile

@[expose] public section

/- The last reduction uses the same counter and WHILE interfaces as Tag8. -/
namespace Tag7
open Tag9 (Machine File Standard Outputs Halts)

theorem FirstReport.unique {w : Seven.Word} {u v} (a : FirstReport w u)
    (b : FirstReport w v) : u = v := by
  obtain ⟨t,_,_,hit,_⟩ := a
  obtain ⟨_,_,_,_,_,only,_⟩ := b
  exact only t u hit

theorem FirstReport.finite {w : Seven.Word} {v} (a : FirstReport w v) (d : Diverges w) : False := by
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

end Tag7
