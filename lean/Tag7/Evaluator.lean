module

public import Tag7.Universal
public import Tag9.Evaluator

@[expose] public section

/- The last reduction uses the same counter and WHILE interfaces as Tag8. -/
namespace Tag7
open Tag9 (File PartialRecursive Graph Outputs)

namespace While
open Tag9.While (Cmd Spec Controller load fetch fetch_load port)

variable {n : Nat}

def template (n : Nat) (c : Cmd) : Template (Fin n) :=
  let p := Controller.mk c n
  (compile p.machine p.output).connect (fun i => port n i.val)

theorem evaluate {g : Graph n} {c : Cmd} (sp : Spec g Fin.val n c) (x : File (Fin n)) :
    (∀ v, FirstReport ((template n c).render x) v ↔ g x v) ∧
    (Diverges ((template n c).render x) ↔ ¬∃ v, g x v) := by
  let p := Controller.mk c n
  have graph (v) : Outputs p.machine (p.read (load x)) p.output v ↔ g x v := by
    rw [p.correct]
    constructor
    · rintro ⟨y,run,rfl⟩
      have h := (sp.sound run).1
      rwa [fetch_load] at h
    · intro h
      have hv : g (fetch Fin.val (load x)) v := by rwa [fetch_load]
      exact sp.complete hv
  have res := universal p.machine p.output p.standard (p.read (load x))
  have init : (template n c).render x = encode p.machine p.output (p.read (load x)) :=
    Template.render_connect _ _ _
  rw [init]
  refine ⟨fun v => (res.1 v).trans (graph v),res.2.trans (not_congr ?_)⟩
  constructor
  · rintro ⟨y,h⟩
    exact ⟨y p.output,(graph _).mp ⟨y,h,rfl⟩⟩
  · rintro ⟨v,h⟩
    obtain ⟨y,run,_⟩ := (graph v).mpr h
    exact ⟨y,run⟩

end While

/-- Every partial recursive function of any finite arity has a single
finite input template for this fixed table and decoder. -/
theorem partial_recursive {n : Nat} {g : Graph n} (h : PartialRecursive g) :
    ∃ t : Template (Fin n), ∀ x : File (Fin n),
      (∀ v, FirstReport (t.render x) v ↔ g x v) ∧
      (Diverges (t.render x) ↔ ¬∃ v, g x v) := by
  obtain ⟨c,sp⟩ := Tag9.While.realizable h Fin.val n (fun i => i.isLt)
  exact ⟨While.template n c,While.evaluate sp⟩

end Tag7
