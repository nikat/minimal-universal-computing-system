module

public import Tag9.Primitive
public import Tag9.ExecuteWhile
public import Tag9.Universal

@[expose] public section

namespace Tag9

variable {R I : Type}

def Piece.connect (w : R → Wire I) : Piece R → Piece I
  | .literal word => .literal word
  | .counter i base => (w i).piece base

def Template.connect (t : Template R) (w : R → Wire I) : Template I :=
  ⟨t.skip,t.pieces.map (Piece.connect w)⟩

theorem Template.render_connect (t : Template R) (w : R → Wire I) (x : File I) :
    (t.connect w).render x = t.render (fun i => (w i).load x) := by
  have sub : (t.pieces.map (Piece.connect w)).flatMap (fill x) =
      t.pieces.flatMap (fill (fun i => (w i).load x)) := by
    induction t.pieces with
    | nil => rfl
    | cons a as ih =>
      rw [List.map_cons,List.flatMap_cons,List.flatMap_cons,ih]
      cases a with
      | literal => rfl
      | counter => rw [Piece.connect,Wire.fill_piece]; rfl
  exact congrArg (cut t.skip) sub

namespace While

variable {n : Nat}

/-- Wire the first n registers to the inputs and tie all other registers to zero. -/
def port (n i : Nat) : Wire (Fin n) :=
  if h : i < n then .input ⟨i,h⟩ else .fixed 0

def load (x : File (Fin n)) : Store := fun i => (port n i).load x

theorem fetch_load (x : File (Fin n)) : fetch Fin.val (load x) = x := by
  funext i
  simp [fetch,load,port,i.isLt,Wire.load]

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
  obtain ⟨c,sp⟩ := While.realizable h Fin.val n (fun i => i.isLt)
  exact ⟨While.template n c,While.evaluate sp⟩

end Tag9
