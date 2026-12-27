module
public import Tag7.Separation

@[expose] public section
namespace Tag7.Grid
open Slot

abbrev Chart := Int → Bits

def sum3 (p : Chart) (t : Int) (j : Nat) : Bits := fun i =>
  !(p (t-U j) i ^^ p (t-2*U j) i ^^ p (t-3*U j) i)

def wanted (g : Gate) (j : Nat) (v : Int) : Bits :=
  if v=0 then g.request j false else
    if v=4*U g.row then g.request j true else g.echo j true

instance (r t) : Decidable (Position r t) := by unfold Position;infer_instance

/-- One nonzero coefficient suffices for each main-row equation. -/
def mains (N : Nat) (g : Gate) : Chart := fun z i =>
  (List.range N).any fun j => decide (0<j ∧ Position g.row (z+U j)) &&
    !wanted g j (z+U j) i

theorem main_spec (N g z i) :
    mains N g z i = true ↔
      ∃ j, j<N ∧ (0<j ∧ Position g.row (z+U j)) ∧ wanted g j (z+U j) i=false := by
  simp [mains,List.any_eq_true]

theorem main_value {N j : Nat} {g : Gate} (hj : 0<j) (use : j<N) (h : Position g.row t) :
    mains N g (t-U j) = fun i => !wanted g j t i := by
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [main_spec,Bool.not_eq_true']
  constructor
  · rintro ⟨l,_,⟨hl,hp⟩,hv⟩
    have a : At g.row j t (t-U j) := ⟨hj,h,Or.inl rfl⟩
    have b : At g.row l (t-U j+U l) (t-U j) := ⟨hl,hp,.inl (by omega)⟩
    obtain ⟨rfl,_⟩ := same a b
    simpa using hv
  · intro ok
    exact ⟨j,use,⟨hj,by simpa⟩,by simpa⟩

theorem main_blank {N j : Nat} {g : Gate} (hj : 0<j)
    (h : Position g.row t) (hh : z=t-2*U j ∨ z=t-3*U j) :
    mains N g z = fun _ => false := by
  funext i
  apply Bool.eq_false_iff.mpr
  rw [ne_eq,main_spec]
  rintro ⟨l,_,⟨hl,hp⟩,_⟩
  have a : At g.row j t z := ⟨hj,h,Or.inr hh⟩
  have b : At g.row l (z+U l) z := ⟨hl,hp,.inl (by omega)⟩
  obtain ⟨rfl,he⟩ := same a b
  have := pos j; omega

theorem main_empty (N : Nat) (g : Gate) :
    mains N g (U g.row) = fun _ => false := by
  funext i
  apply Bool.eq_false_iff.mpr
  rw [ne_eq,main_spec]
  rintro ⟨l,_,⟨hl,hp⟩,_⟩
  exact unclaimed hl hp (by omega)

def complement (f : Bits) : Bits := fun i => !f i
def constant (b : Bool) : Bits := fun _ => b

abbrev MainZone (r : Nat) (z : Int) :=
  z≤-4 ∨ (0<r ∧ (z=U r ∨ 2*U r≤z) ∧ z≤4*U r-8)

def nearby (g : Gate) (z : Int) : Bits :=
  let d := U g.row
  if z=0 then g.centre false
  else if z=4*d then g.centre true
  else if z=4*d-1 then complement (g.request 0 true)
  else if g.row=0 then
    if z= -1 then complement (g.request 0 false) else constant false
  else if z= -1 then g.centre false
  else if z= -3 then fun i => !(g.request 0 false i ^^ g.centre false i)
  else if z=1 ∨ z=d+1 then constant true
  else if z=2 then fun i => g.echo 0 false i ^^ g.centre false i
  else if z=d+2 then g.echo 0 true
  else constant false

def build (N : Nat) (g : Gate) : Chart := fun z =>
  if MainZone g.row z then mains N g z else nearby g z

theorem request_main {N j : Nat} {g : Gate} (hj : 0<j) (used : j<N)
    (h : Position g.row t) : sum3 (build N g) t j = wanted g j t := by
  have a : MainZone g.row (t-U j) := other_side (t:=t) (j:=j) ⟨hj,h,.inl rfl⟩
  have b : MainZone g.row (t-2*U j) := other_side (t:=t) (j:=j) ⟨hj,h,.inr (.inl rfl)⟩
  have c : MainZone g.row (t-3*U j) := other_side (t:=t) (j:=j) ⟨hj,h,.inr (.inr rfl)⟩
  funext i
  simp only [sum3,build,ite_eq_left a,ite_eq_left b,ite_eq_left c,main_value hj used h,
    main_blank hj h (z:=t-2*U j) (.inl rfl),main_blank hj h (z:=t-3*U j) (.inr rfl)]
  simp

end Tag7.Grid
