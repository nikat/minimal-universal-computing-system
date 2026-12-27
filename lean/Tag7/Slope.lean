module
public import Tag7.Finale

@[expose] public section
namespace Tag7.Book
open Tag9 (Mask)
open Slot Grid Tape

def tilt (j : Nat) (f : Bool) (z : Int) : Int :=
  (if z≤0 then 0 else if z≤U j then 4 else if z≤2*U j then 2 else
    if z≤3*U j then 0 else -2) * gain f

theorem tilt_low (j : Nat) (b : Bool) (z : Int) : -4 ≤ tilt j b z := by
  unfold tilt
  cases b <;> simp [gain] <;> (repeat
    first | omega | split)

theorem tilt_inc (j : Nat) (b : Bool) (z : Int) :
    tilt j b (z+1) = tilt j b z +
       changeP b (decide (z=0)) + changeQ b (decide (z=U j ∨ z=2*U j ∨ z=3*U j)) := by
  have := pos j
  simp only [tilt,changeP,changeQ,decide_eq_true_eq]
  cases b <;> simp [gain] <;> grind

def Uniform (P : Book) (f : Int → Bool) (b : Bool) :=
  ∀ s, 0≤s → s<P.finish → f s=b

variable {P : Book} {g : Mask} {f : Int → Bool} {b u : Bool} {c : Int} {k i j : Nat}

theorem tilted (ac : P.Uniform f b) (hk : k<4) (hi : i<span P.N)
    (hj : j<P.N) (x : Int) (hx : 16≤x) :
    Path ((P.panel f (P.start k+i) j).base (phase j) u) 1024 true
      (x+tilt j b (rel P.N i)) (x+tilt j b (rel P.N i+1)) := by
  have hh : k<P.endIndex := by have := P.last_room;omega
  have ht := Nat.lt_trans hh P.final_lt
  have t := P.initial hk
  let R := P.panel f (P.start k+i) j
  let z := rel P.N i
  have off : R.g.active=false := by
    simp only [R,panel,collect,P.win_here f ht (i:=i) (by omega) (by omega),t,buildWindow]
  have h := P.panel_defect f ht hi hj
  simp only [t,slope,Bool.true_and] at h
  obtain ⟨hp,hq⟩ := h
  have := pos j
  have flat (hit : R.g.defect=true ∨ R.qDefect=true) : R.g.flip=b ∧ R.qFlip=b := by
    change (P.panel _ _ _).g.defect=true ∨ (P.panel _ _ _).qDefect=true at hit
    rw [hp,hq] at hit
    have mark : 0≤(i:Int)-U P.N := by
      rcases hit with h|h
      · have := of_decide_eq_true h;unfold rel at this;omega
      · have := of_decide_eq_true h;unfold rel at this;omega
    have := sep hj
    have := P.before hh
    have := P.region k
    have ub : (i:Int)<span P.N := by omega
    have room : 3*U j≤(i:Int) := by omega
    have fg (l : Int) (hl : 0≤l) (hu : l≤3*U j) : f (P.start k+(i-l)) = b :=
      ac _ (by omega) (by omega)
    rw [show R= _ from P.interior f ht ub hj room]
    simp only [Panel.qFlip,t,buildWindow,ac (P.start k+i) (by omega) (by omega),
      fg (U j) (by omega) (by omega),fg (2*U j) (by omega) (by omega),fg (3*U j) (by omega) (by omega)]
    simp
  have good : R.Fair := by
    refine ⟨fun e => (flat e).1.trans (flat e).2.symm,?_⟩
    simp only [R,hp,hq,decide_eq_true_eq,decide_eq_false_iff_not]
    omega
  have cost : changeP R.g.flip R.g.defect+changeQ R.qFlip R.qDefect =
      changeP b R.g.defect+changeQ b R.qDefect := by
    by_cases h : R.g.defect=true ∨ R.qDefect=true
    · rw [(flat h).1,(flat h).2]
    simp [changeP,changeQ,(not_or.mp h).1,(not_or.mp h).2]
  have lb := tilt_low j b z
  have p := Panel.ordinary_path (phase j) u off good (x+tilt j b z) (by omega)
  rw [Int.add_assoc (x+tilt j b z),cost] at p
  rw [tilt_inc]
  simp only [R,hp,hq,z] at p
  simpa only [Int.add_assoc] using p

end Tag7.Book
