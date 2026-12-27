module
public import Tag7.Slope

@[expose] public section
namespace Tag7.Book.Appears
open Tag9 (Mask)
open Slot Grid Tape

variable {P : Book} {g : Mask} {u : Bool} {c : Int} {f : Int → Bool}
    (A : P.Appears g u c f) {b : Bool} (ac : P.Uniform f b) {j : Nat} (hj : j<P.N)
    {x : Int}
include A ac hj

theorem step {k : Nat} (hk : k<4) (hx : 16≤x) :
    Route g j (P.time c k) (P.time c (k+1)) x (x-2*gain b) := by
  have hh : k<P.stages := by have := P.many;omega
  have := pos j;have := sep hj;have := P.sp
  let y (i : Nat) := x+tilt j b (rel P.N i)
  have first : y 0=x := by
    simp [y,tilt,show rel P.N 0≤0 by unfold rel;omega]
  have last : y (span P.N)=x-2*gain b := by
    have h : 3*U j < rel P.N (span P.N) := by unfold rel;omega
    simp [y,tilt,show ¬rel P.N (span P.N)≤0 by omega,show ¬rel P.N (span P.N)≤U j by omega,
      show ¬rel P.N (span P.N)≤2*U j by omega,Int.not_le.mpr h]
    omega
  refine ⟨_,P.tick c k,?_⟩
  rw [←last,←first]
  apply slots_path y
  intro i hi
  rw [time,tail_line,←slot_add]
  apply (A.atStage hh hi hj).follow (by decide)
  rw [show y (i+1)=x+tilt j b (rel P.N i+1) by unfold y rel;rw [show (↑(i+1:Nat):Int)-U P.N=i-U P.N+1 by omega]]
  exact tilted ac hk hi hj x hx

theorem slopes (hx : 16≤x) (hy : 16≤x-8*gain b) :
    Route g j (slotTime c) (P.time c 4) x (x-8*gain b) := by
  have p := A.step ac hj (k:=0) (by decide) hx
  have q := A.step ac hj (k:=1) (x:=x-2*gain b) (by decide) (by omega)
  have r := A.step ac hj (k:=2) (x:=x-2*gain b-2*gain b) (by decide) (by omega)
  have s := A.step ac hj (k:=3) (x:=x-2*gain b-2*gain b-2*gain b) (by decide) (by omega)
  rw [←P.time_zero,show x-8*gain b=x-2*gain b-2*gain b-2*gain b-2*gain b by omega]
  exact ((p.trans q).trans r).trans s

theorem full (hx : 16≤x) (hy : 20≤x-8*gain b) :
    Route g j (slotTime c) (slotTime c+P.B) x (x-8*gain b) :=
  (A.slopes ac hj hx (by omega)).trans (A.high hj hy)

end Tag7.Book.Appears
