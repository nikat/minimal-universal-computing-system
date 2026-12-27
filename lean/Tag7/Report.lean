module
public import Tag7.Readout

@[expose] public section
namespace Tag7
open Seven Seven.Letter

theorem lastFirst (n : Nat) : Triple false false false (block (n+1))
    false false false (F false (block n)) := by
  have p := back_update false false (n+1) (by omega)
  refine ⟨p.first,p.second,?_,?_⟩
  · rw [p.result]; exact evenTiles _ _
  · rw [p.result];rfl

theorem terminalData {j : Nat} {q : Bool} (h : 0 < j → q=false) (H : Nat) :
    Triple q false false (rows false true (display H) j)
      q false false (residue H j) := by
  match j with
  | 0 => cases q <;> exact ⟨rfl,rfl,rfl,rfl⟩
  | 1 =>
    rw [h (by decide)]
    have u := lastFirst (4+4*H)
    rw [show 4+4*H+1=5+4*H by omega] at u
    exact u
  | j+2 =>
    rw [h (by omega)]
    rw [rows,phase,decide_eq_true (by omega),ite_eq_right (by decide),
        display,ite_eq_right (by omega)]
    exact ⟨rfl,rfl,rfl,rfl⟩

namespace Device.Motion
variable {B : Device} (M : B.Motion)

def word (t : Int) (x : Levels) :=
  cut (M.p (t-1)) (B.formatRows (M.pad t) (Tag7.par t) (M.p (t-1)) x)

theorem quiet (t : Int) (x : Levels) (h : Tag7.par t=false → Protected x) :
    quietWord (M.word t x) := by
  rw [word]
  cases e : Tag7.par t
  · exact B.quiet_even _ _ _ _ (h e)
  · exact B.quiet_odd ..

end Device.Motion

namespace Setup
variable (P : Setup)

def Ready : Prop := P.Aim ∧ ∀ j, 0 < j → j<P.N →
      primary P.device.g (P.t-1) (gap j) = false

theorem report (H : Nat) (ready : P.Ready) (guard : P.k ≤ H) :
    Reports (P.device.idle.word (P.t-1) (display H)) (answer H) := by
  have h : par (P.t-1) = false := by
    have := P.b.col
    unfold t par;rw [decide_eq_false (by omega)]
  let M := P.device.idle
  have pre : M.p (P.t-1-1) = true := P.earlier
  have lane : M.p (P.t-1) = true := P.previous
  have mv := M.actual (P.t-1) (rows false true (display H)) (residue H)
    (fun j _ => (rows_bare _ _ _ _).2) (fun j hj => by
      rw [lane]
      exact terminalData (fun hj' => ready.2 j hj' hj) H)
  rw [pre,lane,Int.sub_add_cancel] at mv
  obtain ⟨w,st,sn⟩ := mv
  change Reports (M.word _ _) _
  rw [Device.Motion.word,h,pre]
  exact ⟨_,w,.refl _,P.device.visible _ H,st,sn.trans (P.kill H ready.1 guard)⟩

end Setup
end Tag7
