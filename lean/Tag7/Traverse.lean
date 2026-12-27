module
public import Tag7.Stretch

@[expose] public section
namespace Tag7.Book
open Tape

variable (P : Book) (T : P.block.Tuning) {j : Nat} (hj : j<P.N)

include hj in
theorem region_path (v : Bool) {n q : Nat}
    (hn : (n+1)*P.B=T.S.H) (hq : q*P.B≤T.S.J)
    {x : Int} (hx : 16≤x) (high : 2*↑(P.B+2*T.S.r:Nat)+2≤adjusted v x n)
    (end_ok : 20≤adjusted v x (n+1+q)) :
    Route T.g j (T.base v) (T.base v+T.S.H+2*T.S.r+↑(q*P.B)) x (adjusted v x (n+1+q)) := by
  have := T.S.room;have := T.S.br;have := P.len T;have := P.big
  have he : T.S.m=2*T.S.H := rfl
  have := T.S.j_eq
  rw [Nat.succ_mul] at hn
  have pre := P.stretch T hj v n (P.base_div T v) (Int.le_refl _) (by omega) (.inl (by omega))
    hx (fun _ => by omega)
  rw [show T.base v+↑(n*P.B)=T.base v+T.S.H-P.B by omega] at pre
  have first := pre.trans (P.special T hj v high)
  rw [←adjust_next] at first
  have hd : (P.B:Int)∣T.base v+T.S.H+2*T.S.r :=
    Int.dvd_add (Int.dvd_add (P.base_div T v) (P.h_div T))
      (Int.dvd_trans (P.r_div T) (Int.dvd_mul_left _ _))
  have eq : adjusted v x (n+1+q)=adjusted v (adjusted v x (n+1)) q := by
    cases v <;> simp [adjusted] <;> omega
  rw [eq] at end_ok ⊢
  have good : 16≤adjusted v x (n+1) := by
    cases v <;> simp [adjusted] at high ⊢ <;> omega
  exact first.trans (P.stretch T hj v q hd (by omega) (by omega) (.inr (by omega))
    good (fun _ => end_ok))

include hj in
theorem mountain {x : Int} (hx : 16≤x) :
    Route T.g j P.B ↑(2*T.S.m:Nat) x (x+8) := by
  obtain ⟨n,w,hn,hs,hw,hb⟩ := P.split T
  have := T.S.j_eq;have := T.S.br;have := P.len T;have := P.big
  have he : T.S.m=2*T.S.H := rfl
  have up := P.region_path T hj true hs (Nat.le_of_eq hw) hx
    (by simp [adjusted];omega) (by simp [adjusted];omega)
  let y := x+8*(↑n+1+(↑w+1))
  have hu : adjusted true x (n+1+(w+1))=y := by unfold y;simp [adjusted]
  have em : T.base true+T.S.H+2*T.S.r+↑((w+1)*P.B)=T.base false := by
    rw [hw];simp [Block.Tuning.base,show P.block.B=P.B by rfl];omega
  rw [hu,em,show T.base true=(P.B:Int) by simp [Block.Tuning.base];rfl] at up
  rw [Nat.succ_mul] at hw
  have down := P.region_path T hj false hs (q:=w) (by omega)
    (x:=y) (by unfold y;omega) (by simp [adjusted,y];omega) (by simp [adjusted,y];omega)
  have endtime : T.base false+T.S.H+2*T.S.r+↑(w*P.B)=↑(2*T.S.m:Nat) := by
    simp [Block.Tuning.base,show P.block.B=P.B by rfl];omega
  rw [endtime,show adjusted false y (n+1+w)=x+8 by simp [adjusted,y];omega] at down
  exact up.trans down

end Tag7.Book
