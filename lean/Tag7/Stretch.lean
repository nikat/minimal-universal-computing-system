module
public import Tag7.Exception

@[expose] public section
namespace Tag7.Book
open Tape

def adjusted (v : Bool) (x : Int) (n : Nat) := if v then x+8*n else x-8*n

theorem adjust_next (v : Bool) (x : Int) (n : Nat) :
    adjusted v x (n+1)=adjusted v x n-8*gain v := by
  cases v <;> simp [adjusted,gain] <;> omega

variable (P : Book) (T : P.block.Tuning)

theorem split :
    ∃ n w : Nat, n+1=32*T.S.r ∧ (n+1)*P.B=T.S.H ∧ (w+1)*P.B=T.S.J ∧ T.S.r≤w := by
  have hr := T.S.br;have := P.len T;have := P.big
  have hh : 32*T.S.r*P.B=T.S.H := by
    rw [T.offset,P.len, Nat.mul_assoc, Nat.mul_assoc,Nat.mul_comm T.S.r]
  have hd : P.B∣T.S.J := by
    have e := Nat.dvd_trans T.S.divides (Nat.dvd_mul_left _ 2)
    have h := Nat.dvd_trans e T.S.j_div
    rwa [P.len T] at h
  obtain ⟨u,he⟩ := hd
  rw [Nat.mul_comm] at he
  have hu : T.S.r<u := by
    by_cases h : T.S.r<u
    · exact h
    have ub := Nat.mul_le_mul_right P.B (show u≤T.S.r by omega)
    have lb := Nat.mul_le_mul_left T.S.r (show 1≤P.B by omega)
    rw [Nat.mul_one] at lb
    have := T.S.j_eq
    rw [Nat.mul_assoc] at hh
    omega
  refine ⟨32*T.S.r-1,u-1,by omega,?_,?_,by omega⟩
  · rwa [Nat.sub_add_cancel (by omega)]
  · rw [Nat.sub_add_cancel (by omega)];exact he.symm

variable {j : Nat} (hj : j<P.N)

include hj in
theorem usual (v : Bool) {t x : Int} (div : (P.B:Int)∣t)
    (lo : T.base v≤t) (hi : t+P.B≤T.base v+T.S.m)
    (out : t+P.B ≤ T.base v+T.S.H-799 ∨ T.base v+T.S.H+2*T.S.r≤t)
    (hx : 16≤x) (hy : 20≤x-8*gain v) :
    Route T.g j t (t+P.B) x (x-8*gain v) := by
  have nom := (P.reference T v hj div lo hi hx hy).path (n:=P.B) rfl
  refine ⟨P.B,rfl,nom.copy ?_⟩
  intro i hi
  rw [line_sample,line_sample,P.unmodified T hj v (by omega) (by omega) (by omega)]

include hj in
theorem stretch (v : Bool) {t x : Int} (n : Nat) (div : (P.B:Int)∣t)
    (lo : T.base v≤t) (hi : t+↑(n*P.B)≤T.base v+T.S.m)
    (out : t+↑(n*P.B) ≤ T.base v+T.S.H-799 ∨ T.base v+T.S.H+2*T.S.r≤t)
    (hx : 16≤x) (hy : n≠0 → 20≤adjusted v x n) :
    Route T.g j t (t+↑(n*P.B)) x (adjusted v x n) := by
  induction n with
  | zero => simpa [adjusted] using Route.stay T.g j t x
  | succ n ih =>
    rw [Nat.succ_mul] at hi out ⊢
    have := P.big
    have hy' := hy (by omega)
    have le : 0≤(↑(n*P.B):Int) := by omega
    have prev := ih (by omega) (by omega) (fun e => by
      cases v <;> simp [adjusted] at hy' ⊢ <;> omega)
    have start : 16≤adjusted v x n := by
      cases v <;> simp [adjusted] at hy' ⊢ <;> omega
    rw [adjust_next] at hy' ⊢
    rw [Int.natCast_add,← Int.add_assoc]
    exact prev.trans (P.usual T hj v (Int.dvd_add div (Int.ofNat_dvd.mpr (Nat.dvd_mul_left _ _)))
      (by omega) (by omega) (by omega) start hy')

end Tag7.Book
