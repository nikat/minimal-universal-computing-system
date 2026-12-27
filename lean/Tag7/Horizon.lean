module
public import Tag7.Ready

@[expose] public section
namespace Tag7
open Slot Grid Tape

namespace Block.Tuning
variable {b : Block} (T : b.Tuning)

/-- Forward origin of the ascending and descending blocks. The side
actually changes 799 commands before this nominal boundary. -/
def base (v : Bool) : Int := (if v then 0 else (T.S.m:Int)) + b.B

theorem coordinates (v : Bool) (t : Int) :
    b.now-t=(T.S.m: Int)-800-(t-T.base v)+↑T.S.m*(if v then -1 else -2) := by
  unfold base Block.now
  cases v <;> simp only [Bool.false_eq_true,↓reduceIte,Int.mul_neg,Int.mul_one] <;> omega

theorem interior (v : Bool) {t : Int} (lo : T.base v-799≤t)
    (hi : t≤T.base v+T.S.m-800) :
    T.side t=v ∧ (T.pos t:Int)=↑T.S.m-800-(t-T.base v) := by
  have := T.S.too_big
  have e := (Int.ediv_emod_unique (by omega : 0<(T.S.m:Int))).mpr
    ⟨(T.coordinates v t).symm,by omega,by omega⟩
  rw [side,pos,e.1,e.2,Int.toNat_of_nonneg (by omega)]
  cases v <;> exact ⟨rfl,rfl⟩

theorem outside (v : Bool) {t : Int}
    (lo : T.base v-T.S.B ≤ t) (hi : t<T.base v+T.S.m)
    (out : t<T.base v+T.S.H-799 ∨ T.base v+T.S.H+2*T.S.r-799-T.S.B≤t) :
    T.S.patch T.x (T.pos t) = false := by
  have := T.S.j_eq;have := T.S.br;have := T.S.room;have := T.S.small;have := T.S.too_big
  have he : T.S.m=2*T.S.H := rfl
  have aux : (T.pos t:Int)=((T.S.m:Int)-800-(t-T.base v))%T.S.m := by
    rw [pos,T.coordinates v,Int.add_mul_emod_self_left,Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  have hg : T.pos t<T.S.J+T.S.B ∨ T.S.H≤T.pos t := by
    by_cases l : t<T.base v-799
    · have e : (T.pos t:Int)= -800-(t-T.base v) := by
        rw [aux];exact ((Int.ediv_emod_unique (q:=1) (by omega)).mpr
          ⟨by rw [Int.mul_one];omega,by omega,by omega⟩).2
      omega
    by_cases h : T.base v+T.S.m-800<t
    · have e : (T.pos t:Int)=2*(T.S.m:Int)-800-(t-T.base v) := by
        rw [aux];exact ((Int.ediv_emod_unique (q:=-1) (by omega)).mpr
          ⟨by rw [Int.mul_neg_one];omega,by omega,by omega⟩).2
      omega
    have := (T.interior v (t:=t) (by omega) (by omega)).2;omega
  by_cases h : T.pos t<T.S.J ∨ T.S.H≤T.pos t
  · rw [Shape.patch,ite_eq_left h]
  exact (show T.pos t=T.S.J+(T.pos t-T.S.J) by omega) ▸
    (by simpa only [Nat.add_sub_of_le (show T.S.J≤T.pos t by omega)] using
      T.S.patch_clean T.x (i:=T.pos t-T.S.J) (by omega))

theorem opposite (v : Bool) {t : Int}
    (lo : T.base v+T.S.H-799-T.S.B≤t) (hi : t<T.base v+T.S.H-799+T.S.r) :
    T.S.patch T.x (T.pos (t+T.S.r)) = !T.S.patch T.x (T.pos t) := by
  have := T.S.j_eq;have := T.S.br;have := T.S.room;have := T.S.small
  have he : T.S.m=2*T.S.H := rfl
  have e := (T.interior v (t:=t) (by omega) (by omega)).2
  have e' := (T.interior v (t:=t+T.S.r) (by omega) (by omega)).2
  by_cases h : T.S.H≤T.pos t
  · let i := T.pos t-T.S.H
    have hn : i<T.S.B := by unfold i;omega
    rw [show T.pos (t+T.S.r)=T.S.J+T.S.r+i by unfold i;omega,
      T.S.patch_flip T.x (by omega),T.S.patch_clean T.x hn,Shape.patch,ite_eq_left (.inr h)]
  let i := T.pos (t+T.S.r)-T.S.J
  have hi : i<T.S.r := by unfold i;omega
  have a : T.pos (t+T.S.r)=T.S.J+i := by unfold i;omega
  have d : T.pos t=T.S.J+T.S.r+i := by unfold i;omega
  rw [a,d,T.S.patch_flip T.x hi,Bool.not_not]

end Block.Tuning
end Tag7
