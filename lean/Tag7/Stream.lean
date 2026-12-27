module
public import Tag7.Calibration

@[expose] public section
namespace Tag7
open Tag9 (differences delta_tail differences_pow Mask)

def stripes (u : Bool) : Mask := fun t => toggle u (t%512).toNat

theorem stripes_age (u : Bool) (h : t%512=224) (i : Nat) :
    stripes u (t-i) = sig u i := by
  unfold stripes sig
  congr 1
  omega

theorem stripes_diff (u : Bool) (t : Int) : differences 511 (stripes u) t = true := by
  have step (j : Int) :
      differences 511 (stripes u) j = differences 511 (stripes u) (j-1) := by
    have hd : differences (511+1) (stripes u) j = false := by
      rw [show 511+1=2^9 by rfl,differences_pow,stripes,stripes,
        show (j-↑(2^9:Nat))%512=j%512 by omega]
      simp
    rw [delta_tail,Tag9.delta] at hd
    exact (show ∀ a b : Bool, (a ^^ b) = false → a = b by decide) _ _ hd
  have base : differences 511 (stripes u) 224 = true := by
    rw [← age_pas, show age (stripes u) 224 = sig u from
      funext (stripes_age u (by decide)),signature_odd]
  have same (n : Nat) : differences 511 (stripes u) (224+n) = true ∧
      differences 511 (stripes u) (224-n) = true := by
    induction n with
    | zero => simp [base]
    | succ n ih =>
      rw [step (224+↑(n+1:Nat)),show 224+↑(n+1:Nat)-1=224+(n:Int) by omega,
        show 224-↑(n+1:Nat)=224-(n:Int)-1 by omega,←step]
      exact ih
  rcases Int.le_total 224 t with h|h
  · simpa only [show 224+↑(t-224).toNat=t by omega] using (same (t-224).toNat).1
  · simpa only [show 224-↑(224-t).toNat=t by omega] using (same (224-t).toNat).2

def Block.now (b : Block) : Int := b.B-800
theorem Block.col (b : Block) : b.now%512=224 := by
  have hb := b.small
  obtain ⟨t,h⟩ := b.bp
  have ht : 9 ≤ t := by
    by_cases h' : t<9
    · have := Nat.pow_le_pow_right (n:=2) (i:=t) (j:=8) (by decide) (by omega)
      omega
    omega
  have hb' : b.B%512=0 := by
    rw [h, show t=t-9+9 by omega,Nat.pow_add,show 2^9=512 by rfl,Nat.mul_mod_left]
  unfold now;omega

namespace Block.Tuning
variable {b : Block} (T : b.Tuning)

def pos (t : Int) := ((b.now-t)%T.S.m).toNat
def side (t : Int) := decide (((b.now-t)/T.S.m)%2=1)
def g : Mask := fun t =>
  T.S.left b.a T.x (T.pos t) ^^ (T.side t && stripes b.u t)

theorem shifted (t : Int) : T.g (t-T.S.m) = (T.g t ^^ stripes b.u t) := by
  have big := T.S.too_big
  have al := T.S.aligned
  have pe : T.pos (t-T.S.m) = T.pos t := by
    simp [pos,show b.now-(t-(T.S.m:Int))= b.now-t+↑T.S.m by omega]
  have sd : T.side (t-T.S.m) = !T.side t := by
    rw [side,side,show b.now-(t-(T.S.m:Int))=b.now-t+↑T.S.m*1 by omega,
       Int.add_mul_ediv_left _ _ (by omega)]
    by_cases h : ((b.now-t)/T.S.m)%2 = 1
    · simp [h,show ((b.now-t)/T.S.m+1)%2 ≠ 1 by omega]
    · simp [h,show ((b.now-t)/T.S.m+1)%2 = 1 by omega]
  have st : stripes b.u (t-T.S.m) = stripes b.u t := by
    rw [stripes,stripes,show (t-T.S.m)%512=t%512 by omega]
  rw [g,g,pe,sd,st]
  cases T.side t <;> cases stripes b.u t <;> simp

theorem realized : T.Realized (age T.g b.now) where
  main := by
    intro i hi
    simp [age,g,pos,side,show b.now-(b.now-i)=i by omega,
      Int.ediv_eq_zero_of_lt (a:=i) (b:=T.S.m) (by omega) (by omega),
      Int.emod_eq_of_lt (a:=i) (b:=T.S.m) (by omega) (by omega)]
  shift := by
    intro i _
    rw [age,age,show b.now-↑(T.S.m+i:Nat)=b.now-i-↑T.S.m by omega,
        T.shifted,stripes_age b.u b.col];simp

theorem closed (t : Int) : differences (T.S.L+1) T.g t = true := by
  have eq : differences T.S.m T.g = stripes b.u := by
    funext s
    obtain ⟨k,hk⟩ := T.S.mp
    rw [hk,differences_pow,← hk,T.shifted];simp
  rw [Shape.L,Nat.add_assoc,Tag8.dif_add,eq]
  exact stripes_diff _ _

theorem periodic (t : Int) : T.g (t+↑(2*T.S.m:Nat)) = T.g t := by
  have al := T.S.aligned
  have h := T.shifted (t+T.S.m)
  rw [Int.add_sub_cancel] at h
  have h' := T.shifted (t+↑(2*T.S.m:Nat))
  rw [show t+↑(2*T.S.m:Nat)-T.S.m=t+T.S.m by omega,
     show stripes b.u (t+↑(2*T.S.m:Nat))=stripes b.u (t+T.S.m) by
       rw [stripes,stripes,show (t+↑(2*T.S.m:Nat))%512=(t+T.S.m)%512 by omega]] at h'
  rw [h'] at h
  simpa using h.symm

end Block.Tuning
end Tag7
