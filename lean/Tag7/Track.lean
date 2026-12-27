module
public import Tag7.Cycle

@[expose] public section
namespace Tag7
open Tag9 (Mask)
open Tape

def sample (g : Mask) (t : Int) (j : Nat) :=
  action (mode t j) (g t) (delay3 g t (width j)) false

theorem line_sample (g t j i) : lineTape g t j i=sample g (t+i) j := rfl

namespace Book
variable (P : Book) (T : P.block.Tuning) {j : Nat} (hj : j<P.N)

include hj in
theorem compare {g h : Mask} (t d : Int) (f : Bool) (div : (P.B:Int)∣d)
    (same : ∀ s, t-P.B≤s → s≤t → h (s+d)=(g s ^^ f)) :
    (sample h (t+d) j).change=(sample g t j).change * gain f := by
  have := Int.dvd_trans P.block_div div
  have m : mode (t+d) j=mode t j := by unfold mode par;rw [show (t+d)%2=t%2 by omega]
  have := P.taps hj
  have c : delay3 h (t+d) (width j) = (delay3 g t (width j) ^^ f) := by
    have sh (k : Int) : t+d-k=t-k+d := by omega
    rw [delay3,delay3,sh,sh,sh]
    simp only [same (t-width j) (by omega) (by omega),
      same (t-↑(2*width j:Nat)) (by omega) (by omega),same (t-↑(3*width j:Nat)) (by omega) (by omega)]
    cases f <;> simp
  rw [sample,sample,m,c,same t (by omega) (by omega)]
  cases mode t j <;> cases g t <;> cases delay3 g t (width j) <;> cases f <;> rfl

include hj in
theorem unmodified (v : Bool) {t : Int} (lo : T.base v≤t) (hi : t<T.base v+T.S.m)
    (out : t<T.base v+T.S.H-799 ∨ T.base v+T.S.H+2*T.S.r-799≤t) :
    sample T.g t j=sample (P.guide T) t j := by
  have := P.taps hj
  have eq (s : Int) (l : t-P.B≤s) (h : s≤t) :=
    P.clean T v (t:=s) (by omega) (by omega) (by omega)
  rw [sample,sample,delay3,delay3,eq t (by omega) (by omega),
      eq (t-width j) (by omega) (by omega),eq (t-↑(2*width j:Nat)) (by omega) (by omega),
      eq (t-↑(3*width j:Nat)) (by omega) (by omega)]

include hj in
theorem neutralize (v : Bool) {t : Int}
    (lo : T.base v+T.S.H-799≤t) (hi : t<T.base v+T.S.H-799+T.S.r) :
    (sample T.g (t+T.S.r) j).change= -(sample T.g t j).change := by
  have h := P.compare hj (g:=T.g) (h:=T.g) t _ true (P.r_div T)
    (fun s hl hu => (P.invert T v (by omega) (by omega)).trans (by simp))
  simpa [gain] using h

include hj in
theorem resume (v : Bool) {t : Int}
    (lo : T.base v+T.S.H-799≤t) (hi : t<T.base v+T.S.H) :
    (sample T.g (t+↑(2*T.S.r:Nat)) j).change=(sample (P.guide T) t j).change := by
  have := T.S.room;have := T.S.br;have := P.len T;have := P.big
  have he : T.S.m=2*T.S.H := rfl
  have d : (P.B:Int)∣↑(2*T.S.r:Nat) :=
    Int.dvd_trans (P.r_div T) (Int.ofNat_dvd.mpr (Nat.dvd_mul_left _ _))
  rw [P.unmodified T hj v (by omega) (by omega) (.inr (by omega))]
  have h := P.compare hj (g:=P.guide T) (h:=P.guide T) t _ false d
    (fun s hl hu => (P.guide_repeat T v (by omega) (by omega) (by omega) d).trans (by simp))
  simpa [gain] using h

end Book
end Tag7
