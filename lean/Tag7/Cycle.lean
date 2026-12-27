module
public import Tag7.Horizon

@[expose] public section
namespace Tag7.Book
open Slot Grid Tape

variable (P : Book) (T : P.block.Tuning)

theorem block_div : (1024:Int)∣↑P.B := by unfold B;omega

theorem r_div : (P.B:Int) ∣ ↑T.S.r := by
  have e := T.S.divides
  rw [P.len T] at e
  exact Int.ofNat_dvd.mpr e

theorem h_div : (P.B:Int) ∣ ↑T.S.H := by
  have e := T.S.base_dvd
  rw [P.len T] at e
  exact Int.ofNat_dvd.mpr e

theorem m_div : (P.B:Int) ∣ ↑T.S.m := by
  have e := T.S.base_period
  rw [P.len T] at e
  exact Int.ofNat_dvd.mpr e

theorem base_div (v : Bool) : (P.B:Int)∣T.base v := by
  apply Int.dvd_add _ (Int.dvd_refl _)
  cases v
  · exact P.m_div T
  exact Int.dvd_zero _

theorem line_up {t : Int} (div : (P.B:Int)∣t) : ∃ c, slotTime c=t := by
  obtain ⟨c,h⟩ := Int.dvd_trans P.block_div div
  exact ⟨c,by rw [h];unfold slotTime place;omega⟩

theorem uniform_side (v : Bool) (c : Int) (lo : T.base v≤slotTime c)
    (hi : slotTime c+P.B≤T.base v+T.S.m) : P.Uniform (P.dye T c) v := by
  intro s l h
  apply (T.interior v _ _).1
  · unfold place;unfold slotTime place at lo;omega
  · unfold place;unfold slotTime place B at hi;unfold finish at h;omega

theorem reference (v : Bool) {j : Nat} (hj : j<P.N) {t x : Int} (div : (P.B:Int)∣t)
    (lo : T.base v≤t) (hi : t+P.B≤T.base v+T.S.m)
    (hx : 16≤x) (hy : 20≤x-8*gain v) :
    Route (P.guide T) j t (t+P.B) x (x-8*gain v) := by
  obtain ⟨c,rfl⟩ := P.line_up div
  exact (P.guide_block T c div).full (P.uniform_side T v c lo hi) hj hx hy

theorem guide_repeat (v : Bool) {t d : Int}
    (lo : T.base v-799≤t) (hi : t+d≤T.base v+T.S.m-800)
    (hd : 0≤d) (div : (P.B:Int)∣d) :
    P.guide T (t+d)=P.guide T t := by
  have hs : P.source (t+d)=P.source t := by obtain ⟨l,h⟩ := div;rw [h];exact P.periodic t l
  have st : stripes P.block.u (t+d)=stripes P.block.u t := by
    have := Int.dvd_trans P.block_div div
    unfold stripes;rw [show (t+d)%512=t%512 by omega]
  rw [guide,guide,(T.interior v (by omega) hi).1,(T.interior v lo (by omega)).1,hs,st]

theorem clean (v : Bool) {t : Int} (lo : T.base v-P.B ≤ t) (hi : t<T.base v+T.S.m)
    (out : t<T.base v+T.S.H-799 ∨ T.base v+T.S.H+2*T.S.r-799-P.B≤t) :
    T.g t=P.guide T t := by
  rw [P.with_patch T,T.outside v (by rw [P.len T];exact lo) hi
    (by rw [P.len T];exact out),Bool.xor_false]

theorem invert (v : Bool) {t : Int}
    (lo : T.base v+T.S.H-799-P.B≤t) (hi : t<T.base v+T.S.H-799+T.S.r) :
    T.g (t+T.S.r)= !T.g t := by
  have := T.S.room;have := T.S.br;have := P.len T;have := P.big
  have he : T.S.m=2*T.S.H := rfl
  rw [P.with_patch,P.with_patch,T.opposite v (by omega) hi,
    P.guide_repeat T v (by omega) (by omega) (by omega) (P.r_div T)]
  simp

theorem taps {j : Nat} (hj : j<P.N) : 3*width j ≤ P.B := by
  have := gap_lt hj;have := P.inserted;have := gap_eq j;omega

end Tag7.Book
