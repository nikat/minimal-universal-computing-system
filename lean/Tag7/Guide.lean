module
public import Tag7.Source

@[expose] public section
namespace Tag7
open Tag9 (Mask)
open Grid Slot

theorem Shape.base_dvd (S : Shape) : S.B ∣ S.H :=
  Nat.dvd_trans (Nat.dvd_trans S.divides (Nat.dvd_mul_left _ 2)) S.div

theorem Shape.base_period (S : Shape) : S.B ∣ S.m :=
  Nat.dvd_trans S.base_dvd (Nat.dvd_mul_left _ 2)

namespace Book
variable (P : Book) (T : P.block.Tuning)

/-- The stream without the exceptional pair of blocks. -/
def guide : Mask := fun t => P.source t ^^ (T.side t && stripes P.block.u t)
def dye (c s : Int) := T.side (place (c+s) 448)

theorem with_patch (t : Int) :
    T.g t=(P.guide T t ^^ T.S.patch T.x (T.pos t)) := by
  have := T.S.too_big; have := P.big
  have d : (P.B:Int)∣↑T.S.m := by
    apply Int.ofNat_dvd.mpr
    have e := T.S.base_period
    rw [T.len] at e;exact e
  have em : T.pos t%T.S.B=((P.epoch-t)%P.B).toNat := by
    rw [T.len,Block.Tuning.pos,P.now]
    apply Int.natCast_inj.mp
    change (↑(_%P.B:Nat):Int)=_
    rw [Int.natCast_emod,Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
      Int.emod_emod_of_dvd _ d,Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  rw [Block.Tuning.g,Shape.left,em,guide,show P.block.a=P.ageBit by rfl,P.source_age]
  exact Bool.xor_right_comm ..

theorem same_side (s : Int) (i : Nat) (lo : 448≤i) (hi : i<1024) :
    T.side (place s i)=T.side (place s 448) := by
  let a := P.block.now-place s 448
  let m : Int := T.S.m
  have hm : 0<m := by have := T.S.too_big;unfold m;omega
  have h : (1024:Int)∣m := by
    have := T.S.aligned;unfold m;omega
  have e : (a%m)%1024=800 := by
    rw [Int.emod_emod_of_dvd _ h]
    unfold a;rw [P.now];unfold epoch place;omega
  have hn := Int.emod_nonneg a (b:=m) (by omega)
  have hu := Int.emod_lt_of_pos a hm
  have hc := Int.emod_add_mul_ediv a m
  have eq : (P.block.now-place s i)/m=a/m := by
    refine ((Int.ediv_emod_unique (r:=a%m-(i-448)) hm).mpr ?_).1
    exact ⟨by rw [show P.block.now-place s i=a-(i-448) by unfold a place;omega];omega,by omega,by omega⟩
  unfold Block.Tuning.side
  rw [eq]

theorem source_col (c s : Int) (hc : (P.B:Int) ∣ slotTime c)
    (i : Nat) (hi : i<1024) :
    P.source (place (c+s) i)=(P.win (fun _ => false) s).bit false i := by
  obtain ⟨l,h⟩ := hc
  rw [show place (c+s) i=place s i+↑P.B*l by rw [←h];unfold slotTime place;omega,
    P.periodic,P.raw_slot _ _ hi]

theorem guide_block (c : Int) (hc : (P.B:Int) ∣ slotTime c) :
    P.Appears (P.guide T) P.block.u c (P.dye T c) := by
  intro s _ _ i hi
  rw [guide,P.source_col c s hc i hi]
  have eg : stripes P.block.u (place (c+s) i)=toggle P.block.u (i%512) := by
    unfold stripes place;congr 1;omega
  rw [eg]
  by_cases hl : i<448
  · have no : toggle P.block.u (i%512)=false := by
      unfold toggle;rw [Nat.mod_eq_of_lt (by omega)]
      cases P.block.u <;> simp <;> omega
    rw [no,Bool.and_false,Bool.xor_false,Window.low _ _ i hl,Window.low _ _ i hl]
    unfold win buildWindow;dsimp;cases P.sc s <;> rfl
  rw [P.same_side T _ i (by omega) hi,Window.bit,Window.bit,win,win]
  simp only [buildWindow,dye]
  cases P.sc s <;> simp

end Book
end Tag7
