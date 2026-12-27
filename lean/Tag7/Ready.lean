module
public import Tag7.Guide

@[expose] public section
namespace Tag7.Book
open Tag9 (Mask)
open Grid Slot

variable (P : Book) (T : P.block.Tuning)

theorem len : T.S.B=P.B := T.len

theorem close_to_origin (t : Int) (lo : -(P.B:Int)≤t) (hi : t<P.B) :
    T.g t=P.guide T t := by
  have := T.S.room
  have := T.S.br;have := P.len T
  have := P.big
  have je := T.S.j_eq
  have he : T.S.m=2*T.S.H := rfl
  have h : T.S.patch T.x (T.pos t)=false := by
    rw [Block.Tuning.pos,P.now,P.epoch_eq]
    by_cases hr : t≤(P.B:Int)-800
    · rw [Int.emod_eq_of_lt (by omega) (by omega),Shape.patch,ite_eq_left (by omega)]
    have e : (↑P.B-800-t)%↑T.S.m=↑P.B-800-t+↑T.S.m := by
      exact ((Int.ediv_emod_unique (q:= -1) (by omega)).mpr ⟨by rw [Int.mul_neg_one];omega,by omega,by omega⟩).2
    rw [e,Shape.patch,ite_eq_left (by omega)]
  rw [P.with_patch,h,Bool.xor_false]

theorem low : P.Appears T.g P.block.u 0 (P.dye T 0) := by
  have A := P.guide_block T 0 (by rw [show slotTime 0=0 by rfl];exact Int.dvd_zero _)
  intro s lo hi i limit
  have := P.slot_count;have := P.sp;have := P.large
  rw [P.close_to_origin T _ (by unfold place B;omega) (by unfold place B;omega)]
  exact A _ lo hi _ limit

theorem external {j : Nat} (hj : j<P.N) (b : Bool) :
    (!primary T.g (place P.finish (192+dot b)) (gap j))=term j (dot b) := by
  have E := (P.low T).endSlot hj
  rw [Int.zero_add] at E
  rw [primary_gap,(E _ (by cases b <;> decide)).2,ctrl_col,(P.end_panel _ hj).request]

theorem ready : (P.setup T).Ready := by
  have et : (P.setup T).t=place P.finish 223 := by
    change P.block.now-1=_
    rw [P.now];unfold epoch place;omega
  constructor
  · intro j hj use
    change primary T.g (P.setup T).t (gap j)=_
    have e := P.external T use true
    change (!primary T.g (place P.finish 223) (gap j))=term j 31 at e
    rw [terminal_extra j hj] at e
    rw [et,←e,Bool.not_not]
  · intro j hj use
    change primary T.g ((P.setup T).t-1) (gap j)=_
    have e := P.external T use false
    change (!primary T.g (place P.finish 222) (gap j))=term j 30 at e
    rw [terminal_main j hj] at e
    rw [et,show place P.finish 223-1=place P.finish 222 by unfold place;omega]
    rwa [Bool.not_eq_true'] at e

end Tag7.Book
