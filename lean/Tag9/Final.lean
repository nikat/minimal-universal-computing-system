module

public import Tag9.Suffix

@[expose] public section

namespace Tag9
open Nine Nine.Letter

variable {α : Type} {B : Board α} {t : Int} {w : Word} {x : File α} {H : Nat}

structure Final (B : Board α) (t : Int) : Prop where
  first : ∀ j, lane B.g t true (B.gap j) = true
  second : Alternates B (t+1) true B.rest
  enter : lane B.g (t+1) true 0 = true
  leave : lane B.g (t+1+1) true 0 = false
  equal : lane B.g (t+1+1+1) false 0 = lane B.g (t+1+1+1) false (B.gap B.flag)

structure Ready (U : Bank α) (x : File α) (H : Nat) : Prop where
  flag : x U.flag = 2
  out : x U.out = 6+4*H
  rest : ∀ j ∈ U.rest, x j = 1

theorem final_data (H : Nat) (p : Bool) :
    ∃ v, Triple true true true (block (6+4*H)) true true true v ∧
      Triple p true false v p true false (block (3+4*H)) := by
  have h := pair true true true p false (6+4*H) (by omega) (by simp [shift]; omega)
    (by simp [shift] <;> omega)
  have hp : shift (shift (6+4*H) true) true ≠ 0 := by simp [shift] <;> omega
  dsimp only at h
  rw [ite_eq_right hp,show shift (shift (shift (6+4*H) true) true) true = 3+4*H by
    simp [shift] <;> omega] at h
  exact h

theorem Final.stop (fin : Final B t) (layout : B.Fits t x w) (ready : Ready B.toBank x H) :
    Move quietWord (cut (lane B.g t true 0) w) [b] := by
  have fr := layout.front
  unfold Board.Fits at layout
  have cl := clean_off layout.clean
  rw [B.order] at layout
  cases layout with
  | more c1 tail =>
    cases tail with
    | more c2 rest =>
      obtain ⟨m1,h1,a1⟩ := c1.live true true rfl
      obtain ⟨m2,h2,a2⟩ := c2.live true true rfl
      obtain ⟨v,ch,b1⟩ := h1.live true true rfl
      obtain ⟨r,ar,b2,par⟩ := h2.wipe
      obtain ⟨m3,s,as',a3,b3,ps⟩ := discard rest (B.small B.out) (B.odd B.out)
        ready.rest (fun j _ => fin.first j) fin.second
      have qa : Triple (lane B.g t true (B.gap B.flag)) true true (block (x B.flag))
          (lane B.g t true (B.gap B.flag)) true true [b,b] := by
        rw [fin.first,ready.flag]
        exact ⟨rfl,rfl,rfl,rfl⟩
      have qb : Triple (lane B.g (t+1) true (B.gap B.flag)) true true [b,b]
          (lane B.g (t+1) true (B.gap B.flag)) true false [] := by
        cases lane B.g (t+1) true (B.gap B.flag) <;> exact ⟨rfl,rfl,rfl,rfl⟩
      obtain ⟨mh,ha,hb⟩ := final_data H (lane B.g (t+1) true (B.gap B.out))
      rw [← ready.out] at ha
      rw [fin.first B.out] at a2 a3
      have ta := a1.cat (qa.cat (a2.cat (ha.cat a3)))
      have tb := b1.cat (qb.cat (b2.cat (hb.cat b3)))
      rw [fin.enter] at tb
      obtain ⟨_,step1,hp⟩ := twoCommands ta tb fr cl
      have ord := B.sorted
      rw [B.order,List.pairwise_cons] at ord
      have := ord.1 B.out (by simp)
      have := B.odd B.out
      have := B.odd B.flag
      have := B.small B.out
      have := B.width
      have last := cleanup (n:=3+4*H) ch ar as' (B.odd B.flag) (by omega) (by omega)
        (B.first _) (by omega) fin.leave (par true) ps fin.equal
      exact ⟨_,step1,hp.trans last⟩

theorem Final.reports {r m : Nat} (fin : Final B t) (layout : B.Fits t x w)
    (ready : Ready B.toBank x H) (packed : H+2 = 2^r * (2*m+1)) :
    Reports (cut (lane B.g t true 0) w) r := by
  obtain ⟨_,hs,hw⟩ := fin.stop layout ready
  refine ⟨_,_,.refl _,?_,hs,hw⟩
  rw [layout.readout,ready.flag,ready.out]
  apply readPacked _ _ _ packed
  · simpa [counts] using B.size
  · simpa [counts] using B.even
  · apply List.all_eq_true.mpr
    intro v hv
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
    rw [ready.rest j hj]; rfl
end Tag9
