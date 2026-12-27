module
public import Tag7.Spine
public import Tag7.Slot

@[expose] public section
namespace Tag7
open Seven Seven.Letter Meter

theorem scan_ignore (u v : Word) (h : a ∉ u) : scan 0 (u ++ v) = scan 0 v := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    simp only [List.mem_cons,not_or] at h
    cases x <;> first | exact (h.1 rfl).elim | exact ih h.2

theorem scan_few (w : Word) (h : a ∉ w) (n : Nat) : (scan n w).length ≤ 1 := by
  induction w with
  | nil => exact Nat.zero_le _
  | cons x w ih =>
    simp only [List.mem_cons,not_or] at h
    cases x <;> try first | exact (h.1 rfl).elim | exact ih h.2
    have hv : scan 0 w = [] := by simpa [scan] using scan_ignore w [] h.2
    rw [scan,hv,List.append_nil]
    split <;> simp

theorem scan_open (u v : Word) (h : D ∉ u) (n : Nat) :
    ∃ m, scan n (u ++ v) = scan m v := by
  induction u generalizing n with
  | nil => exact ⟨n,rfl⟩
  | cons x u ih =>
    simp only [List.mem_cons,not_or] at h
    cases x <;> first | exact (h.1 rfl).elim | exact ih h.2 n | exact ih h.2 (n+1)

/-- Exact physical meaning of a clock in the final odd phase.
The large data block divides the clock into two independently
propagating parts, on the appropriate entering lanes. -/
structure Split (q p : Bool) (l d' r : Word) (x y : List Bool) (z' : Bool) (k : Nat) : Prop where
  middle : ∃ u, Spine q l x u ∧ Spine u r y p
  cargo : Cargo z' (3*k+1) d'

namespace Split
variable {l d' r : Word} {x y : List Bool} {q p z' : Bool} {k : Nat}

theorem silent (s : Split q p l d' r x y z' k) (ne : x++y ≠ []) :
    Clean (l++d'++r) ∧ Contains (l++d'++r) ∧ (scan 0 (l++d'++r)).length < 3 := by
  obtain ⟨u,hl,hr⟩ := s.middle
  refine ⟨(hl.clear.1.cat s.cargo.bare.2).cat hr.clear.1,?_,?_⟩
  · by_cases left : x=[]
    · exact (hr.mem (by simpa [left] using ne)).before _
    · exact ((hl.mem left).after _).after _
  · rw [List.append_assoc,scan_ignore _ _ hl.clear.2]
    obtain ⟨m,hm⟩ := scan_open d' r s.cargo.bare.1 0
    rw [hm]
    exact Nat.lt_of_le_of_lt (scan_few _ hr.clear.2 m) (by decide)

theorem cycle (s : Split q p l d' r x y z' (k+1)) (ho : (x++y).length%2=1) :
    ∃ l' v r', Goes (cut q (l++d'++r)) (cut p (l'++v++r')) ∧
      Split p (!p) l' v r' (child p x) (child (Spine.finish p x) y) (!z') k := by
  obtain ⟨u,hl,hr⟩ := s.middle
  obtain ⟨hc,cm,sc⟩ := s.silent (by intro h; rw [h] at ho;contradiction)
  obtain ⟨l',tr1,h1⟩ := hl.pass p
  obtain ⟨r',tr3,h3⟩ := hr.pass (Spine.finish p x)
  have fuel := s.cargo
  rw [show 3*(k+1)+1=3*k+1+3 by omega] at fuel
  obtain ⟨v,tr2,h2⟩ := fuel.pass u (Spine.finish p x) (!(Spine.finish p x))
  have hf : Spine.finish (Spine.finish p x) y = !p := by
    rw [Spine.join_len,Spine.finish,ho];simp
  rw [hf,Bool.not_not] at tr3
  rw [hf] at h3
  exact ⟨l',v,r',through ((tr1.cat tr2).cat tr3) hc cm sc,⟨⟨_,h1,h3⟩,h2⟩⟩

theorem last (s : Split q true l d' r [] [true] false 1) :
    Walk quietWord (cut q (l++d'++r)) [b] := by
  obtain ⟨u,hl,hr⟩ := s.middle
  obtain ⟨hc,cm,sc⟩ := s.silent (by decide)
  obtain ⟨v,tr,hv⟩ := (Cargo.pass (r:=1) s.cargo u true false)
  have h := through (((hl.empty true false).cat tr).cat hr.single) hc cm sc
  rw [Bool.not_false] at hv
  cases hv with
  | tiles hn => exact h.walk.trans (finalDrain _ hn)

theorem endWalk (s : Split q p l d' r x y (!p) (k+1)) (hp : p = odd (k+1))
    (size : value p (x++y) = target (k+1) p) (left : value p x < 3+2^k) :
    Walk quietWord (cut q (l++d'++r)) [b] := by
  induction k generalizing p q l d' r x y with
  | zero =>
    change p=true at hp
    subst p
    have hx := gone left
    subst x
    have hy : y=[true] := Meter.last size
    subst y
    exact s.last
  | succ k ih =>
    obtain ⟨ho,hs⟩ := turn size
    obtain ⟨l',v,r',h,s'⟩ := s.cycle ho
    have hp' : (!p) = odd (k+1) := by
      rw [hp,odd,odd]
      by_cases he : (k+1)%2=1
      · simp [he,show (k+1+1)%2≠1 by omega]
      · simp [he,show (k+1+1)%2=1 by omega]
    rw [Spine.child_cat] at hs
    -- At the start of the remaining commands, the tile phase
    -- has changed. It tracks the third lane before each turn.
    exact h.walk.trans (ih s' hp' hs (falls left))

end Split
end Tag7
