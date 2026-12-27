module
public import Tag7.Cargo
public import Tag7.Meter

@[expose] public section
namespace Tag7
open Seven Seven.Letter Meter

/-- A word containing only erasers and clock cells. Its first lane
list subsumes arbitrary runs of erasers, including at the two ends. -/
inductive Spine : Bool → Word → List Bool → Bool → Prop
  | nil {q} : Spine q [] [] q
  | eraser {q w xs j} (h : Spine (!q) w xs j) : Spine q (e::w) xs j
  | clock {q w xs j} (h : Spine q w xs j) : Spine q (C++w) (q::xs) j

namespace Spine
variable {w v : Word} {xs ys : List Bool} {q q' q'' : Bool}

theorem cat (h : Spine q w xs q') (g : Spine q' v ys q'') :
    Spine q (w ++ v) (xs ++ ys) q'' := by
  induction h with
  | nil => exact g
  | eraser _ ih => exact .eraser (ih g)
  | clock _ ih => rw [List.append_assoc]; exact .clock (ih g)

theorem mem (h : Spine q w xs q') (ne : xs ≠ []) : Contains w := by
  induction h with
  | nil => contradiction
  | eraser _ ih => exact (ih ne).before [e]
  | clock => exact ⟨[],_,rfl⟩

theorem clear (h : Spine q w xs q') : Clean w ∧ a ∉ w := by
  induction h <;> simp_all [Clean,C,prod]

theorem empty (h : Spine q w [] q') (p k : Bool) :
    Triple q p k w q' p k [] := by
  generalize he : ([] : List Bool) = ys at h
  induction h with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | @eraser q w xs j h ih =>
    have fst : Triple q p k [e] (!q) p k [] := by cases q <;> exact ⟨rfl,rfl,rfl,rfl⟩
    exact fst.cat (ih he)
  | clock => contradiction

theorem single (h : Spine q w [true] q') :
    Triple q true false w q' false true [e] := by
  generalize he : [true] = ys at h
  induction h with
  | nil => contradiction
  | @eraser q w xs j _ ih =>
    have fst : Triple q true false [e] (!q) true false [] :=
      by cases q <;> exact ⟨rfl,rfl,rfl,rfl⟩
    exact fst.cat (ih he)
  | @clock q w xs j h _ =>
    cases he
    exact Triple.cat (show Triple true true false C true false true [e] from ⟨rfl,rfl,rfl,rfl⟩)
      (h.empty false true)

def fallout (q p : Bool) := e :: (List.replicate (2-q.toNat-p.toNat) C).flatten

theorem projectC (q p : Bool) :
    Triple q p (!p) C q (!p) p (fallout q p) := by
  cases q <;> cases p <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem fallout_spine (q p : Bool) : Spine p (fallout q p) (emit p q) (!p) := by
  cases q <;> cases p <;>
    first | exact .eraser .nil | exact .eraser (.clock .nil) |
      exact .eraser (.clock (.clock .nil))

def finish (p : Bool) (xs : List Bool) := p ^^ decide (xs.length%2=1)

theorem pass (h : Spine q w xs q') (p : Bool) :
    ∃ v, Triple q p (!p) w q' (finish p xs) (!(finish p xs)) v ∧
      Spine p v (child p xs) (finish p xs) := by
  induction h generalizing p with
  | nil =>
    rw [show finish p [] = p by simp [finish]]
    exact ⟨[],⟨rfl,rfl,rfl,rfl⟩,.nil⟩
  | @eraser q w xs j h ih =>
    obtain ⟨v,tr,s⟩ := ih p
    have fst : Triple q p (!p) [e] (!q) p (!p) [] :=
      by cases q <;> exact ⟨rfl,rfl,rfl,rfl⟩
    exact ⟨v,fst.cat tr,s⟩
  | @clock q w xs j h ih =>
    obtain ⟨v,tr,s⟩ := ih (!p)
    rw [Bool.not_not] at tr
    have hf : finish p (q::xs) = finish (!p) xs := by
      by_cases he : xs.length%2=1
      · simp [finish,he,show (xs.length+1)%2≠1 by omega]
      · simp [finish,he,show (xs.length+1)%2=1 by omega]
    rw [hf]
    exact ⟨_,(projectC q p).cat tr,(fallout_spine q p).cat s⟩

theorem join_len (p : Bool) (x y : List Bool) :
    finish (finish p x) y = finish p (x++y) := by
  unfold finish
  rw [Bool.xor_assoc,List.length_append]
  congr 1
  by_cases h : x.length%2=1 <;> by_cases g : y.length%2=1
  all_goals first
  | simp [h,g,show (x.length+y.length)%2=1 by omega]
  | simp [h,g,show (x.length+y.length)%2≠1 by omega]

theorem child_cat (p : Bool) (x y : List Bool) :
    child p (x++y) = child p x ++ child (finish p x) y := by
  induction x generalizing p with
  | nil => simp [finish,child]
  | cons q x ih =>
    have hf : finish p (q::x) = finish (!p) x := by
      rw [←List.singleton_append,← join_len]; simp [finish]
    simp [child,ih,hf]
end Spine
end Tag7
