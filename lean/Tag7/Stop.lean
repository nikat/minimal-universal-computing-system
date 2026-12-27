module
public import Tag7.Stream
public import Tag7.Collapse

@[expose] public section
namespace Tag7.Block.Tuning
open Seven Seven.Letter Meter

variable {b : Block} (T : b.Tuning)

/-- An actual mixed word resulting from the last scheduled command
terminates silently at the singleton b. The two pieces of the lane
list are separated by the surviving output register. -/
theorem stop {q : Bool} {l v r : Word} {x y : List Bool} (hl : Spine true l x q)
    (hr : Spine q r y false) (cargo : Cargo true (3*T.c.k+1) v)
    (all : x++y = segment (age T.g b.now) b.f (T.S.L+1))
    (before : x <+: segment (age T.g b.now) b.f b.B) :
    Walk quietWord (cut true (l++v++r)) [Letter.b] := by
  have sz := T.realized.targetValue
  rw [←all] at sz
  have h : 0 < T.c.k := by
    by_cases hk : T.c.k = 0
    · have hc := T.c.count
      rw [hk] at hc
      omega
    omega
  have start : Split true false l v r x y true T.c.k := ⟨⟨q,hl,hr⟩,cargo⟩
  have ev := T.c.even
  rw [← Nat.sub_add_cancel h] at start sz ev
  exact start.endWalk (by simp [odd,ev]) sz (T.realized.shorted before)

end Tag7.Block.Tuning
