module
public import Tag7.Sweep

@[expose] public section
namespace Tag7
open Seven Seven.Letter

/-- No production starts with D. Thus a nonempty old suffix lacking D
cannot form the marker, even across the junction with the new word. -/
theorem no_D_head (q : Bool) (w : Word) : (F q w).head? ≠ some D := by
  induction w generalizing q with
  | nil => simp [F]
  | cons x w ih =>
    rw [consF]
    cases q <;> cases x <;> simp [prod,ih]

theorem between {q : Bool} {w : Word} (no : D ∉ w) : Masked q w := by
  rintro l r rfl nr
  cases r with
  | nil => contradiction
  | cons x r =>
    apply mismatch 1
    cases r with
    | nil =>
      have h := no_D_head q l
      generalize F q l = v at *
      cases v with
      | nil => exact fun h => nomatch h
      | cons x xs => exact h
    | cons y r =>
      have hy : y ≠ D := by intro e;apply no;simp [e]
      exact fun h => hy (Option.some.inj h)

theorem pending (r v : Word) (hit : d ∈ v) :
    Walk quietWord (r ++ v) (cut (exitBit false r) (v ++ F false r)) := by
  have hv : v ≠ [] := by intro h; simp [h] at hit
  exact (sweepAux r v (by simp [hv]) (fun _ _ _ _ =>
    hidden (List.mem_append_right _ (List.mem_append_left _ hit)) rfl)).1

theorem cell_start (u : Bool) (r : Word) :
    Move quietWord (cut u (C ++ r)) (cut (exitBit u (C ++ r)) (F u (C ++ r))) := by
  cases u
  · let t : Word := [D,D,z,z,D,D,D,e,D,e] ++ r
    have h := pending t [e,d,z,z] (by decide)
    refine ⟨_,rfl,.push (mismatch 0 (fun h => nomatch h)) rfl ?_⟩
    change Walk quietWord ((t ++ [e]) ++ [d,z,z]) _
    simpa only [C,prod,List.cons_append,List.nil_append,F,exitBit,Bool.not_false,
      Bool.not_true,List.append_assoc,t] using h
  · let t : Word := [D,z,z,D,D,D,e,D,e] ++ r
    have h := pending t [e,d,z,z] (by decide)
    refine ⟨_,rfl,.push (mismatch 0 (fun h => nomatch h)) rfl ?_⟩
    change Walk quietWord ((t ++ [e]) ++ [d,z,z]) _
    simpa only [C,prod,List.cons_append,List.nil_append,F,exitBit,Bool.not_false,
      Bool.not_true,List.append_assoc,t] using h

def Clean (w : Word) := d ∉ w ∧ G ∉ w

theorem Clean.next {w} (h : Clean w) (u p k : Bool) : Clean (F k (F p (F u w))) := by
  refine ⟨avoids D d ?_ _ k (avoids G D ?_ _ p (avoids d G ?_ _ u h.1)),
    avoids d G ?_ _ k (avoids D d ?_ _ p (avoids G D ?_ _ u h.2))⟩
  all_goals intro c; cases c <;> decide

theorem physical {u p k w j out} (tr : Triple u p k w p k j out)
    (clean : Clean w) (early : Early p (F u w)) (late : Early k (F p (F u w)))
    (fst : Move quietWord (cut u w) (cut (exitBit u w) (F u w))) :
    Move quietWord (cut u w) (cut j out) := by
  have h1 := avoids G D (by intro c;cases c <;> decide) w u clean.2
  have h2 := avoids G D (by intro c;cases c <;> decide) _ p
    (avoids d G (by intro c;cases c <;> decide) w u clean.1)
  have s2 := sweep (between h1) early
  have s3 := sweep (between h2) late
  rw [tr.c] at fst
  rw [tr.mid] at s2
  rw [tr.last,tr.result] at s3
  exact (fst.join s2.1 s2.2).join s3.1 s3.2

end Tag7
