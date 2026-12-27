module

public import Tag8.Cells

@[expose] public section

namespace Tag8
open Eight Eight.Letter

def exitBit : Bool → Word → Bool
 | q, [] => q
 | q, _ :: xs => exitBit (!q) xs

def cut (q : Bool) (w : Word) := if q then w.tail else w

theorem exit_append (q : Bool) (x z' : Word) :
    exitBit q (x ++ z') = exitBit (exitBit q x) z' := by
  induction x generalizing q with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem consF (q : Bool) (x : Letter) (xs : Word) :
    F q (x::xs) = (if q then [] else prod x) ++ F (!q) xs := by
  cases q <;> cases xs <;> simp [F]

theorem splitF (q : Bool) (x r : Word) :
    F q (x ++ r) = F q x ++ F (exitBit q x) r := by
  induction x generalizing q with
  | nil => simp [F,exitBit]
  | cons x xs ih => simp only [List.cons_append, consF, ih, exitBit,List.append_assoc]

inductive Walk (ok : Word → Prop) : Word → Word → Prop
 | refl (w) : Walk ok w w
 | push {w x z'} : ok w → step w = some x → Walk ok x z' → Walk ok w z'

theorem Walk.trans {ok : Word → Prop} {u w x} (h : Walk ok u w) (g : Walk ok w x) :
    Walk ok u x := by
  induction h with
  | refl => exact g
  | push h1 h2 _ ih => exact .push h1 h2 (ih g)

def Move (ok : Word → Prop) (w z' : Word) :=
  ∃ x, step w = some x ∧ Walk ok x z'

theorem Move.join {ok : Word → Prop} {u w x} (h : Move ok u w)
    (hw : ok w) (g : Move ok w x) : Move ok u x := by
  obtain ⟨s,hs,h'⟩ := h
  obtain ⟨t',ht,g'⟩ := g
  exact ⟨s,hs,h'.trans (.push hw ht g')⟩

def quietWord (w : Word) := decode w = none
def Reports (w : Word) (v : Nat) := ∃ x y, Walk quietWord w x ∧ decode x = some v ∧
    step x = some y ∧ Walk quietWord y [b]

theorem Reports.pre {x y v} (h : Reports y v) (p : Walk quietWord x y) : Reports x v := by
  obtain ⟨a',b',q,r⟩ := h
  exact ⟨a',b',p.trans q,r⟩

theorem avoids (x y' : Letter) (ok : ∀ c, c ≠ x → y' ∉ prod c) (xs : Word) (q : Bool)
    (hx : x ∉ xs) : y' ∉ F q xs := by
  induction xs generalizing q with
  | nil => simp [F]
  | cons c r ih =>
    have hs := ok c (by intro h; apply hx; simp [h])
    rw [consF]
    cases q <;> simp [hs,ih _ (by intro h; apply hx; simp [h])]

structure Triple (u p k : Bool) (w : Word) (v' q j : Bool) (out : Word) : Prop where
  c : exitBit u w = v'
  mid : exitBit p (F u w) = q
  last : exitBit k (F p (F u w)) = j
  result : F k (F p (F u w)) = out

theorem Triple.cat {u p k w v' q l out r s j i endw}
    (h : Triple u p k w v' q l out) (g : Triple v' q l r s j i endw) :
    Triple u p k (w ++ r) s j i (out ++ endw) := by
  constructor <;> simp only [splitF, exit_append, h.c, h.mid, h.last, h.result,
    g.c, g.mid, g.last, g.result]

def Goes (w v : Word) := quietWord w ∧ Move quietWord w v

theorem Goes.walk {w v} (h : Goes w v) : Walk quietWord w v := by
  obtain ⟨hq,_,hs,hr⟩ := h
  exact .push hq hs hr

theorem Goes.trans {w v r} (h : Goes w v) (g : Goes v r) : Goes w r :=
  ⟨h.1,h.2.join g.1 g.2⟩

theorem hidden {x : Letter} {w : Word} (inW : x ∈ w) (bad : banned x = true) :
    quietWord w := by
  have h : w.any banned = true := List.any_eq_true.mpr ⟨x,inW,bad⟩
  simp [quietWord,decode,h]

theorem plain {w : Word} (h : D ∉ w) : quietWord w := by
  unfold quietWord decode
  split
  · next hm =>
    have mem : D ∈ w.take marker.length := hm.1.symm ▸ (by decide : D ∈ marker)
    exact (h (List.mem_of_mem_take mem)).elim
  · rfl

theorem mismatch {w : Word} (i : Nat)
    (ne : (w.take marker.length)[i]? ≠ marker[i]?) : quietWord w := by
  have miss : w.take marker.length ≠ marker := fun eq => ne (congrArg (·[i]?) eq)
  simp [quietWord,decode,miss]

theorem cut_mem {w : Word} {q x} (h : x ∈ cut q w) : x ∈ w := by
  cases q
  · exact h
  · exact List.mem_of_mem_tail h

theorem quietCut {w : Word} (h : D ∉ w) (q) : quietWord (cut q w) :=
  plain fun hm => h (cut_mem hm)

-- Once a forbidden letter has been emitted it persists for the rest of
-- this sweep. The same walk works if both words lack a marker letter.
theorem pending (xs acc : Word) (safe : acc ≠ [])
    (mask : (∃ c ∈ acc, banned c = true) ∨ (D ∉ xs ∧ D ∉ acc ∧ G ∉ xs)) :
    Walk quietWord (xs ++ acc) (cut (exitBit false xs) (acc ++ F false xs)) := by
  have silent : quietWord (xs ++ acc) := by
    rcases mask with ⟨c,h,hb⟩ | ⟨no,off,_⟩
    · exact hidden (List.mem_append_right _ h) hb
    · exact plain (by simp [no,off])
  match xs with
  | [] => simpa [F,cut,exitBit] using (Walk.refl acc : Walk quietWord acc acc)
  | [x] =>
    cases acc with
    | nil => contradiction
    | cons c r => exact .push silent rfl (.refl _)
  | x::s::r =>
    refine .push silent rfl ?_
    change Walk quietWord ((r ++ acc) ++ prod x) _
    have aux : x ≠ G → D ∉ prod x := by cases x <;> decide
    have q := pending r (acc ++ prod x) (by simp [safe]) (by
      rcases mask with ⟨c,h,hb⟩ | ⟨no,off,ng⟩
      · exact .inl ⟨c,List.mem_append_left _ h,hb⟩
      · simp only [List.mem_cons,not_or] at no ng
        exact .inr ⟨no.2.2,by simp [off,aux (Ne.symm ng.1)],ng.2.2⟩)
    simpa only [exitBit,Bool.not_false,Bool.not_true,F,List.append_assoc] using q

end Tag8
