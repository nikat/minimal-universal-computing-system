import Tag10.Cells

namespace Tag10
open Ten Ten.Letter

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

def banned : Letter → Bool
 | .d | .G | .b | .t => true
 | _ => false

def scan : Nat → Word → List Nat
 | _, [] => []
 | n, .a :: r => scan (n+1) r
 | n, .A :: r => (if n = 0 then [] else [n]) ++ scan 0 r
 | n, _ :: r => scan n r

def readValue (x y : Nat) :=
  let v := (y.log2-5)/4
  if x = 8 ∧ y = 2^(4*v+5) then some v else none

def decode (w : Word) : Option Nat :=
  if w.head? = some A ∧ w.any banned = false then
    match scan 0 w with
    | x::z1::_ => readValue x z1
    | _ => none
  else none

def quietWord (w : Word) := decode w = none
def Reports (w : Word) (v : Nat) := ∃ x y, Walk quietWord w x ∧ decode x = some v ∧
    step x = some y ∧ Walk quietWord y [e]

theorem Reports.pre {x y v} (h : Reports y v) (p : Walk quietWord x y) : Reports x v := by
  obtain ⟨a',b',q,r⟩ := h
  exact ⟨a',b',p.trans q,r⟩

-- Either an emitted d persists, or the remaining old prefix contains no A.
theorem pending (xs acc : Word) (safe : acc ≠ []) (mask : d ∈ acc ∨ A ∉ xs) :
    Walk quietWord (xs ++ acc) (cut (exitBit false xs) (acc ++ F false xs)) := by
  have silent (x : Letter) (r : Word) (h : xs = x::r) : quietWord (xs ++ acc) := by
    subst xs
    rcases mask with h|h
    · have hh : ((x::r) ++ acc).any banned = true :=
        List.any_eq_true.mpr ⟨d,List.mem_append_right _ h,rfl⟩
      simp only [quietWord,decode,hh]; simp
    · have hx : x ≠ A := fun hx => h (by simp [hx])
      simp [quietWord,decode,hx]
  match xs with
  | [] => simpa [F,cut,exitBit] using (Walk.refl acc : Walk quietWord acc acc)
  | [x] =>
    cases acc with
    | nil => contradiction
    | cons c r => exact .push (silent _ _ rfl) rfl (.refl _)
  | x::s::r =>
    refine .push (silent _ _ rfl) rfl ?_
    change Walk quietWord ((r ++ acc) ++ prod x) _
    have q := pending r (acc ++ prod x) (by simp [safe])
      (mask.imp (fun h => List.mem_append_left _ h) (fun h z => h (by simp [z])))
    simpa only [exitBit,Bool.not_false,Bool.not_true,F,List.append_assoc] using q

def Start (w : Word) := ∃ x s r, w = x::s::r ∧ prod x ≠ [] ∧ (d ∈ prod x ∨ A ∉ w)

theorem Start.go {w} (h : Start w) :
    Move quietWord w (cut (exitBit false w) (F false w)) := by
  obtain ⟨x,s,r,rfl,hx,h⟩ := h
  exact ⟨_,rfl,pending r (prod x) hx (h.imp_right (fun h z => h (by simp [z])))⟩

theorem sweep {q w} (h : Start (cut q w)) :
    Move quietWord (cut q w) (cut (exitBit q w) (F q w)) := by
  cases q <;> cases w with
  | nil => obtain ⟨_,_,_,h,_⟩ := h; contradiction
  | cons x xs => exact h.go

theorem avoids (x y' : Letter) (ok : ∀ c, c ≠ x → y' ∉ prod c) (xs : Word) (q : Bool)
    (hx : x ∉ xs) : y' ∉ F q xs := by
  induction xs generalizing q with
  | nil => simp [F]
  | cons c r ih =>
    have hs := ok c (by intro h; apply hx; simp [h])
    rw [consF]
    cases q <;> simp [hs,ih _ (by intro h; apply hx; simp [h])]

def Front (w : Word) := ∃ (h i : Fin 3) (r : Word), w = cell h.val ++ (cell i.val ++ r)

theorem Front.start {w} (hw : Front w) (u : Bool) : Start (cut u w) := by
  obtain ⟨h,i,r,rfl⟩ := hw
  unfold cell C
  cases u <;> exact ⟨A,_,_,rfl,by decide,.inl (by decide)⟩


theorem plain {w : Word} (h : A ∉ w) (u : Bool) : quietWord (cut u w) := by
  have g : A ∉ cut u w := by
    cases u <;> cases w <;> simp_all [cut]
  unfold quietWord decode
  split
  · next hh => exact (g (List.mem_of_mem_head? hh.1)).elim
  · rfl

theorem plainStart {w : Word} (u : Bool) (h : A ∉ w)
    (hd : ∃ x s r, cut u w = x::s::r ∧ prod x ≠ []) : Start (cut u w) := by
  obtain ⟨x,s,r,he,hx⟩ := hd
  refine ⟨x,s,r,he,hx,.inr ?_⟩
  cases u <;> cases w <;> simp_all [cut]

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

theorem physical {u p k w j out} (tr : Triple u p k w p k j out)
    (front : Front w) (clean : d ∉ w ∧ G ∉ w) :
    Move quietWord (cut u w) (cut j out) := by
  have fst := sweep (front.start u)
  have hA := avoids G A (by intro c; cases c <;> decide) w u clean.2
  have hG := avoids d G (by intro c; cases c <;> decide) w u clean.1
  have hA' := avoids G A (by intro c; cases c <;> decide) _ p hG
  have snd : Start (cut p (F u w)) := by
    apply plainStart _ hA
    obtain ⟨h,i,r,rfl⟩ := front
    rw [splitF,clock_first h]
    cases p <;> exact ⟨_,_,_,rfl,by decide⟩
  have third : Start (cut k (F p (F u w))) := by
    apply plainStart _ hA'
    obtain ⟨h,i,r,rfl⟩ := front
    rw [splitF,splitF _ (cell i.val),splitF p,splitF _ (F _ (cell i.val)),clock_first h,clock_first i]
    generalize exitBit u (cell h.val) = q
    generalize exitBit p (prod A ++ List.replicate (4 * bit u) y) = l
    rw [← clock_first ⟨0,by decide⟩ u,← clock_first ⟨0,by decide⟩ q]
    change ∃ x s r', cut k (F p (F u C) ++ (F l (F q C) ++ _)) = x::s::r' ∧ prod x ≠ []
    rw [clock_second,clock_second]
    cases p <;> cases k <;> cases u <;> cases l <;> exact ⟨_,_,_,rfl,by decide⟩
  have s2 := sweep snd
  have s3 := sweep third
  rw [tr.c] at fst
  rw [tr.mid] at s2
  rw [tr.last,tr.result] at s3
  exact (fst.join (plain hA _) s2).join (plain hA' _) s3
end Tag10
