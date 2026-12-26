import Tag12.Basic
import Std

namespace Tag12
open Sym

def step : Word → Option Word
 | x :: _ :: xs => some (xs ++ prod x)
 | _ => none

def exitBit : Bool → Word → Bool
 | q, [] => q
 | q, _ :: xs => exitBit (!q) xs

def cut (q : Bool) (w : Word) := if q then w.tail else w

theorem exit_append (q : Bool) (x z' : Word) :
    exitBit q (x ++ z') = exitBit (exitBit q x) z' := by
  induction x generalizing q with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem consF (q : Bool) (x : Sym) (xs : Word) :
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

def foreignLetter : Sym → Bool
 | .i | .d | .H | .G | .b | .t => true
 | _ => false
def Hidden (w : Word) := ∃ c ∈ w, foreignLetter c = true
def Ends (w : Word) := ∃ r c, foreignLetter c = true ∧ w = r ++ [c]

theorem Ends.add (w : Word) {v' : Word} (h : Ends v') : Ends (w ++ v') := by
  obtain ⟨r,c,hc,rfl⟩ := h
  exact ⟨w++r,c,hc,(List.append_assoc ..).symm⟩

theorem Ends.tail {x xs} (h : Ends (x::xs)) (hx : xs ≠ []) : Ends xs := by
  obtain ⟨r,c,hc,he⟩ := h
  cases r with
  | nil => simp at he; exact (hx he.2).elim
  | cons _ r => exact ⟨r,c,hc,(List.cons.inj he).2⟩

theorem Ends.hidden {w} (h : Ends w) : Hidden w := by
  obtain ⟨r,c,hc,rfl⟩ := h
  exact ⟨c,by simp,hc⟩

theorem Hidden.add {w} (h : Hidden w) (x : Word) : Hidden (w ++ x) := by
  obtain ⟨c,hc,hf⟩ := h
  exact ⟨c,List.mem_append_left _ hc,hf⟩

theorem Hidden.pre {w} (h : Hidden w) (x : Word) : Hidden (x ++ w) := by
  obtain ⟨c,hc,hf⟩ := h
  exact ⟨c,List.mem_append_right _ hc,hf⟩

-- Some complete pair already produces a letter before any odd singleton.
-- The first pair alone need not do so for the third sweep of Tag12.
def Early : Word → Prop
  | x :: _ :: xs => prod x ≠ [] ∨ Early xs
  | _ => False

theorem Early.append {w : Word} (h : Early w) (v : Word) : Early (w ++ v) := by
  match w with
  | [] | [_] => contradiction
  | _ :: _ :: xs => exact Or.imp_right (fun hx : Early xs => hx.append v) h

-- The last unpaired old symbol must borrow a letter from accumulated output.
theorem pending (xs acc : Word)
    (safe : acc ≠ [] ∨ Early xs ∨ exitBit false xs = false)
    (mask : Hidden acc ∨ (xs ≠ [] → Ends xs)) :
    Walk Hidden (xs ++ acc) (cut (exitBit false xs) (acc ++ F false xs)) := by
  match xs with
  | [] => simpa [F,cut,exitBit] using (Walk.refl acc : Walk Hidden acc acc)
  | [x] =>
    have h : Hidden ([x] ++ acc) := mask.elim (fun f => f.pre _) (fun f => (f (by simp)).hidden.add _)
    cases acc with
    | nil => simp [Early,exitBit] at safe
    | cons s rest => exact .push h rfl (.refl _)
  | x :: s :: rest =>
    have h : Hidden ((x::s::rest) ++ acc) :=
      mask.elim (fun f => f.pre _) (fun f => (f (by simp)).hidden.add _)
    refine .push h rfl ?_
    change Walk Hidden ((rest ++ acc) ++ prod x) _
    have q := pending rest (acc ++ prod x)
      (by
        rw [Early] at safe
        rcases safe with ha | (hx | hr) | ev
        · left; simp [ha]
        · left; simp [hx]
        · exact .inr (.inl hr)
        · exact .inr (.inr ev))
      (mask.imp (fun f => f.add _) (fun f ne => ((f (by simp)).tail (by simp)).tail ne))
    simpa only [exitBit,Bool.not_false,Bool.not_true,F,List.append_assoc] using q

theorem start {x s : Sym} {r : Word}
    (safe : prod x ≠ [])
    (mask : Hidden (prod x) ∨ Ends (x::s::r)) :
    Move Hidden (x::s::r) (cut (exitBit false (x::s::r)) (F false (x::s::r))) :=
  ⟨_, rfl, pending r (prod x) (.inl safe) (mask.imp_right (fun h ne => (h.tail (by simp)).tail ne))⟩

theorem erase (ok : Word → Prop) (he : ∀ j, ok (List.replicate j e)) (n : Nat) :
    Walk ok (List.replicate (2*n+1) e) [e] := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    rw [show 2*(n+1)+1 = 2*n+1+1+1 by omega,List.replicate_succ,List.replicate_succ]
    exact .push (by simpa only [List.replicate_succ] using he (2*n+1+1+1)) (by simp [step,prod]) ih
end Tag12
