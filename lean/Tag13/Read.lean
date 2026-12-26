import Tag13.Period
namespace Tag13
open Idx
open Sym
open SixSymbol (Table Memory File biased zeroMask)

def emit (n : Nat) : List Nat := if n = 0 then [] else [n]
def scan : Nat → Word → List Nat
  | _, [] => []
  | n, .a :: rest => scan (n+1) rest
  | n, .D :: rest | n, .I :: rest => emit n ++ scan 0 rest
  | n, _ :: rest => scan n rest

def value (x z : Nat) : Option Nat :=
  let v := (z.log2-7)/4
  if x = 2048 ∧ z = 2^(4*v+7) then some v else none

def decode (w : Word) : Option Nat :=
  if w.any foreignLetter then none else
    match scan 0 w with
    | x :: z1 :: _ => value x z1
    | _ => none

def textOK (w : Word) := w.any foreignLetter = false

theorem hidden_off {w} (h : Hidden w) : decode w = none := by
  have he : w.any foreignLetter = true := List.any_eq_true.mpr h
  simp [decode,he]

theorem empty_off (n : Nat) : decode (List.replicate n e) = none := by
  have h : scan 0 (List.replicate n e) = [] := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ];exact ih
  simp [decode,h]

theorem text_cat {w r} (h : textOK w) (g : textOK r) : textOK (w ++ r) := by
  simp [textOK,List.any_append] at *
  exact ⟨h,g⟩

def separator (w : Word) := textOK w ∧ ∀ n r, scan n (w ++ r) = emit n ++ scan 0 r
theorem sep_cat {w r} (h : separator w) (g : separator r) : separator (w ++ r) := by
  refine ⟨text_cat h.1 g.1,fun n z' => ?_⟩
  rw [List.append_assoc,h.2,g.2]
  rfl

theorem dial_sep (m : SixSymbol.Mask) (tm : Int) (x : Bool) (xs : List Bool) (u : Bool) :
    separator (cut u (dial m tm false (x::xs))) := by
  have hD (s : Bool) : separator (cut u (dCell s)) := by
    cases s <;> cases u <;> exact ⟨rfl,fun _ _ => rfl⟩
  have hI (s : Bool) : separator (iCell s) := by
    cases s <;> exact ⟨rfl,fun _ _ => rfl⟩
  induction xs generalizing m x u with
  | nil =>
    rw [dial,dial,List.append_nil]
    have eq : cut u (faceD false x ++ faceI false (x ^^ m (tm-1))) =
        cut u (dCell x) ++ iCell (x ^^ m (tm-1)) := by cases x <;> cases u <;> rfl
    rw [eq]
    exact sep_cat (hD _) (hI _)
  | cons s ss ih =>
    rw [dial]
    have eq (a1 a2 : Word) : cut u (faceD false x ++ a1 ++ a2) = cut u (dCell x) ++ a1 ++ a2 := by
      cases x <;> cases u <;> rfl
    rw [eq]
    exact sep_cat (sep_cat (hD _) (ih (SixSymbol.delta m) s false (by intros; cases ‹Bool› <;>
      exact ⟨rfl,fun _ _ => rfl⟩))) (hI _)

theorem counter_text (n : Nat) : textOK (counter n) ∧
    ∀ j r, scan j (counter n ++ r) = scan (j+2^(n+3)) r := by
  have h : ∀ k, textOK (tiles k) ∧ ∀ j r, scan j (tiles k ++ r) = scan (j+k*8) r := by
    intro k
    induction k with
    | zero => exact ⟨rfl,fun _ _ => rfl⟩
    | succ k ih =>
      refine ⟨text_cat (w:=W) rfl ih.1,fun j r => ?_⟩
      rw [tiles,List.append_assoc]
      change scan (j+8) (tiles k ++ r) = _
      rw [ih.2,show j+8+k*8 = j+(k+1)*8 by omega]
  rw [Nat.pow_add]; exact h _

variable {α : Type} {r : Nat} {m : Script α r} {tm : Int} {x : Values α}
  {l : Table r} {js : List (Idx α)} {w : Word}

theorem clk_sep (tm : Int) (l f : Table r) (ss : Memory r) (u : Bool) :
    separator (cut u (clk tm l f ss)) := by
  obtain ⟨_ | ⟨x,xs⟩,hs⟩ := ss
  · have := Nat.two_pow_pos r; simp at hs; omega
  · exact dial_sep _ _ _ _ _

theorem Fits.clean (h : Fits m tm x l js w) : textOK w := by
  have cl (l' f : Table r) (ss : Memory r) : textOK (clk tm l' f ss) :=
    (clk_sep tm l' f ss false).1
  induction h with
  | last => exact text_cat (cl ..) (counter_text _).1
  | next _ _ _ ih => exact text_cat (text_cat (cl ..) (counter_text _).1) ih

theorem Fits.starts (h : Fits m tm x l js w) (n : Nat) :
    ∃ rest, scan n w = emit n ++ rest := by
  have aux (l' f : Table r) (ss : Memory r) (s : Word) :
      scan n (clk tm l' f ss ++ s) = emit n ++ scan 0 s := (clk_sep tm l' f ss false).2 n s
  cases h with
  | last => exact ⟨_,aux ..⟩
  | next => rw [List.append_assoc,aux]; exact ⟨_,rfl⟩

theorem split_read {i' : Idx α} (h : Fits m tm x l (i'::js) w) (u : Bool) :
    ∃ tail : Word, Fits m tm x (m i') js tail ∧ textOK (cut u w) ∧
      ∀ n, scan n (cut u w) = emit n ++ scan (2^(x i'+3)) tail := by
  cases h with
  | next l' ss ht =>
    refine ⟨_,ht,?_⟩
    have eq (a1 : Word) : cut u (clk tm l (m i') ss ++ a1) = cut u (clk tm l (m i') ss) ++ a1 := by
      obtain ⟨_ | ⟨s,xs⟩,hs⟩ := ss
      · have := Nat.two_pow_pos r; simp at hs; omega
      · cases s <;> cases u <;> rfl
    rw [List.append_assoc,eq]
    have hs := clk_sep tm l (m i') ss u
    refine ⟨text_cat hs.1 (text_cat (counter_text _).1 ht.clean),fun n => ?_⟩
    rw [hs.2,(counter_text _).2,Nat.zero_add]

theorem readout {o : α} (h : Fits m tm x l (mark::reg o::js) w) (u : Bool) :
    decode (cut u w) = value (2^(x mark+3)) (2^(x (reg o)+3)) := by
  obtain ⟨w1,h1,hc,hs⟩ := split_read h u
  obtain ⟨w2,h2,_,hg⟩ := split_read h1 false
  obtain ⟨_,he⟩ := h2.starts (2^(x (reg o)+3))
  unfold textOK at hc
  simp only [cut, Bool.false_eq_true,if_false] at hg
  simp [decode,hc,hs,hg,he,emit, Nat.ne_of_gt (Nat.two_pow_pos _)]

theorem value_some (x z n : Nat) (h : value (2^(x+3)) (2^(z+3)) = some n) :
    x = 8 ∧ z = biased n := by
  unfold value at h
  simp only [Nat.log2_two_pow] at h
  split at h
  · next hh =>
    have e1 := congrArg Nat.log2 (show 2^(x+3) = 2^11 from hh.1)
    have e2 := congrArg Nat.log2 hh.2
    simp only [Nat.log2_two_pow] at e1 e2
    have := Option.some.inj h
    unfold biased; omega
  · contradiction

theorem report (n : Nat) : value (2^(8+3)) (2^(biased n+3)) = some n := by
  unfold value
  rw [Nat.log2_two_pow,show (biased n+3-7)/4 = n by unfold biased;omega,
      show biased n+3 = 4*n+7 by unfold biased;omega]
  simp

end Tag13
