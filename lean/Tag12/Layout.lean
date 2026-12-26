import Tag12.Physical
namespace Tag12
open SixSymbol (Table Mask differences maskXor zeroMask periodMask adjust File)
open Sym

inductive Idx (α : Type)
  | mark | reg (ix : α) | aux | fin
  deriving DecidableEq
open Idx
variable {α : Type} {r : Nat}
abbrev Row (α : Type) := Idx α → Bool
abbrev Values (α : Type) := File (Idx α)
abbrev Script (α : Type) (r : Nat) := Idx α → Table r

-- Only the front clock and the separators before O and Y must be
-- nonempty. The output register is the one immediately before aux.
def needed : List (Idx α) → Bool
  | mark :: _ | aux :: _ | reg _ :: aux :: _ => true
  | _ => false

structure Memory (l f : Table r) where
  val : List Bool
  zero : ∀ t, differences val.length (periodMask r (maskXor l f)) t = false

def clk (tm : Int) (l f : Table r) (ss : Memory l f) :=
  dial (periodMask r (maskXor l f)) tm false ss.val

def tick {l f : Table r} (k u : Bool) (ss : Memory l f) : Memory l f :=
  ⟨advance k u ss.val,by rw [advance_length]; exact ss.zero⟩

theorem clk_step (tm : Int) (l f : Table r) (ss : Memory l f) (u p k : Bool) :
    Triple (u ^^ periodMask r l tm) p k (clk tm l f ss) (u ^^ periodMask r f tm) p
      (dial (periodMask r (maskXor l f)) (tm+1) (kill p k) (tick k (u ^^ periodMask r l tm) ss).val) := by
  have h := dial_step _ tm _ ss.zero (u ^^ periodMask r l tm) p k
  have hx : periodMask r (maskXor l f) tm = (periodMask r l tm ^^ periodMask r f tm) := rfl
  rw [hx, ← Bool.xor_assoc, Bool.xor_assoc u, Bool.xor_self, Bool.xor_false] at h
  exact h

-- The final T register is implicit.
inductive Fits (m : Script α r) (tm : Int) (x : Values α) :
    Table r → List (Idx α) → Word → Prop
  | last (l : Table r) (ss : Memory l (m fin)) :
    Fits m tm x l [] (clk tm l (m fin) ss ++ counter (x fin))
  | next {j js tail} (l : Table r) (ss : Memory l (m j))
      (keep : needed (j::js) = true → 0 < ss.val.length) (h : Fits m tm x (m j) js tail) :
    Fits m tm x l (j::js) ((clk tm l (m j) ss ++ counter (x j)) ++ tail)

variable {m : Script α r} {tm : Int} {x : Values α} {l : Table r} {js : List (Idx α)} {w : Word}

theorem Fits.front (h : Fits m tm x l js w) (need : needed js = true) : Front w := by
  cases h with
  | last => contradiction
  | next _ ss keep _ =>
    have hn := keep need
    obtain ⟨_ | ⟨bit,bits⟩,hs⟩ := ss
    · contradiction
    · unfold clk
      rw [dial,List.append_assoc,List.append_assoc,List.append_assoc]
      exact ⟨bit,_,rfl⟩

theorem Fits.back (h : Fits m tm x l js w) : Back w := by
  induction h with
  | last l ss => exact ⟨_,_,rfl⟩
  | next _ _ _ _ ih =>
    obtain ⟨r',n,rfl⟩ := ih
    exact ⟨_,n,(List.append_assoc ..).symm⟩

def fire (x : Values α) (s : Row α) (j : Idx α) : Bool := s j && (x j == 0)
def inputP (x : Values α) (s : Row α) (k : Bool) (js : List (Idx α)) :=
  if js.any (fire x s) then false else k

theorem Fits.live (h : Fits m tm x l js w) (u k : Bool) (s : Row α)
    (sign : ∀ j, (u ^^ periodMask r (m j) tm) = s j)
    (once : ∀ a1 ∈ js, ∀ a2 ∈ js, fire x s a1 = true → fire x s a2 = true → a1 = a2)
    (nodup : js.Nodup) (nofin : fire x s fin = false)
    (carry : ∀ j ∈ js, fire x s j = true → k = true) :
    ∃ w', Fits m (tm+1) (fun j => adjust (x j) (s j)) l js w' ∧
      Triple (u ^^ periodMask r l tm) (inputP x s k js) k w (s fin) k w' := by
  have clock (l' : Table r) (j : Idx α) (ss : Memory l' (m j)) (q : Bool) (hq : kill q k = false) :
      Triple (u ^^ periodMask r l' tm) q k (clk tm l' (m j) ss) (s j) q
        (clk (tm+1) l' (m j) (tick k (u ^^ periodMask r l' tm) ss)) := by
    have a1 := clk_step tm l' (m j) ss u q k
    rw [sign,hq] at a1
    exact a1
  have kk : kill k k = false := by cases k <;> rfl
  induction h with
  | last l' ss =>
    have f := nofin
    simp [fire] at f
    exact ⟨_, .last l' _, (clock l' fin ss k kk).cat (update_counter _ _ _ _ kk f)⟩
  | @next j rest tail l' ss keep h ih =>
    obtain ⟨nd,nd'⟩ := List.nodup_cons.mp nodup
    obtain ⟨w',hw',ht⟩ := ih
      (fun a1 h1 a2 h2 => once a1 (by simp [h1]) a2 (by simp [h2])) nd'
      (fun a1 h1 => carry a1 (by simp [h1]))
    let q := inputP x s k (j::rest)
    have hq : kill q k = false := by
      unfold q inputP
      split
      · rfl
      · exact kk
    have hc : Triple (s j) q k (counter (x j)) (s j) (inputP x s k rest)
        (counter (adjust (x j) (s j))) := by
      cases hj : fire x s j with
      | false =>
        have eq : inputP x s k rest = q := by simp [q,inputP,hj]
        rw [eq]
        simp [fire] at hj
        exact update_counter _ _ _ _ hq hj
      | true =>
        have hu := carry j (by simp) hj
        have hn : rest.any (fire x s) = false := by
          apply Bool.eq_false_iff.mpr
          intro hh
          obtain ⟨a1,h1,h2⟩ := List.any_eq_true.mp hh
          exact nd ((once a1 (by simp [h1]) j (by simp) h2 hj) ▸ h1)
        have eq : q = false := by simp [q,inputP,hj]
        have er : inputP x s k rest = true := by simp [inputP,hn,hu]
        simp [fire] at hj
        rw [eq,er,hj.1,hj.2]
        exact hit false k
    rw [sign] at ht
    have hk : needed (j::rest) = true → 0 < (tick k (u ^^ periodMask r l' tm) ss).val.length := by
      simpa [tick] using keep
    exact ⟨_,.next l' _ hk hw', ((clock l' j ss q hq).cat hc).cat ht⟩

theorem Fits.wipe (h : Fits m tm x l js w) (u : Bool)
    (allUp : ∀ j ∈ js, (u ^^ periodMask r (m j) tm) = false)
    (down : (u ^^ periodMask r (m fin) tm) = true) (hx : x fin = 0) :
    ∃ out, Triple (u ^^ periodMask r l tm) true false w true false out ∧
      (∀ c ∈ out, c = e) ∧ ∀ q, exitBit (q ^^ periodMask r l (tm+1)) out =
         (q ^^ periodMask r (m fin) (tm+1)) := by
  have aux (l' f : Table r) (ss : Memory l' f) :
      ∃ out, Triple (u ^^ periodMask r l' tm) true false (clk tm l' f ss)
          (u ^^ periodMask r f tm) true out ∧ (∀ c ∈ out, c = e) ∧
          ∀ q, exitBit (q ^^ periodMask r l' (tm+1)) out = (q ^^ periodMask r f (tm+1)) := by
    refine ⟨_, clk_step tm l' f ss u true false, (dial_ghost _ _ _ false).2, ?_⟩
    intro q
    exact (dial_ghost _ _ _ _).1.trans
      (clk_step (tm+1) l' f (tick false (u ^^ periodMask r l' tm) ss) q false false).c
  induction h with
  | last l' ss =>
    obtain ⟨out,ht,hs,he⟩ := aux l' (m fin) ss
    rw [down] at ht
    rw [hx]
    exact ⟨out ++ [],ht.cat (hit true false),by simpa using hs,by simpa using he⟩
  | @next j rest tail l' ss _ _ ih =>
    obtain ⟨out,ht,hs,he⟩ := aux l' (m j) ss
    obtain ⟨v',hv,hs',he'⟩ := ih (fun i' hi => allUp i' (by simp [hi]))
    have eq := allUp j (by simp)
    rw [eq] at ht hv
    have ch : Triple false true false (counter (x j)) false true [] := plus _ true false
    refine ⟨_,(ht.cat ch).cat hv,?_,?_⟩
    · simpa only [List.append_nil,List.mem_append] using
        (show ∀ c, c ∈ out ∨ c ∈ v' → c = e from fun c hc => hc.elim (hs c) (hs' c))
    · intro q; rw [List.append_nil,exit_append,he,he']

theorem unary_odd (w : Word) (h : ∀ c ∈ w, c = e) (odd : exitBit false w = true) :
    ∃ n, w = List.replicate (2*n+1) e := by
  match w with
  | [] => contradiction
  | [x'] => rw [h x' (by simp)]; exact ⟨0,rfl⟩
  | c::s::rest =>
    obtain ⟨n,hn⟩ := unary_odd rest (fun c hc => h c (by simp [hc])) odd
    refine ⟨n+1,?_⟩
    rw [h c (by simp),h s (by simp),hn,show 2*(n+1)+1 = 2*n+1+1+1 by omega]
    simp only [List.replicate_succ]

end Tag12
