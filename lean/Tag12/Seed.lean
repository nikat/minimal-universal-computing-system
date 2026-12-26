import Tag12.Layout

namespace Tag12
open Sym Idx
open SixSymbol (Mask Table periodMask maskXor differences delta past adjacent)
variable {α : Type} {r : Nat}

-- Read a triangle of backward differences at time -1. Each row is
-- computed from the previous list, without evaluating a tree of XORs.
theorem adjacent_past (m : Mask) (t : Int) (n : Nat) :
    adjacent (past m t (n+1)) = past (delta m) t n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => exact congrArg ((delta m t) :: ·) (ih (t-1))

def depth : Nat → List Bool → Nat
  | 0, _ => 0
  | n+1, bits =>
    let d := depth n (adjacent bits)
    if d = 0 ∧ bits.headD false = false then 0 else d+1

-- A zero derivative and one zero sample force the whole stream to vanish.
theorem constant_zero (m : Mask) (h : ∀ t, delta m t = false) (sample : m (-1) = false) :
    ∀ t, m t = false := by
  have step (t : Int) : m t = m (t-1) := by
    have eq := h t
    unfold delta at eq
    simpa using eq
  intro t
  cases t with
  | ofNat n =>
    induction n with
    | zero => exact (step 0).trans sample
    | succ n ih =>
      change m ((↑n : Int) + 1) = false
      rw [step,Int.add_sub_cancel]; exact ih
  | negSucc n =>
    induction n with
    | zero => exact sample
    | succ n ih => exact (step (Int.negSucc n)).symm.trans ih

theorem depth_ok (n : Nat) (m : Mask) (hz : ∀ t, differences n m t = false) :
    ∀ t, differences (depth n (past m (-1) n)) m t = false := by
  induction n generalizing m with
  | zero => exact hz
  | succ n ih =>
    have inner := ih (delta m) hz
    rw [depth,adjacent_past]
    split
    · next h =>
      rw [h.1] at inner
      exact constant_zero m inner h.2
    · exact inner

-- Before retaining mandatory separators, this is the least possible
-- order of a vanishing difference, given a full-depth bound.
theorem depth_min (n : Nat) (m : Mask) (k : Nat) (hk : ∀ t, differences k m t = false) :
    depth n (past m (-1) n) ≤ k := by
  induction n generalizing m k with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [depth,adjacent_past]
    cases k with
    | zero =>
      have hz : ∀ t, m t = false := hk
      have inner := ih (delta m) 0 (by simp [differences,delta,hz])
      simp [Nat.eq_zero_of_le_zero inner,past,hz]
    | succ k =>
      have inner := ih (delta m) k hk
      split <;> omega

def mask (l f : Table r) := periodMask r (maskXor l f)

theorem full_depth (l f : Table r) : ∀ t, differences (2^r) (mask l f) t = false := by
  have per (j : Int) : mask l f (j - (↑(2^r : Nat) : Int)) = mask l f j := by
    unfold mask periodMask
    congr 2
    rw [Int.sub_emod]
    simp
  intro t
  push_cast at per
  rw [SixSymbol.differences_pow]
  push_cast
  simp [per]

def clockSize (short keep : Bool) (l f : Table r) :=
  let d := if short then depth (2^r) (past (mask l f) (-1) (2^r)) else 2^r
  if keep ∧ d = 0 then 1 else d

theorem size_pos (short : Bool) (l f : Table r) : 0 < clockSize short true l f := by
  unfold clockSize
  simp only [true_and]
  generalize (if short then _ else _) = d
  split <;> omega

theorem size_ok (short keep : Bool) (l f : Table r) :
    ∀ t, differences (clockSize short keep l f) (mask l f) t = false := by
  have full := full_depth l f
  let d := if short then depth (2^r) (past (mask l f) (-1) (2^r)) else 2^r
  have hd : ∀ t, differences d (mask l f) t = false := by
    unfold d
    split
    · exact depth_ok _ _ full
    · exact full
  change ∀ t, differences (if keep ∧ d = 0 then 1 else d) (mask l f) t = false
  split
  · next h =>
    rw [h.2] at hd
    intro t
    have hz : ∀ j, mask l f j = false := hd
    simp [differences,delta,hz]
  · exact hd

-- Build a list of preimage letters. Expanding each by prod gives the
-- virtual initial word, before the leading cut.
def clockCode : Nat → List Bool → Word → Word
  | 0, _, tail => tail
  | n+1, bits, tail =>
    G :: clockCode n (adjacent bits) (if bits.headD false then z::H::tail else H::tail)

theorem clockCode_eq (n : Nat) (f : Mask) (tail : Word) :
    (clockCode n (past f (-1) n) tail).flatMap prod =
    dial f 0 false (List.replicate n false) ++ tail.flatMap prod := by
  induction n generalizing f tail with
  | zero => rfl
  | succ n ih =>
    rw [clockCode,adjacent_past,List.flatMap_cons,ih,List.replicate_succ,dial]
    simp only [past,List.headD_cons,faceD,faceI,Bool.false_eq_true,if_false,Bool.false_xor,
      show (0-1 : Int) = -1 by rfl,List.append_assoc]
    by_cases hb : f (-1) = true
    · simp only [hb,if_true]; rfl
    · simp only [Bool.eq_false_iff.mpr hb, Bool.false_eq_true,if_false]; rfl

def initialClock (short keep : Bool) (l f : Table r) :=
  let n := clockSize short keep l f
  clockCode n (past (mask l f) (-1) n) []

def initialMemory (short keep : Bool) (l f : Table r) : Memory l f :=
  ⟨List.replicate (clockSize short keep l f) false, by
    rw [List.length_replicate]; exact size_ok short keep l f⟩

theorem initial_eq (short keep : Bool) (l f : Table r) :
    (initialClock short keep l f).flatMap prod = clk 0 l f (initialMemory short keep l f) := by
  unfold initialClock
  rw [clockCode_eq,List.flatMap_nil,List.append_nil]
  rfl

theorem tiles_code (n : Nat) : (List.replicate n t).flatMap prod = tiles n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,List.flatMap_cons,ih]; rfl

def seed (short : Bool) (m : Script α r) (x : Values α) (l : Table r) : List (Idx α) → Word
  | [] => initialClock short false l (m fin) ++ List.replicate (2^x fin) t
  | j::js => (initialClock short (needed (j::js)) l (m j) ++ List.replicate (2^x j) t) ++
      seed short m x (m j) js

theorem seed_fits (short : Bool) (m : Script α r) (x : Values α) (l : Table r) (js) :
    Fits m 0 x l js ((seed short m x l js).flatMap prod) := by
  induction js generalizing l with
  | nil =>
    rw [seed,List.flatMap_append,initial_eq,tiles_code]
    exact .last _ _
  | cons j js ih =>
    rw [seed,List.flatMap_append,List.flatMap_append,initial_eq,tiles_code]
    refine .next _ _ ?_ (ih _)
    intro hk
    simp only [initialMemory,List.length_replicate,hk]
    exact size_pos ..

theorem seed_head (short : Bool) (m : Script α r) (x : Values α) (l : Table r)
    (js : List (Idx α)) (need : needed js = true) :
    ∃ v, seed short m x l js = G :: v := by
  cases js with
  | nil => contradiction
  | cons j js =>
    rw [seed,need,initialClock]
    have hp := size_pos short l (m j)
    cases he : clockSize short true l (m j) with
    | zero => omega
    | succ n => exact ⟨_,rfl⟩

theorem seed_last (short : Bool) (m : Script α r) (x : Values α) (l : Table r) (js) :
    ∃ v, seed short m x l js = v ++ [t] := by
  induction js generalizing l with
  | nil =>
    rw [seed,← Nat.sub_add_cancel (Nat.two_pow_pos (x fin)),List.replicate_succ',← List.append_assoc]
    exact ⟨_,rfl⟩
  | cons j js ih =>
    obtain ⟨v,hv⟩ := ih (m j)
    rw [seed,hv,← List.append_assoc]
    exact ⟨_,rfl⟩

-- Interleave inert partners, omitting the last. The last t pairs with
-- the first letter produced by G, which implements the initial cut.
def pack : Word → Word
  | [] => []
  | [x] => [x]
  | x::s::rest => x::e::pack (s::rest)

theorem unpack (xs : Word) :
    F false (pack xs) = xs.flatMap prod ∧ (xs ≠ [] → exitBit false (pack xs) = true) := by
  match xs with
  | [] => exact ⟨rfl,by simp⟩
  | [x] => exact ⟨by simp [pack,F],fun _ => rfl⟩
  | x::s::rest =>
    have h := unpack (s::rest)
    rw [pack,F,List.flatMap_cons,h.1]
    exact ⟨rfl,fun _ => h.2 (by simp)⟩

theorem pack_ends (xs : Word) : Ends (pack (xs ++ [t])) := by
  induction xs with
  | nil => exact ⟨[],t,rfl,rfl⟩
  | cons x xs ih =>
    have he : pack ((x::xs) ++ [t]) = [x,e] ++ pack (xs ++ [t]) := by cases xs <;> rfl
    rw [he]
    exact ih.add _

theorem boot {xs : Word} (head : ∃ v, xs = G::v) (last : ∃ v, xs = v ++ [t]) :
    Walk Hidden (pack xs) (cut true (xs.flatMap prod)) := by
  have ends : Ends (pack xs) := by
    obtain ⟨v,rfl⟩ := last
    exact pack_ends v
  obtain ⟨_ | ⟨s,r⟩,rfl⟩ := head
  · obtain ⟨v,h⟩ := last
    cases v <;> simp at h
  · have early : Early (pack (G::s::r)) := .inl (by decide)
    have h := pending (pack (G::s::r)) [] (.inr (.inl early)) (.inr (fun _ => ends))
    simpa only [List.append_nil,List.nil_append,(unpack _).1,(unpack (G::s::r)).2 (by simp)] using h

end Tag12
