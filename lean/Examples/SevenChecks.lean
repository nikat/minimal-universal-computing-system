module
public import Examples.SevenTimes

/-!
# Checkpoints for the 20-cell calculation in Section 6

Each pair (c,d) denotes c + d * 16^h. Compute the closed counts without
materialising the input. A row gives the sweep index, time, unscaled
middle exponent, front of the queue and the decoder's exact list.
-/
@[expose] public section

namespace Tag7.Compact.Checkpoints
open Seven Seven.Letter

abbrev Coeff := Nat × Nat

def eval (h : Nat) (x : Coeff) := x.1 + x.2 * 16^h

/-- Scan a fixed part of the queue, then resume with the unfinished count. -/
def part (rest : Coeff → List Coeff) : Coeff → Word → List Coeff
  | n, [] => rest n
  | n, a :: w => part rest (n.1+1,n.2) w
  | n, D :: w => (if n=(0,0) then [] else [n]) ++ part rest (0,0) w
  | n, _ :: w => part rest n w

theorem part_ok (h : Nat) (rest : Coeff → List Coeff) (tail : Word)
    (ok : ∀ n, scan (eval h n) tail = (rest n).map (eval h)) (w : Word) (n : Coeff) :
    scan (eval h n) (w ++ tail) = (part rest n w).map (eval h) := by
  induction w generalizing n with
  | nil => exact ok _
  | cons x w ih =>
    have z : eval h n = 0 ↔ n=(0,0) := by
      rcases n with ⟨c,d'⟩
      simp [eval,Nat.mul_eq_zero]
    have inc : eval h n + 1 = eval h (n.1+1,n.2) := by simp [eval];omega
    cases x <;> try exact ih n
    · simp only [List.cons_append,scan,z,part,List.map_append]
      have hi := ih (0,0)
      rw [show eval h (0,0)=0 by simp [eval]] at hi
      rw [hi]
      split <;> rfl
    · simp only [List.cons_append,scan,inc,part,ih]

def weight (t : Tail) := if t.projected.isSome then 0 else 5 * 2^t.base

theorem skip_projected {w : Word} (v : Word) (ha : a ∉ w) (hd : D ∉ w) (m : Nat) :
    scan m (w ++ v) = scan m v := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    simp only [List.mem_cons,not_or] at ha hd
    cases x <;> first | exact False.elim (ha.1 rfl) | exact False.elim (hd.1 rfl) | exact ih ha.2 hd.2

theorem middle (h : Nat) (t : Tail) (n : Coeff) :
    scan (eval h n) (t.data h ++ t.right) =
    scan (eval h (n.1,n.2 + weight t)) t.right := by
  cases hp : t.projected with
  | none =>
    simp only [Tail.data,weight,hp,Option.isSome_none, Bool.false_eq_true,↓reduceIte,block,scan_tiles]
    congr 1
    simp only [eval,Nat.pow_add,Nat.pow_mul,show 2^4=16 by rfl,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]
  | some q =>
    have ha : a ∉ t.data h := by rw [Tail.data,hp];exact mid_no_a _ _
    rw [skip_projected _ ha (t.bare h).1]
    simp [weight,hp,eval]

def counts (t : Tail) :=
  let finish := part (fun _ => [])
  part (fun n => finish (n.1,n.2+weight t) t.right) (0,0) (cut t.skip t.left)

theorem counts_ok (h : Nat) (t : Tail) :
    scan 0 (cut t.skip t.left ++ (t.data h ++ t.right)) = (counts t).map (eval h) := by
  rw [show 0 = eval h (0,0) by simp [eval]]
  unfold counts
  refine part_ok h _ _ ?_ _ (0,0)
  intro n
  rw [middle]
  have ok := part_ok h (fun _ => []) [] (fun _ => rfl) t.right (n.1,n.2+weight t)
  simpa only [List.append_nil] using ok

structure Row where
  sweeps : Nat
  time : Coeff
  base : Nat
  front : Word
  closed : List Coeff
  deriving DecidableEq

def readRow (k : Nat) : Option Row := do
  let (t,c,d') ← initial.tally k
  let l := cut t.skip t.left
  if 2 ≤ l.length ∧ d ∉ t.left ∧ G ∉ t.left ∧ d ∉ t.right ∧ G ∉ t.right then
    some ⟨k,(c,d'),t.base,l.take 2,counts t⟩
  else none

def table : List Row := [
  ⟨ 0, (   0,   0), 6, [z,z], [(0,320),(20,0),(20,0)]⟩,
  ⟨ 3, ( 464, 512), 5, [z,z], [(40,0)]⟩,
  ⟨ 6, ( 962, 944), 5, [z,D], [(0,160),(10,0),(10,0)]⟩,
  ⟨ 9, (1383,1200), 4, [z,D], [(5,0)]⟩,
  ⟨12, (1776,1252), 2, [z,z], [(0,20)]⟩,
  ⟨15, (2138,1322), 3, [e,z], []⟩,
  ⟨18, (2498,1462), 5, [e,z], [(0,160)]⟩,
  ⟨21, (2746,2022), 6, [e,z], []⟩,
  ⟨24, (2898,2230), 4, [e,z], [(0,80)]⟩,
  ⟨27, (2980,2358), 3, [e,z], []⟩,
  ⟨30, (3029,2498), 5, [e,z], []⟩,
  ⟨33, (3046,3058), 6, [e,z], []⟩ ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem checked : table.all (fun r => decide (readRow r.sweeps = some r)) = true := by
  decide +kernel

theorem coverage : table.map Row.sweeps = (List.range 12).map (3*·) := by decide

/-- Two rows start with zD, but just one of them has enough closed counts. -/
theorem candidates :
    ((table.filter (fun r => r.front == marker)).map Row.sweeps = [6,9]) ∧
    ((table.filter (fun r => r.front == marker && 3 ≤ r.closed.length)).map Row.sweeps = [6]) :=
  by decide

/-- Interpret every row on the literal queue, for any size of the input. -/
theorem exact_row (r : Row) (hr : r ∈ table) (h : Nat) :
    ∃ t c d', initial.tally r.sweeps = some (t,c,d') ∧
      t.base = r.base ∧ run (eval h r.time) (word 0 h) = some (t.view h) ∧
      Clean (t.view h) ∧ (t.view h).take 2 = r.front ∧
      scan 0 (t.view h) = r.closed.map (eval h) := by
  have ok := of_decide_eq_true (List.all_eq_true.mp checked r hr)
  unfold readRow at ok
  cases cert : initial.tally r.sweeps with
  | none => simp [cert] at ok
  | some tr =>
    obtain ⟨t,c,d'⟩ := tr
    simp only [cert,bind,Option.bind] at ok
    split at ok
    next valid =>
      simp only [Option.some.injEq] at ok
      have len : 2 ≤ (cut t.skip t.left).length := valid.1
      have clean := t.clean h ⟨valid.2.1,valid.2.2.1⟩ ⟨valid.2.2.2.1,valid.2.2.2.2⟩
      have view : t.view h = cut t.skip t.left ++ (t.data h ++ t.right) := by
        unfold Tail.view Tail.body
        generalize t.left = l at len ⊢
        cases l with
        | nil => simp [cut] at len
        | cons => cases t.skip <;> rfl
      refine ⟨t,c,d',rfl,?_,?_,?_,?_,?_⟩
      · rw [← ok]
      · have runK := initial.timed cert h
        rw [initial_view] at runK
        rw [← ok]
        exact runK
      · exact ⟨fun m => clean.1 (cut_mem m),fun m => clean.2 (cut_mem m)⟩
      · rw [view,List.take_append_of_le_length len,← ok]
      · rw [view,counts_ok,← ok]
    next => contradiction

/-- Projected words retain the exponent of the block being projected. -/
def bases : Nat → Tail → List Nat
  | 0,t => [t.base]
  | n+1,t => t.base :: bases n t.pass

set_option maxRecDepth 8192 in
theorem low_points : (bases 36 initial).min? = some 2 ∧
    ((List.range 37).filter (fun i => (bases 36 initial)[i]? == some 2)) = [12,13] := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- After twelve commands the queue has only tiles. There is no closing D. -/
theorem data_only (h : Nat) :
    let w := block (4+4*h)
    run (3062+3266*16^h) (word 0 h) = some w ∧
      Clean w ∧ w.take 2 = [e,a] ∧ scan 0 w = [] := by
  have cert : Tail.tally 36 initial = some (⟨true,[e],[],none,4⟩,3062,3266) :=
    by decide +kernel
  have steps := initial.timed cert h
  rw [initial_view] at steps
  refine ⟨?_,(bare_block _).2,?_,?_⟩
  · simpa [Tail.view,cut,Tail.body,Tail.data] using steps
  · change (tiles (2^(4+4*h))).take 2 = _
    obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.two_pow_pos (4+4*h)))
    rw [hi]
    rfl
  · simpa [block,scan] using scan_tiles 0 (2^(4+4*h)) []

#print axioms exact_row
#print axioms low_points
#print axioms data_only
end Tag7.Compact.Checkpoints
