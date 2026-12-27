module

public import Tag8.Bank

@[expose] public section

namespace Tag8
open Eight Eight.Letter
open Tag9 (valuation valuation_spec)

theorem scan_tiles (m n : Nat) (rest : Word) :
    scan m (tiles n ++ rest) = scan (m+5*n) rest := by
  induction n generalizing m with
  | zero => simp [tiles]
  | succ n ih =>
    rw [tiles,List.append_assoc]
    change scan (m+5) (tiles n ++ rest) = _
    rw [ih,show m+5+5*n = m+5*(n+1) by omega]

theorem scan_band (l : Line) {i j : Nat} (h : i < j) (n : Nat) (r : Word) :
    scan n (band l i j ++ r) = (if n=0 then [] else [n]) ++ scan 0 r := by
  unfold band
  generalize eq : j-i = k
  induction k generalizing i n with
  | zero => omega
  | succ k ih =>
    rw [strip,List.append_assoc]
    have hd (b : Bool) (w : Word) :
        scan n (cell (bit b) ++ w) = (if n=0 then [] else [n]) ++ scan 0 w := by
      cases b <;> rfl
    rw [hd]
    cases k with
    | zero => rfl
    | succ k => rw [ih (i:=i+1) (by omega) 0 (by omega)]; rfl

theorem scan_body {ι : Type} {L i : Nat} {gap : ι → Nat} (l : Line) (x : ι → Nat)
    {xs : List ι} (h : Ordered L gap i xs) (lt : i < L) (n : Nat) :
    scan n (body L gap l (input x) i xs) =
      (if n=0 then [] else [n]) ++ xs.map (fun j => 5*2^(x j)) := by
  induction xs generalizing i n with
  | nil => simpa [scan,body] using scan_band l lt n []
  | cons j js ih =>
    rw [body,scan_band l (h.before j (by simp)),input,block,scan_tiles,
      ih h.tail (h.below j (by simp))]
    have := Nat.two_pow_pos (x j)
    simp [show 5*2^(x j) ≠ 0 by omega]

theorem marker_read {w : Word} (starts : ∃ r, w = D :: r) (clean : clear w)
    (x y : Nat) (rs : List Nat) (hs : scan 0 w = x :: y :: rs) :
    decode (cut true (block 2 ++ w)) = readValue x y rs := by
  obtain ⟨r,rfl⟩ := starts
  have eq : cut true (block 2 ++ (D::r)) = marker ++ r := rfl
  have ok : clear (marker ++ r) := by
    have h := (block_clear 2).cat clean
    rw [← eq]
    exact List.any_eq_false.mpr (fun c hc => List.any_eq_false.mp h c (cut_mem hc))
  change scan 0 r = _ at hs
  rw [eq,decode,ite_eq_left ⟨List.take_left,ok⟩,List.drop_left,hs]

/-- The value represented by an output counter, before any packing convention. -/
def answer (H : Nat) := valuation (H+2) (H+2)

theorem answer_packed {H r m : Nat} (packed : H+2 = 2^r*(2*m+1)) :
    answer H = r := by
  have bound : r < 2^r * (2*m+1) := Nat.lt_of_lt_of_le (Nat.lt_two_pow_self (n:=r))
    (Nat.le_mul_of_pos_right _ (by omega))
  rw [answer,packed]
  exact valuation_spec _ _ _ bound

theorem read_counter (H : Nat) {rest : List Nat}
    (size : 2 ≤ rest.length) (even : rest.length%2=0) (zeros : rest.all (· == 10) = true) :
    readValue (5*2^(7+8*H)) (5*2^(7+8*H)) rest = some (answer H) := by
  simp [readValue,answer,Nat.log2_two_pow,size,even,zeros,show 7+8*H-7 = 8*H by omega]

theorem twins_length {α : Type} (xs : List α) : (twins xs).length = 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change ((a,false)::(a,true)::twins xs).length = _
    rw [List.length_cons,List.length_cons,List.length_cons,ih];omega

theorem readout {α : Type} [DecidableEq α] (U : Bank α) (B : Device (Copy α))
    (keys : B.keys = U.keys) (l : Line) (H : Nat) :
    decode (cut true (B.queue l 2 (U.target H))) = some (answer H) := by
  let j := (U.out,false)
  have first := B.ordered.before j (B.full j)
  have len := B.ordered.below j (B.full j)
  have sc := scan_body l (U.target H) B.ordered (Nat.lt_trans first len) 0
  have k : B.keys = j::(U.out,true)::twins U.others := keys
  rw [k,List.map_cons,List.map_cons] at sc
  let f := fun i => 5*2^(U.target H i)
  have ev : ((twins U.others).map f).all (· == 10) = true := by
    apply List.all_eq_true.mpr
    intro n hn
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hn
    have ne : i.1 ≠ U.out := fun e => U.out_free (e ▸ (in_twins i U.others).mp hi)
    simp [f,Bank.target,ne]
  have hx : U.target H j = 7+8*H := by simp [j,Bank.target]
  have hy : U.target H (U.out,true) = 7+8*H := by simp [Bank.target]
  rw [hx,hy] at sc
  unfold Device.queue
  rw [k]
  refine Eq.trans (marker_read ?_ (body_clear ..) _ _ _ sc) ?_
  · rw [body,band,Nat.sub_zero,show B.gap j=B.gap j-1+1 by omega,strip]
    exact ⟨_,rfl⟩
  · apply read_counter _ _ _ ev
    all_goals simp [twins_length,Bank.others] <;> omega

end Tag8
