module
public import Tag7.Kill
public import Tag7.Execution

@[expose] public section
namespace Tag7
open Seven Seven.Letter

def phase (j : Nat) := decide (0 < j)
def par (t : Int) := decide (t%2=1)
theorem par_next (t) : par (t+1) = !par t := by
  unfold par
  by_cases h : t%2=1
  · simp [h,show (t+1)%2≠1 by omega]
  · simp [h,show (t+1)%2=1 by omega]

/-- The exponent has already been credited for the update that
started the intermediate block. -/
def mid (prev : Bool) (n : Nat) := F (!prev) (block (shift n (!prev)))

def rows (t prev : Bool) (x : Levels) : Blocks :=
  fun j => if t=phase j then mid prev (x j) else block (x j)

theorem rows_bare (t prev : Bool) (x : Levels) (j : Nat) : Bare (rows t prev x j) := by
  unfold rows
  split
  · exact (bare_block _).proj _
  · exact bare_block _

theorem scan_tiles (m n : Nat) (rest : Word) :
    scan m (tiles n ++ rest) = scan (m+5*n) rest := by
  induction n generalizing m with
  | zero => simp [tiles]
  | succ n ih =>
    rw [tiles,List.append_assoc]
    change scan (m+5) (tiles n ++ rest) = _
    rw [ih,show m+5+5*n = m+5*(n+1) by omega]

theorem scan_erasers (n : Nat) (r : Word) :
    scan 0 (List.replicate n e ++ r) = scan 0 r := by
  exact scan_ignore _ _ (by simp)

theorem scan_band (l : Padding) {i j : Nat} (h : i < j) (n : Nat) (r : Word) :
    scan n (band l i j ++ r) = (if n=0 then [] else [n]) ++ scan 0 r := by
  unfold band
  generalize eq : j-i = k
  induction k generalizing i n with
  | zero => omega
  | succ k ih =>
    rw [strip,List.append_assoc,cell,List.append_assoc]
    change (if n=0 then [] else [n]) ++ scan 0 (List.replicate _ e ++ _) = _
    rw [scan_erasers]
    cases k with
    | zero => rfl
    | succ k => rw [ih (i:=i+1) (by omega) 0 (by omega)]; rfl

def counts (x : Levels) (s n : Nat) := (List.range' s n).map (fun j => 5*2^(x j))

theorem scan_rack {L i s n : Nat} (l : Padding) (prev : Bool) (x : Levels)
    (hs : 0<s) (lo : i < gap s) (fit : gap (s+n) < L) (m : Nat) :
    scan m (rack L l (rows false prev x) i s n) =
      (if m=0 then [] else [m]) ++ counts x s n := by
  induction n generalizing i s m with
  | zero =>
    rw [Nat.add_zero] at fit
    simpa [scan,counts,rack] using scan_band l (Nat.lt_trans lo fit) m []
  | succ n ih =>
    have eg : rows false prev x s = block (x s) := by simp [rows,phase,hs]
    rw [rack,scan_band l lo,eg,block,scan_tiles,ih (s:=s+1) (by omega) (gap_lt (by omega))
      (by rw [show s+1+n=s+(n+1) by omega];exact fit),Nat.zero_add,ite_eq_right
        (show 5*2^(x s)≠0 by have := Nat.two_pow_pos (x s);omega)]
    rfl

namespace Device
variable (B : Device)

def formatRows (l : Padding) (t prev : Bool) (x : Levels) :=
  rack B.L l (rows t prev x) 0 0 B.N

theorem begins (l t prev x) : ∃ w, B.formatRows l t prev x = C++w :=
  rack_start _ _ (gap_pos 0) (by rw [Nat.zero_add];exact B.long)

theorem scan_even (l prev x) (cutAt : Bool) :
    scan 0 (cut cutAt (B.formatRows l false prev x)) = counts x 1 (B.N-1) := by
  have eq : scan 0 (cut cutAt (B.formatRows l false prev x)) =
      scan 0 (B.formatRows l false prev x) := by
    obtain ⟨w,hw⟩ := B.begins l false prev x
    rw [hw]; cases cutAt <;> rfl
  rw [eq]
  have := B.size
  rw [formatRows]
  conv => lhs; arg 2;arg 6;rw [show B.N=B.N-1+1 by omega]
  rw [rack,scan_ignore _ _ (clock_silent _ _ _),scan_ignore _ _ (show
       a ∉ rows false prev x 0 from mid_no_a _ _),
      scan_rack l prev x (by omega) (gap_lt (by omega)) (by rw [show 0+1+(B.N-1)=B.N by omega];exact B.long)]
  rfl

theorem quiet_odd (l prev x) (u : Bool) :
    quietWord (cut u (B.formatRows l true prev x)) := by
  apply few
  have hs : (scan 0 (B.formatRows l true prev x)).length < 3 := by
    apply oneRow _ _ (rows_bare _ _ _ _).1
    intro j hj _
    rw [rows,phase,decide_eq_true hj,ite_eq_left rfl]
    exact mid_no_a _ _
  obtain ⟨w,hw⟩ := B.begins l true prev x
  rw [hw] at hs ⊢
  cases u <;> exact hs

end Device
end Tag7
