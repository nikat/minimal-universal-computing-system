module

public import Tag8.Clock

@[expose] public section

namespace Tag8
open Eight (Word)
open Tag9 (File)

abbrev Tick := Bool × Bool

def samples {β : Type} (f : Nat → β) (t : Nat) : Nat → List β
  | 0 => []
  | k+1 => f t :: samples f (t+1) k

theorem samples_add {β : Type} (f : Nat → β) (t a b : Nat) :
    samples f t (a+b) = samples f t a ++ samples f (t+a) b := by
  induction a generalizing t with
  | zero => simp [samples]
  | succ a ih =>
    rw [Nat.succ_add,samples,samples,ih,show t+1+a=t+(a+1) by omega]
    rfl

theorem samples_at {β : Type} (f : Nat → β) (t n i : Nat) (hi : i < n) :
    (samples f t n)[i]? = some (f (t+i)) := by
  induction n generalizing t i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => rw [samples,List.getElem?_cons_succ,ih _ _ (by omega),show t+1+i=t+(i+1) by omega]

theorem samples_len {β : Type} (f : Nat → β) (t n : Nat) :
    (samples f t n).length = n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp [samples,ih]

/-- Track just one copy along a prescribed list of hits and control bits.
Only the selected copy may cross zero at an indicated pair. -/
def Track (test : Bool) : Bool → List Bool → List Tick → List Bool → Nat → Nat → Prop
  | f, [], [], [], n, m => f = false ∧ n = m
  | f, h::hs, c::cs, r::rs, n, m =>
    let q := r ^^ f
    let p := c.1 ^^ f
    let s := c.2 ^^ f
    Valid (test && h) n q p s ∧ Track test (f ^^ h) hs cs rs (next n q p s) m
  | _, _, _, _, _, _ => False

/-- The trigger reads the previous beta bit and must stay above two
at all boundaries before the one designated for output. -/
def Front : Bool → Bool → List Bool → List Tick → Nat → Nat → Prop
  | _, f, [], [], n, m => f = false ∧ n = m
  | u, f, h::hs, c::cs, n, m =>
    let q := u ^^ f
    let p := c.1 ^^ f
    let s := c.2 ^^ f
    2 < n ∧ Valid false n q p s ∧ Front c.2 (f ^^ h) hs cs (next n q p s) m
  | _, _, _, _, _, _ => False

namespace Clock.Motion
variable {α : Type} {B : Clock α} (M : B.Motion)

def word (t : Nat) (flip : Bool) (K : Nat) (x : File (Copy α)) :=
  cut (B.pre t ^^ flip) (B.queue (M.line (time t)) K x)

theorem same {t : Nat} (eq : ∀ i, i ≤ B.L → M.line (time t) i = Tag9.mask B.g (time t) i)
    (f K x) : M.word t f K x = B.idle.word t f K x := by
  unfold word Device.queue
  rw [body_same eq B.ordered (Nat.zero_le _)]
  rfl

theorem stride [DecidableEq α] (t : Nat) (f hit : Bool) (j : Copy α)
    (K K' : Nat) (x y : File (Copy α)) (event : M.change t = toggle (B.gap j) hit)
    (big : 2 < K)
    (fr : Valid false K (B.pre t ^^ f) ((B.control t).1 ^^ f) ((B.control t).2 ^^ f))
    (fr' : K' = next K (B.pre t ^^ f) ((B.control t).1 ^^ f) ((B.control t).2 ^^ f))
    (ok : ∀ i, Valid (decide (i=j) && hit) (x i) (B.sign i t ^^ f)
      ((B.control t).1 ^^ f) ((B.control t).2 ^^ f))
    (val : ∀ i, y i = next (x i) (B.sign i t ^^ f) ((B.control t).1 ^^ f) ((B.control t).2 ^^ f)) :
    Goes (M.word t f K x) (M.word (t+1) (f ^^ hit) K' y) := by
  let p := (B.control t).1 ^^ f
  let s := (B.control t).2 ^^ f
  have rule : Rules B.L (M.line (time t)) (M.line (time t+1)) (M.line (time t+1+1))
      p s (B.gap j) hit := by
    refine ⟨fun i _ => M.first t i,fun i _ => ?_,?_⟩
    · rw [← event];exact M.second t i
    intro h
    exact (ok j).safe (by simp [h])
  have start : (p ^^ M.line (time t) 0) = (B.pre t ^^ f) := by
    rw [M.origin];exact Tag9.lane_zero ..
  have link : (s ^^ M.line (time t+1) 0) = p := by
    rw [M.origin]
    simpa only [s,p,control,Tag9.lane,Int.add_sub_cancel] using Tag9.lane_zero B.g (time t+1) f
  have first (i) : (p ^^ M.line (time t) (B.gap i)) = (B.sign i t ^^ f) := by
    rw [M.data]
    simp [sign,p,control,Bool.xor_comm]
  have h := B.move (K:=K) (K':=K') (x:=x) (z':=y) j rule (M.last _) (M.last _) link
    (by rw [start];exact fr) (by rw [start];exact fr')
    (fun i => by rw [first];exact ok i) (fun i => by rw [first];exact val i)
  rw [start] at h
  refine ⟨B.quiet _ big _ _,?_⟩
  unfold word
  rw [B.pre_next,show time (t+1) = time t+1+1 by unfold time;omega,← Bool.xor_assoc]
  exact h


/-- Concatenate the positive literal moves certified by pointwise tracks. -/
theorem along [DecidableEq α] (j : Copy α) (t n : Nat) (hs : List Bool)
    (K R : Nat) (x z : File (Copy α)) (hn : 0 < n)
    (events : samples M.change t n = hs.map (toggle (B.gap j)))
    (front : Front (B.pre t) false hs (samples B.control t n) K R)
    (tracks : ∀ i, Track (decide (i=j)) false hs (samples B.control t n)
      (samples (B.sign i) t n) (x i) (z i)) :
    Goes (M.word t false K x) (M.word (t+n) false R z) := by
  suffices ∀ f, Front (B.pre t) f hs (samples B.control t n) K R →
      (∀ i, Track (decide (i=j)) f hs (samples B.control t n)
        (samples (B.sign i) t n) (x i) (z i)) →
      Walk quietWord (M.word t f K x) (M.word (t+n) false R z) ∧
      (0 < n → Goes (M.word t f K x) (M.word (t+n) false R z)) from
    (this false front tracks).2 hn
  clear front tracks hn
  induction n generalizing t hs K x with
  | zero =>
    cases hs with
    | cons => contradiction
    | nil =>
      intro f h d
      have ex : x = z := funext fun i => (d i).2
      have ef : f = false := h.1
      have ek : K = R := h.2
      subst f K x
      exact ⟨.refl _,by simp⟩
  | succ n ih =>
    cases hs with
    | nil => contradiction
    | cons hit hs =>
      intro f fr tr
      simp only [samples,List.map_cons,List.cons.injEq] at events
      let p := (B.control t).1 ^^ f
      let s := (B.control t).2 ^^ f
      let k := next K (B.pre t ^^ f) p s
      let x' := fun i => next (x i) (B.sign i t ^^ f) p s
      have go := M.stride t f hit j K k x x' events.1 fr.1 fr.2.1 rfl
        (fun i => (tr i).1) (fun i => rfl)
      have tail := ih (t:=t+1) (K:=k) (x:=x') (hs:=hs) events.2 (f ^^ hit)
        (by rw [B.pre_next];exact fr.2.2) (fun i => (tr i).2)
      rw [show t+(n+1)=t+1+n by omega]
      obtain ⟨quiet,w,step,walk⟩ := go
      have total : Goes (M.word t f K x) (M.word (t+1+n) false R z) :=
        ⟨quiet,w,step,walk.trans tail.1⟩
      exact ⟨total.walk,fun _ => total⟩

end Clock.Motion
end Tag8
