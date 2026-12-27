module

public import Tag8.Run

@[expose] public section

namespace Tag8

/-- A Boolean check for a single data update. -/
def valid (hit : Bool) (n : Nat) (q p s : Bool) :=
  decide (0 < n) && decide (0 < shift n q) &&
  (decide (low n q p = 0) == hit) && (!hit || !s)

theorem valid_sound {h n q p s} (ok : valid h n q p s = true) : Valid h n q p s := by
  cases h <;> cases s <;> simp [valid] at ok <;>
    first | contradiction | exact ⟨ok.1.1,ok.1.2,by simp [ok.2],by simp⟩

def check (test : Bool) : Bool → List Bool → List Tick → List Bool → Nat → Nat → Bool
  | f, [], [], [], n, m => !f && n == m
  | f, h::hs, c::cs, r::rs, n, m =>
    let q := r ^^ f
    let p := c.1 ^^ f
    let s := c.2 ^^ f
    valid (test && h) n q p s && check test (f ^^ h) hs cs rs (next n q p s) m
  | _, _, _, _, _, _ => false

def checkFront : Bool → Bool → List Bool → List Tick → Nat → Nat → Bool
  | _, f, [], [], n, m => !f && n == m
  | u, f, h::hs, c::cs, n, m =>
    let q := u ^^ f
    let p := c.1 ^^ f
    let s := c.2 ^^ f
    decide (2 < n) && valid false n q p s && checkFront c.2 (f ^^ h) hs cs (next n q p s) m
  | _, _, _, _, _, _ => false

variable {test f u : Bool} {hs : List Bool} {cs : List Tick} {rs : List Bool} {n m : Nat}

theorem checked (ok : check test f hs cs rs n m = true) :
    Track test f hs cs rs n m := by
  induction hs generalizing f cs rs n with
  | nil => cases cs <;> cases rs <;> simp_all [check,Track]
  | cons h hs ih =>
    cases cs <;> cases rs <;> simp only [check,Bool.and_eq_true] at ok <;> try contradiction
    exact ⟨valid_sound ok.1,ih ok.2⟩

theorem front_checked (ok : checkFront u f hs cs n m = true) :
    Front u f hs cs n m := by
  induction hs generalizing f u cs n with
  | nil => cases cs <;> simp_all [checkFront,Front]
  | cons h hs ih =>
    cases cs <;> simp only [checkFront,Bool.and_eq_true] at ok <;> try contradiction
    exact ⟨of_decide_eq_true ok.1.1,valid_sound ok.1.2,ih ok.2⟩

/-- Translating a no-hit trajectory up by any natural number preserves
all three positive intermediate exponents. -/
theorem Valid.add {q p s : Bool} (v : Valid false n q p s) (k : Nat) :
    Valid false (n+k) q p s ∧ next (n+k) q p s = next n q p s+k := by
  have a := v.first
  have b := v.second
  have c := v.atZero
  simp only [Bool.false_eq_true,iff_false] at c
  cases q <;> cases p <;> cases s <;> constructor
  all_goals first | constructor | skip
  all_goals simp [next,low,shift] at * <;> omega

theorem Track.add (h : Track test f hs cs rs n m) (no : ∀ b ∈ hs, (test && b) = false)
    (k : Nat) : Track test f hs cs rs (n+k) (m+k) := by
  induction hs generalizing f cs rs n with
  | nil => cases cs <;> cases rs <;> simp_all [Track]
  | cons b hs ih =>
    cases cs <;> cases rs <;> simp only [Track] at h ⊢ <;> try contradiction
    rw [no b (by simp)] at h ⊢
    obtain ⟨v,e⟩ := h.1.add k
    rw [e]
    exact ⟨v,ih h.2 (fun b hb => no b (List.mem_cons_of_mem _ hb))⟩

theorem Front.add (h : Front u f hs cs n m) (k : Nat) : Front u f hs cs (n+k) (m+k) := by
  induction hs generalizing f u cs n with
  | nil => cases cs <;> simp_all [Front]
  | cons b hs ih =>
    cases cs <;> simp only [Front] at h ⊢ <;> try contradiction
    obtain ⟨v,e⟩ := h.2.1.add k
    rw [e]
    exact ⟨by omega,v,ih h.2.2⟩

end Tag8
