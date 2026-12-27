module
public import Tag7.Meter

@[expose] public section
namespace Tag7.Meter

/-- Pairs used by the two equal programmable fields. -/
def pairs (x y : Bool) : Nat → List Bool
  | 0 => []
  | n+1 => x :: y :: pairs x y n

@[simp] theorem pairs_length (x y : Bool) (n : Nat) :
    (pairs x y n).length = 2*n := by
  induction n <;> simp [pairs, *] <;> omega

theorem wait_gain (v n : Nat) :
    read v (pairs true true n) = v+6*n := by
  induction n generalizing v <;> simp [pairs,next, *] <;> omega

theorem fine_gain (n : Nat) (hv : 2 ≤ v) (he : v%2=0) :
    read v (pairs false true n) = v+12*n := by
  induction n generalizing v with
  | zero => simp [pairs]
  | succ n ih =>
    simp only [pairs,read_one,next,Bool.false_eq_true,↓reduceIte,even_bump he hv]
    rw [ih (by omega) (by omega)]
    omega

theorem low_pow (n : Nat) {u : Nat} (hu : u%2=1) : low (2^n*u) = 2^n := by
  induction n with
  | zero => simpa using low_odd hu
  | succ n ih => rw [Nat.pow_succ', Nat.mul_assoc,low_twice,ih]

def Level (v s : Nat) := ∃ u, u%2=1 ∧ v = s*u

theorem level_low {v s : Nat} (h : Level v s) (hs : s = 2^n) : low v = s := by
  obtain ⟨u,hu,rfl⟩ := h
  rw [hs,low_pow n hu]

theorem level_add (h : Level v s) (a : Nat) : Level (v+12*s*a) s := by
  obtain ⟨u,hu,rfl⟩ := h
  exact ⟨u+12*a, by omega, by rw [Nat.mul_add, Nat.mul_comm 12 s, Nat.mul_assoc]⟩

theorem leap_gain {v s : Nat} (hs : s = 2^n) (h : Level v s) (a : Nat) :
    read v (pairs true false a) = v+12*s*a := by
  induction a generalizing v with
  | zero => simp [pairs]
  | succ a ih =>
    rw [pairs, read_one, read_one, show next (next v true) false = v+12*s by
      change bump (v+3) = _
      rw [bump,ite_eq_right (by omega),ite_eq_right (by omega),Nat.add_sub_cancel,
          level_low h hs]
      omega]
    rw [ih (by simpa using level_add h 1), Nat.mul_succ]
    omega

structure Wait (x n : Nat) where
  a : Nat
  u : Nat
  bound : a < 2^n
  eq : x+3*a = 2^n*u

def wait_half (x : Nat) : (n : Nat) → Wait x n
  | 0 => ⟨0,x,by decide,by simp⟩
  | n+1 =>
    let r := wait_half x n
    if he : r.u%2=0 then
      ⟨r.a,r.u/2,by have := r.bound;rw [Nat.pow_succ];omega,by
        rw [r.eq,Nat.pow_succ,Nat.mul_assoc,show 2*(r.u/2)=r.u by omega]⟩
    else
      ⟨r.a+2^n,(r.u+3)/2,by have := r.bound;rw [Nat.pow_succ];omega,by
        rw [Nat.pow_succ,Nat.mul_assoc,show 2*((r.u+3)/2)=r.u+3 by omega,Nat.mul_add,
          Nat.mul_add,←r.eq,Nat.mul_comm (2^n) 3];omega⟩

def wait_level {s : Nat} (hs : s = 2^(n+1)) (hv : v%2 = 0) :
    {a : Nat // a < s ∧ Level (v+6*a) s} := by
  obtain ⟨a,u,ha,hu⟩ := wait_half (v/2) n
  rw [hs,Nat.pow_succ]
  by_cases he : u%2=1
  · refine ⟨a,by omega,u,he,?_⟩
    rw [Nat.mul_right_comm]
    omega
  refine ⟨a+2^n,by omega,u+3,by omega,?_⟩
  rw [Nat.mul_right_comm,Nat.mul_add (2^n) u]
  omega

def field (a b c d : Nat) : List Bool :=
  pairs true true a ++ pairs true false b ++ pairs false true c ++ pairs true true d

theorem field_gain {a v s : Nat} (b c d : Nat) (hs : s = 2^n)
    (h : Level (v+6*a) s) (hv : 2 ≤ v) (he : v%2 = 0) :
    read v (field a b c d) = v+6*a+12*s*b+12*c+6*d := by
  simp only [field,read_cat,wait_gain,leap_gain hs h]
  rw [Nat.mul_assoc 12, fine_gain _ (by omega) (by omega)]

theorem double_gain {a b c d v s : Nat} (hs : s = 2^(n+1)) (h4 : s%4 = 0)
    (h : Level (v+6*a) s) (hv : 2 ≤ v) (he : v%2 = 0) (hw : (a+d)%2=0)
    (g : Nat) (hg : g%4 = 2) :
    read (read v (field a b c d)+g) (field a b c d) =
      v+g+12*(a+b+c+d)+12*((s+1)*b+c) := by
  rw [field_gain _ _ _ hs h hv he, Nat.mul_assoc 12]
  have h0 : (v+6*a)%4 = 0 := by
    obtain ⟨u,_,hu⟩ := h
    rw [hu,Nat.mul_mod,h4,Nat.zero_mul]
  have ht : Level (v+6*a+12*(s*b)+12*c+6*d+g+6*a) 2 :=
    ⟨(v+6*a+12*(s*b)+12*c+6*d+g+6*a)/2,by omega,by omega⟩
  rw [field_gain _ _ _ (n:=1) (by rfl) ht (by omega) (by omega), Nat.add_mul s 1 b, Nat.one_mul]
  omega

/-- Sufficient width for an arbitrary gain divisible by 24. The gap
between the identical fields contributes its own gain, 2 mod 4. -/
def bridge {s v n u : Nat} (hs : s = 2^(j+2)) (hv : 2 ≤ v) (he : v%2 = 0)
    (hn : n%2 = 0) (hu : u%2 = 0) (room : 8*s ≤ n) (width : 4*u ≤ s*n) :
    {x : List Bool // x.length = 2*n ∧
      ∀ g : Nat, g%4=2 → read (read v x+g) x = v+g+12*n+12*u} := by
  let b := u/(s+1)
  let c := u%(s+1)
  have hu' : c+(s+1)*b = u := Nat.mod_add_div _ _
  have hc : c < s+1 := Nat.mod_lt _ (by omega)
  have hp : 0 < s := hs ▸ Nat.two_pow_pos _
  have hb : 4*b ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [Nat.mul_left_comm s 4 b]
    rw [Nat.add_mul, Nat.one_mul] at hu'
    exact Nat.le_trans (Nat.mul_le_mul_left 4 (by rw [←hu']; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _))) width
  obtain ⟨a,ha,ht⟩ := wait_level hs he
  let d := n-a-b-c
  have hl : a+b+c+d = n := by unfold d; omega
  have h4 : s%4=0 := by rw [hs, Nat.pow_add, show 2^2 = 4 by rfl, Nat.mul_mod_left]
  have hs0 : s*b%2=0 := by rw [Nat.mul_mod, show s%2=0 by omega, Nat.zero_mul]
  have hw : (a+d)%2=0 := by rw [Nat.add_mul, Nat.one_mul] at hu'; omega
  refine ⟨field a b c d, ?_,fun g hg => ?_⟩
  · simp only [field,List.length_append,pairs_length]; omega
  rw [double_gain hs h4 ht hv he hw g hg, hl, Nat.add_comm _ c, hu']

end Tag7.Meter
