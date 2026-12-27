module

public import Std

@[expose] public section

/-!
# Prescribing two rows in each family of nested folds

Number the slots in a period from zero. Each refinement replaces a
residue by four children. At most two of them are occupied by the two
windows of this type. Set one free child so their XOR equals the old bit.
The argument works pointwise, simultaneously for all columns of a row.
-/
namespace Tag8

abbrev Field := Nat → Bool

def combine (x y : Field) : Field := fun c => x c ^^ y c

def sum4 (a b c d : Field) : Field := fun i => a i ^^ b i ^^ c i ^^ d i

def spare (i w a b : Nat) :=
  if i ≠ a ∧ i ≠ b then i else if i+w ≠ a ∧ i+w ≠ b then i+w else i+2*w

theorem spare_ok {w : Nat} (hw : 0 < w) (i a b : Nat) :
    spare i w a b ≠ a ∧ spare i w a b ≠ b ∧
    (spare i w a b = i ∨ spare i w a b = i+w ∨ spare i w a b = i+2*w) := by
  unfold spare
  split <;> first | omega | split <;> omega

structure Grid where
  base : Nat
  positive : 0 < base
  first : Nat → Nat
  second : Nat → Nat
  wish : Nat → Nat → Field

namespace Grid
variable (G : Grid)

def width (k : Nat) := G.base * 4^k
theorem width_pos (k : Nat) : 0 < G.width k := Nat.mul_pos G.positive (Nat.pow_pos (by decide))
theorem width_succ (k : Nat) : G.width (k+1) = 4*G.width k := by
  rw [width,width,Nat.pow_succ,← Nat.mul_assoc,Nat.mul_comm _ 4]
theorem divides (k : Nat) : G.base ∣ G.width k := Nat.dvd_mul_right ..

def free (k i : Nat) :=
  spare i (G.width k) (G.first (i%G.base) % G.width (k+1))
    (G.second (i%G.base) % G.width (k+1))

def total (k i : Nat) : Field :=
  let w := G.width k
  let f := G.wish (k+1)
  sum4 (f i) (f (i+w)) (f (i+2*w)) (f (i+3*w))

def layer : Nat → Nat → Field
  | 0,i => G.wish 0 i
  | k+1,i =>
    let r := i % G.width k
    if i = G.free k r then
      combine (G.wish (k+1) i) (combine (layer k r) (G.total k r))
    else G.wish (k+1) i

theorem exact_at (k s : Nat)
    (occ : s = G.first (s%G.base) ∨ s = G.second (s%G.base)) :
    G.layer k (s%G.width k) = G.wish k (s%G.width k) := by
  cases k with
  | zero => rfl
  | succ k =>
    have h := spare_ok (G.width_pos k) (s%G.width k)
      (G.first (s%G.base) % G.width (k+1)) (G.second (s%G.base) % G.width (k+1))
    have ne : s%G.width (k+1) ≠ G.free k (s%G.width k) := by
      rw [free,Nat.mod_mod_of_dvd s (G.divides k)]
      rcases occ with a|a
      · exact fun e => h.1 (e.symm.trans (congrArg (· % G.width (k+1)) a))
      · exact fun e => h.2.1 (e.symm.trans (congrArg (· % G.width (k+1)) a))
    have dvd : G.width k ∣ G.width (k+1) := by rw [width_succ]; exact Nat.dvd_mul_left ..
    rw [layer,Nat.mod_mod_of_dvd s dvd,ite_eq_right ne]

theorem correction (p a b c d : Bool) :
    (((a ^^ (p ^^ (a ^^ b ^^ c ^^ d))) ^^ b ^^ c ^^ d) = p) ∧
    ((a ^^ (b ^^ (p ^^ (a ^^ b ^^ c ^^ d))) ^^ c ^^ d) = p) ∧
    ((a ^^ b ^^ (c ^^ (p ^^ (a ^^ b ^^ c ^^ d))) ^^ d) = p) := by
  cases p <;> cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem fold (k i : Nat) (lt : i < G.width k) :
    let w := G.width k
    let f := G.layer (k+1)
    sum4 (f i) (f (i+w)) (f (i+2*w)) (f (i+3*w)) = G.layer k i := by
  let w := G.width k
  have hw : 0 < w := G.width_pos k
  have h : G.free k i=i ∨ G.free k i=i+w ∨ G.free k i=i+2*w := (spare_ok hw i _ _).2.2
  have r0 : i%w = i := Nat.mod_eq_of_lt lt
  have r1 : (i+w)%w = i := by simpa using r0
  have r2 : (i+2*w)%w = i := by rw [Nat.add_mul_mod_self_right,r0]
  have r3 : (i+3*w)%w = i := by rw [Nat.add_mul_mod_self_right,r0]
  intro _ _
  funext j
  have step (a : Nat) (r : a%w=i) :
      G.layer (k+1) a j =
        if a=G.free k i then G.wish (k+1) a j ^^ (G.layer k i j ^^ G.total k i j)
        else G.wish (k+1) a j := by
    rw [layer,show a%G.width k=i from r]
    by_cases h : a = G.free k i <;> simp [h,combine]
  change (G.layer (k+1) i j ^^ G.layer (k+1) (i+w) j ^^ G.layer (k+1) (i+2*w) j ^^
    G.layer (k+1) (i+3*w) j) = _
  rw [step i r0,step _ r1,step _ r2,step _ r3,ite_eq_right (by omega : i+3*w ≠ G.free k i)]
  rcases h with h|h|h
  · rw [ite_eq_left h.symm,ite_eq_right (by omega),ite_eq_right (by omega)]
    exact (correction ..).1
  · rw [ite_eq_right (by omega),ite_eq_left h.symm,ite_eq_right (by omega)]
    exact (correction ..).2.1
  · rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left h.symm]
    exact (correction ..).2.2

end Grid
end Tag8
