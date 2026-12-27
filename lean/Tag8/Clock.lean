module

public import Tag8.Disturbance
public import Tag8.Device

@[expose] public section

namespace Tag8
open Tag9 (Mask mask File)

/-- false is the upstream copy X and true is the downstream copy Y. -/
abbrev Copy (α : Type) := α × Bool

def time (t : Nat) : Int := 2*t

structure Clock (α : Type) extends Device (Copy α) where
  g : Mask
  closed : ∀ s, mask g s L = false
  odd : ∀ i, gap i % 2 = 1
  radius : α → Nat
  spacing : ∀ i, Spacing L (gap (i,false)) (gap (i,true)) (2*radius i)

variable {α : Type}

namespace Clock

variable (B : Clock α)

def pre (t : Nat) := B.g (time t - 1)
def control (t : Nat) := (B.g (time t), B.g (time t+1))
def sign (i : Copy α) (t : Nat) := B.g (time t) ^^ mask B.g (time t) (B.gap i)

theorem pre_next (t : Nat) : B.pre (t+1) = (B.control t).2 := by
  simp only [pre,control,show time (t+1)-1 = time t+1 by unfold time;omega]

/-- All lane information needed for ordinary updates, including the
transient perturbations between the two active windows of a gate. -/
structure Motion where
  line : Int → Line
  change : Nat → Line
  origin : ∀ s, line s 0 = mask B.g s 0
  last : ∀ s, line s B.L = false
  data : ∀ i t, line (time t) (B.gap i) = mask B.g (time t) (B.gap i)
  first : ∀ t i, (line (time t+1) i ^^ line (time t+1) (i+1)) = line (time t) i
  second : ∀ t i, (line (time t+1+1) i ^^ line (time t+1+1) (i+1)) =
    (line (time t+1) i ^^ change t i)

theorem ideal_step (g : Mask) (s : Int) (i : Nat) :
    (mask g (s+1) i ^^ mask g (s+1) (i+1)) = mask g s i := by
  exact (Tag9.pad_eq g (s+1) i).trans (by rw [Int.add_sub_cancel])

def idle : B.Motion where
  line := mask B.g
  change := fun _ _ => false
  origin := fun _ => rfl
  last := B.closed
  data := fun _ _ => rfl
  first := fun _ _ => ideal_step ..
  second := fun t i => by rw [Bool.xor_false];exact ideal_step B.g (time t+1) i

def perturbed (j : α) (a : Mask) : Int → Line := fun s i =>
  mask B.g s i ^^ disturbance a (B.gap (j,false)) (B.gap (j,true)) (2*B.radius j) s i

def effect (j : α) (a : Mask) (s : Int) : Line := fun i =>
  toggle (B.gap (j,false)) (a s) i ^^
  toggle (B.gap (j,true)) (delay (3*(2*B.radius j)) a s) i

theorem perturbed_step (j : α) (a : Mask) (s : Int) (i : Nat) :
    (B.perturbed j a (s+1) i ^^ B.perturbed j a (s+1) (i+1)) =
    (B.perturbed j a s i ^^ B.effect j a s i) := by
  have dist (u v w x y z : Bool) :
      (u ^^ (v ^^ w) ^^ (x ^^ (y ^^ z))) = ((u ^^ x) ^^ ((v ^^ y) ^^ (w ^^ z))) := by
    cases u <;> cases v <;> cases w <;> cases x <;> cases y <;> cases z <;> rfl
  simp only [perturbed,disturbance,effect]
  rw [dist,ideal_step,pulse_step,pulse_step]
  simp only [Bool.xor_assoc,Bool.xor_left_comm]

def matched (j : α) (a : Mask) (oddTime : ∀ s : Int, s%2=0 → a s = false) : B.Motion where
  line := B.perturbed j a
  change := fun t => B.effect j a (time t+1)
  origin := by
    intro s
    simp [perturbed,disturbance,pulse_before _ _ (Nat.zero_le _)]
  last := by
    intro s
    simp [perturbed,(B.spacing j).end_zero,B.closed]
  data := by
    intro i t
    have ev : time t%2=0 := by unfold time;omega
    have late (s : Int) (e : s%2=0) : delay (3*(2*B.radius j)) a s = false :=
      oddTime _ (by omega)
    rw [perturbed,disturbance,pulse_even oddTime (by rw [B.odd,B.odd]) ev,
      pulse_even late (by rw [B.odd,B.odd]) ev]
    simp
  first := by
    intro t i
    have h : B.effect j a (time t) i = false := by
      rw [effect,delay,oddTime _ (by unfold time;omega),oddTime _ (by unfold time;omega)]
      simp [toggle]
    rw [B.perturbed_step,h,Bool.xor_false]
  second := fun t i => B.perturbed_step j a (time t+1) i

end Clock

theorem strip_same {l m : Line} {L : Nat} (eq : ∀ i, i ≤ L → l i = m i)
    (a n : Nat) (le : a+n ≤ L) : strip l a n = strip m a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [strip,strip,eq a (by omega),eq (a+1) (by omega),ih (a+1) (by omega)]

theorem body_same {ι : Type} {l m : Line} {L i : Nat} {gap : ι → Nat} {xs : List ι}
    (eq : ∀ i, i ≤ L → l i = m i) (ord : Ordered L gap i xs) (le : i ≤ L)
    (f : ι → Eight.Word) : body L gap l f i xs = body L gap m f i xs := by
  induction xs generalizing i with
  | nil => exact strip_same eq _ _ (by omega)
  | cons a xs ih =>
    have := ord.below a (by simp)
    rw [body,body,band,band,strip_same eq _ _ (by omega),ih ord.tail (by omega)]

end Tag8
