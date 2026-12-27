module

public import Tag8.Pair
public import Tag9.Signal

@[expose] public section

/-!
The live padding stores the XOR of the first and third lanes. A hit at
gap J changes the third lane of each cell from J onwards. Its contribution
to the first lane at i is a delayed binary difference. Two matched streams
both cancel at the end and leave the whole clock unchanged after the
second stream finishes.
-/
namespace Tag8
open Tag9 (Mask delta differences delta_tail differences_pow mask)

theorem dif_add (a b : Nat) (g : Mask) :
    differences (a+b) g = differences b (differences a g) := by
  induction a generalizing g with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [Nat.succ_add]; exact ih (delta g)

theorem dif_xor (n : Nat) (a b : Mask) (t : Int) :
    differences n (fun i => a i ^^ b i) t = (differences n a t ^^ differences n b t) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    simp only [delta_tail,delta,ih]
    simp only [Bool.xor_assoc,Bool.xor_left_comm]

theorem dif_clear {n : Nat} {g : Mask} {t : Int}
    (h : ∀ j, t-n ≤ j → j ≤ t → g j = false) : differences n g t = false := by
  induction n generalizing t with
  | zero => exact h _ (by omega) (by omega)
  | succ n ih =>
    rw [delta_tail,delta,ih (fun j a b => h _ (by omega) b),
      ih (fun j a b => h _ (by omega) (by omega))]
    rfl

theorem dif_even {n : Nat} {g : Mask} {t : Int}
    (h : ∀ j : Int, j%2 = 0 → g j = false) (hn : n%2=0) (ht : t%2=0) :
    differences n g t = false := by
  match n with
  | 0 => exact h _ ht
  | 1 => omega
  | k+2 =>
    rw [dif_add,differences_pow 1,dif_even h (by omega : k%2=0) ht,
      dif_even h (by omega : k%2=0) (by simp;omega)]
    rfl

def delay (r : Nat) (g : Mask) : Mask := fun t => g (t-r)
def pulse (a : Mask) (J : Nat) (t : Int) (i : Nat) :=
  a t ^^ differences (i-J) a t

theorem pulse_before (a : Mask) {J i : Nat} (t : Int) (h : i ≤ J) :
    pulse a J t i = false := by
  simp [pulse,Nat.sub_eq_zero_of_le h,differences]

theorem pulse_step (a : Mask) (J : Nat) (t : Int) (i : Nat) :
    (pulse a J (t+1) i ^^ pulse a J (t+1) (i+1)) =
    (pulse a J t i ^^ toggle J (a t) i) := by
  by_cases e : J ≤ i
  · rw [pulse,pulse,pulse,show i+1-J=i-J+1 by omega,delta_tail,delta,Int.add_sub_cancel]
    simp [toggle,e,Bool.xor_left_comm,Bool.xor_comm]
  · rw [pulse_before a _ (by omega : i ≤ J),pulse_before a _ (by omega : i+1 ≤ J),
      pulse_before a _ (by omega : i ≤ J)]
    simp [toggle,e]

theorem pulse_even {a : Mask} {J i : Nat} {t : Int}
    (h : ∀ j : Int, j%2=0 → a j=false) (same : J%2=i%2) (even : t%2=0) :
    pulse a J t i = false := by
  rw [pulse,h _ even,dif_even h (by omega) even]; rfl

structure Spacing (L X Y u : Nat) : Prop where
  power : ∃ k : Nat, u = 2^k
  left : X + 4*u = L
  right : Y + u = L

def disturbance (a : Mask) (X Y u : Nat) (t : Int) (i : Nat) :=
  pulse a X t i ^^ pulse (delay (3*u) a) Y t i

variable {L X Y u i : Nat} {t : Int}

theorem Spacing.end_zero (h : Spacing L X Y u) (a : Mask) (t : Int) :
    disturbance a X Y u t L = false := by
  have := h.left
  have := h.right
  obtain ⟨k,hk⟩ := h.power
  have left : L-X = 2^(k+2) := by rw [Nat.pow_add,← hk];omega
  have right : L-Y = 2^k := by omega
  rw [disturbance,pulse,pulse,left,right,differences_pow,differences_pow]
  simp only [delay,Nat.pow_add,← hk]
  rw [show t-(u:Int)-↑(3*u:Nat)=t-↑(u*2^2:Nat) by omega]
  simp

theorem disturbance_past (a : Mask) (X Y u i : Nat)
    (h : ∀ j, j ≤ t → a j = false) : disturbance a X Y u t i = false := by
  have h' (j) (hj : j ≤ t) : delay (3*u) a j = false := h _ (by omega)
  rw [disturbance,pulse,pulse,h _ (by omega),h' _ (by omega),
    dif_clear (fun j _ hj => h j hj),dif_clear (fun j _ hj => h' j hj)]
  rfl

theorem triple_difference (a : Mask) (pow : ∃ k : Nat, u=2^k) (t : Int) :
    differences (3*u) a t =
      (a t ^^ a (t-u) ^^ a (t-↑(2*u:Nat)) ^^ a (t-↑(3*u:Nat))) := by
  obtain ⟨k,rfl⟩ := pow
  rw [show 3*2^k=2^k+2^(k+1) by rw [Nat.pow_succ];omega,dif_add,differences_pow,
    differences_pow,differences_pow,Nat.pow_succ]
  rw [show t-↑(2^k*2:Nat)=t-↑(2*2^k:Nat) by omega,
    show t-↑(2*2^k:Nat)-↑(2^k:Nat)=t-↑(2^k+2^k*2:Nat) by omega,Bool.xor_assoc]
  simp only [Bool.xor_assoc]

/-- The two pulses vanish everywhere once their shared delay has elapsed.
Beyond Y the highest delayed term cancels before applying the remaining
i-Y differences. -/
theorem Spacing.recovered (h : Spacing L X Y u) (a : Mask) (hi : i ≤ L)
    (off : ∀ j, t-↑(3*u:Nat) ≤ j → a j = false) : disturbance a X Y u t i = false := by
  have := h.left
  have := h.right
  have ha : a t = false := off _ (by omega)
  have hb : delay (3*u) a t = false := off _ (by omega)
  simp only [disturbance,pulse,ha,hb,Bool.false_xor]
  by_cases side : i ≤ Y
  · rw [dif_clear (fun j hj _ => off j (by omega)),show i-Y=0 by omega,differences,hb]
    rfl
  rw [show i-X=3*u+(i-Y) by omega,dif_add,← dif_xor]
  apply dif_clear
  intro j hj _
  simp only [delay,triple_difference _ h.power,off j (by omega),off (j-u) (by omega),
    off (j-↑(2*u:Nat)) (by omega),Bool.false_xor,Bool.xor_self]

end Tag8
