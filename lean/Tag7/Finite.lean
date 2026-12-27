module
public import Tag7.Pulse

@[expose] public section
namespace Tag7

namespace Tape

def simulate (a : Tape) (s : Bool) : Nat → Nat → Int → Option Int
 | _, 0, x => some x
 | i, n+1, x =>
   let b := a i
   if b.safe s x then simulate a s (i+1) n (x+b.change) else none

theorem verified {a : Tape} {s : Bool} {i n : Nat} {x y : Int}
    (h : simulate a s i n x = some y) : Path (tail a i) n s x y := by
  induction n generalizing i x with
  | zero =>
    rw [simulate] at h
    rw [Option.some.inj h]
    exact .nil ..
  | succ n ih =>
    simp only [simulate] at h
    split at h
    · next ok =>
      have u := ih h
      have eq : tail (tail a i) 1 = tail a (i+1) := by
        funext j; rw [tail,tail,tail];simp [Nat.add_assoc]
      have e : tail a i 0 = a i := by simp [tail]
      refine ⟨by rw [first,e,eq,←Int.add_assoc,u.result],?_⟩
      intro j hj
      cases j with
      | zero => rw [total,Int.add_zero,e];exact ok
      | succ j =>
        rw [first,e,eq,←Int.add_assoc, show tail a i (j+1) = tail a (i+1) j by
          simp only [tail]; congr 1;omega]
        exact u.safe _ (by omega)
    · contradiction

theorem run {a : Tape} {s : Bool} {n : Nat} {x y : Int}
    (h : simulate a s 0 n x = some y) : Path a n s x y := by
  exact (verified h).copy (by intros;simp [tail])

theorem inside {a : Tape} {s : Bool} {n : Nat} {x y : Int}
    (h : Path a n s x y) (k : Nat) (hk : k≤n) : Path a k s x (x+total a k) :=
  ⟨rfl,fun i hi => h.safe _ (by omega)⟩

theorem Path.split {a : Tape} {s : Bool} {n m : Nat} {x y : Int}
    (h : Path a (n+m) s x y) :
    Path (tail a n) m s (x+total a n) y := by
  have hr := h.result
  rw [concat,←Int.add_assoc] at hr
  refine ⟨hr,fun i hi => ?_⟩
  have safe := h.safe (n+i) (by omega)
  rw [concat,←Int.add_assoc] at safe
  exact safe

theorem Path.compose {a : Tape} {s : Bool} {n m i : Nat} {x y z : Int}
    (h : Path (tail a i) n s x y) (g : Path (tail a (i+n)) m s y z) :
    Path (tail a i) (n+m) s x z := h.join_eq g (by intro j _;simp [tail,Nat.add_assoc])

end Tape

namespace Slot

def atMid (b : Bool) (i : Nat) := decide (odd i=b)
def regular (b : Bool) (p q : Bits) : Tape := fun i => action (atMid b i) (p i) (q i) false

def warm (b : Bool) := regular b (fun i => decide (i%4=3)) (fun _ => true)
def cool (b : Bool) := regular b (fun i => decide (i%4≠1)) (fun _ => false)

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem ramps (b : Bool) :
    Tape.Path (warm b) 192 true 12 12 ∧ Tape.Path (cool b) 192 true 12 12 := by
  constructor <;> apply Tape.run <;> cases b <;> decide +kernel

end Slot
end Tag7
