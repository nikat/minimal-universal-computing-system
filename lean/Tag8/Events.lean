module

public import Tag8.Windows

@[expose] public section

namespace Tag8
open Tag9 (File Mask)

/-- The two possible hits in one window occur in its B commands. -/
def shocks (s : Nat) (fire : Bool) : Mask := fun t =>
  decide (t=time (origin s+108)+1 ∨ t=time (origin s+110)+1) && fire

theorem shocks_odd (s : Nat) (fire : Bool) (t : Int) (h : t%2=0) : shocks s fire t = false := by
  have ne : ¬(t=time (origin s+108)+1 ∨ t=time (origin s+110)+1) := by unfold time;omega
  simp only [shocks,decide_eq_false ne,Bool.false_and]

theorem hits_at (s c : Nat) (hc : c < 256) (fire : Bool) :
    (hits fire)[c]? = some (shocks s fire (time (origin s+c)+1)) := by
  have eq : shocks s fire (time (origin s+c)+1) = (decide (c=108 ∨ c=110) && fire) := by
    have e : (time (origin s+c)+1 = time (origin s+108)+1 ∨
        time (origin s+c)+1 = time (origin s+110)+1) ↔ c=108 ∨ c=110 := by unfold time;omega
    simp only [shocks,e]
  rw [eq,hits]
  have a : (zeros 96).length = 96 := List.length_replicate
  have b : (zeros 96 ++ marks fire).length = 128 := by rw [List.length_append,a,marks_length]
  by_cases h : c < 128
  · rw [List.getElem?_append_left (by omega)]
    by_cases f : c < 96
    · rw [List.getElem?_append_left (by omega)]
      rw [List.getElem?_eq_getElem (by omega)]
      simp only [zeros,List.getElem_replicate,decide_eq_false (by omega : ¬(c=108 ∨ c=110)),Bool.false_and]
    · rw [List.getElem?_append_right (by omega),a,marks_at fire _ (by omega)]
      simp only [show (c-96=12 ∨ c-96=14) ↔ (c=108 ∨ c=110) by omega]
  · rw [List.getElem?_append_right (by omega),b]
    have lt : c-128 < (zeros 128).length := by simp [zeros];omega
    rw [List.getElem?_eq_getElem lt]
    simp only [zeros,List.getElem_replicate,decide_eq_false (by omega : ¬(c=108 ∨ c=110)),Bool.false_and]

theorem shocks_off {a s : Nat} (ne : a ≠ s) {c : Nat} (hc : c < 256) (fire : Bool) :
    shocks a fire (time (origin s+c)+1) = false := by
  have h : ¬(time (origin s+c)+1 = time (origin a+108)+1 ∨
      time (origin s+c)+1 = time (origin a+110)+1) := by unfold time origin;omega
  simp only [shocks,decide_eq_false h,Bool.false_and]

namespace Clock

variable {α : Type} (B : Clock α)

def disturbed (j : α) (s : Nat) (fire : Bool) :=
  B.matched j (shocks s fire) (shocks_odd s fire)

variable {s t : Nat} {j : α}

def Separated (j : α) (s t : Nat) := origin t = origin s+3*B.radius j

theorem delayed (sep : B.Separated j s t) (fire : Bool) (i : Int) :
    delay (3*(2*B.radius j)) (shocks s fire) i = shocks t fire i := by
  unfold Separated at sep
  have eq : (i-↑(3*(2*B.radius j):Nat)=time (origin s+108)+1 ∨
      i-↑(3*(2*B.radius j):Nat)=time (origin s+110)+1) ↔
      (i=time (origin t+108)+1 ∨ i=time (origin t+110)+1) := by unfold time;omega
  simp only [delay,shocks,eq]

theorem change_at (sep : B.Separated j s t) (fire : Bool) (k i : Nat) :
    (B.disturbed j s fire).change k i =
      (toggle (B.gap (j,false)) (shocks s fire (time k+1)) i ^^
       toggle (B.gap (j,true)) (shocks t fire (time k+1)) i) := by
  simp only [disturbed,matched,effect,B.delayed sep]

theorem change_off (sep : B.Separated j s t) (fire : Bool)
    {z : Nat} (first : s≠z) (second : t≠z) (c : Nat) (hc : c<256) :
    (B.disturbed j s fire).change (origin z+c) = fun _ => false := by
  funext i
  rw [B.change_at sep,shocks_off first hc,shocks_off second hc]
  simp [toggle]

set_option maxRecDepth 4096 in
theorem change_on (sep : B.Separated j s t) (lt : s<t) (fire r : Bool) :
    samples (B.disturbed j s fire).change (origin (if r then t else s)) 256 =
      (hits fire).map (toggle (B.gap (j,r))) := by
  apply samples_eq (by rw [List.length_map];rfl)
  intro c hc
  rw [List.getElem?_map,hits_at (if r then t else s) _ hc]
  apply congrArg some
  funext i
  rw [B.change_at sep]
  cases r with
  | false =>
    rw [show (if false then t else s)=s by rfl,shocks_off (Nat.ne_of_gt lt) hc]
    simp [toggle]
  | true =>
    rw [show (if true then t else s)=t by rfl,shocks_off (Nat.ne_of_lt lt) hc]
    simp [toggle]

theorem before (j : α) (s : Nat) (fire : Bool) (K : Nat) (x : File (Copy α)) :
    (B.disturbed j s fire).boundary s K x = B.idle.boundary s K x := by
  apply Motion.same
  intro i _
  have h : ∀ v, v ≤ time (Tag8.origin s) → shocks s fire v = false := by
    intro v hv
    have ne : ¬(v=time (Tag8.origin s+108)+1 ∨ v=time (Tag8.origin s+110)+1) := by unfold time at *;omega
    simp only [shocks,decide_eq_false ne,Bool.false_and]
  simp only [disturbed,matched,perturbed,disturbance_past _ _ _ _ _ h,Bool.xor_false]

theorem after (sep : B.Separated j s t) (fire : Bool) (K : Nat) (x : File (Copy α)) :
    (B.disturbed j s fire).boundary (t+1) K x = B.idle.boundary (t+1) K x := by
  apply Motion.same
  intro i hi
  have h : ∀ v, time (Tag8.origin (t+1))-↑(3*(2*B.radius j):Nat) ≤ v → shocks s fire v = false := by
    intro v hv
    have ne : ¬(v=time (Tag8.origin s+108)+1 ∨ v=time (Tag8.origin s+110)+1) := by
      unfold Separated at sep
      unfold time at hv ⊢
      unfold Tag8.origin at sep hv ⊢
      omega
    simp only [shocks,decide_eq_false ne,Bool.false_and]
  simp only [disturbed,matched,perturbed,(B.spacing j).recovered _ hi h,Bool.xor_false]

end Clock
end Tag8
