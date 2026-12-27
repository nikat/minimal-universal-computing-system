module

public import Tag8.Bank

@[expose] public section

namespace Tag8

def lastAlpha := arch (alternating 4 ++ zeros 5) [true,false]
def lastBeta (v : Bool) :=
  let l := comp (alternating 4) ++ List.replicate 5 true
  l ++ [v,!v] ++ comp l.reverse ++ comp (alternating 2)
def lastBits (out : Bool) :=
  arch (alternating 4 ++ (if out then [false,true,false,true,false] else List.replicate 5 true))
    [true,false]
def closing := ticks lastAlpha (lastBeta true)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem pass_data (test out : Bool) (n : Nat) (big : 6 ≤ n) (other : out = false → 14 ≤ n) :
    Track test false (zeros 256) (wrap true closing) (outside (lastBits out)) n n := by
  let k := if out then 6 else 14
  have low : k ≤ n := by cases out <;> simp [k,big,other]
  have h : Track test false (zeros 32) closing (lastBits out) k k := by
    apply checked
    cases test <;> cases out <;> rfl
  have hh := h.add off (n-k)
  rw [show k+(n-k)=n by omega] at hh
  exact ((rise_data test true n big).cat hh).cat (fall_data test true n big)

theorem pass_front : Front false false (zeros 256) (wrap true closing) 13 13 := by
  have h : Front false false (zeros 32) closing 13 13 := front_checked rfl
  exact ((rise_front true 13 (by decide)).cat (prefix_end true) h).cat
    (by rw [previous_cat,prefix_end];rfl) (fall_front true 13 (by decide))

/-- Offset 109 is the first central pair of the final row. -/
def reportAt := 109

theorem approach_front :
    Front false false (zeros reportAt) ((wrap true closing).take reportAt) 5 2 :=
  front_checked rfl

theorem approach_data (test out : Bool) (H : Nat) :
    Track test false (zeros reportAt) ((wrap true closing).take reportAt)
      ((outside (lastBits out)).take reportAt) (if out then 6+8*H else 6)
      (if out then 7+8*H else 1) := by
  cases out with
  | false => apply checked; cases test <;> rfl
  | true =>
    have h : Track test false (zeros reportAt) ((wrap true closing).take reportAt)
        ((outside (lastBits true)).take reportAt) 6 7 := by
      apply checked
      cases test <;> rfl
    exact h.add off (8*H)

variable {α : Type}
open Tag9 (File Gate)

inductive Task (α : Type) where
  | gate (g : Gate α) (prep : Bool)
  | close

namespace Bank
variable [DecidableEq α] (U : Bank α)

def act : Task α → Bool → List Tick
  | .gate g prep, r => dual (alpha (U.long g.test) prep r)
  | .close, _ => closing

def bits : Task α → Bool → Copy α → List Bool
  | .gate g _, r, i => firstBits (U.long g.test) r
      (if i.1=g.test then some i.2 else none)
      (if i.1=g.test then .stay else g.changes i.1)
  | .close, _, i => lastBits (decide (i.1=U.out))

def controls (task : Task α) (r : Bool) := wrap true (U.act task r)
def signals (task : Task α) (r : Bool) (i : Copy α) := outside (U.bits task r i)

theorem act_end (g : Gate α) (prep r : Bool) :
    previous false (U.act (.gate g prep) r) = false := by
  rw [act]
  cases U.long g.test <;> cases prep <;> cases r <;> rfl

theorem pass (x : File α) (live : x U.flag ≠ 0) (i : Copy α) (test : Bool) :
    Track test false (zeros 256) (U.controls .close false)
      (U.signals .close false i) (U.normal x i) (U.normal x i) := by
  refine pass_data _ _ _ (U.normal_big ..) ?_
  simp only [decide_eq_false_iff_not]
  intro ne
  unfold normal
  by_cases hf : i.1=U.flag
  · rw [hf];unfold base; split <;> omega
  · simp [long,hf,ne,base]

theorem approach_run (H : Nat) (i : Copy α) (test : Bool) :
    Track test false (zeros reportAt) ((U.controls .close false).take reportAt)
      ((U.signals .close false i).take reportAt) (U.stopFile H i) (U.target H i) := by
  have h := approach_data test (decide (i.1=U.out)) H
  by_cases he : i.1 = U.out <;>
    simpa [controls,act,signals,bits,stopFile,target,value,he] using h

end Bank
end Tag8
