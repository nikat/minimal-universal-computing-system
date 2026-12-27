module

public import Tag9.Layout
public import Tag9.Tail

@[expose] public section

namespace Tag9
open Nine Nine.Letter

variable {g : Mask} {t : Int} {i j n : Nat} {w : Word}

theorem exit_flip (v : Word) (p : Bool) : exitBit (!p) v = !(exitBit p v) := by
  induction v generalizing p with
  | nil => rfl
  | cons _ _ ih => exact ih _

-- Changing the first lane complements every residue parity. At two odd
-- endpoints these changes cancel, even if the clock chain is empty.
def phase (p : Bool) (i : Nat) := (!p) && (i%2 == 1)

theorem Chain.destroy (h : Chain g t i j w) (p : Bool) :
    ∃ v, Ash (j-i) v ∧ Triple (lane g t p i) true false w (lane g t p j) true false v ∧
      ∀ l, exitBit (lane g (t+1) l i ^^ phase p i) v = (lane g (t+1) l j ^^ phase p j) := by
  induction h with
  | nil i => exact ⟨[],by rw [Nat.sub_self]; exact .nil,by constructor <;> simp [exitBit,F],fun _ => rfl⟩
  | @cons i j w b1 hp hc ih =>
    have le : i+1 ≤ j := by
      suffices ∀ {a b s}, Chain g t a b s → a ≤ b from this hc
      intro a b s h1; induction h1 <;> omega
    obtain ⟨v,ha,tr,hv⟩ := ih
    rw [show j-i = (j-(i+1))+1 by omega]
    let q := lane g t p i
    have pass : Triple q true false (cell b1.val) (lane g t p (i+1)) true false
        ([z,z] ++ List.replicate (1+bit q) e) := by
      refine ⟨cell_exit b1 hp p,?_,?_,?_⟩
      all_goals generalize q = u; clear hp; revert b1; cases u <;> decide
    refine ⟨_,.cons q ha,pass.cat tr,?_⟩
    intro l
    rw [exit_append,← hv l]
    congr 1
    have he := pad_eq g (t+1) i
    rw [Int.add_sub_cancel] at he
    unfold padding at he
    have parity : ((i+1)%2 == 1) = !(i%2 == 1) := by
      by_cases hi : i%2 = 1
      · simp [hi,show (i+1)%2=0 by omega]
      · simp [hi,show (i+1)%2=1 by omega]
    unfold q lane phase
    rw [← he,parity]
    cases p <;> cases l <;> cases mask g (t+1) i <;> cases mask g (t+1) (i+1) <;>
      cases (i%2 == 1) <;> rfl

theorem Chain.destroy_odd (h : Chain g t i j w) (p : Bool) (hi : i%2=1) (hj : j%2=1) :
    ∃ v, Ash (j-i) v ∧ Triple (lane g t p i) true false w (lane g t p j) true false v ∧
      ∀ l, exitBit (lane g (t+1) l i) v = lane g (t+1) l j := by
  obtain ⟨v,ha,tr,par⟩ := h.destroy p
  refine ⟨_,ha,tr,fun l => ?_⟩
  specialize par l
  cases p <;> simpa [phase,hi,hj,exit_flip] using par

theorem Ash.cat {n m r} (h : Ash n w) (g : Ash m r) : Ash (n+m) (w++r) := by
  induction h with
  | nil => simpa using g
  | cons q _ ih => rw [Nat.succ_add,List.append_assoc]; exact .cons q ih

theorem Ash.clean (h : Ash n w) : Tag9.clean w ∧ A ∉ w := by
  induction h with
  | nil => exact ⟨rfl,by simp⟩
  | cons q _ ih =>
    refine ⟨clean_cat (by cases q <;> rfl) ih.1,?_⟩
    cases q <;> simp [bit,List.replicate_succ,ih.2]

theorem Ash.one (h : Ash n w) (u : Bool) : F u w = List.replicate n e := by
  induction h generalizing u with
  | nil => cases u <;> rfl
  | cons q _ ih =>
    rw [splitF,ih,List.replicate_succ]
    cases u <;> cases q <;> rfl

private theorem twoStep {motive : Nat → Prop} (zero : motive 0) (one : motive 1)
    (more : ∀ n, motive n → motive (n+2)) : ∀ n, motive n
  | 0 => zero
  | 1 => one
  | n+2 => more n (twoStep zero one more n)

theorem Ash.erase (h : Ash n w) (u : Bool) :
    Triple u true false w (exitBit u w) (decide (n%2=0)) false [] := by
  have hp : exitBit true (List.replicate n e) = decide (n%2=0) ∧ F true (List.replicate n e) = [] := by
    clear h
    induction n using twoStep with
    | zero | one => exact ⟨rfl,rfl⟩
    | more n ih =>
      rw [show (n+2)%2=n%2 by omega,List.replicate_succ,List.replicate_succ]
      simpa [consF,exitBit,prod] using ih
  constructor <;> simp only [h.one,hp.1,hp.2] <;> rfl

theorem tiles_plain (m : Nat) : A ∉ tiles m := by
  induction m with
  | zero => simp [tiles]
  | succ n ih => simp [tiles,W,prod,ih]

theorem odd_tail (j m : Nat) (odd : j%2=1) :
    Walk quietWord (List.replicate j e ++ block (m+1)) [b] := by
  induction j using twoStep with
  | zero => contradiction
  | one =>
    have hp : 2 ≤ 2^(m+1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ m+1)
    have h := (exhaustion m).1
    unfold block
    generalize 2^(m+1) = k at *
    obtain _|_|k := k
    · omega
    · omega
    · refine .push rfl rfl ?_
      rw [show prod e = [] by rfl,List.append_nil]
      exact (shrink k).trans h
  | more n ih =>
    rw [List.replicate_succ,List.replicate_succ]
    refine .push rfl rfl ?_
    rw [show prod e = [] by rfl,List.append_nil]
    exact ih (by omega)

theorem Ash.finish (h : Ash n w) (odd : n%2=1) (ev : exitBit false w = false)
    (m : Nat) (pos : 0 < m) :
    Walk quietWord (w ++ F false (block m)) [b] := by
  have data := update false false m pos
  have no : A ∉ w ++ F false (block m) := by
    have ng := (clean_off (tiles_clean (2^m))).2.1
    have ha := avoids G A (by intro c; cases c <;> decide) (block m) false ng
    simp [h.clean.2,ha]
  have s : Start (w ++ F false (block m)) := by
    cases h with
    | nil => contradiction
    | cons _ _ => exact ⟨z,z,_,rfl,by decide,.inr no⟩
  obtain ⟨v,hv,p⟩ := s.go
  rw [exit_append,ev,data.second,splitF,ev,h.one,data.result] at p
  exact .push (plain no false) hv (p.trans (odd_tail n m odd))
end Tag9
