import Tag10.Trace
import SixSymbol
namespace Tag10
open Ten Ten.Letter
open SixSymbol (Mask differences delta adjust File)

def tiles : Nat → Word
  | 0 => []
  | n+1 => W ++ tiles n

def counter (n : Nat) := tiles (2^n)

theorem plus (n : Nat) (p k : Bool) :
    Triple false p k (tiles n) false p k (if kill p k then [] else tiles (2*n)) := by
  induction n with
  | zero => simp only [Nat.mul_zero,tiles,ite_self]; constructor <;> simp [F,tiles,exitBit]
  | succ n ih =>
    have h : Triple false p k W false p k (if kill p k then [] else W ++ W) := by
      refine ⟨rfl, ?_, ?_, (data_out p k).1⟩
      · cases p <;> rfl
      · cases p <;> cases k <;> rfl
    rw [Nat.mul_succ]
    cases hk : kill p k <;> simpa [hk,tiles] using h.cat ih

theorem minus (n : Nat) (p k : Bool) :
    Triple true p k (tiles (2*n)) true p k (tiles n) := by
  induction n with
  | zero => constructor <;> simp [F,tiles,exitBit]
  | succ n ih =>
    have h : Triple true p k (W ++ W) true p k W := by
      refine ⟨rfl, ?_, ?_, (data_out p k).2.2⟩
      · cases p <;> rfl
      · cases p <;> cases k <;> rfl
    rw [Nat.mul_succ]
    simpa only [tiles,List.append_assoc] using h.cat ih

theorem update_counter (n : Nat) (s p k : Bool)
    (live : kill p k = false) (pos : s = true → n ≠ 0) :
    Triple s p k (counter n) s p k (counter (adjust n s)) := by
  cases s with
  | false =>
    simpa [live,adjust,counter,Nat.pow_succ,Nat.mul_comm] using plus (2^n) p k
  | true =>
    cases n with
    | zero => exact (pos rfl rfl).elim
    | succ n => simpa [adjust,counter,Nat.pow_succ,Nat.mul_comm] using minus (2^n) p k

theorem hit (p k : Bool) :
    Triple true p k (counter 0) true p (!k) (if k then [] else counter 0) := by
  cases p <;> cases k <;> exact ⟨rfl,rfl,rfl,rfl⟩


def mask (g : Mask) (t : Int) (i : Nat) := differences (i+1) g t
def lane (g : Mask) (t : Int) (p : Bool) (i : Nat) := p ^^ mask g t i
def padding (g : Mask) (t : Int) (i : Nat) := mask g t i ^^ mask g t (i+1)

theorem delta_tail (n : Nat) (g : Mask) :
    differences (n+1) g = delta (differences n g) := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih => exact ih (delta g)

theorem pad_eq (g t i) : padding g t i = mask g (t-1) i := by
  unfold padding mask
  rw [delta_tail (i+1)]
  simp [delta]

theorem lane_zero (g t f) : lane g t (g t ^^ f) 0 = (g (t-1) ^^ f) := by
  simp [lane,mask,differences,delta,Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]

inductive Chain (g : Mask) (t : Int) : Nat → Nat → Word → Prop
 | nil (i) : Chain g t i i []
 | cons {i j w} (h : Fin 3) (pad : h.val % 2 = bit (padding g t i))
    (tail : Chain g t (i+1) j w) : Chain g t i j (cell h.val ++ w)

inductive Ash : Nat → Word → Prop
 | nil : Ash 0 []
 | cons {n w} (q : Bool) (tail : Ash n w) :
    Ash (n+1) (([z,z] ++ List.replicate (1+bit q) e) ++ w)

variable {g : Mask} {t : Int} {i j : Nat} {w : Word}

theorem cell_exit (h : Fin 3) (hp : h.val % 2 = bit (padding g t i)) (p : Bool) :
    exitBit (lane g t p i) (cell h.val) = lane g t p (i+1) := by
  unfold padding at hp
  unfold lane
  generalize mask g t i = a1, mask g t (i+1) = a2 at *
  revert h
  cases a1 <;> cases a2 <;> cases p <;> decide

theorem cell_pass (h : Fin 3) (hp : h.val % 2 = bit (padding g t i)) (p k : Bool) :
    let q := lane g t p i
    Triple q p k (cell h.val) (lane g t p (i+1)) p k
      (if kill p k then [z,z] ++ List.replicate (1+bit q) e else cell (bit q+bit p)) := by
  intro q
  refine ⟨cell_exit h hp p,?_,?_,?_⟩
  all_goals generalize q = v
  all_goals clear hp; revert h; cases v <;> cases p <;> cases k <;> decide

theorem Chain.live (h : Chain g t i j w) (p k : Bool) (ok : kill p k = false) :
    ∃ v, Chain g (t+1) i j v ∧ Triple (lane g t p i) p k w (lane g t p j) p k v := by
  induction h with
  | nil i => exact ⟨[],.nil _,by constructor <;> simp [exitBit,F]⟩
  | @cons i j w b1 hp _ ih =>
    obtain ⟨v,hv,tr⟩ := ih
    have hh := cell_pass b1 hp p k
    simp only [ok,Bool.false_eq_true,↓reduceIte] at hh
    have bound : bit (lane g t p i) + bit p < 3 := by unfold bit; split <;> split <;> decide
    refine ⟨_,.cons ⟨_,bound⟩ ?_ hv,hh.cat tr⟩
    rw [pad_eq,Int.add_sub_cancel]
    change (bit (lane g t p i)+bit p)%2 = _
    unfold lane
    cases p <;> cases mask g t i <;> rfl

theorem Chain.par (h : Chain g t i j w) (p : Bool) :
    exitBit (lane g t p i) w = lane g t p j := by
  obtain ⟨_,_,tr⟩ := h.live p true (by cases p <;> rfl)
  exact tr.c

theorem Chain.wipe (h : Chain g t i j w) :
    ∃ v, Ash (j-i) v ∧ Triple (lane g t true i) true false w (lane g t true j) true false v ∧
      ∀ l, exitBit (lane g (t+1) l i) v = lane g (t+1) l j := by
  induction h with
  | nil i => exact ⟨[],by rw [Nat.sub_self]; exact .nil,by constructor <;> simp [exitBit,F],fun _ => rfl⟩
  | @cons i j w b1 hp hc ih =>
    have le : i+1 ≤ j := by
      suffices ∀ {a b s}, Chain g t a b s → a ≤ b from this hc
      intro a b s h1; induction h1 <;> omega
    obtain ⟨v,ha,tr,hv⟩ := ih
    rw [show j-i = (j-(i+1))+1 by omega]
    refine ⟨_,.cons (lane g t true i) ha,(cell_pass b1 hp true false).cat tr,?_⟩
    intro l
    rw [exit_append,← hv l]
    congr 1
    have he := pad_eq g (t+1) i
    rw [Int.add_sub_cancel] at he
    unfold padding at he
    unfold lane
    rw [← he]
    cases l <;> cases mask g (t+1) i <;> cases mask g (t+1) (i+1) <;> rfl
end Tag10
