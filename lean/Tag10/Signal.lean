import Tag10.Position
namespace Tag10
open SixSymbol (Change Mask Gate File differences differences_pow)
set_option linter.unusedSectionVars false

def slice (m : Mask) (t : Int) : Nat → List Bool
 | 0 => []
 | n+1 => m t :: slice m (t+1) n

def pulse : Change → List Bool
 | .down => [true,false,false,true,true,false]
 | .stay => [false,true,false,true,true,false]
 | .up => [false,true,false,true,false,true]

def pair (here next : Bool) : List Bool :=
  if here then [false,false] else if next then [true,true] else [false,true]

namespace Plan
variable {α : Type} [DecidableEq α] (P : Plan α)
def action (s : Int) := P.gates[P.row s]?.join
def chan (s : Int) (i : α) : Option α → Change
 | none => if i=P.mark ∧ P.row s=0 then .down else .up
 | some j => match P.action s with
   | some g => if g.test=i then g.changes j else .stay
   | none => .stay

def pairs : List (α × Option α) := P.keys.items.flatMap fun i =>
    (none::P.keys.items.map some).map fun j => (i,j)

def findPair (s : Int) := P.pairs.find? fun ij =>
    decide (P.loc (s+P.off ij.2) = P.D ij.1)

def cmd (s : Int) : Change :=
  if P.loc s=0 then .down else
    match P.findPair s with
    | some (i,j) => P.chan (s+P.off j) i j
    | none => .up

def tail (s : Int) := pair (decide (P.loc s=0)) (decide (P.loc (s+1)=0))
def stream : Mask := fun t =>
  let s := t/8
  (pulse (P.cmd s) ++ P.tail s)[(t%8).toNat]?.getD false
def board : Board α := ⟨P.stream,fun i => 8*P.D i - 1,P.len⟩

theorem prescribed {s : Int} {i} (sel : P.loc s = P.D i) (j : Option α) (ne : P.D i ≠ P.off j) :
    P.cmd (s-P.off j) = P.chan s i j := by
  let z1 := s - (P.off j:Int)
  have eq : z1 + P.off j = s := by unfold z1; omega
  have nz : P.loc z1 ≠ 0 := by
    intro hz
    have : P.loc (z1+P.off j) = P.off j := by
      rw [P.loc_eq (by omega) (by have := P.osmall j; have := P.width_pos; omega),Int.add_sub_cancel]
      exact hz
    rw [eq,sel] at this
    exact ne (by omega)
  have sel' : P.loc (z1+P.off j) = P.D i := by rw [eq,sel]
  have hit : P.findPair z1 = some (i,j) := by
    unfold findPair
    cases h : List.find? _ P.pairs with
    | none =>
      have hm : (i,j) ∈ P.pairs := by
        apply List.mem_flatMap.mpr
        refine ⟨i,P.keys.complete _,List.mem_map.mpr ⟨j,?_,rfl⟩⟩
        cases j <;> simp [P.keys.complete]
      exact ((List.find?_eq_none.mp h) _ hm (decide_eq_true sel')).elim
    | some v =>
      obtain ⟨k,l⟩ := v
      have hx := List.find?_some h
      obtain ⟨rfl,rfl⟩ := P.diff_unique z1 nz sel' (k:=k) (l:=l) (of_decide_eq_true hx)
      rfl
  change P.cmd z1 = _
  simp [cmd,nz,hit,eq]

theorem cmd_window {s : Int} {i} (sel : P.loc s = P.D i) :
    P.cmd s = P.chan s i none := by
  simpa [off] using P.prescribed sel none (Nat.ne_of_gt (P.Dpos i))

theorem cmd_period (s : Int) : P.cmd (s+P.slots) = P.cmd s := by
  have h : P.findPair (s+P.slots) = P.findPair s := by
    unfold findPair
    congr 1; funext x
    rw [show s+↑P.slots+↑(P.off x.2) = s+↑(P.off x.2)+↑P.slots by omega,loc_period]
  rw [cmd,cmd,loc_period,h]
  cases P.findPair s with
  | none => rfl
  | some v =>
    obtain ⟨i,j⟩ := v
    simp only [show s+↑P.slots+↑(P.off j) = s+↑(P.off j)+↑P.slots by omega]
    cases j <;> simp only [chan,action,row_period]

theorem period (t : Int) : P.stream (t+P.len) = P.stream t := by
  have ht : t+(P.len:Int)=t+(P.slots:Int)*8 := by rw [length_eq,Int.natCast_mul];rfl
  unfold stream
  simp only [ht,Int.add_mul_ediv_right _ _ (by decide : (8:Int) ≠ 0),Int.add_mul_emod_self,
    cmd_period,tail,loc_period, show t/8+↑P.slots+1=t/8+1+↑P.slots by omega]

theorem last (t : Int) (p : Bool) : lane P.stream t p P.len = p := by
  have hz (s : Int) : differences P.len P.stream s = false := by
    unfold len; rw [differences_pow]
    have hp := P.period (s - P.len)
    rw [Int.sub_add_cancel] at hp
    unfold len at hp; push_cast at hp; simpa using (congrArg (fun x => P.stream s ^^ x) hp.symm).trans (Bool.xor_self _)
  rw [lane,mask,delta_tail]
  simp [SixSymbol.delta,hz]

theorem sample (s : Int) (k : Nat) (h : k < 8) :
    P.stream (8*s+k) = (pulse (P.cmd s) ++ P.tail s)[k]?.getD false := by
  unfold stream
  have le : (k:Int) < 8 := by omega
  simp only [show 8*s+↑k = ↑k+s*8 by omega,Int.add_mul_ediv_right _ _ (by decide : (8:Int) ≠ 0),
    Int.add_mul_emod_self,Int.emod_eq_of_lt (by omega) le,Int.ediv_eq_zero_of_lt (by omega) le,
    Int.zero_add]
  rfl

theorem samples (s : Int) : slice P.stream (8*s) 6 = pulse (P.cmd s) ∧
    slice P.stream (8*s+6) 2 = P.tail s := by
  have a (k : Nat) (h : k < 8) := P.sample s k h
  simp only [slice]
  rw [show 8*s+1+1+1+1+1=8*s+↑(5:Nat) by omega,show 8*s+1+1+1+1=8*s+↑(4:Nat) by omega,
    show 8*s+1+1+1=8*s+↑(3:Nat) by omega,show 8*s+1+1=8*s+↑(2:Nat) by omega,
    show 8*s+6+1=8*s+↑(7:Nat) by omega]
  have a0 := a 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at a0
  rw [show 8*s+6=8*s+↑(6:Nat) by omega, show 8*s+1=8*s+↑(1:Nat) by omega]
  rw [a 7 (by decide),a 6 (by decide),a 5 (by decide),a 4 (by decide),a 3 (by decide),
    a 2 (by decide),a 1 (by decide),a0]
  unfold tail pair
  cases P.cmd s <;> split <;> first | exact ⟨rfl,rfl⟩ | split <;> exact ⟨rfl,rfl⟩

theorem sign_eq (t : Int) (j : α) (f : Bool) :
    sign P.board t (P.stream t ^^ f) j = (P.stream (t-8*P.D j) ^^ f) := by
  have hp : 8*P.D j = 2^(3+2*ReversibleCounter.pos j P.keys.items) := by
    rw [Nat.pow_add,Nat.pow_mul _ 2]; rfl
  have := P.Dpos j
  change ((P.stream t ^^ f) ^^ differences (8*P.D j - 1 + 1) P.stream t) = _
  rw [show 8*P.D j - 1 + 1 = 8*P.D j by omega,hp,differences_pow]
  have he := congrArg (fun n : Nat => (n:Int)) hp
  simp only [Int.natCast_mul,Int.natCast_pow] at he
  rw [← he]
  simp [Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]
end Plan
end Tag10
