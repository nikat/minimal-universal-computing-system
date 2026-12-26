import Tag13.Guard
namespace Tag13
open Idx
open SixSymbol (File Gate Change applyChange biased adjust Executes)
variable {α : Type} [DecidableEq α]

def vec (x : File α) (m a t : Nat) : Values α
 | mark => m
 | reg i => x i
 | aux => a
 | fin => t

def silent : Watch α := fun j n => j = mark → n ≠ 8
def result (o : α) (v : Nat) : Watch α :=
  fun j n => j = reg o → (biased v ≤ n+2 ∧ n ≤ biased v+2)

def zeroed (x : File α) := prep (vec x 0 0 0)

def regular (g : Gate α) : Idx α → Change
 | reg i => g.changes i
 | aux => .up
 | _ => .stay
def setFlag : Idx α → Change
 | aux | mark => .up
 | _ => .stay
def reset : Idx α → Change
 | aux => .down
 | _ => .stay
def nop : Idx α → Change := fun _ => .stay
def dummy : Frames α := rows aux nop

def Safe (ok : Watch α) (x : File α) (m : Nat) :=
  (∀ n, ok fin n) ∧ (∀ n, ok aux n) ∧
  (∀ n, biased m ≤ n+2 ∧ n ≤ biased m+2 → ok mark n) ∧
  (∀ i n, biased (x i) ≤ n+2 ∧ n ≤ biased (x i)+2 → ok (reg i) n)

omit [DecidableEq α] in
theorem quiet (x : File α) : Safe silent x 0 := by
  simp [Safe,silent,biased]; omega

omit [DecidableEq α] in
theorem returning (x : File α) (o : α) (m : Nat) : Safe (result o (x o)) x m := by
  simp [Safe,result]; intros; subst_vars; omega

theorem dummy_ok {ok : Watch α} {x : File α} {m : Nat} (h : Safe ok x m) (a t : Nat) :
    Sequence ok dummy (prep (vec x m a t))
      (prep (vec x m a (t + if a == 0 then 4 else 0))) := by
  have g := guard_prog aux nop (vec x m a t) ok (by simp) h.1 h.2.1
    (by simp [nop]) (by
      intro i ij it n hn; simp [nop] at hn
      cases i with
      | mark => exact h.2.2.1 _ hn
      | reg j => exact h.2.2.2 j _ hn
      | _ => contradiction)
  have eq : upd aux nop (vec x m a t) = vec x m a (t + if a == 0 then 4 else 0) := by
    funext i; cases i <;> simp [upd,nop,vec,applyChange]
  rw [eq] at g
  exact .block g

theorem reset_ok {ok : Watch α} {x : File α} {m : Nat} (h : Safe ok x m)
    (j : α) (hx : ∀ n, ok (reg j) n) (t : Nat) :
    Sequence ok (rows (reg j) reset) (prep (vec x m (if x j == 0 then 1 else 0) t))
      (prep (vec x m 0 (t + if x j == 0 then 4 else 0))) := by
  let v := vec x m (if x j == 0 then 1 else 0) t
  have g := guard_prog (reg j) reset v ok (by simp) h.1 hx
    (by intro i _ _; cases i <;> simp [v,reset,vec]; intro hh; simp [hh]) (by
      intro i ij it n hn
      cases i with
      | mark => apply h.2.2.1; simpa [reset] using hn
      | reg k => apply h.2.2.2 k; simpa [reset] using hn
      | aux => exact h.2.1 _
      | fin => contradiction)
  have eq : upd (reg j) reset v = vec x m 0 (t + if x j == 0 then 4 else 0) := by
    funext i; cases i <;> by_cases hz : x j = 0 <;> simp [upd,reset,v,vec,applyChange,hz]
  rw [eq] at g
  exact .block g

theorem regular_ok (g : Gate α) (x : File α) (hv : g.valid x) :
    Sequence silent (rows (reg g.test) (regular g)) (zeroed x)
      (prep (vec (g.update x) 0 (if x g.test == 0 then 1 else 0)
        (if x g.test == 0 then 4 else 0))) := by
  have h := guard_prog (reg g.test) (regular g) (vec x 0 0 0) silent
    (by simp) (by simp [silent]) (by simp [silent])
    (by intro i _ _; cases i with
        | reg j => exact hv j
        | _ => simp [regular]) (by
      intro i _ _ n hn eq; subst i; simp [regular,vec,biased] at hn; omega)
  have eq : upd (reg g.test) (regular g) (vec x 0 0 0) =
      vec (g.update x) 0 (if x g.test == 0 then 1 else 0) (if x g.test == 0 then 4 else 0) := by
    funext i; cases i <;> simp [upd,regular,vec,applyChange,Gate.update]
  rw [eq] at h
  exact .block h

def line (a b : Bool) : Row α := fun i => if i=fin then b else a
def bal : Frames α := [line true false,line false false,line true false,line false false,
  line true false,line false false,line true false,line false false]
def pad2 : Frames α := [line true true,line true true]
def tail6 : Frames α := [line true false,line false true,line false true,
  line false false,line true false,line false false]

omit [DecidableEq α] in
theorem stable {ok : Watch α} {x : File α} {m : Nat} (h : Safe ok x m)
    (i : Idx α) (hi : i ≠ fin) (a t : Nat) :
    ∃ n, prep (vec x m a t) i = n+4 ∧ ∀ j, n+4 ≤ j+2 ∧ j ≤ n+6 → ok i j := by
  cases i with
  | fin => contradiction
  | aux => exact ⟨4*a,rfl,fun j _ => h.2.1 j⟩
  | mark => exact ⟨4*m,rfl,h.2.2.1⟩
  | reg k => exact ⟨4*x k,rfl,h.2.2.2 k⟩

theorem balance_ok {ok : Watch α} {x : File α} {m : Nat} (h : Safe ok x m) (t : Nat) :
    Sequence ok bal (prep (vec x m 0 (t+8))) (prep (vec x m 0 t)) := by
  refine .block ⟨aux,by simp,List.replicate 8 (true,false),?_⟩
  intro i
  by_cases hi : i = fin
  · subst i; simp [bal,line,track,adjust,prep,vec,List.replicate_succ,h.1]
  obtain ⟨n,hn,hok⟩ := stable h i hi 0 t
  have eq : prep (vec x m 0 (t+8)) i = prep (vec x m 0 t) i := by
    cases i <;> first | rfl | contradiction
  rw [eq,hn]
  cases he : decide (i = aux) <;> simp [bal,line,hi,track,adjust,List.replicate_succ]
  all_goals repeat' apply And.intro
  all_goals apply hok <;> omega

def gateCode (g : Gate α) := rows (reg g.test) (regular g) ++ dummy ++ dummy ++
  rows (reg g.test) reset ++ bal

theorem gate_ok (g : Gate α) (x : File α) (hv : g.valid x) :
    Sequence silent (gateCode g) (zeroed x) (zeroed (g.update x)) := by
  have eq : g.update x g.test = x g.test := by simp [Gate.update]
  have h := regular_ok g x hv
  rw [← eq] at h
  have q := quiet (g.update x)
  have k := ((h.append (dummy_ok q _ _)).append (dummy_ok q _ _)).append
    (reset_ok q g.test (by simp [silent]) _)
  have fin : ∀ b : Bool, (if b then 4 else 0) +
      (if (if b then 1 else 0 : Nat) == 0 then 4 else 0) +
      (if (if b then 1 else 0 : Nat) == 0 then 4 else 0) + (if b then 4 else 0) = (0+8:Nat) := by
    intro b; cases b <;> rfl
  rw [fin] at k
  exact k.append (balance_ok q 0)

end Tag13
