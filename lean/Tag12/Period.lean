import Tag12.Code
namespace Tag12
open Idx
open SixSymbol (File Gate Change applyChange adjust Executes Code)
variable {α : Type} [DecidableEq α]

def testCode (j : α) : Frames α := rows (reg j) setFlag ++ dummy ++ bal ++ dummy ++ dummy ++
  rows (reg j) reset ++ bal

theorem tail_ok (x : File α) :
    Sequence silent tail6 (prep (vec x 0 0 4)) (zeroed x) := by
  refine .block ⟨aux,by simp,[(true,false),(false,false),(true,false),(true,false),
    (true,false),(true,false)],?_⟩
  intro i
  by_cases hi : i = fin
  · subst i; simp [tail6,line,track,adjust,prep,vec,zeroed,silent]
  obtain ⟨n,hn,hok⟩ := stable (quiet x) i hi 0 0
  have eq : prep (vec x 0 0 4) i = prep (vec x 0 0 0) i := by
    cases i <;> first | rfl | contradiction
  unfold zeroed
  rw [eq,hn]
  cases he : decide (i = aux) <;> simp [tail6,line,hi,track,adjust]
  all_goals repeat' apply And.intro
  all_goals apply hok <;> omega

theorem continue_ok (x : File α) (j : α) (hn : x j ≠ 0) :
    Sequence silent (testCode j ++ tail6) (zeroed x) (zeroed x) := by
  have h := guard_prog (reg j) setFlag (vec x 0 0 0) silent (by simp)
    (by simp [silent]) (by simp [silent])
    (by simp [vec,hn]) (by
      intro i _ _ n hs e; subst i; simp [vec,hn,exponent] at hs; omega)
  have eq : upd (reg j) setFlag (vec x 0 0 0) = vec x 0 0 0 := by
    funext i; cases i <;> simp [upd,vec,hn]
  rw [eq] at h
  have q := quiet x
  have z := reset_ok q j (by simp [silent]) 8
  simp [hn] at z
  have firstHalf := ((Sequence.block h).append (dummy_ok q 0 0)).append (balance_ok q 0 0)
  have secondHalf := ((dummy_ok q 0 0).append (dummy_ok q 0 4)).append z
  exact ((firstHalf.append secondHalf).append (balance_ok q 0 4)).append (tail_ok x)

theorem return_ok (x : File α) (j o : α) (ne : j ≠ o) (hz : x j = 0) :
    Sequence (result o (x o)) (testCode j) (zeroed x) (prep (vec x 1 0 0)) := by
  have h := guard_prog (reg j) setFlag (vec x 0 0 0) (result o (x o)) (by simp)
    (by simp [result]) (by simp [result,ne])
    (by intro i _ _; cases i <;> simp [setFlag]) (by
      intro i _ _ n hs he; subst i; simpa [setFlag,vec] using hs)
  have eq : upd (reg j) setFlag (vec x 0 0 0) = vec x 1 1 4 := by
    funext i; cases i <;> simp [upd,vec,hz,setFlag,applyChange]
  rw [eq] at h
  have q := returning x o 1
  have z := reset_ok q j (by simp [result,ne]) 0
  simp [hz] at z
  have firstHalf := ((Sequence.block h).append (dummy_ok q 1 4)).append (balance_ok q 1 0)
  have d := dummy_ok q 1 0
  exact (firstHalf.append ((d.append d).append z)).append (balance_ok q 0 0)

def compileG : Code α → Frames α
  | [] => []
  | none::gs => compileG gs
  | some g::gs => gateCode g ++ compileG gs

theorem compileG_ok {gs : Code α} {x y : File α} (h : Executes gs x y) :
    Sequence silent (compileG gs) (zeroed x) (zeroed y) := by
  induction h with
  | nil => exact .nil _
  | idle _ ih => exact ih
  | gate hv _ ih => exact (gate_ok _ _ hv).append ih

def pads : Nat → Frames α
  | 0 => []
  | n+1 => pad2 ++ pads n

theorem pads_ok (x : File α) (n : Nat) :
    Sequence silent (pads n) (zeroed x) (zeroed x) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    refine Sequence.append (.block ⟨aux,by simp,[(false,false),(true,false)],?_⟩) ih
    intro i
    by_cases hi : i = fin
    · subst i; simp [pad2,line,track,adjust,prep,vec,zeroed,silent]
    obtain ⟨a,ha,hk⟩ := stable (quiet x) i hi 0 0
    unfold zeroed; rw [ha]
    cases he : decide (i = aux) <;> simp [pad2,line,hi,track,adjust]
    all_goals repeat' apply And.intro
    all_goals apply hk <;> omega

def body (gs : Code α) (j : α) := compileG gs ++ (testCode j ++ tail6)
def power (gs : Code α) (j : α) := (body gs j).length.log2 + 1
def extra (gs : Code α) (j : α) := (2^(power gs j) - (body gs j).length) / 2
def period (gs : Code α) (j : α) := body gs j ++ pads (extra gs j)

theorem power_two (gs : Code α) (j : α) : 2 ≤ 2 ^ (power gs j) := by
  unfold power; rw [Nat.pow_succ]
  have := Nat.two_pow_pos (body gs j).length.log2
  omega

theorem period_size (gs : Code α) (j : α) : (period gs j).length = 2 ^ power gs j := by
  have he : (compileG gs).length % 2 = 0 := by
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      cases g with
      | none => exact ih
      | some g =>
        rw [compileG,List.length_append,show (gateCode g).length = 32 by rfl];omega
  have padlen (n : Nat) : (pads (α:=α) n).length = 2*n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pads,List.length_append,ih,show (pad2 (α:=α)).length = 2 by rfl]; omega
  have be : (body gs j).length % 2 = 0 := by
    have hx : List.length (testCode j ++ tail6 (α:=α)) = 44 := by rfl
    rw [body,List.length_append,hx]; omega
  have lt : (body gs j).length < 2^power gs j := Nat.lt_log2_self
  rw [period,List.length_append,padlen,extra]
  have ev : 2^power gs j % 2 = 0 := by unfold power; rw [Nat.pow_succ]; omega
  omega
end Tag12
