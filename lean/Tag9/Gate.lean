module

public import Tag9.Run

@[expose] public section

namespace Tag9
open Nine (bit)

-- A row is addressed either by the control channel or by a register.
abbrev Rows (α : Type) := Option α → List Tick

def complement (s : List Bool) : List Tick := s.map (fun b => (b,!b))

def wrap (long test : Bool) (middle : List Bool) :=
  [test,true,test,true] ++ (if long then [test] else []) ++ middle ++
    (if long then [!test] else []) ++ [false,!test,false,!test]

def core : Change → List Bool
  | .down => [true,false,false,true]
  | .stay => [false,false,true,true]
  | .up   => [false,true,true,false]

def control (long : Bool) := complement (wrap long false (core .down))
def tested (long : Bool) := complement (wrap long true [true,true,false,false])
def passive (long : Bool) (c : Change) := complement (wrap long false (core c))
def duration (long : Bool) := 12 + 2 * bit long

def marks (long fire : Bool) :=
  let zeros := List.replicate (4 + bit long) false
  zeros ++ [fire,false,fire,false] ++ zeros

def change (fire : Bool) (c : Change) (n : Nat) :=
  if fire then match c with
    | .down => n-4
    | .stay => n
    | .up => n+4
  else n

set_option maxHeartbeats 3000000 in
theorem testRow (long : Bool) (v : Nat) :
    let n := 6 + bit long + 4*v
    Track true false (marks long (decide (v = 0))) (control long) (tested long) n n := by
  cases long <;> cases v <;>
    simp [Track,marks,control,core,tested,complement,wrap,List.replicate_succ,bit,
      Valid,low,advance,shift] <;> omega

set_option maxHeartbeats 5000000 in
theorem otherRow (long fire : Bool) (c : Change) (n : Nat) (base : 6 ≤ n)
    (allowed : fire = true → c = .down → 7 ≤ n) :
    Track false false (marks long fire) (control long) (passive long c) n (change fire c n) := by
  cases long <;> cases fire <;> cases c <;>
    simp [Track,marks,control,core,passive,complement,wrap,List.replicate_succ,bit,
      Valid,low,advance,shift,change] <;> first | omega | simp_all

variable {α : Type} [DecidableEq α]

namespace Bank
variable (U : Bank α)

def long (i : α) := decide (i ≠ U.flag ∧ i ≠ U.out)
def normal (x : File α) : File α := fun i => 6 + bit (U.long i) + 4*x i

def gate (g : Gate α) : Rows α
  | none => control (U.long g.test)
  | some i => if i = g.test then tested (U.long g.test)
              else passive (U.long g.test) (g.changes i)

def sizeOf (g : Gate α) := duration (U.long g.test)

theorem gate_length (g : Gate α) (o : Option α) :
    (U.gate g o).length = U.sizeOf g := by
  unfold sizeOf gate
  cases o with
  | none => cases U.long g.test <;> rfl
  | some i =>
    dsimp only
    split <;> cases U.long g.test <;> cases g.changes i <;> rfl

def result (g : Gate α) (x : File α) : File α :=
  fun i => if i = g.test then U.normal x i
           else change (decide (x g.test = 0)) (g.changes i) (U.normal x i)

theorem result_eq (g : Gate α) (x : File α) (valid : g.valid x) :
    U.result g x = U.normal (g.update x) := by
  funext i
  by_cases ht : i=g.test
  · simp [ht,result,normal,Gate.update]
  by_cases hf : x g.test = 0
  · have h := valid i hf
    cases hc : g.changes i <;>
      simp [result,normal,Gate.update,ht,hf,hc,change,applyChange] <;> first | omega | skip
    have := h hc
    omega
  · simp [result,normal,Gate.update,ht,hf,change]
end Bank

def Board.Matches (B : Board α) (t n : Nat) (rows : Rows α) :=
  ∀ o, samples (B.signal o) t n = rows o

omit [DecidableEq α] in
theorem Board.Matches.split {B : Board α} {t n m : Nat} {r s : Rows α}
    (h : B.Matches t (n+m) (fun o => r o ++ s o)) (len : ∀ o, (r o).length = n) :
    B.Matches t n r ∧ B.Matches (t+n) m s := by
  have aux (o) := h o
  have size (f : Nat → Tick) (k a : Nat) : (samples f a k).length = k := by
    induction k generalizing a with
    | zero => rfl
    | succ k ih => simp [samples,ih]
  have both (o) : samples (B.signal o) t n = r o ∧ samples (B.signal o) (t+n) m = s o := by
    specialize aux o
    rw [samples_add] at aux
    exact List.append_inj aux ((size ..).trans (len o).symm)
  exact ⟨fun o => (both o).1,fun o => (both o).2⟩

theorem Board.gate_run {B : Board α} {t : Nat} {g : Gate α} {x : File α}
    (matchG : B.Matches t (B.sizeOf g) (B.gate g))
    (allow : ∀ i, i ≠ g.test → x g.test = 0 → g.changes i = .down → 7 ≤ B.normal x i) :
    B.Runs t (t+B.sizeOf g) (B.normal x) (B.result g x) := by
  apply B.run_track t _ g.test (marks (B.long g.test) (decide (x g.test = 0)))
  · unfold Bank.sizeOf duration; omega
  intro i
  rw [matchG,matchG]
  by_cases eq : i=g.test
  · subst i
    simpa [Bank.gate,Bank.result,Bank.normal] using testRow (B.long g.test) (x g.test)
  · have hn : 6 ≤ B.normal x i := by unfold Bank.normal; omega
    have a := otherRow (B.long g.test) (decide (x g.test = 0)) (g.changes i)
      (B.normal x i) hn (fun h => allow i eq (of_decide_eq_true h))
    simpa [Bank.gate,Bank.result,eq] using a

theorem Board.gate_valid {B : Board α} {t : Nat} {g : Gate α} {x : File α}
    (matchG : B.Matches t (B.sizeOf g) (B.gate g)) (v : g.valid x) :
    B.Runs t (t+B.sizeOf g) (B.normal x) (B.normal (g.update x)) := by
  rw [← B.result_eq g x v]
  apply Board.gate_run matchG
  intro i _ h e
  have := v i h e
  unfold Bank.normal; omega
end Tag9
