module

public import Tag9.Counter

@[expose] public section

/-!
# Testing an edge with gates

Each state has a flag, zero at the current state and one elsewhere.
For a single test, add its failure bit to the flag, use the resulting
zero test to change the edge latch, and restore the flag.
-/
namespace Tag9

inductive Reg (Q R E : Type) where
  | pc (q : Q)
  | data (r : R)
  | latch (e : E)
  | zero
  deriving DecidableEq

variable {α Q R E : Type} [DecidableEq α] [DecidableEq Q] [DecidableEq R] [DecidableEq E]

theorem Executes.single {g : Gate α} {x y : File α} (ok : g.valid x) (eq : g.update x = y) :
    Executes [g] x y := by
  subst y
  exact .gate ok (.nil _)

theorem Executes.prepend {g : Gate α} {gs : Code α} {x y z : File α}
    (a : Executes [g] x y) (b : Executes gs y z) : Executes (g::gs) x z := a.append b

namespace Select

def pulse (src dst : α) (d : Change) : Gate α :=
  ⟨src,fun i => if i=dst then d else .stay⟩

theorem pulse_step (src dst : α) (d : Change) (x : File α) (ne : dst ≠ src)
    (ok : x src = 0 → d = .down → 0 < x dst) :
    Executes [pulse src dst d] x
      (if x src = 0 then put x dst (applyChange d (x dst)) else x) := by
  apply Executes.single
  · intro i fire down
    by_cases h : i=dst
    · subst i; exact ok fire (by simpa [pulse] using down)
    · simp [pulse,h] at down
  · funext i
    by_cases hi : i=dst <;> by_cases h : x src=0 <;>
      simp [Gate.update,pulse,h,hi,ne,put,applyChange]

def flag (q p : Q) : Nat := if q=p then 0 else 1

def file (c : Config Q R) (l : File E) : File (Reg Q R E)
  | .pc p => flag c.pc p
  | .data i => c.data i
  | .latch j => l j
  | .zero => 0

def temporary (c : Config Q R) (l : File E) (q : Q) (n : Nat) :=
  put (file c l) (.pc q) n

theorem restore (c : Config Q R) (l : File E) (q : Q) :
    temporary c l q (flag c.pc q) = file c l := by
  funext i; by_cases e : i = .pc q <;> simp [temporary,put,e,file]

def source : Option R → Reg Q R E
  | none => .zero
  | some r => .data r

def value (c : Config Q R) : Option R → Nat
  | none => 0
  | some r => c.data r

def adjust (q : Q) (r : Option R) (d : Change) : Gate (Reg Q R E) :=
  pulse (source r) (.pc q) d

theorem adjust_flag (c : Config Q R) (l : File E) (q : Q) (n : Nat)
    (r : Option R) (d : Change) (ok : d = .down → 0 < n) :
    Executes [adjust q r d] (temporary c l q n)
      (temporary c l q (if value c r = 0 then applyChange d n else n)) := by
  have test : temporary c l q n (source r) = value c r := by cases r <;> simp [temporary,source,put,file,value]
  have dst : temporary c l q n (.pc q) = n := by simp [temporary,put]
  have a := pulse_step (source r) (.pc q) d (temporary c l q n) (by cases r <;> simp [source])
    (by rw [dst];exact fun _ => ok)
  rw [test,dst] at a
  unfold adjust
  by_cases fire : value c r = 0
  · rw [ite_eq_left fire] at a ⊢
    have same : put (temporary c l q n) (.pc q) (applyChange d n) =
        temporary c l q (applyChange d n) := by
      funext i; by_cases e : i=.pc q <;> simp [put,temporary,e]
    rw [same] at a
    exact a
  · rw [ite_eq_right fire] at a ⊢;exact a

theorem adjust_latch (c : Config Q R) (l : File E) (q : Q) (n : Nat)
    (i : E) (d : Change) (ok : d = .down → 0 < l i) :
    Executes [pulse (.pc q) (.latch i) d] (temporary c l q n)
      (temporary c (if n = 0 then put l i (applyChange d (l i)) else l) q n) := by
  have test : temporary c l q n (.pc q) = n := by simp [temporary,put]
  have dst : temporary c l q n (.latch i) = l i := by simp [temporary,put,file]
  have a := pulse_step (.pc q) (.latch i) d (temporary c l q n) (by simp)
    (by rw [dst];exact fun _ => ok)
  rw [test,dst] at a
  by_cases fire : n = 0
  · rw [ite_eq_left fire] at a ⊢
    have same : put (temporary c l q n) (.latch i) (applyChange d (l i)) =
        temporary c (put l i (applyChange d (l i))) q n := by
      funext j; cases j <;> simp [temporary,put,file]
    rw [same] at a;exact a
  · rw [ite_eq_right fire] at a ⊢;exact a

def before (q : Q) : Op R → Code (Reg Q R E)
  | .testZ r => [adjust q none .up,adjust q (some r) .down]
  | .testP r | .dec r => [adjust q (some r) .up]
  | _ => []

def after (q : Q) : Op R → Code (Reg Q R E)
  | .testZ r => [adjust q (some r) .up,adjust q none .down]
  | .testP r | .dec r => [adjust q (some r) .down]
  | _ => []

def penalty (c : Config Q R) (q : Q) (op : Op R) :=
  flag c.pc q + if op.ready c.data then 0 else 1

theorem test_before (c : Config Q R) (l : File E) (q : Q) (op : Op R) :
    Executes (before q op) (file c l) (temporary c l q (penalty c q op)) := by
  have a := adjust_flag c l q (flag c.pc q)
  rw [restore] at a
  cases op with
  | nop | inc => simp [before,penalty,Op.ready,restore];exact .nil _
  | dec r | testP r =>
    have h := a (some r) .up (by simp)
    by_cases hz : c.data r = 0 <;> simpa [before,value,penalty,Op.ready,hz,applyChange] using h
  | testZ r =>
    have h := a none .up (by simp)
    simp only [value,↓reduceIte,applyChange] at h
    have b := adjust_flag c l q (flag c.pc q+1) (some r) .down (by simp)
    by_cases hz : c.data r = 0 <;>
      simpa [before,value,penalty,Op.ready,hz,applyChange] using h.prepend b

theorem test_after (c : Config Q R) (l : File E) (q : Q) (op : Op R) :
    Executes (after q op) (temporary c l q (penalty c q op)) (file c l) := by
  cases op with
  | nop | inc => simp [after,penalty,Op.ready,restore];exact .nil _
  | dec r | testP r =>
    by_cases hz : c.data r = 0
    · have a := adjust_flag c l q (flag c.pc q+1) (some r) .down (by simp)
      simpa [after,value,penalty,Op.ready,hz,applyChange,restore] using a
    · have a := pulse_step (source (some r)) (.pc q) .down (file c l)
        (by simp [source]) (by simp [source,file,hz])
      simpa [after,adjust,penalty,Op.ready,hz,restore,file,source] using a
  | testZ r =>
    have a := adjust_flag c l q (penalty c q (.testZ r)) (some r) .up (by simp)
    have b := adjust_flag c l q (flag c.pc q+1) none .down (by simp)
    by_cases hz : c.data r = 0
    all_goals
      simp [penalty,value,Op.ready,hz,applyChange,restore] at a b ⊢
      exact a.prepend b

def selectEdge (u : Edge Q R) (i : E) (d : Change) :=
  before u.src u.op ++ (pulse (.pc u.src) (.latch i) d :: after u.src u.op)

theorem select_run (u : Edge Q R) (c : Config Q R) (i : E) (d : Change)
    (l : File E) (ok : d = .down → 0 < l i) :
    Executes (selectEdge u i d) (file c l)
      (file c (if c.pc=u.src ∧ u.op.ready c.data=true then put l i (applyChange d (l i)) else l)) := by
  have he : penalty c u.src u.op = 0 ↔ c.pc=u.src ∧ u.op.ready c.data=true := by
    by_cases e : c.pc = u.src <;> cases a : u.op.ready c.data <;> simp [penalty,flag,e,a]
  have b := adjust_latch c l u.src (penalty c u.src u.op) i d ok
  simp only [he] at b
  exact (test_before c l _ _).append (b.prepend (test_after c _ _ _))

end Select
end Tag9
