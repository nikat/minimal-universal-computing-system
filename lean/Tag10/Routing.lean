module

public import Tag10.Execution

@[expose] public section

/-!
One reversible transition per gate list. A route has a source test, a parallel
update and an independent target test. We only need uniqueness at the two
endpoints of the transition being executed. The scratch register starts and
ends at one, even for unselected routes.
-/
namespace Tag10

theorem Executes.thenDo {A} [DecidableEq A] {gs hs : Code A} {x y z}
    (a : Executes gs x y) (b : Executes hs y z) : Executes (gs ++ hs) x z := by
  induction a with
  | nil => exact b
  | idle _ ih => exact .idle (ih b)
  | gate ok _ ih => exact .gate ok (ih b)

namespace Routing
variable {S D E : Type}

/-- One control-state check and one data check. No index means constant zero. -/
structure Test (S D : Type) where
  state : S
  index : Option D
  zero : Bool

def read (x : File D) : Option D → Nat
  | none => 0
  | some d => x d

def Test.matches (a : Test S D) (s : S) (x : File D) : Prop :=
  s = a.state ∧ (read x a.index = 0 ↔ a.zero = true)

structure Route (S D : Type) where
  src : Test S D
  dst : Test S D
  change : D → Change

inductive Wire (S D E : Type)
  | state (s : S) | data (d : D) | latch (i : E) | tmp | zero
  deriving DecidableEq

open Wire

variable [DecidableEq S] [DecidableEq D] [DecidableEq E]

def flag (i j : S) : Nat := if j=i then 0 else 1

def pack (s : S) (x : File D) (l : File E) (n : Nat) : File (Wire S D E)
  | .state j => flag j s
  | .data d => x d
  | .latch i => l i
  | .tmp => n
  | .zero => 0

def bump (w : Wire S D E) (c : Change) : Gate (Wire S D E) :=
  ⟨w,fun j => if j=tmp then c else .stay⟩

def plus (w : Wire S D E) : Code (Wire S D E) := [some (bump w .up)]
def minus (w : Wire S D E) : Code (Wire S D E) := [some (bump w .down)]

theorem scratch {s : S} {x : File D} {l : File E} {n : Nat} {w : Wire S D E}
    (ne : w ≠ tmp) (c : Change) (v : c = .down → pack s x l n w = 0 → n > 0) :
    Executes [some (bump w c)] (pack s x l n)
      (pack s x l (if pack s x l n w = 0 then applyChange c n else n)) := by
  have good : (bump w c).valid (pack s x l n) := by
    intro j h hc
    by_cases e : j=tmp
    · subst j; exact v (by simpa [bump] using hc) h
    · simp [bump,e] at hc
  refine Executes.gate good ?_
  suffices (bump w c).update (pack s x l n) =
      pack s x l (if pack s x l n w = 0 then applyChange c n else n) by
    rw [this]; exact .nil _
  funext i
  by_cases h : pack s x l n w = 0 <;> cases i <;> simp [Gate.update,bump,Ne.symm ne,applyChange,pack] <;> split <;> rfl

def wire (d : Option D) : Wire S D E := d.elim zero data

theorem plusRead (s : S) (x : File D) (l : File E) (n : Nat) (d : Option D) :
    Executes (plus (wire d)) (pack s x l n)
      (pack s x l (if read x d = 0 then n+1 else n)) := by
  cases d <;> exact scratch (by simp [wire,Option.elim]) .up (by simp)

theorem minusRead (s : S) (x : File D) (l : File E) (n : Nat) (d : Option D) :
    Executes (minus (wire d)) (pack s x l (n+1))
      (pack s x l (if read x d = 0 then n else n+1)) := by
  cases d <;> exact scratch (by simp [wire,Option.elim]) .down (by simp)

def prepare (a : Test S D) : Code (Wire S D E) :=
  minus (state a.state) ++
    if a.zero then plus zero ++ minus (wire a.index) else plus (wire a.index)

def restore (a : Test S D) : Code (Wire S D E) :=
  (if a.zero then plus (wire a.index) ++ minus zero else minus (wire a.index)) ++
    plus (state a.state)

def cost (a : Test S D) (s : S) (x : File D) :=
  flag a.state s + (if a.zero then (if read x a.index = 0 then 0 else 1)
    else (if read x a.index = 0 then 1 else 0))

omit [DecidableEq D] in
theorem cost_iff (a : Test S D) (s : S) (x : File D) :
    cost a s x = 0 ↔ a.matches s x := by
  cases h : a.zero <;> by_cases b : read x a.index = 0 <;>
    simp [cost,h,b,flag,Test.matches]

theorem prep (a : Test S D) (s : S) (x : File D) (l : File E) :
    Executes (prepare a) (pack s x l 1) (pack s x l (cost a s x)) := by
  have st : Executes (minus (state a.state)) (pack s x l 1) (pack s x l (flag a.state s)) := by
    simpa [minus,pack,flag,applyChange] using
      (scratch (s:=s) (x:=x) (l:=l) (n:=1) (w:=state a.state) (by simp) .down (by simp))
  unfold prepare cost
  refine st.thenDo ?_
  cases h : a.zero with
  | false =>
    have u := plusRead s x l (flag a.state s) a.index
    by_cases b : read x a.index = 0 <;> simpa [b] using u
  | true =>
    have u := (plusRead s x l (flag a.state s) none).thenDo (minusRead s x l (flag a.state s) a.index)
    by_cases b : read x a.index = 0 <;> (simp [b] at u ⊢; exact u)

theorem post (a : Test S D) (s : S) (x : File D) (l : File E) :
    Executes (restore a) (pack s x l (cost a s x)) (pack s x l 1) := by
  have st : Executes (plus (state a.state)) (pack s x l (flag a.state s)) (pack s x l 1) := by
    have u := scratch (s:=s) (x:=x) (l:=l) (n:=flag a.state s) (w:=state a.state) (by simp) .up (by simp)
    by_cases b : s=a.state <;> simpa [plus,pack,flag,b,applyChange] using u
  unfold restore cost
  refine Executes.thenDo ?_ st
  cases h : a.zero <;> by_cases b : read x a.index = 0
  · simpa [b] using minusRead s x l (flag a.state s) a.index
  · have hh : pack s x l (flag a.state s) (wire a.index) = read x a.index := by cases a.index <;> rfl
    simpa [minus,hh,b] using (scratch (s:=s) (x:=x) (l:=l) (n:=flag a.state s) (w:=wire a.index)
      (by cases a.index <;> simp [wire,Option.elim]) .down (by simp [hh,b]))
  · refine Executes.thenDo ?_ (minusRead s x l (flag a.state s) none)
    simpa [b] using plusRead s x l (flag a.state s) a.index
  · refine Executes.thenDo ?_ (minusRead s x l (flag a.state s) none)
    simpa [b] using plusRead s x l (flag a.state s+1) a.index

theorem off {A} [DecidableEq A] {g : Gate A} {x : File A} (h : x g.test ≠ 0) :
    Executes [some g] x x := by
  refine Executes.gate (fun _ e => (h e).elim) ?_
  have e : g.update x = x := by funext j; simp [Gate.update,h]
  rw [e]; exact .nil _

def switch (a : Test S D) (i : E) (c : Change) : Code (Wire S D E) :=
  prepare a ++ ([some ⟨tmp,fun j => if j=latch i then c else .stay⟩] ++ restore a)

theorem skipped (a : Test S D) (s : S) (x : File D) (l : File E) (i : E) (c : Change)
    (h : ¬ a.matches s x) :
    Executes (switch a i c) (pack s x l 1) (pack s x l 1) :=
  (prep a s x l).thenDo ((off (g:=⟨tmp,fun j => if j=latch i then c else .stay⟩)
    (fun e => h ((cost_iff a s x).mp e))).thenDo (post a s x l))

def clear (_ : E) := 1
def setBit (i : E) (j : E) := flag i j

theorem switched (a : Test S D) (s : S) (x : File D) (i : E) (c : Change)
    (l r : File E) (h : a.matches s x) (v : c = .down → 0 < l i)
    (ok : ∀ j, r j = if j=i then applyChange c (l j) else l j) :
    Executes (switch a i c) (pack s x l 1) (pack s x r 1) := by
  refine (prep a s x l).thenDo (Executes.thenDo ?_ (post a s x r))
  rw [(cost_iff ..).mpr h]
  let g : Gate (Wire S D E) := ⟨tmp,fun j => if j=latch i then c else .stay⟩
  have good : g.valid (pack s x l 0) := by
    intro j _ hc
    by_cases b : j=latch i
    · subst j; exact v (by simpa [g] using hc)
    · simp [g,b] at hc
  have act : g.update (pack s x l 0) = pack s x r 0 := by
    funext j
    cases j <;> simp [g,Gate.update,pack,applyChange,ok]
    rename_i j; by_cases b : j=i <;> simp [b]
  refine Executes.gate good ?_
  rw [act]; exact .nil _

/-- Apply one selected block of a list. Every earlier block fixes the input
and every later block fixes the output. -/
theorem pass {A : Type} [DecidableEq A] (ls : Enum E) (k : E → Code A)
    (i : E) (u v : File A) (hit : Executes (k i) u v)
    (rest : ∀ j, j ≠ i → Executes (k j) u u ∧ Executes (k j) v v) :
    Executes (ls.items.flatMap k) u v := by
  have skip (l : List E) (hi : i ∉ l) :
      Executes (l.flatMap k) u u ∧ Executes (l.flatMap k) v v := by
    induction l with
    | nil => exact ⟨.nil _,.nil _⟩
    | cons a l ih =>
      simp only [List.mem_cons,not_or] at hi
      obtain ⟨p,q⟩ := rest a (Ne.symm hi.1)
      exact ⟨p.thenDo (ih hi.2).1,q.thenDo (ih hi.2).2⟩
  have mem := ls.complete i
  have nd := ls.unique
  generalize ls.items = l at *
  induction l with
  | nil => contradiction
  | cons a l ih =>
    obtain ⟨na,nd⟩ := List.nodup_cons.mp nd
    by_cases e : a=i
    · subst a; exact hit.thenDo (skip l na).2
    · exact (rest a e).1.thenDo (ih ((List.mem_cons.mp mem).resolve_left (Ne.symm e)) nd)

/-- A selected gate moves the zero flag and applies the data update together. -/
def shift (a b : S) (j : S) :=
  if a=b then Change.stay else if j=a then .up else if j=b then .down else .stay

def move (z : Route S D) (i : E) : Gate (Wire S D E) :=
  ⟨latch i,fun w => match w with
   | .state j => shift z.src.state z.dst.state j
   | .data d => z.change d
   | _ => .stay⟩

theorem moved (z : Route S D) (x y : File D) (i : E)
    (v : ∀ d, z.change d = .down → 0 < x d)
    (eff : ∀ d, y d = applyChange (z.change d) (x d)) :
    Executes [some (move z i)] (pack z.src.state x (setBit i) 1)
      (pack z.dst.state y (setBit i) 1) := by
  have good : (move z i).valid (pack z.src.state x (setBit i) 1) := by
    intro j _ h
    cases j with
    | state k =>
      simp [move,shift] at h
      simp [pack,flag]; split <;> simp_all; split at h <;> contradiction
    | data d => exact v d h
    | _ => contradiction
  refine Executes.gate good ?_
  have act : (move z i).update (pack z.src.state x (setBit i) 1) =
      pack z.dst.state y (setBit i) 1 := by
    funext w
    cases w with
    | state j =>
      by_cases a : z.src.state=z.dst.state <;> by_cases b : j=z.src.state <;> by_cases c : j=z.dst.state <;> simp_all [Gate.update,pack,move,setBit,flag,shift,applyChange,eq_comm]
    | data d => simp [Gate.update,pack,move,setBit,flag,eff]
    | latch j => by_cases b : j=i <;> simp [Gate.update,pack,move,setBit,flag,b,applyChange]
    | _ => simp [Gate.update,pack,move,setBit,flag,applyChange]
  rw [act]; exact .nil _

def circuit (ls : Enum E) (r : E → Route S D) : Code (Wire S D E) :=
  ls.items.flatMap (fun i => switch (r i).src i .down) ++
  ls.items.flatMap (fun i => [some (move (r i) i)]) ++
  ls.items.flatMap (fun i => switch (r i).dst i .up)

theorem routed (ls : Enum E) (r : E → Route S D) (i : E) (s t : S) (x y : File D)
    (fwd : ∀ j, (r j).src.matches s x ↔ j=i)
    (bwd : ∀ j, (r j).dst.matches t y ↔ j=i)
    (v : ∀ d, (r i).change d = .down → 0 < x d)
    (eff : ∀ d, y d = applyChange ((r i).change d) (x d)) :
    Executes (circuit ls r) (pack s x clear 1) (pack t y clear 1) := by
  have a := (fwd i).mpr rfl
  have b := (bwd i).mpr rfl
  have act := moved (r i) x y i v eff
  rw [← a.1, ← b.1] at act
  unfold circuit
  refine Executes.thenDo (y:=pack t y (setBit i) 1) (Executes.thenDo (y:=pack s x (setBit i) 1) ?_ ?_) ?_
  · exact pass ls (fun j => switch (r j).src j .down) i _ (pack s x (setBit i) 1)
      (switched _ _ _ _ _ _ _ a (by simp [clear]) (by intro j; by_cases e : j=i <;>
        simp [clear,setBit,flag,applyChange,e])) (fun j h =>
        ⟨skipped _ _ _ _ _ _ (fun e => h ((fwd j).mp e)),skipped _ _ _ _ _ _ (fun e => h ((fwd j).mp e))⟩)
  · exact pass ls (fun j => [some (move (r j) j)]) i _ _ act (fun j h =>
      ⟨off (by simp [move,pack,setBit,flag,h]),off (by simp [move,pack,setBit,flag,h])⟩)
  · exact pass ls (fun j => switch (r j).dst j .up) i _ _
      (switched _ _ _ _ _ _ _ b (by simp) (by intro j; by_cases e : j=i <;>
        simp [clear,setBit,flag,applyChange,e])) (fun j h =>
        ⟨skipped _ _ _ _ _ _ (fun e => h ((bwd j).mp e)),skipped _ _ _ _ _ _ (fun e => h ((bwd j).mp e))⟩)

end Routing
end Tag10
