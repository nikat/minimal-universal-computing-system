module

public import Tag8.Execution

@[expose] public section

/-!
An executable check for a proposed reporting time and halting time.
The two-list queue avoids copying the entire word at each deletion.
A cached count avoids most decoder scans. Both optimizations are verified
against the definitions on literal words.
-/

namespace Tag8.Replay

open Eight

structure Queue where
  front : Word
  rear : Word
  hidden : Nat

def word (q : Queue) := q.front ++ q.rear.reverse
def valid (q : Queue) := q.hidden = (word q).countP banned
def start (w : Word) : Queue := ⟨w,[],w.countP banned⟩

def read (q : Queue) : Option Nat := if q.hidden = 0 then decode (word q) else none

theorem read_eq {q} (h : valid q) : read q = decode (word q) := by
  by_cases e : q.hidden = 0
  · simp [read,e]
  · have absent : (word q).any banned ≠ false := by
      intro a
      exact e (h.trans (List.countP_eq_zero.mpr (List.any_eq_false.mp a)))
    simp [read,e,decode,absent]

/-- Refill the front only when it contains fewer than two letters. -/
def ready (q : Queue) : Queue :=
  match q.front with
  | _ :: _ :: _ => q
  | _ => ⟨word q,[],q.hidden⟩

def advance (q : Queue) : Option Queue :=
  let r := ready q
  match r.front with
  | u :: t' :: t =>
    let w := prod u
    some ⟨t,w.reverse ++ r.rear,r.hidden - [u,t'].countP banned + w.countP banned⟩
  | _ => none

theorem prepared (q : Queue) :
    word (ready q) = word q ∧ (ready q).hidden = q.hidden ∧
    ((ready q).front.length < 2 → (ready q).rear = []) := by
  rcases q with ⟨_|⟨u,_|⟨t',l⟩⟩,r,n⟩ <;> simp [ready,word] <;> omega

/-- One optimized step gives the very same next word and preserves the count. -/
theorem advance_eq {q} (h : valid q) :
    (advance q).map word = step (word q) ∧ ∀ s, advance q = some s → valid s := by
  obtain ⟨w,n,short⟩ := prepared q
  unfold advance
  rw [← w]
  have e : valid (ready q) := by unfold valid; rw [n,w]; exact h
  clear h w n
  generalize ready q = r at *
  rcases r with ⟨_|⟨u,_|⟨t',l⟩⟩,r,n⟩
  · have er := short (by simp)
    simp at er
    simp [word,er,step]
  · have er := short (by simp)
    simp at er
    simp [word,er,step]
  · constructor
    · simp [step,word]
    · intro s hs
      cases hs
      simp [valid,word,List.countP_cons] at e ⊢
      omega

/-- With n steps remaining, a report is expected only when n equals d. -/
def check (d value : Nat) : Nat → Queue → Bool
  | 0,q => word q == [.b]
  | n+1,q =>
    if read q == (if n+1 = d then some value else none) then
      match advance q with
      | none => false
      | some r => check d value n r
    else false

theorem checked {d value n q} (hd : 0 < d) (hq : valid q) (h : check d value n q = true) :
    run n (word q) = some [.b] ∧
    ∀ j, j ≤ n → observe (word q) j = if n-j=d then some value else none := by
  induction n generalizing q with
  | zero =>
    have hw : word q = [.b] := beq_iff_eq.mp h
    rw [hw]
    refine ⟨rfl,?_⟩
    intro j hj
    have eq : j=0 := by omega
    subst j
    rw [ite_eq_right (by omega)]
    rfl
  | succ n ih =>
    rw [check] at h
    by_cases hit : (read q == (if n+1=d then some value else none)) = true
    · rw [ite_eq_left hit] at h
      rw [read_eq hq,beq_iff_eq] at hit
      obtain ⟨eq,inv⟩ := advance_eq hq
      cases next : advance q with
      | none => simp [next] at h
      | some r =>
        rw [next] at eq h
        have stepEq : step (word q) = some (word r) := eq.symm
        obtain ⟨stop,rest⟩ := ih (inv _ next) h
        refine ⟨by simp [run,stepEq,stop],?_⟩
        intro j hj
        cases j with
        | zero => exact hit
        | succ j =>
          rw [observe,run,stepEq,Nat.succ_sub_succ_eq_sub]
          exact rest j (by omega)
    · rw [ite_eq_right hit] at h
      contradiction

/-- Verify the complete literal trace up to and including the proposed halt. -/
def replay (w : Word) (report halt value : Nat) :=
  decide (report < halt) && check (halt-report) value halt (start w)

theorem sound {w report halt value} (h : replay w report halt value = true) :
    observe w report = some value ∧ run halt w = some [.b] ∧ FirstReport w value := by
  rw [replay,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨lt,ok⟩ := h
  have hw : word (start w) = w := by simp [start,word]
  have validW : valid (start w) := by rw [valid,hw]; rfl
  obtain ⟨stop,all⟩ := checked (by omega) validW ok
  rw [hw] at stop all
  have hit := all report (by omega)
  rw [ite_eq_left rfl] at hit
  have endRun : run (halt+1) w = none := by rw [run_add,stop]; rfl
  refine ⟨hit,stop,Returns.first ⟨report,halt,lt,?_,stop,endRun,?_⟩⟩
  · unfold observe at hit
    cases e : run report w with
    | none => simp [e] at hit
    | some u => exact ⟨u,rfl,by simpa [e] using hit⟩
  · intro j u hu ne
    by_cases he : j ≤ halt
    · have off := all j he
      rw [ite_eq_right (by omega),observe,hu] at off
      exact off
    · rw [show j = (halt+1) + (j-(halt+1)) by omega,run_add,endRun] at hu
      contradiction

end Tag8.Replay
