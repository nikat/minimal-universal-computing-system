module

public import Tag10.History

@[expose] public section
namespace Tag10.History
open Ten (Word)
open Routing (Wire)

variable {q r m : Nat} (P : Machine q r m) (o : Fin r)

def stopKey : Port q r m := .state (.base P.halt)
def answer (q m : Nat) (i : Fin r) : Port q r m := .data (.reg i)

def atFile (x : File (Port q r m)) := Here (ports q r m) (answer q m o) (code P) (stopKey P) x

/-- A nonempty segment of physical steps, silent before its endpoint. -/
def Travel (x y : File (Port q r m)) :=
  ∀ w, atFile P o x w → ∃ v, atFile P o y v ∧ Goes w v

theorem Travel.join {P : Machine q r m} {o : Fin r} {x y z}
    (a : Travel P o x y) (b : Travel P o y z) : Travel P o x z := by
  intro w h
  obtain ⟨v,hv,p⟩ := a w h
  obtain ⟨u,hu,g⟩ := b v hv
  exact ⟨u,hu,p.trans g⟩

theorem advance {s t : State q m} {x y : File (Fin r)} {h w a b}
    (step : Does P s x h w t y a b) (live : t ≠ .base P.halt) :
    Travel P o (config s x h w) (config t y a b) := by
  intro v hv
  exact next_lap step (by simp [config,Routing.pack,stopKey,Routing.flag,live]) hv

theorem drain_all (i : Fin m) (x : File (Fin r)) (h w : Nat) :
    Travel P o (config (.drain i) x h w)
      (config (.chain (P.dst i) i.castSucc) x 0 (h+w)) := by
  induction h generalizing w with
  | zero =>
    rw [Nat.zero_add]
    exact advance P o (enter_step P i x w) (by simp)
  | succ h ih =>
    rw [show h+1+w=h+(w+1) by omega]
    exact (advance P o (send_step P i x h w) (by simp)).join (ih (w+1))

theorem climb (s : Fin q) (x : File (Fin r)) (w : Nat) (i : Fin m) (h : Nat) :
    ∃ a, Travel P o (config (.chain s i.castSucc) x h w)
      (config (.chain s (Fin.last m)) x (a+1) w) := by
  have first := advance P o (add_step P s i x h w) (by simp)
  by_cases e : i.val + 1 = m
  · rw [show i.succ = Fin.last m by apply Fin.ext; exact e] at first
    exact ⟨h,first⟩
  · let j : Fin m := ⟨i.val+1,by omega⟩
    obtain ⟨a,b⟩ := climb s x w j (h+1)
    exact ⟨a,first.join b⟩
termination_by m-i.val
decreasing_by omega

theorem refill (s : Fin q) (x : File (Fin r)) (w : Nat) (i : Fin m) :
    ∃ a, Travel P o (config (.chain s i.castSucc) x 0 w)
      (config (.chain s (Fin.last m)) x a 0) := by
  suffices ∀ h, ∃ a, Travel P o (config (.chain s i.castSucc) x h w)
      (config (.chain s (Fin.last m)) x a 0) from this 0
  induction w generalizing i with
  | zero =>
    intro h
    obtain ⟨a,b⟩ := climb P o s x 0 i h
    exact ⟨a+1,b⟩
  | succ w ih =>
    intro h
    obtain ⟨a,b⟩ := climb P o s x (w+1) i h
    have back := advance P o (back_step P s x a w) (by simp)
    let z : Fin m := ⟨0,Nat.zero_lt_of_lt i.isLt⟩
    obtain ⟨u,v⟩ := ih z (a+1)
    exact ⟨u,(b.join back).join v⟩

/-- Observe the simulated machine just before the transition that exposes
its state flag. This also covers a machine whose entry is the halt state. -/
def checkpoint (m : Nat) (s : Fin q) (x : File (Fin r)) (h : Nat) : File (Port q r m) :=
  config (.chain s (Fin.last m)) x h 0

theorem one_edge (std : P.Standard) {s x i} (ne : s ≠ P.halt) (en : P.enabled s x i)
    (h : Nat) : ∃ a, Travel P o (checkpoint m s x h)
      (checkpoint m (P.dst i) (P.update i x) a) := by
  obtain ⟨⟨j,hj⟩,safe⟩ := std s x ne
  have eq := (hj i).mp en
  subst j
  have first := advance P o (leave_step P s x h) (by simp [ne])
  have select := advance P o (take_step P s i x h hj (safe i en)) (by simp)
  have drain := drain_all P o i (P.update i x) h 0
  obtain ⟨a,b⟩ := refill P o (P.dst i) (P.update i x) h i
  exact ⟨a,((first.join select).join drain).join b⟩

theorem reports (std : P.Standard) {s x y} (run : P.Output o s x y) :
    ∀ h w, atFile P o (checkpoint m s x h) w → Reports w y := by
  induction run with
  | done x =>
    intro h w hw
    have stop := leave_step P P.halt x h
    have hz : config (.base P.halt) x h 0 (stopKey P) = 0 := by
      simp [config,stopKey,Routing.pack,Routing.flag]
    have report := final_lap (ls:=ports q r m) (o:=answer q m o) stop hz (w:=w)
    exact report hw
  | next i ne en _ ih =>
    intro h w hw
    obtain ⟨a,travel⟩ := one_edge P o std ne en h
    obtain ⟨v,hv,p⟩ := travel w hw
    exact (ih a v hv).pre p.walk

theorem safe (std : P.Standard) (n : Nat) {s x} (none : ¬∃ y, P.Output o s x y)
    (h : Nat) {w : Word} (hw : atFile P o (checkpoint m s x h) w) : SafeFor n w := by
  induction n generalizing s x h w
  all_goals
    have ne : s ≠ P.halt := by intro e; subst s; exact none ⟨_,.done x⟩
    obtain ⟨i,hi⟩ := (std s x ne).1
    have en := (hi i).mpr rfl
    obtain ⟨a,travel⟩ := one_edge P o std ne en h
    obtain ⟨v,hv,p⟩ := travel w hw
  case zero =>
    intro j le
    have : j=0 := by omega
    subst j; exact ⟨_,rfl,p.1⟩
  case succ n ih =>
    exact p.2.extend p.1 (ih (s:=P.dst i) (x:=P.update i x)
      (fun ⟨y,hy⟩ => none ⟨y,.next i ne en hy⟩) a hv)

end Tag10.History
