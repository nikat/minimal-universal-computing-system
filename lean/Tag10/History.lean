module

public import Tag10.Routing

@[expose] public section

/-!
The history transform uses two additional natural registers. Drain H into W,
enter the destination's chain at the edge number, then traverse it once more
for each unit of W. Each completed simulated step leaves W = 0. Every join
distinguishes its incoming routes by the zero test of H or W. The construction
implements the history idea of de Ferrière with simultaneous transfer gates.
-/
namespace Tag10.History
open Routing

inductive State (q m : Nat)
  | base (s : Fin q)
  | drain (i : Fin m)
  | chain (s : Fin q) (j : Fin (m+1))
  deriving DecidableEq

inductive Data (r : Nat)
  | reg (d : Fin r)
  | hist
  | work
  deriving DecidableEq

inductive Label (q m : Nat)
  | take (i : Fin m)
  | send (i : Fin m)
  | enter (i : Fin m)
  | add (s : Fin q) (j : Fin m)
  | back (s : Fin q)
  | leave (s : Fin q)
  deriving DecidableEq

variable {q r m : Nat}

/-- Remove repeated entries while retaining a computable enumeration. -/
def listEnum {A : Type} [DecidableEq A] (l : List A) (h : ∀ x, x ∈ l) : Enum A := by
  let add (i : A) (xs : List A) := if i ∈ xs then xs else i :: xs
  have good (xs : List A) : (xs.foldr add []).Nodup ∧
      ∀ j, j ∈ xs.foldr add [] ↔ j ∈ xs := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      rw [List.foldr_cons]
      unfold add
      split
      · next h =>
        refine ⟨ih.1, fun j => ?_⟩
        rw [ih.2,List.mem_cons]; constructor
        · exact Or.inr
        · rintro (rfl|e)
          · exact (ih.2 _).mp h
          · exact e
      · next h =>
        exact ⟨List.nodup_cons.mpr ⟨h,ih.1⟩,by intro j; simp only [List.mem_cons]; exact or_congr Iff.rfl (ih.2 j)⟩
  exact ⟨_,(good l).1,fun j => ((good l).2 j).mpr (h j)⟩

def labels (q m : Nat) : Enum (Label q m) :=
  listEnum (((List.finRange m).flatMap fun i => [.take i, .send i, .enter i]) ++
    ((List.finRange q).flatMap fun s => .back s :: .leave s ::
      (List.finRange m).map (Label.add s))) (by
    intro i
    cases i <;> simp [List.mem_flatMap, List.mem_finRange])

abbrev Port (q r m : Nat) := Wire (State q m) (Data r) (Label q m)
def ports (q r m : Nat) : Enum (Port q r m) :=
  listEnum ([.zero,.tmp,.data .hist,.data .work] ++
    (List.finRange r).map (fun d => .data (.reg d)) ++
    (labels q m).items.map Wire.latch ++
    (List.finRange m).map (fun i => .state (.drain i)) ++
    ((List.finRange q).flatMap fun s => .state (.base s) ::
      (List.finRange (m+1)).map (fun j => .state (.chain s j)))) (by
    intro i
    cases i with
    | state s => cases s <;> simp [List.mem_flatMap,List.mem_finRange]
    | data d => cases d <;> simp [List.mem_finRange]
    | latch i => simp [(labels q m).complete]
    | _ => simp)

def file (x : File (Fin r)) (h w : Nat) : File (Data r)
  | .reg d => x d
  | .hist => h
  | .work => w

variable (P : Machine q r m)

def route : Label q m → Route (State q m) (Data r)
  | .take i =>
    ⟨⟨.base (P.src i),some (.reg (P.test i)),P.zero i⟩,
     ⟨.drain i,some .work,true⟩,
     fun d => match d with | .reg a => P.write i a | _ => .stay⟩
  | .send i =>
    ⟨⟨.drain i,some .hist,false⟩,⟨.drain i,some .work,false⟩,
     fun d => match d with | .hist => .down | .work => .up | _ => .stay⟩
  | .enter i =>
    ⟨⟨.drain i,some .hist,true⟩,⟨.chain (P.dst i) i.castSucc,some .hist,true⟩,fun _ => .stay⟩
  | .add s j =>
    ⟨⟨.chain s j.castSucc,none,true⟩,⟨.chain s j.succ,some .hist,false⟩,
     fun d => match d with | .hist => .up | _ => .stay⟩
  | .back s =>
    ⟨⟨.chain s (Fin.last m),some .work,false⟩,⟨.chain s 0,some .hist,false⟩,
     fun d => match d with | .work => .down | _ => .stay⟩
  | .leave s =>
    ⟨⟨.chain s (Fin.last m),some .work,true⟩,⟨.base s,none,true⟩,fun _ => .stay⟩

def code := circuit (labels q m) (route P)

def config (s : State q m) (x : File (Fin r)) (h w : Nat) : File (Port q r m) :=
  pack s (file x h w) clear 1

abbrev Does (s : State q m) (x : File (Fin r)) (h w : Nat)
    (t : State q m) (y : File (Fin r)) (a b : Nat) : Prop :=
  Executes (code P) (config s x h w) (config t y a b)

theorem take_step (s : Fin q) (i : Fin m) (x : File (Fin r)) (h : Nat)
    (en : ∀ j, P.enabled s x j ↔ j=i)
    (ok : ∀ d, P.write i d = .down → x d > 0) :
    Does P (.base s) x h 0 (.drain i) (P.update i x) h 0 := by
  apply routed (labels q m) (route P) (.take i)
  · intro j
    cases j with
    | take j => simpa [Machine.enabled,route,Test.matches,Routing.read,file] using en j
    | _ => simp [route,Test.matches]
  · intro j; cases j <;> simp [route,Test.matches,Routing.read,file] <;> simp [Fin.ext_iff] <;> omega
  · intro d; cases d with
    | reg d => exact ok d
    | _ => simp [route]
  · intro d; cases d <;> rfl

theorem send_step (i : Fin m) (x : File (Fin r)) (h w : Nat) :
    Does P (.drain i) x (h+1) w (.drain i) x h (w+1) := by
  apply routed (labels q m) (route P) (.send i)
  · intro j; cases j <;> simp [route,Test.matches,Routing.read,file] <;> simp [Fin.ext_iff] <;> omega
  · intro j; cases j <;> simp [route,Test.matches,Routing.read,file] <;> simp [Fin.ext_iff] <;> omega
  · intro d; cases d <;> simp [route,file]
  · intro d; cases d <;> rfl

theorem enter_step (i : Fin m) (x : File (Fin r)) (w : Nat) :
    Does P (.drain i) x 0 w (.chain (P.dst i) i.castSucc) x 0 w := by
  apply routed (labels q m) (route P) (.enter i)
  · intro j; cases j <;> simp [route,Test.matches,Routing.read,file] <;> simp [Fin.ext_iff] <;> omega
  · intro j; cases j <;> simp [route,Test.matches,Routing.read,file] <;> simp [Fin.castSucc_inj] <;> grind
  · simp [route]
  · intro d; cases d <;> rfl

theorem add_step (s : Fin q) (j : Fin m) (x : File (Fin r)) (h w : Nat) :
    Does P (.chain s j.castSucc) x h w (.chain s j.succ) x (h+1) w := by
  apply routed (labels q m) (route P) (.add s j)
  · intro u; cases u <;> simp [route,Test.matches,Routing.read,file] <;> simp [Fin.ext_iff] <;> omega
  · intro u; cases u <;> simp [route,Test.matches,Routing.read,file] <;> simp [Fin.ext_iff] <;> omega
  · intro d; cases d <;> simp [route]
  · intro d; cases d <;> rfl

theorem back_step (s : Fin q) (x : File (Fin r)) (h w : Nat) :
    Does P (.chain s (Fin.last m)) x (h+1) (w+1) (.chain s 0) x (h+1) w := by
  apply routed (labels q m) (route P) (.back s)
  · intro j; cases j <;> simp [route,Test.matches,Routing.read,file] <;> simp [Fin.ext_iff] <;> omega
  · intro j; cases j <;> simp [route,Test.matches,Routing.read,file] <;> simp [Fin.ext_iff] <;> omega
  · intro d; cases d <;> simp [route,file]
  · intro d; cases d <;> rfl

theorem leave_step (s : Fin q) (x : File (Fin r)) (h : Nat) :
    Does P (.chain s (Fin.last m)) x h 0 (.base s) x h 0 := by
  apply routed (labels q m) (route P) (.leave s)
  · intro j; cases j <;> simp [route,Test.matches,Routing.read,file] <;> simp [Fin.ext_iff] <;> omega
  · intro j; cases j <;> simp [route,Test.matches,Routing.read,file] <;> simp [Fin.ext_iff] <;> omega
  · simp [route]
  · intro d; cases d <;> rfl

end Tag10.History
