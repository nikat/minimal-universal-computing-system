module

public import Tag9.Window

@[expose] public section

namespace Tag9

def drift (b : Bool) : Int := if b then -1 else 1
def one (c : Tick) := drift c.1
def both (c : Tick) := drift c.1 + drift c.2

-- These two running sums give the correction to every exponent during
-- the unused part of the period. Check all prefixes, including the endpoints.
def check : Int → Int → List Tick → Bool
  | a,b,[] => a == 0 && b == 0
  | a,b,c::cs => decide (-7 ≤ a) && decide (-2 ≤ b) && check (a+one c) (b+both c) cs

def Balanced (cs : List Tick) := check 0 0 cs = true

theorem Balanced.append {xs ys : List Tick} (x : Balanced xs) (y : Balanced ys) :
    Balanced (xs ++ ys) := by
  suffices ∀ a b, check a b xs = true → check a b (xs ++ ys) = true from this 0 0 x
  clear x
  induction xs with
  | nil =>
    intro a b h
    simp [check] at h
    rw [h.1,h.2]; exact y
  | cons c cs ih =>
    intro a b h
    simp only [check,Bool.and_eq_true] at h
    simp only [List.cons_append,check,Bool.and_eq_true]
    exact ⟨h.1,ih _ _ h.2⟩

def total (f : Tick → Int) (xs : List Tick) := (xs.map f).sum

theorem Balanced.total_zero {xs} (h : Balanced xs) : total one xs = 0 ∧ total both xs = 0 := by
  suffices ∀ a b, check a b xs = true → a + total one xs = 0 ∧ b + total both xs = 0 by
    simpa using this 0 0 h
  clear h
  induction xs with
  | nil => simp [check,total]
  | cons c cs ih =>
    intro a b h
    simp only [check,Bool.and_eq_true] at h
    obtain ⟨hx,hy⟩ := ih _ _ h.2
    simpa [total,Int.add_assoc] using And.intro hx hy

theorem Balanced.bounds {xs} (h : Balanced xs) (n : Nat) :
    -7 ≤ total one (xs.take n) ∧ -2 ≤ total both (xs.take n) := by
  suffices ∀ a b, check a b xs = true →
      -7 ≤ a + total one (xs.take n) ∧ -2 ≤ b + total both (xs.take n) by
    simpa using this 0 0 h
  clear h
  induction xs generalizing n with
  | nil =>
    intro a b h
    simp [check] at h
    simp [h.1,h.2,total]
  | cons c cs ih =>
    intro a b h
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    cases n with
    | zero => simpa [total] using h.1
    | succ n => simpa [total,Int.add_assoc] using ih n _ _ h.2

variable {α : Type} [DecidableEq α]
namespace Bank
variable (U : Bank α)

theorem gate_balanced (g : Gate α) (o : Option α) : Balanced (U.gate g o) := by
  cases o with
  | none => simp only [gate]; cases U.long g.test <;> rfl
  | some i =>
    simp only [gate]
    split <;> cases U.long g.test <;> cases g.changes i <;> rfl

theorem window_balanced (o : Option α) : Balanced (U.window o) := by
  cases o with
  | none => rfl
  | some i =>
    simp only [window]
    cases decide (i=U.flag) <;> cases U.long i <;> cases U.swap i <;> rfl

def panel : Code α → Rows α
  | [] => fun o => U.gate U.prepare o ++ U.window o
  | g::gs => fun o => U.gate g o ++ panel gs o

def sizePanel : Code α → Nat
  | [] => U.sizeOf U.prepare + 10
  | g::gs => U.sizeOf g + sizePanel gs

theorem panel_length (gs : Code α) (o) : (U.panel gs o).length = U.sizePanel gs := by
  induction gs with
  | nil => simp [panel,sizePanel,gate_length,window_length]
  | cons a gs ih => simp [panel,sizePanel,gate_length,ih]

theorem panel_balanced (gs : Code α) (o) : Balanced (U.panel gs o) := by
  induction gs with
  | nil => exact (U.gate_balanced _ _).append (U.window_balanced _)
  | cons a gs ih => exact (U.gate_balanced _ _).append ih

theorem panel_size (gs : Code α) : 22 ≤ U.sizePanel gs ∧ U.sizePanel gs % 2 = 0 := by
  induction gs with
  | nil => simp only [sizePanel,sizeOf,duration]; omega
  | cons a gs ih => simp only [sizePanel,sizeOf,duration] <;> omega
end Bank

namespace Board
variable {B : Board α} {t : Nat} {gs : Code α} {x y : File α}

theorem panel_run (exec : Executes gs x y)
    (h : B.Matches t (B.sizePanel gs) (B.panel gs)) (live : y B.flag ≠ 0) :
    B.Runs t (t+B.sizePanel gs) (B.normal x) (B.normal y) := by
  induction exec generalizing t with
  | nil =>
    obtain ⟨prep,win⟩ := Matches.split (r:=B.gate B.prepare) (s:=B.window) (m:=10)
      h (B.gate_length _)
    rw [Bank.sizePanel,← Nat.add_assoc]
    exact (prepare_run prep).thenRun (window_run win live)
  | @gate gs y g x hv _ ih =>
    obtain ⟨head,tail⟩ := Matches.split (r:=B.gate g) (s:=B.panel gs) (m:=B.sizePanel gs)
      h (B.gate_length _)
    rw [Bank.sizePanel,← Nat.add_assoc]
    exact (gate_valid head hv).thenRun (ih tail live)

theorem panel_report {w : Nine.Word} {r m : Nat} (exec : Executes gs x y)
    (h : B.Matches t (B.sizePanel gs) (B.panel gs)) (stop : y B.flag = 0)
    (clear : ∀ i ∈ B.rest, y i = 0) (packed : y B.out+2 = 2^r * (2*m+1))
    (hw : B.Here t false (B.normal x) w) : Reports w r := by
  induction exec generalizing t w with
  | nil =>
    obtain ⟨prep,win⟩ := Matches.split (r:=B.gate B.prepare) (s:=B.window) (m:=10)
      h (B.gate_length _)
    obtain ⟨_,hv,go⟩ := prepare_run prep w hw
    exact (window_report win stop clear packed hv).pre go.walk
  | @gate gs y g x hv _ ih =>
    obtain ⟨head,tail⟩ := Matches.split (r:=B.gate g) (s:=B.panel gs) (m:=B.sizePanel gs)
      h (B.gate_length _)
    obtain ⟨_,hw',go⟩ := gate_valid head hv w hw
    exact (ih tail stop clear packed hw').pre go.walk
end Board
end Tag9
