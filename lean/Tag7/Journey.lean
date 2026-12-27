module
public import Tag7.Path

@[expose] public section
namespace Tag7

abbrev Values := Nat → Int
def level (x : Values) : Levels := fun j => (x j).toNat

def action (middle p q hit : Bool) : Action :=
  ⟨middle,p,if middle then false else q,hit⟩

def mode (t : Int) (j : Nat) := decide (par t = phase j)
def Enough (s : Bits) := s 2=true ∨ s 3=true

namespace Device.Motion
open Seven Seven.Letter
variable {B : Device} (M : B.Motion)

def tick (t : Int) (j : Nat) := action (mode t j) (M.p t) (M.control t j) (M.hit t j)
def tape (t : Int) (j : Nat) : Tape := fun i => M.tick (t+i) j

def valid := ∀ t j, j<B.N → M.hit t j=true → M.p (t-1)=false
def view (t : Int) (x : Values) := M.word t (level x)

theorem act {t : Int} {j : Nat} (before : M.hit t j=true → M.p (t-1)=false)
    {s : Bool} {x : Int} (ok : (M.tick t j).safe s x=true) :
    Triple (M.front t (gap j)) (!M.p t) (!M.p t)
      (rows (Tag7.par t) (M.p (t-1)) (fun _ => x.toNat) j)
      (M.q t (gap j)) (!M.p t) (!M.p t)
      (rows (Tag7.par (t+1)) (M.p t) (fun _ => (x+(M.tick t j).change).toNat) j) := by
  let a := Action.mk (mode t j) (M.p t) (M.control t j) (M.hit t j)
  have delta : a.change = (M.tick t j).change := by
    unfold a tick action Action.change
    cases mode t j <;> rfl
  have ha : a.safe s x=true := by
    rw [Action.safe] at ok ⊢
    rw [delta];exact ok
  have hx : (x.toNat:Int)=x := Int.toNat_of_nonneg (by have := Action.start ha;omega)
  have t1 := a.move (M.p (t-1)) x.toNat (by rw [hx]; exact ha) before
  rw [hx,delta] at t1
  have out : ((!a.q) ^^ a.hit) = M.q t (gap j) := by simp [a,control,hit]
  have first : (!a.q) = M.front t (gap j) := by simp [a,control]
  have sta (r n) : rows (Tag7.par t) r (fun _ => n) j = Action.data a.middle r n := by
    simp [rows,Action.data,a,mode]
  have nxt (r n) : rows (Tag7.par (t+1)) r (fun _ => n) j = Action.data (!a.middle) r n := by
    rw [par_next]
    simp [a,mode,rows,Action.data,Bool.not_eq_eq_eq_not] <;> split <;> split <;> simp_all
  rw [out,first] at t1
  rw [sta,nxt]
  exact t1

def updated (t : Int) (x : Values) : Values := fun j => x j + (M.tick t j).change

theorem one (admissible : M.valid) (s : Bits) (protect : Enough s) (t : Int) (x : Values)
    (h : ∀ j, j<B.N → (M.tick t j).safe (s j) (x j)=true) :
    Goes (M.view t x) (M.view (t+1) (M.updated t x)) := by
  constructor
  · apply M.quiet
    intro _
    have := B.size
    rcases protect with p|p
    · have hx := h 2 (by omega)
      rw [p] at hx
      exact Or.inl (by unfold level; have := Action.tall hx; omega)
    · have hx := h 3 (by omega)
      rw [p] at hx
      exact Or.inr (by unfold level; have := Action.tall hx;omega)
  · rw [view,view,word,word,Int.add_sub_cancel]
    apply M.actual _ _ _ (fun i _ => (rows_bare _ _ _ i).2)
    intro i hi
    have a1 := M.act (admissible t i hi) (h i hi)
    simp only [rows] at a1 ⊢
    exact a1

theorem agree {x y : Values} (t) (same : ∀ j, j<B.N → x j=y j) :
    M.view t x = M.view t y := by
  unfold view word formatRows
  apply congrArg (cut _)
  apply rack_congr _ _ _ _ (by rw [Nat.zero_add];exact B.long) (by intros;rfl)
  intro i _ hi
  simp [rows,level,same i (by omega)]

theorem along (admissible : M.valid) (s : Bits) (protect : Enough s) (t : Int) (n : Nat)
    (x y : Values) (paths : ∀ j, j<B.N → Tape.Path (M.tape t j) n (s j) (x j) (y j)) :
    Walk quietWord (M.view t x) (M.view (t+n) y) ∧
    (0<n → Goes (M.view t x) (M.view (t+n) y)) := by
  induction n generalizing t x with
  | zero =>
    have eq := M.agree (x:=x) (y:=y) t (fun j hj => by
      simpa [Tape.total] using (paths j hj).result)
    simp only [eq,Int.natCast_zero,Int.add_zero]
    exact ⟨.refl _,by intro h;omega⟩
  | succ n ih =>
    have here := M.one admissible s protect t x (fun j hj => by
      simpa [tape] using (paths j hj).step.1)
    have next := ih (t+1) (M.updated t x) (fun j hj => by
      have h := (paths j hj).step.2
      rw [show (M.tape t j 0).change=(M.tick t j).change by simp [tape]] at h
      exact h.copy (fun i _ => by
        simp only [Tape.tail,tape,show t+1+i=t+↑(1+i:Nat) by omega]))
    rw [show t+↑(n+1:Nat)=t+1+n by omega]
    obtain ⟨q,w,st,wk⟩ := here
    have all : Goes (M.view t x) (M.view (t+1+n) y) := ⟨q,w,st,wk.trans next.1⟩
    exact ⟨all.walk,fun _ => all⟩

end Device.Motion
end Tag7
