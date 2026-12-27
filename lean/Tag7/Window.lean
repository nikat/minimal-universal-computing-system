module

public import Tag7.Patterns

@[expose] public section
namespace Tag7
namespace Slot

open Tape

theorem Window.centre_col (W : Window) (u src) :
    W.bit u (192+dot src) = W.centre (dot src) :=
  W.inner u (by cases src <;> decide)

theorem ctrl_col (R : Panel) (u src) :
    R.ctrl u (192+dot src) = tap R (dot src) := by
  simp [Panel.ctrl,Window.centre_col,tap]

theorem gain_flip (f p) : gain (p ^^ f) = gain p + flipCost f p := by
  cases f <;> cases p <;> rfl

def price (b src p q : Bool) (v : Pulse) :=
  flipCost v.p p + if b=src then 0 else flipCost v.q q

theorem local_price (R : Panel) (b u src : Bool) (v : Pulse) :
    let k := 192+dot src
    (R.tape b u k v k).change =
      (R.base b u k).change + price b src (R.g.centre (dot src)) (tap R (dot src)) v := by
  intro k
  have e : atMid b k = decide (src=b) := by
    have : odd k=src := by unfold k; cases src <;> rfl
    rw [atMid,this]
  simp only [Panel.tape,applyAt,Panel.base,regular,action,Action.change,e,
    price,k,Window.centre_col,ctrl_col]
  by_cases h : b=src
  · simp [h,gain_flip]
  simp [h,Ne.symm h,gain_flip]
  omega

namespace Panel
variable {R : Panel}

def Plain (R : Panel) := R.g.defect=false ∧ R.qDefect=false

def Fair (R : Panel) : Prop :=
  (R.g.defect=true ∨ R.qDefect=true → R.g.flip=R.qFlip) ∧ (R.g.defect=true → R.qDefect=false)

theorem extend {k b u v s x y} (fair : Fair R) (h : k<448) (hy : 12≤y)
    (path : Path (R.tape b u k v) 448 s x y) :
    Path (R.tape b u k v) 1024 s x
      (y+changeP R.g.flip R.g.defect+changeQ R.qFlip R.qDefect) := by
  apply path.join (m:=576)
  rw [R.high _ _ _ _ h]
  exact (buffer_path _ _ _ _ _ _ fair.1 fair.2 _ hy).weak _

theorem neutral {k b u v s x y} (pl : Plain R) (h : k<448) (hy : 12≤y)
    (path : Path (R.tape b u k v) 448 s x y) :
    Path (R.tape b u k v) 1024 s x y := by
  have ht : Fair R := by simp [Fair,pl.1,pl.2]
  simpa only [pl.1,pl.2,changeP,changeQ,Bool.false_eq_true,↓reduceIte,Int.add_zero] using
    extend ht h hy path

theorem ordinary_path (b u : Bool) (off : R.g.active=false) (fair : Fair R)
    (x : Int) (hx : 12≤x) :
    Path (R.base b u) 1024 true x (x+changeP R.g.flip R.g.defect+changeQ R.qFlip R.qDefect) := by
  rw [← R.noEvent _ _ 0]
  apply extend fair (by decide) hx
  rw [R.noEvent]
  exact (R.ordinary b u off).safe x (by omega) (fun _ _ => rfl)

theorem idle_path (b u : Bool) (off : R.g.active=false) (pl : Plain R)
    (x : Int) (hx : 12≤x) : Path (R.base b u) 1024 true x x := by
  rw [← R.noEvent _ _ 0]
  apply neutral pl (by decide) hx
  rw [R.noEvent]
  exact (R.ordinary b u off).safe x (by omega) (fun _ _ => rfl)

theorem modified_path (b u src : Bool) (v : Pulse) (off : R.g.active=false) (pl : Plain R)
    (safe : v.hit=false) {x y : Int} (hx : 12≤x) (hy : 12≤y)
    (pc : y=x+price b src (R.g.centre (dot src)) (tap R (dot src)) v) :
    Path (R.tape b u (192+dot src) v) 1024 true x y := by
  let k := 192+dot src
  have hk : k<448 := by unfold k dot;cases src <;> decide
  apply neutral pl hk hy
  have eq (i : Nat) (_ : i<448) (ne : i≠k) :
      R.tape b u k v i=R.base b u i := by rw [tape,applyAt,ite_eq_right ne];rfl
  have e (i : Nat) (_ : i<448) : (R.tape b u k v i).hit=false := by
    rw [tape,applyAt]
    split
    · exact safe
    · rfl
  have h := (R.ordinary b u off).modified x (by omega) _ _ hk eq e
  have co := local_price R b u src v
  dsimp only at co
  unfold k at h
  rw [co,show x+((R.base b u (192+dot src)).change+
      price b src (R.g.centre (dot src)) (tap R (dot src)) v)-
      (R.base b u (192+dot src)).change=y by omega] at h
  exact h

structure GateSlot (R : Panel) (g : Gate) (j : Nat) (late : Bool) : Prop where
  on : Active R
  pl : Plain R
  global_eq : R.g.centre = g.centre late
  request : tap R = g.request j late

theorem gate_path {g : Gate} {j late} (h : GateSlot R g j late)
    (u fire : Bool) {x : Int} (hx : 12≤x)
    (hv : j=g.row → if fire then x=16 else 20≤x) :
    Path (R.tape (phase j) u (strike g.row) (g.effect j late fire)) 1024
      (decide (j≠g.row) || !fire) x (x+g.increment j late fire) := by
  have hk : dot (phase g.row)<32 := by unfold dot;cases phase g.row <;> decide
  have hy : 12≤x+g.increment j late fire := by have := g.nonneg j late fire; omega
  rw [strike_dot]
  apply neutral h.pl (by omega) hy
  apply active_path h.on _ hk hx hy
  rw [h.global_eq,h.request]
  exact g.event _ _ _ _ hx hv

end Panel
end Slot
end Tag7
