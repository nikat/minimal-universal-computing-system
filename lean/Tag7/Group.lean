module

public import Tag7.Signals

@[expose] public section
namespace Tag7
open Slot Grid Tape
open Tag9 (Mask)

theorem slots_path {a : Tape} {n : Nat} {s : Bool} (x : Nat → Int)
    (h : ∀ i, i<n → Path (Tape.tail a (1024*i)) 1024 s (x i) (x (i+1))) :
    Path a (1024*n) s (x 0) (x n) := by
  induction n with
  | zero => exact .nil ..
  | succ n ih =>
    rw [Nat.mul_succ]
    exact (ih (fun i hi => h i (by omega))).join (h n (by omega))

def span (N : Nat) := 2*stride N
theorem span_pos (N : Nat) : 0<span N := by unfold span;have := stride_pos N;omega
def rel (N i : Nat) : Int := i-U N

def Group (g : Mask) (u : Bool) (N : Nat) (s : Int) (op : Gate) :=
  ∀ j, j<N → ∀ i, i<span N → ∃ R, GateFrame N R op j (rel N i) ∧ Equipped g (s+i) j R u

namespace Group
variable {N : Nat} {g : Mask} {s : Int} {op : Gate} {u : Bool}
variable (h : Group g u N s op)
include h

theorem inside (hr : op.row<N) (j : Nat) (hj : j<N) (z : Int)
    (lo : 0≤z) (hi : z≤4*U op.row) :
    ∃ R, GateFrame N R op j z ∧ Equipped g (s+U N+z) j R u := by
  have := sep hr;have := pos op.row
  have hn : (U N+z).toNat<span N := by unfold span;unfold U at *;omega
  obtain ⟨R,f,eq⟩ := h _ hj _ hn
  rw [show rel N (U N+z).toNat=z by unfold rel;omega] at f
  rw [show s+↑(U N+z).toNat=s+U N+z by omega] at eq
  exact ⟨R,f,eq⟩

theorem silentA {j : Nat} (hj : j<N) (x : Int) (hx : 20≤x) :
    Path (lineTape g (slotTime s) j) (1024*span N) true x x := by
  apply slots_path (fun _ => x)
  intro i hi
  rw [tail_line,←slot_add]
  obtain ⟨R,w,e⟩ := h j hj i hi
  have run := w.run u false hj (x:=x) (by omega) (fun _ => hx)
  have off (z : Int) : op.credit j false z=0 := by
    simp [Gate.credit,Gate.localGain,echoSum,flipCost]
  rw [off,off,Int.add_zero,impulse_none,R.noEvent,GateFrame.strong,Bool.not_false,Bool.or_true] at run
  exact e.follow (by decide) run

end Group

structure Execute (N : Nat) (g : Gate) (x y : Values) (fire : Bool) : Prop where
  base : ∀ i, i<N → 16≤x i
  test : if fire then x g.row=16 else 20≤x g.row
  result : ∀ i, i<N → y i=x i+g.delta i fire

private theorem previous (b late : Bool) (W : Window) (u : Bool)
    (eq : W.centre=Slot.global b late) :
    W.bit u (192+(dot b-1))=false := by
  rw [Window.inner _ _ (by cases b <;> decide),eq]
  cases b <;> cases late <;> rfl

namespace Device
variable {B : Device} {s : Int} {op : Gate} {u : Bool} {x y : Values} {fire : Bool}
variable (hr : op.row<B.N) (h : Group B.g u B.N s op)
include hr h

theorem checks : (B.bend op.row hr (breaks (s+U B.N) op.row fire)).valid := by
  have prev (z : Int) (hw : z=0 ∨ z=4*U op.row) :
      B.g (place (s+U B.N+z) (strike op.row)-1)=false := by
    have := Grid.pos op.row
    obtain ⟨R,w,e⟩ := h.inside hr _ hr z (by omega) (by omega)
    have eg := (w.controls (by omega) (by omega)).1
    let j := dot (phase op.row)-1
    rw [show place (s+U B.N+z) (strike op.row)-1=place (s+U B.N+z) (192+j) by
      unfold place strike j dot;omega,
      (e (192+j) (by unfold j dot;cases phase op.row <;> decide)).1]
    rcases hw with rfl|rfl
    · exact previous _ false _ _ (eg.trans (at_first _ _))
    exact previous _ true _ _ (eg.trans (at_last _ _))
  apply bends_valid
  · simpa only [Int.add_zero] using prev 0 (.inl rfl)
  exact prev (4*U op.row) (.inr rfl)

theorem trace (ex : Execute B.N op x y fire) {j : Nat} (hj : j<B.N) :
    Path ((B.bend op.row hr (breaks (s+U B.N) op.row fire)).tape (slotTime s) j)
      (1024*span B.N) (GateFrame.strong op j fire) (x j) (y j) := by
  let amounts (i : Nat) := x j+op.credit j fire (rel B.N i)
  have := Grid.pos op.row;have := Grid.sep hr
  have base : amounts 0=x j := by
    unfold amounts; rw [op.zero j fire (by unfold rel;omega),Int.add_zero]
  have last : amounts (span B.N)=y j := by
    unfold amounts;rw [op.high j fire (by unfold rel span;unfold U at *;omega),ex.result _ hj]
  rw [←base,←last]
  apply slots_path amounts
  intro i hi
  rw [Motion.later,← slot_add]
  obtain ⟨R,w,p⟩ := h _ hj _ hi
  have eq : s+↑i=s+U B.N+rel B.N i := by unfold rel;omega
  rw [eq] at p ⊢
  have run := w.run u fire hj (ex.base j hj) (fun he => by rw [he];exact ex.test)
  rw [show rel B.N i+1=rel B.N (i+1) by unfold rel;omega] at run
  exact run.copy (fun c hc => bent_line hr (s+U B.N) (rel B.N i) fire p c hc)

theorem gate (ex : Execute B.N op x y fire) :
    Goes (B.idle.view (slotTime s) x) (B.idle.view (slotTime (s+span B.N)) y) := by
  have ok : Enough (fun j => GateFrame.strong op j fire) := by
    by_cases he : 2=op.row
    · exact Or.inr (by simp [GateFrame.strong,← he])
    · exact Or.inl (by simp [GateFrame.strong,he])
  have run := ((B.bend op.row hr (breaks (s+U B.N) op.row fire)).along
    (checks hr h) _ ok (slotTime s) (1024*span B.N) x y
    (fun j hj => trace hr h ex hj)).2 (by have := span_pos B.N;omega)
  have := Grid.pos op.row
  have := Grid.sep hr
  have := strike_lt op.row
  rw [←slot_add,restored _ _ _ _ x (.inl (by unfold slotTime place;omega)),
    restored _ _ _ _ y (.inr (by unfold slotTime place span;unfold U at *;omega))] at run
  exact run

end Device
end Tag7
