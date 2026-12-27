module
public import Tag7.Placement

@[expose] public section
namespace Tag7
open Tag9 (Mask)
open Slot Grid Tape

/-- A strong path in absolute command coordinates, with no disturbance. -/
def Route (g : Mask) (j : Nat) (t t' x y : Int) :=
  ∃ n : Nat, t+n=t' ∧ Path (lineTape g t j) n true x y

namespace Route
variable {g : Mask} {j : Nat} {t v w x y z : Int}

theorem stay (g j t x) : Route g j t t x x := ⟨0,by omega,Path.nil ..⟩

theorem path (h : Route g j t v x y) {n : Nat} (eq : t+n=v) :
    Path (lineTape g t j) n true x y := by
  obtain ⟨m,e,p⟩ := h
  rwa [show n=m by omega]

theorem trans (h : Route g j t v x y) (l : Route g j v w y z) :
    Route g j t w x z := by
  obtain ⟨n,e,p⟩ := h
  obtain ⟨m,f,q⟩ := l
  exact ⟨n+m,by omega,p.join (by rw [tail_line,e];exact q)⟩

theorem cruise {B : Device} {a b : Values}
    (h : ∀ j, j<B.N → Route B.g j t v (a j) (b j)) (lt : t<v) :
    Goes (B.idle.view t a) (B.idle.view v b) := by
  have e : t+↑(v-t).toNat=v := by omega
  have go := (B.idle.along B.valid (fun _ => true) (Or.inl rfl) t (v-t).toNat a b
    (fun j hj => by rw [Device.line_eq];exact (h j hj).path e)).2 (by omega)
  rwa [e] at go

end Route

namespace Book

/-- Only the unshifted block and its short look-back region are needed. -/
def Appears (P : Book) (g : Mask) (u : Bool) (c : Int) (f : Int → Bool) :=
  ∀ s, -U P.N ≤ s → s < P.slots → ∀ i, i<1024 →
    g (place (c+s) i)=(P.win f s).bit u i

def time (P : Book) (c : Int) (k : Nat) := slotTime (c+P.start k)

theorem tick (P : Book) (c : Int) (k : Nat) :
    P.time c k+↑(1024*span P.N:Nat)=P.time c (k+1) := by
  rw [time,time,P.advance,←Int.add_assoc,slot_add]

theorem time_zero (P : Book) (c : Int) : P.time c 0=slotTime c := by simp [time,start]

theorem time_last (P : Book) (c : Int) : P.time c P.stages=slotTime c+P.B := by
  exact slot_add _ P.slots

theorem time_lt (P : Book) (c : Int) {k l : Nat} (e : k<l) : P.time c k<P.time c l := by
  have h := Nat.mul_lt_mul_of_pos_left e (span_pos P.N)
  unfold time slotTime place start;omega

theorem final_time (P : Book) (c : Int) :
    slotTime (c+P.finish)+1024=slotTime c+P.B := by
  rw [←slot_succ,Int.add_assoc,finish,Int.sub_add_cancel,slot_add];rfl

namespace Appears
variable {P : Book} {g : Mask} {u : Bool} {c : Int} {f : Int → Bool}
    (A : P.Appears g u c f)
include A

theorem atPanel {s : Int} (lo : 0≤s) (hi : s<P.slots) {j} (hj : j<P.N) :
    Equipped g (c+s) j (P.panel f s j) u := by
  let W := fun t => P.win f (t-c)
  have eq : collect W (c+s) j=P.panel f s j := by
    simp only [collect,W,panel,show c+s-c=s by omega,
      show c+s-U j-c=s-U j by omega,show c+s-2*U j-c=s-2*U j by omega,
      show c+s-3*U j-c=s-3*U j by omega]
  rw [←eq]
  apply equipped
  intro a ea eb i hi'
  have := sep hj;have := pos j
  have h := A (a-c) (by omega) (by omega) i hi'
  rw [show c+(a-c)=a by omega] at h
  exact h

theorem atStage {k i j : Nat} (hk : k<P.stages) (hi : i<span P.N) (hj : j<P.N) :
    Equipped g (c+P.start k+i) j (P.panel f (P.start k+i) j) u := by
  have := P.bound hk;have := P.region k
  rw [Int.add_assoc];exact A.atPanel (by omega) (by omega) hj

theorem group {k : Nat} (hk : k<P.stages) {op : Gate} (task : P.task k=.gate op) :
    Group g u P.N (c+P.start k) op := by
  intro j hj i hi
  exact ⟨_,P.gate_frame f hk hi hj task,A.atStage hk hi hj⟩

theorem endSlot {j : Nat} (hj : j<P.N) :
    Equipped g (c+P.finish) j (P.panel f P.finish j) u := by
  have := P.slot_count;have := span_pos P.N
  exact A.atPanel (by unfold finish;omega) (by unfold finish;omega) hj

end Appears
end Book
end Tag7
