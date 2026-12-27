module
public import Tag7.Routing

@[expose] public section
namespace Tag7
open Tag9 (Mask)
open Slot Grid Tape

def lineTape (g : Mask) (t : Int) (j : Nat) : Tape :=
  fun i => action (mode (t+i) j) (g (t+i)) (delay3 g (t+i) (width j)) false

def slotTime (s : Int) := place s 0

theorem slot_add (s : Int) (n : Nat) :
    slotTime (s+n) = slotTime s+↑(1024*n:Nat) := by unfold slotTime place;omega

theorem slot_succ (s : Int) :
    slotTime (s+1)=slotTime s+1024 := by unfold slotTime place;omega

theorem slot_col (s : Int) (i : Nat) :
    slotTime s+i=place s i := by unfold slotTime place;omega

def Equipped (g : Mask) (s : Int) (j : Nat) (R : Panel) (u : Bool) :=
  ∀ i : Nat, i<1024 → g (place s i)=R.g.bit u i ∧
    delay3 g (place s i) (width j)=R.ctrl u i

def collect (w : Int → Window) (s : Int) (j : Nat) : Panel :=
  ⟨w s,w (s-U j),w (s-2*U j),w (s-3*U j)⟩

theorem equipped {g : Mask} (w : Int → Window) {s : Int} {j : Nat} (u : Bool)
    (ok : ∀ a, s-3*U j≤a → a≤s → ∀ i, i<1024 → g (place a i)=(w a).bit u i) :
    Equipped g s j (collect w s j) u := by
  intro i hi
  have := Grid.pos j
  refine ⟨ok _ (by omega) (by omega) i hi,?_⟩
  rw [delay3,place_shift,show place s i-↑(2*width j:Nat)=place (s-2*U j) i by
    unfold place width U;omega,
    show place s i-↑(3*width j:Nat)=place (s-3*U j) i by unfold place width U;omega]
  change (!(g (place (s-U j) i) ^^ _ ^^ _)) = _
  rw [ok (s-U j) (by omega) (by omega) i hi,ok (s-2*U j) (by omega) (by omega) i hi,
    ok (s-3*U j) (by omega) (by omega) i hi]
  rfl

variable {g : Mask} {s : Int} {j : Nat} {R : Panel} {u : Bool}

theorem Equipped.line (h : Equipped g s j R u) (i : Nat) (hi : i<1024) :
    lineTape g (slotTime s) j i = R.base (phase j) u i := by
  obtain ⟨hp,hq⟩ := h i hi
  rw [lineTape,slot_col,hp,hq,mode,par_place]
  rfl

theorem Equipped.follow (h : Equipped g s j R u) {n : Nat} {b x y} (hn : n≤1024)
    (path : Path (R.base (phase j) u) n b x y) :
    Path (lineTape g (slotTime s) j) n b x y :=
  path.copy (fun _ hi => h.line _ (by omega))

namespace Device
variable {B : Device} {r : Nat} (hr : r<B.N) (o z : Int) (fire : Bool)

theorem line_eq (B : Device) (t j) : B.idle.tape t j = lineTape B.g t j := by
  funext i;rw [Motion.tape,Motion.tick,B.regular,B.noHit];rfl

theorem bent_line (h : Equipped B.g (o+z) j R u) (i : Nat) (hi : i<1024) :
    (B.bend r hr (breaks o r fire)).tape (slotTime (o+z)) j i =
      R.tape (phase j) u (strike r) (impulse r j fire z) i := by
  obtain ⟨hp,hq⟩ := h i hi
  have eq : mode (place (o+z) i) j = atMid (phase j) i := by rw [mode,par_place];rfl
  have p : (B.bend r hr (breaks o r fire)).p (place (o+z) i) =
      (R.g.bit u i ^^ (decide (i=strike r) && (impulse r j fire z).p)) := by
    change (B.g (place (o+z) i) ^^ breaks o r fire (place (o+z) i))=_
    rw [hp,breaks_at _ _ _ _ hi];rfl
  rw [Motion.tape,slot_col,Motion.tick,action,p,event_at _ _ _ _ _ hi,
      signal_at _ _ _ _ _ hi,eq,hq,Panel.tape,applyAt]
  by_cases he : i=strike r <;> simp [he,action]

end Device

theorem tail_line (g : Mask) (t : Int) (j i : Nat) :
    Tape.tail (lineTape g t j) i = lineTape g (t+i) j := by
  funext k; simp only [Tape.tail,lineTape,show t+↑(i+k:Nat)=t+↑i+↑k by omega]

theorem Device.Motion.later {B : Device} (M : B.Motion) (t : Int) (j i : Nat) :
    Tape.tail (M.tape t j) i = M.tape (t+i) j := by
  funext k;simp only [Tape.tail,Motion.tape,show t+↑(i+k:Nat)=t+↑i+↑k by omega]

end Tag7
