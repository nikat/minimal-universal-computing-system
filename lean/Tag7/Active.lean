module
public import Tag7.Panel

@[expose] public section
namespace Tag7.Slot
open Tape

def tap (R : Panel) (i : Nat) := !(R.a.centre i ^^ R.d.centre i ^^ R.c.centre i)

def Active (R : Panel) := R.g.active=true ∧ R.a.active=false ∧ R.d.active=false ∧ R.c.active=false

def stretch (p : Bits) (i : Nat) :=
  if i<32 then p i else !p (mirror (192+i)-192)

def focus (b : Bool) (p q : Bits) (k : Nat) (v : Pulse) : Tape :=
  fun i => applyAt b (stretch p i) (stretch q i) k v i

theorem mid_offset (b : Bool) {m : Nat} (h : m%2=0) (i : Nat) :
    atMid b (m+i) = atMid b i := by
  rw [atMid,atMid,odd,show (m+i)%2=i%2 by omega];rfl

theorem apply_offset (b p q : Bool) {m : Nat} (h : m%2=0) (i k : Nat) (v : Pulse) :
    applyAt b p q (m+k) v (m+i) = applyAt b p q k v i := by
  simp [applyAt,mid_offset b h]

namespace Window

theorem start (W : Window) (u : Bool) {i} (hi : i<192) :
    W.bit u i = (W.active && decide (i%4=3)) := by
  rw [W.low _ _ (by omega),raw,ite_eq_left (by omega),half,ite_eq_left hi]

theorem inner (W : Window) (u : Bool) {i} (hi : i<32) :
    W.bit u (192+i) = W.centre i := by
  rw [W.low _ _ (by omega),raw,ite_eq_left (by omega),half,ite_eq_right (by omega),Nat.add_sub_cancel_left]

theorem centre_at (W : Window) (u : Bool) {i} (hi : i<64) :
    W.bit u (192+i) = stretch W.centre i := by
  rw [stretch]
  split
  · exact W.inner _ (by omega)
  have hm : 192 ≤ mirror (192+i) ∧ mirror (192+i)<224 := by
    unfold mirror;split <;> first | omega | split <;> omega
  rw [W.reflect _ _ (by omega) (by omega),W.low _ _ (by omega),raw,ite_eq_left hm.2,
    half,ite_eq_right (by omega)]

theorem last (W : Window) (u : Bool) {i} (hi : i<192) :
    W.bit u (256+i) = !(W.active && decide (i%4=1)) := by
  have hm : mirror (256+i)<192 := by
    unfold mirror;split <;> first | omega | split <;> omega
  have he : mirror (256+i)%4=1+2 ↔ i%4=1 := by
    unfold mirror; split <;> first | omega | split <;> omega
  rw [W.reflect _ _ (by omega) (by omega),W.start _ hm]
  have h : decide (mirror (256+i)%4=3) = decide (i%4=1) := by simp only [he]
  rw [h]

end Window

namespace Panel

variable {R : Panel} (on : Active R)

include on in
theorem warm_path (x : Int) (hx : 12≤x) (b u k v) (hk : 192≤k) :
    Path (R.tape b u k v) 192 true x x := by
  refine ((ramps b).1.raise hx (y':=x) (by omega)).copy ?_
  intro i hi
  obtain ⟨g,a,d,c⟩ := on
  simp [tape,applyAt,show i≠k by omega,ctrl,Window.start _ _ hi,g,a,d,c,warm,regular]

include on in
theorem cool_path (x : Int) (hx : 12≤x) (b u k v) (hk : k<256) :
    Path (Tape.tail (R.tape b u k v) 256) 192 true x x := by
  refine ((ramps b).2.raise hx (y':=x) (by omega)).copy ?_
  intro i hi
  obtain ⟨g,a,d,c⟩ := on
  simp only [Tape.tail,tape,applyAt,ite_eq_right (show 256+i≠k by omega),ctrl,
    Window.last _ _ hi,g,a,d,c,mid_offset _ (show 256%2=0 by decide),cool,regular]
  by_cases h : i%4=1 <;> simp [h]

theorem centre_path {b k s v x y} (u : Bool)
    (h : Path (focus b R.g.centre (tap R) k v) 64 s x y) :
    Path (Tape.tail (R.tape b u (192+k) v) 192) 64 s x y := by
  refine h.copy ?_
  intro i hi
  have he : R.ctrl u (192+i) = stretch (tap R) i := by
    simp only [ctrl,Window.centre_at _ _ hi]
    unfold stretch tap
    split <;> simp
  rw [Tape.tail,tape,Window.centre_at _ _ hi,he,apply_offset _ _ _ (by decide)]
  rfl

include on in
theorem active_path {b k s v x y} (u : Bool) (hk : k<32)
    (hx : 12≤x) (hy : 12≤y) (h : Path (focus b R.g.centre (tap R) k v) 64 s x y) :
    Path (R.tape b u (192+k) v) 448 s x y := by
  have a := (warm_path on _ hx b u (192+k) v (by omega)).weak s
  exact (a.join (centre_path u h)).join ((cool_path on _ hy b u _ v (by omega)).weak s)

end Panel
end Tag7.Slot
