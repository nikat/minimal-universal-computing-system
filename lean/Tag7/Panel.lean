module
public import Tag7.Balance
public import Tag7.Tail

@[expose] public section
namespace Tag7.Slot

structure Window where
  active : Bool
  centre : Bits
  defect : Bool
  flip : Bool

def Window.bit (W : Window) (u : Bool) (i : Nat) :=
  raw W.active W.centre W.defect i ^^ (W.flip && toggle u (i%512))

theorem Window.low (W : Window) (u : Bool) (i : Nat) (hi : i<448) :
    W.bit u i = raw W.active W.centre W.defect i := by
  have h : toggle u (i%512)=false := by
    unfold toggle;rw [Nat.mod_eq_of_lt (by omega)]
    cases u <;> simp <;> omega
  simp [bit,h]

theorem Window.high (W : Window) (u : Bool) (i : Nat) (hi : 448≤i) :
    W.bit u i = shade u W.flip W.defect i := by
  simp [bit,raw,shade,show ¬i<224 by omega,show ¬i<448 by omega]

theorem mir_lo {i : Nat} (hi : 224≤i) (hj : i<448) :
    mirror i < 224 ∧ odd (mirror i) = odd i := by
  have eq : mirror i%2=i%2 := by
    unfold mirror;split <;> first | omega | split <;> omega
  exact ⟨by unfold mirror;split <;> first | omega | split <;> omega,by rw [odd,eq];rfl⟩

theorem Window.reflect (W : Window) (u : Bool) (i : Nat) (hi : 224≤i) (hj : i<448) :
    W.bit u i = !W.bit u (mirror i) := by
  have h := (mir_lo hi hj).1
  rw [W.low _ _ hj,W.low _ _ (by omega),raw,ite_eq_right (by omega),ite_eq_left hj,raw,ite_eq_left h]

structure Panel where
  g : Window
  a : Window
  d : Window
  c : Window

structure Pulse where
  p : Bool
  q : Bool
  hit : Bool
  deriving DecidableEq

def blank : Pulse := ⟨false,false,false⟩

def applyAt (b p q : Bool) (k : Nat) (v : Pulse) (i : Nat) :=
  if i=k then action (atMid b i) (p ^^ v.p) (q ^^ v.q) v.hit
  else action (atMid b i) p q false

theorem apply_blank (b p q k i) :
    applyAt b p q k blank i = action (atMid b i) p q false := by simp [applyAt,blank]

namespace Panel
variable (R : Panel)

def ctrl (u : Bool) (i : Nat) := !(R.a.bit u i ^^ R.d.bit u i ^^ R.c.bit u i)

def tape (b u : Bool) (k : Nat) (v : Pulse) : Tape := fun i =>
  applyAt b (R.g.bit u i) (R.ctrl u i) k v i

def base (b u : Bool) := regular b (R.g.bit u) (R.ctrl u)
def qDefect := R.a.defect ^^ R.d.defect ^^ R.c.defect
def qFlip := R.a.flip ^^ R.d.flip ^^ R.c.flip

theorem noEvent (b u k) : R.tape b u k blank = R.base b u := by
  funext i;exact apply_blank ..

theorem high (b u k v) (hk : k<448) :
    Tape.tail (R.tape b u k v) 448 = buffer b u R.g.flip R.qFlip R.g.defect R.qDefect := by
  funext i
  simp only [Tape.tail,tape,applyAt,ite_eq_right (show 448+i≠k by omega),ctrl,
    Window.high _ _ _ (show 448≤448+i by omega),shade_sum]
  simp [buffer,regular,qDefect,qFlip,atMid,odd,show (448+i)%2=i%2 by omega]
  rfl

theorem reflects (b u) : Reflected (R.base b u) := by
  intro i hi hj
  have h : R.ctrl u i= !R.ctrl u (mirror i) := by
    simp [ctrl,Window.reflect _ _ _ hi hj]
  have e : atMid b (mirror i) = atMid b i := by rw [atMid,atMid,(mir_lo hi hj).2]
  simp only [base,regular,h,Window.reflect _ _ _ hi hj,e,action,Action.change]
  cases atMid b i <;> cases R.g.bit u (mirror i) <;> cases R.ctrl u (mirror i) <;> decide

theorem ordinary (b u) (off : R.g.active=false) : Ordinary b (R.base b u) := by
  refine ⟨R.reflects _ _,fun _ _ => rfl,?_,?_⟩
  · intro i hi
    change R.g.bit u i=false
    simp [Window.low _ _ _ (show i<448 by omega),raw,show i<224 by omega,hi,half,off]
  · intro i hi hj
    change R.g.bit u i=true
    have h : mirror i < 192 := by unfold mirror;split <;> first | omega | split <;> omega
    rw [R.g.reflect u i (by omega) hj,R.g.low u _ (by omega),raw,ite_eq_left (by omega),
      half,ite_eq_left h,off];rfl

end Panel
end Tag7.Slot
