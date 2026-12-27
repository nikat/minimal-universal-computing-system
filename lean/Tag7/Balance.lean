module
public import Tag7.Finite

@[expose] public section
namespace Tag7

namespace Tape
theorem step2 (a : Tape) (n : Nat) :
    total a (n+2) = total a n + ((a n).change + (a (n+1)).change) := by
  rw [total,total,Int.add_assoc]

theorem between (a : Tape) {i j : Nat} (h : i≤j) :
    -(2*((j:Int)-i)) ≤ total a j-total a i ∧
    total a j-total a i ≤ 2*((j:Int)-i) := by
  have he := concat a i (j-i)
  rw [show i+(j-i)=j by omega] at he
  have := bounded (tail a i) (j-i)
  omega

theorem single {a d : Tape} {c n : Nat} (hc : c<n)
    (h : ∀ i, i<n → i≠c → d i=a i) :
    total d n = total a n + (d c).change - (a c).change := by
  have left : total d c=total a c :=
    total_eq fun i hi => congrArg _ (h i (by omega) (by omega))
  have right : total (tail d (c+1)) (n-(c+1))=total (tail a (c+1)) (n-(c+1)) := by
    apply total_eq
    intro i hi
    simp only [tail,h (c+1+i) (by omega) (by omega)]
  have aux (t : Tape) := concat t (c+1) (n-(c+1))
  have h1 := aux a
  have h2 := aux d
  rw [show c+1+(n-(c+1))=n by omega,show total a (c+1)=total a c+(a c).change by rfl] at h1
  rw [show c+1+(n-(c+1))=n by omega,show total d (c+1)=total d c+(d c).change by rfl] at h2
  omega

end Tape

namespace Slot
open Tape

def Reflected (a : Tape) :=
  ∀ i, 224≤i → i<448 → (a i).change = -(a (mirror i)).change

theorem net_zero (a : Tape) (s : Reflected a) : total a 448=0 := by
  have eq (n : Nat) (hn : n≤110) :
      total a (2*n)+total a 448=total a (448-2*n) := by
    induction n with
    | zero => exact Int.zero_add _
    | succ n ih =>
      have h := ih (by omega)
      have g1 := s (446-2*n) (by omega) (by omega)
      have g2 := s (446-2*n+1) (by omega) (by omega)
      have e1 : mirror (446-2*n)=2*n := by unfold mirror;split <;> first | omega | split <;> omega
      have e2 : mirror (446-2*n+1)=2*n+1 := by unfold mirror;split <;> first | omega | split <;> omega
      rw [e1] at g1
      rw [e2] at g2
      rw [show 448-2*n=446-2*n+2 by omega,step2 a (446-2*n)] at h
      rw [Nat.mul_succ,step2 a (2*n),show 448-(2*n+2)=446-2*n by omega]
      omega
  have e := eq 110 (by decide)
  change total a 220+total a 448 = total a (220+1+1+1+1+1+1+1+1) at e
  have g0 : (a 224).change = -(a 220).change := s _ (by decide) (by decide)
  have g1 : (a 225).change = -(a 221).change := s _ (by decide) (by decide)
  have g2 : (a 226).change = -(a 222).change := s _ (by decide) (by decide)
  have g3 : (a 227).change = -(a 223).change := s _ (by decide) (by decide)
  have h220 := step2 a 220
  have h222 := step2 a 222
  have h224 := step2 a 224
  have h226 := step2 a 226
  change total a 220 + total a 448 = total a 228 at e
  simp only [Nat.reduceAdd] at h220 h222 h224 h226
  omega

structure Ordinary (b : Bool) (a : Tape) : Prop where
  refl : Reflected a
  mid : ∀ i, i<448 → (a i).middle = atMid b i
  head : ∀ i, i<192 → (a i).p=false
  tail : ∀ i, 256≤i → i<448 → (a i).p=true

theorem alternate (h : Ordinary b a) (n : Nat) (hn : n<224) :
    (a (2*n+1)).middle = !(a (2*n)).middle := by
  rw [h.mid _ (by omega),h.mid _ (by omega)]
  simp [atMid,odd,show (2*n+1)%2=1 by omega]

private theorem same_pair (v w : Action) (hp : v.p = w.p) (h : w.middle = !v.middle) :
    2*gain v.p - 1 ≤ v.change+w.change ∧ v.change+w.change ≤ 2*gain v.p + 1 := by
  simp only [Action.change,h,←hp]
  cases v.middle <;> cases v.q <;> cases w.q <;> cases v.p <;> decide

theorem ramp_up (h : Ordinary b a) (n : Nat) (hn : n≤96) :
    (n:Int) ≤ total a (2*n) := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih =>
    have hi := ih (by omega)
    have he := same_pair (a (2*n)) (a (2*n+1))
      (by rw [h.head _ (by omega),h.head _ (by omega)]) (alternate h n (by omega))
    rw [h.head _ (by omega),show gain false = 1 by rfl] at he
    rw [Nat.mul_succ,step2]
    omega

theorem ramp_down (h : Ordinary b a) (n : Nat) (hn : n≤96) :
    (n:Int) ≤ total a (448-2*n) := by
  induction n with
  | zero =>
    rw [show 448-2*0=448 by rfl,net_zero a h.refl];exact Int.le_refl _
  | succ n ih =>
    have hi := ih (by omega)
    let j := 223-n
    have bound : 256 ≤ 2*j ∧ 2*j+1<448 := by unfold j;omega
    have he := same_pair (a (2*j)) (a (2*j+1))
      (by rw [h.tail _ (by omega) (by omega),h.tail _ (by omega) (by omega)])
      (alternate h j (by omega))
    rw [h.tail _ (by omega) (by omega),show gain true = -1 by rfl] at he
    rw [show 448-2*n = 2*j+2 by unfold j;omega,step2] at hi
    rw [show 448-2*(n+1)=2*j by unfold j;omega]
    omega

theorem Ordinary.floor (h : Ordinary b a) {i : Nat} (hi : i≤448) : -2 ≤ total a i := by
  by_cases first : i≤192
  · have hl := ramp_up h (i/2) (by omega)
    have ht := Tape.between a (i:=2*(i/2)) (j:=i) (by omega)
    omega
  by_cases last : 256≤i
  · have hl := ramp_down h ((448-i)/2) (by omega)
    have ht := Tape.between a (i:=i) (j:=448-2*((448-i)/2)) (by omega)
    omega
  have p : 96 ≤ total a 192 := ramp_up h 96 (by decide)
  have q : 96 ≤ total a 256 := ramp_down h 96 (by decide)
  have l := Tape.between a (i:=192) (j:=i) (by omega)
  have r := Tape.between a (i:=i) (j:=256) (by omega)
  omega

theorem Ordinary.safe (h : Ordinary b a) (x : Int) (hx : 9≤x)
    (off : ∀ i, i<448 → (a i).hit=false) : Path a 448 true x x := by
  refine ⟨by rw [net_zero a h.refl,Int.add_zero],fun i hi => Action.high (off i hi) ?_ _⟩
  have := h.floor (Nat.le_of_lt hi)
  omega

theorem Ordinary.modified (h : Ordinary b a) (x : Int) (hx : 9≤x) (d : Tape)
    (c : Nat) (hc : c<448) (eq : ∀ i, i<448 → i≠c → d i=a i)
    (off : ∀ i, i<448 → (d i).hit=false) :
    Path d 448 true x (x+(d c).change-(a c).change) := by
  refine ⟨by rw [single hc eq,net_zero a h.refl];omega,fun i hi => Action.high (off i hi) ?_ _⟩
  have := h.floor (Nat.le_of_lt hi)
  by_cases he : c<i
  · rw [single he (fun j hj hj' => eq j (by omega) hj')]
    have := (d c).limit
    have := (a c).limit;omega
  rw [total_eq (a:=d) (b:=a) (n:=i) (fun j hj => congrArg _ (eq j (by omega) (by omega)))]
  omega

end Slot
end Tag7
