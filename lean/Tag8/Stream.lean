module

public import Tag8.Placement

@[expose] public section

namespace Tag8
open Tag9 (Mask)

def origin (s : Nat) := 256*s
def instant (s c : Nat) : Int := 512*s+c

namespace Program
variable {α : Type} [DecidableEq α] (P : Program α)

def kind (s : Nat) := P.task (s%P.types)
def row (s : Nat) : List Tick :=
  match P.active s with
  | some r => P.bank.controls (P.kind s) r
  | none => wrap false (ticks (fieldRow (P.kind s).final (P.field s)) (lastBeta (P.field s 14)))

def tick (s c : Nat) := ((P.row s)[c]?).getD (false,false)
def pairs := 256*P.slots

def pairAt (t : Int) := P.tick ((t % P.pairs)/256).toNat (t%256).toNat

/-- Interleave A and B commands, extending periodically into the past. -/
def g (s : Int) := if s%2=0 then (P.pairAt (s/2)).1 else (P.pairAt (s/2)).2

theorem slots_pos : 0 < P.slots := P.width_pos _
theorem size_pos : 0 < P.size := Nat.mul_pos (by decide) P.slots_pos

theorem period (t : Int) : P.g (t+↑P.size) = P.g t := by
  have h : (P.size : Int) = 2*(P.pairs:Int) := by simp [size,pairs];omega
  have col : (t/2+(P.pairs:Int))%256 = t/2%256 := by simp [pairs]
  unfold g
  rw [h,show (t+2*(P.pairs:Int))%2=t%2 by omega,show (t+2*(P.pairs:Int))/2=t/2+P.pairs by omega]
  simp [pairAt,col]

theorem even (t : Int) : P.g (2*t) = (P.pairAt t).1 := by
  rw [g,ite_eq_left (by omega),show 2*t/2=t by omega]
theorem oddTime (t : Int) : P.g (2*t+1) = (P.pairAt t).2 := by
  rw [g,ite_eq_right (by omega),show (2*t+1)/2=t by omega]

theorem at_pair {s c} (hs : s < P.slots) (hc : c < 256) :
    P.pairAt (↑(origin s+c)) = P.tick s c := by
  have small : (↑(origin s+c):Int) < P.pairs := by unfold origin pairs;omega
  rw [pairAt,Int.emod_eq_of_lt (by omega) small,
    show (↑(origin s+c):Int)/256=s by unfold origin;omega,
    show (↑(origin s+c):Int)%256=c by unfold origin;omega]
  simp

theorem at_a {s c} (hs : s < P.slots) (hc : c < 256) :
    P.g (instant s (2*c)) = (P.tick s c).1 := by
  rw [show instant s (2*c) = 2*↑(origin s+c) by unfold instant origin;omega,P.even,P.at_pair hs hc]
theorem at_b {s c} (hs : s < P.slots) (hc : c < 256) :
    P.g (instant s (2*c+1)) = (P.tick s c).2 := by
  rw [show instant s (2*c+1) = 2*↑(origin s+c)+1 by unfold instant origin;omega,P.oddTime,P.at_pair hs hc]

set_option maxRecDepth 4096

theorem row_first (s) :
    (P.row s).map Prod.fst = outside (fieldRow (P.kind s).final (P.field s)) := by
  rw [row]
  split
  · next r h => rw [P.bank.controls_first,(P.requested h).1];rfl
  · rfl

theorem row_len (s) : (P.row s).length = 256 := by
  rw [← List.length_map (f:=Prod.fst),P.row_first]
  rfl

theorem tick_at (s : Nat) {c} (hc : c < 256) : (P.row s)[c]? = some (P.tick s c) := by
  rw [tick,List.getElem?_eq_getElem (by rw [P.row_len];exact hc)]
  rfl

theorem a_bit (s : Nat) {c} (hc : c < 256) :
    (P.tick s c).1 = Tap.read (P.field s) (tap (P.kind s).final c) := by
  have h := field_at (P.kind s).final (P.field s) hc
  rw [← P.row_first,List.getElem?_map,P.tick_at s hc] at h
  exact Option.some.inj h

theorem b_bit {s : Nat} (h : P.kind s = .close) : (P.tick s reportAt).2 = P.field s 14 := by
  rw [tick,row,h]
  split
  · next r ha => rw [(P.requested ha).1]; rfl
  · rfl

theorem end_bit (s : Nat) : (P.tick s 255).2 = false := by
  have aux {active : Bool} {cs : List Tick} (h : cs.length = 32) :
      ((wrap active cs)[255]?).getD (false,false) = (true,false) := by
    rw [wrap,List.getElem?_append_right (by
      rw [List.length_append,h];cases active <;> decide),List.length_append,h]
    cases active <;> rfl
  rw [tick,row]
  split
  · next r _ =>
    have len : (P.bank.act (P.kind s) r).length = 32 := by
      rw [← List.length_map (f:=Prod.fst),P.bank.top_eq];rfl
    rw [Bank.controls,aux len]
  · rw [aux (by rfl)]

theorem pre_slot (s : Nat) : P.g (time (origin s)-1) = false := by
  rw [show time (origin s)-1 = 2*((origin s:Int)-1)+1 by unfold time;omega,P.oddTime,pairAt,
    show (((origin s:Int)-1)%256).toNat=255 by unfold origin;omega]
  exact P.end_bit _

end Program
end Tag8
