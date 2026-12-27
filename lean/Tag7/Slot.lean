module

public import Tag7.Ending

@[expose] public section
namespace Tag7
namespace Slot

/-- Offsets count commands. Complementation in the second part of
the slot leaves the even/odd column unchanged. -/
def mirror (i : Nat) :=
  if i < 226 then 220+i%2 else if i < 228 then 222+i%2 else 446-2*(i/2)+i%2
def half (active : Bool) (c : Bits) (i : Nat) :=
  if i < 192 then active && decide (i%4=3) else c (i-192)

def neutral (i : Nat) :=
  decide (i%4=1 ∨ i%4=2) ^^
    decide (i=508 ∨ i=510 ∨ i=964 ∨ i=966 ∨ i=972 ∨ i=974 ∨
            i=973 ∨ i=975 ∨ i=993 ∨ i=995)

def tail (defect : Bool) (i : Nat) :=
  if defect ∧ i%512 = 460 ∨ defect ∧ i%512 = 461 then false else neutral i

def raw (active : Bool) (c : Bits) (defect : Bool) (i : Nat) : Bool :=
  if i < 224 then half active c i else
  if i < 448 then !half active c (mirror i) else tail defect i

def terminalG (i : Nat) := decide ((i%2=1 ∧ i≠31) ∨ i=30)
def terminalA (i : Nat) := decide (i=28)

/-- The terminal slot and three immediately preceding slots, in
reverse time. The only nonzero request there is on the helper. -/
def witness (i : Nat) : Bool :=
  let t := 224+4096-i
  if t/1024=4 then raw true terminalG false (t%1024)
  else raw false (if t/1024=3 then terminalA else fun _ => false) false (t%1024)

end Slot

def odd (i : Nat) := decide (i%2=1)
def sign (i : Nat) := decide (0 < i ∧ i%2=0)
def firstCount (a : Bits) (i : Nat) :=
  2 - (a (i+1) ^^ sign i).toNat - (odd i).toNat

def shortened (a : Bits) := (List.range 3071).flatMap
  (fun i => List.replicate (firstCount a i) (odd i))

def collapsed (a : Bits) := shortened (pas (fun i => a (i+1)))

/-- The offsets of skipped singleton data are all multiples of four
when indexed by the order of a clock difference. -/
def rightBit (a f : Bits) : Bits := fun i => !pas a i ^^ (odd i && f (i/4))
def segment (a f : Bits) (n : Nat) :=
  collapsed a ++ slice (rightBit a f) 3072 (n-3072)

theorem mirror_start : Slot.witness 0 = true ∧ Slot.witness 1 = false ∧
    Slot.witness 2 = true ∧ Slot.witness 3 = true := by decide +kernel

end Tag7
