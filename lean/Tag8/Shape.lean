module

public import Tag8.Lift
public import Tag8.Window

@[expose] public section

namespace Tag8

/-- Each A column reads one free bit, its complement or a constant.
In a fold of four rows the constant part cancels. -/
inductive Tap where
  | fixed (b : Bool)
  | pick (j : Nat) (invert : Bool)

namespace Tap

def read (x : Field) : Tap → Bool
  | .fixed b => b
  | .pick j b => if b then !x j else x j

def linear (x : Field) : Tap → Bool
  | .fixed _ => false
  | .pick j _ => x j

theorem add (u : Tap) (x y : Field) :
    (read x u ^^ linear y u) = read (combine x y) u := by
  cases u with
  | fixed b => simp [read,linear]
  | pick j b => cases b <;> cases e : x j <;> cases h : y j <;> simp [read,linear,combine,e,h]

theorem four (u : Tap) (x y z w : Field) :
    (read x u ^^ read y u ^^ read z u ^^ read w u) = linear (sum4 x y z w) u := by
  cases u with
  | fixed b => cases b <;> rfl
  | pick j b =>
    cases b <;> simp [read,linear,sum4]

theorem four_linear (u : Tap) (x y z w : Field) :
    (linear x u ^^ linear y u ^^ linear z u ^^ linear w u) = linear (sum4 x y z w) u := by
  cases u <;> rfl

end Tap

def fieldRow (last : Bool) (x : Field) :=
  let l := (List.range 12).map x
  arch l [x 12,x 13,!(x (if last then 13 else 12)),!(x (if last then 12 else 13))]

theorem field_length (last : Bool) (x : Field) : (fieldRow last x).length = 32 := rfl

theorem field_net (last : Bool) (x : Field) : net (fieldRow last x) = 0 := by
  unfold fieldRow arch
  simp only [net_cat,net_comp,net_rev]
  have end0 : net (alternating 2) = 0 := rfl
  rw [end0]
  have cent : net [x 12,x 13,!(x (if last then 13 else 12)),!(x (if last then 12 else 13))] = 0 := by
    cases last <;> simp only [↓reduceIte,Bool.false_eq_true] <;>
      cases x 12 <;> cases x 13 <;> rfl
  rw [cent];omega

def taps (last : Bool) : List Tap :=
  let l := List.range 12
  pad.map Tap.fixed ++
    (l.map (fun i => .pick i false) ++
      [.pick 12 false,.pick 13 false,.pick (if last then 13 else 12) true,
        .pick (if last then 12 else 13) true] ++
      l.reverse.map (fun i => .pick i true) ++ (alternating 2).map Tap.fixed) ++
    (pad ++ tailBits).map Tap.fixed

def tap (last : Bool) (c : Nat) := (taps last)[c]?.getD (.fixed false)

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

theorem taps_eq (last : Bool) (x : Field) :
    (taps last).map (Tap.read x) = outside (fieldRow last x) := by
  rfl

theorem field_at (last : Bool) (x : Field) {c : Nat} (hc : c < 256) :
    (outside (fieldRow last x))[c]? = some (Tap.read x (tap last c)) := by
  have len : (taps last).length = 256 := rfl
  rw [← taps_eq,List.getElem?_map,tap,List.getElem?_eq_getElem (by omega)]
  rfl

def Task.final {α : Type} : Task α → Bool
  | .close => true
  | .gate .. => false

variable {α : Type} [DecidableEq α]

namespace Bank
variable (U : Bank α)

/-- Entries 0..13 give the first half of A. Entry 14 sets the B bit
at the first central pair of the terminal row. -/
def top (task : Task α) (second : Bool) : Field := fun i =>
  if i = 14 then true else (((U.act task second)[i]?).getD (false,false)).1

def want (task : Task α) (j : Copy α) : Field := fun i =>
  if i = 14 then j.2 else U.top task false i ^^ ((U.bits task false j)[i]?).getD false

theorem top_eq (task : Task α) (s : Bool) :
    (U.act task s).map Prod.fst = fieldRow task.final (U.top task s) := by
  cases task with
  | close => rfl
  | gate g prep =>
    unfold top
    simp only [act,Task.final]
    cases U.long g.test <;> cases prep <;> cases s <;> rfl

theorem want_eq (task : Task α) (s : Bool) (j : Copy α) :
    fieldRow task.final (combine (U.top task s) (U.want task j)) = U.bits task s j := by
  cases task with
  | close =>
    unfold want top
    simp only [act,bits,Task.final]
    cases decide (j.1=U.out) <;> rfl
  | gate g prep =>
    unfold want top
    simp only [act,bits,Task.final]
    split
    · cases U.long g.test <;> cases prep <;> cases s <;> cases j.2 <;> rfl
    · cases U.long g.test <;> cases prep <;> cases s <;> cases g.changes j.1 <;> rfl

theorem controls_first (task : Task α) (s : Bool) :
    (U.controls task s).map Prod.fst = outside (fieldRow task.final (U.top task s)) := by
  rw [controls,wrap,List.map_append,List.map_append,U.top_eq]
  rfl

end Bank
end Tag8
