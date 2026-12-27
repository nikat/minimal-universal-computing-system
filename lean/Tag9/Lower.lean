module

public import Tag9.Banking
public import Tag9.Passes
public import Tag9.Transfer
public import Tag9.Execution

@[expose] public section

/-!
# From reversible machines to literal tag runs

Use one data block per logical register, flag and latch. The final gate
removes the known unit flags and latches when the halt flag is zero.
The template reads original inputs only in the associated data blocks.
-/
namespace Tag9.Lower
open Packing (store)
open Nine (Word)
variable {Q R E : Type} [DecidableEq Q] [DecidableEq R] [DecidableEq E]
    (m : Machine Q (Slot R) E)

def ports : Ports (Reg Q (Slot R) E) where
  halt := .pc m.halt
  value := .data .hist
  distinct := by simp
  keys := makeEnum
    (m.regs.items.map .data ++ m.states.items.map .pc ++ m.edges.items.map .latch ++ [.zero])
    (by intro i; cases i <;> simp [m.regs.complete,m.states.complete,m.edges.complete])

def source : Reg Q (Slot R) E → Wire R
  | .data (.orig r) => .input r
  | .pc q => .fixed (Select.flag m.entry q)
  | .latch _ => .fixed 1
  | _ => .fixed 0

def template := (ports m).format (Select.program m) (source m)

def At (c : Config Q (Slot R)) (w : Word) :=
  (ports m).Here (Select.program m) (Select.rest c) w

theorem start (x : File R) :
    At m ⟨m.entry,store x 0 0⟩ ((template m).render x) := by
  have eq : (fun i => (source m i).load x) =
      (Select.rest ⟨m.entry,store x 0 0⟩ : File (Reg Q (Slot R) E)) := by
    funext i
    cases i with
    | data r => cases r <;> rfl
    | _ => rfl
  have h := (ports m).start (Select.program m) (source m) x
  rw [eq] at h
  exact h

variable {m} {c d : Config Q (Slot R)} {i : E} {w : Word}

theorem advance (rev : Reversible m) (he : (m.instruction i).enabled c)
    (eq : (m.instruction i).target c = d) (ne : d.pc ≠ m.halt)
    (hw : At m c w) : ∃ v, At m d v ∧ Goes w v := by
  have h := Select.transition rev he
  rw [eq,Select.post_live ne] at h
  refine (ports m).progress h ?_ hw
  change Select.flag d.pc m.halt ≠ 0
  simp [Select.flag,ne]

theorem final {x : File R} {h r a : Nat} (rev : Reversible m)
    (he : (m.instruction i).enabled c)
    (eq : (m.instruction i).target c = ⟨m.halt,store x h 0⟩)
    (empty : ∀ j, x j = 0) (packed : h+2=2^r*(2*a+1)) (hw : At m c w) :
    Reports w r := by
  have run := Select.transition rev he
  rw [eq] at run
  refine (ports m).finish (m:=a) run ?_ ?_ ?_ hw
  · rw [Select.post_done]; rfl
  · intro j ne
    rw [Select.post_done]
    cases j with
    | data s =>
      cases s with
      | orig i => exact empty i
      | hist => exact (ne rfl).elim
      | work => rfl
    | _ => rfl
  · rw [Select.post_done]; exact packed

theorem returns {x y : File R} {h r a : Nat} (rev : Reversible m) (distinct : m.entry ≠ m.halt)
    (steps : Steps m ⟨m.entry,store x 0 0⟩ ⟨m.halt,store y h 0⟩)
    (empty : ∀ j, y j = 0) (packed : h+2=2^r*(2*a+1)) :
    Returns ((template m).render x) r := by
  have aux {c d : Config Q (Slot R)} (path : Steps m c d) (endAt : d=⟨m.halt,store y h 0⟩)
      (non : c.pc ≠ m.halt) (w : Word) (hw : At m c w) : Reports w r := by
    induction path generalizing w with
    | refl => exact (non (by rw [endAt])).elim
    | @push c d i he tail ih =>
      by_cases endNow : ((m.instruction i).target c).pc = m.halt
      · exact final rev he ((tail.terminal rev endNow).trans endAt) empty packed hw
      obtain ⟨v,hv,go⟩ := advance rev he rfl endNow hw
      exact (ih endAt endNow v hv).pre go.walk
  exact (aux steps rfl distinct _ (start m x)).real

theorem diverges {x : File R} (rev : Reversible m) (forever : Forever m (store x 0 0)) :
    Diverges ((template m).render x) := by
  have aux (n : Nat) {c : Config Q (Slot R)} (path : Active m (n+2) c)
      (w : Word) (hw : At m c w) : SafeFor n w := by
    induction n generalizing c w with
    | zero =>
      obtain ⟨i,he,j,hj,_⟩ := path
      have ne := fun h => rev.terminal j (hj.1.symm.trans h)
      obtain ⟨_,_,hq,_⟩ := advance rev he rfl ne hw
      intro k hk
      have hk' : k=0 := by omega
      subst k;exact ⟨_,rfl,hq⟩
    | succ n ih =>
      obtain ⟨i,he,tail⟩ := path
      have ne : ((m.instruction i).target c).pc ≠ m.halt := by
        obtain ⟨j,hj,_⟩ := tail
        exact fun h => rev.terminal j (hj.1.symm.trans h)
      obtain ⟨_,hv,hq,move⟩ := advance rev he rfl ne hw
      exact move.extend hq (ih tail _ hv)
  exact fun n => aux n (forever _) _ (start m x) n (Nat.le_refl _)
end Tag9.Lower
