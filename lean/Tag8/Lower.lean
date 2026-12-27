module

public import Tag8.Format
public import Tag8.Execution
public import Tag9.Lower

@[expose] public section

/-!
The history, packing and three passes over the reversible edges are
independent of the tag alphabet. Reuse those constructions up to the
gate interface, then use the paired physical registers of Tag8.
-/
namespace Tag8.Lower

open Tag9 (Machine Slot Config File Reversible Steps Forever Active Reg Wire)
open Tag9.Packing (store)
open Tag9.Lower (ports source)

variable {Q R E : Type} [DecidableEq Q] [DecidableEq R] [DecidableEq E]
    (m : Machine Q (Slot R) E)

def program : Program (Reg Q (Slot R) E) := ⟨bankOf (ports m),Tag9.Select.program m⟩

def template := (program m).format (source m)

def encode (c : Config Q (Slot R)) := (program m).here (Tag9.Select.rest c)

theorem start (x : File R) :
    (template m).render x = encode m ⟨m.entry,store x 0 0⟩ := by
  have eq : (fun i => (source m i).load x) =
      (Tag9.Select.rest ⟨m.entry,store x 0 0⟩ : File (Reg Q (Slot R) E)) := by
    funext i
    cases i with
    | data r => cases r <;> rfl
    | _ => rfl
  rw [template,Program.render,eq];rfl

variable {m} {c : Config Q (Slot R)} {i : E}

theorem advance (rev : Reversible m) (he : (m.instruction i).enabled c)
    (ne : ((m.instruction i).target c).pc ≠ m.halt) :
    Goes (encode m c) (encode m ((m.instruction i).target c)) := by
  have h := Tag9.Select.transition rev he
  rw [Tag9.Select.post_live ne] at h
  apply (program m).lap h
  change Tag9.Select.flag ((m.instruction i).target c).pc m.halt ≠ 0
  simp [Tag9.Select.flag,ne]

theorem final {y : File R} {h r a : Nat} (rev : Reversible m)
    (he : (m.instruction i).enabled c)
    (eq : (m.instruction i).target c = ⟨m.halt,store y h 0⟩)
    (empty : ∀ j, y j = 0) (packed : h+2=2^r*(2*a+1)) :
    Reports (encode m c) r := by
  have run := Tag9.Select.transition rev he
  rw [eq] at run
  refine (program m).finish (m:=a) run ?_ ?_
  · intro j ne
    rw [Tag9.Select.post_done]
    cases j with
    | data s =>
      cases s with
      | orig i => exact empty i
      | hist => exact (ne rfl).elim
      | work => rfl
    | _ => rfl
  · rw [Tag9.Select.post_done]; exact packed

theorem returns {x y : File R} {h r a : Nat} (rev : Reversible m) (distinct : m.entry ≠ m.halt)
    (steps : Steps m ⟨m.entry,store x 0 0⟩ ⟨m.halt,store y h 0⟩)
    (empty : ∀ j, y j = 0) (packed : h+2=2^r*(2*a+1)) :
    Returns ((template m).render x) r := by
  have aux {c d : Config Q (Slot R)} (path : Steps m c d) (endAt : d=⟨m.halt,store y h 0⟩)
      (non : c.pc ≠ m.halt) : Reports (encode m c) r := by
    induction path with
    | refl => exact (non (by rw [endAt])).elim
    | @push c d i he tail ih =>
      by_cases endNow : ((m.instruction i).target c).pc = m.halt
      · exact final rev he ((tail.terminal rev endNow).trans endAt) empty packed
      exact (ih endAt endNow).pre (advance rev he endNow).walk
  rw [start];exact (aux steps rfl distinct).real

theorem diverges {x : File R} (rev : Reversible m) (forever : Forever m (store x 0 0)) :
    Diverges ((template m).render x) := by
  have aux (n : Nat) {c : Config Q (Slot R)} (path : Active m (n+2) c) :
      SafeFor n (encode m c) := by
    induction n generalizing c with
    | zero =>
      obtain ⟨i,he,j,hj,_⟩ := path
      have ne := fun h => rev.terminal j (hj.1.symm.trans h)
      intro k hk
      have hk' : k=0 := by omega
      subst k;exact ⟨_,rfl,(advance rev he ne).1⟩
    | succ n ih =>
      obtain ⟨i,he,tail⟩ := path
      have ne : ((m.instruction i).target c).pc ≠ m.halt := by
        obtain ⟨j,hj,_⟩ := tail
        exact fun h => rev.terminal j (hj.1.symm.trans h)
      have go := advance rev he ne
      exact go.2.extend go.1 (ih tail)
  rw [start]
  exact fun n => aux n (forever _) n (Nat.le_refl _)

end Tag8.Lower
