module

public import Tag9.Counter

@[expose] public section

/-!
Append one reversible packing stage to an arbitrary reversible machine.
The previous halt is its only entry. A private transfer for each of the
two cases empties the history register, then a shared chain doubles it.
-/
namespace Tag9.Packing

inductive State where
  | drain (first : Bool) | inc (first : Bool) | ret (first : Bool)
  | chain (second : Bool) | mid (second : Bool)
  | top | back | test | again | done
  deriving DecidableEq

inductive Label where
  | start | repeatB
  | decH (first : Bool) | incW (first : Bool) | retW (first : Bool) | exitH (first : Bool)
  | add (second : Bool) | next | last | decW | back | exitW | decB | exitB
  deriving DecidableEq

def states : Enum State := makeEnum
  [.drain false,.drain true,.inc false,.inc true,.ret false,.ret true,
   .chain false,.chain true,.mid false,.mid true,.top,.back,.test,.again,.done]
  (by intro s; cases s <;> first | decide | rename_i b; cases b <;> decide)

def labels : Enum Label := makeEnum
  [.start,.repeatB,.decH false,.decH true,.incW false,.incW true,.retW false,.retW true,
   .exitH false,.exitH true,.add false,.add true,.next,.last,.decW,.back,.exitW,.decB,.exitB]
  (by intro e; cases e <;> first | decide | rename_i b; cases b <;> decide)

def disjoint {A B : Type} [DecidableEq A] [DecidableEq B] (as : Enum A) (bs : Enum B) :
    Enum (A ⊕ B) :=
  makeEnum (as.items.map .inl ++ bs.items.map .inr)
    (by intro e; cases e <;> simp [as.complete,bs.complete])

variable {Q R E : Type} [DecidableEq Q] [DecidableEq R] [DecidableEq E]
    (m : Machine Q (Slot R) E) (r : R)

def stage : Label → Edge (Q ⊕ State) (Slot R)
  | .start => ⟨.inl m.halt, .testZ .work, .inr (.drain true)⟩
  | .repeatB => ⟨.inr .again, .testZ .work, .inr (.drain false)⟩
  | .decH b => ⟨.inr (.drain b), .dec .hist, .inr (.inc b)⟩
  | .incW b => ⟨.inr (.inc b), .inc .work, .inr (.ret b)⟩
  | .retW b => ⟨.inr (.ret b), .testP .work, .inr (.drain b)⟩
  | .exitH b => ⟨.inr (.drain b), .testZ .hist, .inr (.chain b)⟩
  | .add b => ⟨.inr (.chain b), .inc .hist, .inr (.mid b)⟩
  | .next => ⟨.inr (.mid false), .testP .hist, .inr (.chain true)⟩
  | .last => ⟨.inr (.mid true), .testP .hist, .inr .top⟩
  | .decW => ⟨.inr .top, .dec .work, .inr .back⟩
  | .back => ⟨.inr .back, .testP .hist, .inr (.chain false)⟩
  | .exitW => ⟨.inr .top, .testZ .work, .inr .test⟩
  | .decB => ⟨.inr .test, .dec (.orig r), .inr .again⟩
  | .exitB => ⟨.inr .test, .testZ (.orig r), .inr .done⟩

def edge : E ⊕ Label → Edge (Q ⊕ State) (Slot R)
  | .inl i => ⟨.inl (m.instruction i).src, (m.instruction i).op, .inl (m.instruction i).dest⟩
  | .inr j => stage m r j

def extend : Machine (Q ⊕ State) (Slot R) (E ⊕ Label) where
  states := disjoint m.states states
  regs := m.regs
  edges := disjoint m.edges labels
  instruction := edge m r
  entry := .inl m.entry
  halt := .inr .done

set_option maxHeartbeats 3000000 in
omit [DecidableEq R] in
theorem reversible (rev : Reversible m) : Reversible (extend m r) := by
  constructor
  · rintro (i|j)
    · simp [extend,edge]
    · cases j <;> simp [extend,edge,stage]
  · rintro ⟨pc,f⟩ i j ⟨hi,ai⟩ ⟨hj,aj⟩
    change pc = (edge m r i).src at hi
    subst pc
    change (edge m r i).src = (edge m r j).src at hj
    change (edge m r i).op.ready f = true at ai
    change (edge m r j).op.ready f = true at aj
    cases i <;> cases j
    · rename_i i j
      exact congrArg Sum.inl (rev.deterministic ⟨(m.instruction i).src,f⟩ i j
        ⟨rfl,ai⟩ ⟨Sum.inl.inj hj,aj⟩)
    · rename_i i j; cases j <;> simp [edge,stage,rev.terminal] at hj
    · rename_i i j; cases i <;> simp [edge,stage,Ne.symm (rev.terminal j)] at hj
    · rename_i i j
      cases i <;> cases j <;> simp [edge,stage,Op.ready] at hj ai aj ⊢
      all_goals simp_all
  · rintro ⟨pc,f⟩ i j ⟨hi,ai⟩ ⟨hj,aj⟩
    change pc = (edge m r i).dest at hi
    subst pc
    change (edge m r i).dest = (edge m r j).dest at hj
    change (edge m r i).op.inv.ready f = true at ai
    change (edge m r j).op.inv.ready f = true at aj
    cases i <;> cases j
    · rename_i i j
      exact congrArg Sum.inl (rev.backward ⟨(m.instruction i).dest,f⟩ i j
        ⟨rfl,ai⟩ ⟨Sum.inl.inj hj,aj⟩)
    · rename_i i j; cases j <;> simp [edge,stage] at hj
    · rename_i i j; cases i <;> simp [edge,stage] at hj
    · rename_i i j
      cases i <;> cases j <;> simp [edge,stage,Op.ready,Op.inv] at hj ai aj ⊢
      all_goals simp_all
end Tag9.Packing
