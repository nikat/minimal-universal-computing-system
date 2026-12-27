module

public import Tag9.Transfer

@[expose] public section

/-!
# Making the source reversible

A chain per destination records which edge led there. The chain has
one increment station for each edge and a separate end station. Entering
at station i adds N-i to the new history. Each unit of old history
then contributes another N. Even when N is zero the machine is defined.
-/

namespace Tag9.History

inductive Place (Q E : Type) (N : Nat) where
  | original (q : Q)
  | prepare (e : E)
  | drain (e : E)
  | credit (e : E)
  | station (q : Q) (i : Fin (N+1))
  | pass (q : Q) (i : Fin N)
  | loop (q : Q)
  deriving DecidableEq

inductive Action (Q E : Type) (N : Nat) where
  | perform (e : E)
  | beginDrain (e : E)
  | debit (e : E)
  | deposit (e : E)
  | joinChain (e : E)
  | add (q : Q) (i : Fin N)
  | forward (q : Q) (i : Fin N)
  | pull (q : Q)
  | returnLeft (q : Q)
  | finish (q : Q)
  deriving DecidableEq

variable {Q R E : Type} [DecidableEq E]

def originalOp : Op R → Op (Slot R)
  | .inc r => .inc (.orig r)
  | .dec r => .dec (.orig r)
  | .testZ r => .testZ (.orig r)
  | .testP r => .testP (.orig r)
  | .nop => .nop

theorem enabled_op (f : File (Slot R)) (a : Op R) :
    (originalOp a).ready f = a.ready (fun r => f (.orig r)) := by
  cases a <;> rfl

variable (m : Machine Q R E)
abbrev N := m.edges.items.length
abbrev PC := Place Q E (N m)
abbrev Key := Action Q E (N m)

def index (e : E) : Fin (N m) :=
  ⟨pos e m.edges.items,pos_lt (m.edges.complete e)⟩

theorem index_unique {i j : E} (h : index m i = index m j) : i=j :=
  pos_inj (m.edges.complete i) (m.edges.complete j) (congrArg Fin.val h)

variable [DecidableEq Q] [DecidableEq R]

def instruction : Key m → Edge (PC m) (Slot R)
  | .perform e =>
    ⟨.original (m.instruction e).src,originalOp (m.instruction e).op,.prepare e⟩
  | .beginDrain e => ⟨.prepare e,.testZ .work,.drain e⟩
  | .debit e => ⟨.drain e,.dec .hist,.credit e⟩
  | .deposit e => ⟨.credit e,.inc .work,.drain e⟩
  | .joinChain e =>
    ⟨.drain e,.testZ .hist,.station (m.instruction e).dest (index m e).castSucc⟩
  | .add q i => ⟨.station q i.castSucc,.inc .hist,.pass q i⟩
  | .forward q i => ⟨.pass q i,.testP .hist,.station q i.succ⟩
  | .pull q => ⟨.station q (Fin.last _),.dec .work,.loop q⟩
  | .returnLeft q => ⟨.loop q,.testP .hist,.station q 0⟩
  | .finish q => ⟨.station q (Fin.last _),.testZ .work,.original q⟩

def machine : Machine (PC m) (Slot R) (Key m) where
  entry := .original m.entry
  halt := .original m.halt
  regs := makeEnum ([.hist,.work] ++ m.regs.items.map .orig)
    (by intro i; cases i <;> simp [m.regs.complete])
  states := makeEnum
    (m.states.items.flatMap (fun q => [.original q,.loop q] ++
        (List.finRange (N m+1)).map (.station q) ++ (List.finRange (N m)).map (.pass q)) ++
     m.edges.items.flatMap (fun e => [.prepare e,.drain e,.credit e]))
    (by intro i; cases i <;> simp [m.states.complete,m.edges.complete,List.mem_finRange])
  edges := makeEnum
    (m.edges.items.flatMap (fun e => [.perform e,.beginDrain e,.debit e,.deposit e,.joinChain e]) ++
     m.states.items.flatMap (fun q => [.pull q,.returnLeft q,.finish q] ++
       (List.finRange (N m)).flatMap (fun i => [.add q i,.forward q i])))
    (by intro i; cases i <;> simp [m.states.complete,m.edges.complete,List.mem_finRange])
  instruction := instruction m

@[simp] theorem machine_edge : (machine m).instruction = instruction m := rfl

private theorem away {n} (i : Fin n) : i.castSucc ≠ Fin.last n := by
  intro he
  have := congrArg Fin.val he
  simp at this
  omega

set_option maxHeartbeats 2400000 in
theorem reversible (h : Standard m) : Reversible (machine m) := by
  constructor
  · intro a
    change (instruction m a).src ≠ Place.original m.halt
    cases a <;> simp [instruction,h.terminal]
  · rintro ⟨pc,f⟩ i j ⟨a,b⟩ ⟨c,d⟩
    change pc = (instruction m i).src at a
    subst pc
    cases i <;> cases j <;> simp [instruction,Fin.castSucc_inj,Op.ready,away,
      (fun k => Ne.symm (away k))] at c b d ⊢
    case perform.perform u v =>
      change (originalOp (m.instruction u).op).ready f = true at b
      change (originalOp (m.instruction v).op).ready f = true at d
      rw [enabled_op] at b d
      exact h.deterministic ⟨(m.instruction u).src,fun i => f (.orig i)⟩ u v ⟨rfl,b⟩ ⟨c,d⟩
    all_goals simp_all
  · rintro ⟨pc,f⟩ i j ⟨a,b⟩ ⟨c,d⟩
    change pc = (instruction m i).dest at a
    subst pc
    cases i <;> cases j <;>
      simp [Edge.inverse,instruction,Op.inv,Op.ready,Fin.castSucc_inj,Fin.succ_ne_zero,
        (fun k => Ne.symm (Fin.succ_ne_zero k))] at c b d ⊢
    case joinChain.joinChain => exact index_unique m c.2
    all_goals simp_all
end Tag9.History
