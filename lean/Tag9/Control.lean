module

public import Tag9.While

@[expose] public section

namespace Tag9.While

/-- Only the instruction at the front of the stack touches a register. -/
def index : Stack → Nat
  | .inc i :: _ | .dec i :: _ | .loop i _ :: _ => i
  | _ => 0

/-- There is one edge at an increment and at a sequence. The zero and
positive branches are separate edges at a decrement or loop. -/
def available : Stack → Bool → Bool
  | [], _ => false
  | .dec _ :: _, _ | .loop _ _ :: _, _ => true
  | _, b => !b

def opcode {R : Type} (r : R) (b : Bool) : Stack → Op R
  | .inc _ :: _ => .inc r
  | .dec _ :: _ => if b then .dec r else .testZ r
  | .loop _ _ :: _ => if b then .testP r else .testZ r
  | _ => .nop

def jump (b : Bool) : Stack → Stack
  | [] => []
  | .seq c d :: k => c::d::k
  | .loop i c :: k => if b then c :: .loop i c :: k else k
  | _ :: k => k

def branch (n : Nat) : Stack → Bool
  | .dec _ :: _ | .loop _ _ :: _ => n != 0
  | _ => false

theorem choose {R : Type} (x : File R) (r : R) (b : Bool) (k : Stack) :
    available k b = true ∧ (opcode r b k).ready x = true ↔
    k ≠ [] ∧ b = branch (x r) k := by
  cases k with
  | nil => simp [available]
  | cons c k =>
    cases c <;> cases b <;>
      simp [available,opcode,Op.ready,branch]

theorem index_lt {k : Stack} {l : List Stack} (h : k ∈ l) :
    index k ≤ (l.map index).sum := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp h with rfl|h
    · omega
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

structure Controller where
  source : Cmd
  result : Nat

namespace Controller

variable (p : Controller)

def locations := [] :: labels [] p.source
abbrev State := { k : Stack // k ∈ p.locations }
def choices := (p.locations.attach.flatMap (fun q => [(q,false),(q,true)])).filter
    (fun u => available u.1.val u.2)
abbrev Label := { u : p.State × Bool // u ∈ p.choices }

theorem valid_label (q : p.State) (b : Bool) :
    (q,b) ∈ p.choices ↔ available q.val b = true := by
  rw [choices,List.mem_filter]
  have h : (q,b) ∈ p.locations.attach.flatMap (fun r => [(r,false),(r,true)]) := by
    apply List.mem_flatMap.mpr
    exact ⟨q,List.mem_attach _ _,by cases b <;> simp⟩
  simp only [h,true_and]

def count := p.result + (p.locations.map index).sum + 1
abbrev Reg := Fin p.count

def output : p.Reg := ⟨p.result,by unfold count; omega⟩
def addr (q : p.State) : p.Reg :=
  ⟨index q.val,by have := index_lt q.property; unfold count; omega⟩

def halt : p.State := ⟨[], by simp [locations]⟩

def locate (k : Stack) : p.State :=
  if h : k ∈ p.locations then ⟨k,h⟩ else p.halt

theorem located {k} (h : good p.locations k) : (p.locate k).val = k := by
  have mem : k ∈ p.locations := by
    cases k with
    | nil => simp [locations]
    | cons => exact head_mem h
  simp [locate,mem]

def edge (e : p.Label) : Edge p.State p.Reg :=
  let q := e.val.1
  let b := e.val.2
  ⟨q, opcode (p.addr q) b q.val, p.locate (jump b q.val)⟩

def machine : Machine p.State p.Reg p.Label where
  states := makeEnum p.locations.attach (List.mem_attach _)
  edges := makeEnum p.choices.attach (List.mem_attach _)
  regs := ⟨List.finRange _,List.nodup_finRange _,List.mem_finRange⟩
  entry := p.locate [p.source]
  halt := p.halt
  instruction := p.edge

theorem selected (e : p.Label) (x : File p.Reg) :
    (p.edge e).op.ready x = true ↔
      e.val.1.val ≠ [] ∧ e.val.2 = branch (x (p.addr e.val.1)) e.val.1.val := by
  rw [← choose,(p.valid_label _ _).mp e.property]
  simp [edge]

theorem enabled (q : p.State) (x : File p.Reg) (h : q.val ≠ []) :
    ∃ e : p.Label, (p.edge e).enabled ⟨q,x⟩ := by
  let b := branch (x (p.addr q)) q.val
  have sel := (choose x (p.addr q) b q.val).mpr ⟨h,rfl⟩
  exact ⟨⟨(q,b),(p.valid_label q b).mpr sel.1⟩,rfl,sel.2⟩

theorem standard : Standard p.machine := by
  constructor
  · intro e he
    have mem := (p.valid_label _ _).mp e.property
    change e.val.1 = p.halt at he
    rw [he] at mem
    contradiction
  · rintro ⟨q,x⟩ i j ⟨hi,ei⟩ ⟨hj,ej⟩
    have a := ((p.selected i x).mp ei).2
    have b := ((p.selected j x).mp ej).2
    have eq : i.val.1 = j.val.1 := hi.symm.trans hj
    rw [eq] at a
    exact Subtype.ext (Prod.ext eq (a.trans b.symm))
  · rintro ⟨q,x⟩ h
    exact p.enabled q x (fun e => h (Subtype.ext e))

end Controller
end Tag9.While
