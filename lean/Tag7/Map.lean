module
public import Tag7.Exit
public import Tag9.Lower

@[expose] public section
namespace Tag7
open Tag9 (File Ports Code Change)

structure Program (α : Type) where
  ports : Ports α
  code : Code α

/-- Test a main row and affect only the helper. -/
def touch (r : Nat) (d : Change) : Gate := ⟨r,fun _ => d⟩

/-- Last two tests, targeting first the helper and then every spare row. -/
def close : List Gate :=
  [touch 2 .down,⟨0,fun j => if 3≤j then .down else .stay⟩]

namespace Program
variable {α : Type} [DecidableEq α] (M : Program α)

/-- Rows 0,1,2 are the helper, history, and halt flag, in this order.
Append the other registers, with at most one spare zero row for parity. -/
def N := 4+2*(M.ports.other.length/2)

def name : Nat → Option α
  | 0 => none
  | 1 => some M.ports.value
  | 2 => some M.ports.halt
  | j+3 => M.ports.other[j]?

def index (r : α) :=
  if r=M.ports.value then 1 else if r=M.ports.halt then 2 else M.ports.other.idxOf r+3

theorem count : 4≤M.N ∧ M.N%2=0 := by unfold N;omega

theorem indexed (r : α) :
    0<M.index r ∧ M.index r<M.N ∧ M.name (M.index r)=some r := by
  by_cases h : r=M.ports.value
  · rw [index,ite_eq_left h,h];exact ⟨by decide,by have := M.count;omega,rfl⟩
  by_cases e : r=M.ports.halt
  · rw [index,ite_eq_right h,ite_eq_left e,e];exact ⟨by decide,by have := M.count;omega,rfl⟩
  have k := List.idxOf_lt_length_iff.mpr ((M.ports.mem_other r).mpr ⟨e,h⟩)
  rw [index,ite_eq_right h,ite_eq_right e,name,List.getElem?_eq_getElem k,List.getElem_idxOf k]
  exact ⟨by omega,by unfold N;omega,rfl⟩

theorem other {j : Nat} (hj : 3≤j) {r : α} (h : M.name j=some r) : r≠M.ports.value := by
  rw [show j=j-3+3 by omega,name] at h
  exact ((M.ports.mem_other r).mp (List.mem_of_getElem? h)).2

def write (g : Tag9.Gate α) (j : Nat) :=
  match M.name j with
  | some i => if i=g.test then Change.stay else g.changes i
  | none => .stay

def relay (g : Tag9.Gate α) : List Gate :=
  [touch (M.index g.test) .down,⟨0,M.write g⟩,touch (M.index g.test) .up]

def book : Book where
  N := M.N
  size := M.count.1
  even := M.count.2
  code := M.code.flatMap M.relay ++ close
  valid := by
    intro g hg
    have := M.count.1
    rcases List.mem_append.mp hg with h|h
    · obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp h
      have idx := (M.indexed a.test).2.1
      simp only [relay,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl
      · exact idx
      · exact Nat.lt_of_lt_of_le (show 0<4 by decide) this
      exact idx
    simp only [close,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact Nat.lt_of_lt_of_le (show 2<4 by decide) this
    exact Nat.lt_of_lt_of_le (show 0<4 by decide) this

def get (x : File α) (j : Nat) : Nat := match M.name j with
  | some i => x i
  | none => 0

def array (x : File α) (a : Int) : Values :=
  fun j => if j=0 then a else 16+4*(M.get x j:Int)

theorem lower (x : File α) {a : Int} (ha : 16≤a) (j : Nat) :
    16≤M.array x a j := by unfold array;split <;> omega

theorem read (x : File α) (a : Int) (i : α) : M.array x a (M.index i)=16+4*(x i:Int) := by
  obtain ⟨h,_,e⟩ := M.indexed i
  simp [array,get,Nat.ne_of_gt h,e]

end Program
end Tag7
