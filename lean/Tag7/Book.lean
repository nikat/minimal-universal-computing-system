module
public import Tag7.Group

@[expose] public section
namespace Tag7
open Slot Grid

inductive Scene where
  | slope
  | gate (g : Gate)
  | rest
  | last

/-- A program description. All positions in an untuned block are
fixed by the number of rows and the list of elementary tests. -/
structure Book where
  N : Nat
  size : 4 ≤ N
  even : N%2=0
  code : List Gate
  valid : ∀ g ∈ code, g.row < N

namespace Book
variable (P : Book)

def stages := 2^((P.code.length+5).log2+1)
def endIndex := P.stages-1
def slots := span P.N * P.stages
def B := 1024*P.slots
def start (k : Nat) : Int := ↑(span P.N*k)
def finish : Int := P.slots-1

theorem space : P.code.length+5 < P.stages := Nat.lt_log2_self
theorem many : 6 ≤ P.stages := by have := P.space;omega
theorem stages_pos : 0<P.stages := Nat.two_pow_pos _
theorem last_room : P.code.length+4 < P.endIndex := by
  have := P.space;unfold endIndex;omega
theorem final_lt : P.endIndex < P.stages := by have := P.many;unfold endIndex;omega
theorem end_eq : P.endIndex+1=P.stages := by have := P.many;unfold endIndex;omega

theorem large : 8 ≤ U P.N := Grid.minimum (by have := P.size;omega)

theorem advance (k) : P.start (k+1)=P.start k+span P.N := by
  simp [start,Nat.mul_succ]
theorem final_slot : P.start P.endIndex+span P.N-1=P.finish := by
  rw [←P.advance,P.end_eq];rfl

theorem slot_count : 6*span P.N ≤ P.slots := by
  rw [Nat.mul_comm];exact Nat.mul_le_mul_left _ P.many

theorem inserted : gap P.N<P.B := by
  have := P.slot_count
  have := gap_eq P.N
  have := stride_pos P.N
  unfold B;unfold width span at *;omega

theorem big : 4096≤P.B := by
  have := P.slot_count;have := stride_pos P.N
  unfold span at *;unfold B;omega

theorem power : Dyad P.B := by
  have r : Dyad (stride P.N) := ⟨3*P.N,by rw [Nat.pow_mul];rfl⟩
  exact Dyad.mul ⟨10,rfl⟩ (Dyad.mul (Dyad.mul ⟨1,rfl⟩ r) ⟨_,rfl⟩)

def task (k : Nat) :=
  if k < 4 then Scene.slope else
  if k = P.endIndex then .last else
  match P.code[k-4]? with
  | some g => .gate g
  | none => .rest

theorem initial {k} (h : k<4) : P.task k=.slope := by rw [task,ite_eq_left h]

theorem final_task : P.task P.endIndex=.last := by
  have := P.last_room
  rw [task,ite_eq_right (by omega),ite_eq_left rfl]

theorem task_gate {k : Nat} {g : Gate} (h : P.code[k]?=some g) :
    P.task (4+k) = .gate g := by
  have hk : k<P.code.length := by
    by_cases he : k<P.code.length
    · exact he
    rw [List.getElem?_eq_none (by omega)] at h;contradiction
  have := P.last_room
  simp [task,show 4+k ≠ P.endIndex by omega,h]

theorem task_rest {k} (lo : 4+P.code.length≤k) (hi : k<P.endIndex) :
    P.task k=.rest := by
  simp [task,show ¬k<4 by omega,Nat.ne_of_lt hi,
    List.getElem?_eq_none (show P.code.length≤k-4 by omega)]

def sc (s : Int) := P.task ((s/↑(span P.N))%↑P.stages).toNat
def localSlot (s : Int) := s%↑(span P.N)

theorem here (k : Nat) (hk : k<P.stages) (i : Int) (lo : 0≤i) (hi : i<span P.N) :
    P.sc (P.start k+i) = P.task k ∧ P.localSlot (P.start k+i) = i := by
  have he : i+↑(span P.N)*(k:Int)=P.start k+i := by rw [start,Int.natCast_mul,Int.add_comm]
  have h := (Int.ediv_emod_unique (b:=(span P.N:Int)) (by omega)).mpr ⟨he,lo,hi⟩
  exact ⟨by rw [sc,h.1,Int.emod_eq_of_lt (by omega) (by omega),Int.toNat_natCast],h.2⟩

theorem repeatSlot (s l : Int) :
    P.sc (s+↑P.slots*l)=P.sc s ∧ P.localSlot (s+↑P.slots*l)=P.localSlot s := by
  have := span_pos P.N
  unfold sc localSlot slots
  rw [Int.natCast_mul,Int.mul_assoc,Int.add_mul_ediv_left _ _ (by omega),
    Int.add_mul_emod_self_left,Int.add_mul_emod_self_left];exact ⟨rfl,rfl⟩

def buildWindow (scene : Scene) (v : Int) (f : Bool) : Window :=
  let z := v-U P.N
  match scene with
  | .slope => ⟨false,constant false,decide (z=0),f⟩
  | .gate g => ⟨decide (z=0 ∨ z=4*U g.row),build P.N g z,false,f⟩
  | .rest => ⟨false,constant false,false,f⟩
  | .last => ⟨decide (v=span P.N-1),final P.N (v-(span P.N-1)),false,f⟩

def win (f : Int → Bool) (s : Int) := P.buildWindow (P.sc s) (P.localSlot s) (f s)
def panel (f : Int → Bool) (s : Int) (j : Nat) := collect (P.win f) s j

theorem win_here (f : Int → Bool) {k : Nat} (hk : k<P.stages) {i : Int} (lo : 0≤i)
    (hi : i<span P.N) :
    P.win f (P.start k+i) = P.buildWindow (P.task k) i (f (P.start k+i)) := by
  rw [win,(P.here k hk i lo hi).1,(P.here k hk i lo hi).2]

end Book
end Tag7
