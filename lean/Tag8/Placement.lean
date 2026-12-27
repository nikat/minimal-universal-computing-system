module

public import Tag8.Position

@[expose] public section

namespace Tag8.Program
variable {α : Type} [DecidableEq α] (P : Program α)

def task (k : Nat) := (P.tasks[k]?).getD .close
def offset : Task α → Nat
  | .gate g _ => 3 * P.width (P.index (g.test,true))
  | .close => 0

def first (k : Nat) := k*P.stage + k
def second (k : Nat) := P.first k + P.offset (P.task k)

theorem offset_size (t : Task α) : P.types + P.offset t ≤ P.stage := by
  cases t with
  | close =>
    have h := P.width_mono (Nat.zero_le P.levels)
    simpa [offset,stage,width] using h
  | gate g prep =>
    let j := (g.test,true)
    have h := P.width_mono (P.idx j)
    rw [P.width_next] at h
    have low : P.types ≤ P.width (P.index j) := by
      simpa only [width,Nat.pow_zero,Nat.mul_one] using P.width_mono (Nat.zero_le (P.index j))
    exact Nat.le_trans (by rw [offset];change P.types+3*P.width (P.index j) ≤ _;omega) h

theorem first_le (k) : P.first k ≤ P.second k := Nat.le_add_right ..
theorem second_lt {k} (h : k < P.types) : P.second k < (k+1)*P.stage := by
  have := P.offset_size (P.task k)
  rw [Nat.succ_mul,second,first];omega

theorem stage_end {k} (h : k ≤ P.types) : k*P.stage ≤ P.slots := by
  rw [P.capacity];exact Nat.mul_le_mul_right _ h

theorem marker_mod {k : Nat} (h : k < P.types) :
    P.first k % P.types = k ∧ P.second k % P.types = k := by
  have left : P.first k % P.types = k := by
    unfold first stage width
    rw [← Nat.mul_assoc,Nat.mul_comm k,Nat.mul_assoc,Nat.mul_add_mod,Nat.mod_eq_of_lt h]
  refine ⟨left,?_⟩
  unfold second
  cases P.task k with
  | close => exact left
  | gate g prep =>
    rw [offset,width,← Nat.mul_assoc,Nat.mul_comm 3,Nat.mul_assoc,Nat.add_mul_mod_self_left]
    exact left

/-- A slot is active only at the one or two locations of its type. -/
def active (s : Nat) : Option Bool :=
  let k := s % P.types
  if k < P.count then
    if s = P.first k then some false else if s = P.second k then some true else none
  else none

theorem active_first {k} (h : k < P.count) : P.active (P.first k) = some false := by
  simp [active,(P.marker_mod (Nat.lt_trans h P.types_gt)).1,h]

theorem active_second {k} (h : k < P.count) (lt : P.first k < P.second k) :
    P.active (P.second k) = some true := by
  simp [active,(P.marker_mod (Nat.lt_trans h P.types_gt)).2,h,Nat.ne_of_gt lt]

theorem occupied {s r} (h : P.active s = some r) :
    s%P.types < P.count ∧
      ((s=P.first (s%P.types) ∧ r=false) ∨
        (s=P.second (s%P.types) ∧ s≠P.first (s%P.types) ∧ r=true)) := by
  unfold active at h
  dsimp only at h
  split at h
  · next hl =>
    refine ⟨hl,?_⟩
    split at h
    · next he => exact Or.inl ⟨he,(Option.some.inj h).symm⟩
    · next ne =>
      split at h
      · next he => exact Or.inr ⟨he,ne,(Option.some.inj h).symm⟩
      · contradiction
  · contradiction

theorem belongs {s r} (h : P.active s = some r) :
    let k := s%P.types
    k*P.stage ≤ s ∧ s < (k+1)*P.stage ∧ P.first k ≤ s ∧ s ≤ P.second k := by
  let k := s%P.types
  have low : k*P.stage ≤ P.first k := Nat.le_add_right ..
  have high := P.second_lt (Nat.mod_lt s P.types_pos)
  have sep := P.first_le k
  have cases' : s=P.first k ∨ s=P.second k := (P.occupied h).2.imp And.left And.left
  change P.second k < (k+1)*P.stage at high
  change k*P.stage ≤ s ∧ s < (k+1)*P.stage ∧ P.first k ≤ s ∧ s ≤ P.second k
  omega

def keyAt (k : Nat) :=
  (P.bank.keys[P.levels-(k+1)]?).getD (P.bank.out,false)

theorem keyAt_index (j) : P.keyAt (P.index j) = j := by
  have h := Tag9.pos_lt (P.bank.complete j)
  rw [keyAt,show P.levels-(P.index j+1) = Tag9.pos j P.bank.keys by unfold index levels;omega,
    List.getElem?_eq_getElem h]
  exact List.getElem_idxOf h

def request (level s : Nat) : Field :=
  let k := s%P.types
  if level = P.depth then P.bank.top (P.task k) (decide (s ≠ P.first k))
  else P.bank.want (P.task k) (P.keyAt level)

def grid : Grid where
  base := P.types
  positive := P.types_pos
  first := P.first
  second := P.second
  wish := P.request

def field (s : Nat) := P.grid.layer P.depth s
def folded (j : Copy α) (s : Nat) := P.grid.layer (P.index j) (s%P.width (P.index j))

theorem requested {s r} (h : P.active s = some r) :
    P.field s = P.bank.top (P.task (s%P.types)) r ∧
    ∀ j, P.folded j s = P.bank.want (P.task (s%P.types)) j := by
  obtain ⟨_,cases'⟩ := P.occupied h
  have occ : s=P.grid.first (s%P.grid.base) ∨ s=P.grid.second (s%P.grid.base) :=
    cases'.imp And.left And.left
  have eq : decide (s ≠ P.first (s%P.types)) = r := by
    rcases cases' with ⟨e,rfl⟩ | ⟨_,ne,rfl⟩
    · exact decide_eq_false (by exact fun bad => bad e)
    · exact decide_eq_true ne
  have sm : s < P.grid.width P.depth := Nat.lt_of_lt_of_le (P.belongs h).2.1
    (P.stage_end (Nat.mod_lt s P.types_pos))
  constructor
  · have top := P.grid.exact_at P.depth s occ
    rw [Nat.mod_eq_of_lt sm] at top
    change P.field s = P.request P.depth s at top
    simp [top,request,eq]
  · intro j
    have low := P.grid.exact_at (P.index j) s occ
    change P.folded j s = P.request (P.index j) (s%P.width (P.index j)) at low
    have dvd : P.types ∣ P.width (P.index j) := P.grid.divides _
    simp [low,request,P.keyAt_index, Nat.ne_of_lt (P.depth_gt j),Nat.mod_mod_of_dvd _ dvd]

end Tag8.Program
