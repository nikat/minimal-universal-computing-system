module

public import Tag8.Buffers
public import Tag9.Banking

@[expose] public section

namespace Tag8
open Tag9 (File Gate Code Change Ports)

variable {α : Type}

/-- The output comes first. All remaining registers are erased in pairs. -/
structure Bank (α : Type) where
  out : α
  flag : α
  rest : List α
  unique : (out :: (rest ++ [flag])).Nodup
  all : ∀ i, i ∈ out :: (rest ++ [flag])

def twins (xs : List α) : List (Copy α) :=
  xs.flatMap fun i => [(i,false),(i,true)]

theorem in_twins (i : Copy α) (xs : List α) : i ∈ twins xs ↔ i.1 ∈ xs := by
  obtain ⟨i,b⟩ := i
  cases b <;> simp [twins]

theorem twins_nodup {xs : List α} (h : xs.Nodup) : (twins xs).Nodup := by
  induction xs with
  | nil => simp [twins]
  | cons a xs ih =>
    rw [List.nodup_cons] at h
    change ((a,false)::(a,true)::twins xs).Nodup
    simp [in_twins,h.1,ih h.2]

namespace Bank
variable (U : Bank α)

def others := U.rest ++ [U.flag]
def order := U.out :: U.others
def keys := twins U.order

theorem complete (i : Copy α) : i ∈ U.keys := (in_twins ..).mpr (U.all _)
theorem nodup : U.keys.Nodup := twins_nodup U.unique
theorem out_free : U.out ∉ U.others := (List.nodup_cons.mp U.unique).1

theorem distinct : U.flag ≠ U.out := by
  intro h
  exact U.out_free (by simp [others,h])

variable [DecidableEq α]

def long (i : α) := decide (i ≠ U.flag ∧ i ≠ U.out)

def normal (x : File α) : File (Copy α) :=
  fun i => base (U.long i.1) + 8*x i.1

def prepare : Gate α :=
  ⟨U.flag,fun i => if U.long i then .down else .stay⟩

def value (H : Nat) (i : α) := if i=U.out then H else 0

def stopFile (H : Nat) : File (Copy α) := fun i => 6+8*U.value H i.1
def target (H : Nat) : File (Copy α) :=
  fun i => if i.1=U.out then 7+8*H else 1

theorem normal_big (x : File α) (i) : 6 ≤ U.normal x i := by
  unfold normal base; split <;> omega

theorem stop_big (H : Nat) (i) : 6 ≤ U.stopFile H i := by
  unfold stopFile;omega

theorem prepare_test : U.long U.prepare.test = false := by simp [long,prepare]

end Bank

def bankOf [DecidableEq α] (A : Ports α) : Bank α where
  out := A.value
  flag := A.halt
  rest := A.other
  unique := by
    rw [List.nodup_cons,List.nodup_append]
    refine ⟨by simp [A.mem_other,Ne.symm A.distinct],A.keys.unique.filter _,by simp,?_⟩
    intro i hi j hj eq
    exact (A.mem_other _ |>.mp hi).1 (eq.trans (by simpa using hj))
  all := by
    intro i
    by_cases h : i=A.halt <;> by_cases e : i=A.value <;> simp [A.mem_other,h,e]

end Tag8
