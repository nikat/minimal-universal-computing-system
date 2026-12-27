module

public import Tag9.Format

@[expose] public section

namespace Tag9

/-- Two distinguished registers, before the zero padding needed by the decoder. -/
structure Ports (α : Type) where
  keys : Enum α
  halt : α
  value : α
  distinct : halt ≠ value

namespace Ports

variable {α R : Type} [DecidableEq α] (A : Ports α)

def other := A.keys.items.filter (fun i => decide (i ≠ A.halt ∧ i ≠ A.value))

def extra := if A.other.length < 2 then 2-A.other.length else A.other.length%2

abbrev Id := α ⊕ Fin A.extra

def aux : List A.Id := A.other.map .inl ++ (List.finRange A.extra).map .inr

theorem mem_other (i : α) : i ∈ A.other ↔ i ≠ A.halt ∧ i ≠ A.value := by
  simp [other,A.keys.complete]

theorem aux_size : 2 ≤ A.aux.length ∧ A.aux.length % 2 = 0 := by
  have len : A.aux.length = A.other.length + A.extra := by
    rw [aux,List.length_append,List.length_map,List.length_map,List.length_finRange]
  rw [len,extra]; split <;> omega

theorem aux_unique : A.aux.Nodup := by
  rw [aux,List.nodup_append]
  refine ⟨List.pairwise_map.mpr ?_,List.pairwise_map.mpr ?_,?_⟩
  · exact List.Pairwise.imp (fun h eq => h (Sum.inl.inj eq)) (A.keys.unique.filter _)
  · exact List.Pairwise.imp (fun h eq => h (Sum.inr.inj eq)) (List.nodup_finRange _)
  · simp

def bank : Bank A.Id where
  flag := .inl A.halt
  out := .inl A.value
  rest := A.aux
  keys := {
    items := .inl A.halt :: .inl A.value :: A.aux
    unique := by
      have a : Sum.inl A.halt ∉ A.aux := by simp [aux,mem_other]
      have b : Sum.inl A.value ∉ A.aux := by simp [aux,mem_other]
      exact List.nodup_cons.mpr ⟨by simp [a,A.distinct],List.nodup_cons.mpr ⟨b,A.aux_unique⟩⟩
    complete := by
      rintro (i|i)
      · by_cases a : i=A.halt <;> by_cases b : i=A.value <;> simp [a,b,aux,mem_other]
      · simp [aux,List.mem_finRange] }
  order := rfl
  size := A.aux_size.1
  even := A.aux_size.2

def lifted (x : File α) : File A.Id
  | .inl i => x i
  | .inr _ => 0

def gate (g : Gate α) : Gate A.Id :=
  ⟨.inl g.test, fun i => match i with
    | .inl j => g.changes j
    | .inr _ => .stay⟩

def program (gs : Code α) : Program A.Id := ⟨A.bank,gs.map A.gate⟩

theorem executes {gs : Code α} {x y : File α} (h : Executes gs x y) :
    Executes (A.program gs).code (A.lifted x) (A.lifted y) := by
  induction h with
  | nil => exact .nil _
  | @gate gs y g x hv _ ih =>
    have ok : (A.gate g).valid (A.lifted x) := by
      rintro (i|i)
      · exact hv i
      · simp [gate]
    have eq : (A.gate g).update (A.lifted x) = A.lifted (g.update x) := by
      funext i
      cases i with
      | inl j => by_cases he : j=g.test <;> simp [Gate.update,lifted,gate,he] <;> rfl
      | inr j => by_cases he : x g.test=0 <;> simp [Gate.update,lifted,gate,applyChange,he]
    exact .gate ok (by rw [eq]; exact ih)

def wiring (f : α → Wire R) : A.Id → Wire R
  | .inl j => f j
  | .inr _ => .fixed 0

def format (gs : Code α) (f : α → Wire R) := (A.program gs).format (A.wiring f)

def Here (gs : Code α) (x : File α) := (A.program gs).Here (A.lifted x)

theorem start (gs : Code α) (f : α → Wire R) (x : File R) :
    A.Here gs (fun i => (f i).load x) ((A.format gs f).render x) := by
  have eq : A.lifted (fun i => (f i).load x) = fun i => (A.wiring f i).load x := by
    funext i; cases i <;> rfl
  unfold Here
  rw [eq]; exact (A.program gs).begin_run _ _

theorem progress {gs x y w} (h : Executes gs x y) (live : y A.halt ≠ 0) (hw : A.Here gs x w) :
    ∃ v, A.Here gs y v ∧ Goes w v :=
  (A.program gs).lap (A.executes h) live hw

theorem finish {gs x y w r m} (h : Executes gs x y) (done : y A.halt = 0)
    (clear : ∀ i, i ≠ A.value → y i = 0) (packed : y A.value+2 = 2^r*(2*m+1))
    (hw : A.Here gs x w) : Reports w r := by
  apply (A.program gs).stop (A.executes h) done _ packed hw
  rintro (i|i) hi
  · change Sum.inl i ∈ A.aux at hi
    simp [aux,mem_other] at hi
    exact clear i hi.2
  · rfl
end Ports
end Tag9
