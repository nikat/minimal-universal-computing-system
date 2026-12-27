module

public import Tag9.Select

@[expose] public section

namespace Tag9.Select
variable {α Q R E : Type} [DecidableEq α] [DecidableEq Q] [DecidableEq R] [DecidableEq E]

-- A pass has exactly one active entry. Entries before it preserve x
-- and entries after it preserve y.
omit [DecidableEq E] in
theorem pass (keys : Enum E) (f : E → Code α) (i : E) {x y : File α}
    (go : Executes (f i) x y)
    (skip : ∀ j, j ≠ i → Executes (f j) x x ∧ Executes (f j) y y) :
    Executes (keys.items.flatMap f) x y := by
  have idle (xs : List E) (absent : i ∉ xs) :
      Executes (xs.flatMap f) x x ∧ Executes (xs.flatMap f) y y := by
    induction xs with
    | nil => exact ⟨.nil _,.nil _⟩
    | cons j xs ih =>
      simp at absent
      have h := skip j (Ne.symm absent.1)
      rw [List.flatMap_cons]
      exact ⟨h.1.append (ih absent.2).1,h.2.append (ih absent.2).2⟩
  obtain ⟨ls,rs,eq,h⟩ := List.eq_append_cons_of_mem (keys.complete i)
  have nd := keys.unique
  rw [eq,List.nodup_append,List.nodup_cons] at nd
  rw [eq,List.flatMap_append,List.flatMap_cons]
  exact (idle ls h).1.append (go.append (idle rs nd.2.1.1).2)

def rest (c : Config Q R) : File (Reg Q R E) := file c (fun _ => 1)
def marked (c : Config Q R) (i : E) := file c (put (fun _ => 1) i 0)

theorem select_skip (u : Edge Q R) (c : Config Q R) (i : E) (d : Change)
    (l : File E) (ok : d = .down → 0 < l i) (off : ¬u.enabled c) :
    Executes (selectEdge u i d) (file c l) (file c l) := by
  unfold Edge.enabled at off
  simpa [off] using select_run u c i d l ok

def selectPass (m : Machine Q R E) (back : Bool) :=
  m.edges.items.flatMap (fun i => if back then selectEdge (m.instruction i).inverse i .up
    else selectEdge (m.instruction i) i .down)

theorem forward {m : Machine Q R E} {c i} (rev : Reversible m) (he : (m.instruction i).enabled c) :
    Executes (selectPass m false) (rest c) (marked c i) := by
  unfold selectPass
  apply pass m.edges _ i
  · have go := select_run (m.instruction i) c i .down (fun _ => 1) (by simp)
    unfold Edge.enabled at he
    rw [ite_eq_left he] at go
    exact go
  intro j ne
  have off : ¬(m.instruction j).enabled c := fun h => ne (rev.deterministic c j i h he)
  exact ⟨select_skip _ c j .down _ (by simp) off,
    select_skip _ c j .down _ (by simp [put,ne]) off⟩

theorem backward {m : Machine Q R E} {c i} (rev : Reversible m) (he : (m.instruction i).inverse.enabled c) :
    Executes (selectPass m true) (marked c i) (rest c) := by
  unfold selectPass
  apply pass m.edges _ i
  · let l := put (fun _ => 1) i 0
    have go := select_run (m.instruction i).inverse c i .up l (by simp)
    have reset : put l i (applyChange .up (l i)) = fun _ => 1 := by
      funext j; by_cases eq : j=i <;> simp [l,put,eq,applyChange]
    unfold Edge.enabled at he
    rw [ite_eq_left he,reset] at go
    exact go
  intro j ne
  have off : ¬(m.instruction j).inverse.enabled c := fun h => ne (rev.backward c j i h he)
  exact ⟨select_skip _ c j .up _ (by simp) off,select_skip _ c j .up _ (by simp) off⟩

def dataChange (r : R) : Op R → Change
  | .inc i => if r=i then .up else .stay
  | .dec i => if r=i then .down else .stay
  | _ => .stay

def action (u : Edge Q R) (i : E) : Gate (Reg Q R E) where
  test := .latch i
  changes
    | .data r => dataChange r u.op
    | .pc p => if u.src = u.dest then .stay else
        if p = u.src then .up else if p = u.dest then .down else .stay
    | _ => .stay

theorem act (u : Edge Q R) (i : E) (c : Config Q R) (enabled : u.enabled c) :
    Executes [action u i] (marked c i) (marked (u.target c) i) := by
  obtain ⟨here,ok⟩ := enabled
  apply Executes.single
  · intro j _ down
    cases j with
    | data r =>
      cases op : u.op <;> simp [op,action,dataChange] at down
      all_goals
        rename_i k
        by_cases eq : r=k <;> simp [eq] at down
      simp [op,Op.ready] at ok
      simp [marked,file,eq]; omega
    | pc p =>
      by_cases h : p=u.src
      · simp [action,h] at down; split at down <;> contradiction
      · simp [marked,file,flag,here,Ne.symm h]
    | latch | zero => simp [action] at down
  · funext j
    cases j with
    | data r =>
      cases op : u.op <;> simp [marked,file,Gate.update,action,put,dataChange,op,Edge.target,
        applyChange,Op.act]
      all_goals rename_i k; by_cases he : r=k <;> simp [he]
    | pc p =>
      simp [marked,file,Gate.update,action,put,flag,Edge.target,here]
      by_cases same : u.src = u.dest
      · subst_vars; by_cases e : u.dest=p <;> simp [same,e,applyChange]
      by_cases src : p=u.src
      · simp [src,same,Ne.symm same,applyChange]
      by_cases dst : p=u.dest
      · simp [dst,same,Ne.symm same,applyChange]
      · simp [same,src,dst,Ne.symm src,Ne.symm dst,applyChange]
    | latch | zero => simp [marked,file,Gate.update,action,put,applyChange]

def actions (m : Machine Q R E) := m.edges.items.flatMap (fun i => [action (m.instruction i) i])

theorem apply_actions {m : Machine Q R E} {c i} (he : (m.instruction i).enabled c) :
    Executes (actions m) (marked c i) (marked ((m.instruction i).target c) i) := by
  have idle (j) (ne : j ≠ i) (z : Config Q R) :
      Executes [action (m.instruction j) j] (marked z i) (marked z i) := by
    have off : marked z i (action (m.instruction j) j).test ≠ 0 := by
      simp [marked,action,file,put,ne]
    apply Executes.single
    · exact fun _ h => (off h).elim
    · funext a; simp [Gate.update,off]
  unfold actions
  exact pass _ _ i (act _ i _ he) (fun j ne => ⟨idle j ne _,idle j ne _⟩)

def clear (q : Q) : Gate (Reg Q R E) where
  test := .pc q
  changes
    | .pc p => if p = q then .stay else .down
    | .latch _ => .down
    | _ => .stay

def post (m : Machine Q R E) (c : Config Q R) : File (Reg Q R E) := (clear m.halt).update (rest c)

omit [DecidableEq R] [DecidableEq E] in
theorem clear_ok (m : Machine Q R E) (c : Config Q R) :
    (clear m.halt : Gate (Reg Q R E)).valid (rest c) := by
  intro i fire down
  simp [clear,rest,file,flag] at fire
  cases i with
  | pc p =>
    simp [clear] at down
    simp [rest,file,flag,fire,Ne.symm down]
  | latch => exact Nat.zero_lt_succ _
  | data | zero => simp [clear] at down

def program (m : Machine Q R E) :=
  selectPass m false ++ actions m ++ selectPass m true ++ [clear m.halt]

theorem transition {m : Machine Q R E} (rev : Reversible m) {c i}
    (he : (m.instruction i).enabled c) :
    Executes (program m) (rest c) (post m ((m.instruction i).target c)) :=
  (((forward rev he).append (apply_actions he)).append
    (backward rev (Edge.can_reverse he))).append (.single (clear_ok m _) rfl)

theorem post_live {m : Machine Q R E} {c} (ne : c.pc ≠ m.halt) :
    post m c = rest c := by
  have off : rest c (clear m.halt : Gate (Reg Q R E)).test ≠ 0 := by simp [clear,rest,file,flag,ne]
  funext i; simp [post,Gate.update,off]

theorem post_done (m : Machine Q R E) (x : File R) (j : Reg Q R E) :
    post m ⟨m.halt,x⟩ j = match j with | .data r => x r | _ => 0 := by
  cases j with
  | pc p => by_cases e : p=m.halt <;> simp [post,clear,rest,file,flag,Gate.update,applyChange,e,eq_comm]
  | data | latch | zero => simp [post,clear,rest,file,flag,Gate.update,applyChange]
end Tag9.Select
