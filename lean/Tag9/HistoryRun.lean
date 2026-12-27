module

public import Tag9.History

@[expose] public section

namespace Tag9.History
open Packing (store)
variable {Q R E : Type} [DecidableEq Q] [DecidableEq R] [DecidableEq E]
    (m : Machine Q R E)

def checkpoint (c : Config Q R) (h : Nat) : Config (PC m) (Slot R) :=
  ⟨.original c.pc,store c.data h 0⟩

def state (p : PC m) (x : File R) (h w : Nat) : Config (PC m) (Slot R) := ⟨p,store x h w⟩

theorem recorded (op : Op R) (x : File R) (h : Nat) :
    (originalOp op).act (store x h 0) = store (op.act x) h 0 := by
  cases op <;> simp [originalOp,Op.act]

theorem empty_history (e : E) (x : File R) (h w : Nat) :
    Steps (machine m) (state m (.drain e) x h w)
      (state m (.station (m.instruction e).dest (index m e).castSucc) x 0 (w+h)) := by
  induction h generalizing w with
  | zero => exact .one (.joinChain e) ⟨rfl,rfl⟩ rfl
  | succ h ih =>
    have a : Steps (machine m) (state m (.drain e) x (h+1) w) (state m (.credit e) x h w) :=
      .one (.debit e) ⟨rfl,by simp [instruction,state,Op.ready]⟩
        (by simp [instruction,state,Edge.target,Op.act])
    have b : Steps (machine m) (state m (.credit e) x h w) (state m (.drain e) x h (w+1)) :=
      .one (.deposit e) ⟨rfl,rfl⟩ (by simp [instruction,state,Edge.target,Op.act])
    rw [show w+(h+1)=w+1+h by omega]
    exact a.trans (b.trans (ih _))

theorem stations (q : Q) (x : File R) (w : Nat) (j : Fin (N m+1)) (h : Nat) :
    Steps (machine m) (state m (.station q j) x h w)
      (state m (.station q (Fin.last _)) x (h+(N m-j.val)) w) := by
  generalize eq : N m - j.val = d
  induction d generalizing j h with
  | zero =>
    have he : j = Fin.last _ := Fin.ext (by simp;omega)
    rw [he]; exact .refl _
  | succ d ih =>
    let i : Fin (N m) := ⟨j.val,by omega⟩
    have a : Steps (machine m) (state m (.station q j) x h w) (state m (.pass q i) x (h+1) w) :=
      .one (.add q i) ⟨rfl,rfl⟩ (by simp [instruction,state,Edge.target,Op.act])
    have b : Steps (machine m) (state m (.pass q i) x (h+1) w)
        (state m (.station q i.succ) x (h+1) w) :=
      .one (.forward q i) ⟨rfl,by simp [state,instruction,Op.ready]⟩ rfl
    rw [show h+(d+1)=h+1+d by omega]
    exact a.trans (b.trans (ih i.succ _ (by simp [i];omega)))

theorem restore (q : Q) (x : File R) (w h : Nat) (positive : h > 0) :
    Steps (machine m) (state m (.station q (Fin.last _)) x h w)
      (state m (.original q) x (h+w*N m) 0) := by
  induction w generalizing h with
  | zero =>
    rw [Nat.zero_mul,Nat.add_zero]
    exact .one (.finish q) ⟨rfl,rfl⟩ rfl
  | succ w ih =>
    have a : Steps (machine m) (state m (.station q (Fin.last _)) x h (w+1))
        (state m (.loop q) x h w) :=
      .one (.pull q) ⟨rfl,by simp [state,instruction,Op.ready]⟩
        (by simp [instruction,state,Edge.target,Op.act])
    have b : Steps (machine m) (state m (.loop q) x h w) (state m (.station q 0) x h w) :=
      .one (.returnLeft q) ⟨rfl,by simp [state,instruction,Op.ready,Nat.ne_of_gt positive]⟩ rfl
    rw [Nat.succ_mul,show h+(w*N m+N m)=h+N m+w*N m by omega]
    exact a.trans (b.trans ((stations m q x w 0 h).trans (ih _ (by simp; omega))))

def logNext (e : E) (h : Nat) := N m - (index m e).val + h*N m

-- The first edge is separate, so even an empty source prefix cannot
-- yield a spurious zero-step simulation of a source transition.
theorem segment {c : Config Q R} {e : E} (live : (m.instruction e).enabled c) (h : Nat) :
    let start := checkpoint m c h
    let edge := (machine m).instruction (.perform e)
    edge.enabled start ∧ Steps (machine m) (edge.target start)
      (checkpoint m ((m.instruction e).target c) (logNext m e h)) := by
  dsimp only
  refine ⟨⟨congrArg Place.original live.1,?_⟩,?_⟩
  · rw [machine_edge,instruction,enabled_op]
    exact live.2
  · let y := (m.instruction e).op.act c.data
    let q := (m.instruction e).dest
    let j := (index m e).castSucc
    have a := empty_history m e y h 0
    rw [Nat.zero_add] at a
    have b := stations m q y h j 0
    rw [Nat.zero_add] at b
    have hp : N m - j.val > 0 := Nat.sub_pos_of_lt (index m e).isLt
    simp only [machine_edge,instruction,Edge.target,checkpoint,recorded]
    exact .push (.beginDrain e) ⟨rfl,rfl⟩ (a.trans (b.trans (restore m q y h _ hp)))

theorem finite {c d : Config Q R} (path : Steps m c d) (h : Nat) :
    ∃ k, Steps (machine m) (checkpoint m c h) (checkpoint m d k) := by
  induction path generalizing h with
  | refl => exact ⟨_,.refl _⟩
  | push e enabled _ ih =>
    obtain ⟨a,b⟩ := segment m enabled h
    obtain ⟨k,more⟩ := ih (logNext m e h)
    exact ⟨k,.push _ a (b.trans more)⟩

theorem infinite (std : Standard m) {x : File R} (non : ¬Halts m x) :
    Forever (machine m) (store x 0 0) := by
  have aux (k : Nat) (c : Config Q R) (h : Nat) (path : Steps m ⟨m.entry,x⟩ c) :
      Active (machine m) k (checkpoint m c h) := by
    induction k generalizing c h with
    | zero => trivial
    | succ k ih =>
      have ne : c.pc ≠ m.halt := by
        intro he
        apply non
        exact ⟨c.data,by rw [← he];exact path⟩
      obtain ⟨e,he⟩ := std.total c ne
      obtain ⟨a,b⟩ := segment m he h
      exact ⟨_,a,(ih _ (logNext m e h) (path.trans (.one e he rfl))).pre b⟩
  exact fun k => aux k _ 0 (.refl _)
end Tag9.History
