module

public import Tag9.Paths

@[expose] public section

namespace Tag9.Packing

variable {Q R E : Type} [DecidableEq Q] [DecidableEq E]
    (m : Machine Q (Slot R) E) (r : R)

def store (x : File R) (h w : Nat) : File (Slot R)
  | .orig i => x i
  | .hist => h
  | .work => w

@[simp] theorem getH (x : File R) (h w : Nat) : store x h w .hist = h := rfl
@[simp] theorem getW (x : File R) (h w : Nat) : store x h w .work = w := rfl
@[simp] theorem getB (x : File R) (h w : Nat) (i : R) : store x h w (.orig i) = x i := rfl

variable [DecidableEq R]

@[simp] theorem putH (x : File R) (h w k : Nat) :
    put (store x h w) .hist k = store x k w := by
  funext i; cases i <;> simp [put]

@[simp] theorem putW (x : File R) (h w k : Nat) :
    put (store x h w) .work k = store x h k := by
  funext i; cases i <;> simp [put]

@[simp] theorem putB (x : File R) (h w k : Nat) (i : R) :
    put (store x h w) (.orig i) k = store (put x i k) h w := by
  funext j; cases j <;> simp [put]

def atState (s : State) (x : File R) (h w : Nat) : Config (Q ⊕ State) (Slot R) :=
  ⟨.inr s,store x h w⟩

theorem transfer (first : Bool) (x : File R) (h w : Nat) :
    Steps (extend m r) (atState (.drain first) x h w) (atState (.chain first) x 0 (w+h)) := by
  induction h generalizing w with
  | zero => exact .one (.inr (.exitH first)) ⟨rfl,rfl⟩ rfl
  | succ h ih =>
    have a : Steps (extend m r) (atState (.drain first) x (h+1) w) (atState (.inc first) x h w) :=
      .one (.inr (.decH first)) ⟨rfl,by simp [extend,edge,stage,Op.ready,atState]⟩
        (by simp [extend,edge,stage,Edge.target,Op.act,atState])
    have b : Steps (extend m r) (atState (.inc first) x h w) (atState (.ret first) x h (w+1)) :=
      .one (.inr (.incW first)) ⟨rfl,rfl⟩ (by simp [extend,edge,stage,Edge.target,Op.act,atState])
    have c : Steps (extend m r) (atState (.ret first) x h (w+1)) (atState (.drain first) x h (w+1)) :=
      .one (.inr (.retW first)) ⟨rfl,by simp [extend,edge,stage,Op.ready,atState]⟩ rfl
    rw [show w+(h+1)=w+1+h by omega]
    exact a.trans (b.trans (c.trans (ih _)))

theorem add_one (x : File R) (h w : Nat) :
    Steps (extend m r) (atState (.chain true) x h w) (atState .top x (h+1) w) := by
  have a : Steps (extend m r) (atState (.chain true) x h w) (atState (.mid true) x (h+1) w) :=
    .one (.inr (.add true)) ⟨rfl,rfl⟩ (by simp [extend,edge,stage,Edge.target,Op.act,atState])
  exact a.trans (.one (.inr .last) ⟨rfl,by simp [extend,edge,stage,Op.ready,atState]⟩ rfl)

theorem add_two (x : File R) (h w : Nat) :
    Steps (extend m r) (atState (.chain false) x h w) (atState .top x (h+2) w) := by
  have a : Steps (extend m r) (atState (.chain false) x h w) (atState (.mid false) x (h+1) w) :=
    .one (.inr (.add false)) ⟨rfl,rfl⟩ (by simp [extend,edge,stage,Edge.target,Op.act,atState])
  have b : Steps (extend m r) (atState (.mid false) x (h+1) w) (atState (.chain true) x (h+1) w) :=
    .one (.inr .next) ⟨rfl,by simp [extend,edge,stage,Op.ready,atState]⟩ rfl
  exact a.trans (b.trans (add_one m r _ _ _))

theorem multiply (x : File R) (h w : Nat) (pos : 0 < h) :
    Steps (extend m r) (atState .top x h w) (atState .test x (2*w+h) 0) := by
  induction w generalizing h with
  | zero =>
    rw [Nat.mul_zero,Nat.zero_add]
    exact .one (.inr .exitW) ⟨rfl,rfl⟩ rfl
  | succ w ih =>
    have a : Steps (extend m r) (atState .top x h (w+1)) (atState .back x h w) :=
      .one (.inr .decW) ⟨rfl,by simp [extend,edge,stage,Op.ready,atState]⟩
        (by simp [extend,edge,stage,Edge.target,Op.act,atState])
    have b : Steps (extend m r) (atState .back x h w) (atState (.chain false) x h w) :=
      .one (.inr .back) ⟨rfl,by simp [extend,edge,stage,Op.ready,atState,Nat.ne_of_gt pos]⟩ rfl
    rw [show 2*(w+1)+h=2*w+(h+2) by omega]
    exact a.trans (b.trans ((add_two m r _ _ _).trans (ih _ (by omega))))

theorem initial (x : File R) (h : Nat) :
    Steps (extend m r) ⟨.inl m.halt,store x h 0⟩ (atState .test x (2*h+1) 0) := by
  have a := transfer m r true x h 0
  rw [Nat.zero_add] at a
  exact .push (.inr .start) ⟨rfl,rfl⟩ (a.trans ((add_one m r _ _ _).trans (multiply m r _ _ _ (by decide))))

theorem repeat_step (x : File R) (h : Nat) :
    Steps (extend m r) (atState .again x h 0) (atState .test x (2*h+2) 0) := by
  have a := transfer m r false x h 0
  rw [Nat.zero_add] at a
  exact .push (.inr .repeatB) ⟨rfl,rfl⟩ (a.trans ((add_two m r _ _ _).trans (multiply m r _ _ _ (by decide))))

theorem absorb (n : Nat) (x : File R) (h : Nat) (hn : x r = n) :
    ∃ k, Steps (extend m r) (atState .test x h 0) (atState .done (put x r 0) k 0) ∧
      k+2 = 2^n*(h+2) := by
  induction n generalizing x h with
  | zero =>
    have eq : put x r 0 = x := by
      funext i; by_cases e : i=r <;> simp [put,e,hn]
    rw [eq]
    exact ⟨h,.one (.inr .exitB) ⟨rfl,by simp [extend,edge,stage,Op.ready,atState,hn]⟩ rfl,
      by simp⟩
  | succ n ih =>
    let y := put x r n
    have a : Steps (extend m r) (atState .test x h 0) (atState .again y h 0) :=
      .one (.inr .decB) ⟨rfl,by simp [extend,edge,stage,Op.ready,atState,hn]⟩
        (by simp [extend,edge,stage,Edge.target,Op.act,atState,y,hn])
    obtain ⟨k,b,hk⟩ := ih y (2*h+2) (by simp [y,put])
    have eq : put y r 0 = put x r 0 := by
      funext i; by_cases e : i = r <;> simp [y,put,e]
    rw [eq] at b
    refine ⟨k,a.trans ((repeat_step m r y h).trans b),?_⟩
    rw [hk,Nat.pow_succ,Nat.mul_assoc,show 2*h+2+2=2*(h+2) by omega]

theorem packed {input : File (Slot R)} {x : File R} {h : Nat}
    (run : Steps m ⟨m.entry,input⟩ ⟨m.halt,store x h 0⟩) :
    ∃ k, Steps (extend m r) ⟨(extend m r).entry,input⟩ ⟨(extend m r).halt,store (put x r 0) k 0⟩ ∧
      k+2 = 2^(x r)*(2*h+3) := by
  obtain ⟨k,steps,hk⟩ := absorb m r _ x (2*h+1) rfl
  exact ⟨k,(lift_steps r run).trans ((initial m r x h).trans steps),hk⟩

end Tag9.Packing
