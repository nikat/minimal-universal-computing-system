module

public import Tag9.Control
public import Tag9.Paths

@[expose] public section

namespace Tag9.While.Controller
variable (p : Controller)

def read (x : Store) : File p.Reg := fun i => x i.val

def config (k : Stack) (x : Store) : Config p.State p.Reg := ⟨p.locate k,p.read x⟩

theorem set_read (x : Store) (r : p.Reg) (v : Nat) :
    put (p.read x) r v = p.read (put x r.val v) := by
  funext i
  simp [put,read,Fin.ext_iff]

theorem action (x : Store) (k : Stack) (c : Cmd) (r : p.Reg)
    (eq : r.val = index (c::k)) :
    let b := branch (p.read x r) (c::k)
    jump b (c::k) = (next k x c).1 ∧
      (opcode r b (c::k)).act (p.read x) = p.read (next k x c).2 := by
  cases c with
  | inc i =>
    change r.val = i at eq
    subst i
    exact ⟨rfl,p.set_read x r _⟩
  | seq => exact ⟨rfl,rfl⟩
  | dec i =>
    change r.val = i at eq
    subst i
    refine ⟨rfl,?_⟩
    by_cases h : x r.val = 0
    · have e : down x r.val = x := by
        funext j
        by_cases he : j = r.val
        · subst j; simp [down,put,h]
        · simp [down,put,he]
      simp [next,e,branch,read,h,opcode,Op.act]
    · simp only [branch,read,bne_iff_ne.mpr h,opcode,ite_true,next,down,Op.act]
      exact p.set_read x r _
  | loop i b =>
    change r.val = i at eq
    subst i
    by_cases h : x r.val = 0 <;> simp [branch,read,h,jump,next,opcode,Op.act]

theorem transition {c k} (x : Store) (h : good p.locations (c::k)) :
    ∃ i, (p.machine.instruction i).enabled (p.config (c::k) x) ∧
      (p.machine.instruction i).target (p.config (c::k) x) =
        p.config (next k x c).1 (next k x c).2 := by
  let q := p.locate (c::k)
  have eq : q.val = c::k := p.located h
  let b := branch (p.read x (p.addr q)) q.val
  have sel := (choose (p.read x) (p.addr q) b q.val).mpr ⟨by simp [eq],rfl⟩
  refine ⟨⟨(q,b),(p.valid_label q b).mpr sel.1⟩,⟨rfl,sel.2⟩,?_⟩
  change Config.mk (p.locate (jump b q.val)) ((opcode (p.addr q) b q.val).act (p.read x)) = _
  have ha := p.action x k c (p.addr q) (congrArg index eq)
  unfold b
  rw [eq,ha.1,ha.2]
  rfl

theorem step {c k} (x : Store) (h : good p.locations (c::k)) :
    Steps p.machine (p.config (c::k) x) (p.config (next k x c).1 (next k x c).2) := by
  obtain ⟨i,hi,he⟩ := p.transition x h
  exact Steps.one i hi he

theorem forward {c x y} (run : Exec c x y) {k} (h : good p.locations (c::k)) :
    Steps p.machine (p.config (c::k) x) (p.config k y) := by
  induction run generalizing k with
  | inc | dec => exact p.step _ h
  | seq _ _ a b =>
    have g := seq_good h
    exact (p.step _ h).trans ((a g).trans (b g.2))
  | @exit _ _ x he =>
    have step := p.step x h
    simpa [next,he] using step
  | @more _ _ x _ _ he _ _ a b =>
    have step := p.step x h
    simp [next,he] at step
    exact step.trans ((a (loop_good h)).trans (b h))

theorem backward {u v} (path : Steps p.machine u v) (endpc : v.pc = p.halt)
    {k x} (h : good p.locations k) (eq : u = p.config k x) :
    ∃ y, finish k x y ∧ p.read y = v.data := by
  induction path generalizing k x with
  | refl =>
    subst_vars
    change p.locate k = p.halt at endpc
    have hk : k = [] := (p.located h).symm.trans (congrArg Subtype.val endpc)
    subst k
    exact ⟨x,rfl,rfl⟩
  | push i hi _ ih =>
    subst_vars
    cases k with
    | nil =>
      exact (p.standard.terminal i (hi.1.symm.trans (Subtype.ext (p.located h)))).elim
    | cons c k =>
      obtain ⟨j,hj,he⟩ := p.transition x h
      have same := p.standard.deterministic _ i j hi hj
      subst j
      obtain ⟨y,fin,read⟩ := ih endpc (next_good h x) he
      exact ⟨y,undo fin,read⟩

theorem start : good p.locations [p.source] :=
  ⟨fun _ hu => List.mem_cons_of_mem _ hu,trivial⟩

theorem correct (x : Store) (v : Nat) :
    Outputs p.machine (p.read x) p.output v ↔
      ∃ y, Exec p.source x y ∧ y p.result = v := by
  constructor
  · rintro ⟨z,run,val⟩
    obtain ⟨y,⟨u,e,fin⟩,rfl⟩ := p.backward run rfl p.start (x:=x) rfl
    change u = y at fin
    subst u
    exact ⟨y,e,val⟩
  · rintro ⟨y,e,val⟩
    have path := p.forward e p.start
    have he : p.locate [] = p.halt := Subtype.ext (p.located (k:=[]) trivial)
    unfold config at path
    rw [he] at path
    exact ⟨p.read y,path,val⟩

end Tag9.While.Controller
