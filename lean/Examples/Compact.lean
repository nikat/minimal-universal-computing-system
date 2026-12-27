module

public import Tag8.Terminal
public import Tag8.Execution

/-!
# Short physical examples

A frame describes the whole queue at a command-pair boundary. Four clocks
suffice for all seven examples. The trigger contains another copy of Q.
In particular, decrement must lower three exponents, including the trigger.

The finite checks below concern only the smallest exponents in each case.
They use the physical movement and terminal theorems of the general proof.
-/

namespace Tag8.Compact
open Tag9 (File)

@[expose] public section

inductive Op where
  | read | inc | dec | skip

/-- False indexes H and true indexes Q. The second bit selects a copy. -/
def four (a b c d : Nat) : File (Copy Bool)
  | (false,false) => a
  | (false,true) => b
  | (true,false) => c
  | (true,true) => d

@[ext] structure Frame where
  cut : Bool
  row : Nat
  K : Nat
  x : File (Copy Bool)

def Op.cells : Op → Nat
  | .read => 16
  | .inc => 32
  | .dec | .skip => 128

def Op.gap : Op → File (Copy Bool)
  | .read => four 3 5 7 13
  | .inc => four 11 13 17 27
  | .dec => four 64 96 102 114
  | .skip => four 64 96 108 116

def Op.start : Op → Frame
  | .read => ⟨true,0xb783,3,four 6 6 2 2⟩
  | .inc => ⟨true,0x93a2e681,3,four 6 6 2 2⟩
  | .dec => ⟨true,0xd26a99985f9c636cdf4fbcf32a094496,5,four 2 4 4 6⟩
  | .skip => ⟨true,0x8ebc48e42a6660221ed07b3c9e4d4734,9,four 2 4 6 4⟩

/-- Number of command pairs from the initial phase to the Q test. -/
def Op.pairs : Op → Nat
  | .read => 1
  | .inc => 11
  | .dec => 55
  | .skip => 29

/-- Lower bound on H in the branch where the clock has no zero hits. -/
def Op.base : Op → Nat
  | .read | .inc => 0
  | .dec | .skip => 1

def Op.output : Op → Nat → Nat
  | .inc,H => H+1
  | _,H => H

def diff (x : Nat) := x ^^^ (x >>> 1)

-- For our power-of-two lengths L, L differences return an L-bit row
-- to itself. Compute the ideal row two commands past the test. The
-- finite checks below verify the actual rows, including all zero hits.
def rewind : Nat → Nat → Nat
  | 0,x => x
  | k+1,x => rewind k (diff x)

def Op.lastRow (op : Op) := rewind (op.cells-2*(op.pairs+1)) op.start.row

def Op.test (op : Op) : Frame :=
  let h := 7+8*op.output 0
  ⟨true,diff (diff op.lastRow),2,four h h 1 1⟩

/-- Every variable block reads just one counter. No gate is evaluated here. -/
def template (op : Op) (f : Frame) : Template Bool :=
  let clocks i j := Piece.literal (band f.row.testBit i j)
  let data i := Piece.counter i.1 (f.x i)
  let a := op.gap (false,false)
  let b := op.gap (false,true)
  let c := op.gap (true,false)
  let d := op.gap (true,true)
  ⟨f.cut,[.counter true f.K,clocks 0 a,data (false,false),clocks a b,data (false,true),
    clocks b c,data (true,false),clocks c d,data (true,true),clocks d op.cells]⟩

def word (op : Op) (Q H : Nat) :=
  (template op op.start).render (fun i => if i then Q else H)

/-- Starting here with Q positive must cross the period boundary first. -/
def checkpoint (op : Op) (Q H : Nat) :=
  (template op op.test).render (fun i => if i then Q else H)

end

private def bank : Bank Bool :=
  ⟨false,true,[],by decide,by intro i;cases i <;> decide⟩

private def device (op : Op) : Device (Copy Bool) where
  L := op.cells
  gap := op.gap
  keys := bank.keys
  full := bank.complete
  ordered := by cases op <;> constructor <;> decide

private def line (x : Nat) : Line := x.testBit

private theorem adj (z i : Nat) : (line z i ^^ line z (i+1)) = line (diff z) i := by
  simp [line,diff,Nat.testBit_xor,Nat.testBit_shiftRight,Nat.add_comm]

/-- Invert adjacent XOR on up to 128 bits. Each result is checked by diff. -/
private def advance (x : Nat) :=
  let y := diff x
  let y := y ^^^ (y >>> 2)
  let y := y ^^^ (y >>> 4)
  let y := y ^^^ (y >>> 8)
  let y := y ^^^ (y >>> 16)
  let y := y ^^^ (y >>> 32)
  y ^^^ (y >>> 64)

private theorem lift {hit n q p s} (h : Valid hit n q p s) (k : Nat)
    (zero : hit = true → k = 0) :
    Valid hit (n+k) q p s ∧ next (n+k) q p s = next n q p s+k := by
  cases hit with
  | false => exact h.add k
  | true => rw [zero rfl];exact ⟨h,rfl⟩

namespace Frame

variable (f : Frame) (op : Op)

private def m := advance f.row
private def p := f.cut ^^ line f.row 0
private def s := f.p ^^ line f.m 0
private def q (i) := f.p ^^ line f.row (op.gap i)
-- Only H can hit zero. Testing both copies in `ok` rejects a simultaneous hit.
private def zero (i) := low (f.x i) (f.q op i) f.p == 0
private def probe : Copy Bool := (false, !(f.zero op (false,false)))
private def hit := f.zero op (f.probe op)

-- A hit flips the suffix of the second command starting at the hitting gap.
private def changed :=
  f.m ^^^ (if f.hit op then (2^op.cells-1) ^^^ (2^op.gap (f.probe op)-1) else 0)

private theorem change (i) (hi : i < op.cells) :
    line (f.changed op) i = (line f.m i ^^ toggle (op.gap (f.probe op)) (f.hit op) i) := by
  cases e : f.hit op <;> simp [line,changed,toggle,e,hi,Nat.testBit_two_pow_sub_one]
  by_cases hj : op.gap (f.probe op) ≤ i
  · simp [hj,Nat.not_lt.mpr hj]
  · simp [hj,Nat.lt_of_not_ge hj]

private def n := advance (f.changed op)
private def tick : Frame :=
  ⟨f.s ^^ f.hit op,f.n op,next f.K f.cut f.p f.s,
    fun i => next (f.x i) (f.q op i) f.p f.s⟩

private def ok (fixed : Bool) :=
  diff f.m == f.row && diff (f.n op) == f.changed op &&
  !line f.row op.cells && !line f.m op.cells && (!f.hit op || fixed) &&
  decide (2 < f.K) && valid false f.K f.cut f.p f.s &&
  bank.keys.all fun i => valid (decide (i=f.probe op) && f.hit op) (f.x i) (f.q op i) f.p f.s

private def add (Q H : Nat) : Frame :=
  ⟨f.cut,f.row,f.K+8*Q,fun i => f.x i + 8*(if i.1 then Q else H)⟩

private def physical :=
  Tag8.cut f.cut ((device op).queue (line f.row) f.K f.x)

private theorem render (Q H) :
    (template op f).render (fun i => if i then Q else H) = (f.add Q H).physical op := by
  simp only [template,Template.render,List.flatMap_cons,List.flatMap_nil,device,
    physical,Device.queue,bank,Bank.keys,Bank.order,Bank.others,twins,List.nil_append,
    List.cons_append,body,input,Tag8.cut,add,↓reduceIte,Bool.false_eq_true,List.append_nil,
    block,line]

private theorem more (q h Q H) :
    (f.add q h).add Q H = f.add (q+Q) (h+H) := by
  apply Frame.ext <;> try rfl
  · simp [add,Nat.mul_add,Nat.add_assoc]
  · funext i;cases b : i.1 <;> simp [add,b,Nat.mul_add,Nat.add_assoc]

private theorem go {fixed : Bool} (h : f.ok op fixed = true) (Q H : Nat)
    (bound : fixed = true → H = 0) :
    Goes ((f.add Q H).physical op) (((f.tick op).add Q H).physical op) := by
  simp only [ok,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',decide_eq_true_eq,
    List.all_eq_true,Bool.and_assoc] at h
  obtain ⟨a,b,lastA,lastB,allow,big,front,rest⟩ := h
  have track (i) := lift (valid_sound (rest i (bank.complete i))) (8*(if i.1 then Q else H))
    (by
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      rintro ⟨rfl,hit⟩
      simp [hit] at allow
      simp [probe,bound allow])
  have rule : Rules op.cells (line f.row) (line f.m) (line (f.n op)) f.p f.s
      (op.gap (f.probe op)) (f.hit op) := by
    refine ⟨fun i _ => by rw [adj,a],fun i hi => by rw [adj,b,f.change op i hi],?_⟩
    exact fun hit => (track (f.probe op)).1.safe (by simp [hit])
  have link : (f.s ^^ line f.m 0) = f.p := by simp [s]
  have head : (f.p ^^ line f.row 0) = f.cut := by simp [p]
  have fr := (valid_sound front).add (8*Q)
  refine ⟨(device op).quiet _ (show 2 < f.K+8*Q by omega) _ _,?_⟩
  simp only [physical,add,tick]
  rw [← head]
  exact (device op).move (s:=f.s) (K':=next f.K (f.p ^^ line f.row 0) f.p f.s+8*Q)
    (f.probe op) rule lastA lastB link (by rw [head];exact fr.1)
    (by rw [head];exact fr.2.symm) (fun i => (track i).1) (fun i => (track i).2.symm)

private def same (g : Frame) :=
  f.cut == g.cut && f.row == g.row && f.K == g.K && bank.keys.all (fun i => f.x i == g.x i)

private theorem equal {g} (h : f.same g = true) : f = g := by
  simp only [same,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,Bool.and_assoc] at h
  exact Frame.ext h.1 h.2.1 h.2.2.1 (funext fun i => h.2.2.2 i (bank.complete i))

private def check (op : Op) (fixed : Bool) (g : Frame) : Nat → Frame → Bool
  | 0,x => x.same g
  | k+1,x => x.ok op fixed && check op fixed g k (x.tick op)

/-- Lift a finite check to arbitrary Q. H may be lifted in the absence of hits. -/
private theorem along (k : Nat) {fixed : Bool} {g : Frame}
    (h : check op fixed g (k+1) f = true) (Q H : Nat) (bound : fixed = true → H = 0) :
    Goes ((f.add Q H).physical op) ((g.add Q H).physical op) := by
  induction k generalizing f with
  | zero =>
    rw [check,Bool.and_eq_true,check] at h
    rw [← (f.tick op).equal h.2]
    exact f.go op h.1 Q H bound
  | succ k ih =>
    rw [check,Bool.and_eq_true] at h
    exact (f.go op h.1 Q H bound).trans (ih (f.tick op) h.2)

end Frame

/-- No zero hits on this branch. The increment clock raises both copies of
H before the test. Its continuation restores them if Q is positive. -/
private theorem approach (op : Op) (Q H : Nat) :
    Goes (word op Q (op.base+H)) (checkpoint op Q (op.base+H)) := by
  have path := (op.start.add 0 op.base).along op (op.pairs-1)
    (fixed:=false) (g:=op.test.add 0 op.base) (by cases op <;> decide +kernel) Q H (by simp)
  rw [Frame.more,Frame.more,Nat.zero_add] at path
  rw [word,checkpoint,Frame.render,Frame.render]
  exact path

/-- The two H probes lower the trigger and both Q exponents by eight. -/
private theorem down (Q : Nat) :
    Goes (word .dec (Q+1) 0) (checkpoint .dec Q 0) := by
  have path := (Op.dec.start.add 1 0).along .dec (Op.dec.pairs-1)
    (fixed:=true) (g:=Op.dec.test) (by decide +kernel) Q 0 (by simp)
  rw [Frame.more,Nat.add_comm 1] at path
  rw [word,checkpoint,Frame.render,Frame.render]
  exact path

/-- With H zero, skip really increments Q. -/
private theorem up (Q : Nat) :
    Goes (word .skip Q 0) (checkpoint .skip (Q+1) 0) := by
  have path := Op.skip.start.along .skip (Op.skip.pairs-1)
    (fixed:=true) (g:=Op.skip.test.add 1 0) (by decide +kernel) Q 0 (by simp)
  rw [Frame.more,Nat.add_comm 1] at path
  rw [word,checkpoint,Frame.render,Frame.render]
  exact path

private theorem resume (op : Op) (Q H : Nat) :
    Goes (checkpoint op (Q+1) H) (word op (Q+1) H) := by
  have path := (op.test.add 1 0).along op (op.cells-op.pairs-1)
    (fixed:=false) (g:=op.start.add 1 0) (by cases op <;> decide +kernel) Q H (by simp)
  rw [Frame.more,Frame.more,Nat.add_comm 1,Nat.zero_add] at path
  rw [word,checkpoint,Frame.render,Frame.render]
  exact path

private theorem finish (op : Op) (H : Nat) :
    Reports (checkpoint op 0 H) (answer (op.output H)) := by
  have out : (op.test.add 0 H).x = bank.target (op.output H) := by
    funext i
    rcases i with ⟨_|_,_|_⟩ <;> cases op <;>
      simp [Frame.add,Op.test,four,Bank.target,bank,Op.output] <;> omega
  rw [checkpoint,Frame.render,Frame.physical,out]
  let n := op.lastRow
  apply terminal (device op) bank rfl _ (line (diff (diff n)))
    (line (diff n)) (line n) (adj _) (adj _)
  all_goals cases op <;> first | decide +kernel | (rintro ⟨_|_,_|_⟩ <;> decide +kernel)

/-- A positive, silent path to each successive word implies divergence. -/
private theorem forever (w : Nat → Eight.Word) (step : ∀ i, Goes (w i) (w (i+1))) (i : Nat) :
    Diverges (w i) := by
  have safe (n j : Nat) : SafeFor n (w j) := by
    induction n generalizing j with
    | zero => intro k hk; obtain rfl := Nat.eq_zero_of_le_zero hk;exact ⟨_,rfl,(step j).1⟩
    | succ _ ih => exact (step j).2.extend (step j).1 (ih (j+1))
  exact fun n => safe n i n (Nat.le_refl _)

/-- For read and inc, H may be zero. For the two H tests, this is the
positive H branch. -/
public theorem returns (op : Op) (H : Nat) :
    FirstReport (word op 0 (op.base+H)) (answer (op.output (op.base+H))) :=
  ((finish op _).pre (approach op 0 H).walk).real.first

/-- At positive Q the same branch makes a full silent lap. -/
public theorem diverges (op : Op) (Q H : Nat) :
    Diverges (word op (Q+1) (op.base+H)) :=
  forever (fun _ => word op (Q+1) (op.base+H))
    (fun _ => (approach op _ H).trans (resume op Q _)) 0

private theorem countdown (Q : Nat) : Reports (word .dec (Q+1) 0) 1 := by
  induction Q with
  | zero => exact (finish .dec 0).pre (down 0).walk
  | succ Q ih => exact ih.pre ((down (Q+1)).trans (resume .dec Q 0)).walk

/-- A zero H and a positive Q cause one decrement per lap until Q is zero. -/
public theorem dec (Q : Nat) : FirstReport (word .dec (Q+1) 0) 1 :=
  (countdown Q).real.first

public theorem late (Q : Nat) : FirstReport (checkpoint .dec (Q+1) 0) 1 :=
  ((countdown Q).pre (resume .dec Q 0).walk).real.first

/-- If H is zero, Q grows forever, without a report. -/
public theorem grows (Q : Nat) : Diverges (word .skip Q 0) :=
  forever (fun q => word .skip q 0) (fun q => (up q).trans (resume .skip q 0)) Q

end Tag8.Compact
