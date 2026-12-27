module

public import Tag9.Final
public import Tag9.Gate

@[expose] public section

namespace Tag9
open Nine (bit)

-- Four initial pairs, the two central pairs, then the reverse complement.
def lead (flag aux : Bool) := [flag,true,flag || aux,true]
def lastRow (xs : List Bool) (swap : Bool) :=
  complement xs ++ [(true,swap),(false,!swap)] ++ complement (xs.reverse.map (!·))
def lastControl := lastRow [false,true,false,false] true

theorem continues (flag aux swap : Bool) (n : Nat)
    (hn : 6 ≤ n) (hq : flag = true → 10 ≤ n) (hz : aux = true → 7 ≤ n) :
    Track flag false (List.replicate 10 false) lastControl
      (lastRow (lead flag aux) swap) n n := by
  cases flag <;> cases aux <;>
    simp [Track,Valid,advance,shift,low,lastControl,lastRow,complement,
      List.replicate_succ,lead] at hq hz ⊢ <;> omega

variable {α : Type} [DecidableEq α]

namespace Bank
variable (U : Bank α)

omit [DecidableEq α] in
theorem distinct : U.flag ≠ U.out ∧ U.flag ∉ U.rest ∧ U.out ∉ U.rest ∧ U.rest.Nodup := by
  have h := U.keys.unique
  rw [U.order] at h
  simpa [and_assoc] using h

theorem isRest (i : α) : U.long i = true ↔ i ∈ U.rest := by
  have h := U.keys.complete i
  rw [U.order] at h
  simp only [long,decide_eq_true_eq,List.mem_cons] at *
  constructor
  · rintro ⟨a,b⟩
    exact (h.resolve_left a).resolve_left b
  · intro hi
    exact ⟨fun he => U.distinct.2.1 (he ▸ hi), fun he => U.distinct.2.2.1 (he ▸ hi)⟩

def swap (i : α) := if i = U.flag then true else
  if i = U.out then false else decide (pos i U.rest % 2 = 0)

def window : Rows α
  | none => lastControl
  | some i => lastRow (lead (decide (i=U.flag)) (U.long i)) (U.swap i)

theorem window_length (o : Option α) : (U.window o).length = 10 := by
  cases o <;> rfl

def prepare : Gate α :=
  ⟨U.flag,fun i => if U.long i then .down else .stay⟩

def target (x : File α) : File α := fun i =>
  if i=U.flag then 2 else if i=U.out then 6+4*x U.out else 1

theorem ready (x : File α) : Ready U (U.target x) (x U.out) := by
  refine ⟨by simp [target],by simp [target,Ne.symm U.distinct.1],?_⟩
  intro i hi
  have h := (U.isRest i).mpr hi
  simp [long] at h
  simp [target,h]

theorem stop_track (x : File α) (hq : x U.flag = 0) (hz : ∀ i ∈ U.rest, x i = 0) (i : α) :
    Track (decide (i=U.flag)) false (List.replicate 4 false)
      (lastControl.take 4) ((U.window (some i)).take 4)
      (U.result U.prepare x i) (U.target x i) := by
  by_cases a : i=U.flag
  · subst i
    simp [window,lead,lastControl,lastRow,complement,prepare,result,normal,long,bit,hq,
      target,Track,Valid,low,shift,advance,List.replicate_succ]
  by_cases b : i=U.out
  · subst i
    simp [window,lead,lastControl,lastRow,complement,prepare,result,normal,long,bit,hq,a,
      change,target,Track,Valid,low,shift,advance,List.replicate_succ] <;> omega
  have zi := hz i ((U.isRest i).mp (by simp [long,a,b]))
  simp [window,lead,lastControl,lastRow,complement,prepare,result,normal,long,bit,hq,a,b,zi,
    change,target,Track,Valid,low,shift,advance,List.replicate_succ]
end Bank

namespace Board
variable {t : Nat} {B : Board α} {x : File α}

theorem prepare_run (h : B.Matches t (B.sizeOf B.prepare) (B.gate B.prepare)) :
    B.Runs t (t+B.sizeOf B.prepare) (B.normal x) (B.result B.prepare x) := by
  apply gate_run h
  intro i _ _ down
  simp [Bank.prepare] at down
  simp [Bank.normal,down,bit] <;> omega

theorem window_run (h : B.Matches t 10 B.window) (live : x B.flag ≠ 0) :
    B.Runs t (t+10) (B.result B.prepare x) (B.normal x) := by
  have eq : B.result B.prepare x = B.normal x := by
    funext i; simp [Bank.result,Bank.prepare,live,change]
  rw [eq]
  apply B.run_track t 10 B.flag (List.replicate 10 false) _ _ (by decide)
  intro i
  rw [h,h]
  apply continues
  · unfold Bank.normal; omega
  · intro hi
    have he := of_decide_eq_true hi
    subst i; unfold Bank.normal; omega
  · intro hi; simp [Bank.normal,hi,bit] <;> omega

theorem window_approach (h : B.Matches t 10 B.window) (hq : x B.flag = 0)
    (hz : ∀ i ∈ B.rest, x i = 0) :
    B.Runs t (t+4) (B.result B.prepare x) (B.target x) := by
  apply B.run_track t 4 B.flag (List.replicate 4 false) _ _ (by decide)
  have first (o) : samples (B.signal o) t 4 = (B.window o).take 4 := by
    rw [← h]; rfl
  intro i
  rw [first,first]
  exact B.stop_track x hq hz i

theorem final_signals (h : B.Matches t 10 B.window) :
    B.g (time (t+4)) = true ∧ Final B (time (t+4)) := by
  let z := time (t+4)
  have ct : B.signal none (t+4) = (true,true) :=
    Option.some.inj (congrArg (fun l => l[4]?) (h none))
  have ct' : B.signal none (t+5) = (false,false) :=
    Option.some.inj (congrArg (fun l => l[5]?) (h none))
  have row (j) : B.signal (some j) (t+4) = (true,B.swap j) :=
    Option.some.inj (congrArg (fun l => l[4]?) (h (some j)))
  have row' : B.signal (some B.flag) (t+5) = (false,false) := by
    have a : B.signal (some B.flag) (t+5) = (false,!B.swap B.flag) :=
      Option.some.inj (congrArg (fun l => l[5]?) (h (some B.flag)))
    simpa [Bank.swap] using a
  have ht : time (t+5) = z+1+1 := by unfold z time; omega
  simp only [signal,Prod.mk.injEq,ht] at ct ct' row row'
  have hf : B.g z = true := ct.1
  have hb : B.g (z+1) = true := ct.2
  refine ⟨hf,fun i => ?_,?_,?_,?_,?_⟩
  · simpa [ct.1] using (row i).1
  · apply alternating B.distinct.2.2.2 B.even
    intro j hj
    have hz := (B.isRest j).mpr hj
    simp [Bank.long] at hz
    rw [← hb]
    simpa [Bank.swap,hz] using (row j).2
  · change lane B.g (z+1) true 0 = true
    have v := lane_zero B.g (z+1) false
    simpa [hb,hf] using v
  · have v := lane_zero B.g (z+1+1) true
    simpa [ct'.1,hb] using v
  · have v := lane_zero B.g (z+1+1+1) false
    rw [ct'.2] at row'
    exact (show lane B.g (z+1+1+1) false 0 = false by simpa [ct'.1,ct'.2] using v).trans row'.2.symm

theorem window_report {r m : Nat} {w : Nine.Word}
    (h : B.Matches t 10 B.window) (hq : x B.flag = 0)
    (hz : ∀ i ∈ B.rest, x i = 0) (packed : x B.out+2 = 2^r * (2*m+1))
    (hw : B.Here t false (B.result B.prepare x) w) : Reports w r := by
  obtain ⟨v,⟨u,hu,rfl⟩,go⟩ := window_approach h hq hz w hw
  obtain ⟨ha,fin⟩ := final_signals h
  have rep := fin.reports hu (B.ready x) packed
  have eq := lane_zero B.g (time (t+4)) false
  rw [ha,Bool.xor_false] at eq
  rw [eq] at rep
  exact rep.pre go.walk
end Board
end Tag9
