module

public import Tag8.Window

@[expose] public section

namespace Tag8.Bank
open Tag9 (File Gate applyChange)

variable {α : Type} [DecidableEq α] (U : Bank α)

def fired (g : Gate α) (x : File α) := decide (x g.test = 0)

def adjust (g : Gate α) (fire : Bool) (f : File (Copy α)) : File (Copy α) :=
  fun i => if i.1 = g.test then f i else change fire (g.changes i.1) (f i)

def half (g : Gate α) (x : File α) := adjust g (fired g x) (U.normal x)
def result (g : Gate α) (x : File α) := adjust g (fired g x) (U.half g x)

/-- A firing decrease needs eight units of spare height. This also permits
the final deliberate change of auxiliary bases from 14 to 6. -/
def Allowed (g : Gate α) (x : File α) :=
  ∀ i, i.1 ≠ g.test → x g.test=0 → g.changes i.1 = .down → 14 ≤ U.normal x i

theorem valid (g : Gate α) (x : File α) (h : g.valid x) : U.Allowed g x := by
  intro i _ e down
  have := h i.1 e down
  unfold normal base;split <;> omega

theorem prep_allowed (x : File α) : U.Allowed U.prepare x := by
  intro i _ _ down
  unfold normal
  simp only [prepare] at down
  cases h : U.long i.1 <;> simp_all [base]

theorem result_eq (g : Gate α) (x : File α) (h : g.valid x) :
    U.result g x = U.normal (g.update x) := by
  funext i
  by_cases test : i.1=g.test
  · simp [result,adjust,half,normal,Tag9.Gate.update,test]
  by_cases fire : x g.test = 0
  · have ok := h i.1 fire
    cases c : g.changes i.1 <;>
      simp [result,adjust,half,normal,Tag9.Gate.update,test,fire,fired,c,change,applyChange] <;> try omega
    have := ok c
    omega
  · simp [result,adjust,half,test,fire,fired,change,normal,Tag9.Gate.update]

theorem skip (g : Gate α) (x : File α) (h : x g.test ≠ 0) :
    U.result g x = U.normal x := by
  funext i
  simp [result,half,adjust,fired,h,change]

theorem stop (x : File α) (clear : ∀ i, i ≠ U.out → x i = 0) :
    U.result U.prepare x = U.stopFile (x U.out) := by
  funext i
  by_cases h : i.1 = U.out
  · simp [result,adjust,half,normal,stopFile,value,h,long,prepare,Ne.symm U.distinct,base,change]
  · have hz := clear _ h
    have hf := clear _ U.distinct
    by_cases e : i.1 = U.flag <;>
      simp [result,adjust,half,normal,stopFile,value,prepare,fired,e,h,hz,hf,U.distinct,
        long,change,base]

def before (g : Gate α) (x : File α) (r : Bool) :=
  if r then U.half g x else U.normal x
def after (g : Gate α) (x : File α) (r : Bool) :=
  if r then U.result g x else U.half g x

theorem heights {g : Gate α} {x : File α} (h : U.Allowed g x) (r : Bool) (i : Copy α) :
    6 ≤ U.before g x r i ∧ 6 ≤ U.after g x r i ∧
    (i.1 ≠ g.test → fired g x = true → g.changes i.1 = .down → 10 ≤ U.before g x r i) := by
  have hn := U.normal_big x i
  have hd := h i
  by_cases test : i.1=g.test
  · cases r <;> simp [before,after,half,result,adjust,test,hn]
  by_cases fire : x g.test = 0
  · cases c : g.changes i.1 <;> cases r <;>
      simp [before,after,half,result,adjust,test,fired,fire,c,change] at * <;> omega
  · cases r <;> simp [before,after,half,result,adjust,test,fired,fire,change,hn]

theorem data {g : Gate α} {x : File α} (h : U.Allowed g x) (prep r : Bool) (i : Copy α) :
    Track (decide (i=(g.test,r))) false (hits (fired g x)) (U.controls (.gate g prep) r)
      (U.signals (.gate g prep) r i) (U.before g x r i) (U.after g x r i) := by
  obtain ⟨hn,hm,ok⟩ := U.heights h r i
  apply wrap_data _ hn hm
  obtain ⟨i,c⟩ := i
  by_cases eq : i=g.test
  · subst i
    have run := guard (U.long g.test) prep r c (x g.test)
    cases r <;> simpa [bits,act,before,after,result,half,adjust,normal,fired] using run
  · have run := passive (U.long g.test) prep r (fired g x) (g.changes i)
      (U.before g x r (i,c)) hn (ok eq)
    cases r <;> simpa [bits,act,before,after,result,half,adjust,eq] using run

def startK (prep r fire : Bool) := if prep && r && fire then 9 else 13
def endK (prep r fire : Bool) := if prep && fire then startK prep r fire - 4 else startK prep r fire

theorem front (g : Gate α) (prep r fire : Bool) :
    Front false false (hits fire) (U.controls (.gate g prep) r)
      (startK prep r fire) (endK prep r fire) := by
  apply wrap_front (trigger _ _ _ _) (U.act_end g prep r)
  all_goals cases prep <;> cases r <;> cases fire <;> decide

end Tag8.Bank
