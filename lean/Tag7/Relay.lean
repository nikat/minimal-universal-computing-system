module
public import Tag7.Map

@[expose] public section
namespace Tag7
open Tag9 (File Change applyChange Executes)

def lifted (n : Nat) : Int := if n=0 then 16 else 20

theorem change_eq (d : Change) (n : Nat) (h : d=.down → 0<n) :
    4*(applyChange d n:Int)=4*(n:Int)+shiftAmount d := by
  cases d <;> simp [applyChange,shiftAmount] at * <;> omega

namespace Program
variable {α : Type} [DecidableEq α] (M : Program α)

theorem touch_main {a b : Int} (x : File α) (i : α) (d : Change)
    (ha : 16≤a) (hb : b=a+(if x i=0 then shiftAmount d else 0)) :
    Execute M.N (touch (M.index i) d) (M.array x a) (M.array x b) (decide (x i=0)) := by
  have hp : phase (M.index i)=true := decide_eq_true (M.indexed i).1
  refine ⟨fun j _ => M.lower x ha j,?_,?_⟩
  · rw [touch];simp only [M.read,decide_eq_true_eq]
    split <;> omega
  · intro j _
    rw [Gate.delta]
    by_cases h : j=0
    · simpa [touch,hp,h,array,show phase 0=false by rfl] using hb
    have he : phase j=true := decide_eq_true (by omega)
    simp [touch,he,hp,array,h]

theorem deliver {x : File α} {g : Tag9.Gate α} (ok : g.valid x) :
    let a := lifted (x g.test)
    Execute M.N ⟨0,M.write g⟩ (M.array x a) (M.array (g.update x) a)
      (decide (x g.test=0)) := by
  intro a
  refine ⟨fun i _ => M.lower x (by unfold a lifted;split <;> omega) i,?_,?_⟩
  · by_cases h : x g.test=0 <;> simp [array,a,lifted,h]
  intro i _
  by_cases hi : i=0
  · simp [array,hi,Gate.delta]
  have eq : phase i=true := decide_eq_true (by omega)
  simp only [array,ite_eq_right hi,Gate.delta,eq,show phase 0=false by rfl,
    Bool.true_eq_false,↓reduceIte,write,get,decide_eq_true_eq]
  cases M.name i with
  | none => by_cases h : x g.test=0 <;> simp [h,shiftAmount]
  | some r =>
    by_cases he : r=g.test
    · by_cases h : x g.test=0 <;> simp [Tag9.Gate.update,h,he,shiftAmount]
    by_cases h : x g.test=0
    · simp only [Tag9.Gate.update,ite_eq_right he,ite_eq_left h]
      rw [change_eq _ _ (ok _ h),Int.add_assoc]
    simp [Tag9.Gate.update,h,he]

theorem one {x : File α} {g : Tag9.Gate α} (ok : g.valid x) :
    Runs M.N (M.relay g) (M.array x 20) (M.array (g.update x) 20) := by
  let a := lifted (x g.test)
  have low : 16≤a := by unfold a lifted;split <;> omega
  have first := M.touch_main (a:=20) (b:=a) x g.test .down (by decide)
    (by unfold a lifted;split <;> rfl)
  have last := M.touch_main (a:=a) (b:=20) (g.update x) g.test .up low
    (by simp [Tag9.Gate.update,a,lifted];split <;> rfl)
  exact .step first (.step (M.deliver ok) (.step last (.nil _)))

theorem passes {ls : Tag9.Code α} {x y : File α} (p : Executes ls x y) :
    Runs M.N (ls.flatMap M.relay) (M.array x 20) (M.array y 20) := by
  induction p with
  | nil => exact .nil _
  | gate ok _ ih => exact (M.one ok).cat ih

end Program
end Tag7
