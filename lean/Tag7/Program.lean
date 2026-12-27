module
public import Tag7.Return
public import Tag7.Execution

@[expose] public section
namespace Tag7
open Slot

inductive Runs (N : Nat) : List Gate → Values → Values → Prop
  | nil (x) : Runs N [] x x
  | step {op ops x y z fire} : Execute N op x y fire → Runs N ops y z → Runs N (op::ops) x z

theorem Runs.cat {N a b x y z} (u : Runs N a x y) (v : Runs N b y z) :
    Runs N (a++b) x z := by
  induction u with
  | nil => exact v
  | step e _ ih => exact .step e (ih v)

theorem Goes.pre {x y z} (p : Goes y z) (a : Walk quietWord x y) : Goes x z := by
  cases a with
  | refl => exact p
  | push pre cmd rest => exact ⟨pre,_,cmd,rest.trans p.walk⟩

namespace Book
variable (P : Book) (T : P.block.Tuning)

theorem fire_gate {i : Nat} {op : Gate} (h : P.code[i]?=some op)
    {x y : Values} {b : Bool} (ex : Execute P.N op x y b) :
    Goes (P.frame T (4+i) x) (P.frame T (4+(i+1)) y) := by
  have he := P.task_gate h
  have hi : i<P.code.length := by
    by_cases e : i<P.code.length
    · exact e
    rw [List.getElem?_eq_none (by omega)] at h;contradiction
  have := P.last_room;have := P.final_lt
  have valid := P.valid op (List.mem_of_getElem? h)
  have group := (P.low T).group (k:=4+i) (by omega) he
  have go := Device.gate (B:=(P.setup T).device) valid group ex
  rw [frame,frame,time,time,show 4+(i+1)=4+i+1 by omega,P.advance,←Int.add_assoc]
  exact go

theorem run {x y : Values} (ops : Runs P.N P.code x y) :
    Walk quietWord (P.opening T x) (P.frame T (4+P.code.length) y) := by
  have seq {z : Values} {ls : List Gate} (p : Runs P.N ls z y)
      (i : Nat) (eq : P.code.drop i=ls) (bound : i≤P.code.length) :
      Walk quietWord (P.frame T (4+i) z) (P.frame T (4+P.code.length) y) := by
    clear ops
    induction p generalizing i with
    | nil =>
      have h := congrArg List.length eq
      rw [List.length_drop,List.length_nil] at h
      rw [show i=P.code.length by omega]
      exact .refl _
    | @step op ops x y z f e rest ih =>
      have h : P.code[i]?=some op := by
        have g := congrArg (fun l => l[0]?) eq
        simpa using g
      have hl := congrArg List.length eq
      rw [List.length_drop,List.length_cons] at hl
      refine (P.fire_gate T h e).walk.trans (ih (i+1) ?_ (by omega))
      rw [←List.drop_drop,eq];rfl
  exact seq ops 0 (by simp) (by omega)

theorem arrive {x y : Values} (ops : Runs P.N P.code x y)
    (lower : ∀ i, i<P.N → 12≤y i) :
    Goes (P.opening T x) (P.frame T P.endIndex y) := by
  have h := P.last_room
  rw [Nat.add_comm] at h
  have p := Route.cruise (B:=(P.setup T).device) (a:=y) (b:=y)
    (fun j hj => (P.low T).waiting hj (by omega) (Nat.le_of_lt h) (lower j hj) (.inr (by omega)))
    (P.time_lt 0 h)
  exact p.pre (P.run T ops)

theorem lap {x y : Values} (ops : Runs P.N P.code x y)
    (high : ∀ i, i<P.N → Slot.minimum i+4≤y i) :
    Goes (P.opening T x) (P.opening T y) := by
  have safe (j) (hj : j<P.N) : 16≤y j := by
    have := high j hj;have := (min_bounds j).1;omega
  have h := P.arrive T ops (fun j hj => by have := safe j hj;omega)
  have end_lt : P.time 0 P.endIndex < (P.B:Int) := by
    have e := P.time_lt 0 P.final_lt
    rw [P.time_last,show slotTime 0=0 by rfl,Int.zero_add] at e;exact e
  have go := Route.cruise (B:=(P.setup T).device) (a:=y) (b:=y)
    (fun j hj => by
      have q := (P.low T).leave hj (high j hj)
      rw [show slotTime 0=0 by rfl,Int.zero_add] at q;exact q) end_lt
  exact h.trans (go.trans (P.recycle T y safe))

end Book
end Tag7
