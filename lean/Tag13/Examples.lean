import Tag13.Machine

namespace Tag13.Examples
open SixSymbol (Machine Edge Op)
open ReversibleCounter (Standard)

-- A one-edge program with an arbitrary natural input.
def increment : Machine Bool Unit Unit where
  states := ⟨[false,true], by decide, by intro q; cases q <;> decide⟩
  regs := ⟨[()], by decide, by intro q; cases q; decide⟩
  edges := ⟨[()], by decide, by intro q; cases q; decide⟩
  instruction := fun _ => ⟨false, .inc (), true⟩
  entry := false
  halt := true

theorem incStd : Standard increment := by
  refine ⟨fun i => by cases i; decide,fun i => by cases i; decide,?_,?_⟩
  · intro c i j _ _; cases i; cases j; rfl
  · rintro ⟨q,x⟩ hn; cases q
    · exact ⟨(),rfl,rfl⟩
    · contradiction

theorem increment_all (n : Nat) :
    Returns (encode increment (fun _ => n) () incStd) (n+1) :=
  ((universal increment (fun _ => n) () incStd).1 _).mpr ⟨1,rfl,rfl⟩

-- A non-reversible countdown program from the upstream examples.
theorem countdown_three :
    Returns (encode ReversibleCounter.Example.machine (fun _ => 3) ()
        ReversibleCounter.Example.standard) 0 :=
  ((universal _ _ _ ReversibleCounter.Example.standard).1 _).mpr ⟨5,rfl,rfl⟩

-- Enter an infinite self-loop with an unreachable halt state.
inductive State where | start | spin | stop
  deriving DecidableEq

def forever : Machine State Unit Bool where
  states := ⟨[.start,.spin,.stop], by decide, by intro q; cases q <;> decide⟩
  regs := ⟨[()], by decide, by intro q; cases q; decide⟩
  edges := ⟨[false,true], by decide, by intro q; cases q <;> decide⟩
  instruction := fun b => ⟨if b then .spin else .start, .nop, .spin⟩
  entry := .start
  halt := .stop

theorem foreverStd : Standard forever := by
  constructor
  · intro b; cases b <;> decide
  · intro b; cases b <;> decide
  · rintro ⟨q,x⟩ i j h g
    cases i <;> cases j <;> simp_all [forever,Edge.enabled,Op.ready]
  · rintro ⟨q,x⟩ hn; cases q
    · exact ⟨false,rfl,rfl⟩
    · exact ⟨true,rfl,rfl⟩
    · contradiction

theorem silence_all (n : Nat) :
    Diverges (encode forever (fun _ => n) () foreverStd) := by
  apply (universal _ _ _ foreverStd).2.mpr
  rintro ⟨k,hk⟩
  exact ReversibleCounter.path_invariant forever (fun _ => n)
    (fun c => c.pc ≠ .stop) (by simp [forever]) (fun c i _ _ => by cases i <;> simp [forever,Edge.target]) k hk

end Tag13.Examples
