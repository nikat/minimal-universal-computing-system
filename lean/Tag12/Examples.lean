import Tag12.Machine

namespace Tag12.Examples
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

theorem increment_all (n : Nat) (short : Bool := false) :
    Returns (encode increment (fun _ => n) () incStd short) (n+1) :=
  ((universal increment (fun _ => n) () incStd short).1 _).mpr ⟨1,rfl,rfl⟩

-- A non-reversible countdown program from the upstream examples.
theorem countdown_three (short : Bool := false) :
    Returns (encode ReversibleCounter.Example.machine (fun _ => 3) ()
        ReversibleCounter.Example.standard short) 0 :=
  ((universal _ _ _ ReversibleCounter.Example.standard short).1 _).mpr ⟨5,rfl,rfl⟩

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

theorem silence_all (n : Nat) (short : Bool := false) :
    Diverges (encode forever (fun _ => n) () foreverStd short) := by
  apply (universal _ _ _ foreverStd short).2.mpr
  rintro ⟨k,hk⟩
  exact ReversibleCounter.path_invariant forever (fun _ => n)
    (fun c => c.pc ≠ .stop) (by simp [forever]) (fun c i _ _ => by cases i <;> simp [forever,Edge.target]) k hk

def identity : SixSymbol.Machine Unit Unit Empty where
  states := ⟨[()],by decide,by intro x; cases x; decide⟩
  regs := ⟨[()],by decide,by intro x; cases x; decide⟩
  edges := ⟨[],by decide,by intro x; cases x⟩
  instruction := Empty.elim
  entry := ()
  halt := ()

theorem identityStd : ReversibleCounter.Standard identity := by
  constructor
  · intro i; cases i
  · intro i; cases i
  · intro _ i; cases i
  · rintro ⟨q,_⟩ h; cases q; contradiction

def identityWord (short : Bool) := encode identity (fun _ => 1) () identityStd short
theorem identity_ok (short : Bool) : Returns (identityWord short) 1 :=
  ((universal identity (fun _ => 1) () identityStd short).1 _).mpr ⟨0,rfl,rfl⟩

-- Skip the history transformation only for this already reversible source.
def smallInc (short : Bool) := revWord increment (fun _ => 0) () short
theorem smallInc_ok (short : Bool) : Returns (smallInc short) 1 := by
  have rev : SixSymbol.Reversible increment :=
    ⟨incStd.fresh,incStd.terminal,incStd.deterministic,
      fun _ i j _ _ => by cases i;cases j;rfl⟩
  obtain ⟨v,hv,hr⟩ := reversible_returns increment (fun _ => 0) () rev
    (fun _ hn => incStd.total _ hn) (by exact ⟨1,by rfl⟩) short
  rw [← outputs_unique increment (fun _ => 0) () incStd.terminal hv
    (show Outputs increment (fun _ => 0) () 1 from ⟨1,rfl,rfl⟩)]
  exact hr

end Tag12.Examples
