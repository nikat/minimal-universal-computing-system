import Tag13.Examples

open Tag13
namespace Tag13.Smoke

def identity : SixSymbol.Machine Unit Unit Empty where
  states := ⟨[()],by decide,by intro x; cases x; decide⟩
  regs := ⟨[()],by decide,by intro x; cases x; decide⟩
  edges := ⟨[],by decide,by intro x; cases x⟩
  instruction := Empty.elim
  entry := ()
  halt := ()

theorem std : ReversibleCounter.Standard identity := by
  constructor
  · intro i; cases i
  · intro i; cases i
  · intro _ i; cases i
  · rintro ⟨q,_⟩ h; cases q; contradiction

def identityWord := encode identity (fun _ => 1) () std
theorem identity_ok : Returns identityWord 1 :=
  ((universal identity (fun _ => 1) () std).1 _).mpr ⟨0,rfl,rfl⟩

-- Skip the history transformation only for this already reversible source.
def smallInc := revWord Examples.increment (fun _ => 0) ()
theorem smallInc_ok : Returns smallInc 1 := by
  have rev : SixSymbol.Reversible Examples.increment :=
    ⟨Examples.incStd.fresh,Examples.incStd.terminal,Examples.incStd.deterministic,
      fun _ i j _ _ => by cases i;cases j;rfl⟩
  obtain ⟨v,hv,hr⟩ := reversible_returns Examples.increment (fun _ => 0) () rev
    (fun _ hn => Examples.incStd.total _ hn) (by exact ⟨1,by rfl⟩)
  rw [← outputs_unique Examples.increment (fun _ => 0) () Examples.incStd.terminal hv
    (show Outputs Examples.increment (fun _ => 0) () 1 from ⟨1,rfl,rfl⟩)]
  exact hr

def char : Sym → Char
  | .e => 'e' | .z => 'z' | .y => 'y' | .v => 'v'
  | .I => 'I' | .D => 'D' | .i => 'i' | .d => 'd'
  | .H => 'H' | .G => 'G' | .a => 'a' | .b => 'b' | .t => 't'
end Tag13.Smoke

def main : IO Unit := do
  for word in [Smoke.identityWord, Smoke.smallInc] do
    IO.println (String.mk (word.map Smoke.char))
