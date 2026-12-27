module
public import Tag7.Consequences
public import Tag7.Compact

@[expose] public section

/-!
# A universal 2-tag system on seven symbols

See `Seven.prod` and `Seven.step` for the complete table and ordinary
length-based termination rule. `Tag7.compile` constructs the input format
for any given finite counter machine, independently of its input.

* `Tag7.Compact.one` checks the 6,498-step example.
* `Tag7.universal` gives the finite machine reduction.
* `Tag7.partial_recursive` covers all arities.
* `Tag7.numbering` specializes it to a joint program-and-input graph.
* `Tag7.halting_reduction` refers only to the ordinary length test.
-/

namespace Tag7
open Tag9 (File Graph PartialRecursive)

/-- One fixed table, a fixed decoder and one fixed input format per
partial recursive function. There is exactly one correct report and then
a later halt at the singleton b, or infinite execution in silence. -/
theorem seven_symbols :
    (∃ letters : Seven.Word, letters.length = 7 ∧ letters.Nodup ∧ ∀ letter, letter ∈ letters) ∧
    ∀ {n : Nat} {g : Graph n}, PartialRecursive g →
      ∃ t : Template (Fin n), ∀ x : File (Fin n),
        (∀ v, FirstReport (t.render x) v ↔ g x v) ∧
        (Diverges (t.render x) ↔ ¬∃ v, g x v) := by
  exact ⟨⟨alphabet,alphabet_size⟩,partial_recursive⟩

end Tag7

#print axioms Tag7.Compact.one
#print axioms Tag7.compile
#print axioms Tag7.encode
#print axioms Tag7.universal
#print axioms Tag7.seven_symbols
#print axioms Tag7.halting_reduction
