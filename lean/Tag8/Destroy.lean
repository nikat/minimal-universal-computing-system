module

public import Tag8.Erase

@[expose] public section

namespace Tag8
open Eight Eight.Letter

/-- Both lanes at the start of the reporting pair are one. -/
theorem finalA {ι : Type} {L i : Nat} {gap : ι → Nat} {l m : Line} {xs : List ι}
    (flow : ∀ i, (m i ^^ m (i+1)) = l i) (ord : Ordered L gap i xs) (le : i ≤ L)
    (x : ι → Nat) (pos : ∀ j, 0 < x j) (all : ∀ j, l (gap j) = false) :
    Triple (true ^^ l i) true true (body L gap l (input x) i xs) (true ^^ l L)
      true true (body L gap m (middle gap l true x) i xs) := by
  have live (a b : Nat) (le : a ≤ b) :
      Triple (true ^^ l a) true true (band l a b) (true ^^ l b) true true (band m a b) :=
    band_live (v:=false) le rfl (fun i _ _ => by simp [flow])
  induction xs generalizing i with
  | nil => exact live _ _ le
  | cons j js ih =>
    have tr := update true true (x j) (pos j)
    have aux : Triple (true ^^ l (gap j)) true true (block (x j)) (true ^^ l (gap j))
        true true (middle gap l true x j) := by
      rw [middle,all,Bool.xor_false]
      exact ⟨tr.first,tr.second,by rw [tr.result];exact evenTiles ..,by rw [tr.result]⟩
    exact (live _ _ (Nat.le_of_lt (ord.before j (by simp)))).cat
      (aux.cat (ih ord.tail (Nat.le_of_lt (ord.below j (by simp)))))

variable {α : Type} {L i : Nat} {gap : Copy α → Nat} {m n : Line}

/-- Each pair of singletons sees first lane one, because the first
singleton toggles the lane before the second. The band between the two
gaps has even length, so its residues preserve the same net parity. -/
theorem clear_twins (flow : ∀ i, (n i ^^ n (i+1)) = m i)
    (aligned : ∀ a, gap (a,false)%2 = gap (a,true)%2)
    (bits : ∀ j, m (gap j) = j.2) (xs : List α) (ord : Ordered L gap i (twins xs))
    (le : i ≤ L) (f : Copy α → Word) (single : ∀ j ∈ twins xs, f j = [b]) :
    ∃ v, Triple (true ^^ m i) true false (body L gap m f i (twins xs))
      (true ^^ m L) true false v ∧ Residue (n i) (n L) v [] := by
  induction xs generalizing i with
  | nil => exact wipe flow le true (.inl rfl)
  | cons a xs ih =>
    let X := (a,false)
    let Y := (a,true)
    change Ordered L gap i (X::Y::twins xs) at ord
    change ∀ j ∈ X::Y::twins xs, f j = [b] at single
    have lt := ord.before X (by simp)
    have sep := ord.tail.before Y (by simp)
    have sm := ord.below Y (by simp)
    obtain ⟨s,ts,rs⟩ := wipe flow (Nat.le_of_lt lt) true (.inl rfl)
    obtain ⟨t,tt,rt⟩ := wipe flow (Nat.le_of_lt sep) false (.inr (aligned a))
    obtain ⟨v,tv,rv⟩ := ih ord.tail.tail (Nat.le_of_lt sm)
      (fun j hj => single j (by simp [hj]))
    have killOne (j : Copy α) (h : j ∈ X::Y::twins xs) : Triple true true false (f j)
        false true false [] := by rw [single j h]; exact ⟨rfl,rfl,rfl,rfl⟩
    rw [bits X] at ts
    rw [bits X,bits Y] at tt
    rw [bits Y] at tv
    refine ⟨_,ts.cat ((killOne X (by simp)).cat (tt.cat ((killOne Y (by simp)).cat tv))),?_⟩
    exact rs.cat (rt.cat rv)

theorem output_triple (p : Bool) (k : Nat) :
    Triple p true false (F true (block (k+2))) p true false (block k) := by
  have left := update true p (k+2) (by omega)
  have right := update true false (k+1) (by omega)
  refine ⟨left.second,?_,?_,?_⟩
  · rw [left.result];exact right.first
  · rw [left.result];exact right.second
  · rw [left.result];exact right.result

theorem output_residue (k : Nat) : Residue true true (block k) (bs (2^k)) := by
  have h (n) : D ∉ tiles n ∧ G ∉ tiles n := by
    induction n with
    | zero => simp [tiles]
    | succ n ih => simp [tiles,W,prod,ih]
  exact ⟨(h _).1,(h _).2,evenTiles ..,oddLane _⟩

/-- The two H blocks survive the wipe. In the next sweep their outputs
coalesce without any intervening clock production. -/
theorem destroy (flow : ∀ i, (n i ^^ n (i+1)) = m i)
    (aligned : ∀ a, gap (a,false)%2 = gap (a,true)%2)
    (bits : ∀ j, m (gap j) = j.2) (o : α) (xs : List α)
    (ord : Ordered L gap 0 (twins (o::xs))) (f : Copy α → Word)
    (single : ∀ j ∈ twins xs, f j = [b]) (k : Nat)
    (output : ∀ c, f (o,c) = F true (block (k+2)))
    (par : ∀ c, n (gap (o,c)) = true) :
    ∃ v, Triple (true ^^ m 0) true false (body L gap m f 0 (twins (o::xs)))
      (true ^^ m L) true false v ∧ Residue (n 0) (n L) v (bs (2^(k+1))) := by
  let X := (o,false)
  let Y := (o,true)
  change Ordered L gap 0 (X::Y::twins xs) at ord
  have lt := ord.before X (by simp)
  have sep := ord.tail.before Y (by simp)
  have sm := ord.below Y (by simp)
  obtain ⟨s,ts,rs⟩ := wipe flow (Nat.le_of_lt lt) true (.inl rfl)
  obtain ⟨t,tt,rt⟩ := wipe flow (Nat.le_of_lt sep) true (.inl rfl)
  obtain ⟨v,tv,rv⟩ := clear_twins flow aligned bits xs ord.tail.tail (Nat.le_of_lt sm) f single
  have d (j : Copy α) (h : j.1=o) :
      Triple (true ^^ m (gap j)) true false (f j) (true ^^ m (gap j))
        true false (block k) := by
    obtain ⟨a,c⟩ := j
    change a=o at h
    subst a;rw [output];exact output_triple _ _
  have r (c) : Residue (n (gap (o,c))) (n (gap (o,c))) (block k) (bs (2^k)) := by
    rw [par];exact output_residue k
  refine ⟨_,ts.cat ((d X rfl).cat (tt.cat ((d Y rfl).cat tv))),?_⟩
  have fin := rs.cat ((r false).cat (rt.cat ((r true).cat rv)))
  simpa only [List.nil_append,List.append_nil,bs,List.replicate_append_replicate,
    Nat.pow_succ,Nat.mul_two] using fin

end Tag8
