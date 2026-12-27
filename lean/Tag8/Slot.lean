module

public import Tag8.Column
public import Tag8.Terminal

@[expose] public section

namespace Tag8

theorem samples_eq {β : Type} {f : Nat → β} {t n} {xs : List β}
    (len : xs.length = n) (each : ∀ i, i<n → xs[i]? = some (f (t+i))) :
    samples f t n = xs := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i<n
  · rw [each _ hi,samples_at _ _ _ _ hi]
  · rw [List.getElem?_eq_none (by rw [samples_len];omega),List.getElem?_eq_none (by omega)]

theorem samples_take {β : Type} (f : Nat → β) (t : Nat) {m n} (h : m ≤ n) :
    (samples f t n).take m = samples f t m := by
  rw [show n=m+(n-m) by omega,samples_add,List.take_append_of_le_length (by rw [samples_len];omega)]
  rw [List.take_of_length_le (by rw [samples_len];omega)]

namespace Program
variable {α : Type} [DecidableEq α] (P : Program α)

theorem control_at {s c} (hs : s < P.slots) (hc : c < 256) :
    P.clock.control (origin s+c) = P.tick s c := by
  change (P.g (2*↑(origin s+c)),P.g (2*↑(origin s+c)+1)) = _
  rw [P.even,P.oddTime,P.at_pair hs hc]

theorem controls {s} (hs : s < P.slots) :
    samples P.clock.control (origin s) 256 = P.row s := by
  apply samples_eq (P.row_len _)
  intro c hc
  rw [P.control_at hs hc,P.tick_at s hc]

set_option maxRecDepth 4096

theorem signs {s} (hs : s < P.slots) (i : Copy α) :
    samples (P.clock.sign i) (origin s) 256 =
      outside (fieldRow (P.kind s).final (combine (P.field s) (P.folded i s))) := by
  apply samples_eq (by rfl)
  intro c hc
  change _ = some (P.g (time (origin s+c)) ^^ Tag9.mask P.g (time (origin s+c)) (P.gap i))
  rw [field_at _ _ hc,show time (origin s+c) = instant s (2*c) by
    unfold time origin instant;omega,P.at_a hs hc,P.a_bit s hc,P.a_mask s hc,Tap.add]

theorem active_rows {s r} (h : P.active s = some r) :
    samples P.clock.control (origin s) 256 = P.bank.controls (P.kind s) r ∧
    ∀ i, samples (P.clock.sign i) (origin s) 256 = P.bank.signals (P.kind s) r i := by
  have hs := Nat.lt_of_lt_of_le (P.belongs h).2.1 (P.stage_end (Nat.mod_lt s P.types_pos))
  constructor
  · rw [P.controls hs,row,h]
  · intro i
    rw [P.signs hs,(P.requested h).1,(P.requested h).2]
    exact congrArg outside (P.bank.want_eq (P.kind s) r i)

theorem last_pair {s} (h : P.active s = some false) (tag : P.kind s = .close) :
    P.clock.Last P.bank (origin s + reportAt) := by
  have hc := (P.active_rows h).1
  have bits := (P.active_rows h).2
  rw [tag] at hc bits
  have a (i) (hi : i < 256) :
      some (P.clock.control (origin s+i)) = (wrap true closing)[i]? :=
    (samples_at _ _ _ _ hi).symm.trans (congrArg (·[i]?) hc)
  have b (j i) (hi : i < 256) :
      some (P.clock.sign j (origin s+i)) =
        (outside (lastBits (decide (j.1=P.bank.out))))[i]? :=
    (samples_at _ _ _ _ hi).symm.trans (congrArg (·[i]?) (bits j))
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · change P.clock.pre (origin s+108+1) = true
    rw [Clock.pre_next]
    exact congrArg Prod.snd (show P.clock.control (origin s+108) = (false,true) from
      Option.some.inj (a 108 (by decide)))
  · exact Option.some.inj (a reportAt (by decide))
  · intro j
    have e := b j reportAt (by decide)
    cases he : decide (j.1=P.bank.out) <;> rw [he] at e <;> exact Option.some.inj e
  · intro j
    change Tag9.mask P.g _ (P.gap j) = _
    rw [show time (origin s+reportAt)+1 = instant s (2*reportAt+1) by
      unfold instant origin time;omega,P.b_mask _ tag,(P.requested h).2]
    rfl
  · exact congrArg Prod.fst (show P.clock.control (origin s+110)=(false,false) from
      Option.some.inj (a 110 (by decide)))
  · intro r
    have e := b (P.bank.out,r) 110 (by decide)
    simp only [decide_true,eq_self] at e
    exact Option.some.inj e

end Program
end Tag8
