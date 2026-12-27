module

public import Tag8.Readout
public import Tag8.Tail

@[expose] public section

namespace Tag8
open Eight Eight.Letter

/-- The next sweep is entirely free of clock letters D and G.
A wiped interval contributes no output, but may change the lane. -/
structure Residue (p q : Bool) (v out : Word) : Prop where
  first : D ∉ v
  second : G ∉ v
  parity : exitBit p v = q
  result : F p v = out

theorem Residue.cat {p q s v w x y} (r : Residue p q v x) (t : Residue q s w y) :
    Residue p s (v++w) (x++y) := by
  refine ⟨by simp [r.first,t.first],by simp [r.second,t.second],?_,?_⟩
  · rw [exit_append,r.parity,t.parity]
  · rw [splitF,r.parity,r.result,t.result]

theorem Residue.flip {p q v} (r : Residue p q v []) (allE : ∀ x ∈ v, x = e) :
    Residue (!p) (!q) v [] := by
  have h (v : Word) (p : Bool) (a : ∀ x ∈ v, x=e) :
      exitBit (!p) v = !(exitBit p v) ∧ F (!p) v = [] := by
    induction v generalizing p with
    | nil => cases p <;> exact ⟨rfl,rfl⟩
    | cons x v ih =>
      have hx := a x (by simp)
      subst x
      obtain ⟨l,s⟩ := ih (!p) (fun x hx => a x (by simp [hx]))
      rw [exitBit,exitBit,consF,s]
      exact ⟨l,by cases p <;> rfl⟩
  have t := h _ p allE
  exact ⟨r.first,r.second,t.1.trans (congrArg (!·) r.parity),t.2⟩

theorem wipe_cell {m n : Line} (flow : ∀ i, (n i ^^ n (i+1)) = m i)
    (i : Nat) (p : Bool) :
    let v := List.replicate (1+bit (p ^^ m i)) e
    Triple (p ^^ m i) true false (cell (bit (m i ^^ m (i+1))))
      (p ^^ m (i+1)) true false v ∧
    Residue (n i) (if p then n (i+1) else !(n (i+1))) v [] := by
  rw [← flow i]
  cases n i <;> cases n (i+1) <;> cases m (i+1) <;> cases p <;>
    exact ⟨⟨rfl,rfl,rfl,rfl⟩,⟨by decide,by decide,rfl,rfl⟩⟩

theorem wipe_strip {m n : Line} (flow : ∀ i, (n i ^^ n (i+1)) = m i)
    (i k : Nat) (p : Bool) :
    ∃ v, Triple (p ^^ m i) true false (strip m i k) (p ^^ m (i+k)) true false v ∧
      Residue (n i) (if p ∨ k%2=0 then n (i+k) else !(n (i+k))) v [] ∧
      ∀ x ∈ v, x=e := by
  induction k generalizing i with
  | zero =>
    simp only [Nat.add_zero,strip,or_true,↓reduceIte]
    exact ⟨[],by constructor <;> simp [exitBit,F],⟨by simp,by simp,rfl,by simp [F]⟩,
      by simp⟩
  | succ k ih =>
    obtain ⟨v,t,r,es⟩ := ih (i+1)
    obtain ⟨t',r'⟩ := wipe_cell flow i p
    rw [strip,show i+(k+1)=i+1+k by omega]
    refine ⟨_,t'.cat t,?_,?_⟩
    · rw [Nat.add_comm k 1]
      cases p with
      | true => exact r'.cat r
      | false =>
        have eq : (if false = true ∨ (1+k)%2=0 then n (i+1+k) else !(n (i+1+k))) =
            !(if false = true ∨ k%2=0 then n (i+1+k) else !(n (i+1+k))) := by
          split <;> split <;> simp_all <;> omega
        rw [eq]; exact r'.cat (r.flip es)
    · intro c hc
      rcases List.mem_append.mp hc with a|a
      · exact (List.mem_replicate.mp a).2
      · exact es c a

theorem wipe {m n : Line} (flow : ∀ i, (n i ^^ n (i+1)) = m i)
    {i j : Nat} (le : i ≤ j) (p : Bool) (he : p = true ∨ i%2=j%2) :
    ∃ v, Triple (p ^^ m i) true false (band m i j) (p ^^ m j) true false v ∧
      Residue (n i) (n j) v [] := by
  obtain ⟨v,t,r,_⟩ := wipe_strip flow i (j-i) p
  rw [show i+(j-i)=j by omega] at t r
  rw [ite_eq_left (by rcases he with h|h;exact Or.inl h;exact Or.inr (by omega))] at r
  exact ⟨v,t,r⟩

end Tag8
