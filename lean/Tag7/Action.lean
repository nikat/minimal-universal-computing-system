module
public import Tag7.Report

@[expose] public section
namespace Tag7
open Seven

def gain (b : Bool) : Int := if b then -1 else 1

structure Action where
  middle : Bool
  p : Bool
  q : Bool
  hit : Bool
  deriving DecidableEq, Repr

namespace Action

def change (a : Action) := gain a.p + if a.middle then 0 else gain a.q

/-- In strong mode even a temporary low boundary is disallowed.
At a hit, the preceding global bit has to be zero as well. This
extra condition is checked separately on the clock. -/
def safe (a : Action) (strong : Bool) (v : Int) : Bool :=
  if a.hit then (!strong && a.middle && !a.p && decide (v=1)) else
    decide (0<v+a.change) && (decide (2≤v) || (!strong && !a.middle && decide (v=1)))

theorem limit (a : Action) : -2 ≤ a.change ∧ a.change ≤ 2 := by
  unfold change gain
  split <;> split <;> first | omega | (split <;> omega)

theorem high {a : Action} (off : a.hit=false) (h : 3 ≤ v) (s : Bool) :
    a.safe s v=true := by
  have := a.limit
  simp [safe,off,show 0<v+a.change by omega,show 2≤v by omega]

theorem weaken {a : Action} (h : a.safe true v = true) (s : Bool) :
    a.safe s v = true := by
  simp [safe] at h
  simp [safe,h]

theorem lift {a : Action} (h : a.safe true v = true) (he : 0≤e) :
    a.safe true (v+e) = true := by
  simp [safe] at h
  simp [safe,h] <;> omega

theorem start {a : Action} (h : a.safe s v=true) : 1 ≤ v := by
  cases ha : a.hit <;> simp [safe,ha] at h <;> omega

theorem tall {a : Action} (h : a.safe true v=true) : 2 ≤ v := by
  simp [safe] at h;omega

def data (middle prev : Bool) (n : Nat) := if middle then mid prev n else block n

theorem move (a : Action) (prev : Bool) (v : Nat) (h : a.safe s v=true)
    (before : a.hit=true → prev=false) :
    Triple (!a.q) (!a.p) (!a.p) (data a.middle prev v)
      ((!a.q) ^^ a.hit) (!a.p) (!a.p) (data (!a.middle) a.p (v+a.change).toNat) := by
  obtain ⟨m,p,q,k⟩ := a
  cases k
  · simp only [safe, Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,Bool.or_eq_true,
       decide_eq_true_eq,Bool.not_eq_true'] at h
    cases m
    · simp only [data,Bool.not_false,Bool.false_eq_true,↓reduceIte,Bool.xor_false]
      have pos : 0<v := by omega
      have f := update q (!p) v pos
      have eq : shift (Int.toNat (↑v + change ⟨false,p,q,false⟩)) (!p) = shift v q := by
        cases p <;> cases q <;> simp [shift,change,gain] at h ⊢ <;> omega
      refine ⟨f.first,f.second,?_,?_⟩
      · rw [f.result,block,evenTiles]
      · rw [f.result,mid,eq]
    · have pos : 2 ≤ v := by simp at h;omega
      have f := update prev (!q) (shift v (!prev)) (by cases prev <;> simp [shift] <;> omega)
      rw [show shift (shift v (!prev)) prev=v by cases prev <;> simp [shift] <;> omega] at f
      have u := update p (!p) v (by omega)
      have eq : Int.toNat (↑v + change ⟨true,p,q,false⟩) = shift v p := by
        cases p <;> simp [shift,change,gain] <;> omega
      simp only [data,Bool.not_true,Bool.false_eq_true,↓reduceIte,Bool.xor_false,mid,eq]
      exact ⟨f.second,by rw [f.result,u.first],by rw [f.result,u.second],by rw [f.result,u.result]⟩
  · simp [safe] at h
    obtain ⟨⟨⟨_,hm⟩,hp⟩,hv⟩ := h
    subst m p
    have : v=1 := by omega
    subst v
    rw [before rfl]
    cases q <;> exact ⟨rfl,rfl,rfl,rfl⟩

end Action
end Tag7
