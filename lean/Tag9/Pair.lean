module

public import Tag9.Clock
public import Tag9.Data

@[expose] public section

namespace Tag9
open Nine Nine.Letter

-- Gap indices count preceding cells. The third lane may switch after a hit.
abbrev Registers := List (Nat × Nat)

inductive Layout (g : Mask) (t : Int) (L : Nat) : Nat → Registers → Word → Prop
  | done {i w} : Chain g t i L w → Layout g t L i [] w
  | more {i j n v xs w} : Chain g t i j v → Layout g t L j xs w →
      Layout g t L i ((j,n)::xs) (v ++ (block n ++ w))

inductive Plan (g : Mask) (t : Int) (p s : Bool) :
    Bool → Registers → Bool → Registers → Prop
  | done {k} : kill s k = false → Plan g t p s k [] k []
  | more {k l i n xs ys} :
      kill s k = false → 0 < n → 0 < shift n (lane g t p i) →
      (shift (shift n (lane g t p i)) p = 0 → s = false) →
      Plan g t p s (if shift (shift n (lane g t p i)) p = 0 then !k else k) xs l ys →
      Plan g t p s k ((i,n)::xs) l ((i,shift (shift (shift n (lane g t p i)) p) s)::ys)

variable {g : Mask} {t : Int} {L i : Nat} {xs ys : Registers} {w : Word} {p s k l : Bool}

theorem simulate (layout : Layout g t L i xs w) (plan : Plan g t p s k xs l ys) :
    ∃ mid out, Layout g (t+1+1) L i ys out ∧
      Triple (lane g t p i) p p w (lane g t p L) p p mid ∧
      Triple (lane g (t+1) s i) s k mid (lane g (t+1) s L) s l out := by
  induction layout generalizing k l ys with
  | done chain =>
    cases plan with
    | done live =>
      obtain ⟨_,h,a⟩ := chain.live p p (by cases p <;> rfl)
      obtain ⟨_,h',b'⟩ := h.live s _ live
      exact ⟨_,_,.done h',a,b'⟩
  | @more i j n v xs w chain _ ih =>
    cases plan with
    | more live hn hm legal rest =>
      obtain ⟨_,h,a1⟩ := chain.live p p (by cases p <;> rfl)
      obtain ⟨_,h',b1⟩ := h.live s _ live
      obtain ⟨_,a2,b2⟩ := pair (lane g t p j) p s (lane g (t+1) s j) k n hn hm legal
      obtain ⟨_,_,hw,a3,b3⟩ := ih rest
      exact ⟨_,_,.more h' hw,a1.cat (a2.cat a3),b1.cat (b2.cat b3)⟩

theorem front_next {u v out} (front : Front w)
    (tr : Triple u p p w v p p out) : Front out := by
  obtain ⟨h,i,r,rfl⟩ := front
  rw [← tr.result]
  rw [splitF,splitF _ (cell i.val),splitF p,splitF _ (F _ (cell i.val)),
    splitF p,splitF _ (F _ (F _ (cell i.val)))]
  generalize exitBit u (cell h.val) = q
  have one (j : Fin 3) (x : Bool) :
      exitBit p (F x (cell j.val)) = p ∧ exitBit p (F p (F x (cell j.val))) = p ∧
      F p (F p (F x (cell j.val))) = cell (bit x + bit p) := by
    revert j; cases x <;> cases p <;> decide
  rw [(one h u).1,(one h u).2.1,(one h u).2.2,(one i q).2.2]
  have small (x : Bool) : bit x + bit p < 3 := by cases x <;> cases p <;> decide
  exact ⟨⟨_,small u⟩,⟨_,small q⟩,_,rfl⟩

theorem twoCommands {u mid out} (a1 : Triple u p p w p p p mid)
    (b1 : Triple p s s mid s s l out)
    (front : Front w) (clean : d ∉ w ∧ G ∉ w ∧ b ∉ w) :
    Move quietWord (cut u w) (cut l out) := by
  have noG := avoids d G (by intro c; cases c <;> decide) w u clean.1
  have noA := avoids G A (by intro c; cases c <;> decide) w u clean.2.1
  have noa := avoids b a (by intro c; cases c <;> decide) w u clean.2.2
  have good : d ∉ mid ∧ G ∉ mid ∧ a ∉ mid := by
    rw [← a1.result]
    refine ⟨avoids A d ?_ _ p (avoids G A ?_ _ p noG),
      avoids d G ?_ _ p (avoids A d ?_ _ p noA),
      avoids b a ?_ _ p (avoids a b ?_ _ p noa)⟩
    all_goals intro c; cases c <;> decide
  have silent : quietWord (cut p mid) := by
    have absent : a ∉ cut p mid := by
      have := good.2.2
      cases p <;> cases mid <;> simp_all [cut]
    have scanZero (v : Word) (h : a ∉ v) : scan 0 v = [] := by
      induction v with
      | nil => rfl
      | cons c cs ih =>
        simp at h
        cases c <;> simp_all [scan]
    simp [quietWord,decode,scanZero _ absent]
  exact (physical a1 front ⟨clean.1,clean.2.1⟩).join silent
    (physical b1 (front_next front a1) ⟨good.1,good.2.1⟩)

theorem execute (layout : Layout g t L 0 xs w) (plan : Plan g t p s s xs l ys)
    (endA : lane g t p L = p) (endB : lane g (t+1) s L = s)
    (startB : lane g (t+1) s 0 = p)
    (front : Front w) (clean : d ∉ w ∧ G ∉ w ∧ b ∉ w) :
    ∃ out, Layout g (t+2) L 0 ys out ∧
      Move quietWord (cut (lane g t p 0) w) (cut l out) := by
  obtain ⟨mid,out,ho,a1,b1⟩ := simulate layout plan
  rw [endA] at a1
  rw [endB,startB] at b1
  rw [show t+2 = t+1+1 by omega]
  exact ⟨_,ho,twoCommands a1 b1 front clean⟩
end Tag9
