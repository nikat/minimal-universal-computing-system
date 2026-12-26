import Tag12.Layout
namespace Tag12
open Idx
open SixSymbol (adjust Matches periodMask zeroMask)
variable {α : Type} [DecidableEq α]

abbrev Frames (α : Type) := List (Row α)
abbrev Control := List (Bool × Bool)
abbrev Watch (α : Type) := Idx α → Nat → Prop

def track (ok : Nat → Prop) (isTest isT : Bool) : Bool → Control → List Bool → Nat → Nat → Prop
 | u, [], [], x, z => u = true ∧ x = z
 | u, (k,h)::cs, b::bs, x, z =>
   let s := u ^^ b
   ok x ∧ (s && (x == 0)) = (isTest && h) ∧
     (isT = true → s = (k && !h) ∧ (h = true → k = true)) ∧
     track ok isTest isT k cs bs (adjust x s) z
 | _, _, _, _, _ => False

def Checks (ok : Watch α) (j : Idx α) (u : Bool) (cs : Control) (fs : Frames α)
    (x z : Values α) := ∀ a, track (ok a) (decide (a=j)) (decide (a=fin)) u cs
      (fs.map (fun f => f a)) (x a) (z a)

structure Program (ok : Watch α) (fs : Frames α) (x z : Values α) : Prop where
  valid : ∃ j : Idx α, j ≠ fin ∧ ∃ cs, Checks ok j true cs fs x z

inductive Sequence (ok : Watch α) : Frames α → Values α → Values α → Prop
 | nil (x) : Sequence ok [] x x
 | block {fs x z} : Program ok fs x z → Sequence ok fs x z
 | append {fs gs x y z} : Sequence ok fs x y → Sequence ok gs y z → Sequence ok (fs++gs) x z

variable {r : Nat} {m : Script α r} {tm : Int} {x z : Values α} {js : List (Idx α)} {w : Word}
abbrev Ready (m : Script α r) (tm : Int) (x : Values α) (js : List (Idx α)) :=
  Fits m tm x (zeroMask r) js

structure Order (js : List (Idx α)) : Prop where
  nodup : js.Nodup
  full : ∀ a, a ≠ fin → a ∈ js
  stop : fin ∉ js
  front : needed js = true

def Allows (m : Script α r) (js : List (Idx α)) (ok : Watch α) (q : Word → Prop) :=
  (∀ w, Hidden w → q w) ∧
  (∀ tm x w u, Ready m tm x js w → (∀ a, ok a (x a)) → q (cut u w))

theorem Walk.map {p q : Word → Prop} {w w'} (h : Walk p w w') (f : ∀ z, p z → q z) :
    Walk q w w' := by
  induction h with
  | refl => exact .refl _
  | push h1 h2 _ ih => exact .push (f _ h1) h2 ih

theorem Walk.move {q : Word → Prop} {w w'} (h : Move Hidden w w')
    (f : ∀ z, Hidden z → q z) (hw : q w) : Walk q w w' := by
  obtain ⟨_,h1,h2⟩ := h
  exact .push hw h1 (h2.map f)

theorem run_checks {u : Bool} {cs : Control} {fs : Frames α} {j : Idx α}
    {ok : Watch α} {q : Word → Prop}
    (order : Order js) (prot : Allows m js ok q) (jne : j ≠ fin)
    (check : Checks ok j u cs fs x z) (mt : Matches m tm fs) (init : Ready m tm x js w) :
    ∃ w', Ready m (tm + fs.length) z js w' ∧ Walk q (cut u w) (cut true w') ∧
      (fs ≠ [] → Move q (cut u w) (cut true w')) := by
  induction fs generalizing u tm x w cs with
  | nil =>
    cases cs with
    | cons => exact False.elim (check fin)
    | nil =>
      have eq : x = z := funext fun a => (check a).2
      have hu : u = true := (check j).1
      subst z u
      exact ⟨w, by simpa using init, .refl _, by simp⟩
  | cons f fs ih =>
    cases cs with
    | nil => exact False.elim (check fin)
    | cons pair cs =>
      obtain ⟨k,h⟩ := pair
      let s : Row α := fun a => u ^^ f a
      have hb (a : Idx α) : fire x s a = (decide (a=j) && h) := (check a).2.1
      have ht : s fin = (k && !h) ∧ (h = true → k = true) := (check fin).2.2.1 rfl
      have hfin : fire x s fin = false := by simp [hb, Ne.symm jne]
      have once : ∀ a ∈ js, ∀ b ∈ js, fire x s a = true → fire x s b = true → a = b := by
        intro a _ b _ ha hb'
        simp [hb] at ha hb'; exact ha.1.trans hb'.1.symm
      have carry : ∀ a ∈ js, fire x s a = true → k = true := by
        intro a _ ha; simp [hb] at ha; exact ht.2 ha.2
      have eqP : inputP x s k js = s fin := by
        rw [ht.1,inputP]
        cases h with
        | false =>
          have no : js.any (fire x s) = false := by simp [List.any_eq_false,hb]
          simp [no]
        | true =>
          have yes : js.any (fire x s) = true :=
            List.any_eq_true.mpr ⟨j, order.full j jne, by simp [hb]⟩
          simp [yes]
      obtain ⟨mf,mfs⟩ := mt
      obtain ⟨w1,h1,tr⟩ := init.live u k s (fun a => by rw [mf]) once order.nodup hfin carry
      rw [eqP,show periodMask r (zeroMask r) tm = false from rfl,Bool.xor_false] at tr
      have live : kill (s fin) k = false := by rw [ht.1]; cases k <;> simp [kill]
      have ph := physical tr (init.front order.front) init.back live
      obtain ⟨w2,h2,r2,_⟩ := ih (u:=k) (cs:=cs) (fun a => (check a).2.2.2) mfs h1
      refine ⟨w2, ?_, (Walk.move ph prot.1 (prot.2 _ _ _ _ init (fun a => (check a).1))).trans r2, ?_⟩
      · rw [List.length_cons,Int.natCast_succ,show tm + (↑fs.length+1) = tm+1+↑fs.length by omega]
        exact h2
      · obtain ⟨w3,hs,hw⟩ := ph
        exact fun _ => ⟨w3,hs,(hw.map prot.1).trans r2⟩

omit [DecidableEq α] in
theorem match_cat (m : Script α r) (tm : Int) (fs gs : Frames α) :
    Matches m tm (fs ++ gs) ↔ Matches m tm fs ∧ Matches m (tm+fs.length) gs := by
  induction fs generalizing tm with
  | nil => simp [Matches]
  | cons f fs ih =>
    simp only [List.cons_append,Matches,ih,List.length_cons,Int.natCast_succ]
    rw [show tm+1+↑fs.length = tm+(↑fs.length+1) by omega,and_assoc]

theorem Walk.then_move {q : Word → Prop} {w w' w''} (h : Walk q w w') (g : Move q w' w'') (v : Walk q w' w'') :
    Move q w w'' := by
  cases h with
  | refl => exact g
  | push _ hs rest =>
    exact ⟨_,hs,rest.trans v⟩

theorem run_sequence {fs : Frames α} {ok : Watch α} {q : Word → Prop}
    (order : Order js) (prot : Allows m js ok q)
    (seq : Sequence ok fs x z) (mt : Matches m tm fs) (init : Ready m tm x js w) :
    ∃ w', Ready m (tm + fs.length) z js w' ∧ Walk q (cut true w) (cut true w') ∧
      (fs ≠ [] → Move q (cut true w) (cut true w')) := by
  induction seq generalizing tm w with
  | nil => exact ⟨w,by simpa using init,.refl _,by simp⟩
  | block b =>
    obtain ⟨j,ne,cs,ck⟩ := b.valid
    exact run_checks order prot ne ck mt init
  | @append fs gs x y z _ _ ih ig =>
    obtain ⟨mf,mg⟩ := (match_cat ..).mp mt
    obtain ⟨w1,h1,r1,p1⟩ := ih mf init
    obtain ⟨w2,h2,r2,p2⟩ := ig mg h1
    refine ⟨w2,by simpa [Int.add_assoc] using h2,r1.trans r2,?_⟩
    intro hn
    by_cases hz : fs = []
    · exact r1.then_move (p2 (by simpa [hz] using hn)) r2
    · obtain ⟨_,hs,rest⟩ := p1 hz
      exact ⟨_,hs,rest.trans r2⟩

end Tag12
