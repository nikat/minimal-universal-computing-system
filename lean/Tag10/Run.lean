module

public import Tag10.Signal
public import Tag10.Erase

@[expose] public section

namespace Tag10
open Ten
set_option linter.unusedSectionVars false

-- A chain of at least one step, silent up to but excluding the endpoint.
def Goes (w v : Word) := quietWord w ∧ Move quietWord w v

theorem Goes.walk {w v} (h : Goes w v) : Walk quietWord w v := by
  obtain ⟨hq,_,hs,hr⟩ := h; exact .push hq hs hr

theorem Goes.trans {w v r} (h : Goes w v) (g : Goes v r) : Goes w r :=
  ⟨h.1,h.2.join g.1 g.2⟩

def track (guard test : Bool) : Bool → List Bool → List Bool → List Bool → Nat → Nat → Prop
 | f, [], [], [], x, z1 => f=false ∧ x=z1
 | f, hit::hs, b1::bs, r::rs, x, z1 =>
   let q := r ^^ f
   (guard = true → 0 < x) ∧ under x q = (test && hit) ∧
   (hit = true → (b1 ^^ f) = false) ∧
   track guard test (f ^^ hit) hs bs rs (adjust x q) z1
 | _, _, _, _, _, _ => False

namespace Plan
variable {α : Type} [DecidableEq α] (P : Plan α)
def Here (t : Int) (f : Bool) (x : File α) (w : Word) : Prop :=
  ∃ v, Fits P.board t x 0 P.keys.items v ∧ w = cut (P.stream (t-1) ^^ f) v

def Runs (t t' : Int) (x z1 : File α) :=
  ∀ w, P.Here t false x w → ∃ v, P.Here t' false z1 v ∧ Goes w v

theorem Runs.thenRun {P : Plan α} {s t u x xv z1}
    (a : P.Runs s t x xv) (b : P.Runs t u xv z1) : P.Runs s u x z1 := by
  intro w hw
  obtain ⟨v,hv,h⟩ := a w hw
  obtain ⟨y1,hy,g⟩ := b v hv
  exact ⟨_,hy,h.trans g⟩

theorem mark_gap : P.board.gap P.mark = 7 := by simp [board,P.first]

theorem run_track (t : Int) (n : Nat) (j : α) (hits : List Bool) (x z1 : File α)
    (hn : 0 < n) (ck : ∀ i, track (decide (i=P.mark)) (decide (i=j)) false hits
      (slice P.stream t n) (slice P.stream (t-8*P.D i) n) (x i) (z1 i)) :
    P.Runs t (t+n) x z1 := by
  suffices ∀ f w, (∀ i, track (decide (i=P.mark)) (decide (i=j)) f hits
      (slice P.stream t n) (slice P.stream (t-8*P.D i) n) (x i) (z1 i)) →
      P.Here t f x w → ∃ v, P.Here (t+n) false z1 v ∧ Walk quietWord w v ∧ (0<n → Goes w v) by
    intro w hw
    obtain ⟨v,hv,_,g⟩ := this false w ck hw
    exact ⟨_,hv,g hn⟩
  clear ck hn
  induction n generalizing t x hits with
  | zero =>
    intro f w h hw
    cases hits with
    | cons => exact False.elim (h j)
    | nil =>
      have he : x = z1 := funext fun i => (h i).2
      have hf : f = false := (h j).1
      subst x f
      exact ⟨w,by simpa using hw,.refl _,by simp⟩
  | succ n ih =>
    intro f w h hw
    cases hits with
    | nil => exact False.elim (h j)
    | cons hit hs =>
      obtain ⟨v,hv,rfl⟩ := hw
      let p := P.stream t ^^ f
      let r := fun i => sign P.board t p i
      let x1 := fun i => adjust (x i) (r i)
      have he (i) : under (x i) (r i) = (decide (i=j) && hit) := by
        unfold r p; rw [P.sign_eq]; exact (h i).2.1
      have hp : hit = true → p=false := (h j).2.2.1
      have lim : ∀ i ∈ P.keys.items, under (x i) (r i) = true → p=false ∧ p=false := by
        intro i _ h1
        simp [he] at h1
        exact ⟨hp h1.2,hp h1.2⟩
      have uniq : ∀ i ∈ P.keys.items, ∀ l ∈ P.keys.items, under (x i) (r i) = true →
          under (x l) (r l) = true → i=l := by
        intro i _ l _ a1 a2
        simp [he] at a1 a2; exact a1.1.trans a2.1.symm
      have anyHit : P.keys.items.any (fun i => under (x i) (r i)) = hit := by
        cases eq : hit
        · simp [List.any_eq_false,he,eq]
        · exact List.any_eq_true.mpr ⟨j,P.keys.complete _,by simp [he,eq]⟩
      obtain ⟨v1,hv1,tr⟩ := hv.live p p x1 P.keys.unique (by cases p <;> rfl)
        (fun _ _ => rfl) lim uniq
      unfold r at anyHit
      rw [anyHit,show lane P.board.g t p P.board.len = p from P.last _ _,
        show lane P.board.g t p 0 = (P.stream (t-1) ^^ f) from lane_zero ..] at tr
      rw [P.order] at hv
      have quiet : quietWord (cut (P.stream (t-1) ^^ f) v) := by
        unfold quietWord
        rw [readout hv,readValue]
        dsimp only
        split
        · next h1 =>
          have hx : 0 < x P.mark := (h P.mark).1 (by simp)
          have h2 := congrArg Nat.log2 (show 2^(x P.mark+3) = 2^3 from h1.1)
          simp only [Nat.log2_two_pow] at h2; omega
        · rfl
      have m := physical tr (hv.front (by rw [P.mark_gap]; decide)) (clean_off hv.clean)
      have h1 : P.Here (t+1) (f ^^ hit) x1 (cut (p ^^ hit) v1) :=
        ⟨_,hv1,by simp [p]⟩
      obtain ⟨w1,hw1,wa,_⟩ := ih (t+1) hs x1 (f ^^ hit) _ (fun i => by
        rw [show t+1-8*(P.D i:Int) = t-8*(P.D i:Int)+1 by omega]
        unfold x1 r p; rw [P.sign_eq]; exact (h i).2.2.2) h1
      obtain ⟨w2,h2,h3⟩ := m
      have gg : Goes (cut (P.stream (t-1) ^^ f) v) w1 := ⟨quiet,_,h2,h3.trans wa⟩
      exact ⟨w1,by rw [show t+↑(n+1:Nat) = t+1+↑n by omega]; exact hw1,gg.walk,fun _ => gg⟩
end Plan
end Tag10
