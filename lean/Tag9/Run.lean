module

public import Tag9.Layout

@[expose] public section

namespace Tag9
open Nine

def Goes (w v : Word) := quietWord w ∧ Move quietWord w v

theorem Goes.walk {w v} (h : Goes w v) : Walk quietWord w v := by
  obtain ⟨hq,_,hs,hr⟩ := h; exact .push hq hs hr

theorem Goes.trans {w v r} (h : Goes w v) (g : Goes v r) : Goes w r :=
  ⟨h.1,h.2.join g.1 g.2⟩

-- The first and second components select the controls of A and B, respectively.
abbrev Tick := Bool × Bool
def time (t : Nat) : Int := 2*t

def samples (f : Nat → Tick) (t : Nat) : Nat → List Tick
  | 0 => []
  | n+1 => f t :: samples f (t+1) n

theorem samples_add (f : Nat → Tick) (t a b : Nat) :
    samples f t (a+b) = samples f t a ++ samples f (t+a) b := by
  induction a generalizing t with
  | zero => simp [samples]
  | succ a ih =>
    rw [Nat.succ_add,samples,samples,ih,show t+1+a=t+(a+1) by omega]
    rfl

def low (n : Nat) (q p : Bool) := shift (shift n q) p

def advance (n : Nat) (q p s : Bool) :=
  if p=s then shift (low n q p) s else shift n q

theorem advance_eq {n q p s} (hm : 0 < shift n q) :
    advance n q p s = shift (low n q p) s := by
  unfold advance low
  split
  · rfl
  · next h =>
    generalize shift n q = m at *
    cases p <;> cases s <;> simp_all [shift] <;> omega

def Valid (test hit : Bool) (n : Nat) (q p s : Bool) :=
  (test = false → 2 ≤ n) ∧ 0 < n ∧ 0 < shift n q ∧
  (low n q p = 0 ↔ test = true ∧ hit = true) ∧
  (low n q p = 0 → s = false)

def Track (test : Bool) : Bool → List Bool → List Tick → List Tick → Nat → Nat → Prop
  | f, [], [], [], n, m => f = false ∧ n = m
  | f, h::hs, c::cs, r::rs, n, m =>
    let q := r.1 ^^ f
    let p := c.1 ^^ f
    let s := c.2 ^^ f
    Valid test h n q p s ∧ Track test (f ^^ h) hs cs rs (advance n q p s) m
  | _, _, _, _, _, _ => False

variable {α : Type} [DecidableEq α] {B : Board α}

namespace Board

def signal (B : Board α) (o : Option α) (t : Nat) : Tick :=
  let a := B.g (time t)
  let b := B.g (time t+1)
  match o with
  | none => (a,b)
  | some i => (lane B.g (time t) a (B.gap i),lane B.g (time t+1) b (B.gap i))

def Here (B : Board α) (t : Nat) (f : Bool) (x : File α) (w : Word) : Prop :=
  ∃ v, B.Fits (time t) x v ∧ w = cut (B.g (time t-1) ^^ f) v

def Runs (B : Board α) (t u : Nat) (x y : File α) :=
  ∀ w, B.Here t false x w → ∃ v, B.Here u false y v ∧ Goes w v

omit [DecidableEq α] in
theorem Runs.thenRun {t u v x y z} (a : B.Runs t u x y) (b : B.Runs u v y z) :
    B.Runs t v x z := by
  intro w hw
  obtain ⟨_,hv,h1⟩ := a w hw
  obtain ⟨_,hz,h2⟩ := b _ hv
  exact ⟨_,hz,h1.trans h2⟩

theorem plan {t : Int} {x : File α} {j : α} {p s hit : Bool}
    (ok : ∀ i, Valid (decide (i=j)) hit (x i) (lane B.g t p (B.gap i)) p s) :
    Plan B.g t p s s (B.regs x B.keys.items) (s ^^ hit)
      (B.regs (fun i => advance (x i) (lane B.g t p (B.gap i)) p s) B.keys.items) := by
  let q := fun i => lane B.g t p (B.gap i)
  have aux (xs : List α) (k : Bool) (nd : xs.Nodup) (live : kill s k = false) :
      Plan B.g t p s k (B.regs x xs) (k ^^ (decide (j ∈ xs) && hit))
        (B.regs (fun i => advance (x i) (q i) p s) xs) := by
    induction xs generalizing k with
    | nil => simpa [regs] using (Plan.done (g:=B.g) (t:=t) (p:=p) live)
    | cons i xs ih =>
      rw [List.nodup_cons] at nd
      obtain ⟨_,hn,hm,he,hs⟩ := ok i
      have hl : kill s (if low (x i) (q i) p = 0 then !k else k) = false := by
        split
        · next h => rw [hs h]; rfl
        · exact live
      have h := ih _ nd.2 hl
      have bit : (k ^^ (decide (j ∈ i::xs) && hit)) =
          ((if low (x i) (q i) p = 0 then !k else k) ^^ (decide (j ∈ xs) && hit)) := by
        unfold q
        by_cases eq : i=j
        · subst i; cases hit <;> simp [he,nd.1]
        · simp [he,eq,Ne.symm eq]
      rw [bit]
      simp only [regs,List.map_cons] at *
      have eq : advance (x i) (q i) p s = shift (low (x i) (q i) p) s := advance_eq hm
      rw [eq]
      exact .more live hn hm hs h
  simpa [B.keys.complete,q] using aux B.keys.items s B.keys.unique (by cases s <;> rfl)

theorem run_track (B : Board α) (t n : Nat) (j : α) (hits : List Bool) (x z1 : File α)
    (hn : 0 < n) (ck : ∀ i, Track (decide (i=j)) false hits
      (samples (B.signal none) t n) (samples (B.signal (some i)) t n) (x i) (z1 i)) :
    B.Runs t (t+n) x z1 := by
  suffices ∀ f w, (∀ i, Track (decide (i=j)) f hits
      (samples (B.signal none) t n) (samples (B.signal (some i)) t n) (x i) (z1 i)) →
      B.Here t f x w → ∃ v, B.Here (t+n) false z1 v ∧ Walk quietWord w v ∧ (0<n → Goes w v) by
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
      exact ⟨w,hw,.refl _,by simp⟩
  | succ n ih =>
    intro f w h hw
    cases hits with
    | nil => exact False.elim (h j)
    | cons hit hs =>
      obtain ⟨v,hv,rfl⟩ := hw
      let p := B.g (time t) ^^ f
      let s := B.g (time t+1) ^^ f
      let q := fun i => lane B.g (time t) p (B.gap i)
      let x1 := fun i => advance (x i) (q i) p s
      have sign (i) : q i = ((B.signal (some i) t).1 ^^ f) := by
        simp [q,p,signal,lane,Bool.xor_comm]
      have ok (i) : Valid (decide (i=j)) hit (x i) (q i) p s := by
        rw [sign]; exact (h i).1
      have safe : Safe x := ⟨j,fun i ne => (ok i).1 (by simp [ne])⟩
      have beginB : lane B.g (time t+1) s 0 = p := by
        unfold p s; rw [lane_zero,Int.add_sub_cancel]
      have cl : clean v := Layout.clean hv
      obtain ⟨v1,hv1,m⟩ := execute hv (plan (B:=B) ok) (B.last ..) (B.last ..) beginB
        hv.front (clean_off cl)
      rw [show lane B.g (time t) p 0 = (B.g (time t-1) ^^ f) from lane_zero ..] at m
      have h1 : B.Here (t+1) (f ^^ hit) x1 (cut (s ^^ hit) v1) := by
        rw [Here,show time (t+1) = time t + 2 by unfold time; omega]
        exact ⟨_,hv1,by simp [s,show time t + 2 - 1 = time t + 1 by omega]⟩
      obtain ⟨w1,hw1,wa,_⟩ := ih (t+1) hs x1 (f ^^ hit) _ (fun i => by
        unfold x1; rw [sign]; exact (h i).2) h1
      obtain ⟨w2,h2,h3⟩ := m
      have gg : Goes (cut (B.g (time t-1) ^^ f) v) w1 :=
        ⟨hv.silent safe _,_,h2,h3.trans wa⟩
      exact ⟨w1,by rw [show t+(n+1) = t+1+n by omega]; exact hw1,gg.walk,fun _ => gg⟩
end Board
end Tag9
