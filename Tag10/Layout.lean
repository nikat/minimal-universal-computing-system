module

public import Tag10.Blocks

@[expose] public section

namespace Tag10
open Ten Ten.Letter

structure Board (α : Type) where
  g : Mask
  gap : α → Nat
  len : Nat

variable {α : Type} {B : Board α} {t : Int} {i : Nat} {w : Word}
    {xs : List α} {x : File α}

inductive Fits (B : Board α) (t : Int) (x : File α) : Nat → List α → Word → Prop
 | last {i : Nat} {w : Word} (lt : i < B.len) (c : Chain B.g t i B.len w) : Fits B t x i [] w
 | next {i : Nat} {j : α} {js : List α} {c w : Word} (lt : i < B.gap j) (ch : Chain B.g t i (B.gap j) c)
    (rest : Fits B t x (B.gap j) js w) :
    Fits B t x i (j::js) (c ++ (counter (x j) ++ w))

def clean (w : Word) := w.any banned = false

theorem clean_cat {w r} (h : clean w) (g : clean r) : clean (w ++ r) := by
  simp_all [clean,List.any_append]

theorem clean_off {w} (h : clean w) : d ∉ w ∧ G ∉ w := by
  constructor <;> intro bad <;> have v : w.any banned = true := List.any_eq_true.mpr ⟨_,bad,rfl⟩
    <;> exact Bool.noConfusion ((show w.any banned = false from h).symm.trans v)

theorem Chain.clean {g j} (h : Chain g t i j w) : Tag10.clean w := by
  induction h with
  | nil => rfl
  | cons b1 hp _ ih => exact clean_cat (by clear hp; unfold Tag10.clean; revert b1; decide) ih

theorem counter_text (n : Nat) : clean (counter n) ∧
    ∀ j r, scan j (counter n ++ r) = scan (j+2^(n+3)) r := by
  have h : ∀ k, clean (tiles k) ∧ ∀ j r, scan j (tiles k ++ r) = scan (j+k*8) r := by
    intro k
    induction k with
    | zero => exact ⟨rfl,fun _ _ => rfl⟩
    | succ k ih =>
      refine ⟨clean_cat (w:=W) rfl ih.1,fun j r => ?_⟩
      rw [tiles,List.append_assoc]
      change scan (j+8) (tiles k ++ r) = _
      rw [ih.2,show j+8+k*8 = j+(k+1)*8 by omega]
  rw [Nat.pow_add]; exact h _

theorem Fits.clean (h : Fits B t x i xs w) : Tag10.clean w := by
  induction h with
  | last _ c => exact c.clean
  | next _ c _ ih => exact clean_cat c.clean (clean_cat (counter_text _).1 ih)

theorem Chain.front {g j} (h : Chain g t i j w) (lt : i+1 < j) (r : Word) : Front (w++r) := by
  cases h with
  | nil => omega
  | cons b1 _ tail =>
    cases tail with
    | nil => omega
    | @cons _ _ a2 b2 _ _ => exact ⟨b1,b2,a2 ++ r,by simp [List.append_assoc]⟩

theorem Fits.front {a1} (h : Fits B t x 0 (a1::xs) w) (lt : 1 < B.gap a1) : Front w := by
  cases h with
  | next _ c _ => exact c.front lt _

theorem Chain.sep {g j} (h : Chain g t i j w) (lt : i < j) (u : Bool) (n : Nat) (r : Word) :
    scan n (cut u (w++r)) = (if n=0 then [] else [n]) ++ scan 0 r := by
  induction h generalizing n u with
  | nil => omega
  | @cons i j w h hp tail ih =>
    rw [List.append_assoc]
    have hd : scan n (cut u (cell h.val ++ (w++r))) =
        (if n=0 then [] else [n]) ++ scan 0 (w++r) := by
      clear hp; revert h; cases u <;> intro h
      all_goals obtain ⟨_|_|_|v,hv⟩ := h <;> first | rfl | omega
    rw [hd]
    by_cases eq : i+1=j
    · subst j; cases tail with
      | nil => rfl
      | cons _ _ hc =>
        have mono : ∀ {g t i j w}, Chain g t i j w → i ≤ j := by
          intro g t i j w h; induction h <;> omega
        have := mono hc; omega
    · exact congrArg (_ ++ ·) (ih (by omega) false 0)

theorem Fits.sep (h : Fits B t x i xs w) (n : Nat) :
    ∃ s, scan n w = (if n=0 then [] else [n]) ++ s := by
  cases h with
  | last lt c => exact ⟨_,by simpa [cut] using c.sep lt false n []⟩
  | next lt c _ => exact ⟨_,c.sep lt false n _⟩

theorem readout {j o} (h : Fits B t x 0 (j::o::xs) w) (u : Bool) :
    decode (cut u w) = readValue (2^(x j+3)) (2^(x o+3)) := by
  have cl := h.clean
  cases h with
  | @next _ _ _ c w lt ch rest =>
    have head : (cut u (c ++ (counter (x j) ++ w))).head? = some A := by
      generalize B.gap j = m at lt ch
      cases ch with
      | nil => omega
      | cons _ _ _ => cases u <;> rfl
    have ok : (cut u (c ++ (counter (x j) ++ w))).any banned = false := by
      unfold clean at cl
      cases u
      · exact cl
      · generalize c ++ (counter (x j) ++ w) = v at cl ⊢; cases v with
        | nil => rfl
        | cons _ _ => simp_all [cut]
    unfold decode
    rw [ite_eq_left ⟨head,ok⟩,ch.sep lt u 0, (counter_text _).2]
    cases rest with
    | @next _ _ _ c2 w2 lt2 ch2 rest2 =>
      have sp := ch2.sep lt2 false (2^(x j+3)) (counter (x o) ++ w2)
      obtain ⟨s,hx⟩ := rest2.sep (2^(x o+3))
      simp only [cut,Bool.false_eq_true,↓reduceIte] at sp
      simp [sp,(counter_text _).2,hx]

def under (x : Nat) (q : Bool) := q && (x == 0)
def sign (B : Board α) (t : Int) (p : Bool) (j : α) := lane B.g t p (B.gap j)

theorem Fits.live (h : Fits B t x i xs w) (p k : Bool) (zv : File α) (nd : xs.Nodup)
    (ok : kill p k = false)
    (upd : ∀ j ∈ xs, zv j = adjust (x j) (sign B t p j))
    (safe : ∀ j ∈ xs, under (x j) (sign B t p j) = true → p = false ∧ k = false)
    (uniq : ∀ j ∈ xs, ∀ l ∈ xs, under (x j) (sign B t p j) = true →
      under (x l) (sign B t p l) = true → j=l) :
    ∃ v, Fits B (t+1) zv i xs v ∧
      Triple (lane B.g t p i) p k w (lane B.g t p B.len) p
        (k ^^ xs.any (fun j => under (x j) (sign B t p j))) v := by
  induction h generalizing k with
  | last lt c =>
    obtain ⟨v,hv,tr⟩ := c.live p k ok
    exact ⟨v,.last lt hv,by simpa using tr⟩
  | @next i j js c w lt ch _ ih =>
    obtain ⟨v,hv,tr⟩ := ch.live p k ok
    simp only [List.mem_cons,forall_eq_or_imp,List.nodup_cons] at nd upd safe uniq
    let b1 := under (x j) (sign B t p j)
    have ht : Triple (sign B t p j) p k (counter (x j)) (sign B t p j) p (k ^^ b1)
        (counter (zv j)) := by
      rw [upd.1]
      by_cases hb : b1 = true
      · have hp := safe.1 hb
        simp only [b1,under,Bool.and_eq_true,beq_iff_eq] at hb
        unfold b1; rw [hb.1,hb.2,hp.1,hp.2]
        exact hit false false
      · simp only [Bool.not_eq_true] at hb
        rw [hb,Bool.xor_false]
        exact update_counter _ _ _ _ ok (fun hq he => by simp [b1,under,hq,he] at hb)
    have ok' : kill p (k ^^ b1) = false := by
      cases h : b1
      · simpa using ok
      · rw [(safe.1 h).1]; rfl
    have safe' : ∀ l ∈ js, under (x l) (sign B t p l) = true → p=false ∧ (k ^^ b1)=false := by
      intro l hl hh
      have no : b1 ≠ true := fun h1 => nd.1 ((uniq.1.2 l hl h1 hh).symm ▸ hl)
      rw [Bool.not_eq_true _ |>.mp no,Bool.xor_false]
      exact safe.2 l hl hh
    obtain ⟨v2,h2,tr2⟩ := ih _ nd.2 ok' upd.2 safe' (fun l hl => (uniq.2 l hl).2)
    refine ⟨_,.next lt hv h2,?_⟩
    have hx := (tr.cat ht).cat tr2
    rw [List.append_assoc,Bool.xor_assoc] at hx
    simp only [List.any_cons]
    by_cases hb : b1=true
    · have none : js.any (fun l => under (x l) (sign B t p l)) = false := by
        apply Bool.eq_false_iff.mpr
        intro hh
        obtain ⟨l,hl,hu⟩ := List.any_eq_true.mp hh
        exact nd.1 ((uniq.1.2 l hl hb hu).symm ▸ hl)
      simpa only [List.append_assoc,b1,none,Bool.or_false,Bool.xor_false] using hx
    · simp only [Bool.not_eq_true] at hb
      unfold b1 at *
      simpa only [List.append_assoc,hb,Bool.false_or,Bool.false_xor] using hx

theorem Ash.cat {n m r} (h : Ash n w) (g : Ash m r) : Ash (n+m) (w++r) := by
  induction h with
  | nil => simpa using g
  | cons q _ ih => rw [Nat.succ_add,List.append_assoc]; exact .cons q ih

theorem Fits.wipe (h : Fits B t x i xs w) (up : ∀ j ∈ xs, sign B t true j = false) :
    ∃ v, Ash (B.len-i) v ∧ Triple (lane B.g t true i) true false w (lane B.g t true B.len) true false v ∧
      ∀ p, exitBit (lane B.g (t+1) p i) v = lane B.g (t+1) p B.len := by
  induction h with
  | last _ c => exact c.wipe
  | @next i j js c w lt ch rest ih =>
    obtain ⟨v,hv,tr,par⟩ := ch.wipe
    obtain ⟨r,hr,tr2,par2⟩ := ih (fun l hl => up l (by simp [hl]))
    have hc : Triple (lane B.g t true (B.gap j)) true false (counter (x j))
        (lane B.g t true (B.gap j)) true false [] := by
      rw [show lane B.g t true (B.gap j) = false from up j (by simp)]
      exact plus (2^(x j)) true false
    have le : B.gap j < B.len := by
      suffices ∀ {m l u}, Fits B t x m l u → m < B.len from this rest
      intro m l u hh; induction hh <;> omega
    refine ⟨v++r,?_,tr.cat (hc.cat tr2),fun p => by rw [exit_append,par,par2]⟩
    rw [show B.len-i = B.gap j-i+(B.len-B.gap j) by omega]
    exact hv.cat hr
end Tag10
