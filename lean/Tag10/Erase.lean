module

public import Tag10.Layout

@[expose] public section

namespace Tag10
open Ten Ten.Letter

variable {n : Nat} {w : Word}
theorem Ash.clean (h : Ash n w) : Tag10.clean w ∧ A ∉ w := by
  induction h with
  | nil => exact ⟨rfl,by simp⟩
  | cons q _ ih =>
    refine ⟨clean_cat (by cases q <;> rfl) ih.1,?_⟩
    cases q <;> simp [bit,List.replicate_succ,ih.2]

theorem Ash.one (h : Ash n w) (u : Bool) : F u w = List.replicate n e := by
  induction h generalizing u with
  | nil => cases u <;> rfl
  | cons q _ ih =>
    rw [splitF,ih,List.replicate_succ]
    cases u <;> cases q <;> rfl

theorem Ash.gone (h : Ash n w) (u : Bool) (odd : n%2=1) (he : exitBit u w = true) :
    Triple u true false w true false false [] := by
  have hp : exitBit true (List.replicate n e) = false ∧ F true (List.replicate n e) = [] := by
    clear h he
    have eq : n = 2*(n/2)+1 := by omega
    rw [eq]
    generalize n/2 = m
    induction m with
    | zero => exact ⟨rfl,rfl⟩
    | succ m ih =>
      rw [show 2*(m+1)+1 = (2*m+1)+1+1 by omega,List.replicate_succ,List.replicate_succ]
      rw [consF, consF]; exact ih
  constructor <;> simp only [he,h.one,hp.1,hp.2] <;> rfl

theorem Ash.finish (h : Ash 7 w) (even : exitBit false w = false) : Walk quietWord w [e] := by
  have hs : Start w := by
    have hh := h.clean
    cases h with
    | cons _ _ => exact ⟨z,z,_,rfl,by decide,.inr hh.2⟩
  obtain ⟨v,step1,p⟩ := hs.go
  rw [even,h.one] at p
  exact .push (plain h.clean.2 false) step1 (p.trans
    (.push rfl rfl (.push rfl rfl (.push rfl rfl (.refl _)))))

variable {α : Type} {B : Board α} {t : Int} {x : File α} {a1 o : α} {xs : List α}

theorem wipe (h : Fits B t x 0 (a1::o::xs) w)
    (gap : B.gap a1 = 7) (ev : B.len % 2 = 0) (size : 7 < B.len)
    (last : ∀ t p, lane B.g t p B.len = p)
    (first : lane B.g t true 7 = true)
    (up : ∀ j ∈ o::xs, sign B t true j = false)
    (sync : lane B.g (t+1) true 0 = false)
    (even : lane B.g (t+1+1) false 0 = lane B.g (t+1+1) false 7)
    (zero : x a1 = 0) :
    Move quietWord (cut (lane B.g t true 0) w) [e] := by
  have front := h.front (by omega)
  have cl := clean_off h.clean
  cases h with
  | @next _ _ _ c r lt ch rest =>
    rw [gap] at ch rest
    obtain ⟨v,hv,tr⟩ := ch.live true true rfl
    obtain ⟨s,hs,ts,par⟩ := rest.wipe up
    rw [first] at tr ts
    simp only [last] at ts par
    have hc : Triple true true true (counter (x a1)) true true false [] := by
      rw [zero]; exact hit true true
    have m1 := physical (tr.cat (hc.cat ts)) front cl
    change Move _ _ (v++s) at m1
    obtain ⟨v2,hv2,tr2,par2⟩ := hv.wipe
    have m2 := physical (tr2.cat (hs.gone _ (by omega) (par true)))
        (hv.front (by decide) _) (clean_off (clean_cat hv.clean hs.clean.1))
    rw [sync,List.append_nil] at m2
    change Move _ (v++s) v2 at m2
    have hq : quietWord (v++s) := by
      have no : a ∉ v++s := by
        have no1 : ∀ {g t i j u}, Chain g t i j u → a ∉ u := by
          intro g t i j u ht
          induction ht with
          | nil => simp
          | cons b1 _ _ ih => simp [cell,C,prod,List.mem_replicate,ih]
        have no2 : ∀ {n u}, Ash n u → a ∉ u := by
          intro n u hu
          induction hu with
          | nil => simp
          | cons _ _ ih => simp [List.mem_replicate,ih]
        simp [no1 hv,no2 hs]
      have sc : ∀ u, a ∉ u → scan 0 u = [] := by
        intro u
        induction u with
        | nil => intro; rfl
        | cons c u ih => cases c <;> simp [scan] <;> exact ih
      simp [quietWord,decode,sc _ no]
    have e2 := par2 false
    have ff : exitBit false v2 = false := by
      have flip (v : Word) (p : Bool) : exitBit (!p) v = !(exitBit p v) := by
        induction v generalizing p with
        | nil => rfl
        | cons _ _ ih => exact ih _
      rw [← even] at e2
      cases he : lane B.g (t+1+1) false 0 <;> rw [he] at e2
      · exact e2
      · change exitBit (!true) v2 = _
        rw [flip,e2]; rfl
    obtain ⟨z1,hz,hp⟩ := m1.join hq m2
    exact ⟨_,hz,hp.trans (hv2.finish ff)⟩
end Tag10
