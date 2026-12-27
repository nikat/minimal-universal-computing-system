module

public import Tag9.Erase

@[expose] public section

namespace Tag9
open Nine Nine.Letter

theorem scan_absent {v : Word} (no : A ∉ v) (m : Nat) : scan m v = [] := by
  induction v generalizing m with
  | nil => rfl
  | cons c v ih =>
    simp at no
    cases c <;> simp_all [scan]

variable {g : Mask} {t : Int} {J K L n : Nat} {v r s : Word}

-- The surviving prefix is followed by two groups of residues, with the
-- output data between them. The first group has even size, the last odd.
theorem cleanup (ch : Chain g t 0 J v) (left : Ash (K-J) r)
    (right : Ash (L-K) s) (odd : J%2=1) (lk : (K-J)%2=0) (rk : (L-K)%2=1)
    (front : 1 < J) (pos : 3 ≤ n)
    (start : lane g t true 0 = false)
    (ep : exitBit (lane g t true J) r = lane g t true K)
    (es : exitBit (lane g t true K) s = true)
    (equal : lane g (t+1) false 0 = lane g (t+1) false J) :
    Walk quietWord (v ++ (r ++ (block n ++ s))) [b] := by
  have silent : quietWord (v ++ (r ++ (block n ++ s))) := by
    have no : A ∉ r ++ (block n ++ s) := by simp [left.clean.2,right.clean.2,block,tiles_plain]
    have sc := ch.sep (by omega) false 0 (r ++ (block n ++ s))
    simp [cut,scan_absent no] at sc
    simp [quietWord,decode,sc]
  obtain ⟨z1,ash,tr,par⟩ := ch.wipe
  rw [start] at tr
  have tl := left.erase (lane g t true J)
  have ts := right.erase (lane g t true K)
  rw [ep,lk] at tl
  rw [es,rk] at ts
  let q := lane g t true K
  let m := shift n q
  have hm : 0 < m := by unfold m shift; split <;> omega
  have data := update q true n (by omega)
  have td : Triple q true false (block n) q true false (F false (block m)) := by
    refine ⟨data.first,data.second,?_,?_⟩
    · rw [data.result]; exact evenTiles _ _
    · rw [data.result]
  have all := tr.cat (tl.cat (td.cat ts))
  simp only [List.nil_append,List.append_nil] at all
  have cl := clean_off (clean_cat ch.clean
    (clean_cat left.clean.1 (clean_cat (tiles_clean (2^n)) right.clean.1)))
  obtain ⟨_,st,walk⟩ := physical all (ch.front front _) ⟨cl.1,cl.2.1⟩
  have ev : exitBit false z1 = false := by
    specialize par false
    rw [← equal] at par
    cases e0 : lane g (t+1) false 0 <;> rw [e0] at par
    · exact par
    · change exitBit (!true) z1 = _
      rw [exit_flip,par]; rfl
  exact .push silent st (walk.trans (ash.finish odd ev m hm))

end Tag9
