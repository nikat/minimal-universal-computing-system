module
public import Tag7.Safety

@[expose] public section
namespace Tag7
open Seven Seven.Letter

def Bare (w : Word) := D ∉ w ∧ d ∉ w ∧ G ∉ w

theorem Bare.proj {w} (h : Bare w) (q : Bool) : Bare (F q w) := by
  refine ⟨avoids G D ?_ _ _ h.2.2,avoids D d ?_ _ _ h.1,avoids d G ?_ _ _ h.2.1⟩
  all_goals intro c;cases c <;> decide

theorem bare_tiles (n) : Bare (tiles n) := by
  induction n <;> simp_all [Bare,tiles,W,prod]

theorem bare_block (n) : Bare (block n) := bare_tiles _

theorem tiles_size (n) : (tiles n).length=10*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tiles,List.length_append,ih,show W.length=10 by rfl];omega

theorem tile_lower (n) (q : Bool) : n ≤ (F q (tiles n)).length := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [tiles,splitF,List.length_append,show exitBit q W=q by cases q <;> rfl]
    have hn : 0 < (F q W).length := by cases q <;> decide
    omega

theorem back_update (q p : Bool) (n : Nat) (hn : 0 < n) :
    Two q p (block n) (block (shift n (!q))) := by simpa using update (!q) p n hn

theorem even_mid (n : Nat) (hn : 0 < n) (q p : Bool) :
    exitBit p (F q (block n)) = p := (back_update q p n hn).second

/-- A large output register, at either of its sweep phases. The lower
bound counts tiles before projection in the second phase. -/
inductive Cargo : Bool → Nat → Word → Prop
 | tiles {r n} (h : r ≤ n) : Cargo true r (block n)
 | mid {r n} (q : Bool) (h : r ≤ n) : Cargo false r (F q (block n))

namespace Cargo
variable {v : Word} {z' : Bool} {r : Nat}

theorem bare (h : Cargo z' r v) : Bare v := by
  cases h with
  | tiles => exact bare_block _
  | mid => exact (bare_block _).proj _

theorem runOnce (h : Cargo z' (r+1) v) (q : Bool) :
    exitBit q v=q ∧ Cargo (!z') r (F q v) := by
  cases h with
  | tiles hn => exact ⟨evenTiles _ _,.mid q (by omega)⟩
  | @mid _ n p hn =>
    have up := back_update p q n (by omega)
    rw [up.result]
    exact ⟨up.second,.tiles (by unfold shift;split <;> omega)⟩

theorem pass (h : Cargo z' (r+3) v) (q p k : Bool) :
    ∃ out, Triple q p k v q p k out ∧ Cargo (!z') r out := by
  obtain ⟨h1,v1⟩ := h.runOnce q
  obtain ⟨h2,v2⟩ := v1.runOnce p
  obtain ⟨h3,v3⟩ := v2.runOnce k
  exact ⟨_,⟨h1,h2,h3,rfl⟩,by simpa using v3⟩

end Cargo

theorem early_tiles {n} (hn : 0<n) (q : Bool) : Early q (tiles n) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [tiles]
    apply Early.append
    cases q <;> unfold Early <;> decide

theorem early_block (n) (q) : Early q (block n) := early_tiles (Nat.two_pow_pos _) _

theorem early_mid {n : Nat} (hn : 0<n) (q) : Early false (F q (block n)) := by
  have h : 2 ≤ 2^n := Nat.pow_le_pow_right (n:=2) (i:=1) (by decide) hn
  rw [block, show 2^n=2^n-2+2 by omega,tiles,tiles,← List.append_assoc,splitF]
  apply Early.append
  cases q <;> unfold Early <;> decide

theorem drain (n : Nat) : Walk quietWord (block n) [b] := by
  induction n with
  | zero =>
    have h := sweep (between (bare_block 0).1) (early_block 0 false)
    exact h.walk
  | succ n ih =>
    have u := back_update false false (n+1) (by omega)
    have h := sweep (between (bare_block _).1) (early_block (n+1) false)
    have j := sweep (between ((bare_block _).proj _).1) (early_mid (Nat.succ_pos n) false)
    rw [u.first] at h
    rw [u.second,u.result] at j
    exact (h.trans j).walk.trans ih

theorem finalDrain (n : Nat) (hn : 0 < n) :
    Walk quietWord (cut true (block n ++ [e])) [b] := by
  have u := back_update true false n hn
  have off : D ∉ block n ++ [e] := by simp [(bare_block n).1]
  have h := sweep (between off) ((early_block n true).append _)
  have j := sweep (between ((bare_block _).proj _).1) (early_mid hn true)
  rw [exit_append,splitF,u.first,show exitBit true [e]=false by rfl,show F true [e]=[] by rfl,
      List.append_nil] at h
  rw [u.second,u.result] at j
  exact (h.trans j).walk.trans (drain _)

end Tag7
