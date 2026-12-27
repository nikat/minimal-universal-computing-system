module

public import Tag9.Loops

@[expose] public section

namespace Tag9.While

def distribute (i j k : Nat) : Cmd :=
  .loop i (.seq (.dec i) (.seq (.inc j) (.inc k)))

theorem distributed {i j k : Nat} (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) (x : Store) :
    ∃ y, Exec (distribute i j k) x y ∧ y i = 0 ∧ y j = x j + x i ∧
      y k = x k + x i ∧ ∀ u, u ≠ i → u ≠ j → u ≠ k → y u = x u := by
  generalize h : x i = n
  induction n generalizing x with
  | zero => exact ⟨x,.exit h,h,rfl,rfl,fun _ _ _ _ => rfl⟩
  | succ n ih =>
    let z := up (up (down x i) j) k
    have zi : z i = n := by simp [z,up,down,put,a,b,h]
    have zj : z j = x j + 1 := by simp [z,up,down,put,c,Ne.symm a]
    have zk : z k = x k + 1 := by simp [z,up,down,put,Ne.symm c,Ne.symm b]
    obtain ⟨y,run,hi,hj,hk,away⟩ := ih z zi
    refine ⟨y,.more (by omega) (.seq .dec (.seq .inc .inc)) run,hi,by omega,by omega,?_⟩
    intro u ui uj uk
    rw [away u ui uj uk]
    simp [z,up,down,put,ui,uj,uk]

/-- Copy one register without disturbing the source. Two scratch registers
starting at t are available. Their initial values are unrestricted. -/
def copy (i j t : Nat) : Cmd :=
  .seq (erase j) (.seq (erase t) (.seq (distribute i j t) (distribute t i (t+1))))

theorem copied {i j t : Nat} (ne : i ≠ j) (a : i < t) (b : j < t) (x : Store) :
    ∃ y, Exec (copy i j t) x y ∧ y j = x i ∧ ∀ u, u < t → u ≠ j → y u = x u := by
  let m := put (put x j 0) t 0
  obtain ⟨w,f,wi,wj,wt,wr⟩ := distributed ne (Nat.ne_of_lt a) (Nat.ne_of_lt b) m
  obtain ⟨y,g,_,yi,_,yr⟩ := distributed (i:=t) (j:=i) (k:=t+1)
    (by omega) (by omega) (by omega) w
  refine ⟨y,.seq (erased j x) (.seq (erased t _) (.seq f g)),?_,?_⟩
  · rw [yr j (by omega) (by omega) (by omega),wj]
    simp [m,put,ne,Nat.ne_of_lt a,Nat.ne_of_lt b]
  · intro u h hj
    by_cases ui : u = i
    · subst u
      rw [yi,wi,wt]
      simp [m,put,ne,Nat.ne_of_lt a]
    · rw [yr u (by omega) ui (by omega),wr u ui hj (by omega)]
      simp [m,put,hj,Nat.ne_of_lt h]

end Tag9.While
