module
public import Tag7.Region

@[expose] public section
namespace Tag7.Book
open Slot Grid Tape

theorem off_tap {r j : Nat} {z : Int} (on : z=0 ∨ z=4*U r)
    {l : Int} (lo : U j≤l) (hi : l≤3*U j) :
    ¬ (z-l=0 ∨ z-l=4*U r) := by
  have := pos r
  have := pos j
  rcases Nat.lt_trichotomy j r with lt|eq|lt
  · have := sep lt;omega
  · subst j;omega
  · have := sep lt;omega

variable (P : Book) (f : Int → Bool)

theorem region (k : Nat) : 0≤P.start k := by unfold start;omega

theorem bound {k : Nat} (hk : k<P.stages) : P.start k+span P.N ≤ ↑P.slots := by
  rw [←P.advance,start,slots]
  exact Int.ofNat_le.mpr (Nat.mul_le_mul_left _ hk)

theorem before {k : Nat} (hk : k<P.endIndex) : P.start k+span P.N ≤ P.finish := by
  have h : P.start (k+1) ≤ P.start P.endIndex :=
    Int.ofNat_le.mpr (Nat.mul_le_mul_left (span P.N) hk)
  have := span_pos P.N
  rw [←P.advance,←P.final_slot];omega

theorem sp : (span P.N:Int)=2*U P.N := by unfold span U;omega

theorem gate_frame {k i j : Nat} (hk : k<P.stages) (hi : i<span P.N)
    (hj : j<P.N) {g : Gate} (task : P.task k=.gate g) :
    GateFrame P.N (P.panel f (P.start k+i) j) g j (rel P.N i) := by
  have := sep hj;have := pos j;have := pos g.row
  have eq (h : 0≤rel P.N i) := P.interior f hk (i:=i) (by omega) hj (by unfold rel at h;omega)
  refine ⟨P.plain f hk hi hj (by rw [task];rfl),?_,?_,?_⟩
  · intro on
    rw [eq (by omega)]
    simp only [task,buildWindow,Active,decide_eq_true_eq,decide_eq_false_iff_not]
    unfold rel at on
    refine ⟨on,?_,?_,?_⟩
    · rw [show (i:Int)-U j-U P.N=i-U P.N-U j by omega];exact off_tap on (j:=j) (by omega) (by omega)
    · rw [show (i:Int)-2*U j-U P.N=i-U P.N-2*U j by omega];exact off_tap on (j:=j) (by omega) (by omega)
    · rw [show (i:Int)-3*U j-U P.N=i-U P.N-3*U j by omega];exact off_tap on (j:=j) (by omega) (by omega)
  · intro a b
    simp only [panel,collect,P.win_here f hk (i:=i) (by omega) (by omega),task,buildWindow]
    exact decide_eq_false (not_or_intro a b)
  · intro a _
    rw [eq a]
    simp only [task,buildWindow,rel,
      show (i:Int)-U j-U P.N=i-U P.N-U j by omega,
      show (i:Int)-2*U j-U P.N=i-U P.N-2*U j by omega,
      show (i:Int)-3*U j-U P.N=i-U P.N-3*U j by omega]
    exact ⟨trivial,rfl⟩

theorem end_panel {j : Nat} (hj : j<P.N) :
    Panel.EndSlot (P.panel f P.finish j) j := by
  have := pos j;have := sep hj;have := P.sp
  have e : P.finish=P.start P.endIndex+↑(span P.N-1:Nat) := by rw [← P.final_slot];omega
  rw [e]
  refine ⟨?_,P.plain f P.final_lt (by omega) hj (by rw [P.final_task];rfl),?_,?_⟩
  all_goals
    rw [P.interior f P.final_lt (by omega) hj (by omega)]
    simp only [P.final_task,buildWindow,show (↑(span P.N-1:Nat):Int)=(span P.N:Int)-1 by omega]
  · simp [Active];omega
  · exact (congrArg (final P.N) (Int.sub_self _)).trans (final_at _)
  · rw [←final_request hj]
    simp only [
      show (span P.N:Int)-1-U j-(span P.N-1)=0-U j by omega,
      show (span P.N:Int)-1-2*U j-(span P.N-1)=0-2*U j by omega,
      show (span P.N:Int)-1-3*U j-(span P.N-1)=0-3*U j by omega]
    rfl

end Tag7.Book
