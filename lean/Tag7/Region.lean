module
public import Tag7.Book

@[expose] public section
namespace Tag7.Book
open Grid Slot

def slope : Scene → Bool
  | .slope => true
  | _ => false

variable (P : Book) (f : Int → Bool)

theorem defect {k : Nat} (hk : k<P.stages) {i : Int} (lo : -U P.N<i) (hi : i<span P.N) :
    (P.win f (P.start k+i)).defect = (slope (P.task k) && decide (i=U P.N)) := by
  have := P.large
  have sp : (span P.N:Int)=2*U P.N := by unfold span U;omega
  by_cases h : 0≤i
  · rw [P.win_here f hk h hi]
    cases P.task k <;> simp [buildWindow,slope,Int.sub_eq_zero]
  have eq : P.localSlot (P.start k+i)=span P.N+i := by
    have e : ((span P.N:Int)+i)+↑(span P.N)*((k:Int)-1)=P.start k+i := by
      rw [start,Int.natCast_mul,Int.mul_sub,Int.mul_one];omega
    exact ((Int.ediv_emod_unique (by omega)).mpr ⟨e,by omega,by omega⟩).2
  rw [win,eq,decide_eq_false (show i≠U P.N by omega),Bool.and_false]
  cases P.sc _ <;> simp [buildWindow,show (span P.N:Int)+i-U P.N≠0 by omega]

theorem panel_defect {k : Nat} (hk : k<P.stages) {i : Nat} (hi : i<span P.N)
    {j} (hj : j<P.N) :
    let R := P.panel f (P.start k+i) j
    let d := slope (P.task k)
    let z := rel P.N i
    R.g.defect=(d && decide (z=0)) ∧
    R.qDefect=(d && decide (z=U j ∨ z=2*U j ∨ z=3*U j)) := by
  intro R d z
  have hp := Grid.pos j
  have hs := Grid.sep hj
  simp only [R,panel,collect,Panel.qDefect]
  rw [show P.start k+i-U j=P.start k+(i-U j) by omega,
    show P.start k+i-2*U j=P.start k+(i-2*U j) by omega,
    show P.start k+i-3*U j=P.start k+(i-3*U j) by omega]
  simp only [P.defect f hk (i:=i) (by omega) (by omega),
    P.defect f hk (i:=(i:Int)-U j) (by omega) (by omega),
    P.defect f hk (i:=(i:Int)-2*U j) (by omega) (by omega),
    P.defect f hk (i:=(i:Int)-3*U j) (by omega) (by omega)]
  unfold z rel
  constructor
  · simp [d,Int.sub_eq_zero]
  unfold d
  cases slope (P.task k)
  · rfl
  simp only [Bool.true_and]
  by_cases h1 : (i:Int)-U P.N=U j
  · simp only [decide_eq_true (show (i:Int)-U j=U P.N by omega),
      decide_eq_false (show (i:Int)-2*U j≠U P.N by omega),
      decide_eq_false (show (i:Int)-3*U j≠U P.N by omega)]
    simp [h1]
  by_cases h2 : (i:Int)-U P.N=2*U j
  · simp (disch:=omega) only [decide_eq_true,decide_eq_false]
    rfl
  by_cases h3 : (i:Int)-U P.N=3*U j
  · simp (disch:=omega) only [decide_eq_true,decide_eq_false]
    rfl
  simp (disch:=omega) only [decide_eq_false]
  rfl

theorem plain {k : Nat} (hk : k<P.stages) {i : Nat} (hi : i<span P.N) {j} (hj : j<P.N)
    (free : slope (P.task k)=false) : (P.panel f (P.start k+i) j).Plain := by
  obtain ⟨a,b⟩ := P.panel_defect f hk hi hj
  rw [free] at a b
  exact ⟨a,b⟩

theorem interior {k : Nat} (hk : k<P.stages) {i : Int} (hi : i<span P.N)
    {j} (_hj : j<P.N) (room : 3*U j ≤ i) :
    let W (p : Int) := P.buildWindow (P.task k) p (f (P.start k+p))
    P.panel f (P.start k+i) j =
      (⟨W i,W (i-U j),W (i-2*U j),W (i-3*U j)⟩ : Panel) := by
  have := Grid.pos j
  intro W
  rw [panel,collect,show P.start k+i-U j=P.start k+(i-U j) by omega,
    show P.start k+i-2*U j=P.start k+(i-2*U j) by omega,
    show P.start k+i-3*U j=P.start k+(i-3*U j) by omega,
    P.win_here f hk (by omega) hi,P.win_here f hk (by omega) (by omega),
    P.win_here f hk (by omega) (by omega),P.win_here f hk (by omega) (by omega)]

end Tag7.Book
