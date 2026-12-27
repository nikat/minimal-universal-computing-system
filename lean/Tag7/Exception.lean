module
public import Tag7.Track

@[expose] public section
namespace Tag7
open Tape

/-- Compare a track with the track obtained by inserting two
mutually cancelling segments of length r after its first l steps. -/
theorem splice {a b : Tape} {l r k : Nat}
    (first : ∀ i, i<l → (a i).change=(b i).change)
    (pair : ∀ i, i<r → (a (l+r+i)).change= -(a (l+i)).change)
    (last : ∀ i, i<k → (a (l+r+r+i)).change=(b (l+i)).change) :
    total a (l+k+2*r)=total b (l+k) := by
  have neg (i : Nat) (hi : i≤r) : total (tail a (l+r)) i= -total (tail a l) i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [total,total,ih (by omega),tail,tail,pair i (by omega)]
      omega
  rw [show l+k+2*r=l+r+r+k by omega,concat,concat,concat,concat b,neg r (by omega),
    total_eq first, total_eq (a:=tail a (l+r+r)) (b:=tail b l) (n:=k) last]
  omega

namespace Book
variable (P : Book) (T : P.block.Tuning) {j : Nat} (hj : j<P.N)

include hj in
theorem special_total (v : Bool) (t : Int) (start : t=T.base v+T.S.H-P.B) :
    total (lineTape T.g t j) (P.B+2*T.S.r) = total (lineTape (P.guide T) t j) P.B := by
  have := T.S.room;have := T.S.br;have := P.len T;have := P.big
  have he : T.S.m=2*T.S.H := rfl
  have eq : P.B-799+799=P.B := by omega
  suffices h : total (lineTape T.g t j) (P.B-799+799+2*T.S.r) =
      total (lineTape (P.guide T) t j) (P.B-799+799) by rwa [eq] at h
  apply splice
  · intro i hi
    rw [line_sample,line_sample,P.unmodified T hj v (by omega) (by omega) (.inl (by omega))]
  · intro i hi
    rw [line_sample,line_sample,show t+↑(P.B-799+T.S.r+i:Nat)=t+↑(P.B-799+i:Nat)+T.S.r by omega,
      P.neutralize T hj v (by omega) (by omega)]
  · intro i hi
    rw [line_sample,line_sample,show t+↑(P.B-799+T.S.r+T.S.r+i:Nat)=t+↑(P.B-799+i:Nat)+↑(2*T.S.r:Nat) by omega,
      P.resume T hj v (by omega) (by omega)]

include hj in
theorem special (v : Bool) {x : Int} (high : 2*↑(P.B+2*T.S.r:Nat)+2≤x) :
    Route T.g j (T.base v+T.S.H-P.B) (T.base v+T.S.H+2*T.S.r) x (x-8*gain v) := by
  have := T.S.room;have := T.S.br;have := P.len T;have := P.big
  have he : T.S.m=2*T.S.H := rfl
  let t := T.base v+T.S.H-P.B
  have div : (P.B:Int) ∣ t :=
    Int.dvd_sub (Int.dvd_add (P.base_div T _) (P.h_div T)) (Int.dvd_refl _)
  have ok : 20≤x-8*gain v := by cases v <;> simp [gain] <;> omega
  have ref := (P.reference T v hj div (by unfold t;omega) (by unfold t;omega) (by omega) ok).path
    (n:=P.B) rfl
  have pa := Path.upper (lineTape T.g t j) (P.B+2*T.S.r) (fun _ _ => rfl) high
  rw [P.special_total T hj v t rfl,ref.result] at pa
  exact ⟨_,by omega,pa⟩

end Book
end Tag7
