module
public import Tag7.Traverse

@[expose] public section
namespace Tag7
open Tag9 (differences mask delta_tail delta)
open Slot

theorem Device.repeat_view (B : Device) (n : Nat) (even : n%2=0)
    (rep : ∀ t, B.g (t+↑n)=B.g t) (t : Int) (x : Values) :
    B.idle.view (t+↑n) x = B.idle.view t x := by
  have same (i : Nat) (s : Int) : differences i B.g (s+↑n)=differences i B.g s := by
    induction i generalizing s with
    | zero => exact rep _
    | succ i ih =>
      rw [delta_tail,delta,delta,show s+↑n-1=s-1+↑n by omega,ih,ih]
  have ep : B.idle.p (t+↑n-1)=B.idle.p (t-1) := by
    rw [show t+↑n-1=t-1+↑n by omega];exact rep _
  have ed : B.idle.pad (t+↑n)=B.idle.pad t := by
    funext i
    rw [Motion.pad,Motion.pad,ep,show t+↑n-1=t-1+↑n by omega]
    simp only [idle,primary,mask,same,rep]
  have eb : Tag7.par (t+↑n)=Tag7.par t := by unfold Tag7.par;rw [show (t+↑n)%2=t%2 by omega]
  rw [Motion.view,Motion.view,Motion.word,Motion.word,ep,ed,eb]

namespace Book
variable (P : Book) (T : P.block.Tuning)

theorem bottom : P.Uniform (P.dye T 0) false := by
  intro s lo hi
  have := T.S.largeB;have := P.len T
  have l : 0≤P.block.now-place (0+s) 448 := by
    rw [P.now];unfold epoch place;omega
  have h : P.block.now-place (0+s) 448<T.S.m := by
    rw [P.now,P.epoch_eq];unfold place;omega
  rw [dye,Block.Tuning.side,Int.ediv_eq_zero_of_lt l h];rfl

def frame (k : Nat) (x : Values) := (P.setup T).device.idle.view (P.time 0 k) x
def opening (x : Values) := P.frame T 4 x

theorem recycle (x : Values) (hx : ∀ j, j<P.N → 16≤x j) :
    Goes ((P.setup T).device.idle.view P.B x) (P.opening T x) := by
  let z : Values := fun j => x j+8
  have h := T.S.largeB;have := P.len T;have := P.big
  have go := Route.cruise (B:=(P.setup T).device) (a:=x) (b:=z)
    (t:=P.B) (v:=↑(2*T.S.m:Nat)) (fun j hj => P.mountain T hj (hx j hj)) (by omega)
  have rep := (P.setup T).device.repeat_view (2*T.S.m) (by omega) T.periodic 0 z
  rw [Int.zero_add] at rep
  rw [rep] at go
  apply go.trans
  have le := P.time_lt 0 (show 0<4 by decide)
  rw [P.time_zero] at le
  apply Route.cruise (t:=slotTime 0) (v:=P.time 0 4) (a:=z) (b:=x) (B:=(P.setup T).device) _ le
  intro j hj
  have hh := hx j hj
  have hq := (P.low T).slopes (P.bottom T) hj (x:=z j)
    (by unfold z;omega) (by simp [gain,z];omega)
  rwa [show z j-8*gain false=x j by simp [gain,z]] at hq

end Book
end Tag7
