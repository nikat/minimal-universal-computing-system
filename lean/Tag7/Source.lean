module
public import Tag7.Drift

@[expose] public section
namespace Tag7.Book
open Slot Grid
open Tag9 (Mask)
variable (P : Book)

def source : Mask := fun t =>
  (P.win (fun _ => false) (t/1024)).bit false (t%1024).toNat

def epoch := place P.finish 224
def ageBit : Bits := age P.source P.epoch

theorem epoch_eq : P.epoch=P.B-800 := by unfold epoch B place finish;omega

theorem raw_slot (s : Int) (i : Nat) (hi : i<1024) :
    P.source (place s i)=(P.win (fun _ => false) s).bit false i := by
  have he : ↑i+1024*s=place s i := by unfold place;omega
  have e := (Int.ediv_emod_unique (by omega)).mpr ⟨he,by omega,by omega⟩
  rw [source,e.1,e.2,Int.toNat_natCast]

theorem periodic (t l : Int) : P.source (t+↑P.B*l)=P.source t := by
  have ht : t+↑P.B*l=t+1024*(↑P.slots*l) := by
    rw [B,Int.natCast_mul,Int.mul_assoc];rfl
  rw [ht,source,source,Int.add_mul_ediv_left _ _ (by decide),
    Int.add_mul_emod_self_left,win,win,(P.repeatSlot (t/1024) l).1,(P.repeatSlot (t/1024) l).2]

theorem source_age (t : Int) :
    P.ageBit ((P.epoch-t)%P.B).toNat=P.source t := by
  have := P.big
  rw [ageBit,age,Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  have h := Int.emod_add_mul_ediv (P.epoch-t) P.B
  rw [show P.epoch-(P.epoch-t)%P.B=t+↑P.B*((P.epoch-t)/P.B) by omega,P.periodic]

theorem lastWindow (z : Int) (lo : -3≤z) (hi : z≤0) :
    P.win (fun _ => false) (P.finish+z) =
      ⟨decide (z=0),final P.N z,false,false⟩ := by
  have := P.large;have := P.sp
  rw [←P.final_slot,show P.start P.endIndex+↑(span P.N)-1+z=
    P.start P.endIndex+(↑(span P.N)-1+z) by omega,
    P.win_here _ P.final_lt (by omega) (by omega),P.final_task]
  simp [buildWindow,show (span P.N:Int)-1+z-(↑(span P.N)-1)=z by omega];omega

theorem recent (i : Nat) (hi : i≤3073) :
    let t := 224+4096-i
    let z : Int := ↑(t/1024)-4
    P.ageBit i=raw (decide (z=0)) (final P.N z) false (t%1024) := by
  intro t z
  have h : -3≤z ∧ z≤0 := by unfold z t;omega
  have et : P.epoch-i=place (P.finish+z) (t%1024) := by unfold epoch place z t;omega
  rw [ageBit,age,et,P.raw_slot _ _ (by omega),P.lastWindow _ h.1 h.2,Window.bit]
  simp

theorem initial_bits : Matches P.ageBit := by
  intro i hi
  have h := P.recent i hi
  obtain ⟨a,b,c⟩ := final_reserved (N:=P.N) (by have := P.size;omega)
  let t := 224+4096-i
  rw [h,witness]
  have ho : t/1024=1 ∨ t/1024=2 ∨ t/1024=3 ∨ t/1024=4 := by unfold t;omega
  dsimp only
  change raw (decide ((↑(t/1024):Int)-4=0)) (final P.N (↑(t/1024)-4)) false (t%1024) =
    if t/1024=4 then raw true terminalG false (t%1024) else
      raw false (if t/1024=3 then terminalA else fun _ => false) false (t%1024)
  rcases ho with h|h|h|h
  · rw [h,show (↑(1:Nat):Int)-4= -3 by rfl,c];rfl
  · rw [h,show (↑(2:Nat):Int)-4= -2 by rfl,b];rfl
  · rw [h,show (↑(3:Nat):Int)-4= -1 by rfl,a];rfl
  · rw [h,show (↑(4:Nat):Int)-4= 0 by rfl,final_at];rfl

theorem last_bit : P.ageBit (P.B-1)=false := by
  have := P.big
  have h : P.epoch-↑(P.B-1:Nat)+↑P.B*1=place (P.finish+0) 225 := by unfold epoch place;omega
  rw [ageBit,age,← P.periodic _ 1,h,P.raw_slot _ _ (by decide),
     P.lastWindow 0 (by decide) (by decide),final_at]
  rfl

def block : Block :=
  ⟨P.B,P.power,P.big,P.ageBit,flags P.N,P.initial_bits,P.last_bit,flags_off P.even P.size P.inserted⟩

def setup (T : P.block.Tuning) : Setup :=
  ⟨P.block,T,P.N,P.size,P.even,P.inserted,rfl⟩

theorem now : P.block.now=P.epoch := P.epoch_eq.symm

end Tag7.Book
