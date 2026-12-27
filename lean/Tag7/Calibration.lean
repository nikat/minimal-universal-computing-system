module
public import Tag7.Assembly

@[expose] public section
namespace Tag7
open Meter

/-- All flexibility needed from a finite, untuned schedule. -/
structure Block where
  B : Nat
  bp : Dyad B
  small : 4096 ≤ B
  a : Bits
  f : Bits
  initial : Matches a
  atEnd : a (B-1)=false
  cleared : ∀ i, B ≤ 4*i → f i=false

namespace Block
variable (b : Block)

def y := value false (segment b.a b.f b.B)
def u := pick b.y

structure Tuning where
  S : Shape
  len : S.B=b.B
  c : Scale S
  wide : b.y+100000 < S.m
  offset : S.H = 32*S.B*S.r
  large : 262144*S.B ≤ S.r
  x : List Bool
  xlen : x.length = S.r-S.B
  hit : value false (segment b.a b.f b.B ++ slice (S.banner x) S.B (S.m-S.B)) =
      16*S.m-loss b.u

def tuning : b.Tuning := by
  obtain ⟨S,hl,big,off,large,c⟩ := sizing b.bp b.small b.y
  have res := (segment_stats b.f b.initial b.bp b.small b.atEnd).2.2
  obtain ⟨x,hx,goal⟩ := S.tune c res big
  exact ⟨S,hl,c,big,by rw [hl,off],by rw [hl];exact large,x,hx,goal⟩

namespace Tuning

variable {b} (T : b.Tuning)

structure Realized (p : Bits) : Prop where
  main : ∀ i, i<T.S.m → p i=T.S.left b.a T.x i
  shift : ∀ i, i<512 → (p i ^^ p (T.S.m+i)) = sig b.u i

variable {T} {p : Bits} (ok : T.Realized p)
include ok

theorem Realized.start {i : Nat} (hi : i < b.B) : p i = b.a i := by
  have h : i < T.S.B := T.len ▸ hi
  rw [ok.main i (Nat.lt_of_lt_of_le h T.S.largeB),T.S.left_fixed _ _ h]

theorem Realized.first : Matches p := by
  intro i hi
  rw [ok.start (by have := b.small; omega), b.initial i hi]

theorem Realized.smallValue : value false (segment p b.f b.B) = b.y := by
  rw [same_segment b.small (fun i hi => ok.start hi)];rfl

theorem Realized.clock : pas p (T.S.L+1) = true := by
  rw [Shape.L, Nat.add_assoc,pas_add p T.S.mp]
  exact (pas_eq (b:=sig b.u) (fun i hi => ok.shift i (by omega))).trans (signature_odd _)

theorem Realized.targetValue : value false (segment p b.f (T.S.L+1)) = target T.c.k false := by
  have off : ∀ i, T.S.B ≤ 4*i → b.f i=false := by rw [T.len];exact b.cleared
  rw [Shape.L,Nat.add_assoc,segment_cat p b.f (c:=T.S.m+511) (b:=T.S.m) (by have := T.S.too_big;omega) (by omega),
      Nat.add_sub_cancel_left,T.S.high b.u ok.shift off,segment_cat p b.f (c:=T.S.m)
        (b:=T.S.B) (by have := T.S.small;omega) T.S.largeB,T.S.middle ok.main off]
  have h : segment p b.f T.S.B = segment b.a b.f b.B := by
    rw [T.len];exact same_segment b.small (fun i hi => ok.start hi)
  rw [h]
  have cert := T.hit
  unfold value at cert ⊢
  rw [read_cat,cert,ending_ok _ _ T.S.too_big T.S.aligned,target,T.c.count]
  rfl

theorem Realized.shorted {w : List Bool} (pre : w <+: segment p b.f b.B) :
    value false w < 3+2^(T.c.k-1) := by
  have bound := value_prefix pre false
  rw [ok.smallValue] at bound
  have := T.wide
  have hn : T.c.k ≠ 0 := by
    intro hz
    have hc := T.c.count
    rw [hz] at hc
    omega
  have hc := T.c.count
  rw [show T.c.k = T.c.k-1+1 by omega, Nat.pow_succ] at hc
  omega

end Tuning
end Block
end Tag7
