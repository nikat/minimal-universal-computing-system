module

public import Tag8.Disturbance

@[expose] public section
namespace Tag7

abbrev Bits := Nat → Bool
def Dyad (n : Nat) : Prop := ∃ k : Nat, n = 2^k

theorem Dyad.pos (h : Dyad n) : 0 < n := by
  obtain ⟨k,rfl⟩ := h; exact Nat.two_pow_pos _

theorem Dyad.mul (h : Dyad n) (h' : Dyad m) : Dyad (n*m) := by
  obtain ⟨k,rfl⟩ := h
  obtain ⟨j,rfl⟩ := h'
  exact ⟨k+j, (Nat.pow_add ..).symm⟩

/-- Entry j is the XOR over all binary subindices of j. -/
def pas (a : Bits) : Bits
  | 0 => a 0
  | j+1 => pas a j ^^ pas (fun i => a (i+1)) j

def age (g : Tag9.Mask) (t : Int) : Bits := fun i => g (t-i)

theorem age_pas (g : Tag9.Mask) (t : Int) (j : Nat) :
    pas (age g t) j = Tag9.differences j g t := by
  induction j generalizing t with
  | zero => simp [pas,age,Tag9.differences]
  | succ j ih =>
    rw [pas,ih,show (fun i => age g t (i+1)) = age g (t-1) by
      funext i; unfold age; congr 1; omega,ih,Tag9.delta_tail];rfl

theorem pas_eq {a b : Bits} {n : Nat} (h : ∀ i, i ≤ n → a i = b i) :
    pas a n = pas b n := by
  induction n generalizing a b with
  | zero => exact h 0 (by omega)
  | succ n ih =>
    rw [pas,pas,ih (a:=a) (b:=b) (fun i hi => h _ (by omega)),
      ih (a:=fun i => a (i+1)) (b:=fun i => b (i+1)) (fun i hi => h _ (by omega))]

theorem pas_xor (a b : Bits) (n : Nat) :
    pas (fun i => a i ^^ b i) n = (pas a n ^^ pas b n) := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [pas,pas,pas,ih, ih (fun i => a (i+1)) (fun i => b (i+1))]
    simp only [Bool.xor_assoc,Bool.xor_left_comm]

theorem pas_shift (a : Bits) (n : Nat) : pas a (n+1) = pas (fun i => a i ^^ a (i+1)) n :=
  by rw [pas, pas_xor a (fun i => a (i+1))]

theorem invert (a : Bits) (n : Nat) : pas (pas a) n = a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [pas_shift,show (fun i => pas a i ^^ pas a (i+1)) = pas (fun i => a (i+1)) by
      funext i; simp [pas], ih]

theorem pas_join (a : Bits) (m n : Nat) :
    pas a (m+n) = pas (fun i => pas (fun j => a (i+j)) m) n := by
  induction n generalizing a with
  | zero => simp [pas]
  | succ n ih =>
    rw [← Nat.add_assoc, pas, pas, ih, ih]
    congr 2
    funext i
    congr 1
    funext j
    congr 1
    omega

theorem pas_dyad (a : Bits) (h : Dyad m) :
    pas a m = (a 0 ^^ a m) := by
  obtain ⟨k,rfl⟩ := h
  let g : Tag9.Mask := fun t => a (-t).toNat
  have ha : a = age g 0 := by funext i; simp [g,age]
  conv => lhs; rw [ha, age_pas, Tag9.differences_pow]
  simp [g,-Int.natCast_pow]

theorem pas_add (a : Bits) (h : Dyad m) (n : Nat) :
    pas a (m+n) = pas (fun i => a i ^^ a (m+i)) n := by
  rw [pas_join]
  congr 1
  funext i
  rw [pas_dyad _ h,Nat.add_zero,Nat.add_comm i m]

theorem pas_const {a : Bits} {n : Nat} (h : ∀ i, i ≤ n → a i = c) :
    pas a n = (decide (n=0) && c) := by
  induction n generalizing a with
  | zero => exact h 0 (by decide)
  | succ n ih =>
    rw [pas,ih (fun i hi => h _ (by omega)),
      ih (a:=fun i => a (i+1)) (fun i hi => h _ (by omega))]
    simp

theorem pas_repeat {a : Bits} (h : Dyad m) {n : Nat} (l : m ≤ n)
    (rep : ∀ i, m+i ≤ n → a (m+i) = a i) : pas a n = false := by
  have e : m+(n-m)=n := by omega
  conv => lhs; rw [←e, pas_add _ h]
  have := pas_const (c:=false) (a:=fun i => a i ^^ a (m+i)) (n:=n-m)
    (fun i hi => by simp [rep i (by omega)])
  simpa using this

def bits (w : List Bool) : Bits := fun j => (w[j]?).getD false
def slice (a : Bits) (l n : Nat) := List.ofFn (fun i : Fin n => a (l+i))
@[simp] theorem slice_len (a : Bits) (l n : Nat) : (slice a l n).length = n :=
  List.length_ofFn
@[simp] theorem slice_bit {a : Bits} {l n i : Nat} (h : i < (slice a l n).length) :
    (slice a l n)[i] = a (l+i) := List.getElem_ofFn h
theorem slice_eq {a b : Bits} {l n m : Nat} (h : ∀ i, i < n → a (l+i) = b (m+i)) :
    slice a l n = slice b m n := by
  apply List.ext_getElem (by simp); intro i hi _
  rw [slice_bit,slice_bit]; exact h _ (by simpa using hi)
theorem slice_bits {a : Bits} {l n : Nat} {w : List Bool} (h : w.length = n)
    (e : ∀ i, i < n → a (l+i) = bits w i) : slice a l n = w := by
  apply List.ext_getElem (by simp [h]);intro i _ hi
  rw [slice_bit,e i (by omega),bits,List.getElem?_eq_getElem hi];rfl
theorem slice_rep {a : Bits} {l n : Nat} {c : Bool} (e : ∀ i, i < n → a (l+i) = c) :
    slice a l n = List.replicate n c := by
  apply List.ext_getElem (by simp); intro i hi _
  rw [slice_bit,List.getElem_replicate]; exact e _ (by simpa using hi)
theorem slice_cat (a : Bits) (l n m : Nat) :
    slice a l (n+m) = slice a l n ++ slice a (l+n) m := by
  simp [slice,List.ofFn_add,Nat.add_assoc]

def parity : List Bool → Bool
  | [] => false
  | q::w => q ^^ parity w

@[simp] theorem parity_cat (a b : List Bool) :
    parity (a ++ b) = (parity a ^^ parity b) := by
  induction a <;> simp [parity, *]

theorem slice_last (a : Bits) (l n : Nat) :
    slice a l (n+1) = slice a l n ++ [a (l+n)] := by rw [slice_cat];rfl

def partialXor (a : Bits) : Bits := fun i => parity (slice a 0 i)
theorem partial_step (a : Bits) (i : Nat) :
    (partialXor a i ^^ partialXor a (i+1)) = a i := by
  simp [partialXor,slice_last,parity]

theorem pas_last (a : Bits) (h : Dyad n) :
    pas a (n-1) = parity (slice a 0 n) := by
  have h1 := pas_dyad (partialXor a) h
  have h2 := pas_shift (partialXor a) (n-1)
  rw [Nat.sub_add_cancel h.pos, h1,show (fun i => partialXor a i ^^ partialXor a (i+1)) = a
      from funext (partial_step _)] at h2
  exact h2.symm.trans (Bool.false_xor _)

theorem xor_pas (a : Bits) (h : Dyad n) :
    parity (slice (pas a) 0 n) = a (n-1) := by rw [← pas_last _ h,invert]

end Tag7
