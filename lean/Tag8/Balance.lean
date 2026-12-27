module

public import Tag8.Rows

@[expose] public section

namespace Tag8

def previous (u : Bool) : List Tick → Bool
  | [] => u
  | c::cs => previous c.2 cs

theorem previous_cat (u : Bool) (cs ds : List Tick) :
    previous u (cs ++ ds) = previous (previous u cs) ds := by
  induction cs generalizing u with
  | nil => rfl
  | cons c cs ih => exact ih c.2

variable {f u v b : Bool} {cs ds : List Tick} {hs js rs ss : List Bool} {n m k : Nat}

theorem Track.cat (p : Track b f hs cs rs n m) (q : Track b false js ds ss m k) :
    Track b f (hs ++ js) (cs ++ ds) (rs ++ ss) n k := by
  induction hs generalizing f cs rs n with
  | nil =>
    cases cs <;> cases rs <;> simp only [Track] at p <;> try contradiction
    rw [p.1,p.2];exact q
  | cons h hs ih =>
    cases cs <;> cases rs <;> simp only [Track] at p <;> try contradiction
    exact ⟨p.1,ih p.2⟩

theorem Front.cat (p : Front u f hs cs n m) (endAt : previous u cs = v)
    (q : Front v false js ds m k) :
    Front u f (hs ++ js) (cs ++ ds) n k := by
  induction hs generalizing f u cs n with
  | nil =>
    cases cs <;> simp only [Front] at p <;> try contradiction
    change u = v at endAt
    rw [p.1,p.2,endAt];exact q
  | cons h hs ih =>
    cases cs <;> simp only [Front] at p <;> try contradiction
    exact ⟨p.1,p.2.1,ih p.2.2 endAt⟩

def weight (s : Bool) : Int := if s then -1 else 1
def net (xs : List Bool) : Int := (xs.map weight).sum

theorem net_cat (xs ys : List Bool) : net (xs ++ ys) = net xs + net ys := by
  simp [net]

theorem net_comp (xs : List Bool) : net (comp xs) = -net xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h : net (x::xs) = weight x + net xs := rfl
    rw [h,show net (comp (x::xs)) = weight (!x) + net (comp xs) by rfl,ih]
    cases x <;> simp [weight] <;> omega

theorem net_rev (xs : List Bool) : net xs.reverse = net xs := by
  simp [net,List.map_reverse,List.sum_reverse]

theorem safe_next (q p s : Bool) (big : 3 < n) :
    Valid false n q p s ∧ (next n q p s : Int) = (n:Int) + weight q + weight p + weight s ∧
    n ≤ next n q p s + 3 := by
  cases q <;> cases p <;> cases s <;> refine ⟨⟨by omega,?_,?_,by simp⟩,?_,?_⟩ <;>
    simp [next,low,shift,weight] <;> omega

/-- Three steps can lose at most three units. A sufficiently high row
therefore realizes its signed sum without triggering a hit. -/
theorem tall (b : Bool) (a p s : List Bool) (hp : a.length = p.length)
    (hs : p.length = s.length) (hn : 3*a.length+3 ≤ n)
    (total : (m:Int) = (n:Int)+net a+net p+net s) :
    Track b false (zeros a.length) (ticks p s) a n m := by
  induction a generalizing n p s with
  | nil =>
    obtain rfl : p = [] := List.eq_nil_of_length_eq_zero hp.symm
    obtain rfl : s = [] := List.eq_nil_of_length_eq_zero hs.symm
    simp [net] at total
    exact ⟨rfl,by omega⟩
  | cons q a ih =>
    cases p with
    | nil => simp at hp
    | cons x p =>
      cases s with
      | nil => simp at hs
      | cons y s =>
        simp only [List.length_cons,Nat.succ.injEq] at hp hs hn
        obtain ⟨ok,val,bd⟩ := safe_next q x y (n:=n) (by omega)
        rw [List.length_cons,show zeros (a.length+1) = false::zeros a.length by rfl]
        simp only [ticks,List.zip_cons_cons,Track,Bool.xor_false,Bool.and_false]
        refine ⟨ok,ih p s hp hs (by omega) ?_⟩
        change (m:Int) = (n:Int)+(weight q+net a)+(weight x+net p)+(weight y+net s) at total
        omega

theorem tallFront (p s : List Bool) (u : Bool) (hs : p.length = s.length)
    (hn : 3*p.length+3 ≤ n)
    (total : (m:Int) + weight (previous u (ticks p s)) = (n:Int)+weight u+net p+2*net s) :
    Front u false (zeros p.length) (ticks p s) n m := by
  induction p generalizing n s u with
  | nil =>
    obtain rfl : s = [] := List.eq_nil_of_length_eq_zero hs.symm
    simp [net,ticks,previous] at total
    exact ⟨rfl,by omega⟩
  | cons x p ih =>
    cases s with
    | nil => simp at hs
    | cons y s =>
      simp only [List.length_cons,Nat.succ.injEq] at hs hn ⊢
      obtain ⟨ok,val,bd⟩ := safe_next u x y (n:=n) (by omega)
      rw [show zeros (p.length+1) = false::zeros p.length by rfl]
      simp only [ticks,List.zip_cons_cons,Front,Bool.xor_false]
      refine ⟨by omega,ok,ih s y hs (by omega) ?_⟩
      change (m:Int) + weight (previous y (ticks p s)) =
        (n:Int)+weight u+(weight x+net p)+2*(weight y+net s) at total
      omega

end Tag8
