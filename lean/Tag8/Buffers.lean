module

public import Tag8.Balance

@[expose] public section

namespace Tag8

def pad := alternating 48
def tailBits := alternating 16
def rise := ticks pad (zeros 96)
def fall := ticks pad (List.replicate 96 true)

def prefixTicks (active : Bool) := if active then dual pad else rise
def suffixTicks (active : Bool) :=
  (if active then dual pad else fall) ++ dual tailBits

def wrap (active : Bool) (cs : List Tick) :=
  prefixTicks active ++ cs ++ suffixTicks active

def outside (row : List Bool) := pad ++ row ++ (pad ++ tailBits)

theorem zeros_cat (a b : Nat) : zeros a ++ zeros b = zeros (a+b) := by
  induction a with
  | zero => rw [Nat.zero_add];rfl
  | succ a ih => rw [Nat.succ_add];exact congrArg (false :: ·) ih

theorem off {b : Bool} {n : Nat} : ∀ x ∈ zeros n, (b && x) = false := by
  intro x hx
  have : x = false := (List.mem_replicate.mp hx).2
  simp [this]

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem rise_data (test active : Bool) (n : Nat) (h : 6 ≤ n) :
    Track test false (zeros 96) (prefixTicks active) pad n
      (if active then n else n+96) := by
  have base : Track test false (zeros 96) (prefixTicks active) pad 6
      (if active then 6 else 102) := by
    apply checked
    cases test <;> cases active <;> rfl
  have run := base.add off (n-6)
  rw [show 6+(n-6)=n by omega,
    show (if active then 6 else 102)+(n-6)=(if active then n else n+96) by split <;> omega] at run
  exact run

theorem fall_data (test active : Bool) (n : Nat) (h : 6 ≤ n) :
    Track test false (zeros 128) (suffixTicks active) (pad ++ tailBits)
      (if active then n else n+96) n := by
  have base : Track test false (zeros 128) (suffixTicks active) (pad ++ tailBits)
      (if active then 6 else 102) 6 := by
    apply checked
    cases test <;> cases active <;> rfl
  have run := base.add off (n-6)
  rw [show 6+(n-6)=n by omega,
    show (if active then 6 else 102)+(n-6)=(if active then n else n+96) by split <;> omega] at run
  exact run

theorem rise_front (active : Bool) (n : Nat) (h : 5 ≤ n) :
    Front false false (zeros 96) (prefixTicks active) n (if active then n else n+192) := by
  have base : Front false false (zeros 96) (prefixTicks active) 5 (if active then 5 else 197) := by
    apply front_checked
    cases active <;> rfl
  have run := base.add (n-5)
  rw [show 5+(n-5)=n by omega,
    show (if active then 5 else 197)+(n-5)=(if active then n else n+192) by split <;> omega] at run
  exact run

theorem fall_front (active : Bool) (n : Nat) (h : 5 ≤ n) :
    Front false false (zeros 128) (suffixTicks active) (if active then n else n+192) n := by
  have base : Front false false (zeros 128) (suffixTicks active) (if active then 5 else 197) 5 := by
    apply front_checked
    cases active <;> rfl
  have run := base.add (n-5)
  rw [show 5+(n-5)=n by omega,
    show (if active then 5 else 197)+(n-5)=(if active then n else n+192) by split <;> omega] at run
  exact run

theorem prefix_end (active : Bool) : previous false (prefixTicks active) = false := by
  cases active <;> rfl

theorem slot_end (active : Bool) (cs : List Tick) : previous false (wrap active cs) = false := by
  rw [wrap,previous_cat]
  generalize previous false (prefixTicks active ++ cs) = u
  cases active <;> rfl

def hits (fire : Bool) := zeros 96 ++ marks fire ++ zeros 128

theorem wrap_data {test fire : Bool} {n m : Nat} {cs : List Tick} {r : List Bool}
    (h : Track test false (marks fire) cs r n m) (hn : 6 ≤ n) (hm : 6 ≤ m) :
    Track test false (hits fire) (wrap true cs) (outside r) n m := by
  exact ((rise_data test true n hn).cat h).cat (fall_data test true m hm)

theorem wrap_front {fire : Bool} {n m : Nat} {cs : List Tick}
    (h : Front false false (marks fire) cs n m) (last : previous false cs = false)
    (hn : 5 ≤ n) (hm : 5 ≤ m) :
    Front false false (hits fire) (wrap true cs) n m := by
  apply ((rise_front true n hn).cat (prefix_end true) h).cat _ (fall_front true m hm)
  rw [previous_cat,prefix_end,last]

theorem idle_data (test : Bool) {p s a : List Bool}
    (hp : p.length = 32) (hs : s.length = 32) (ha : a.length = 32)
    (p0 : net p = 0) (s0 : net s = 0) (a0 : net a = 0) (n : Nat) (hn : 6 ≤ n) :
    Track test false (zeros 256) (wrap false (ticks p s)) (outside a) n n := by
  have mid := tall test a p s (ha.trans hp.symm) (hp.trans hs.symm) (n:=n+96) (m:=n+96)
    (by omega) (by rw [p0,s0,a0];omega)
  rw [ha] at mid
  exact ((rise_data test false n hn).cat mid).cat (fall_data test false n hn)

theorem idle_front {p s : List Bool} (hp : p.length = 32) (hs : s.length = 32)
    (p0 : net p = 0) (s0 : net s = 0) (last : previous false (ticks p s) = false)
    (n : Nat) (hn : 5 ≤ n) :
    Front false false (zeros 256) (wrap false (ticks p s)) n n := by
  have mid := tallFront p s false (hp.trans hs.symm) (n:=n+192) (m:=n+192)
    (by omega) (by rw [p0,s0,last];omega)
  rw [hp] at mid
  apply ((rise_front false n hn).cat (prefix_end false) mid).cat _ (fall_front false n hn)
  rw [previous_cat,prefix_end,last]

end Tag8
