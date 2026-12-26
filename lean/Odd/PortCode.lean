import Odd.MarkTest

/-! A compressed code for a cut between two successive widths.
The two sides read it from opposite ends. The payload records a large
layer's excess and the demand made by its neighbour on its last slot. -/
namespace E612.Odd.Port
open Mark (count due)
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000

structure Band (r t d : ℕ) : Prop where
  pos : 1 ≤ t
  large : 6*t+2 ≤ r
  wide : 2*t*t ≤ r
  degree : d = t*(3*r-1)

variable {r t d x y p w s : ℕ}

theorem Band.rank (b : Band r t d) : 2 ≤ r := by have := b.large; omega

theorem Band.balance (b : Band r t d) : d+t=3*r*t := by
  have := b.rank
  rw [b.degree, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ 3*r)]
  ring

theorem Band.small (b : Band r t d) (big : r*p < x) (bd : x ≤ d+p) : p ≤ 3*t := by
  have h := b.large
  have h' := b.balance
  by_contra! no
  have a := Nat.mul_le_mul_left (r-1) (show 3*t+1 ≤ p by omega)
  rw [Nat.sub_mul, Nat.sub_mul,one_mul,one_mul] at a
  have e : r*(3*t+1)=3*r*t+r := by ring
  omega

/-- Ceiling of x/(2r) for positive x. -/
def start (r x : ℕ) := (x-1)/(2*r)+1

theorem locate (hr : 2 ≤ r) (hx : 1 ≤ x) (big : r*p < x) (size : x ≤ 2*r*p) :
    start r x ≤ p ∧ p < 2*start r x := by
  have z : 0 < 2*r := by omega
  have l := (Nat.div_lt_iff_lt_mul z).mpr (show x-1 < p*(2*r) by rw [Nat.mul_comm p]; omega)
  have h := (Nat.div_lt_iff_lt_mul z).mp (Nat.lt_succ_self ((x-1)/(2*r)))
  rw [Nat.succ_eq_add_one] at h
  constructor
  · exact l
  apply Nat.lt_of_mul_lt_mul_left (a:=r)
  unfold start
  rw [show r*(2*((x-1)/(2*r)+1)) = ((x-1)/(2*r)+1)*(2*r) by ring]
  omega

/-- A small number of unused slots determines the cap from x alone. -/
theorem thin (b : Band r t d) (big : r*p < x) (bd : x ≤ d+p)
    (hx : 1 ≤ x) (hp : 1 ≤ p) (size : x ≤ 2*r*p)
    (small : 2*r-count x p < p) : start r x = p := by
  have hr := b.large
  have hp' := b.small big bd
  have e := b.balance
  have hq : 2*r-p ≤ (x-1)/p := by unfold count at small; omega
  have step := (Nat.le_div_iff_mul_le hp).mp hq
  have h1 : 2*r*p ≤ x-1+p*p := by rw [Nat.sub_mul] at step; omega
  have lim : p ≤ 2*t := by
    have mul := Nat.mul_le_mul_right p hp'
    by_contra! high
    have h' := Nat.mul_le_mul_right t hr
    have e₁ : (2*r-3*t-1)*(2*t) = 4*r*t-6*t*t-2*t := by
      rw [Nat.sub_mul,Nat.sub_mul]
      simp only [one_mul]
      rw [show 2*r*(2*t) = 4*r*t by ring, show 3*t*(2*t)=6*t*t by ring]
    have e₂ := Nat.mul_le_mul_left (2*r-3*t-1) (show 2*t ≤ p from high.le)
    rw [e₁,Nat.sub_mul,Nat.sub_mul,one_mul] at e₂
    have e₃ : (6*t+2)*t = 6*t*t+2*t := by ring
    have e₄ : 4*r*t = 3*r*t+r*t := by ring
    omega
  have budget := Nat.mul_le_mul lim lim
  rw [show 2*t*(2*t)=2*(2*t*t) by ring] at budget
  have := b.wide
  have lower : (p-1)*(2*r) ≤ x-1 := by rw [Nat.mul_comm, Nat.mul_sub, Nat.mul_one]; omega
  have a := (Nat.le_div_iff_mul_le (by omega : 0 < 2*r)).mpr lower
  have l := (locate b.rank hx big size).1
  unfold start at *
  omega

def slots (t : ℕ) := 3*t/2+2
abbrev Code (t : ℕ) := Fin (3*slots t+1)

theorem fits (b : Band r t d) (hx : 1 ≤ x) (hy : 1 ≤ y) (big : r*p < x)
    (bd : x+y ≤ d+p) : start r x+start r y ≤ slots t := by
  have hr := b.large
  have hp := b.small big (by omega)
  let a := (x-1)/(2*r)+(y-1)/(2*r)
  have z : 2*r*a ≤ x-1+(y-1) := by
    unfold a
    rw [Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_div_le _ _) (Nat.mul_div_le _ _)
  have e := b.balance
  suffices 2*a ≤ 3*t by unfold a at this;unfold slots start;omega
  by_contra! bad
  have hh := Nat.mul_le_mul_left r (show 3*t+1 ≤ 2*a by omega)
  rw [show r*(3*t+1)=3*r*t+r by ring,show r*(2*a)=2*r*a by ring] at hh
  omega

/-- The payload is (cap, demand). A zero cap indicates an unmarked side. -/
def payload (r x y i : ℕ) : ℕ × ℕ :=
  let n := start r x
  if i < n then (n+i,0)
  else if i < 2*n then (i,(y-1)%(2*r-count x i)+1)
  else (n,i-2*n)

def read (r x y : ℕ) (i : Code t) : ℕ × ℕ :=
  if start r x+start r y ≤ slots t ∧ i.val < 3*start r x then payload r x y i.val
  else (0,0)

theorem pack (b : Band r t d) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hp : 1 ≤ p) (big : r*p < x) (bd : x+y ≤ d+p) (size : x ≤ 2*r*p)
    (pay : due r x p y w < p) :
    ∃ i : Code t, read r x y i = (p,due r x p y w) ∧ read r y x i.rev = (0,0) := by
  have h := fits b hx hy big bd
  obtain ⟨le,lt⟩ := locate b.rank hx big size
  suffices ∃ i : ℕ, i < 3*start r x ∧ payload r x y i = (p,due r x p y w) by
    obtain ⟨i,hi,e⟩ := this
    refine ⟨⟨i,by omega⟩,?_,?_⟩
    · exact (ite_eq_left ⟨h,hi⟩).trans e
    unfold read
    apply ite_eq_right
    rw [Fin.val_rev]
    dsimp only
    omega
  by_cases zero : due r x p y w = 0
  · refine ⟨p-start r x,by omega,?_⟩
    simp only [payload,ite_eq_left (show p-start r x < start r x by omega),Nat.add_sub_of_le le,zero]
  by_cases low : 2*r-count x p < p
  · have eq := thin b big (by omega) hx hp size low
    refine ⟨2*p+due r x p y w,by omega,?_⟩
    simp only [payload,eq,ite_eq_right (by omega : ¬2*p+due r x p y w < p),
      ite_eq_right (by omega : ¬2*p+due r x p y w < 2*p), Nat.add_sub_cancel_left]
  refine ⟨p,by omega,?_⟩
  let k := 2*r-count x p
  have a : y-1 = due r x p y w-1+w*k := by
    unfold k;rw [Nat.mul_comm w]; unfold due at *;omega
  have rem : (y-1)%k = due r x p y w-1 := by
    rw [a,Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by unfold k;omega)]
  simp only [payload,ite_eq_right (not_lt.mpr le),ite_eq_left lt,Prod.mk.injEq,true_and]
  change (y-1)%k+1 = _
  rw [rem]; omega

end E612.Odd.Port
