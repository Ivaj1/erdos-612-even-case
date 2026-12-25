import Odd.Orbit
import Odd.LightPairs
/-! A failed period must move far enough in its three residue classes.
This argument uses no interpolation and no upper cutoff on the excess. -/
namespace E612.Odd.Scalar
open Finset
variable {r t s n d B : ℕ} {a u : ℕ → ℕ}

theorem tangent {x y v w X Y k : ℕ} (t : ℕ) (hv : 0 < v) (hw : 0 < w)
    (hx : X ≤ x) (hy : Y ≤ y) (pair : x*w+y*v ≤ k*v*w) :
    2*t*(X+Y) ≤ k*t*t + X*v + Y*w := by
  have tx : 2*t*X*v ≤ X*v*v+x*t*t := by
    zify at hx ⊢
    linarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg (t:ℤ)),
      mul_nonneg (Int.natCast_nonneg X) (sq_nonneg ((v:ℤ)-t))]
  have ty : 2*t*Y*w ≤ Y*w*w+y*t*t := by
    zify at hy ⊢
    linarith only [mul_le_mul_of_nonneg_right hy (sq_nonneg (t:ℤ)),
      mul_nonneg (Int.natCast_nonneg Y) (sq_nonneg ((w:ℤ)-t))]
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hv hw)
  linarith only [Nat.mul_le_mul_right t (Nat.mul_le_mul_right t pair),
    Nat.mul_le_mul_right w tx,Nat.mul_le_mul_right v ty]

theorem Word.budget (h : Word (2*r) d (3*s) a u) (hr : 2 ≤ r)
    (hd : d=t*(3*r-1)) (bad : failed r t (3*s) a) :
    ∃ B, (∑ i ∈ range (3*s), a i) = s*d+s+B ∧ s+B < s*t := by
  have e := h.orbit 0
  have min : s ≤ ∑ j ∈ range s, u (0+3*j+1) := by
    simpa using (sum_le_sum (s:=range s) (f:=fun _ => (1:ℕ)) (g:=fun j => u (0+3*j+1))
      (fun _ _ => h.full _))
  have bal : r*t*(3*s) = s*d + s*t := by
    rw [← Nat.mul_add,hd,← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1 ≤ 3*r by omega)]
    ring
  unfold failed at bad
  exact ⟨(∑ j ∈ range s, u (0+3*j+1))-s,by omega,by omega⟩

theorem Word.orbit_cap (h : Word (2*r) d (3*s) a u)
    (eq : (∑ i ∈ range (3*s), a i) = s*d+s+B) (i : ℕ) :
    ∑ j ∈ range s, u (i+3*j) = s+B := by
  have pos := h.pos
  have e := h.orbit (i+(3*s-1))
  have same (j : ℕ) : u (i+(3*s-1)+3*j+1)=u (i+3*j) := by
    rw [show i+(3*s-1)+3*j+1=i+3*j+3*s by omega,h.pu]
  simp_rw [same] at e
  omega

theorem Word.bound_pair (h : Word (2*r) d (3*s) a u)
    (hr : 2 ≤ r) (ht : 0 < t)
    (eq : (∑ i ∈ range (3*s), a i) = s*d+s+B) (hi : s+B < s*t) (i : ℕ) :
    a i + a (i+1) < 2*r*t+2*B := by
  let X := a i-B
  let Y := a (i+1)-B
  have all (j : ℕ) (hj : j < s) :
      2*t*(X+Y) ≤ 2*r*t*t+X*u (i+3*j)+Y*u (i+1+3*j) := by
    have e := h.pair (i+3*j)
    rw [show i+3*j+1=i+1+3*j by omega] at e
    exact tangent t (h.full _) (h.full _) (h.reach eq i j hj) (h.reach eq (i+1) j hj) e
  have e := sum_le_sum (s:=range s) (fun j hj => all j (mem_range.mp hj))
  rw [sum_const,card_range,smul_eq_mul,sum_add_distrib,sum_add_distrib,sum_const,card_range,
    smul_eq_mul,← mul_sum,← mul_sum,h.orbit_cap eq,h.orbit_cap eq] at e
  by_contra! big
  have large : 2*r*t ≤ X+Y := by unfold X Y;omega
  have low : 0 < X+Y := lt_of_lt_of_le (by positivity) large
  linarith only [e,Nat.mul_lt_mul_of_pos_left hi low,Nat.mul_le_mul_left (s*t) large]

theorem Word.excursion (h : Word (2*r) d (3*s) a u) (hr : 2 ≤ r) (ht : 0 < t)
    (hd : d=t*(3*r-1)) (bad : failed r t (3*s) a) :
    r*t+19 ≤ 3*t+8*(s*(t-1)) := by
  obtain ⟨B,eq,small⟩ := h.budget hr hd bad
  obtain ⟨i,_,light,_⟩ := h.light hr hd bad
  have p := h.bound_pair hr ht eq small (i+1)
  have v := h.bound_pair hr ht eq small (i+(3*s-1))
  have pos := h.pos
  rw [show i+(3*s-1)+1=i+3*s by omega,h.pa i] at v
  rw [show i+1+1=i+2 by omega] at p
  have e := h.eq i
  have f := h.eq (i+(3*s-1))
  rw [show i+(3*s-1)+1=i+3*s by omega,show i+(3*s-1)+2=i+1+3*s by omega,
    h.pa i,h.pa (i+1),h.pu i] at f
  have := h.full i
  have := h.full (i+1)
  have relation : d+t=3*(r*t) := by
    rw [hd,← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ 3*r)]
    ring
  rw [Nat.mul_sub,mul_one]
  rw [show 2*r*t=2*(r*t) by ring] at p v
  omega

end E612.Odd.Scalar
