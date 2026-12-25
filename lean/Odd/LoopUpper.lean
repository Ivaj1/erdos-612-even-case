import Odd.LoopSpan

/-! Twice the oriented area is bounded by a quadratic function of the
total downward displacement. This uses the common phase deficit and
does not require the polygon to be simple. -/
namespace E612.Odd.Flux
open Scalar Finset
variable {r t d s : ℕ} {a u : ℕ → ℕ}
set_option maxHeartbeats 3000000

def strip (r t s i : ℕ) (a u : ℕ → ℕ) :=
  ∑ j ∈ range s, cross r t a u (i+3*j)

theorem sum_strips (h : Word (2*r) d (3*s) a u) (t : ℕ) :
    strip r t s 1 a u + strip r t s 2 a u + strip r t s 3 a u = area r t (3*s) a u := by
  let f := cross r t a u
  have rep : Function.Periodic f (3*s) := fun i => by unfold f cross;rw [h.pa i,h.pu i]
  suffices ∀ k, strip r t k 1 a u + strip r t k 2 a u + strip r t k 3 a u =
      ∑ i ∈ range (3*k), f (i+1) by
    rw [this s,Circuit.shift rep]
    rfl
  intro k
  induction k with
  | zero => simp [strip]
  | succ k ih =>
    unfold strip at *
    rw [sum_range_succ,sum_range_succ,sum_range_succ,Nat.mul_succ,sum_range_succ,
      sum_range_succ,sum_range_succ]
    rw [show 3*k+1=1+3*k by omega,show 1+3*k+1=2+3*k by omega,
      show 3*k+2+1=3+3*k by omega]
    unfold f at *
    linarith only [ih]

theorem strip_estimate (h : Word (2*r) d (3*s) a u) (hr : 2 ≤ r) (hd : d=t*(3*r-1))
    (i : ℕ) :
    ∃ M : ℚ, (a (i+1):ℚ) ≤ M ∧ strip r t s (i+1) a u ≤
      (mass t (3*s) u - debt t s (i+1) u - shortfall r t (3*s) a)*debt t s (i+1) u -
        (M-r*t)*shortfall r t (3*s) a := by
  obtain ⟨M,m,pk⟩ := peak h t (i+1)
  refine ⟨M,by exact_mod_cast m,?_⟩
  let P := (M:ℚ)-r*t
  let B := (debt t s (i+1+1) u:ℚ)+credit t s (i+1+2) u
  have aux (j) (hj : j ∈ range s) :
      cross r t a u (i+1+3*j) ≤
      P*(pos t u (i+1+3*j):ℚ) + (B-P)*(neg t u (i+1+3*j):ℚ) := by
    obtain ⟨le,ge⟩ := pk j (mem_range.mp hj)
    have p : (a (i+1+3*j):ℚ) - r*t ≤ P := by
      unfold P
      linarith only [show (a (i+1+3*j):ℚ) ≤ M by exact_mod_cast le]
    have q : r*(t:ℚ) - a (i+1+3*j) ≤ B-P := by
      have hq : (M:ℚ) ≤ (a (i+1+3*j):ℚ)+debt t s (i+1+1) u+credit t s (i+1+2) u :=
        by exact_mod_cast ge
      unfold B P
      linarith only [hq]
    rw [cross,vel]
    linarith only [mul_le_mul_of_nonneg_right p (Nat.cast_nonneg (α:=ℚ) (pos t u (i+1+3*j))),
      mul_le_mul_of_nonneg_right q (Nat.cast_nonneg (α:=ℚ) (neg t u (i+1+3*j)))]
  have total := sum_le_sum aux
  rw [sum_add_distrib,← mul_sum,← mul_sum,← Nat.cast_sum,← Nat.cast_sum] at total
  change strip r t s (i+1) a u ≤ P*credit t s (i+1) u+(B-P)*debt t s (i+1) u at total
  have eq : B = mass t (3*s) u - debt t s (i+1) u - shortfall r t (3*s) a := by
    unfold B
    rw [show i+1+2=i+1+1+1 by omega]
    have e := buckets h t (i+1)
    rw [show i+1+2=i+1+1+1 by omega] at e
    linarith only [phase h hr hd (i+1+1),e]
  rw [← eq,← phase h hr hd i]
  unfold P at *
  linarith only [total]

theorem upper (h : Word (2*r) d (3*s) a u) (hr : 2 ≤ r) (hd : d=t*(3*r-1))
    (bad : failed r t (3*s) a) :
    3*area r t (3*s) a u ≤ 2*(mass t (3*s) u)^2 := by
  obtain ⟨x,hx,ex⟩ := strip_estimate h hr hd 0
  obtain ⟨y,hy,ey⟩ := strip_estimate h hr hd 1
  obtain ⟨z,hz,ez⟩ := strip_estimate h hr hd 2
  let D := shortfall r t (3*s) a
  let N := mass t (3*s) u
  let I : ℚ := debt t s 1 u
  let J : ℚ := debt t s 2 u
  let K : ℚ := debt t s 3 u
  have eq : I+J+K=N := buckets h t 1
  have non : 0 ≤ I := Nat.cast_nonneg _
  have mid : 0 ≤ K := Nat.cast_nonneg _
  have pos' : (t:ℚ) ≤ u 2 + J := by
    have sp : 0 < s := by have := h.pos;omega
    have q : neg t u 2 ≤ debt t s 2 u := by
      have e := single_le_sum (f:=fun j => neg t u (2+3*j)) (s:=range s)
        (fun _ _ => Nat.zero_le _) (show 0 ∈ range s from mem_range.mpr sp)
      simpa [debt,stripe] using e
    unfold J
    exact_mod_cast (show t ≤ u 2+debt t s 2 u by unfold neg at q;omega)
  have pair : (a 1:ℚ)+a 2+a 3=d+(u 2:ℚ) := by exact_mod_cast h.eq 1
  have above : 3*(r:ℚ)*t ≤ x+y+z+N := by
    norm_num at hx hy hz
    linarith only [balance hr hd,hx,hy,hz,pos',pair,eq,non,mid]
  change strip r t s 1 a u ≤ (N-I-D)*I-(x-r*t)*D at ex
  change strip r t s 2 a u ≤ (N-J-D)*J-(y-r*t)*D at ey
  change strip r t s 3 a u ≤ (N-K-D)*K-(z-r*t)*D at ez
  change 3*area r t (3*s) a u ≤ 2*N^2
  have pay := mul_le_mul_of_nonneg_right above (show 0 ≤ D from (sd bad).le)
  have e := sum_strips h t
  rw [← eq] at pay ex ey ez ⊢
  linarith only [pay,ex,ey,ez,e,sq_nonneg (I-J),sq_nonneg (J-K),sq_nonneg (K-I)]

end E612.Odd.Flux
