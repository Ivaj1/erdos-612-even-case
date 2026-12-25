import Odd.BalancedCycle

/-! Redistribution to isolated small pairs. A strict gap in the pair
bound is necessary at such a pair, in addition to small total mass. -/
namespace E612.Odd.Scalar
open Finset
variable {r t k n d : ℕ} {a u : ℕ → ℕ}

noncomputable def loss (r d : ℕ) (a u : ℕ → ℕ) (i : ℕ) : ℚ :=
  weight d a i * (gap r a u i+gap r a u (i+1))
noncomputable def square (r : ℕ) (a u : ℕ → ℕ) (i : ℕ) : ℚ :=
  2*(u i:ℚ)*(gap r a u i)^2
noncomputable def draw (r d : ℕ) (a u : ℕ → ℕ) (i : ℕ) : ℚ :=
  if 2*(a i+a (i+1)) < d then square r a u i + square r a u (i+1) else 0

theorem square_pos (r : ℕ) (a u : ℕ → ℕ) (i : ℕ) : 0 ≤ square r a u i := by
  unfold square; positivity

theorem Word.isolated (h : Word k d n a u) (i : ℕ)
    (light : 2*(a i+a (i+1)) < d) : d < 2*(a (i+1)+a (i+2)) := by
  have := h.eq i
  omega

theorem Word.draw_le (h : Word k d n a u) (r : ℕ) :
    ∑ i ∈ range n, draw r d a u i ≤ ∑ i ∈ range n, square r a u i := by
  let reserve (i : ℕ) := if 2*(a i+a (i+1)) < d then 0 else square r a u i
  have rep : Function.Periodic reserve n := by
    intro i
    unfold reserve square gap
    rw [h.pa i,h.pu i,show i+n+1=i+1+n by omega,h.pa (i+1)]
  have move : ∑ i ∈ range n, (draw r d a u i + reserve i) ≤
      ∑ i ∈ range n, (square r a u i + reserve (i+1)) := by
    apply sum_le_sum
    intro i _
    unfold draw reserve
    rw [show i+1+1=i+2 by omega]
    have := square_pos r a u (i+1)
    by_cases b : 2*(a i+a (i+1)) < d
    · rw [ite_eq_left b,ite_eq_left b,ite_eq_right (not_lt_of_ge (h.isolated i b).le),add_zero]
    rw [ite_eq_right b,ite_eq_right b,zero_add]
    split <;> linarith
  rw [sum_add_distrib,sum_add_distrib,Circuit.shift rep] at move
  exact le_of_add_le_add_right move

theorem rounding (hu : 0 < u i) : 2*gap r a u i ≤ square r a u i := by
  have hp : (0:ℚ) < u i := by exact_mod_cast hu
  by_cases e : r*u i ≤ a i
  · have le : (r:ℚ)*u i ≤ a i := by exact_mod_cast e
    have g : gap r a u i ≤ 0 := sub_nonpos.mpr ((le_div_iff₀ hp).mpr le)
    linarith only [g,square_pos r a u i]
  have le : (a i:ℚ)+1 ≤ r*(u i:ℚ) := by exact_mod_cast (Nat.lt_of_not_ge e)
  have mul : 1 ≤ (u i:ℚ)*gap r a u i := by
    unfold gap
    rw [mul_sub,mul_div_cancel₀ _ hp.ne']
    linarith
  have g : 0 ≤ gap r a u i := sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith))
  unfold square
  nlinarith only [mul_le_mul_of_nonneg_right mul g]

theorem Word.bad_edge (h : Word (2*r) d n a u) (hr : 2 ≤ r)
    (hd : d=t*(3*r-1)) (bad : failed r t n a) :
    ∃ i < n, loss r d a u i + draw r d a u i < 0 := by
  have hn : (∑ i ∈ range n, (a i:ℚ)) < r*t*(n:ℚ) := by unfold failed at bad;exact_mod_cast bad
  have pos : (2:ℚ) ≤ r := by exact_mod_cast hr
  have e : 2*((r:ℚ)+1)*(3*r-1)*((∑ i ∈ range n, (a i:ℚ))-r*t*n) < 0 :=
    mul_neg_of_pos_of_neg (by have : (0:ℚ) < 3*r-1 := by linarith
                              positivity) (sub_neg.mpr hn)
  rw [h.identity hr hd] at e
  change (∑ i ∈ range n, square r a u i) + (∑ i ∈ range n, loss r d a u i) < 0 at e
  by_contra! nonneg
  have q := sum_nonneg (s:=range n) (fun i hi => nonneg i (mem_range.mp hi))
  rw [sum_add_distrib] at q
  linarith only [q,e,h.draw_le r]

theorem Word.light (h : Word (2*r) d n a u) (hr : 2 ≤ r)
    (hd : d=t*(3*r-1)) (bad : failed r t n a) :
    ∃ i < n, 2*(a i+a (i+1))+2 < d ∧ 0 < gap r a u i+gap r a u (i+1) ∧
      2*gap r a u i+2*gap r a u (i+1) ≤ square r a u i+square r a u (i+1) ∧
      loss r d a u i + square r a u i + square r a u (i+1) < 0 := by
  obtain ⟨i,hi,neg⟩ := h.bad_edge hr hd bad
  have q := h.joint i
  have s := square_pos r a u i
  have z := square_pos r a u (i+1)
  have le : 2*(a i+a (i+1)) < d := by
    by_contra! e
    have hv : 0 ≤ weight d a i := by unfold weight;rw [sub_nonneg];exact_mod_cast e
    rw [draw,ite_eq_right e.not_gt,add_zero,loss] at neg
    exact neg.not_ge (mul_nonneg hv q)
  rw [draw,ite_eq_left le] at neg
  have low := add_le_add (rounding (r:=r) (a:=a) (h.full i))
    (rounding (r:=r) (a:=a) (h.full (i+1)))
  refine ⟨i,hi,?_,?_,low,by linarith only [neg]⟩
  · by_contra! e
    have hv : 0 ≤ weight d a i+2 := by
      have ep : (d:ℚ) ≤ 2*((a i:ℚ)+a (i+1))+2 := by exact_mod_cast e
      unfold weight; linarith
    unfold loss at neg
    linarith only [mul_nonneg hv q,low,neg]
  · unfold loss at neg
    by_contra! e
    rw [le_antisymm e q,mul_zero] at neg
    linarith

end E612.Odd.Scalar
