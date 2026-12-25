import Odd.LightPairs
/-! Allocate half the variance of each vertex to each incident edge. Group a
light edge with its two neighbours. These three-edge groups are disjoint. -/
namespace E612.Odd.Scalar
open Finset
variable {r t k n d : ℕ} {a u : ℕ → ℕ}

def small (d : ℕ) (a : ℕ → ℕ) (i : ℕ) := 2*(a i+a (i+1)) < d
instance (d : ℕ) (a : ℕ → ℕ) (i : ℕ) : Decidable (small d a i) := by unfold small; infer_instance

noncomputable def charge (r d : ℕ) (a u : ℕ → ℕ) (i : ℕ) : ℚ :=
  square r a u i/2 + loss r d a u i + square r a u (i+1)/2

theorem Word.account (h : Word (2*r) d n a u) (hr : 2 ≤ r)
    (hd : d=t*(3*r-1)) :
    ∑ i ∈ range n, charge r d a u i =
      2*((r:ℚ)+1)*(3*r-1)*((∑ i ∈ range n, (a i:ℚ))-r*t*n) := by
  rw [h.identity hr hd]
  change _ = (∑ i ∈ range n, square r a u i) + (∑ i ∈ range n, loss r d a u i)
  have per : Function.Periodic (square r a u) n := by
    intro i; unfold square gap;rw [h.pa i,h.pu i]
  unfold charge
  rw [sum_add_distrib,sum_add_distrib,← sum_div,← sum_div,Circuit.shift per]
  linarith

theorem Word.safe (h : Word (2*r) d n a u) (i : ℕ) (q : ¬small d a i) :
    0 ≤ charge r d a u i := by
  have hv : 0 ≤ weight d a i := by
    unfold small at q;rw [weight,sub_nonneg];exact_mod_cast (not_lt.mp q)
  exact add_nonneg (add_nonneg (div_nonneg (square_pos _ _ _ _) (by norm_num)) (mul_nonneg hv (h.joint i)))
    (div_nonneg (square_pos _ _ _ _) (by norm_num))

theorem Word.aggregate (h : Word (2*r) d n a u) (p : ℕ → ℚ) (pos : ∀ i, 0 ≤ p i)
    (no : ∀ i < n, small d a (i+1) →
      0 ≤ p i + (charge r d a u i + charge r d a u (i+1) + charge r d a u (i+2))) :
    0 ≤ (∑ i ∈ range n, p i) + ∑ i ∈ range n, charge r d a u i := by
  let C := charge r d a u
  let L := small d a
  have per : Function.Periodic L n := by
    intro i; unfold L small; rw [show i+n+1=i+1+n by omega,h.pa i,h.pa (i+1)]
  have pc : Function.Periodic C n := by
    intro i; unfold C charge square loss gap weight
    rw [show i+n+1=i+1+n by omega,h.pa i,h.pa (i+1),h.pu i,h.pu (i+1)]
  let V := fun i => if L (i+1) then C i else 0
  let W := fun i => if L i then C (i+1) else 0
  have pv : Function.Periodic V n := by
    intro i;unfold V;simp only [show i+n+1=i+1+n by omega,pc i,per (i+1)]
  have pw : Function.Periodic W n := by
    intro i;unfold W;simp only [show i+n+1=i+1+n by omega,per i,pc (i+1)]
  have edge (i : ℕ) : W i + (if L (i+1) then C (i+1) else 0) + V (i+1) ≤ C (i+1) := by
    have e := h.eq i
    have x := h.eq (i+1)
    rw [show i+1+1=i+2 by omega,show i+1+2=i+2+1 by omega] at x
    have zz : ¬2*(a (i+1)+a (i+2)) < d → 0 ≤ C (i+1) := h.safe (i+1)
    simp only [W,V,L,small,show i+1+1=i+2 by omega]
    split_ifs <;> first | omega | (solve | simp) | simpa using zz (by omega)
  have step (i) (hi : i < n) : 0 ≤ p i + C (i+1) + V i - V (i+1) + W (i+1) - W i := by
    have group : 0 ≤ p i + (V i + (if L (i+1) then C (i+1) else 0) + W (i+1)) := by
      unfold V W
      split
      next h => exact no i hi h
      · simpa using pos i
    linarith only [edge i,group]
  have q := sum_nonneg (s:=range n) (fun i hi => step i (mem_range.mp hi))
  rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,sum_add_distrib,
    sum_add_distrib,Circuit.shift pc,Circuit.shift pv,Circuit.shift pw] at q
  change 0 ≤ _ + ∑ i ∈ range n, C i
  linarith only [q]

theorem Word.group (h : Word (2*r) d n a u) (hr : 2 ≤ r)
    (hd : d=t*(3*r-1)) (bad : failed r t n a) :
    ∃ i < n, small d a (i+1) ∧
      charge r d a u i + charge r d a u (i+1) + charge r d a u (i+2) < 0 := by
  by_contra! no
  have step := h.aggregate (fun _ => 0) (fun _ => le_rfl) (by simpa only [zero_add] using no)
  rw [h.account hr hd] at step
  simp only [sum_const_zero,zero_add] at step
  have hn : (∑ i ∈ range n, (a i:ℚ)) < r*t*(n:ℚ) := by unfold failed at bad;exact_mod_cast bad
  have pos : (2:ℚ) ≤ r := by exact_mod_cast hr
  exact step.not_gt (mul_neg_of_pos_of_neg
    (by have : (0:ℚ) < 3*r-1 := by linarith
        positivity) (sub_neg.mpr hn))

end E612.Odd.Scalar
