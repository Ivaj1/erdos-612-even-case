import Odd.LoopEnergy

/-! At a low excess, two neighbouring high excesses can help to fill
the triple. In summing, each positive part is counted exactly twice. -/
namespace E612.Odd.Flux
open Scalar Finset
variable {r t d n : ℕ} {a u : ℕ → ℕ}
set_option maxHeartbeats 2000000

theorem qp (a u : ℕ → ℕ) (i) : 0 ≤ q a u i := by unfold q; positivity

theorem point (h : Word (2*r) d n a u) (hr : 2 ≤ r) (ht : 2 ≤ t)
    (hd : d=t*(3*r-1)) (i) :
    ((r:ℚ)*t-(t-1))*(neg t u i:ℚ) ≤
    ((t:ℚ)-1)*(q a u i*neg t u i +
      q a u (i+1)*pos t u (i+1)+q a u (i+2)*pos t u (i+2)) := by
  have ht' : 0 < (t:ℚ)-1 := by exact sub_pos.mpr (by exact_mod_cast (show 1 < t by omega))
  have cover (j) : (a j:ℚ) ≤ q a u j*t + q a u j*pos t u j := by
    rw [← mul_add,← product h j]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show u j ≤ t+pos t u j by unfold pos;omega)) (qp _ _ _)
  have d0 : ((neg t u i):ℚ) ≤ (t:ℚ)-1 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show neg t u i + 1 ≤ t by have := h.full i;unfold neg;omega)
  have small : (a i:ℚ)*neg t u i ≤ ((t:ℚ)-1)*(q a u i*neg t u i) := by
    by_cases e : t ≤ u i
    · simp [neg,Nat.sub_eq_zero_of_le e]
    have lt : (u i:ℚ) ≤ (t:ℚ)-1 := by
      rw [le_sub_iff_add_le]
      exact_mod_cast (show u i+1 ≤ t by omega)
    rw [← product h i]
    linarith only [mul_le_mul_of_nonneg_right lt
      (mul_nonneg (qp a u i) (Nat.cast_nonneg (α:=ℚ) (neg t u i)))]
  have pair : q a u (i+1)+q a u (i+2) ≤ 2*r := by
    have e := h.joint (i+1)
    unfold gap at e
    unfold q
    rw [show i+1+1=i+2 by omega] at e
    linarith
  have eq : (a i:ℚ)+a (i+1)+a (i+2)=d+(u (i+1):ℚ) := by exact_mod_cast h.eq i
  have live : 1 ≤ (u (i+1):ℚ) := by exact_mod_cast h.full (i+1)
  have b : (r:ℚ)*t-(t-1) ≤ a i+q a u (i+1)*pos t u (i+1)+q a u (i+2)*pos t u (i+2) := by
    linarith only [balance hr hd,live,eq,cover (i+1),cover (i+2),mul_le_mul_of_nonneg_right pair
      (Nat.cast_nonneg (α:=ℚ) t)]
  have p (j) := mul_le_mul_of_nonneg_right d0
    (mul_nonneg (qp a u j) (Nat.cast_nonneg (α:=ℚ) (pos t u j)))
  linarith only [small,p (i+1),p (i+2),mul_le_mul_of_nonneg_right b
    (Nat.cast_nonneg (α:=ℚ) (neg t u i))]

noncomputable def speed (t n : ℕ) (a u : ℕ → ℕ) :=
  (∑ i ∈ range n, q a u i*neg t u i)+(∑ i ∈ range n, q a u i*pos t u i)

def cost (r t : ℕ) : ℚ := ((r:ℚ)*t-(t-1))/(t-1)

theorem pressure (h : Word (2*r) d n a u) (hr : 2 ≤ r) (ht : 2 ≤ t)
    (hd : d=t*(3*r-1)) (bad : failed r t n a) :
    2*cost r t*mass t n u < 3*speed t n a u+(t:ℚ)*(∑ i ∈ range n, gap r a u i) := by
  have rep : Function.Periodic (fun i => q a u i*pos t u i) n := by
    intro i
    simp only [q,pos,h.pa i,h.pu i]
  have rep' : Function.Periodic (fun i => q a u (i+1)*pos t u (i+1)) n := by
    intro i
    dsimp only
    rw [show i+n+1=i+1+n by omega]
    exact rep _
  have e := sum_le_sum (s:=range n) fun i _ => point h hr ht hd i
  have sh : ∑ i ∈ range n, q a u (i+2)*pos t u (i+2) =
      ∑ i ∈ range n, q a u (i+1)*pos t u (i+1) := Circuit.shift rep'
  rw [← mul_sum,← mul_sum,sum_add_distrib,sum_add_distrib,sh,Circuit.shift rep] at e
  have ht' : 0 < (t:ℚ)-1 := by exact sub_pos.mpr (by exact_mod_cast (show 1 < t by omega))
  have le : cost r t*mass t n u ≤ (∑ i ∈ range n, q a u i*neg t u i)+
      (∑ i ∈ range n, q a u i*pos t u i)+(∑ i ∈ range n, q a u i*pos t u i) := by
    unfold cost mass
    rw [div_mul_eq_mul_div,div_le_iff₀ ht',mul_comm _ ((t:ℚ)-1)]
    exact e
  unfold speed
  linarith only [le,momentum h t,sd bad]

end E612.Odd.Flux
