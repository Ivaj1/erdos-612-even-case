import Odd.Heavy
import Odd.Tally

/-! Pack intervals of three around the right-hand exterior widths.
All weights below are nonnegative. -/
namespace E612.Odd.Discharge
open Scalar Finset

variable {r t d n U : ℕ} {a u f C : ℕ → ℕ}

theorem once (fp : Function.Periodic f n) (cp : Function.Periodic C n)
    (disjoint : ∀ i, f i+f (i+1)+f (i+2) ≤ 1) (k : ℕ) :
    ∑ i ∈ range n, f i * (C (i+k)+C (i+k+1)+C (i+k+2)) ≤ ∑ i ∈ range n, C i := by
  have per (l : ℕ) : Function.Periodic (fun i => f i*C (i+k+l)) n := by
    intro i
    dsimp only
    rw [fp i,show i+n+k+l=i+k+l+n by omega,cp]
  have s := sum_le_sum (s:=range n) fun i _ => Nat.mul_le_mul_right (C (i+k+2)) (disjoint i)
  simp only [add_mul,one_mul,sum_add_distrib] at s
  have e := rotate_total _ (per 0) 2
  have z := rotate_total _ (per 1) 1
  have w := rotate_total C cp (k+2)
  simp only [add_zero,show ∀ i, 2+i=i+2 by intro i;omega,
    show ∀ i, i+2+k=i+k+2 by intro i;omega] at e
  simp only [show ∀ i, 1+i=i+1 by intro i;omega,
    show ∀ i, i+1+k+1=i+k+2 by intro i;omega] at z
  simp only [show ∀ i, k+2+i=i+k+2 by intro i;omega] at w
  simp only [mul_add,sum_add_distrib]
  omega

theorem isolated (h : Word (2*r) d n a u) (U i : ℕ) :
    alarm d U a u i + alarm d U a u (i+1)+alarm d U a u (i+2) ≤ 1 := by
  have e : a (i+1)+a (i+2)+a (i+3) = d+u (i+2) := h.eq (i+1)
  have z : a (i+2)+a (i+3)+a (i+4) = d+u (i+3) := h.eq (i+2)
  simp only [alarm,small,show i+1+1=i+2 by omega,show i+2+1=i+3 by omega,show i+3+1=i+4 by omega]
  split_ifs <;> omega

def spare (a u : ℕ → ℕ) (i : ℕ) := value a u i-6

theorem reserve (b : Band r t d) (h : Word (2*r) d n a u) (U : ℕ) :
    tally d U n a u*(5*d+9*t-18) ≤ ∑ i ∈ range n, spare a u i := by
  have fp : Function.Periodic (alarm d U a u) n := by
    intro i;unfold alarm small
    simp only [show i+n+1=i+1+n by omega,show i+1+n+1=i+1+1+n by omega,
      show i+n+3=i+3+n by omega,h.pa _,h.pu _]
  have cp : Function.Periodic (spare a u) n := by
    intro i;unfold spare value;rw [h.pa,h.pu]
  unfold tally
  rw [sum_mul]
  refine le_trans (sum_le_sum ?_) (once fp cp (isolated h U) 2)
  intro i _
  by_cases e : alarm d U a u i = 0
  · simp only [e,zero_mul,le_refl]
  have high : d < 2*a (i+3) := by
    have z : a (i+1)+a (i+2)+a (i+3) = d+u (i+2) := h.eq (i+1)
    by_contra! no
    have ns : ¬small d a (i+1) := by unfold small;rw [show i+1+1=i+2 by omega];omega
    simp [alarm,ns] at e
  have w := heavy b h (i+1) high
  apply Nat.mul_le_mul_left
  unfold spare
  rw [show i+2+1=i+1+2 by omega,show i+2+2=i+1+3 by omega]
  change 5*d+9*t-18 ≤ value a u (i+1+1)-6 + _ + _
  omega

theorem pack (b : Band r t d) (h : Word (2*r) d n a u) (U : ℕ) :
    8*(r*t*n)+t*tally d U n a u ≤
      8*(∑ i ∈ range n, a i)+(5*(r*t)+t-6)*(n-3*tally d U n a u) := by
  have e := reserve b h U
  have z := h.total
  have v : (∑ i ∈ range n, spare a u i) + n*6 =
      (∑ i ∈ range n, u i)+5*(∑ i ∈ range n, a i) := by
    have one (i : ℕ) : spare a u i+6=u i+5*a i := by
      have := h.live i;have := h.full i;unfold spare value;omega
    have s := sum_congr (s₁:=range n) rfl (fun i _ => one i)
    rwa [sum_add_distrib,sum_add_distrib,sum_const,card_range,smul_eq_mul,← mul_sum] at s
  have w := b.total
  have := b.bot
  have pos : 6 ≤ 5*(r*t)+t := by rw [mul_assoc] at w;omega
  have key : 18 ≤ 5*d+9*t := by omega
  have x := congrArg (· * n) w
  have y := congrArg (· * tally d U n a u) w
  have sp := h.sparse U
  zify [key,pos,sp] at e z v x y ⊢
  linarith only [e,z,v,x,y]

end E612.Odd.Discharge
