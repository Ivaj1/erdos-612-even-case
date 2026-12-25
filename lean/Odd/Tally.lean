import Odd.Peak

/-! A sharp bound with a local correction. Only light pairs with a large
excess in an adjacent outer layer are charged. -/
namespace E612.Odd.Scalar
open Finset
variable {r t n d U : ℕ} {a u : ℕ → ℕ}

def alarm (d U : ℕ) (a u : ℕ → ℕ) (i : ℕ) : ℕ :=
  if small d a (i+1) ∧ (U < u i ∨ U < u (i+3)) then 1 else 0

def tally (d U n : ℕ) (a u : ℕ → ℕ) := ∑ i ∈ range n, alarm d U a u i

theorem Word.overdraft (h : Word (2*r) d n a u) (i : ℕ) :
    -(2*(r:ℚ)*d) ≤ charge r d a u i := by
  have s : 0 ≤ weight d a i+d := by
    rw [weight,sub_add_cancel];positivity
  have e := h.joint i
  have q : gap r a u i+gap r a u (i+1) ≤ 2*r := by
    linarith only [h.gap_lt r i,h.gap_lt r (i+1)]
  unfold charge loss
  linarith only [mul_nonneg s e,
    mul_le_mul_of_nonneg_left q (show (0:ℚ) ≤ d by positivity),square_pos r a u i,square_pos r a u (i+1)]

theorem Word.cover (h : Word (2*r) d n a u)
    (lo : 0 < U) (hi : U ≤ 16) (dd : 2*r*U ≤ d) :
    0 ≤ 2*(r:ℚ)*d*tally d U n a u + ∑ i ∈ range n, charge r d a u i := by
  unfold tally
  rw [Nat.cast_sum,mul_sum]
  apply h.aggregate _ (fun i => by positivity)
  intro i _ light
  unfold alarm
  split
  next =>
    have safe : ¬small d a i := by
      intro l
      exact (h.isolated i l).not_ge light.le
    have other : ¬small d a (i+2) := (h.isolated (i+1) light).le.not_gt
    rw [Nat.cast_one,mul_one]
    linarith only [h.safe _ safe,h.safe _ other,h.overdraft (i+1)]
  next no =>
    push Not at no
    obtain ⟨p,q⟩ := no light
    rw [Nat.cast_zero,mul_zero,zero_add]
    exact h.peak_cost i lo hi dd light p q

theorem Word.count (h : Word (2*r) d n a u) (hr : 2 ≤ r) (hd : d=t*(3*r-1))
    (lo : 0 < U) (hi : U ≤ 16) (dd : 2*r*U ≤ d) :
    (r+1)*(r*t*n) ≤ (r+1)*(∑ i ∈ range n, a i) + r*t*tally d U n a u := by
  have e := h.cover lo hi dd
  have pos : (2:ℚ) ≤ r := by exact_mod_cast hr
  have v : (0:ℚ) < 2*(3*(r:ℚ)-1) := by linarith
  have q : (d:ℚ)=t*(3*(r:ℚ)-1) := by rw [hd];push_cast [Nat.cast_sub (by omega : 1 ≤ 3*r)];rfl
  rw [h.account hr hd,q] at e
  have claim : ((r:ℚ)+1)*(r*t*n) ≤ ((r:ℚ)+1)*(∑ i ∈ range n, (a i:ℚ)) + r*t*tally d U n a u := by
    apply le_of_mul_le_mul_left _ v
    linarith only [e]
  exact_mod_cast claim

theorem Word.sparse (h : Word (2*r) d n a u) (U : ℕ) :
    3*tally d U n a u ≤ n := by
  let p := alarm d U a u
  have per : Function.Periodic p n := by
    intro i;unfold p alarm small
    simp only [show i+n+1=i+1+n by omega,show i+1+n+1=i+1+1+n by omega,
      show i+n+3=i+3+n by omega,h.pa _,h.pu _]
  have per' : Function.Periodic (fun i => p (i+1)) n := fun i => by
    dsimp only;rw [show i+n+1=i+1+n by omega,per]
  have sh : (∑ i ∈ range n, p (i+2)) = ∑ i ∈ range n, p (i+1) := Circuit.shift per'
  have tri (i : ℕ) : p i+p (i+1)+p (i+2) ≤ 1 := by
    have e : a (i+1)+a (i+2)+a (i+3) = d+u (i+2) := h.eq (i+1)
    have z : a (i+2)+a (i+3)+a (i+4) = d+u (i+3) := h.eq (i+2)
    simp only [p,alarm,small,show i+1+1=i+2 by omega,show i+2+1=i+3 by omega,show i+3+1=i+4 by omega]
    split_ifs <;> omega
  have q := sum_le_sum (s:=range n) (fun i _ => tri i)
  rw [sum_const,card_range,smul_eq_mul,sum_add_distrib,sum_add_distrib,sh,Circuit.shift per] at q
  change 3*(∑ i ∈ range n, p i) ≤ n
  omega

end E612.Odd.Scalar
