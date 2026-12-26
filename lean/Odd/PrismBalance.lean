import Odd.LinkRow

/-! A row may transfer a fixed nonnegative amount from the near
endpoint to the far endpoint. The sum over cuts contains one more near
term per offset on average. This is the asymmetric form of Link.coupled_slide. -/
namespace E612.Odd.Prism.Balance
open Finset Hex
set_option maxHeartbeats 5000000

private theorem cancel (k : ℕ) :
    ∑ j ∈ range k, (2*(j:ℤ)-k) = -(k:ℤ) := by
  have aux (n : ℕ) : ∑ j ∈ range n, 2*(j:ℤ) = (n:ℤ)*(n-1:ℤ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,ih]
      push_cast
      ring
  rw [sum_sub_distrib,aux,sum_const,card_range,nsmul_eq_mul]
  ring

theorem coupled_slide (A B F I : ℕ → ℤ) {M C D : ℤ} {n k : ℕ}
    (kn : k ≤ n) (hd : 0 ≤ D)
    (paired : ∀ i < k, 8544*(A i-B (n+i)+C-M) ≤
      min ((k:ℤ)*(F (i+1)-F i+292944*(I (i+1)-I i))-D)
          ((k:ℤ)*(F (n+i+1)-F (n+i)+292944*(I (n+i+1)-I (n+i)))+D))
    (span : ∀ j < k, I (n+j)-I j ≤ 2)
    (localStep : ∀ i < n,
      8544*(A i-B i+C) ≤ (k:ℤ)*(F (i+1)-F i + 292944*(I (i+1)-I i))) :
    ∑ i ∈ range n, (8544*(A i-B (i+k)+C) - (F (i+k)-F i)) ≤
      (k:ℤ)*(8544*M+585888) := by
  let J i := F i + 292944*I i
  have eqJ i : J (i+1)-J i = F (i+1)-F i+292944*(I (i+1)-I i) := by unfold J;ring
  let V (i : ℕ) := 8544*(A i-B (n+i)+C-M)
  have low : (∑ i ∈ range k, V i)+(k:ℤ)*(J n-J k) ≤ ∑ i ∈ range n, (J (i+k)-J i) := by
    rw [slide]
    by_cases zero : k=0
    · simp [zero]
    have each (j) (hj : j ∈ range k) :
        (∑ i ∈ range k, V i)+(k:ℤ)*(J n-J k) ≤ k*(J (n+j)-J j)+(2*(j:ℤ)-k)*D := by
      have jk := mem_range.mp hj
      let l := k-j
      have e : j+l=k := by unfold l; omega
      have a := sum_le_sum (s:=range j) fun i hi => show V i ≤
          (k:ℤ)*(J (n+i+1)-J (n+i))+D from by
        rw [eqJ]
        exact (paired i (lt_trans (mem_range.mp hi) jk)).trans (min_le_right _ _)
      have b := sum_le_sum (s:=range l) fun i hi => show V (j+i) ≤
          (k:ℤ)*(J (j+i+1)-J (j+i))-D from by
        rw [eqJ]
        exact (paired (j+i) (by have := mem_range.mp hi; omega)).trans (min_le_left _ _)
      conv_rhs at a => rw [sum_add_distrib,← mul_sum,sum_window,sum_const,card_range,nsmul_eq_mul]
      conv_rhs at b => rw [sum_sub_distrib,← mul_sum,sum_window,e,sum_const,card_range,nsmul_eq_mul]
      conv_lhs => lhs; rw [← e, sum_range_add]
      have hz : (j:ℤ)+l = k := by exact_mod_cast e
      linarith only [a,b,congrArg (fun x : ℤ => x*D) hz]
    have h := sum_le_sum each
    rw [sum_const,card_range,nsmul_eq_mul] at h
    conv_rhs at h => rw [sum_add_distrib,← mul_sum,← sum_mul,cancel]
    have hh := le_trans h (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Int.natCast_nonneg _)) hd))
    exact le_of_mul_le_mul_left hh (by omega : (0:ℤ) < k)
  unfold V at low
  rw [← mul_sum,sum_sub_distrib,sum_add_distrib,sum_sub_distrib,sum_const,sum_const,
    card_range,nsmul_eq_mul,nsmul_eq_mul] at low
  let m := n-k
  have em : k+m=n := by unfold m; omega
  have inner := sum_le_sum (s:=range m) fun i hi => show 8544*(A (k+i)-B (k+i)+C) ≤
      (k:ℤ)*(J (k+i+1)-J (k+i)) from by
    rw [eqJ]
    exact localStep (k+i) (by have := mem_range.mp hi;omega)
  rw [← mul_sum,← mul_sum,sum_window,em] at inner
  have excess := sum_le_sum (s:=range k) (fun j hj => span j (mem_range.mp hj))
  rw [← slide,sum_const,card_range,nsmul_eq_mul] at excess
  have bf := slide B n k
  rw [sum_sub_distrib,sum_sub_distrib] at bf
  have hA := sum_range_add A k m
  have hB := sum_range_add B k m
  rw [em] at hA hB
  have move : (∑ i ∈ range n, (J (i+k)-J i)) =
      (∑ i ∈ range n, (F (i+k)-F i))+292944*(∑ i ∈ range n, (I (i+k)-I i)) := by
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold J;ring
  rw [move] at low
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_range,sum_sub_distrib] at inner
  rw [sum_sub_distrib,← mul_sum,sum_add_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  have eq := congrArg (fun x : ℕ => (x:ℤ)*C) em
  push_cast at eq
  linarith only [bf,hA,hB,inner,low,excess,eq]

end E612.Odd.Prism.Balance
