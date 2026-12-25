import Odd.JointShift

/-! A cancellation lemma for a translated row. F includes the linear part
of the height. Only the unmatched endpoints of the correction are charged. -/
namespace E612.Odd.Hex
open Finset
set_option maxHeartbeats 2200000

theorem slide (F : ℕ → ℤ) (n k : ℕ) :
    ∑ i ∈ range n, (F (i+k)-F i) = ∑ j ∈ range k, (F (n+j)-F j) := by
  have h := sum_range_add F k n
  rw [Nat.add_comm k n,sum_range_add F n k] at h
  simp only [sum_sub_distrib, Nat.add_comm _ k]
  linarith

theorem sum_window (F : ℕ → ℤ) (n k : ℕ) :
    ∑ i ∈ range n, (F (k+i+1)-F (k+i)) = F (k+n)-F k := by
  simpa only [Nat.add_assoc,Nat.add_zero] using sum_range_sub (fun i => F (k+i)) n

/-- The missing terms at both ends are bounded using the slopes there.
This avoids charging the full upper slope to a backward step. -/
theorem fringe (A B F : ℕ → ℤ) {X Y L : ℤ} {n k : ℕ}
    (left : ∀ i < k, 8544*(A i-X) ≤ min 0 ((k:ℤ)*(F (i+1)-F i-L)))
    (right : ∀ i < k, 8544*(Y-B (n+i)) ≤ min 0 ((k:ℤ)*(F (n+i+1)-F (n+i)-L))) :
    8544*((∑ i ∈ range k, A i)-(∑ i ∈ range k, B (n+i))-(k:ℤ)*(X-Y)) +
      (k:ℤ)*(F n-F k+k*L) ≤ ∑ i ∈ range n, (F (i+k)-F i) := by
  rw [slide]
  by_cases zero : k=0
  · simp [zero]
  let U (i) := 8544*(A i-X)
  let V (i) := 8544*(Y-B (n+i))
  have short (j) (hj : j ∈ range k) :
      (∑ i ∈ range k, U i)+(∑ i ∈ range k, V i) + (k:ℤ)*(F n-F k+k*L) ≤
      k*(F (n+j)-F j) := by
    have jk := mem_range.mp hj
    let m := k-j
    have jm : j+m=k := by unfold m; omega
    have aux (f : ℕ → ℤ) :
        ∑ i ∈ range k, f i = (∑ i ∈ range j, f i)+∑ i ∈ range m, f (j+i) := by
      rw [← sum_range_add, jm]
    have ul : ∑ i ∈ range j, U i ≤ 0 :=
      sum_nonpos fun i hi => le_trans (left i (lt_trans (mem_range.mp hi) jk)) (min_le_left _ _)
    have vr : ∑ i ∈ range m, V (j+i) ≤ 0 := by
      apply sum_nonpos
      intro i hi
      exact le_trans (right (j+i) (by have := mem_range.mp hi;omega)) (min_le_left _ _)
    have ur := sum_le_sum (s:=range m) fun i hi => show U (j+i) ≤
        (k:ℤ)*(F (j+i+1)-F (j+i)-L) from
      le_trans (left (j+i) (by have := mem_range.mp hi;omega)) (min_le_right _ _)
    have vl := sum_le_sum (s:=range j) fun i hi => show V i ≤
        (k:ℤ)*(F (n+i+1)-F (n+i)-L) from
      le_trans (right i (lt_trans (mem_range.mp hi) jk)) (min_le_right _ _)
    conv_rhs at ur => rw [← mul_sum,sum_sub_distrib,sum_window,sum_const,card_range,nsmul_eq_mul,jm]
    conv_rhs at vl => rw [← mul_sum,sum_sub_distrib,sum_window,sum_const,card_range,nsmul_eq_mul]
    rw [aux U,aux V]
    have eq := congrArg (fun t : ℕ => (t:ℤ)*k*L) jm
    push_cast at eq
    linarith only [ul,vr,ur,vl,eq]
  have h := sum_le_sum short
  rw [sum_const,card_range,nsmul_eq_mul] at h
  conv_rhs at h => rw [← mul_sum]
  have a := le_of_mul_le_mul_left h (by omega : (0:ℤ) < k)
  unfold U V at a
  simp only [← mul_sum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at a
  rw [sum_sub_distrib]
  linarith only [a]

theorem debt_slide (A B F I : ℕ → ℤ) {X Y C L : ℤ} {n k : ℕ}
    (kn : k ≤ n)
    (left : ∀ i < k, 8544*(A i-X) ≤ min 0
      ((k:ℤ)*(F (i+1)-F i+292944*(I (i+1)-I i)-L)))
    (right : ∀ i < k, 8544*(Y-B (n+i)) ≤ min 0
      ((k:ℤ)*(F (n+i+1)-F (n+i)+292944*(I (n+i+1)-I (n+i))-L)))
    (span : ∀ j < k, I (n+j)-I j ≤ 2)
    (localStep : ∀ i < n,
      8544*(A i-B i+C) ≤ (k:ℤ)*(F (i+1)-F i + 292944*(I (i+1)-I i))) :
    ∑ i ∈ range n, (8544*(A i-B (i+k)+C) - (F (i+k)-F i)) ≤
      (k:ℤ)*(8544*(X-Y+C)-k*L+585888) := by
  let J i := F i + 292944*I i
  have eqJ i : J (i+1)-J i = F (i+1)-F i+292944*(I (i+1)-I i) := by unfold J;ring
  have low := fringe A B J (n:=n) (k:=k) (X:=X) (Y:=Y) (L:=L)
    (fun i hi => by rw [eqJ];exact left i hi)
    (fun i hi => by rw [eqJ];exact right i hi)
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

end E612.Odd.Hex
