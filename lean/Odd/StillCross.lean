import Odd.MeshParallel

/-! A finite average of small translations. For a fixed layer transition and
a fixed orientation at most one translate crosses each family of grid lines. -/
namespace E612.Odd.Mesh.Still
open Finset Grid
variable {m x y z f a d v : ℤ}

def mark (m z f : ℤ) : ℤ := if z/m = f/m then 0 else 1

theorem mark_nonneg (m z f : ℤ) : 0 ≤ mark m z f := by unfold mark; split <;> omega

theorem cut_between (hm : 0 < m) (h : mark m z (z+v) ≠ 0) :
    ∃ q, z + min 0 v < m*q ∧ m*q ≤ z + max 0 v := by
  have a := rem hm z
  have b := rem hm (z+v)
  have e := Int.emod_add_mul_ediv z m
  have g := Int.emod_add_mul_ediv (z+v) m
  have ne : z/m ≠ (z+v)/m := by
    intro he
    simp [mark,he] at h
  rcases lt_or_gt_of_ne ne with hlo|hhi
  · refine ⟨(z+v)/m,?_⟩
    have hh := mul_le_mul_of_nonneg_left (show z/m+1 ≤ (z+v)/m by omega) hm.le
    rw [mul_add,mul_one] at hh
    omega
  · refine ⟨z/m,?_⟩
    have hh := mul_le_mul_of_nonneg_left (show (z+v)/m+1 ≤ z/m by omega) hm.le
    rw [mul_add,mul_one] at hh
    omega

def Dir (a : ℤ) := a = 1 ∨ a = -2 ∨ a = -1 ∨ a = 2

theorem only_one {i j K : ℕ} (hm : 0 < m) (hd : 0 < d) (wide : 2*d*(K+1) < m)
    (hv : -d ≤ v ∧ v ≤ d) (ha : Dir a) (hi : i < K) (hj : j < K)
    (e : mark m (z+a*d*i) (z+a*d*i+v) ≠ 0)
    (g : mark m (z+a*d*j) (z+a*d*j+v) ≠ 0) : i = j := by
  obtain ⟨s,hs⟩ := cut_between hm e
  obtain ⟨t,ht⟩ := cut_between hm g
  have li := mul_nonneg hd.le (Int.natCast_nonneg i)
  have lj := mul_nonneg hd.le (Int.natCast_nonneg j)
  have ui := mul_le_mul_of_nonneg_left (show (i:ℤ) ≤ K by omega) hd.le
  have uj := mul_le_mul_of_nonneg_left (show (j:ℤ) ≤ K by omega) hd.le
  have sep : m*s = m*t ∨ m*s+m ≤ m*t ∨ m*t+m ≤ m*s := by
    rcases lt_trichotomy s t with h|h|h
    · right; left; simpa [mul_add] using mul_le_mul_of_nonneg_left (show s+1 ≤ t by omega) hm.le
    · exact .inl (by rw [h])
    · right; right; simpa [mul_add] using mul_le_mul_of_nonneg_left (show t+1 ≤ s by omega) hm.le
  have gap : i = j ∨ d*i + d ≤ d*j ∨ d*j + d ≤ d*i := by
    rcases lt_trichotomy i j with h|h|h
    · right; left; simpa [mul_add] using mul_le_mul_of_nonneg_left (show (i:ℤ)+1 ≤ j by omega) hd.le
    · exact .inl h
    · right; right; simpa [mul_add] using mul_le_mul_of_nonneg_left (show (j:ℤ)+1 ≤ i by omega) hd.le
  rw [mul_assoc, mul_add, mul_one] at wide
  simp only [mul_assoc] at hs ht
  rcases ha with rfl|rfl|rfl|rfl <;> (try simp only [neg_mul,one_mul] at hs ht) <;> omega

theorem total_marks {K : ℕ} (hm : 0 < m) (hd : 0 < d) (wide : 2*d*(K+1) < m)
    (hv : -d ≤ v ∧ v ≤ d) (ha : Dir a) (z : ℤ) :
    ∑ i ∈ range K, mark m (z+a*d*i) (z+a*d*i+v) ≤ 1 := by
  by_cases ex : ∃ i ∈ range K, mark m (z+a*d*i) (z+a*d*i+v) ≠ 0
  · obtain ⟨i,hi,he⟩ := ex
    rw [sum_eq_single_of_mem i hi]
    · unfold mark; split <;> omega
    intro j hj ne
    by_contra g
    exact ne (only_one hm hd wide hv ha (mem_range.mp hj) (mem_range.mp hi) g he)
  push Not at ex
  rw [sum_eq_zero ex]
  omega

theorem floor_pair (hm : 0 < m) (y z : ℤ) :
    (y+z)/m = y/m+z/m+(if y%m+z%m < m then 0 else 1) := by
  have hy := rem hm y
  have hz := rem hm z
  have hu := rem hm (y+z)
  have e : y%m+z%m-(y+z)%m = m*((y+z)/m-y/m-z/m) := by
    rw [mul_sub,mul_sub]
    have := Int.emod_add_mul_ediv y m
    have := Int.emod_add_mul_ediv z m
    have := Int.emod_add_mul_ediv (y+z) m
    omega
  have a : ∀ q : ℤ, -m < m*q → m*q < 2*m → q = 0 ∨ q = 1 := by
    intro q h g
    by_contra! h'
    rcases (show q ≤ -1 ∨ 2 ≤ q by omega) with b|b
    · linarith only [h,mul_le_mul_of_nonneg_left b hm.le]
    · linarith only [g,mul_le_mul_of_nonneg_left b hm.le]
  rcases a ((y+z)/m-y/m-z/m) (by omega) (by omega) with h|h <;> rw [h] at e <;>
    simp only [mul_zero,mul_one] at e <;> split <;> omega

theorem same_cell (hm : 0 < m) (h : mark m z f = 0) (g : mark m (y+z) (y+f) = 0) :
    idx m y z = idx m y f := by
  simp only [mark,ite_eq_left_iff,one_ne_zero,imp_false,not_not] at h g
  rw [floor_pair hm,floor_pair hm] at g
  unfold idx
  omega

end E612.Odd.Mesh.Still
