import Odd.Small

/-! Integer interpolation on a periodic triangular grid. The vertical
difference is constant on each triangle, even at the last step to a
grid line. No limiting argument or floating point arithmetic is used. -/
namespace E612.Odd.Grid

abbrev Surface := ℤ → ℤ → ℤ

def idx (m y z : ℤ) := 2*(z/m) + if y%m + z%m < m then 0 else 1

def slope (P : Surface) (j l : ℤ) :=
  P (j+l%2) (l/2+1) - P (j+l%2) (l/2)

def patch (P : Surface) (m i j a b : ℤ) :=
  if a+b < m then (m-a-b)*P i j + a*P (i+1) j + b*P i (j+1)
  else (m-b)*P (i+1) j + (m-a)*P i (j+1) + (a+b-m)*P (i+1) (j+1)

def height (P : Surface) (m x y : ℤ) := patch P m (x/m) (y/m) (x%m) (y%m)

variable {m n x y z f i j a b : ℤ} {P : Surface}

theorem rem (hm : 0 < m) (x : ℤ) : 0 ≤ x%m ∧ x%m < m :=
  ⟨Int.emod_nonneg _ hm.ne',Int.emod_lt_of_pos _ hm⟩

theorem loc (hm : 0 < m) (z : ℤ) :
    ((z+1)/m = z/m ∧ (z+1)%m = z%m+1) ∨
    (z%m+1 = m ∧ (z+1)/m = z/m+1 ∧ (z+1)%m = 0) := by
  have r := rem hm z
  have e := Int.emod_add_mul_ediv z m
  by_cases h : z%m+1 < m
  · have u : z+1 = z%m+1+m*(z/m) := by omega
    rw [u,Int.add_mul_ediv_left _ _ hm.ne',Int.add_mul_emod_self_left,
      Int.ediv_eq_zero_of_lt (by omega : 0 ≤ z%m+1) h,Int.emod_eq_of_lt (by omega : 0 ≤ z%m+1) h]
    simp
  · have u : z+1 = m*(z/m+1) := by rw [mul_add,mul_one]; omega
    exact Or.inr ⟨by omega,by rw [u,Int.mul_ediv_cancel_left _ hm.ne'],by rw [u]; simp⟩

theorem rise (P : Surface) (hm : 0 < m) (y z : ℤ) :
    height P m y (z+1) = height P m y z + slope P (y/m) (idx m y z) := by
  have ry := rem hm y
  have rz := rem hm z
  unfold height idx slope
  rcases loc hm z with h|h
  · rw [h.1,h.2]
    unfold patch
    by_cases e : y%m+z%m < m
    · simp only [ite_eq_left e,show (2*(z/m))%2=0 by omega,
        show (2*(z/m))/2=z/m by omega,add_zero]
      split
      · ring
      · have eq : m = y%m + (z%m+1) := by omega
        generalize y%m = A, z%m = B, y/m = I, z/m = J at *
        rw [eq]; ring
    · simp only [ite_eq_right e,ite_eq_right (by omega : ¬y%m+(z%m+1) < m),
        show (2*(z/m)+1)%2=1 by omega,show (2*(z/m)+1)/2=z/m by omega]; ring
  · rw [h.2.1,h.2.2]
    unfold patch
    simp only [add_zero,ite_eq_left ry.2]
    by_cases e : y%m+z%m < m
    · simp only [ite_eq_left e,show (2*(z/m))%2=0 by omega,
        show (2*(z/m))/2=z/m by omega,add_zero]
      rw [show y%m=0 by omega,show z%m=m-1 by omega]; ring
    · simp only [ite_eq_right e,show (2*(z/m)+1)%2=1 by omega,
        show (2*(z/m)+1)/2=z/m by omega]
      rw [show z%m=m-1 by omega]; ring

theorem idx_mono (hm : 0 < m) (y : ℤ) (h : z ≤ f) : idx m y z ≤ idx m y f := by
  have le : z/m ≤ f/m := by
    rw [Int.le_ediv_iff_mul_le hm]
    have := Int.emod_add_mul_ediv z m
    have := rem hm z
    rw [mul_comm]; omega
  by_cases e : z/m = f/m
  · have u := Int.emod_add_mul_ediv z m
    rw [e] at u
    have := Int.emod_add_mul_ediv f m
    unfold idx; split_ifs <;> omega
  · unfold idx; split_ifs <;> omega

theorem idx_near (hm : 0 < m) (y : ℤ) (h : z ≤ f+m) : idx m y z ≤ idx m y f+2 := by
  have h₁ := idx_mono hm y h
  unfold idx at h₁ ⊢
  have e : (f+m)/m=f/m+1 := by
    simpa only [mul_one] using Int.add_mul_ediv_left f 1 hm.ne'
  rw [e,show (f+m)%m=f%m by simpa only [mul_one] using Int.add_mul_emod_self_left f m 1] at h₁
  omega

theorem rotate (hm : 0 < m) (cy : ∀ i j, P i j = P j (n-i-j))
    (eq : x+y+z = m*n) (hx : 0 < x%m) (hy : 0 < y%m) (hz : 0 < z%m) :
    height P m x y = height P m y z := by
  have rx := rem hm x
  have ry := rem hm y
  have rz := rem hm z
  have he : x%m+y%m+z%m=m*(n-x/m-y/m-z/m) := by
    rw [mul_sub,mul_sub,mul_sub]
    have := Int.emod_add_mul_ediv x m
    have := Int.emod_add_mul_ediv y m
    have := Int.emod_add_mul_ediv z m
    omega
  have h₁ : 0 < n-x/m-y/m-z/m := pos_of_mul_pos_right (by omega : 0 < m*(n-x/m-y/m-z/m)) hm.le
  have h₂ : n-x/m-y/m-z/m < 3 :=
    lt_of_mul_lt_mul_left (by omega : m*(n-x/m-y/m-z/m) < m*3) hm.le
  unfold height patch
  by_cases u : n-x/m-y/m-z/m=1
  · rw [u,mul_one] at he
    rw [ite_eq_left (by omega : x%m+y%m < m),ite_eq_left (by omega : y%m+z%m < m),
      cy (x/m) (y/m),cy (x/m+1) (y/m),cy (x/m) (y/m+1),
      show n-x/m-y/m=z/m+1 by omega,show n-(x/m+1)-y/m=z/m by omega,
      show n-x/m-(y/m+1)=z/m by omega]
    generalize x%m=A, y%m=B, z%m=C, y/m=I, z/m=J at *
    rw [← he]; ring
  · rw [show n-x/m-y/m-z/m=2 by omega] at he
    rw [ite_eq_right (by omega : ¬x%m+y%m < m),ite_eq_right (by omega : ¬y%m+z%m < m),
      cy (x/m+1) (y/m),cy (x/m) (y/m+1),cy (x/m+1) (y/m+1),
      show n-(x/m+1)-y/m=z/m+1 by omega,show n-x/m-(y/m+1)=z/m+1 by omega,
      show n-(x/m+1)-(y/m+1)=z/m by omega]
    generalize x%m=A, y%m=B, z%m=C, y/m=I, z/m=J at *
    rw [show C = m*2-A-B by omega]; ring

/-- Add lower bounds for the consecutive vertical differences. -/
theorem sum_lower (P : Surface) (hm : 0 < m) (y z f D L v : ℤ)
    (h : z ≤ f)
    (hd : ∀ l, idx m y z ≤ l → l ≤ idx m y f → L ≤ v*(D+slope P (y/m) l)) :
    (f-z)*L ≤ v*(D*(f-z)+height P m y f-height P m y z) := by
  suffices ∀ i : ℕ, z+i ≤ f →
      (↑i:ℤ)*L ≤ v*(D*i+height P m y (z+i)-height P m y z) by
    have ht := this (f-z).toNat (by omega)
    rwa [Int.toNat_of_nonneg (by omega : 0 ≤ f-z),show z+(f-z)=f by omega] at ht
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi
    have a := ih (by omega)
    have b := hd (idx m y (z+i)) (idx_mono hm y (by omega)) (idx_mono hm y (by omega))
    rw [Int.natCast_succ,← add_assoc z,rise P hm]
    linarith only [a,b]

end E612.Odd.Grid
