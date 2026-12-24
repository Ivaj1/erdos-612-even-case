import Odd.FourCheck

/-! The 61-unit triangular certificate for t = 4. This version separates
the upper envelope and uses the interpolation in Grid.lean. -/
namespace E612.Odd.Four
open Grid

variable {T : Data} {i j l w u f b : ℤ}

theorem Data.g_bounds (T : Data) (i j u : ℤ) : 0 ≤ T.g i j u ∧ T.g i j u ≤ 5481 := by
  unfold g Grid.read; split <;> omega

theorem Data.P_bounds (T : Data) (i j : ℤ) : 0 ≤ T.P i j ∧ T.P i j ≤ 65535 := by
  unfold P Grid.read; omega

theorem Data.Checked.grid (h : T.Checked) {i j : ℤ}
    (hi : 0 ≤ i) (hi' : i < 61) (hj : 0 ≤ j) (hj' : j < 61) :
    T.P i j = T.P j (61-i-j) ∧ 609 ≤ 1024+T.P i (j+1)-T.P i j := by
  have row := h j.toNat (by omega)
  rw [Int.toNat_of_nonneg hj,Data.row,Bool.and_eq_true] at row
  exact of_decide_eq_true (get row.1 hi hi')

theorem Data.Checked.cyclic (h : T.Checked) (i j : ℤ) : T.P i j = T.P j (61-i-j) := by
  have e := (h.grid (i:=i%61) (j:=j%61) (by omega) (by omega) (by omega) (by omega)).1
  unfold Data.P at e ⊢
  rwa [show i%61%61=i%61 by omega,show j%61%61=j%61 by omega,
    show (61-i%61-j%61)%61=(61-i-j)%61 by omega] at e

theorem Data.Checked.gradient (h : T.Checked) (j l : ℤ) : 609 ≤ 1024+slope T.P j l := by
  have grad : ∀ a b, 609 ≤ 1024 + T.P a (b+1) - T.P a b := by
    intro a b
    have e := (h.grid (i:=a%61) (j:=b%61) (by omega) (by omega) (by omega) (by omega)).2
    unfold Data.P at e ⊢
    rwa [show a%61%61=a%61 by omega,show b%61%61=b%61 by omega,
      show (b%61+1)%61=(b+1)%61 by omega] at e
  unfold Grid.slope
  rw [← add_sub_assoc]
  exact grad _ _

theorem Data.Checked.transfer (h : T.Checked) (hj : 0 ≤ j) (hj' : j < 61)
    (hl : 0 ≤ l) (hl' : l < 121-2*j)
    (hu : 1 ≤ u) (hu' : u ≤ 13) (hw : 1 ≤ w) (hw' : w < 13)
    (hf : feasible j l u w)
    (ho : 0 ≤ f) (ho' : f < 121-2*j)
    (he : (w < 4 ∧ l-2 ≤ f ∧ f ≤ b ∧ b ≤ l) ∨
      (4 < w ∧ l ≤ b ∧ b ≤ f ∧ f ≤ l+2) ∨ (w = 4 ∧ f = l ∧ b = l)) :
    T.g (ix j l) (2*j+l%2) u - T.g j f w ≤ (w-4)*(1024+slope T.P j b) := by
  have row := h j.toNat (by omega)
  rw [Int.toNat_of_nonneg hj,Data.row,Bool.and_eq_true] at row
  have q := get (get row.2 hl hl') (i:=w-1) (by omega) (by omega)
  simp only [sub_add_cancel,Data.edge,ite_eq_left hf.1,Bool.and_eq_true] at q
  have top := get q.1 (i:=u-1) (by omega) (by omega)
  simp only [sub_add_cancel,ite_eq_left hf.2,decide_eq_true_eq] at top
  obtain ⟨a,z,ha,hz,ef,eb⟩ : ∃ a z, (0 ≤ a ∧ a < 3) ∧ (0 ≤ z ∧ z < a+1) ∧
      l+dir w*a = f ∧ l+dir w*z = b := by
    rcases he with h1|h2|h3
    · exact ⟨l-f,l-b,by omega,by omega,by simp [dir,h1.1,not_lt.mpr h1.1.le],
        by simp [dir,h1.1,not_lt.mpr h1.1.le]⟩
    · exact ⟨f-l,b-l,by omega,by omega,by simp [dir,h2.1],by simp [dir,h2.1]⟩
    · exact ⟨0,0,by omega,by omega,by simp [h3.2.1],by simp [h3.2.2]⟩
  have t := get q.2 ha.1 ha.2
  simp only [ef,ite_eq_left (And.intro ho ho')] at t
  have hh := of_decide_eq_true (get t hz.1 hz.2)
  rw [eb] at hh
  omega

/-- Triangle indices agree under cyclic rotation. -/
theorem coordinates {m x y z : ℤ} (hm : 0 < m) (eq : x+y+z=m*61)
    (hx : 0 < x%m) (hy : 0 < y%m) (hz : 0 < z%m) :
    let i := x/m
    let j := y/m
    let l := idx m y z
    i = ix j l ∧ idx m x y = 2*j+l%2 ∧ (l%2=1 → m ≤ x%m+y%m) := by
  have rx := rem hm x
  have ry := rem hm y
  have rz := rem hm z
  have he : x%m+y%m+z%m=m*(61-x/m-y/m-z/m) := by
    rw [mul_sub,mul_sub,mul_sub]
    have := Int.emod_add_mul_ediv x m
    have := Int.emod_add_mul_ediv y m
    have := Int.emod_add_mul_ediv z m
    omega
  have h₁ : 0 < 61-x/m-y/m-z/m :=
    pos_of_mul_pos_right (by omega : 0 < m*(61-x/m-y/m-z/m)) hm.le
  have h₂ : 61-x/m-y/m-z/m < 3 :=
    lt_of_mul_lt_mul_left (by omega : m*(61-x/m-y/m-z/m) < m*3) hm.le
  simp only [ix,idx]
  obtain e|e : 61-x/m-y/m-z/m = 1 ∨ 61-x/m-y/m-z/m = 2 := by omega
  all_goals rw [e] at he; split_ifs <;> omega

theorem region {m y z : ℤ} (hm : 0 < m) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (he : y+z < m*61) :
    0 ≤ y/m ∧ y/m < 61 ∧ 0 ≤ idx m y z ∧ idx m y z < 121-2*(y/m) := by
  have y₀ : 0 ≤ y/m := (Int.le_ediv_iff_mul_le hm).mpr (by omega)
  have z₀ : 0 ≤ z/m := (Int.le_ediv_iff_mul_le hm).mpr (by omega)
  have eq : y+z=y%m+z%m + m*(y/m+z/m) := by
    rw [mul_add]
    have := Int.emod_add_mul_ediv y m
    have := Int.emod_add_mul_ediv z m
    omega
  have := rem hm y
  have := rem hm z
  have less : y/m+z/m < 61 := lt_of_mul_lt_mul_left (by
    omega : m*(y/m+z/m) < m*61) hm.le
  have tight : y/m+z/m = 60 → y%m+z%m < m := by
    intro e; rw [e] at eq; omega
  unfold idx; split <;> omega

end E612.Odd.Four
