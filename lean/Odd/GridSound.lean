import Odd.GridCheck

namespace E612.Odd.Grid
variable {T : Mesh} {i j l w u f b : ℤ}

theorem Mesh.g_bounds (T : Mesh) (i j u : ℤ) : 0 ≤ T.g i j u ∧ T.g i j u ≤ 15240 := by
  unfold g read; split <;> omega

theorem Mesh.P_bounds (T : Mesh) (i j : ℤ) : 0 ≤ T.P i j ∧ T.P i j ≤ 65535 := by
  unfold P read; omega

theorem Mesh.Checked.grid (h : T.Checked) {i j : ℤ}
    (hi : 0 ≤ i) (hi' : i < 37) (hj : 0 ≤ j) (hj' : j < 37) :
    T.P i j = T.P j (37-i-j) ∧ 3048 ≤ 4096+T.P i (j+1)-T.P i j := by
  have row := h j.toNat (by omega)
  rw [Int.toNat_of_nonneg hj,Mesh.row,Bool.and_eq_true] at row
  exact of_decide_eq_true (get row.1 hi hi')

theorem Mesh.Checked.cyclic (h : T.Checked) (i j : ℤ) : T.P i j = T.P j (37-i-j) := by
  have e := (h.grid (i:=i%37) (j:=j%37) (by omega) (by omega) (by omega) (by omega)).1
  unfold Mesh.P at e ⊢
  rwa [show i%37%37=i%37 by omega,show j%37%37=j%37 by omega,
    show (37-i%37-j%37)%37=(37-i-j)%37 by omega] at e

theorem Mesh.Checked.gradient (h : T.Checked) (j l : ℤ) : 3048 ≤ 4096+slope T.P j l := by
  have grad : ∀ a b, 3048 ≤ 4096 + T.P a (b+1) - T.P a b := by
    intro a b
    have e := (h.grid (i:=a%37) (j:=b%37) (by omega) (by omega) (by omega) (by omega)).2
    unfold Mesh.P at e ⊢
    rwa [show a%37%37=a%37 by omega,show b%37%37=b%37 by omega,
      show (b%37+1)%37=(b+1)%37 by omega] at e
  unfold slope
  rw [← add_sub_assoc]
  exact grad _ _

theorem Mesh.Checked.transfer (h : T.Checked) (hj : 0 ≤ j) (hj' : j < 37)
    (hl : 0 ≤ l) (hl' : l < 73-2*j)
    (hu : 1 ≤ u) (hu' : u ≤ 8) (hw : 1 ≤ w) (hw' : w < 8)
    (hf : feasible j l u w)
    (ho : 0 ≤ f) (ho' : f < 73-2*j)
    (he : (w < 3 ∧ l-2 ≤ f ∧ f ≤ b ∧ b ≤ l) ∨
      (3 < w ∧ l ≤ b ∧ b ≤ f ∧ f ≤ l+2) ∨ (w = 3 ∧ f = l ∧ b = l)) :
    T.g (ix j l) (2*j+l%2) u - T.g j f w ≤ (w-3)*(4096+slope T.P j b) := by
  have row := h j.toNat (by omega)
  rw [Int.toNat_of_nonneg hj,Mesh.row,Bool.and_eq_true] at row
  have q := get (get (get row.2 hl hl') (i:=w-1) (by omega) (by omega))
    (i:=u-1) (by omega) (by omega)
  simp only [sub_add_cancel,Mesh.edge,ite_eq_left hf] at q
  obtain ⟨a,z,ha,hz,ef,eb⟩ : ∃ a z, (0 ≤ a ∧ a < 3) ∧ (0 ≤ z ∧ z < a+1) ∧
      l+dir w*a = f ∧ l+dir w*z = b := by
    rcases he with h1|h2|h3
    · exact ⟨l-f,l-b,by omega,by omega,by simp [dir,h1.1,not_lt.mpr h1.1.le],
        by simp [dir,h1.1,not_lt.mpr h1.1.le]⟩
    · exact ⟨f-l,b-l,by omega,by omega,by simp [dir,h2.1],by simp [dir,h2.1]⟩
    · exact ⟨0,0,by omega,by omega,by simp [h3.2.1],by simp [h3.2.2]⟩
  have t := get q ha.1 ha.2
  simp only [ef,ite_eq_left (And.intro ho ho')] at t
  have hh := of_decide_eq_true (get t hz.1 hz.2)
  rwa [eb] at hh

/-- Triangle indices agree under cyclic rotation. -/
theorem coordinates {m x y z : ℤ} (hm : 0 < m) (eq : x+y+z=m*37)
    (hx : 0 < x%m) (hy : 0 < y%m) (hz : 0 < z%m) :
    let i := x/m
    let j := y/m
    let l := idx m y z
    i = ix j l ∧ idx m x y = 2*j+l%2 ∧ (l%2=1 → m ≤ x%m+y%m) := by
  have rx := rem hm x
  have ry := rem hm y
  have rz := rem hm z
  have he : x%m+y%m+z%m=m*(37-x/m-y/m-z/m) := by
    rw [mul_sub,mul_sub,mul_sub]
    have := Int.emod_add_mul_ediv x m
    have := Int.emod_add_mul_ediv y m
    have := Int.emod_add_mul_ediv z m
    omega
  have h₁ : 0 < 37-x/m-y/m-z/m :=
    pos_of_mul_pos_right (by omega : 0 < m*(37-x/m-y/m-z/m)) hm.le
  have h₂ : 37-x/m-y/m-z/m < 3 :=
    lt_of_mul_lt_mul_left (by omega : m*(37-x/m-y/m-z/m) < m*3) hm.le
  simp only [ix,idx]
  obtain e|e : 37-x/m-y/m-z/m = 1 ∨ 37-x/m-y/m-z/m = 2 := by omega
  all_goals rw [e] at he; split_ifs <;> omega

theorem region {m y z : ℤ} (hm : 0 < m) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (he : y+z < m*37) :
    0 ≤ y/m ∧ y/m < 37 ∧ 0 ≤ idx m y z ∧ idx m y z < 73-2*(y/m) := by
  have y₀ : 0 ≤ y/m := (Int.le_ediv_iff_mul_le hm).mpr (by omega)
  have z₀ : 0 ≤ z/m := (Int.le_ediv_iff_mul_le hm).mpr (by omega)
  have eq : y+z=y%m+z%m + m*(y/m+z/m) := by
    rw [mul_add]
    have := Int.emod_add_mul_ediv y m
    have := Int.emod_add_mul_ediv z m
    omega
  have := rem hm y
  have := rem hm z
  have less : y/m+z/m < 37 := lt_of_mul_lt_mul_left (by
    omega : m*(y/m+z/m) < m*37) hm.le
  have tight : y/m+z/m = 36 → y%m+z%m < m := by
    intro e; rw [e] at eq; omega
  unfold idx; split <;> omega

end E612.Odd.Grid
