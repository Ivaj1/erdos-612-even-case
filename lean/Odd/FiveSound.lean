import Odd.FiveCheck

/-! The 91-unit triangular certificate for t = 5. This version checks the
first eligible incoming label and uses the interpolation in Grid.lean. -/
namespace E612.Odd.Five
open Grid

variable {T : Data} {i j l w u f b : ℤ}

theorem Data.g_bounds (T : Data) (i j u : ℤ) : 0 ≤ T.g i j u ∧ T.g i j u ≤ 10320 := by
  unfold g Grid.read; split <;> omega

theorem Data.P_bounds (T : Data) (i j : ℤ) : 0 ≤ T.P i j ∧ T.P i j ≤ 65535 := by
  unfold P Grid.read; omega

theorem Data.Checked.grid (h : T.Checked) {i j : ℤ}
    (hi : 0 ≤ i) (hi' : i < 91) (hj : 0 ≤ j) (hj' : j < 91) :
    T.P i j = T.P j (91-i-j) ∧ 645 ≤ 1024+T.P i (j+1)-T.P i j := by
  have row := h j.toNat (by omega)
  rw [Int.toNat_of_nonneg hj,Data.row,Bool.and_eq_true] at row
  exact of_decide_eq_true (get row.1 hi hi')

theorem Data.Checked.cyclic (h : T.Checked) (i j : ℤ) : T.P i j = T.P j (91-i-j) := by
  have e := (h.grid (i:=i%91) (j:=j%91) (by omega) (by omega) (by omega) (by omega)).1
  unfold Data.P at e ⊢
  rwa [show i%91%91=i%91 by omega,show j%91%91=j%91 by omega,
    show (91-i%91-j%91)%91=(91-i-j)%91 by omega] at e

theorem Data.Checked.gradient (h : T.Checked) (j l : ℤ) : 645 ≤ 1024+slope T.P j l := by
  have grad : ∀ a b, 645 ≤ 1024 + T.P a (b+1) - T.P a b := by
    intro a b
    have e := (h.grid (i:=a%91) (j:=b%91) (by omega) (by omega) (by omega) (by omega)).2
    unfold Data.P at e ⊢
    rwa [show a%91%91=a%91 by omega,show b%91%91=b%91 by omega,
      show (b%91+1)%91=(b+1)%91 by omega] at e
  unfold Grid.slope
  rw [← add_sub_assoc]
  exact grad _ _

/-- With at least one unit of i, an eligible excess stays eligible when
increased up to the cutoff. The min term is sublinear under scaling. -/
theorem pair_mono {q : ℤ} (hi : 1 ≤ ix j l) (hu : 1 ≤ u) (huq : u ≤ q)
    (hq : q < 21) (hw : 1 ≤ w) (he : pair j l u w) : pair j l q w := by
  have hmin : u * min q w ≤ q * min u w := by
    by_cases small : u ≤ w
    · rw [min_eq_left small,mul_comm q]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by omega)
    rw [min_eq_right (by omega : w ≤ u),min_eq_right (by omega : w ≤ q)]
    exact mul_le_mul_of_nonneg_right huq (by omega)
  have first := mul_le_mul_of_nonneg_right (show 1 ≤ ix j l from hi)
    (mul_nonneg (show 0 ≤ w by omega) (show 0 ≤ q-u by omega))
  have last := mul_le_mul_of_nonneg_left hmin (show 0 ≤ l%2 by omega)
  have rest := mul_nonneg (show 0 ≤ w by omega) (show 0 ≤ q-u by omega)
  unfold pair at he ⊢
  dsimp only at he ⊢
  rcases he with he|he|he
  · omega
  · right; left
    apply le_of_mul_le_mul_left _ (show 0 < u by omega)
    linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ q by omega),first,last,rest]
  · right; right
    apply le_of_mul_le_mul_left _ (show 0 < u by omega)
    linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ q by omega),first,last,rest]

theorem antitone {g : ℤ → ℤ} {x y : ℤ} (hx : 1 ≤ x) (hy : y ≤ 21) (e : x ≤ y)
    (ok : below 20 (fun u => decide (g (u+2) ≤ g (u+1))) = true) : g y ≤ g x := by
  obtain ⟨m,em⟩ : ∃ m : ℕ, y = x+m := ⟨(y-x).toNat,by omega⟩
  subst y
  clear e
  induction m with
  | zero => simp
  | succ m ih =>
    have h := of_decide_eq_true (get ok (i:=x+m-1) (by omega) (by omega))
    rw [show x+(m:ℤ)-1+2=x+↑(m+1:ℕ) by omega,sub_add_cancel] at h
    exact h.trans (ih (by omega))

theorem Data.Checked.transfer (h : T.Checked) (hj : 0 ≤ j) (hj' : j < 91)
    (hl : 0 ≤ l) (hl' : l < 181-2*j)
    (hu : 1 ≤ u) (hu' : u ≤ 21) (hw : 1 ≤ w) (hw' : w < 21)
    (hf : feasible j l u w)
    (ho : 0 ≤ f) (ho' : f < 181-2*j)
    (he : (w < 5 ∧ l-2 ≤ f ∧ f ≤ b ∧ b ≤ l) ∨
      (5 < w ∧ l ≤ b ∧ b ≤ f ∧ f ≤ l+2) ∨ (w = 5 ∧ f = l ∧ b = l)) :
    T.g (ix j l) (2*j+l%2) u - T.g j f w ≤ (w-5)*(1024+slope T.P j b) := by
  have row := h j.toNat (by omega)
  rw [Int.toNat_of_nonneg hj,Data.row,Bool.and_eq_true] at row
  have cell := Bool.and_eq_true_iff.mp (get row.2 hl hl')
  have q := get cell.2 (i:=w-1) (by omega) (by omega)
  simp only [sub_add_cancel,Data.edge,ite_eq_left hf.1,Bool.and_eq_true,decide_eq_true_eq] at q
  have cut : 1 ≤ T.cut j l w ∧ T.cut j l w ≤ u := by
    rcases q.1 with eq|⟨h₁,h₂,h₃,h₄⟩
    · omega
    refine ⟨by omega,?_⟩
    by_contra! lt
    exact h₄ (pair_mono h₃ hu (by omega) (by omega) hw hf.2)
  have top := antitone (g:=T.src j l) cut.1 hu' cut.2 cell.1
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
  unfold Data.src at top hh
  omega

/-- Triangle indices agree under cyclic rotation. -/
theorem coordinates {m x y z : ℤ} (hm : 0 < m) (eq : x+y+z=m*91)
    (hx : 0 < x%m) (hy : 0 < y%m) (hz : 0 < z%m) :
    let i := x/m
    let j := y/m
    let l := idx m y z
    i = ix j l ∧ idx m x y = 2*j+l%2 ∧ (l%2=1 → m ≤ x%m+y%m) := by
  have rx := rem hm x
  have ry := rem hm y
  have rz := rem hm z
  have he : x%m+y%m+z%m=m*(91-x/m-y/m-z/m) := by
    rw [mul_sub,mul_sub,mul_sub]
    have := Int.emod_add_mul_ediv x m
    have := Int.emod_add_mul_ediv y m
    have := Int.emod_add_mul_ediv z m
    omega
  have h₁ : 0 < 91-x/m-y/m-z/m :=
    pos_of_mul_pos_right (by omega : 0 < m*(91-x/m-y/m-z/m)) hm.le
  have h₂ : 91-x/m-y/m-z/m < 3 :=
    lt_of_mul_lt_mul_left (by omega : m*(91-x/m-y/m-z/m) < m*3) hm.le
  simp only [ix,idx]
  obtain e|e : 91-x/m-y/m-z/m = 1 ∨ 91-x/m-y/m-z/m = 2 := by omega
  all_goals rw [e] at he; split_ifs <;> omega

theorem region {m y z : ℤ} (hm : 0 < m) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (he : y+z < m*91) :
    0 ≤ y/m ∧ y/m < 91 ∧ 0 ≤ idx m y z ∧ idx m y z < 181-2*(y/m) := by
  have y₀ : 0 ≤ y/m := (Int.le_ediv_iff_mul_le hm).mpr (by omega)
  have z₀ : 0 ≤ z/m := (Int.le_ediv_iff_mul_le hm).mpr (by omega)
  have eq : y+z=y%m+z%m + m*(y/m+z/m) := by
    rw [mul_add]
    have := Int.emod_add_mul_ediv y m
    have := Int.emod_add_mul_ediv z m
    omega
  have := rem hm y
  have := rem hm z
  have less : y/m+z/m < 91 := lt_of_mul_lt_mul_left (by
    omega : m*(y/m+z/m) < m*91) hm.le
  have tight : y/m+z/m = 90 → y%m+z%m < m := by
    intro e; rw [e] at eq; omega
  unfold idx; split <;> omega

end E612.Odd.Five
