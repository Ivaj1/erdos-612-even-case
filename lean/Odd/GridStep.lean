import Odd.GridSound

/-! Local inequalities for t = 3. Coordinates have a small positive
offset. For w below eight the transition remains inside the triangle,
and for larger w the lower bound on all slopes pays the previous label. -/
namespace E612.Odd.Grid

def pos (c : ℕ) : ℤ := 111*(c:ℤ)+370
def unit (r : ℕ) : ℤ := 27*(r:ℤ)+30

def debt (T : Mesh) (r c e u : ℕ) :=
  height T.P (unit r) (pos c) (pos e) +
  111*T.g (pos c/unit r) (idx (unit r) (pos c) (pos e)) (min 8 u)

variable {r c e u w s v f : ℕ} {T : Mesh}

theorem weighted (hc : c ≤ s*u) (he : e ≤ v*w)
    (hp : c+e+s*(w-u)+v*(u-w) ≤ 2*r*max u w) :
    (c:ℤ)*w+(e:ℤ)*u ≤ 2*(r:ℤ)*u*w := by
  suffices c*w + e*u ≤ 2*r*u*w by exact_mod_cast this
  rcases le_total u w with hj|hj
  · rw [max_eq_right hj,Nat.sub_eq_zero_of_le hj,Nat.mul_zero,add_zero] at hp
    have h := Nat.mul_le_mul_right u hp
    have h' := Nat.mul_le_mul_right (w-u) hc
    have eq : w-u+u=w := Nat.sub_add_cancel hj
    nlinarith only [h,h',congrArg (fun q => c*q) eq]
  · rw [max_eq_left hj,Nat.sub_eq_zero_of_le hj,Nat.mul_zero,add_zero] at hp
    have h := Nat.mul_le_mul_right w hp
    have h' := Nat.mul_le_mul_right (u-w) he
    have eq : u-w+w=u := Nat.sub_add_cancel hj
    nlinarith only [h,h',congrArg (fun q => e*q) eq]

theorem congruence {x : ℤ} (h : x%3=1) (r : ℕ) : 0 < x%unit r := by
  have hm : 0 < unit r := by unfold unit; omega
  have e := Int.emod_add_mul_ediv x (unit r)
  have a := rem hm x
  unfold unit at e a ⊢
  rw [add_mul,mul_assoc] at e
  omega

theorem test_affine {a b z : ℤ} (hr : 16 ≤ r)
    (h : unit r*a ≤ 222*(r:ℤ)*b+370*z) :
    9*a ≤ 74*b ∨ (9*a-74*b)*48 ≤ 10*(37*z-3*a) := by
  by_cases t : 9*a ≤ 74*b
  · exact .inl t
  right
  have e := mul_le_mul_of_nonneg_right (show (16:ℤ) ≤ r by omega)
    (by omega : 0 ≤ 9*a-74*b)
  unfold unit at h; linarith only [h,e]

set_option maxHeartbeats 1000000 in
theorem feasible_of {l : ℤ} (hr : 16 ≤ r)
    (hu : 1 ≤ u) (hw : 1 ≤ w) (hw' : e ≤ 2*r*w)
    (weight : (c:ℤ)*w+(e:ℤ)*u ≤ 2*(r:ℤ)*u*w)
    (co : pos c / unit r = ix (pos e / unit r) l)
    (extra : l%2=1 → unit r ≤ pos c%unit r + pos e%unit r) :
    feasible (pos e/unit r) l (min 8 u) w := by
  let m := unit r
  let i := pos c/m
  let j := pos e/m
  have hm : 0 < m := by unfold m unit; omega
  have rx := rem hm (pos c)
  have ry := rem hm (pos e)
  have ex : pos c%m+m*i=111*(c:ℤ)+370 := Int.emod_add_mul_ediv _ _
  have ey : pos e%m+m*j=111*(e:ℤ)+370 := Int.emod_add_mul_ediv _ _
  have hy : (e:ℤ) ≤ 2*(r:ℤ)*w := by exact_mod_cast hw'
  unfold feasible
  constructor
  · have h := test_affine (a:=j) (b:=w) (z:=1) hr (by
      change m*j ≤ _
      linarith only [ey,ry.1,hy])
    simpa only [mul_one] using h
  by_cases big : 8 ≤ u
  · left; omega
  right
  rw [show (min 8 (u:ℤ)) = u by omega,← co]
  let q := min (u:ℤ) (w:ℤ)
  have aux : m*(l%2)*q ≤ pos c%m*(w:ℤ)+pos e%m*(u:ℤ) := by
    have h₁ := mul_le_mul_of_nonneg_left (show q ≤ w from min_le_right _ _) rx.1
    have h₂ := mul_le_mul_of_nonneg_left (show q ≤ u from min_le_left _ _) ry.1
    have h₃ : 0 ≤ q := by unfold q; omega
    have h₄ : m*(l%2) ≤ pos c%m+pos e%m := by
      obtain hh|hh : l%2=0 ∨ l%2=1 := by omega
      · rw [hh,mul_zero]; omega
      · rw [hh,mul_one]; exact extra hh
    linarith only [mul_le_mul_of_nonneg_right h₄ h₃,h₁,h₂]
  have h := test_affine (a:=i*w+j*u+l%2*q) (b:=(u:ℤ)*w) (z:=(w:ℤ)+u) hr (by
    change m*(i*w+j*u+l%2*q) ≤ _
    linarith only [congrArg (fun x => x*(w:ℤ)) ex,congrArg (fun x => x*(u:ℤ)) ey,weight,aux])
  simpa only [mul_assoc] using h

set_option maxHeartbeats 2000000 in
theorem step (h : T.Checked) (hr : 16 ≤ r) (hc : 1 ≤ c) (he : 1 ≤ e) (hf : 1 ≤ f)
    (hu : 1 ≤ u) (hw : 1 ≤ w) (hw' : e ≤ 2*r*w)
    (weight : (c:ℤ)*w+(e:ℤ)*u ≤ 2*(r:ℤ)*u*w)
    (eq : c+e+f = 3*(3*r-1)+w) :
    debt T r c e u + 111*4096*3 ≤ debt T r e f w + 111*4096*(w:ℤ) := by
  let m := unit r
  let x := pos c
  let y := pos e
  let z := m*37-x-y
  let F := pos f
  have hm : 0 < m := by unfold m unit; omega
  have heq : x+y+z=m*37 := by unfold z; omega
  have dx : 0 < x%m := congruence (by unfold x pos; omega) r
  have dy : 0 < y%m := congruence (by unfold y pos; omega) r
  have dz : 0 < z%m := congruence (by unfold z x y m pos unit; omega) r
  have delta : F-z = 111*((w:ℤ)-3) := by unfold F z x y m pos unit; omega
  have rot := rotate hm h.cyclic heq dx dy dz
  let A := T.g (x/m) (idx m x y) (min 8 u)
  let B := T.g (y/m) (idx m y F) (min 8 w)
  change height T.P m x y + 111*A + 111*4096*3 ≤ height T.P m y F + 111*B + 111*4096*(w:ℤ)
  rw [rot]
  by_cases big : 8 ≤ w
  · have pay := sum_lower T.P hm y z F 4096 3048 1 (by omega)
      (fun l _ _ => by simpa using h.gradient (y/m) l)
    have hA : A ≤ 15240 := (T.g_bounds _ _ _).2
    have hB : 0 ≤ B := (T.g_bounds _ _ _).1
    omega
  have lx : 0 < x := by unfold x pos; omega
  have ly : 0 < y := by unfold y pos; omega
  have lf : 0 < F := by unfold F pos; omega
  have lz : 0 < z := by unfold F pos at delta; omega
  have lb : y+F < m*37 := by unfold x pos at heq; omega
  obtain ⟨hj,hj',hl,hl'⟩ := region hm ly.le lz.le (by omega : y+z < m*37)
  obtain ⟨_,_,ho,ho'⟩ := region hm ly.le lf.le lb
  obtain ⟨co,ci,ex⟩ := coordinates hm heq dx dy dz
  have feas := feasible_of hr hu hw hw' weight co ex
  have hA : A = T.g (ix (y/m) (idx m y z)) (2*(y/m)+idx m y z%2) (min 8 u) := by
    unfold A; rw [co,ci]
  have hB : B = T.g (y/m) (idx m y F) w := by
    unfold B; rw [show (min 8 (w:ℤ)) = w by omega]
  have short : -m ≤ F-z ∧ F-z ≤ m := by
    have : 462 ≤ m := by unfold m unit; omega
    omega
  have tr := fun b : ℤ => h.transfer (b:=b) hj hj' hl hl' (by omega : (1:ℤ) ≤ min 8 (u:ℤ))
    (by omega) (by omega : (1:ℤ) ≤ w) (by omega) feas ho ho'
  simp only [← hA,← hB] at tr
  rcases lt_trichotomy w 3 with e'|e'|e'
  · have small := idx_near hm y (show z ≤ F+m by omega)
    have pay := sum_lower T.P hm y F z 4096 (A-B) ((w:ℤ)-3) (by omega)
      (fun l h₁ h₂ => tr (b:=l) (by omega))
    apply le_of_mul_le_mul_left _ (by omega : 0 < 3-(w:ℤ))
    rw [show z-F=111*(3-(w:ℤ)) by omega] at pay
    linarith only [pay]
  · have e : z=F := by omega
    have := tr (b:=idx m y F) (by rw [e]; omega)
    rw [e,e']; rw [e'] at this; omega
  · have small := idx_near hm y (show F ≤ z+m by omega)
    have pay := sum_lower T.P hm y z F 4096 (A-B) ((w:ℤ)-3) (by omega)
      (fun l h₁ h₂ => tr (b:=l) (by omega))
    apply le_of_mul_le_mul_left _ (by omega : 0 < (w:ℤ)-3)
    rw [delta] at pay
    linarith only [pay]

end E612.Odd.Grid
