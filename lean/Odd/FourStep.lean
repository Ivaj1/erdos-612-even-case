import Odd.FourSound

namespace E612.Odd.Four
open Grid


def pos (c : ℕ) : ℤ := 183*(c:ℤ)+1342
def unit (r : ℕ) : ℤ := 36*(r:ℤ)+66

def debt (T : Data) (r c e u : ℕ) :=
  height T.P (unit r) (pos c) (pos e) +
  183*T.g (pos c/unit r) (idx (unit r) (pos c) (pos e)) (min 13 u)

variable {r c e u w s v f : ℕ} {T : Data}

theorem congruence {x : ℤ} (h : x%3=1) (r : ℕ) : 0 < x%unit r := by
  have hm : 0 < unit r := by unfold unit; omega
  have e := Int.emod_add_mul_ediv x (unit r)
  have a := rem hm x
  unfold unit at e a ⊢
  rw [add_mul,mul_assoc] at e
  omega

theorem test_affine {a b z : ℤ} (hr : 64 ≤ r)
    (h : unit r*a ≤ 366*(r:ℤ)*b+1342*z) :
    12*a ≤ 122*b ∨ (12*a-122*b)*192 ≤ 22*(61*z-3*a) := by
  by_cases t : 12*a ≤ 122*b
  · exact .inl t
  right
  have e := mul_le_mul_of_nonneg_right (show (64:ℤ) ≤ r by omega)
    (by omega : 0 ≤ 12*a-122*b)
  unfold unit at h; linarith only [h,e]

set_option maxHeartbeats 1000000 in
theorem feasible_of {l : ℤ} (hr : 64 ≤ r)
    (hu : 1 ≤ u) (hw : 1 ≤ w) (hw' : e ≤ 2*r*w)
    (weight : (c:ℤ)*w+(e:ℤ)*u ≤ 2*(r:ℤ)*u*w)
    (co : pos c / unit r = ix (pos e / unit r) l)
    (extra : l%2=1 → unit r ≤ pos c%unit r + pos e%unit r) :
    feasible (pos e/unit r) l (min 13 u) w := by
  let m := unit r
  let i := pos c/m
  let j := pos e/m
  have hm : 0 < m := by unfold m unit; omega
  have rx := rem hm (pos c)
  have ry := rem hm (pos e)
  have ex : pos c%m+m*i=183*(c:ℤ)+1342 := Int.emod_add_mul_ediv _ _
  have ey : pos e%m+m*j=183*(e:ℤ)+1342 := Int.emod_add_mul_ediv _ _
  have hy : (e:ℤ) ≤ 2*(r:ℤ)*w := by exact_mod_cast hw'
  unfold feasible outer pair
  constructor
  · have h := test_affine (a:=j) (b:=w) (z:=1) hr (by
      change m*j ≤ _
      linarith only [ey,ry.1,hy])
    simpa only [mul_one] using h
  by_cases big : 13 ≤ u
  · left; omega
  right
  rw [show (min 13 (u:ℤ)) = u by omega,← co]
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
theorem step (h : T.Checked) (hr : 64 ≤ r) (hc : 1 ≤ c) (he : 1 ≤ e) (hf : 1 ≤ f)
    (hu : 1 ≤ u) (hw : 1 ≤ w) (hw' : e ≤ 2*r*w)
    (weight : (c:ℤ)*w+(e:ℤ)*u ≤ 2*(r:ℤ)*u*w)
    (eq : c+e+f = 4*(3*r-1)+w) :
    debt T r c e u + 183*1024*4 ≤ debt T r e f w + 183*1024*(w:ℤ) := by
  let m := unit r
  let x := pos c
  let y := pos e
  let z := m*61-x-y
  let F := pos f
  have hm : 0 < m := by unfold m unit; omega
  have heq : x+y+z=m*61 := by unfold z; omega
  have dx : 0 < x%m := congruence (by unfold x pos; omega) r
  have dy : 0 < y%m := congruence (by unfold y pos; omega) r
  have dz : 0 < z%m := congruence (by unfold z x y m pos unit; omega) r
  have delta : F-z = 183*((w:ℤ)-4) := by unfold F z x y m pos unit; omega
  have rot := rotate hm h.cyclic heq dx dy dz
  let A := T.g (x/m) (idx m x y) (min 13 u)
  let B := T.g (y/m) (idx m y F) (min 13 w)
  change height T.P m x y + 183*A + 183*1024*4 ≤ height T.P m y F + 183*B + 183*1024*(w:ℤ)
  rw [rot]
  by_cases big : 13 ≤ w
  · have pay := sum_lower T.P hm y z F 1024 609 1 (by omega)
      (fun l _ _ => by simpa using h.gradient (y/m) l)
    have hA : A ≤ 5481 := (T.g_bounds _ _ _).2
    have hB : 0 ≤ B := (T.g_bounds _ _ _).1
    omega
  have lx : 0 < x := by unfold x pos; omega
  have ly : 0 < y := by unfold y pos; omega
  have lf : 0 < F := by unfold F pos; omega
  have lz : 0 < z := by unfold F pos at delta; omega
  have lb : y+F < m*61 := by unfold x pos at heq; omega
  obtain ⟨hj,hj',hl,hl'⟩ := region hm ly.le lz.le (by omega : y+z < m*61)
  obtain ⟨_,_,ho,ho'⟩ := region hm ly.le lf.le lb
  obtain ⟨co,ci,ex⟩ := coordinates hm heq dx dy dz
  have feas := feasible_of hr hu hw hw' weight co ex
  have hA : A = T.g (ix (y/m) (idx m y z)) (2*(y/m)+idx m y z%2) (min 13 u) := by
    unfold A; rw [co,ci]
  have hB : B = T.g (y/m) (idx m y F) w := by
    unfold B; rw [show (min 13 (w:ℤ)) = w by omega]
  have short : -m ≤ F-z ∧ F-z ≤ m := by
    have : 2370 ≤ m := by unfold m unit; omega
    omega
  have tr := fun b : ℤ => h.transfer (b:=b) hj hj' hl hl' (by omega : (1:ℤ) ≤ min 13 (u:ℤ))
    (by omega) (by omega : (1:ℤ) ≤ w) (by omega) feas ho ho'
  simp only [← hA,← hB] at tr
  rcases lt_trichotomy w 4 with e'|e'|e'
  · have small := idx_near hm y (show z ≤ F+m by omega)
    have pay := sum_lower T.P hm y F z 1024 (A-B) ((w:ℤ)-4) (by omega)
      (fun l h₁ h₂ => tr (b:=l) (by omega))
    apply le_of_mul_le_mul_left _ (by omega : 0 < 4-(w:ℤ))
    rw [show z-F=183*(4-(w:ℤ)) by omega] at pay
    linarith only [pay]
  · have e : z=F := by omega
    have := tr (b:=idx m y F) (by rw [e]; omega)
    rw [e,e']; rw [e'] at this; omega
  · have small := idx_near hm y (show F ≤ z+m by omega)
    have pay := sum_lower T.P hm y z F 1024 (A-B) ((w:ℤ)-4) (by omega)
      (fun l h₁ h₂ => tr (b:=l) (by omega))
    apply le_of_mul_le_mul_left _ (by omega : 0 < (w:ℤ)-4)
    rw [delta] at pay
    linarith only [pay]

end E612.Odd.Four
