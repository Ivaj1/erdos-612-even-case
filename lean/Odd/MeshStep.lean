import Odd.MeshTransfer

/-! Rotating a layer triple preserves its interpolated height. The only
vertical motion comes from the difference between the new excess and t. -/
namespace E612.Odd.Mesh
open Grid
variable {p : Params} {r c e u w f : ℕ} {T : Data p}

def Params.Ready (p : Params) : Prop :=
  p.Regular ∧ 2 ≤ p.rank ∧ 0 < p.t ∧ 0 < p.den ∧ p.t < p.cap ∧
  (p.n*p.h)%3=1 ∧ 3*(p.cap-1) < 3*p.t+3+p.h ∧
  3*p.n*p.t ≤ 9*p.t*p.rank+3*p.h ∧
  3*p.n*(p.cap-1-p.t) ≤ 9*p.t*p.rank+3*p.h

instance (p : Params) : Decidable p.Ready := by
  unfold Params.Ready Params.Regular; infer_instance

def pos (p : Params) (c : ℕ) : ℤ := 3*(p.n:ℤ)*c+p.n*p.h
def unit (p : Params) (r : ℕ) : ℤ := 9*(p.t:ℤ)*r+3*p.h
def debt (T : Data p) (r c e u : ℕ) :=
  height T.P (unit p r) (pos p c) (pos p e) +
  3*(p.n:ℤ)*T.G (pos p c/unit p r) (idx (unit p r) (pos p c) (pos p e)) (min p.cap u)

theorem congruence {x : ℤ} (h : x%3=1) (hm : 0 < unit p r) : 0 < x%unit p r := by
  have e := Int.emod_add_mul_ediv x (unit p r)
  have a := rem hm x
  have eq : x%unit p r + 3*((3*(p.t:ℤ)*r+p.h)*(x/unit p r)) = x := by
    conv at e => lhs; rhs; lhs; rw [show unit p r = 3*(3*(p.t:ℤ)*r+p.h) by unfold unit; ring]
    rwa [mul_assoc 3] at e
  omega

theorem test_affine {a b z : ℤ} (hr : p.rank ≤ r)
    (h : unit p r*a ≤ 6*(p.n:ℤ)*r*b+(p.n:ℤ)*p.h*z) :
    allowed p a b z := by
  by_cases t : 3*(p.t:ℤ)*a ≤ 2*p.n*b
  · exact .inl t
  right
  have e := mul_le_mul_of_nonneg_right (show (p.rank:ℤ) ≤ r by omega)
    (sub_nonneg.mpr (not_le.mp t).le)
  unfold unit at h
  linarith only [h,e]

set_option maxHeartbeats 1500000 in
theorem feasible_of {l : ℤ} (hr : p.rank ≤ r)
    (hm : 0 < unit p r) (hw' : e ≤ 2*r*w)
    (weight : (c:ℤ)*w+(e:ℤ)*u ≤ 2*(r:ℤ)*u*w)
    (co : pos p c / unit p r = ix p (pos p e / unit p r) l)
    (extra : l%2=1 → unit p r ≤ pos p c%unit p r + pos p e%unit p r) :
    feasible p (pos p e/unit p r) l (min (p.cap:ℤ) u) w := by
  let m := unit p r
  let i := pos p c/m
  let j := pos p e/m
  have rx := rem hm (pos p c)
  have ry := rem hm (pos p e)
  have ex : pos p c%m+m*i=3*(p.n:ℤ)*c+p.n*p.h := Int.emod_add_mul_ediv _ _
  have ey : pos p e%m+m*j=3*(p.n:ℤ)*e+p.n*p.h := Int.emod_add_mul_ediv _ _
  have hy : (e:ℤ) ≤ 2*(r:ℤ)*w := by exact_mod_cast hw'
  constructor
  · exact test_affine hr (a:=j) (b:=w) (z:=1) (by
      change m*j ≤ _
      linarith only [ey,ry.1,mul_le_mul_of_nonneg_left hy (show 0 ≤ (p.n:ℤ) by positivity)])
  by_cases big : p.cap ≤ u
  · left; omega
  right
  rw [show min (p.cap:ℤ) u = u by omega,← co]
  let q := min (u:ℤ) (w:ℤ)
  have aux : m*(l%2)*q ≤ pos p c%m*(w:ℤ)+pos p e%m*(u:ℤ) := by
    have h₁ := mul_le_mul_of_nonneg_left (show q ≤ w from min_le_right _ _) rx.1
    have h₂ := mul_le_mul_of_nonneg_left (show q ≤ u from min_le_left _ _) ry.1
    have h₃ : 0 ≤ q := by unfold q; omega
    have h₄ : m*(l%2) ≤ pos p c%m+pos p e%m := by
      obtain hh|hh : l%2=0 ∨ l%2=1 := by omega
      · rw [hh,mul_zero]; exact add_nonneg rx.1 ry.1
      · rw [hh,mul_one]; exact extra hh
    linarith only [mul_le_mul_of_nonneg_right h₄ h₃,h₁,h₂]
  apply test_affine hr
  change m*(i*w+j*u+l%2*q) ≤ _
  linarith only [congrArg (fun x => x*(w:ℤ)) ex,congrArg (fun x => x*(u:ℤ)) ey,
    mul_le_mul_of_nonneg_left weight (show 0 ≤ (p.n:ℤ) by positivity),aux]

/-- Triangle indices agree under cyclic rotation. -/
theorem coordinates {m x y z : ℤ} (hm : 0 < m) (eq : x+y+z=m*(p.n:ℤ))
    (hx : 0 < x%m) (hy : 0 < y%m) (hz : 0 < z%m) :
    let i := x/m
    let j := y/m
    let l := idx m y z
    i = ix p j l ∧ idx m x y = 2*j+l%2 ∧ (l%2=1 → m ≤ x%m+y%m) := by
  have rx := rem hm x
  have ry := rem hm y
  have rz := rem hm z
  have he : x%m+y%m+z%m=m*((p.n:ℤ)-x/m-y/m-z/m) := by
    rw [mul_sub,mul_sub,mul_sub]
    have := Int.emod_add_mul_ediv x m
    have := Int.emod_add_mul_ediv y m
    have := Int.emod_add_mul_ediv z m
    omega
  have h₁ : 0 < (p.n:ℤ)-x/m-y/m-z/m :=
    pos_of_mul_pos_right (by omega : 0 < m*((p.n:ℤ)-x/m-y/m-z/m)) hm.le
  have h₂ : (p.n:ℤ)-x/m-y/m-z/m < 3 :=
    lt_of_mul_lt_mul_left (by omega : m*((p.n:ℤ)-x/m-y/m-z/m) < m*3) hm.le
  simp only [ix,idx]
  obtain e|e : (p.n:ℤ)-x/m-y/m-z/m = 1 ∨ (p.n:ℤ)-x/m-y/m-z/m = 2 := by omega
  all_goals rw [e] at he; split_ifs <;> omega

theorem region {m y z : ℤ} (hm : 0 < m) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (he : y+z < m*(p.n:ℤ)) :
    0 ≤ y/m ∧ y/m < (p.n:ℤ) ∧ 0 ≤ idx m y z ∧ idx m y z < (2*(p.n:ℤ)-1)-2*(y/m) := by
  have y₀ : 0 ≤ y/m := (Int.le_ediv_iff_mul_le hm).mpr (by omega)
  have z₀ : 0 ≤ z/m := (Int.le_ediv_iff_mul_le hm).mpr (by omega)
  have eq : y+z=y%m+z%m + m*(y/m+z/m) := by
    rw [mul_add]
    have := Int.emod_add_mul_ediv y m
    have := Int.emod_add_mul_ediv z m
    omega
  have := rem hm y
  have := rem hm z
  have less : y/m+z/m < (p.n:ℤ) := lt_of_mul_lt_mul_left (by
    omega : m*(y/m+z/m) < m*(p.n:ℤ)) hm.le
  have tight : y/m+z/m = (p.n:ℤ)-1 → y%m+z%m < m := by
    intro e; rw [e,mul_sub,mul_one] at eq; omega
  unfold idx; split <;> omega

end E612.Odd.Mesh
