import Odd.PulseTest
import Odd.PulseCross
import Odd.WideBound

/-! The geometric tolerance is included in the integer mask. The centre
shift keeps every point positive, including the displaced coordinate. -/
namespace E612.Odd.Pulse
open Grid Mesh
set_option maxHeartbeats 2500000

def Spec.shift (ρ : Spec) := 3*(ρ.radius+36)+1
def Spec.start (ρ : Spec) := (2848*(2*ρ.q+109)+ρ.e-1)/ρ.e
def Spec.params (ρ : Spec) : Params := ⟨2848,ρ.t,36,65536,33423,ρ.start,ρ.shift⟩

def Safe (ρ : Spec) :=
  ρ.params.Ready ∧ Sized ρ ∧ 2848*(2*ρ.q+109) ≤ ρ.start*ρ.e ∧
  8544*(2*ρ.radius+36) < 9*ρ.t*ρ.start+3*ρ.shift ∧
  ∀ w : Fin 36, 2*ρ.distance w.val * (ρ.loss w.val + ρ.credit w.val) ≤ ρ.count*ρ.credit w.val

instance (ρ : Spec) : Decidable (Safe ρ) := by unfold Safe; infer_instance

def trans (ρ : Spec) (c : ℕ) (a : ℤ) := 8544*(c:ℤ)+2848*ρ.shift+8544*a

def admits (ρ : Spec) (j l u w : ℤ) :=
  3*(ρ.t:ℤ)*j ≤ 5696*w+ρ.e ∧ (u=36 ∨
    3*(ρ.t:ℤ)*(ix ρ.params j l*w+j*u+l%2*min u w) ≤ 5696*(u*w)+ρ.e*(u+w))

structure Sheet (ρ : Spec) where
  P : Grid.Surface
  G : ℤ → ℤ → ℤ → ℤ
  P_bounds : ∀ i j, 0 ≤ P i j ∧ P i j ≤ 16777215
  G_bounds : ∀ i j u, 0 ≤ G i j u ∧ G i j u ≤ ρ.budget
  cyclic : ∀ i j, P i j = P j (2848-i-j)
  slope : ∀ j l, 33423 ≤ 65536+Grid.slope P j l ∧ 65536+Grid.slope P j l ≤ 131071
  transfer : ∀ {j l u : ℤ} {w : ℕ}, 0 ≤ j → j < 2848 → 0 ≤ l → l < 5695-2*j →
    1 ≤ u → u ≤ 36 → 1 ≤ w → w < 36 → admits ρ j l u w →
    G (ix ρ.params j l) (2*j+l%2) u - G j l w + ρ.credit w ≤
      ((w:ℤ)-ρ.t)*(65536+Grid.slope P j l)

variable {ρ : Spec} {r c e u w : ℕ} {a b x y l : ℤ}

theorem wide (hp : Safe ρ) (hr : ρ.start ≤ r) :
    8544*(2*(ρ.radius:ℤ)+36) < unit ρ.params r := by
  have h : 8544*(2*ρ.radius+36) < 9*ρ.t*r+3*ρ.shift :=
    lt_of_lt_of_le hp.2.2.2.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hr) _)
  change _ < 9*(ρ.t:ℤ)*r+3*ρ.shift
  exact_mod_cast h

theorem displaced (hp : Safe ρ) (hr : ρ.start ≤ r)
    (ha : -(ρ.radius:ℤ) ≤ a ∧ a ≤ ρ.radius) (c : ℕ) :
    8544*36 < trans ρ c a ∧ trans ρ c a ≤ 8544*(c:ℤ)+3*(r:ℤ)*ρ.e := by
  have ge : 2848*(2*(ρ.q:ℤ)+109) ≤ (r:ℤ)*ρ.e := by
    exact_mod_cast hp.2.2.1.trans (Nat.mul_le_mul_right _ hr)
  unfold trans Spec.shift
  unfold Spec.radius at *
  rw [mul_assoc 3]
  omega

theorem phase (ρ : Spec) (a : ℤ) (c : ℕ) : trans ρ c a % 3 = 1 := by
  unfold trans Spec.shift
  omega

theorem allow (hp : Safe ρ) (hr : ρ.start ≤ r) {z : ℤ} (ha : 0 ≤ a)
    (h : unit ρ.params r*a ≤ 17088*(r:ℤ)*b + 3*(r:ℤ)*ρ.e*z) :
    3*(ρ.t:ℤ)*a ≤ 5696*b+ρ.e*z := by
  have hh : 2 ≤ ρ.start := hp.1.2.1
  have : 0 < 3*(r:ℤ) := by omega
  apply le_of_mul_le_mul_left _ this
  change (9*(ρ.t:ℤ)*r+3*ρ.shift)*a ≤ _ at h
  linarith only [h,mul_nonneg (Int.natCast_nonneg ρ.shift) ha]

theorem feasible (hp : Safe ρ) (hr : ρ.start ≤ r)
    (hw' : e ≤ 2*r*w) (weight : (c:ℤ)*w+(e:ℤ)*u ≤ 2*(r:ℤ)*u*w)
    (hx : 0 ≤ x ∧ x ≤ 8544*(c:ℤ)+3*(r:ℤ)*ρ.e)
    (hy : 0 ≤ y ∧ y ≤ 8544*(e:ℤ)+3*(r:ℤ)*ρ.e)
    (co : x/unit ρ.params r = ix ρ.params (y/unit ρ.params r) l)
    (extra : l%2=1 → unit ρ.params r ≤ x%unit ρ.params r + y%unit ρ.params r) :
    admits ρ (y/unit ρ.params r) l (min 36 (u:ℤ)) w := by
  let m := unit ρ.params r
  let j := y/m
  let i := x/m
  have hm := unit_pos hp.1 hr
  have rx := rem hm x
  have ry := rem hm y
  have h₀ : 0 ≤ i := Int.ediv_nonneg hx.1 hm.le
  have h₁ : 0 ≤ j := Int.ediv_nonneg hy.1 hm.le
  have ex : x%m+m*i ≤ 8544*(c:ℤ)+3*(r:ℤ)*ρ.e := by
    rw [show i=x/m from rfl, Int.emod_add_mul_ediv]; exact hx.2
  have ey : y%m+m*j ≤ 8544*(e:ℤ)+3*(r:ℤ)*ρ.e := by
    rw [show j=y/m from rfl, Int.emod_add_mul_ediv]; exact hy.2
  have hrw : (e:ℤ) ≤ 2*(r:ℤ)*w := by exact_mod_cast hw'
  constructor
  · simpa only [mul_one] using allow hp hr (a:=j) (b:=w) (z:=1) h₁ (by
      change m*j ≤ _
      linarith only [ey,ry.1,hrw])
  by_cases big : 36 ≤ u
  · left; omega
  right
  rw [show min 36 (u:ℤ) = u by omega,← co]
  let q := min (u:ℤ) (w:ℤ)
  have aux : m*(l%2)*q ≤ x%m*(w:ℤ)+y%m*(u:ℤ) := by
    have ha := mul_le_mul_of_nonneg_left (show q ≤ w from min_le_right _ _) rx.1
    have hb := mul_le_mul_of_nonneg_left (show q ≤ u from min_le_left _ _) ry.1
    have hc : 0 ≤ q := by unfold q; omega
    have hd : m*(l%2) ≤ x%m+y%m := by
      obtain hh|hh : l%2=0 ∨ l%2=1 := by omega
      · rw [hh,mul_zero]; exact add_nonneg rx.1 ry.1
      · rw [hh,mul_one]; exact extra hh
    linarith only [mul_le_mul_of_nonneg_right hd hc,ha,hb]
  have qa : 0 ≤ i*w+j*u+l%2*q := by
    have : 0 ≤ l%2 := by omega
    have : 0 ≤ q := by unfold q; omega
    positivity
  apply allow hp hr qa
  change m*(i*w+j*u+l%2*q) ≤ _
  linarith only [mul_le_mul_of_nonneg_right ex (Int.natCast_nonneg w),
    mul_le_mul_of_nonneg_right ey (Int.natCast_nonneg u),weight,aux]

end E612.Odd.Pulse
