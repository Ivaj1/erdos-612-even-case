import Odd.MeshBound

namespace E612.Odd.Mesh.Wide
open Grid
variable {p : Params} {r c e u w i : ℕ} {a b x y l : ℤ}


/-! Version of the translation argument independent of the packed
representation. It permits adaptive data with 24-bit heights. -/
def admissible (p : Params) (j l u w : ℤ) :=
  3*(p.t:ℤ)*j ≤ 2*p.n*w ∧ (u = p.cap ∨
    3*(p.t:ℤ)*(ix p j l*w+j*u+l%2*min u w) ≤ 2*p.n*(u*w))

structure Chart (p : Params) where
  P : Grid.Surface
  G : ℤ → ℤ → ℤ → ℤ
  P_bounds : ∀ i j, 0 ≤ P i j ∧ P i j ≤ 16777215
  G_bounds : ∀ i j u, 0 ≤ G i j u ∧ G i j u ≤ p.budget

structure Local (T : Chart p) : Prop where
  cyclic : ∀ i j, T.P i j = T.P j (p.n-i-j)
  slope : ∀ j l : ℤ, p.low ≤ (p.den:ℤ)+Grid.slope T.P j l ∧
    (p.den:ℤ)+Grid.slope T.P j l ≤ 131071
  transfer : ∀ {j l u w : ℤ}, 0 ≤ j → j < p.n → 0 ≤ l → l < 2*(p.n:ℤ)-1-2*j →
    1 ≤ u → u ≤ p.cap → 1 ≤ w → w < p.cap → admissible p j l u w →
    T.G (ix p j l) (2*j+l%2) u - T.G j l w + (if w = p.t then 0 else 1) ≤
      (w-p.t)*(p.den+Grid.slope T.P j l)

def cost (p : Params) : ℕ := p.budget+p.t*131071+1
def count (p : Params) : ℕ := 2*cost p
def pitch (p : Params) : ℤ := 3*(p.n:ℤ)*p.cap
def trans (p : Params) (c : ℕ) (a : ℤ) (i : ℕ) := pos p c + a*pitch p*i

def Safe (p : Params) : Prop :=
  p.Ready ∧ 0 < p.cap ∧ 3*(3*p.n*p.cap)*(count p+1) ≤ p.n*p.h ∧
  4*p.n*p.h*p.cap < 3*p.rank
instance (p : Params) : Decidable (Safe p) := by unfold Safe; infer_instance

theorem pitch_pos (hp : Safe p) : 0 < pitch p := by
  have hn := hp.1.1.1
  have hu := hp.2.1
  unfold pitch
  positivity

theorem span (hp : Safe p) : 3*pitch p*(count p+1) ≤ (p.n:ℤ)*p.h := by
  unfold pitch
  exact_mod_cast hp.2.2.1

theorem wide (hp : Safe p) (hr : p.rank ≤ r) : 2*pitch p*(count p+1) < unit p r := by
  have h := span hp
  have hh : (p.n:ℤ)*p.h ≤ unit p p.rank := by
    unfold unit
    have q : (p.h:ℤ)*p.n ≤ 3*p.t*3*p.rank+3*p.h := by exact_mod_cast hp.1.1.2
    linarith only [q]
  have h' : unit p p.rank ≤ unit p r := by
    unfold unit
    exact add_le_add_left (mul_le_mul_of_nonneg_left (by omega) (by positivity)) _
  linarith only [hh,h',h,mul_pos (pitch_pos hp) (show (0:ℤ) < count p+1 by positivity)]

theorem displaced (hp : Safe p) (ha : -2 ≤ a ∧ a ≤ 2) (hi : i < count p) (c : ℕ) :
    pitch p < trans p c a i ∧ trans p c a i ≤ 3*(p.n:ℤ)*c+2*(p.n:ℤ)*p.h := by
  have hd := pitch_pos hp
  have ld := mul_nonneg hd.le (Int.natCast_nonneg i)
  have lim := mul_le_mul_of_nonneg_left (show (i:ℤ) ≤ count p by omega) hd.le
  unfold trans pos
  constructor <;> linarith only [span hp,hd,lim,ld,mul_le_mul_of_nonneg_right ha.1 ld,
    mul_le_mul_of_nonneg_right ha.2 ld,mul_nonneg (Int.natCast_nonneg p.n) (Int.natCast_nonneg c)]

theorem phase (hp : Safe p) (a : ℤ) (c i : ℕ) : trans p c a i % 3 = 1 := by
  rw [trans,show a*pitch p*i=3*(a*p.n*p.cap*i) by unfold pitch; ring,
    Int.add_mul_emod_self_left]
  exact Mesh.congr hp.1 c

theorem reach (hp : Safe p) (hw : w < p.cap) :
    -pitch p ≤ 3*(p.n:ℤ)*(w-(p.t:ℤ)) ∧ 3*(p.n:ℤ)*(w-(p.t:ℤ)) ≤ pitch p := by
  have ht := hp.1.2.2.2.2.1
  have hh : -(p.cap:ℤ) ≤ w-(p.t:ℤ) ∧ (w:ℤ)-p.t ≤ p.cap := by omega
  unfold pitch
  rw [← mul_neg]
  exact ⟨mul_le_mul_of_nonneg_left hh.1 (by positivity),mul_le_mul_of_nonneg_left hh.2 (by positivity)⟩

theorem allow (hp : Safe p) (hr : p.rank ≤ r) (ha : 0 ≤ a)
    (h : unit p r*a ≤ 6*(p.n:ℤ)*r*b+4*(p.n:ℤ)*p.h*p.cap) :
    3*(p.t:ℤ)*a ≤ 2*p.n*b := by
  by_contra! h'
  have strict : 4*(p.n:ℤ)*p.h*p.cap < 3*(r:ℤ) := by
    exact_mod_cast lt_of_lt_of_le hp.2.2.2 (Nat.mul_le_mul_left 3 hr)
  have hn := mul_le_mul_of_nonneg_left
    (show 2*(p.n:ℤ)*b+1 ≤ 3*p.t*a by omega) (Int.natCast_nonneg r)
  unfold unit at h
  linarith only [strict,h,hn,mul_nonneg (Int.natCast_nonneg p.h) ha]

set_option maxHeartbeats 1500000 in
theorem feasible_shift (hp : Safe p) (hr : p.rank ≤ r) (hw : w < p.cap)
    (hw' : e ≤ 2*r*w) (weight : (c:ℤ)*w+(e:ℤ)*u ≤ 2*(r:ℤ)*u*w)
    (hx : 0 ≤ x ∧ x ≤ 3*(p.n:ℤ)*c+2*(p.n:ℤ)*p.h)
    (hy : 0 ≤ y ∧ y ≤ 3*(p.n:ℤ)*e+2*(p.n:ℤ)*p.h)
    (co : x/unit p r = ix p (y/unit p r) l)
    (extra : l%2=1 → unit p r ≤ x%unit p r + y%unit p r) :
    admissible p (y/unit p r) l (min (p.cap:ℤ) u) w := by
  let m := unit p r
  let j := y/m
  let i := x/m
  have hm := unit_pos hp.1 hr
  have rx := rem hm x
  have ry := rem hm y
  have h₀ : 0 ≤ i := Int.ediv_nonneg hx.1 hm.le
  have h₁ : 0 ≤ j := Int.ediv_nonneg hy.1 hm.le
  have ex : x%m+m*i ≤ 3*(p.n:ℤ)*c+2*(p.n:ℤ)*p.h := by
    rw [show i=x/m from rfl, Int.emod_add_mul_ediv]; exact hx.2
  have ey : y%m+m*j ≤ 3*(p.n:ℤ)*e+2*(p.n:ℤ)*p.h := by
    rw [show j=y/m from rfl, Int.emod_add_mul_ediv]; exact hy.2
  have hrw : (e:ℤ) ≤ 2*(r:ℤ)*w := by exact_mod_cast hw'
  have nn := mul_nonneg (Int.natCast_nonneg p.n) (Int.natCast_nonneg p.h)
  constructor
  · apply allow hp hr h₁
    change m*j ≤ _
    have := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ p.cap by omega) nn
    linarith only [ey,ry.1,mul_le_mul_of_nonneg_left hrw (Int.natCast_nonneg p.n),this,nn]
  by_cases big : p.cap ≤ u
  · left; omega
  right
  rw [show min (p.cap:ℤ) u = u by omega,← co]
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
    mul_le_mul_of_nonneg_right ey (Int.natCast_nonneg u),
    mul_le_mul_of_nonneg_left weight (Int.natCast_nonneg p.n),aux,
    mul_le_mul_of_nonneg_left (show (w:ℤ)+u ≤ 2*p.cap by omega) nn]

end E612.Odd.Mesh.Wide
