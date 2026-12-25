import Odd.JointShift

/-! Reuse both certified sheets. Displacements here are measured in multiples
of three, so each layer unit spans 2848 ticks. -/
namespace E612.Odd.Hex
open Grid Mesh
open Joint (Spec Sized Sheet cap single joint admits)
set_option maxHeartbeats 2500000

structure Plan where
  s : Spec
  reach : ℕ
  offset : ℕ
  rank : ℕ
  bias : ℤ

def Plan.radius (ρ : Plan) := 2848*ρ.reach
def Plan.params (ρ : Plan) : Params := ⟨2848,ρ.s.t,36,65536,33423,ρ.rank,ρ.offset⟩

/-- For a multiple of g, compare the first excluded integer, not the
unrounded expression used to generate the mask. -/
def gate (ρ : Plan) (b z v g : ℕ) : Prop :=
  0 < g ∧ 17088*ρ.rank*b + 2848*ρ.offset*z + 8544*ρ.reach*v <
    (9*ρ.s.t*ρ.rank+3*ρ.offset)*((cap ρ.s b z v/g+1)*g)
instance (ρ : Plan) (b z v g : ℕ) : Decidable (gate ρ b z v g) := by
  unfold gate; infer_instance

def Safe (ρ : Plan) : Prop :=
  ρ.params.Ready ∧ Sized ρ.s ∧
  8544*(2*ρ.reach+36) < 9*ρ.s.t*ρ.rank+3*ρ.offset ∧
  (∀ w : Fin 36, 0 < w.val → gate ρ w.val 1 1 1) ∧
  (∀ u w : Fin 36, 0 < u.val → 0 < w.val →
    gate ρ (u.val*w.val) (u.val+w.val) (max u.val w.val) (Nat.gcd u.val w.val)) ∧
  3*(ρ.reach+(35-ρ.s.t)) < ρ.offset ∧ ρ.offset%3=1

instance (ρ : Plan) : Decidable (Safe ρ) := by unfold Safe; infer_instance

def trans (ρ : Plan) (c : ℕ) (a : ℤ) := 8544*(c:ℤ)+2848*ρ.offset+3*a

variable {ρ : Plan} {r c e u w : ℕ} {a b x y l : ℤ}

theorem wide (hp : Safe ρ) (hr : ρ.rank ≤ r) :
    8544*(2*(ρ.reach:ℤ)+36) < unit ρ.params r := by
  have h : 8544*(2*ρ.reach+36) < 9*ρ.s.t*r+3*ρ.offset :=
    lt_of_lt_of_le hp.2.2.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hr) _)
  change _ < 9*(ρ.s.t:ℤ)*r+3*ρ.offset
  exact_mod_cast h

theorem displaced (hp : Safe ρ) (ha : -(ρ.radius:ℤ) ≤ a) (c : ℕ) :
    8544*(35-(ρ.s.t:ℤ)) < trans ρ c a := by
  have := hp.2.2.2.2.2.1
  unfold trans
  unfold Plan.radius at ha
  omega

theorem phase (hp : Safe ρ) (a : ℤ) (c : ℕ) : trans ρ c a % 3 = 1 := by
  have := hp.2.2.2.2.2.2
  unfold trans
  omega

/-- The coefficient of the rank has the required sign at infinity.
At the starting rank only the first excluded multiple matters. -/
theorem allow (hp : Safe ρ) (hr : ρ.rank ≤ r) {B Z V G : ℕ} {d : ℤ}
    (bound : gate ρ B Z V G) (dv : (G:ℤ) ∣ d)
    (h : unit ρ.params r*d ≤ 17088*(r:ℤ)*B + 2848*(ρ.offset:ℤ)*Z + 8544*(ρ.reach:ℤ)*V) :
    d ≤ cap ρ.s B Z V := by
  have ht := hp.2.1.1
  by_contra! hlt
  have hd : (d.toNat:ℤ) = d := by omega
  have hac : cap ρ.s B Z V < d.toNat := by omega
  have inf : 5696*B < d.toNat*(3*ρ.s.t) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < 3*ρ.s.t)).mp (lt_of_le_of_lt (le_max_left _ _) hac)
  obtain ⟨hg,first⟩ := bound
  have dvd : G ∣ d.toNat := by
    rw [← hd] at dv
    exact_mod_cast dv
  obtain ⟨z,hz⟩ := dvd
  have le : (cap ρ.s B Z V/G + 1)*G ≤ d.toNat := by
    rw [hz,Nat.mul_comm G] at hac ⊢
    exact Nat.mul_le_mul_right _ ((Nat.div_lt_iff_lt_mul hg).mpr hac)
  have base := first.trans_le (Nat.mul_le_mul_left _ le)
  zify at base hr inf
  rw [hd] at inf base
  have hmul := mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr inf.le)
  change (9*(ρ.s.t:ℤ)*r+3*ρ.offset)*d ≤ _ at h
  linarith only [h,base,hmul]

/-- The two positive translations cannot simultaneously attain the radius. -/
theorem balanced {g : ℤ} (ha : a ≤ ρ.radius) (hb : b ≤ ρ.radius)
    (hg : -(ρ.radius:ℤ) ≤ g) (abc : a+b+g=0) (u w : ℕ) :
    a*w+b*u ≤ (ρ.radius:ℤ)*↑(max u w) := by
  have hsum : a+b ≤ ρ.radius := by omega
  rcases le_total u w with h|h
  · rw [max_eq_right h]
    linarith only [mul_le_mul_of_nonneg_right hsum (Int.natCast_nonneg u),
      mul_le_mul_of_nonneg_right ha (show 0 ≤ (w:ℤ)-u by omega)]
  rw [max_eq_left h]
  linarith only [mul_le_mul_of_nonneg_right hsum (Int.natCast_nonneg w),
    mul_le_mul_of_nonneg_right hb (show 0 ≤ (u:ℤ)-w by omega)]

theorem feasible (hp : Safe ρ) (hr : ρ.rank ≤ r) {g : ℤ}
    (hu : 1 ≤ u) (hw : 1 ≤ w) (wlt : w < 36)
    (hw' : e ≤ 2*r*w) (weight : (c:ℤ)*w+(e:ℤ)*u ≤ 2*(r:ℤ)*u*w)
    (ha : a ≤ ρ.radius) (hb : b ≤ ρ.radius) (hg : -(ρ.radius:ℤ) ≤ g)
    (abc : a+b+g=0) (hx : x = trans ρ c a) (hy : y = trans ρ e b)
    (co : x/unit ρ.params r = ix ρ.params (y/unit ρ.params r) l)
    (extra : l%2=1 → unit ρ.params r ≤ x%unit ρ.params r + y%unit ρ.params r) :
    admits ρ.s (y/unit ρ.params r) l (min 36 (u:ℤ)) w := by
  let m := unit ρ.params r
  let j := y/m
  let i := x/m
  have hm := unit_pos hp.1 hr
  have rx := rem hm x
  have ry := rem hm y
  have ex : x%m+m*i = 8544*(c:ℤ)+2848*ρ.offset+3*a := by
    rw [show i=x/m from rfl, Int.emod_add_mul_ediv]; exact hx
  have ey : y%m+m*j = 8544*(e:ℤ)+2848*ρ.offset+3*b := by
    rw [show j=y/m from rfl, Int.emod_add_mul_ediv]; exact hy
  have hrw : (e:ℤ) ≤ 2*(r:ℤ)*w := by exact_mod_cast hw'
  constructor
  · unfold Plan.radius at hb
    apply allow hp hr (hp.2.2.2.1 ⟨w,wlt⟩ hw) (one_dvd _)
    change m*j ≤ _
    push_cast at hb ⊢
    linarith only [ey,ry.1,hrw,hb]
  by_cases big : 36 ≤ u
  · left; omega
  right
  change x/unit ρ.params r = ix ρ.s.params (y/unit ρ.params r) l at co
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
  rw [Int.toNat_natCast]
  have wu : (Nat.gcd u w:ℤ) ∣ (u:ℤ) := by exact_mod_cast Nat.gcd_dvd_left u w
  have ww : (Nat.gcd u w:ℤ) ∣ (w:ℤ) := by exact_mod_cast Nat.gcd_dvd_right u w
  have wq : (Nat.gcd u w:ℤ) ∣ q := by unfold q; rcases min_choice (u:ℤ) w with e|e <;> rw [e] <;> assumption
  apply allow hp hr (hp.2.2.2.2.1 ⟨u,by omega⟩ ⟨w,wlt⟩ hu hw)
    (dvd_add (dvd_add (dvd_mul_of_dvd_right ww _) (dvd_mul_of_dvd_right wu _)) (dvd_mul_of_dvd_right wq _))
  change m*(i*w+j*u+l%2*q) ≤ _
  have strong := balanced ha hb hg abc u w
  unfold Plan.radius at strong
  push_cast at *
  linarith only [congrArg (fun x => x*(w:ℤ)) ex, congrArg (fun x => x*(u:ℤ)) ey,
    weight,aux,strong]

end E612.Odd.Hex
