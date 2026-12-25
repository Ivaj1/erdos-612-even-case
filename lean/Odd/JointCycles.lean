import Odd.JointLimits
import Odd.JointEight
import Odd.JointNine

/-! A local obstruction even after the integer masks are recomputed.

The two triangles use the actual packed vertex functions. Only three
inequalities at each triangle are needed. The replacement charges can
be arbitrary integers and can be selected independently for every
triangle. There are no sign, budget, order or rounding requirements on
the new charges. The obstruction concerns this certificate scheme only.
-/
namespace E612.Odd.Joint.Limits
open E612.Odd.Adaptive (S Fees Anchor)
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

/-- The minimal mask at the starting rank and at infinity, in integer form. -/
def seen (t J h r b z v n : ℕ) :=
  n*(3*t) ≤ 5696*b ∨
    (9*t*r+3*h)*n ≤ 17088*r*b+2848*h*z+8544*J*v

/-- One side of a unit triangle of orientation 1, with no credit required. -/
def side (t J h r i j : ℕ) (s : ℤ) (f g : Fees) :=
  ∀ p q : ℕ, 1 ≤ p → p < 36 → 1 ≤ q → q < 36 →
    seen t J h r q 1 1 j →
    seen t J h r (p*q) (p+q) (max p q) (i*q+j*p+min p q) →
    f p - g q ≤ ((q:ℤ)-t)*s

def localTest (t J h r : ℕ) (P : ℕ → ℕ) :=
  ∀ i j k : ℕ, i+j+k+2=2848 →
    ∃ f g e : Fees,
      side t J h r i j (S P j k i 1) f g ∧
      side t J h r j k (S P k i j 1) g e ∧
      side t J h r k i (S P i j k 1) e f

variable {ρ : Spec} {J h r : ℕ} {bias : ℤ}

theorem seen_le (safe : Safe ρ) {b z v d n : ℕ}
    (bound : gate ρ b z v d) (div : d ∣ n)
    (hit : seen ρ.t ρ.reach ρ.offset ρ.rank b z v n) :
    n ≤ cap ρ b z v := by
  rcases hit with inf | base
  · exact le_trans ((Nat.le_div_iff_mul_le (by have := safe.2.1.1; omega : 0 < 3*ρ.t)).mpr inf)
      (le_max_left _ _)
  by_contra! lt
  obtain ⟨pos,test⟩ := bound
  obtain ⟨m,eq⟩ := div
  rw [eq,Nat.mul_comm d] at lt
  have le : (cap ρ b z v/d+1)*d ≤ n := by
    rw [eq,Nat.mul_comm d]
    exact Nat.mul_le_mul_right _ ((Nat.div_lt_iff_lt_mul pos).mpr lt)
  exact (test.trans_le (Nat.mul_le_mul_left _ le)).not_ge base

theorem weaken (safe : Safe ρ) {i j : ℕ} {s : ℤ} {f g : Fees}
    (rule : Rule ρ i j 1 s f g) :
    side ρ.t ρ.reach ρ.offset ρ.rank i j s f g := by
  intro p q hp hp' hq hq' a b
  have div : Nat.gcd p q ∣ i*q+j*p+min p q := by
    have x := Nat.gcd_dvd_left p q
    have y := Nat.gcd_dvd_right p q
    refine dvd_add (dvd_add (dvd_mul_of_dvd_right y _) (dvd_mul_of_dvd_right x _)) ?_
    rcases min_choice p q with e | e <;> rwa [e]
  have one := seen_le safe (safe.2.2.2.1 ⟨q,hq'⟩ hq) (one_dvd _) a
  have two := seen_le safe (safe.2.2.2.2.1 ⟨p,hp'⟩ ⟨q,hq'⟩ hp hq) div b
  have tr := rule.2.2.2 p q hp hp'.le hq hq' ⟨one, Or.inr (by simpa [joint] using two)⟩
  omega

theorem local_of_verified {P : ℕ → ℕ} (safe : Safe ρ) (anc : Anchor P) (rows : Rows ρ P 60) :
    localTest ρ.t ρ.reach ρ.offset ρ.rank P := by
  intro i j k eq
  obtain ⟨f,g,e,a,b,c⟩ := every safe.2.1 anc rows (I:=i) (J:=j) (K:=k) (s:=1)
    (by omega) (by omega)
  exact ⟨f,g,e,weaken safe a,weaken safe b,weaken safe c⟩

theorem at9 : localTest 9 33425 100354 12633107 T9.vals :=
  local_of_verified safe9 T9.anchored T9.allRows

theorem at8 : localTest 8 3745 11329 948168 T8.vals :=
  local_of_verified safe8 T8.anchored T8.allRows

theorem slopes9 : S T9.vals 112 407 2327 1 = 68433 ∧
    S T9.vals 407 2327 112 1 = 45872 ∧ S T9.vals 2327 112 407 1 = 82303 := by
  decide +kernel

theorem slopes8 : S T8.vals 239 347 2260 1 = 61918 ∧
    S T8.vals 347 2260 239 1 = 59670 ∧ S T8.vals 2260 239 347 1 = 75020 := by
  decide +kernel

/-- With the current slopes the 2, 8, 15 cycle would require 31085 ≤ 0. -/
theorem forcing9 {P : ℕ → ℕ}
    (gap : 7*S P 112 407 2327 1 + 1*S P 407 2327 112 1 > 6*S P 2327 112 407 1)
    (ok : localTest 9 J h r P) :
    17088*r*30+2848*h*17+8544*J*15 < (81*r+3*h)*6336 := by
  obtain ⟨f,g,e,a,b,c⟩ := ok 112 407 2327 (by decide)
  by_contra! bad
  have x := a 2 8 (by decide) (by decide) (by decide) (by decide) (.inl (by decide)) (.inl (by decide))
  have y := b 8 15 (by decide) (by decide) (by decide) (by decide) (.inl (by decide)) (.inl (by decide))
  have z := c 15 2 (by decide) (by decide) (by decide) (by decide) (.inl (by decide)) (.inr bad)
  norm_num at x y z
  omega

theorem exclude9 (ok : localTest 9 J h r T9.vals) :
    17088*r*30+2848*h*17+8544*J*15 < (81*r+3*h)*6336 := by
  apply forcing9 _ ok
  rw [slopes9.1,slopes9.2.1,slopes9.2.2]
  decide

/-- With the current slopes the 3, 4, 15 cycle would require 23130 ≤ 0. -/
theorem forcing8 {P : ℕ → ℕ}
    (gap : 5*S P 239 347 2260 1 + 4*S P 347 2260 239 1 > 7*S P 2260 239 347 1)
    (ok : localTest 8 J h r P) :
    17088*r*60+2848*h*19+8544*J*15 < (72*r+3*h)*14249 := by
  obtain ⟨f,g,e,a,b,c⟩ := ok 239 347 2260 (by decide)
  by_contra! bad
  have x := a 3 4 (by decide) (by decide) (by decide) (by decide) (.inl (by decide)) (.inl (by decide))
  have y := b 4 15 (by decide) (by decide) (by decide) (by decide) (.inl (by decide)) (.inr bad)
  have z := c 15 3 (by decide) (by decide) (by decide) (by decide) (.inl (by decide)) (.inl (by decide))
  norm_num at x y z
  omega

theorem exclude8 (ok : localTest 8 J h r T8.vals) :
    17088*r*60+2848*h*19+8544*J*15 < (72*r+3*h)*14249 := by
  apply forcing8 _ ok
  rw [slopes8.1,slopes8.2.1,slopes8.2.2]
  decide

theorem flexible9 (funds : funded T9.cfg J bias) (shift : 3*(J+26) < h)
    (ok : localTest 9 J h r T9.vals) : 12560692 ≤ r := by
  have := reach9 funds
  have := exclude9 ok
  omega

theorem flexible8 (funds : funded T8.cfg J bias) (shift : 3*(J+27) < h)
    (ok : localTest 8 J h r T8.vals) : 939162 ≤ r := by
  have := reach8 funds
  have := exclude8 ok
  omega

/-- A one-sided change in at least one slope is necessary to bypass the obstruction. -/
theorem stable9 {P : ℕ → ℕ} (funds : funded T9.cfg J bias) (shift : 3*(J+26) < h)
    (ok : localTest 9 J h r P) (small : r < 12560692) :
    S P 112 407 2327 1 ≤ 66212 ∨ S P 407 2327 112 1 ≤ 43651 ∨ 84524 ≤ S P 2327 112 407 1 := by
  by_contra! narrow
  have := reach9 funds
  have := forcing9 (by omega) ok
  omega

/-- A one-sided change in at least one slope is necessary to bypass the obstruction. -/
theorem stable8 {P : ℕ → ℕ} (funds : funded T8.cfg J bias) (shift : 3*(J+27) < h)
    (ok : localTest 8 J h r P) (small : r < 939162) :
    S P 239 347 2260 1 ≤ 60472 ∨ S P 347 2260 239 1 ≤ 58224 ∨ 76466 ≤ S P 2260 239 347 1 := by
  by_contra! narrow
  have := reach8 funds
  have := forcing8 (by omega) ok
  omega

/-- The averaging span must fit within one grid interval in the present
counting argument. These two bounds are independent of the heights. -/
theorem width9 (funds : funded T9.cfg J bias) (shift : h ≤ 3*(J+26)+1)
    (wide : 8544*(2*J+36) < 81*r+3*h) : 7051518 ≤ r := by
  have := reach9 funds
  omega

theorem width8 (funds : funded T8.cfg J bias) (shift : h ≤ 3*(J+31)+1)
    (wide : 8544*(2*J+36) < 72*r+3*h) : 892614 ≤ r := by
  have := reach8 funds
  omega

end E612.Odd.Joint.Limits
