import MidStep
namespace E612.Mid
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {t r L x y z R p q w A B n j k : Int}

theorem sq (x : Int) : 0≤x*x := by
  by_cases a : x≤0
  · have := Int.mul_nonneg (show 0≤-x by omega) (show 0≤-x by omega);grind
  exact Int.mul_nonneg (by omega) (by omega)

def slack (t p q w d h k u : Int) : Int :=
  u*(q-p)*(q-w+p) - p*(d*(t-p)+k*(2*q-3*t))+h*(q-2*p)

theorem easier (s : legal t p q w) {d h u : Int} (hu : 0≤u) :
    slack t p q (3*t+1-q-p) d h k u ≤ slack t p q w d h k u := by
  unfold legal at s
  by_cases b : p≤q
  · have := Int.mul_nonneg hu (Int.mul_nonneg (show 0≤q-p by omega)
        (show 0≤3*t+1-q-p-w by omega))
    unfold slack;grind
  have f : 3*t+1-q-p=w := by omega
  rw [f];omega

theorem middleSlack (s : legal t p q w) : 0≤slack t p q w 6 9 8 3 := by
  apply Int.le_trans _ (easier s (by decide))
  unfold legal at s
  unfold slack
  by_cases b : 16*q≤27*t-15
  · have := Int.mul_nonneg (show 0≤p-1 by omega) (show 0≤27*t-15-16*q by omega)
    have := Int.mul_nonneg (show 0≤q by omega) (show 0≤q by omega)
    rcases (show q=9 ∨ q=10 ∨ q=11 ∨ q=12 ∨ q=13 ∨ q=14 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl <;> grind
  have := Int.mul_nonneg (show 0≤3*t-q-p by omega) (show 0≤16*q-27*t+15 by omega)
  have := sq (44*q+21-84*t)
  have := Int.mul_nonneg (show 0≤t-7 by omega) (show 0≤t+1 by omega)
  grind

theorem sharpSlack (s : legal 9 p q w) {u : Int} (hu : u=2758 ∨ u=2796) :
    0≤slack 9 p q w 5554 8312 7608 u := by
  apply Int.le_trans _ (easier s (by omega))
  unfold legal at s
  unfold slack
  by_cases a : q≤14
  · have := Int.mul_nonneg (show 0≤p-1 by omega) (show 0≤15-p by omega)
    have := sq p
    rcases (show q=12 ∨ q=13 ∨ q=14 by omega) with rfl|rfl|rfl <;> rcases hu with rfl|rfl <;> grind
  have b : 0≤(q-17)*(20770*(q-17)+8354) := by
    by_cases z : q<17
    · have := Int.mul_nonneg (show 0≤17-q by omega)
        (show 0≤20770*(17-q)-8354 by omega)
      grind
    exact Int.mul_nonneg (by omega) (by omega)
  have := Int.mul_nonneg (show 0≤27-q-p by omega)
      (show 0≤15216*q-216030-38*(27-q+p) by omega)
  have := Int.mul_nonneg (show 0≤u-2758 by omega)
    (Int.mul_nonneg (show 0≤q-p by omega) (show 0≤q-(3*9+1-q-p)+p by omega))
  grind

theorem thirds (a : 1≤p) (b : 1≤w) (s : p+q+w≤3*t) (f : 3*t<2*q) :
    0<slack t p q w 3 0 3 1 := by
  have := sq (p-(q-p-w))
  have := Int.mul_pos b (show 0<q-p-w by omega)
  have := Int.mul_nonneg (show 0≤p by omega) (show 0≤3*t-p-q-w by omega)
  unfold slack;grind
end E612.Mid
