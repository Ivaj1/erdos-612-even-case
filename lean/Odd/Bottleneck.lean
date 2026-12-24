import Odd.AdaptiveSurface
import Odd.AdaptiveVertices
import Odd.AdaptiveTest
import Odd.StillT8Data

/-! Limits on charging a single stationary margin on the older charts.
These are tests of a proof strategy, with the rises read from the v3
data. They give no counterexamples to the diameter bound. -/
namespace E612.Odd.Bottleneck
open Adaptive
set_option maxRecDepth 32000
set_option maxHeartbeats 2000000

def edge9 (K : ℤ) (i j k : ℕ) (F G : ℕ → ℤ) :=
  ∀ u w : ℕ, 1 ≤ u → u ≤ 36 → 1 ≤ w → w < 36 → w ≠ 9 → permit i j 0 u w →
    F u - G w + K ≤ ((w:ℤ)-9)*S vals j k i 0

theorem nine {K : ℤ} {F G H : ℕ → ℤ}
    (a : edge9 K 2046 51 750 H F) (b : edge9 K 51 750 2046 F G)
    (c : edge9 K 750 2046 51 G H) : 3*K ≤ 208 := by
  have x := a 13 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by unfold permit; decide)
  have y := b 1 14 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by unfold permit; decide)
  have z := c 14 13 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by unfold permit; decide)
  rw [show S vals 51 750 2046 0 = 69056 by decide +kernel] at x
  rw [show S vals 750 2046 51 0 = 42448 by decide +kernel] at y
  rw [show S vals 2046 51 750 0 = 85104 by decide +kernel] at z
  omega

def edge8 (K : ℤ) (j l : ℕ) (F G : ℕ → ℤ) :=
  ∀ u w : ℕ, 1 ≤ u → u ≤ 42 → 1 ≤ w → w < 42 → w ≠ 8 →
    24*j ≤ 602*w → 24*(Mesh.src StillT8.params j l*w+j*u) ≤ 602*(u*w) →
    F u - G w + K ≤ ((w:ℤ)-8)*StillT8.cert.rise j l

theorem eight {K : ℤ} {F G H : ℕ → ℤ}
    (a : edge8 K 0 0 H F) (b : edge8 K 0 600 F G)
    (c : edge8 K 300 0 G H) : 3*K ≤ 13 := by
  have x := a 12 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel)
  have y := b 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel)
  have z := c 1 12 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel)
  rw [show StillT8.cert.rise 0 0 = 1117 by decide +kernel] at x
  rw [show StillT8.cert.rise 0 600 = 1116 by decide +kernel] at y
  rw [show StillT8.cert.rise 300 0 = 3911 by decide +kernel] at z
  omega

end E612.Odd.Bottleneck
