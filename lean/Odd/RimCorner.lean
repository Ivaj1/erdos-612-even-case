import Odd.VaryPlans
import Odd.WeaveVertex9

/-! An obstruction to tying the corrections on all faces meeting at
a vertex. The three transitions are strictly admissible in the limit
and their total excess equals 3t. The common scale is arbitrary. -/
namespace E612.Odd.Rim
set_option maxHeartbeats 2000000

/-- In the (j,k) chart the lower corner is (j-a,k-b).
The index s chooses one of the two triangles of its unit square. -/
def Incident (a b s : ℕ) :=
  a ≤ 1 ∧ b ≤ 1 ∧ s ≤ 1 ∧ s ≤ a+b ∧ a+b ≤ s+1

instance (a b s : ℕ) : Decidable (Incident a b s) := by unfold Incident; infer_instance

def Strict (t i j k u w : ℕ) :=
  i+j+k = 2848 ∧ 0 < i ∧ 0 < j ∧ 0 < k ∧ 0 < u ∧ u < 36 ∧ 0 < w ∧ w < 36 ∧
  3*t*(i*w+j*u) < 5696*u*w

instance (t i j k u w : ℕ) : Decidable (Strict t i j k u w) := by
  unfold Strict; infer_instance

def Common (P : Grid.Surface) (t : ℕ) (K : ℝ) (G : ℕ → ℕ → ℕ → ℝ) :=
  ∀ i j k u w a b s : ℕ, Strict t i j k u w → Incident a b s →
    G i j u - G j k w ≤ ((w:ℝ)-t)*
      (K + Grid.slope P ((j:ℤ)-a) (2*((k:ℤ)-b)+s))

theorem corner8 (K : ℝ) (G : ℕ → ℕ → ℕ → ℝ) : ¬Common Link.base8.P 8 K G := by
  intro h
  have A := h 904 88 1856 10 1 0 0 0 (by decide) (by decide)
  have B := h 88 1856 904 1 13 1 0 0 (by decide) (by decide)
  have C := h 1856 904 88 13 10 0 1 1 (by decide) (by decide)
  have e₁ : Grid.slope Link.base8.P 88 3712 = 4251 := by decide +kernel
  have e₂ : Grid.slope Link.base8.P 1855 1808 = 11975 := by decide +kernel
  have e₃ : Grid.slope Link.base8.P 904 175 = -30823 := by decide +kernel
  norm_num [e₁,e₂,e₃] at A B C
  linarith only [A,B,C]

theorem corner9 (K : ℝ) (G : ℕ → ℕ → ℕ → ℝ) :
    ¬Common (Adaptive.plane Weave.Rated.U9.vals) 9 K G := by
  intro h
  have A := h 812 72 1964 11 1 1 0 0 (by decide) (by decide)
  have B := h 72 1964 812 1 15 1 0 0 (by decide) (by decide)
  have C := h 1964 812 72 15 11 0 1 0 (by decide) (by decide)
  have e₁ : Grid.slope (Adaptive.plane Weave.Rated.U9.vals) 71 3928 = 3091 := by decide +kernel
  have e₂ : Grid.slope (Adaptive.plane Weave.Rated.U9.vals) 1963 1624 = 6915 := by decide +kernel
  have e₃ : Grid.slope (Adaptive.plane Weave.Rated.U9.vals) 812 142 = -20661 := by decide +kernel
  norm_num [e₁,e₂,e₃] at A B C
  linarith only [A,B,C]

end E612.Odd.Rim
