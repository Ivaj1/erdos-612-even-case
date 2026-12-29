import ShoalCarry
namespace E612.Shoal
open Sea Hill Bank Bridge Lake Beam Reef Port
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


def big (q v : Int) := (27-q-v)*(2*q-27)
def small (q v : Int) := 2*q-27+v

theorem cap1 (i : 14≤q) (j : 1≤v) : 3*big q v≤25*small q v := by
  have :=Int.mul_nonneg (by omega : 0≤v-1) (by omega : 0≤6*q-56)
  have f : 0≤(6*q-91)*(q-16) := by
    by_cases h : q≤15
    · have :=Int.mul_nonneg (by omega : 0≤91-6*q) (by omega : 0≤16-q);grind
    exact Int.mul_nonneg (by omega) (by omega)
  unfold big small;grind

theorem cap2 (i : 14≤q) (j : 2≤v) : 7*big q v≤45*small q v := by
  have :=Int.mul_nonneg (by omega : 0≤v-2) (by omega : 0≤14*q-144)
  have f : 0≤(14*q-225)*(q-16) := by
    by_cases h : q≤16
    · have :=Int.mul_nonneg (by omega : 0≤225-14*q) (by omega : 0≤16-q);grind
    exact Int.mul_nonneg (by omega) (by omega)
  unfold big small;grind

theorem cap3 (i : 14≤q) (j : 3≤v) : big q v≤5*small q v := by
  have :=Int.mul_nonneg (by omega : 0≤v-3) (by omega : 0≤2*q-22)
  have f : 0≤(2*q-33)*(q-16) := by
    by_cases h : q≤16
    · have :=Int.mul_nonneg (by omega : 0≤33-2*q) (by omega : 0≤16-q);grind
    exact Int.mul_nonneg (by omega) (by omega)
  unfold big small;grind

theorem cap4 (i : 14≤q) (j : 4≤v) : 9*big q v≤35*small q v := by
  have :=Int.mul_nonneg (by omega : 0≤v-4) (by omega : 0≤18*q-208)
  have f : 0≤(18*q-299)*(q-16) := by
    by_cases h : q≤16
    · have :=Int.mul_nonneg (by omega : 0≤299-18*q) (by omega : 0≤16-q);grind
    exact Int.mul_nonneg (by omega) (by omega)
  unfold big small;grind
end E612.Shoal
