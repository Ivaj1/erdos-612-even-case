import ShoalCeiling
namespace E612.Shoal
open Sea Hill Bank Bridge Lake Beam Reef Port
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


def limit (n a b : Int) : Prop :=
  2≤n ∧ 1≤b ∧ b≤a ∧ a≤9*b ∧
  ∀ q v : Int, 14≤q → 1≤v → 3*q-27+v<n*v → b*big q v≤a*small q v

theorem sevenRate : limit 7 35 9 := by
  refine ⟨by decide,by decide,by decide,by decide,?_⟩
  intro q v i j u
  by_cases f : 4≤v
  · exact cap4 i f
  rw [show q=14 by omega];unfold big small;omega

theorem tenRate : limit 10 5 1 := by
  refine ⟨by decide,by decide,by decide,by decide,?_⟩
  intro q v i j u
  by_cases f : 3≤v
  · rw [Int.one_mul];exact cap3 i f
  rw [show q=14 by omega];unfold big small;omega

theorem nineteenRate : limit 19 45 7 := by
  refine ⟨by decide,by decide,by decide,by decide,?_⟩
  intro q v i j u
  by_cases f : 2≤v
  · exact cap2 i f
  rw [show q=14 by omega];unfold big small;omega

theorem twentyTwoRate : limit 22 33 4 := by
  refine ⟨by decide,by decide,by decide,by decide,?_⟩
  intro q v i j u
  by_cases f : 2≤v
  · have :=cap2 i f;unfold small at *;omega
  rw [show v=1 by omega]
  rcases (show q=14 ∨ q=15 by omega) with rfl|rfl <;> decide

theorem anyRate (n : Int) (g : 2≤n) : limit n 25 3 := by
  refine ⟨g,by decide,by decide,by decide,?_⟩
  intro q v i j u
  exact cap1 i j
end E612.Shoal
