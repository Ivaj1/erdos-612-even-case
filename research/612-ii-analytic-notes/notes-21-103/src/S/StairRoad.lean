import DuneRoute
namespace E612.Stair
open Hill Bank Bridge Lake Lagoon Sea Dune
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

inductive Road (r : Int) : Rat → Rat → Rat → Rat → Rat → Prop where
| drift {δ μ ε ν : Rat} (a : ε≤δ) (b : μ≤ν) : Road r δ μ ε ν 0
| move {ξ η α β τ : Rat} {p q w : Int} (s : Paid r ξ η α β τ p q w) :
    Road r (ξ-η) (Dune.W r ξ η) (α-β) (Dune.W r α β) (weight p q w*τ)
| join {δ μ ε ν φ ψ i j : Rat} (a : Road r δ μ ε ν i) (b : Road r ε ν φ ψ j) :
    Road r δ μ φ ψ (i+j)

theorem basic (s : Road r δ μ φ ψ i) : φ≤δ ∧ μ≤ψ ∧ 0≤i := by
  induction s with
  | drift => grind
  | move j => have :=details j;grind
  | join => grind

theorem reach (s : Dune.Walk r ξ η α β τ) :
    Road r (ξ-η) (Dune.W r ξ η) (α-β) (Dune.W r α β) τ := by
  induction s with
  | drift a b d g => exact .drift (by grind) g
  | move s => exact .move s
  | join s t ih jh => exact .join ih jh

def Cross (r : Int) (δ μ φ ψ τ ι : Rat) :=
    ∃ ν i j, Road r δ μ ι ν i ∧ Road r ι ν φ ψ j ∧ τ=i+j
end E612.Stair
