import StairMenu
namespace E612.Stair
open Hill Bank Bridge Lake Lagoon Sea Dune
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

variable {M0 : Menu} {F0 G0 : Bound}
inductive Series (r : Int) (M0 : Menu) (κ : Rat) : Rat → Rat → Bound → Bound → Prop where
| layer {l o : Rat} {F G : Bound} (a : Band r M0 F G l o κ) : Series r M0 κ l o F G
| link {l o j : Rat} {F G H : Bound} (low : l≤j) (high : j≤o) (a : Series r M0 κ j o F G) (b : Series r M0 κ l j G H) :
    Series r M0 κ l o F H

theorem across (ls : Series r M0 κ l o F0 G0) (s : Road r o μ l ψ τ)
    (d : κ≤μ) (h : Within M0 F0 e μ) : Within M0 G0 (e+τ) ψ := by
  induction ls generalizing μ ψ e τ with
  | layer band => exact transport band s (by grind) (by grind) d h
  | @link l o j F G H low high ls rs ih jh =>
    · obtain ⟨ν,i,k,x,y,t⟩:=crossing s high low
      have :=basic x
      have p:=jh y (by grind) (ih x d h)
      have v : e+τ=e+i+k := by grind
      rwa [v]
end E612.Stair
