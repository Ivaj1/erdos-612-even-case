import StairEnd
namespace E612.Stair
open Hill Bank Bridge Lake Lagoon Sea Dune
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

def homogeneous (P : CurveR) := ∀ (r : Rat), 0<r → ∀ y, P r (r*y)=r*P 1 y
theorem beamScale (b c : Int) : homogeneous (beam b c) := by
  intro r _ y;unfold beam;grind
theorem lowScale {P Q : CurveR} (a : homogeneous P) (b : homogeneous Q) :
    homogeneous (Dune.lower P Q) := by
  intro r e y
  unfold Dune.lower
  rw [a r e,b r e,Rat.min_def,Rat.min_def]
  by_cases c : P 1 y≤Q 1 y
  · have :=Rat.mul_le_mul_of_nonneg_left c (Rat.le_of_lt e)
    grind
  have :=Rat.mul_le_mul_of_nonneg_left (show Q 1 y≤P 1 y by grind) (Rat.le_of_lt e)
  grind
theorem allScale : homogeneous h7 := by
  have v0 : homogeneous h0 := beamScale _ _
  have v1 : homogeneous h1 := lowScale v0 (beamScale _ _)
  have v2 : homogeneous h2 := lowScale v1 (beamScale _ _)
  have v3 : homogeneous h3 := lowScale v2 (beamScale _ _)
  have v4 : homogeneous h4 := lowScale v3 (beamScale _ _)
  have v5 : homogeneous h5 := lowScale v4 (beamScale _ _)
  have v6 : homogeneous h6 := lowScale v5 (beamScale _ _)
  have v7 : homogeneous h7 := lowScale v6 (beamScale _ _)
  exact v7

theorem formScale (hr : 0<(r:Rat)) (i j : Rat) :
    Dune.W r (r*i) (r*j)=r*Dune.W 1 i j := by
  unfold Dune.W
  rw [allScale _ hr];grind

theorem sideScale (hr : 0<(r:Rat)) (s : Dune.side r p q w (r*ξ) (r*η)) :
    Dune.side 1 p q w ξ η := by
  unfold Dune.side at *
  apply Rat.le_of_mul_le_mul_left _ hr
  grind

theorem roomScale (hr : 0<(r:Rat)) (s : Dune.room r p q w (r*ξ)) :
    Dune.room 1 p q w ξ := by
  unfold Dune.room at *
  apply Rat.le_of_mul_le_mul_left _ hr
  grind

theorem cellScale (hr : 0<(r:Rat)) (s : Dune.cell r p q w (r*ξ) (r*η)) :
    Dune.cell 1 p q w ξ η := by
  obtain ⟨a,b,c,d,e,f⟩:=s
  exact ⟨Rat.le_of_mul_le_mul_left (by grind) hr,Rat.le_of_mul_le_mul_left b hr,
    sideScale hr c,sideScale hr d,roomScale hr e,roomScale hr f⟩
end E612.Stair
