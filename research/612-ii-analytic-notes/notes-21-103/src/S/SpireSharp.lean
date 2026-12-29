import SpireSample
namespace E612.Spire
open Hill Bank Bridge Lake Port Reef
set_option maxHeartbeats 13500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

open Sea Dune Lagoon
theorem equality (k : Int) (g : 1≤k) :
    let r:=103850*k
    let x:=737335*k-18
    let L:=62310*k+5
    let b:=2*(38338*k)-Reef.tag r (1366976*k-18) (69998*k+5)
    b=76676*k-7 ∧ 2*Crest.H r x L=576*(24*r+29) ∧
    51925*(2*Basin.pool r x L+40040*37*b)=40040*(2*1851603*r-51925*201) ∧
    ¬ Wisp.ready r x L b ∧ ¬ Stair.zone r x L b := by
  have t : Reef.tag (103850*k) (1366976*k-18) (69998*k+5)=7 := by
    apply Rung.price (by omega) (by unfold Bridge.sector;omega) (by omega) (by omega)
  dsimp only
  have w : 2*Crest.H (103850*k) (737335*k-18) (62310*k+5)=576*(24*(103850*k)+29) := by
    unfold Crest.H g7 g6 g5 g4 g3 g2 g1 g0 clip curve0 curve1 curve2 curve3 curve4 curve5 curve6 curve7 Lagoon.line;omega
  refine ⟨by omega,w,?_,by unfold Wisp.ready;omega,?_⟩
  · unfold Basin.pool Basin.line13 Basin.ceilPrice Basin.mask Basin.paid;omega
  unfold Stair.zone;unfold Crest.H at w;omega
end E612.Spire
