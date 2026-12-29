import SpireMix
namespace E612.Spire
open Hill Bank Bridge Lake Port Reef
set_option maxHeartbeats 1200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

theorem narrow (hr : 80≤r) (g : 1≤L) (a : x≤12*r)
    (i : Basin.front r (2*x+L)≤13*L) :
    3788448*x+2092128*(ht r x L-14*r)+986575*Basin.mask r x L ≤
    45461376*L+16972320*r+1340*adjust r x L := by
  have eh : ht r x L≤14*r ∧ ht r x L≤x+14*L := by unfold ht;omega
  have b : 0≤adjust r x L := by unfold adjust;omega
  by_cases u : 0<Basin.mask r x L
  · have c : Basin.mask r x L≤15*L-x-5*r-8 := by unfold Basin.mask at *;omega
    omega
  have d : 228*(5*x-60*L-18*r)≤adjust r x L ∨ 1860*(x-6*L-6*r+18)≤adjust r x L ∨
      589*(5*x-33*r-5)≤adjust r x L := by unfold adjust;omega
  have f : 2*x≤12*L+12*r-36 ∨ 4*x≤11*L+33*r-22 ∨ 6*x≤10*L+50*r-10 := by
    unfold Basin.front at i;omega
  clear i
  rcases f with f|f|f <;> rcases d with d|d|d <;> omega
end E612.Spire
