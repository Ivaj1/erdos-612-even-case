import SpireCore
namespace E612.Spire
open Hill Bank Bridge Lake Port Reef
set_option maxHeartbeats 13500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

def adjust (r x L : Int) := max 0 (min (228*(5*x-60*L-18*r))
    (min (1860*(x-6*L-6*r+18)) (589*(5*x-33*r-5))))

def rate (r x L : Int) := 2945*Basin.pool r x L + 40040*adjust r x L

theorem zone (s : Step r L x y z R p q w) (g : 0<adjust r x L) : 0<Port.over r x L := by
  unfold adjust at g;unfold Port.over;omega

theorem ample (s : Step r L x y z R p q w) (g : adjust r R z<adjust r x L) :
    adjust r x L-adjust r R z≤1140*(q-w+12*(q-p)) ∨
    adjust r x L-adjust r R z≤1860*(q-w+6*(q-p)) ∨
    adjust r x L-adjust r R z≤2945*(q-w) ∧ R≤9*r := by
  have :=s.left;have :=s.right;have :=s.hr;have :=s.hz
  unfold adjust at *
  omega

theorem kept (s : Step r L x y z R 14 13 1) :
    adjust r x L ≤ adjust r R z := by
  have :=s.left;have :=s.right;have :=s.hr;have :=s.first;have :=s.triple;have :=s.hz
  unfold adjust;omega

theorem flat (s : Window r L x y z R p q w) (hr : 80≤r) (g : p+q+w≤27)
    (u : adjust r R z<adjust r x L) :
    2945*(Basin.pool r x L-Basin.pool r R z)+40040*(adjust r x L-adjust r R z)≤0 := by
  have c:=zone s.toStep (by have : 0≤adjust r R z := by unfold adjust;omega
                            omega)
  obtain ⟨m,f,i,h⟩:=neutralOnly s hr g c
  have :=s.hw;have :=s.left;have :=s.right;have :=masks s hr g c
  have k:=ample s.toStep u
  have l : Basin.ceilPrice r x-Basin.ceilPrice r R≤880*(x-R) := by
    have w : 0≤r/5 := by omega
    unfold Basin.ceilPrice;unfold over at c;omega
  unfold Basin.pool Basin.line13;omega
end E612.Spire
