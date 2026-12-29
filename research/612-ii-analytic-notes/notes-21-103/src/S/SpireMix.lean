import SpireFlow
namespace E612.Spire
open Hill Bank Bridge Lake Port Reef
set_option maxHeartbeats 1200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

theorem price (s : Window r L x y z R p q w) (a : L≤x) (hr : 80≤r) :
    rate r x L-rate r R z ≤ 2945*40040*37*(p+q+w-27) := by
  unfold rate
  by_cases v : adjust r x L≤adjust r R z
  · have :=Basin.poolStep s.toStep a;omega
  by_cases g : p+q+w≤27
  · have i : 0<adjust r x L := by
      have : 0≤adjust r R z := by unfold adjust;omega
      omega
    have :=neutralOnly s hr g (zone s.toStep i)
    have :=flat s hr g (by omega);omega
  have t:=tilt s.toStep a hr (by omega) (by omega)
  have :=s.left;have :=s.right
  have l : Basin.ceilPrice r x-Basin.ceilPrice r R≤880*(x-R) := by
    have i : 0<adjust r x L := by
      have : 0≤adjust r R z := by unfold adjust;omega
      omega
    have c:=zone s.toStep i
    unfold Basin.ceilPrice;unfold over at c;omega
  unfold Basin.pool Basin.line13;omega

theorem travel (s : Road r Bank.upper A B X Y M N) (hr : 80≤r) :
    rate r A B-rate r X Y ≤ 2945*40040*37*M := by
  induction s with
  | stop => omega
  | move a s _ ih => have :=price s a hr;omega

theorem vanish (s : Window r L x y z R p q w) (hr : 80≤r) (g : p+q+w≤26) :
    adjust r x L=0 := by
  by_cases u : 0<adjust r x L
  · have :=neutralOnly s hr (by omega) (zone s.toStep u);omega
  unfold adjust at *;omega
end E612.Spire
