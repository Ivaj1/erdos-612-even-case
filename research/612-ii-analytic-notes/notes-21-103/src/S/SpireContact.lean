import SpireNarrow
namespace E612.Spire
open Hill Bank Bridge Lake Port Reef
set_option maxHeartbeats 1200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

theorem scale (s : Window r L x y z R p q w) (g : p+q+w≤27) :
    x≤12*r ∧ x+L≤13*r := by
  have t:=Port.width s g;have :=s.hw;have :=s.hr;have :=(lowTotal s.toStep g).1
  have :=Int.mul_le_mul_of_nonneg_right (show p≤12 by omega) (show 0≤r-1 by omega)
  by_cases u : 12*r+1<x+L
  · have c := Basin.broad s g u
    by_cases v : x≤11*(r-1)
    · have h:=Shore.capExact s g
      have :=(Shore.bounds s.hz s.hw).2.2
      have :=Int.mul_le_mul_of_nonneg_right (show Shore.cl z w≤r-1 by omega) (show 0≤w by omega)
      have :=Int.mul_le_mul_of_nonneg_right (show p+w≤13 by omega) (show 0≤r-1 by omega)
      have :=s.left;have :=lowTotal s.toStep g
      constructor
      · omega
      grind
    omega
  omega

theorem first (s : Window r L x y z R p q w) (hr : 80≤r) (g : p+q+w≤27) :
    1147*117917800*core r x L ≤ 51925*rate r x L+223320*117917800*r := by
  obtain ⟨a,b⟩:=scale s g
  have x0 : 880*x≤Basin.ceilPrice r x+440*87*r := by unfold Basin.ceilPrice;omega
  have m0 : Basin.mask r x L≤10*r := by unfold Basin.mask;omega
  have e0 : ht r x L≤14*r := by unfold ht;omega
  have g0 : 0≤adjust r x L := by unfold adjust;omega
  unfold core rate Basin.pool Basin.line13
  by_cases e : r≤L
  · have j : Basin.paid r x L≤r := by unfold Basin.paid;omega
    have :=show high r L=L-r by unfold high;omega
    omega
  have :=show high r L=0 by unfold high;omega
  by_cases u : 12*r+1<x+L
  · have :=Basin.shieldWide s g u;omega
  have :=show Basin.paid r x L=0 by unfold Basin.paid;omega
  have :=narrow hr s.hL a (Basin.face s.toStep g)
  omega
end E612.Spire
