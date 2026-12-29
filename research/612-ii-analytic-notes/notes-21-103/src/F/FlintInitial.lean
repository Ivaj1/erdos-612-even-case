import FlintSecond
namespace E612.Flint
open Hill Bank Bridge Lake Port Reef Spire Sea
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

theorem low37 (s : Window r L x y z R p q w) (hr : 10000≤r) (g : p+q+w≤27) :
    1147*20615*Spire.core r x L ≤ 51925*pr r x L 12+223320*20615*r := by
  obtain ⟨a,b⟩:=Spire.scale s g
  have e0 : ht r x L≤14*r := by unfold ht;omega
  have g0 : 0≤adjust r x L := by unfold adjust;omega
  unfold Spire.core pr phi
  by_cases e : r≤L
  · have j : Basin.paid r x L≤r := by unfold Basin.paid;omega
    have :=show high r L=L-r by unfold high;omega
    omega
  have :=show high r L=0 by unfold high;omega
  by_cases u : 12*r+1<x+L
  · have :=Basin.cap s g u;omega
  have :=show Basin.paid r x L=0 by unfold Basin.paid;omega
  have :=Spire.narrow (by omega) s.hL a (Basin.face s.toStep g)
  have :=show 0≤Basin.mask r x L by unfold Basin.mask;omega
  omega

theorem low51 (s : Window r L x y z R p q w) (hr : 10000≤r) (g : p+q+w≤27) :
    51*20615*Spire.core r x L ≤ 1675*pr r x L 5+370*67*20615*r := by
  obtain ⟨a,b⟩:=Spire.scale s g
  have :=s.hL
  have e0 : ht r x L≤14*r ∧ ht r x L≤x+14*L := by unfold ht;omega
  have g0 : 0≤adjust r x L := by unfold adjust;omega
  have g1:=s.hL
  have j : Basin.paid r x L≤r := by unfold Basin.paid;omega
  unfold Spire.core pr phi
  by_cases e : r≤L
  · have :=show high r L=L-r by unfold high;omega
    omega
  have :=show high r L=0 by unfold high;omega
  have i:=Basin.face s.toStep g
  have f : 2*x≤12*L+12*r-36 ∨ 4*x≤11*L+33*r-22 ∨ 6*x≤10*L+50*r-10 := by
    unfold Basin.front at i;omega
  clear i
  by_cases u : 12*r+1<x+L
  · have :=show Basin.paid r x L=x+L-12*r-1 by unfold Basin.paid;omega
    rcases f with f|f|f <;>omega
  have :=show Basin.paid r x L=0 by unfold Basin.paid;omega
  have d : 228*(5*x-60*L-18*r)≤adjust r x L ∨ 1860*(x-6*L-6*r+18)≤adjust r x L ∨
      589*(5*x-33*r-5)≤adjust r x L := by unfold adjust;omega
  rcases f with f|f|f <;> rcases d with d|d|d <;> omega
end E612.Flint
