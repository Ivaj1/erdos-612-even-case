import PortBudget
namespace E612.Port
open Sea Hill Bank Bridge Lake Beam Reef
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


theorem clear (hr : 80≤r) (g : 0≤J) (hL : 1≤L)
    (u : pair r (2*x+L+J) (79*(2*x+L)+324*L+67*J))
    (i : Basin.front r (2*x+L)≤13*L) :
    36780*r-137900 ≤
      1000*(2*x+13*L)-250*max 0 (15*L-x-5*r-8)+150*over r x L+1624*J := by
  by_cases a : 0≤15*L-x-5*r-8
  · have c : 0≤over r x L := by unfold over;omega
    unfold pair at u;omega
  rw [Int.max_eq_left (by omega : 15*L-x-5*r-8≤0)]
  have l : 5*(r/5)≤r := by omega
  have b : 2*x-13*r-r/5-2≤over r x L ∨ 4*(x-6*L-6*r+18)≤over r x L := by
    unfold over;omega
  unfold Basin.front at i
  have :=show 2*x+L-12*r+36≤13*L ∨ 2*(2*x+L)-33*r+22≤13*L ∨
      3*(2*x+L)-50*r+10≤13*L by omega
  rcases this with z|z|z <;> rcases b with b|b <;> rcases u with u|u <;> omega

theorem onContact (s : Window r L x y z R p q w) (hr : 80≤r)
    (g : 0≤J) (f : p+q+w≤27) (u : pair r (2*x+L+J) (79*(2*x+L)+324*L+67*J)) :
    40040*(36780*r-137900)≤50*ramp r x L+40040*1624*J := by
  have k : 0≤over r x L := by unfold over;omega
  unfold ramp
  by_cases c : 12*r+1<x+L
  · have :=Basin.shieldWide s f c
    have v : 880*x≤Basin.ceilPrice r x+440*87*r := by unfold Basin.ceilPrice;omega
    unfold Basin.pool Basin.line13;unfold pair at u;omega
  have :=clear hr g s.hL u (Basin.face s.toStep f)
  have :=Basin.floorPool (x:=x) (L:=L) s.hr
  omega
end E612.Port
