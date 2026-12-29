import FlintHinge
namespace E612.Flint
open Hill Bank Bridge Lake Port Reef Spire Sea
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

theorem priceSmall (s : Window r L x y z R p q w) (a : L≤x) (g : 27≤p+q+w)
    (hr : 10000≤r) (k : p+q+w≤34) :
    pr r x L 12-pr r R z 12 ≤ 20615*37*(p+q+w-27) := by
  have t:=s.left;have e:=s.right;have f:=s.hp;have i:=s.hw
  by_cases v : adjust r x L≤adjust r R z
  · have u : Basin.paid r R z-Basin.paid r x L ≤ max 0 (w-p) := by unfold Basin.paid;omega
    unfold pr phi
    by_cases b : 2*(q-w)≤13*(q-p)+37*(p+q+w-27)
    · have :=horizontal s.toStep a;have :=(Hill.low s.toStep).1;omega
    have :=Basin.flag13 s.toStep g (by omega);omega
  have d : 0<adjust r x L := by
    have : 0≤adjust r R z := by unfold adjust;omega
    omega
  have m : Basin.mask r x L=0 ∧ 11*r≤2*R ∧ 11*r≤2*x := by
    have j:=s.start.1
    unfold adjust at d;unfold Basin.mask;omega
  have c : 0≤Basin.mask r R z := by unfold Basin.mask;omega
  have h:=Spire.price s a (by omega)
  unfold Spire.rate Basin.pool Basin.line13 Basin.ceilPrice at h
  unfold pr phi;omega

theorem g37 (s : Window r L x y z R p q w) (a : L≤x) (g : 27≤p+q+w)
    (hr : 10000≤r) :
    pr r x L 12-pr r R z 12 ≤ 20615*37*(p+q+w-27) := by
  by_cases u : p+q+w≤34
  · exact priceSmall s a g hr u
  by_cases e : 0<2*q-p-w
  · have :=(widePay s.toStep a (by unfold larg;omega) (Or.inl e)).1;omega
  have t:=s.left;have j:=s.right;have :=s.hp;have :=s.hw;have q0:=(Hill.low s.toStep).1
  have b : Basin.paid r R z-Basin.paid r x L ≤ max 0 (w-p) := by unfold Basin.paid;omega
  unfold pr phi
  by_cases d : adjust r x L≤adjust r R z
  · omega
  rcases ample s.toStep (by omega) with z|z|z <;> omega
end E612.Flint
