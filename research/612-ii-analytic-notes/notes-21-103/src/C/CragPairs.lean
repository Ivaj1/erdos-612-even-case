import CragFront
namespace E612.Crag
open Hill Bank Bridge Lake Port Reef Spire Sea
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

def residue (p q w : Int) := max 0 (p*(9-p)+max 0 ((p-q)*(q-w+p)))
def side (r x L p q w : Int) :=
  2000*((q-p)*x-p*L)≤r*(2000*p*(2*q-27)+residue p q w)
 
theorem faces (hr : 2000≤r) (s : Step r L x y z R p q w) :
    side r x L p q w ∧ side r R z p q w := by
  have v : (q-p)*x-p*L ≤ r*p*(2*q-27)+p*(9-p) := by
    have :=congrArg (fun u => p*u) s.triple
    have :=congrArg (fun u => p*u) s.left;have :=s.first;grind
  have w0 : (q-p)*R-p*z = (q-p)*x-p*L+(p-q)*(q-w+p) := by
    have :=congrArg (fun u => p*u) s.right
    have :=congrArg (fun u => q*u) s.right
    have :=congrArg (fun u => p*u) s.left;grind
  have n : 0≤residue p q w ∧ p*(9-p)≤residue p q w ∧
      p*(9-p)+(p-q)*(q-w+p)≤residue p q w := by unfold residue;omega
  have :=Int.mul_le_mul_of_nonneg_right hr n.1
  unfold side;grind

theorem facets (hr : 2000≤r) (s : Step r L x y z R p q w) :
    (side r x L p q w ∧ side r R z p q w) ∧ (side r L x w q p ∧ side r z R w q p) :=
  ⟨faces hr s, (faces hr (Hill.flip s)).symm⟩


end E612.Crag
