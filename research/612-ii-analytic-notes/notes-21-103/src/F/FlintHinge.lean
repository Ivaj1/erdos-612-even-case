import SpireFinal
namespace E612.Flint
open Hill Bank Bridge Lake Port Reef Spire Sea
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

def phi (r x L : Int) := 2945*(2*x+13*L)+adjust r x L
def pr (r x L k : Int) := 7*phi r x L-2945*k*Basin.paid r x L
def larg (p q w : Int) := 31≤p+q+w

theorem widePay (s : Step r L x y z R p q w) (a : L≤x) (g : larg p q w) (t : 0<2*q-p-w ∨ 35≤p+q+w) :
    pr r x L 12-pr r R z 12 ≤ 20615*(37*(p+q+w-27)-5*(2*q-p-w)) ∧
    phi r x L-phi r R z ≤ 2945*(37*(p+q+w-27)-5*(2*q-p-w)) := by
  have b : Basin.paid r R z-Basin.paid r x L ≤ max 0 (w-p) := by
    have :=s.left;have :=s.right;unfold Basin.paid;omega
  have v : adjust r x L ≤ adjust r R z ∨
      adjust r x L-adjust r R z≤1140*(q-w+12*(q-p)) ∨
      adjust r x L-adjust r R z≤1860*(q-w+6*(q-p)) ∨
      adjust r x L-adjust r R z≤2945*(q-w) ∧ R≤9*r := by
    by_cases h : adjust r x L ≤ adjust r R z
    · exact Or.inl h
    exact Or.inr (ample s (by omega))
  have :=s.left;have :=s.right;have :=s.hp;have :=s.hw;have :=horizontal s a
  unfold larg at g
  obtain ⟨i,h7,h8,h9,h10,h11,h12,h13⟩:=Hill.low s
  have lo : 35≤p+q+w ∨ (10≤q ∧ 0<2*q-p-w) := by omega
  clear t
  clear h7 h8 h9 h10 h11 h12 h13
  unfold pr phi
  rcases lo with lo|lo <;>rcases v with v|v|v|v <;> omega
end E612.Flint
