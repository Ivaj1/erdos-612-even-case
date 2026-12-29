import FlintPath
namespace E612.Flint
open Hill Bank Bridge Lake Port Reef Spire Sea
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


theorem rear (s : Step r L x y z R p q w) (g : band r x L) : 
    7≤q ∧ (q=7 → 99≤p+w) ∧ (q=8 → 38≤p+w) ∧
    (q=9 → 26≤p+w ∧ (28≤p+w ∨ 2≤w ∧ 27≤p+w ∨ 3≤w)) ∧
    (q=10 → 21≤p+w ∧ (23≤p+w ∨ 2≤w ∧ 22≤p+w ∨ 3≤w)) := by
  obtain ⟨a,b,c,d,e,_⟩:=Hill.low s
  refine ⟨a,b,c,?_,?_⟩
  all_goals
    rintro rfl
    have :=s.hw
    refine ⟨by omega,?_⟩
    by_cases v : 3≤w
    · omega
    have :=s.hr;have :=s.triple;have :=s.last;have :=s.left;have :=g.2
    have :=Lake.flat s (by omega)
  · by_cases h : 28≤p+w
    · omega
    rcases (show w=1 ∧ p=25 ∨ w=1 ∧ p=26 ∨ w=2 ∧ p=24 ∨ 2≤w ∧ 27≤p+w by omega) with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|h <;> omega
  by_cases h : 23≤p+w
  · omega
  rcases (show w=1 ∧ p=20 ∨ w=1 ∧ p=21 ∨ w=2 ∧ p=19 ∨ 2≤w ∧ 22≤p+w by omega) with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|h <;> omega

theorem backwards (s : Step r L x y z R p q w) (g : band r x L) (v : 2*q≤p+w) :
    16*(p+w-2*q)≤37*(p+q+w-27) ∧
    phi r x L-phi r R z ≤ 2945*(37*(p+q+w-27)+11*(2*q-p-w)) := by
  have t:=s.left;have e:=s.right;have f:=s.hp;have i:=s.hw
  have u:=rear s g
  have h : adjust r x L ≤ adjust r R z ∨
      adjust r x L-adjust r R z≤1140*(q-w+12*(q-p)) ∨
      adjust r x L-adjust r R z≤1860*(q-w+6*(q-p)) ∨
      adjust r x L-adjust r R z≤2945*(q-w) ∧ R≤9*r := by
    by_cases b : adjust r x L ≤ adjust r R z
    · exact Or.inl b
    exact Or.inr (ample s (by omega))
  unfold phi
  rcases (show q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ 11≤q by omega) with rfl|rfl|rfl|rfl|l <;>
    rcases h with h|h|h|h <;> omega
end E612.Flint
