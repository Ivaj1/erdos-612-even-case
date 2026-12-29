import CrestBand
namespace E612.Crest
open Hill Bank Bridge Lake Lagoon Sea
set_option maxHeartbeats 9600000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

theorem lower (s : Step r L x y z R p q w) (v : p+q+w≤26) (a : L≤x)
    (g : zone r x L) (k : 2*q-p-w<19*(27-p-q-w)) :
    7*x≤30*(r-1) := by
  have h:=(fast s v a g).2 k
  have :=s.hr;have :=s.hp;have :=s.hw;have :=s.left;have :=g.2;have :=limits r x L
  obtain ⟨_,_,_,_,u⟩:=upperClip s v
  rcases (show q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ q=19 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl
  · by_cases j : p≤8
    · have :=u 1 0 8 2 (by omega) (by omega) (by omega) (by omega);omega
    have :=u 1 2 15 2 (by omega) (by omega) (by omega) (by omega);omega
  · by_cases j : p≤7
    · have :=u 1 0 7 5 (by omega) (by omega) (by omega) (by omega);omega
    have :=u 1 2 12 5 (by omega) (by omega) (by omega) (by omega);omega
  · by_cases j : p≤6
    · have :=u 1 0 6 7 (by omega) (by omega) (by omega) (by omega);omega
    have :=u 1 4 15 7 (by omega) (by omega) (by omega) (by omega);omega
  · by_cases j : p≤5
    · have :=u 1 0 5 9 (by omega) (by omega) (by omega) (by omega);omega
    have :=u 4 11 46 9 (by omega) (by omega) (by omega) (by omega);omega
  · by_cases j : p≤5
    · have :=u 1 0 5 11 (by omega) (by omega) (by omega) (by omega);omega
    have :=u 1 2 8 11 (by omega) (by omega) (by omega) (by omega);omega
  · by_cases j : p≤5
    · have :=u 1 0 5 13 (by omega) (by omega) (by omega) (by omega);omega
    omega

theorem higher (s : Step r L x y z R p q w) (v : p+q+w≤26) (a : L≤x)
    (g : zone r x L) (f : 8640*r≤H r x L) (k : 2*q-p-w<19*(27-p-q-w)) :
    7*x≤25*(r-1) := by
  have h:=(fast s v a g).2 k
  have :=s.hr;have :=s.hp;have :=s.hw;have :=s.left;have :=g.2;have :=limits r x L
  obtain ⟨_,_,_,_,u⟩:=upperClip s v
  rcases (show q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ q=19 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl
  · by_cases j : p≤7
    · have :=u 1 0 7 2 (by omega) (by omega) (by omega) (by omega);omega
    have :=u 1 2 16 2 (by omega) (by omega) (by omega) (by omega);omega
  · by_cases j : p≤5
    · have :=u 1 0 5 5 (by omega) (by omega) (by omega) (by omega);omega
    have :=u 1 2 14 5 (by omega) (by omega) (by omega) (by omega);omega
  · by_cases j : p≤5
    · have :=u 1 0 5 7 (by omega) (by omega) (by omega) (by omega);omega
    have :=u 4 11 57 7 (by omega) (by omega) (by omega) (by omega);omega
  · by_cases j : p≤4
    · have :=u 1 0 4 9 (by omega) (by omega) (by omega) (by omega);omega
    have :=u 1 2 11 9 (by omega) (by omega) (by omega) (by omega);omega
  · by_cases j : p≤4
    · have :=u 1 0 4 11 (by omega) (by omega) (by omega) (by omega);omega
    have :=u 1 2 9 11 (by omega) (by omega) (by omega) (by omega);omega
  · by_cases j : p≤4
    · have :=u 1 0 4 13 (by omega) (by omega) (by omega) (by omega);omega
    have :=u 1 2 7 13 (by omega) (by omega) (by omega) (by omega);omega

end E612.Crest
