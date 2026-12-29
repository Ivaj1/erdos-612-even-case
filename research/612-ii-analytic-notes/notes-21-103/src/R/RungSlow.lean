import RungMiddle
namespace E612.Rung
open Hill Bank Bridge Lake Lagoon Sea
set_option maxHeartbeats 9000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

theorem change (s : Step r L x y z R p q w) (a : L≤x) (v : p+q+w≤26)
    (t : high r x L b) (e : 2*q-p-w<19*(27-p-q-w)) :
    middle r x L b ∨
    4*((x-L)+19*(27-p-q-w)-(2*q-p-w))+3*r≤38*b := by
  by_cases f : 60*(x-L)+r≤330*b
  · exact Or.inl ⟨t.1,f⟩
  right
  have d:=(Crest.fast s v a t.1.1).2 e
  have k:=t.1.2;have l:=t.2
  have :=s.hr;have :=s.hp;have :=s.hw;have :=s.left
  have dist : 119*r≤120*(x-L) := by omega
  obtain ⟨_,_,_,_,u⟩:=upperClip s v
  rcases (show q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ q=19 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl
  · by_cases c : p≤6
    · have h:=u 1 0 6 2 (by omega) (by omega) (by omega) (by omega)
      omega
    have :=u 30 65 535 2 (by omega) (by omega) (by omega) (by omega);omega
  · by_cases c : p≤5
    · have h:=u 1 0 5 5 (by omega) (by omega) (by omega) (by omega)
      omega
    have :=u 30 65 440 5 (by omega) (by omega) (by omega) (by omega);omega
  · by_cases c : p≤5
    · have h:=u 1 0 5 7 (by omega) (by omega) (by omega) (by omega)
      by_cases g : p=5
      · subst p
        have :=s.triple;have :=s.first;omega
      have :=u 1 0 4 7 (by omega) (by omega) (by omega) (by omega);omega
    have :=u 30 65 375 7 (by omega) (by omega) (by omega) (by omega);omega
  · by_cases c : p≤4
    · have h:=u 1 0 4 9 (by omega) (by omega) (by omega) (by omega)
      omega
    have :=u 30 65 345 9 (by omega) (by omega) (by omega) (by omega);omega
  · by_cases c : p≤4
    · have h:=u 1 0 4 11 (by omega) (by omega) (by omega) (by omega)
      omega
    have :=u 30 65 280 11 (by omega) (by omega) (by omega) (by omega);omega
  · by_cases c : p≤4
    · have h:=u 1 0 4 13 (by omega) (by omega) (by omega) (by omega)
      omega
    have :=u 30 65 215 13 (by omega) (by omega) (by omega) (by omega);omega
end E612.Rung
