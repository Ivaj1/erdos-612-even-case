import SpumeTop
namespace E612.Spume
open Shoal Breaker
open Sea Hill Bank Bridge Lake Beam Reef Port
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


def shapes (p q w : Int) :=
  p+q+w=26 ∧ ((q=15 ∧ 6≤p ∧ p≤7) ∨ (q=16 ∧ 5≤p ∧ p≤7) ∨ (q=17 ∧ p=5) ∨ (q=18 ∧ p=4))
theorem forms (s : Step r L x y z R p q w) (a : L≤x) (g : p+q+w≤26)
    (hr : 300≤r) (k : 126*r-348≤12*(x+2*L)) : shapes p q w := by
  have t:=s.left;have hw:=s.hw;have q0:=lowTotal s (by omega)
  obtain ⟨_,_,_,_,cap⟩:=upperClip s g
  have j : p+q+w=26 := by
    by_cases v : p+q+w≤25
    · have l:=cap2 q0.1 (by omega : 2≤27-p-q-w)
      unfold big Shoal.small at l
      have m:=widthAux s g (by decide : (1:Int)≤7) (by decide : (45:Int)≤9*7)
        (by grind : 7*((p+w)*(2*q-27))≤45*(q-p-w))
      omega
    omega
  by_cases f : 19≤q
  · by_cases d : q=19
    · subst q;have :=cap 1 1 7 12 (by decide) (by decide) (by omega) (by omega);omega
    have :=(capR s g).1
    have :=Int.mul_le_mul_of_nonneg_right (by omega : p+w≤6) (by omega : 0≤r);omega
  unfold shapes
  rcases (show q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 by omega) with rfl|rfl|rfl|rfl|rfl
  · have :=cap 1 1 12 2 (by decide) (by decide) (by omega) (by omega);omega
  · by_cases d : p≤4
    · have :=cap 1 0 4 4 (by decide) (by decide) (by omega) (by omega);omega
    by_cases c : 8≤p
    · by_cases e : p≥9
      · have :=cap 1 2 13 4 (by decide) (by decide) (by omega) (by omega);omega
      have :=cap 1 2 14 4 (by decide) (by decide) (by omega) (by omega);omega
    by_cases v : p=5
    · subst p;have :=s.first;have :=s.triple;omega
    omega
  · by_cases d : p≤4
    · have :=cap 1 0 4 6 (by decide) (by decide) (by omega) (by omega);omega
    by_cases c : 8≤p
    · have :=cap 1 2 12 6 (by decide) (by decide) (by omega) (by omega);omega
    omega
  · by_cases d : p≤4
    · by_cases e : p=4
      · subst p;have :=s.first;have :=s.triple;omega
      have :=cap 1 0 3 8 (by decide) (by decide) (by omega) (by omega);omega
    by_cases c : 6≤p
    · by_cases e : p≥7
      · have :=cap 1 2 11 8 (by decide) (by decide) (by omega) (by omega);omega
      have :=cap 1 2 12 8 (by decide) (by decide) (by omega) (by omega);omega
    omega
  by_cases d : p≤4
  · by_cases f : p≤3
    · have :=cap 1 0 3 10 (by decide) (by decide) (by omega) (by omega);omega
    have :=cap 1 2 12 10 (by decide) (by decide) (by omega) (by omega);omega
  have :=cap 1 2 11 10 (by decide) (by decide) (by omega) (by omega);omega
end E612.Spume
