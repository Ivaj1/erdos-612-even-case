import BreakerValue
namespace E612.Breaker
open Shoal
open Sea Hill Bank Bridge Lake Beam Reef Port
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


theorem rigid (s : Step r L x y z R p q w) (a : L≤x) (g : p+q+w≤26)
    (hr : 300≤r) (k : height r x L) : (p=6 ∧ q=15 ∧ w=5) ∨ (p=5 ∧ q=16 ∧ w=5) := by
  have t:=s.left;have hw:=s.hw;have q0:=lowTotal s (by omega)
  have :=(tall k).1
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
  · have :=(capR s g).1
    have :=Int.mul_le_mul_of_nonneg_right (by omega : p+w≤7) (by omega : 0≤r);omega
  rcases (show q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 by omega) with rfl|rfl|rfl|rfl|rfl
  · have :=cap 1 1 12 2 (by decide) (by decide) (by omega) (by omega);omega
  · by_cases d : p≤5
    · have :=cap 1 0 5 4 (by decide) (by decide) (by omega) (by omega);omega
    by_cases c : 7≤p
    · have :=cap 1 2 15 4 (by decide) (by decide) (by omega) (by omega);omega
    omega
  · by_cases d : p≤4
    · have :=cap 1 0 4 6 (by decide) (by decide) (by omega) (by omega);omega
    by_cases c : 6≤p
    · have :=cap 1 2 14 6 (by decide) (by decide) (by omega) (by omega)
      by_cases d0 : 7≤p
      · have :=cap 1 2 13 6 (by decide) (by decide) (by omega) (by omega);omega
      omega
    omega
  · by_cases d : p≤4
    · have :=cap 1 0 4 8 (by decide) (by decide) (by omega) (by omega);omega
    have :=cap 1 2 13 8 (by decide) (by decide) (by omega) (by omega);omega
  by_cases d : p≤4
  · have :=cap 1 0 4 10 (by decide) (by decide) (by omega) (by omega);omega
  have :=cap 1 2 11 10 (by decide) (by decide) (by omega) (by omega);omega

theorem loss (s : Step r L x y z R p q w) (a : L≤x) (g : p+q+w≤26)
    (hr : 300≤r) (k : height r x L) :
    value r x L≤value r R z+6006*(fare r x*(p+q+w-27)) ∧
    19*(27-p-q-w)≤2*q-p-w ∧ 2*x≤9*r := by
  have t:=s.left;have h:=s.right;have f:=s.triple;have j:=s.first
  have :=(tall k).1
  obtain ⟨_,_,_,_,cap⟩:=upperClip s g
  unfold value plane three two one fare
  rcases rigid s a g hr k with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · have :=cap 1 0 6 4 (by decide) (by decide) (by omega) (by omega)
    split <;> omega
  have :=cap 1 0 5 6 (by decide) (by decide) (by omega) (by omega)
  split <;> omega
end E612.Breaker
