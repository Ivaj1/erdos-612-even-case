import FlintBase
namespace E612.Flint
open Hill Bank Bridge Lake Port Reef Spire Sea
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

theorem quiet (s : Window r L x y z R p q w) (g : p+q+w≤27) (i : 12*r+1<x+L) :
    q=14 := by
  have t:=lowTotal s.toStep g;have :=s.hr;have :=s.left
  by_cases u : q=14
  · exact u
  have hx:=Port.width s g
  have hz:=Port.width (Bank.invert s) (by omega)
  have :=Int.mul_le_mul_of_nonneg_right (show p+w≤12 by omega) (show 0≤r-1 by omega)
  grind

theorem g51 (s : Window r L x y z R p q w) (a : L≤x) (g : 27≤p+q+w)
    (hr : 10000≤r) :
    pr r x L 5-pr r R z 5 ≤ 20615*51*(p+q+w-27) := by
  have v:=g37 s a g hr
  have t:=s.left;have e:=s.right;have f:=s.hp;have i:=s.hw
  unfold pr at *
  by_cases m : 28≤p+q+w
  · have j : p-w≤14*(p+q+w-27) := by
      have :=Hill.low s.toStep;omega
    have :=show Basin.paid r x L-Basin.paid r R z ≤ max 0 (p-w) by unfold Basin.paid;omega
    omega
  by_cases b : Basin.paid r x L≤Basin.paid r R z
  · omega
  have u:=quiet s (by omega) (by unfold Basin.paid at *;omega)
  have n : adjust r x L≤0 := by
    by_cases v0 : 0<adjust r x L
    · have :=neutralOnly s (by omega) (by omega) (zone s.toStep v0);omega
    omega
  have : 0≤adjust r R z := by unfold adjust;omega
  unfold phi at *;omega

theorem extra (s : Window r L x y z R p q w) (a : L≤x) (g : 27≤p+q+w)
    (hr : 10000≤r) :
    pr r x L 12-pr r R z 12 ≤ 20615*(37*(p+q+w-27)-5*(2*q-p-w)+270) ∧
    pr r x L 5-pr r R z 5 ≤ 20615*(51*(p+q+w-27)-7*(2*q-p-w)+378) := by
  have j:=g37 s a g hr;have k:=g51 s a g hr
  by_cases d : 2*q-p-w≤54
  · omega
  have :=s.hp;have :=s.hw
  have :=(widePay s.toStep a (by unfold larg;omega) (Or.inl (by omega))).1
  have : Basin.paid r x L-Basin.paid r R z ≤ max 0 (p-w) := by
    have :=s.left;have :=s.right;unfold Basin.paid;omega
  unfold pr at *;omega
end E612.Flint
