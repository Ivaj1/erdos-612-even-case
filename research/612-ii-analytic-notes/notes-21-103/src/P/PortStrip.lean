import PortPhase
import PortEnd
namespace E612.Port
open Sea Hill Bank Bridge Lake Beam Reef
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


def over (r x L : Int) := max 0 (min (2*x-13*r-r/5-2) (4*(x-6*L-6*r+18)))

theorem width (s : Window r L x y z R p q w) (g : p+q+w≤27) : x≤p*(r-1) := by
  have t:=(Shore.capExact s g).1
  have :=Int.mul_le_mul_of_nonneg_right (show Shore.cl x p≤r-1 by omega) (Int.le_of_lt s.hp)
  have :=(Shore.bounds s.hx s.hp).2.2
  grind

theorem neutralOnly (s : Window r L x y z R p q w) (hr : 80≤r) (g : p+q+w≤27)
    (e : 0<over r x L) : p+q+w=27 ∧ 15≤q ∧ 7≤p ∧ x≤11*(r-1) := by
  have hx:=width s g;have t:=s.left;have a:=s.hw;have i:=s.hL
  have d:=(lowTotal s.toStep g).1
  unfold over at e
  have h : 7≤p := by
    by_cases v : p≤6
    · have :=Int.mul_le_mul_of_nonneg_right v (show 0≤r-1 by omega);omega
    omega
  have q15 : 15≤q := by
    by_cases v : q=14
    · subst q;have :=Basin.edge s.toStep g;omega
    omega
  have :=Int.mul_le_mul_of_nonneg_right (by omega : p≤11) (show 0≤r-1 by omega)
  refine ⟨?_,q15,h,by omega⟩
  by_cases v : p+q+w≤26
  · have :=s.first;have :=s.triple
    have :=(Sea.upperClip s.toStep v).2.2.1
    exfalso
    rcases (show q=15 ∨ q=16 ∨ q=17 ∨ q=18 by omega) with rfl|rfl|rfl|rfl
    all_goals rcases (show p=7 ∨ p=8 ∨ p=9 ∨ p=10 by omega) with rfl|rfl|rfl|rfl <;>
      first | omega | by_cases u : w=1 <;> first | omega | subst w;omega
  omega

theorem masks (s : Window r L x y z R p q w) (hr : 80≤r) (g : p+q+w≤27)
    (e : 0<over r x L) :
    Basin.paid r R z≤Basin.paid r x L ∧ Basin.mask r R z≤Basin.mask r x L := by
  obtain ⟨m,f,i,h⟩:=neutralOnly s hr g e
  have :=s.hw;have :=s.left;have :=s.right
  have k : 15*z≤R+5*r+8 := by unfold over at e;omega
  unfold Basin.paid Basin.mask;omega
end E612.Port
