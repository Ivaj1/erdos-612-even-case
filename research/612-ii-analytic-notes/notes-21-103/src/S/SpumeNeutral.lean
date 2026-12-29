import SpumeTop
namespace E612.Spume
open Shoal
open Breaker
open Sea Hill Bank Bridge Lake Beam Reef Port
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


theorem quiet (s : Step r L x y z R p q w) (a : L≤x) (g : p+q+w=27)
    (hr : 300≤r) (k : 126*r-348≤12*(x+2*L)) : value r x L≤value r R z := by
  have t:=s.left;have h:=s.right;have f:=s.triple;have j:=s.last
  have hw:=s.hw;have q0:=(lowTotal s (by omega)).1
  unfold value plane Breaker.three Breaker.two Breaker.one
  by_cases i : 18≤q+w
  · omega
  rcases (show q=14 ∨ q=15 ∨ q=16 by omega) with rfl|rfl|rfl
  · rcases (show w=1 ∨ w=2 ∨ w=3 by omega) with rfl|rfl|rfl <;> omega
  · rcases (show w=1 ∨ w=2 by omega) with rfl|rfl <;> omega
  rw [show w=1 by omega] at j h g
  omega
end E612.Spume
