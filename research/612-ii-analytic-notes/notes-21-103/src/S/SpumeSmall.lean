import SpumeTop
namespace E612.Spume
open Shoal Breaker
open Sea Hill Bank Bridge Lake Beam Reef Port
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


theorem innerLayer (s : Step r L x y z R p q w) (g : 28≤p+q+w)
    (hr : 300≤r) (k : x≤6*r) (u : 126*r-348≤12*(x+2*L)) :
    Breaker.four p q w (5*(p+q+w-27)) := by
  have t:=s.left;have a:=s.last;have f:=s.triple;have h:=s.hw;have hp:=s.hp
  have d:=Hill.low s
  unfold Breaker.four
  by_cases v : 14≤q
  · by_cases s0 : (q=14 ∨ q=15) ∧ w≤2 ∧ p≤14
    · rcases s0 with ⟨i,j,l⟩
      rcases i with rfl|rfl <;> rcases (show w=1 ∨ w=2 by omega) with rfl|rfl <;> omega
    rcases (show q=14 ∨ q=15 ∨ 16≤q by omega) with e|e|e <;> omega
  by_cases e : q<w
  · rcases (show q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 ∨ q=12 ∨ q=13 by omega)
      with et|et|et|et|et|et|et <;> omega
  by_cases b : q≤9
  · exact False.elim (Quay.die s (by omega) b (by omega))
  have t0:=Lake.line s (by omega) (by omega) (by omega) (by decide : (1:Int)≤1) (by omega : 1*x≤6*r)
  rcases (show q=10 ∨ q=11 ∨ q=12 ∨ q=13 by omega) with rfl|rfl|rfl|rfl
  · omega
  · omega
  · by_cases k : w≤3 ∧ p≤40
    · rcases (show w=1 ∨ w=2 ∨ w=3 by omega) with rfl|rfl|rfl <;> omega
    omega
  by_cases k : w≤2 ∧ p≤26
  · rcases (show w=1 ∨ w=2 by omega) with rfl|rfl <;> omega
  by_cases l : w=3 <;> omega

theorem innerGain (s : Step r L x y z R p q w) (g : 28≤p+q+w)
    (hr : 300≤r) (k : x≤6*r) (u : 126*r-348≤12*(x+2*L)) :
    value r x L≤value r R z+6006*(5*(p+q+w-27)) := by
  have :=s.left;have :=s.right;have c:=innerLayer s g hr k u
  unfold Breaker.four at c
  unfold value plane Breaker.three Breaker.two Breaker.one;omega
end E612.Spume
