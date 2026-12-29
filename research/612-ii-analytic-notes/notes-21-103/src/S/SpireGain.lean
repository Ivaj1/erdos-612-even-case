import SpireRise
namespace E612.Spire
open Hill Bank Bridge Lake Port Reef
set_option maxHeartbeats 1200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

theorem priceStep (s : Step r L x y z R p q w) (u : 28≤p+q+w) :
    core r x L≤core r R z+1675*(p+q+w-27) := by
  have t:=tollPaid s u
  have t0:=(paidStep s u).1
  unfold slackT at t0
  have hw:=s.hw;have right:=s.right;have left:=s.left;have hr:=s.hr;have hR:=s.hR
  by_cases e : L≤r
  · unfold core high;unfold slackT at t;omega
  have b0 : ht r x L≤14*r := by unfold ht;omega
  by_cases e' : 336*(L-z)≤67*slackT x L R z (p+q+w-27)
  · have c : min (14*r) (14*z) ≤ ht r R z := by unfold ht;omega
    clear t;unfold core high;unfold slackT at e';omega
  clear t;unfold slackT at e'
  have g:=late s u (by omega) (by omega)
  have b1 : 14*r≤ht r R z := by unfold ht;omega
  unfold core high;omega

theorem gain (s : Gains r A B x L M) :
    core r A B≤core r x L+1675*M := by
  induction s with
  | stop => omega
  | move a i s t ih => have :=priceStep s.toStep i;omega
end E612.Spire
