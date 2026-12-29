import BreakerGain
import BreakerLoss
import BreakerEntry
import BreakerStill
namespace E612.Breaker
open Shoal
open Sea Hill Bank Bridge Lake Beam Reef Port
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


theorem item (s : Step r L x y z R p q w) (a : L≤x) (hr : 300≤r)
    (k : height r x L) (u : 100*x≤1203*r) :
    value r x L≤value r R z+6006*(fare r x*(p+q+w-27)) := by
  by_cases d : 28≤p+q+w
  · exact gain s d hr k u
  by_cases f : p+q+w=27
  · rw [f,Int.sub_self,Int.mul_zero,Int.mul_zero,Int.add_zero]
    exact still s a f hr k
  exact (loss s a (by omega) hr k).1

theorem nextCut (s : Step r L x y z R p q w) (a : L≤x) (hr : 300≤r)
    (t : buffered r x L h) (o : 0≤h) (i : p+q+w-27≤h) :
    buffered r R z (h-(p+q+w-27)) := by
  obtain ⟨u,k⟩:=view o t
  have :=item s a hr k u
  have :=s.right;have :=Lake.horizontal s a
  have :=paid (r:=r) o i (by omega : R≤x+(p+q+w-27))
  unfold buffered at *;omega

theorem overRoad (t : Below r A B X Y M N h) (hr : 300≤r) (g : buffered r A B h) :
    buffered r X Y (h-M) := by
  induction t with
  | stop => simpa
  | @move L x y z R p q w X Y M N h a b s t ih =>
    have :=(Lake.roof t).1
    rw [show h-(p+q+w-27+M)=h-(p+q+w-27)-M by omega]
    exact ih (nextCut s.toStep a hr g b (by omega))

theorem atPeak (hr : 300≤r) (a : sector r A B) (g : 1≤B)
    (t : Below r A B X Y h N h) (s : Window r Y X y z R p q w) (v : p+q+w≤26)
    (e : 100*(2*h-tag r A B)≤19*r-900) :
    buffered r X Y 0 ∧ height r X Y ∧ 2*(X-Y)≤19*(2*h-tag r A B) := by
  obtain ⟨x,L,I,l,j⟩:=landing hr a g t s v e
  have o:=overRoad l hr j
  rw [Int.sub_self] at o
  have k:=(bare _ _ _).mp o
  have d : Y≤X:=(Bank.ends (Lake.forget t)).2.1
  have :=(loss s.toStep d v hr k.2).2.2
  have :=(tall k.2).1
  have :=available (by omega) g a t s v
  exact ⟨o,k.2,by omega⟩
end E612.Breaker
