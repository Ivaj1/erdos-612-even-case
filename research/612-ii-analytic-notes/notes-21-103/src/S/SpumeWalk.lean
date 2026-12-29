import SpumeDown
import SpumeTopGain
import SpumeNeutral
import SpumeSmall
import SpumeEntrance
namespace E612.Spume
open Shoal Breaker
open Sea Hill Bank Bridge Lake Beam Reef Port
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


theorem item5 (s : Step r L x y z R p q w) (a : L≤x) (hr : 300≤r)
    (k : strong r x L t) (u : 10*x≤121*r) (d : 126*r-348≤t) :
    raised r x L≤raised r R z+60060*(cost r x*(p+q+w-27)) := by
  by_cases f : 6*r<x ∧ 28≤p+q+w
  · rw [show cost r x=16 by unfold cost; split <;> omega]
    exact outLayer s f.2 hr u
  have id:=passive hr d k u s.hL a (fun h => Basin.face s (by omega))
  have hi:=(large hr d k id).1
  have hh : value r x L≤value r R z+6006*(cost r x*(p+q+w-27)) := by
    by_cases v : 28≤p+q+w
    · rw [show cost r x=5 by unfold cost; split <;> omega]
      exact innerGain s v hr (by omega) hi
    by_cases j : p+q+w=27
    · rw [j,Int.sub_self,Int.mul_zero,Int.mul_zero,Int.add_zero]
      exact quiet s a j hr hi
    exact down s a (by omega) hr hi
  rw [id];unfold raised;omega

theorem over5 (v : Below r A B X Y M N h) (hr : 300≤r) (g : core r A B t h)
    (d : 126*r-348≤t) : core r X Y t (h-M) := by
  induction v with
  | stop => simpa
  | @move L x y z R p q w X Y M N h a b s t0 ih =>
    have i : p+q+w-27≤h := by have :=(Lake.roof t0).1;omega
    rw [show h-(p+q+w-27+M)=h-(p+q+w-27)-M by omega]
    apply ih
    obtain ⟨u,k⟩:=view5 b g
    have :=item5 s.toStep a hr k u d
    have :=s.right;have :=Lake.horizontal s.toStep a
    have :=shift5 (r:=r) b i (by omega : R≤x+(p+q+w-27))
    unfold core at *;omega

theorem delivered (s : Step r L x y z R p q w) (a : L≤x) (hr : 300≤r)
    (g : core r x L t 0) (d : 126*r-348≤t) (v : p+q+w≤26) :
    126*r-348≤12*(x+2*L) ∧ t≤12*(x+2*L) := by
  obtain ⟨u,k⟩:=(zero5 _ _ _ _).mp g
  exact large hr d k (passive hr d k u s.hL a (fun _ => Basin.face s (by omega)))
end E612.Spume
