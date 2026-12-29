import SpumeKind
namespace E612.Spume
open Shoal Breaker
open Sea Hill Bank Bridge Lake Beam Reef Port
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


theorem limits5 (s : Step r L x y z R p q w) (a : L≤x) (g : p+q+w≤26)
    (hr : 300≤r) (k : 126*r-348≤12*(x+2*L)) :
    6*x≤35*r ∧ 19*(27-p-q-w)≤2*q-p-w ∧ 5*(27-p-q-w)≤2*(q-p)-(q-w) := by
  obtain ⟨j,f⟩:=forms s a g hr k
  obtain ⟨_,_,_,_,cap⟩:=upperClip s g
  rcases f with ⟨rfl,v,i⟩|⟨rfl,v,i⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have :=cap 1 0 7 4 (by decide) (by decide) (by omega) (by omega);omega
  · have :=cap 1 0 7 6 (by decide) (by decide) (by omega) (by omega);omega
  · have :=cap 1 0 5 8 (by decide) (by decide) (by omega) (by omega);omega
  have :=cap 1 0 4 10 (by decide) (by decide) (by omega) (by omega);omega

theorem down (s : Step r L x y z R p q w) (a : L≤x) (g : p+q+w≤26)
    (hr : 300≤r) (k : 126*r-348≤12*(x+2*L)) :
    value r x L≤value r R z+6006*(cost r x*(p+q+w-27)) := by
  have t:=s.left;have h:=s.right;have f:=lowTotal s (by omega)
  have :=limits5 s a g hr k
  have b : cost r x=5 := by unfold cost;split <;> omega
  rw [b]
  have z0 : value r R z=plane R z := by
    unfold value plane Breaker.three Breaker.two Breaker.one;omega
  rw [z0]
  have u : value r x L≤plane x L := by unfold value;omega
  unfold plane at *;omega


end E612.Spume
