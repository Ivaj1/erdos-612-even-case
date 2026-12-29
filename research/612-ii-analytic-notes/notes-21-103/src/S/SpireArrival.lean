import SpireContact
import SpireGain
namespace E612.Spire
open Hill Bank Bridge Lake Port Reef
set_option maxHeartbeats 1200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

theorem start (hr : 80≤r) (g : 1≤B) (a : sector r A B) (e : B≤A) :
    1809*r-8099-182*(7-tag r A B) ≤ core r A B := by
  have v:=tagBound (by omega) a
  have t:=Port.distance (by omega : 16≤r) e g (Int.le_refl (tag r A B))
  unfold core high ht;rcases t with t|t|t <;> omega

theorem enter (hr : 80≤r) (t : Below r A B X Y h N h)
    (s : Window r Y X y z R p q w) (g : p+q+w≤26) :
    1147*40040*core r A B ≤ 51925*(Basin.pool r X Y+40040*37*h)+223320*40040*r := by
  obtain ⟨x,L,I,l,⟨a0,j,y',z',R',p',q',w',u,lo⟩⟩:=firstTurn t rfl s g
  have :=first u hr lo
  have :=gain l
  have :=travel (Lake.forget j) hr
  have :=vanish s hr g
  unfold rate at *;omega

theorem universal (a : sector r A B) (hr : 80≤r) (g : 1≤B)
    (t : Below r A B X Y h N h) (s : Window r Y X y z R p q w) (v : p+q+w≤26) :
    80080*(1851603*r-51925*309) ≤ 51925*(2*Basin.pool r X Y+40040*37*(2*h-tag r A B)) := by
  have e : B≤A:=(Bank.ends (Lake.forget t)).1
  have :=start hr g a e
  have :=enter hr t s v
  have :=tagBound (by omega) a
  omega
end E612.Spire
