import PortResult
namespace E612.Shoal
open Sea Hill Bank Bridge Lake Beam Reef Port
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


theorem falling (s : Gains r A B x L M) :
    A+B≤x+L+14*M := by
  induction s with
  | stop => omega
  | @move L x y z R p q w U V M a i s t ih =>
    have :=s.hw;have :=s.left;have :=s.right
    obtain ⟨b,h7,h8,h9,h10,h11,h12,h13⟩:=Hill.low s.toStep
    rcases (show q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 ∨ q=12 ∨ 13≤q by omega) with v|v|v|v|v|v|v <;> omega

theorem firstCost (t : Below r A B X Y h N h)
    (s : Window r Y X y z R p q w) (g : p+q+w≤26) :
    A+B≤13*r-15+14*h ∧ 2*A+B≤25*r-27+25*h := by
  obtain ⟨x,L,I,l,⟨a,j,y',z',R',p',q',w',u,low⟩,c,m,n,o⟩:=Port.before t s g
  have :=falling l;have :=(Shore.capExact u low).2;have :=Port.width u low
  have :=u.left;have :=u.hr;have :=u.hw;have :=lowTotal u.toStep low
  have :=Int.mul_le_mul_of_nonneg_right (by omega : p'≤12) (by omega : 0≤r-1)
  omega

theorem available (hr : 80≤r) (g : 1≤B) (a : sector r A B)
    (t : Below r A B X Y h N h)
    (s : Window r Y X y z R p q w) (v : p+q+w≤26) :
    1≤2*h-tag r A B ∧ r-85≤7*(2*h-tag r A B) := by
  have :=firstCost t s v
  have :=Reef.tagBound (by omega : 16≤r) a
  have e : B≤A:=(Bank.ends (Lake.forget t)).1
  have :=Port.distance (by omega : 16≤r) e g (Int.le_refl (tag r A B))
  have :=(Lake.roof t).1
  omega
end E612.Shoal
