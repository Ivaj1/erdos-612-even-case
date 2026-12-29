import BreakerValue
namespace E612.Breaker
open Shoal
open Sea Hill Bank Bridge Lake Beam Reef Port
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


theorem certify (hr : 300≤r) (g : 0≤h) (i : h≤k)
    (j : 100*(2*k-u)≤19*r-900) (f : u≤7)
    (h1 : x+L≤13*r-15) (h2 : 2*x+L≤25*r-27) (h3 : x≤12*(r-1))
    (h4 : 14*r-58+u≤x+L+14*h ∨ 27*r-64+u≤2*x+L+25*h)
    (l : Basin.front r (2*x+L)≤13*L) :
    buffered r x L (k-h) := by
  have t : amount r x (k-h)≤204*(k-h) := by unfold amount fee;omega
  have a : 100*(x+(k-h))≤1203*r := by omega
  have y : 2*x≤12*L+12*r-36 := by
    unfold Basin.front at l
    rcases h4 with m|m <;> omega
  have z : target r+6006*17*(k-h)≤value r x L := by
    unfold value target plane three two one
    rcases h4 with m|m <;> omega
  exact ⟨a,by omega⟩

theorem landing (hr : 300≤r) (a : sector r A B) (g : 1≤B)
    (t : Below r A B X Y h N h) (s : Window r Y X y z R p q w) (v : p+q+w≤26)
    (e : 100*(2*h-tag r A B)≤19*r-900) :
    ∃ x L I, Below r x L X Y I N I ∧ buffered r x L I := by
  obtain ⟨x,L,I,l,⟨a0,j,y',z',R',p',q',w',u,low⟩,c,m,n,o⟩:=before t s v
  have :=falling l;have :=(Shore.capExact u low).2;have :=Port.width u low
  have :=u.left;have :=u.hr;have :=u.hw;have :=lowTotal u.toStep low
  have :=Int.mul_le_mul_of_nonneg_right (by omega : p'≤12) (by omega : 0≤r-1)
  have :=(Bank.ends (Lake.forget t)).1
  have d : B≤A:=(Bank.ends (Lake.forget t)).1
  have :=Port.distance (by omega : 16≤r) d g (Int.le_refl (tag r A B))
  refine ⟨x,L,h-I,j,certify hr c m e (Reef.tagBound (by omega : 16≤r) a)
    (by omega) (by omega) (by omega) (by omega) (Basin.face u.toStep low)⟩
end E612.Breaker
