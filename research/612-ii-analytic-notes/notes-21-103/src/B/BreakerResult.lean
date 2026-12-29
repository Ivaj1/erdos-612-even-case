import BreakerPaid
namespace E612.Breaker
open Shoal
open Sea Hill Bank Bridge Lake Beam Reef Port
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


open HalfCore Harbor

def pending (r : Int) : Prop :=
  ∃ A B X Y h N y z R p q w b, 1≤A ∧ 1≤B ∧ sector r A B ∧
    Below r A B X Y h N h ∧ Window r Y X y z R p q w ∧ p+q+w≤26 ∧
    b=2*h-tag r A B ∧ b<2*r ∧ 1≤b ∧ r-85≤7*b ∧
    (300≤r → 19*r-900<100*b) ∧
    (14*r-58+2*h-b≤A+B ∨ 27*r-64+2*h-b≤2*A+B) ∧ region r X Y b ∧
    12*potential r A B+624*(h+2*N)≤12*potential r X Y+debit r A h ∧
    ¬safe r 25 3 X Y b ∧
    (∀ n a c : Int, limit n a c → 2*(X-Y)≤n*b → ¬safe r a c X Y b) ∧
    ¬Quay.tested r X Y b ∧ ¬funded r X Y b

theorem remaining (hr : 80≤r) {a u : Harbor.Seq} {n : Nat}
    (pos : 0<n) (pa : per n a) (pu : per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : Checks r a u) (d : HalfCore.total a 0 n<r*9*n) : pending r := by
  obtain ⟨A,B,X,Y,h,N,y,z,R,p,q,w,b,i,j,l,t,v,f,e,lt0,wt,m,s⟩:=Port.residual hr pos pa pu ha hu tr cc d
  subst b
  obtain ⟨a0,b0⟩:=available hr j l t v f
  refine ⟨A,B,X,Y,h,N,y,z,R,p,q,w,_,i,j,l,t,v,f,rfl,lt0,a0,b0,?_,wt,
    Port.universal l hr j t v f,arrival t,?_,?_,m,s⟩
  · intro h0
    by_cases g : 100*(2*h-tag r A B)≤19*r-900
    · exact False.elim (s (lowBudget h0 l j t v f g))
    omega
  · intro g;exact s (unlimited g (by omega))
  intro e i j g v t
  exact s (anglePay g t v)
end E612.Breaker
