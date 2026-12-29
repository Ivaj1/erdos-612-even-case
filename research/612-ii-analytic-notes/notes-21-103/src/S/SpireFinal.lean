import SpireSharp
namespace E612.Spire
open Hill Bank Bridge Lake Port Reef
set_option maxHeartbeats 13500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

open Sea Dune Lagoon HalfCore Harbor

def passes (r X Y b : Int) :=
    80080*(1851603*r-51925*309) ≤ 51925*(2*Basin.pool r X Y+40040*37*b)

theorem remained (hr : 80≤r) {a u : Harbor.Seq} {n : Nat}
    (pos : 0<n) (pa : per n a) (pu : per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : Checks r a u) (d : HalfCore.total a 0 n<r*9*n) :
    ∃ A B X Y h N y z R p q w b, 1≤A ∧ 1≤B ∧ sector r A B ∧
    Below r A B X Y h N h ∧ Window r Y X y z R p q w ∧ p+q+w≤26 ∧
    b=2*h-tag r A B ∧ ¬Crest.ready r X Y b ∧ ¬Rung.test r X Y b ∧ ¬Sill.test r X Y b ∧
    passes r X Y b ∧ ¬funded r X Y b := by
  obtain ⟨A,B,X,Y,h,N,y,z,R,p,q,w,b,i,j,l,t,v,f,e,k,z0,z1,s⟩:=
    Sill.remained (by omega) pos pa pu ha hu tr cc d
  subst b
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,i,j,l,t,v,f,rfl,k,z0,z1,Spire.universal l hr j t v f,s⟩
end E612.Spire
