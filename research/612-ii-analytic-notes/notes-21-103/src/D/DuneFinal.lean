import DuneWing
import SpumeFinal
namespace E612.Dune
open Hill Bank Bridge Lake Lagoon Sea
set_option maxHeartbeats 9600000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

open Reef HalfCore Harbor

theorem remained (hr : 26≤r) (pr : property r) {a u : Harbor.Seq} {n : Nat}
    (pos : 0<n) (pa : per n a) (pu : per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : Checks r a u) (d : HalfCore.total a 0 n<r*9*n) :
    ∃ A B X Y h N y z R p q w b, 1≤A ∧ 1≤B ∧ sector r A B ∧
    Below r A B X Y h N h ∧ Window r Y X y z R p q w ∧ p+q+w≤26 ∧
    b=2*h-tag r A B ∧ ¬test r X Y b ∧ ¬funded r X Y b := by
  apply Classical.byContradiction
  intro neg
  have t : everyPeak r := by
    intro A B i j k X Y h N y z R p q w e v f
    right;right
    by_cases c : test r X Y (2*h-tag r A B)
    · exact covered pr c (by omega) (Bank.size v.toStep f).2.2.1 v.hL
    apply Classical.byContradiction
    intro a0
    exact neg ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,i,j,k,e,v,f,rfl,c,a0⟩
  have :=Sea.assembly hr pos pa pu ha hu tr cc t
  omega

open Shoal Breaker Beam Port

theorem residual (hr : 300≤r) (pr : property r) {a u : Harbor.Seq} {n : Nat}
    (pos : 0<n) (pa : per n a) (pu : per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : Checks r a u) (d : HalfCore.total a 0 n<r*9*n) :
    ∃ A B X Y h N y z R p q w b, 1≤A ∧ 1≤B ∧ sector r A B ∧
    Below r A B X Y h N h ∧ Window r Y X y z R p q w ∧ p+q+w≤26 ∧
    b=2*h-tag r A B ∧ b<2*r ∧ 33*r-1000<100*b ∧ Port.region r X Y b ∧
    12*potential r A B+624*(h+2*N)≤12*potential r X Y+debit r A h ∧
    ¬safe r 25 3 X Y b ∧
    (∀ n a c : Int, limit n a c → 2*(X-Y)≤n*b → ¬safe r a c X Y b) ∧
    ¬Quay.tested r X Y b ∧ ¬test r X Y b ∧ ¬funded r X Y b := by
  obtain ⟨A,B,X,Y,h,N,y,z,R,p,q,w,b,i,j,l,t,v,f,e,lt0,lt1,m,k,o,c,n0,s⟩:=
    Spume.residual5 hr pos pa pu ha hu tr cc d
  subst b
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,i,j,l,t,v,f,rfl,lt0,lt1,m,k,o,c,n0,
    fun j=>s (covered pr j (by omega) (Bank.size v.toStep f).2.2.1 v.hL),s⟩
end E612.Dune
