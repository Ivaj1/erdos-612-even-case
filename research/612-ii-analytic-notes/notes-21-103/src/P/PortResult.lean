import PortActual
namespace E612.Port
open Sea Hill Bank Bridge Lake Beam Reef
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


open HalfCore Harbor

def region (r X Y b : Int) : Prop :=
  40040*(3678*r-28000) ≤ 100*Basin.pool r X Y+40040*2030*b

theorem limitRegion (hr : 80≤r) :
    Window r (3*r-76) (3*r-60) (21*r+133) (3*r-68) (3*r-68) 6 14 6 ∧
    region r (3*r-60) (3*r-76) 0 ∧ ¬funded r (3*r-60) (3*r-76) 0 := by
  have t : Window r (3*r-76) (3*r-60) (21*r+133) (3*r-68) (3*r-68) 6 14 6 := by
    apply Tide.useFit (by omega);unfold sector Shore.fit Shore.cl Shore.H;omega
  refine ⟨t,?_,?_⟩
  · unfold region Basin.pool Basin.line13 Basin.ceilPrice Basin.paid Basin.mask;omega
  intro f
  have x:=f _ _ _ _ _ _ _ _ _ _ _ (.stop (by omega)) t (by omega)
  rw [show 3*r-60-(3*r-76)=16 by omega,Int.sub_self,Int.mul_zero,Int.sub_zero] at x
  exact (by decide +kernel : ¬Sea.bill 16 0 (6+14+6-27)≤((0:Int):Rat)) x

theorem witness (hr : 80≤r) {a u : Harbor.Seq} {n : Nat}
    (pos : 0<n) (pa : per n a) (pu : per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : Checks r a u) (d : HalfCore.total a 0 n<r*9*n) :
    ∃ X Y y z R p q w b, Y≤X ∧ Window r Y X y z R p q w ∧ p+q+w≤26 ∧
       -7≤b ∧ b<2*r ∧ region r X Y b ∧ ¬Quay.tested r X Y b ∧ ¬funded r X Y b := by
  obtain ⟨A,B,X,Y,h,N,y,z,R,p,q,w,b,i,j,l,t,v,f,e,lt0,_,m,s⟩:=residual hr pos pa pu ha hu tr cc d
  subst b
  have :=Reef.tagBound (by omega : 16≤r) l
  have :=(Lake.roof t).1
  exact ⟨_,_,_,_,_,_,_,_,_,(Bank.ends (Lake.forget t)).2.1,v,f,by omega,lt0,universal l hr j t v f,m,s⟩
end E612.Port
