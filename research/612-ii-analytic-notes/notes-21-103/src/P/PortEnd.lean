import PortWall
import QuayEnd
namespace E612.Port
open Sea Hill Bank Bridge Lake Beam Reef
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


theorem sampleFunded (k : Int) (g : 2≤k) :
    Below (200*k) (2560*k) (160*k) (1401*k) (122*k) (76*k) 0 (76*k) ∧
    Window (200*k) (122*k) (1401*k) (3877*k+1) (122*k+5) (1401*k-14) 10 15 1 ∧
    funded (200*k) (1401*k) (122*k) (152*k-tag (200*k) (2560*k) (160*k)) := by
  obtain ⟨t,u⟩:=Quay.sample k g
  refine ⟨t,u,Quay.cover ?_⟩
  have h:=ninth (A:=2560*k) (r:=200*k) (B:=160*k) (by omega) (by omega)
  unfold tunnel at h
  unfold Quay.outer Quay.zone Quay.coin Quay.cut;omega

open HalfCore Harbor

def remains (r : Int) : Prop :=
  ∃ A B X Y h N y z R p q w b, 1≤A ∧ 1≤B ∧ sector r A B ∧
    Below r A B X Y h N h ∧ Window r Y X y z R p q w ∧ p+q+w≤26 ∧
    b=2*h-tag r A B ∧ b<2*r ∧
    (14*r-58+2*h-b≤A+B ∨ 27*r-64+2*h-b≤2*A+B) ∧
    ¬Quay.tested r X Y b ∧ ¬funded r X Y b

theorem residual (hr : 80≤r) {a u : Harbor.Seq} {n : Nat}
    (pos : 0<n) (pa : per n a) (pu : per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : Checks r a u) (d : HalfCore.total a 0 n<r*9*n) : remains r := by
  obtain ⟨A,B,X,Y,h,N,y,z,R,p,q,w,i,j,l,t,v,f,m,s⟩:=Quay.residual (by omega) pos pa pu ha hu tr cc d
  obtain ⟨b,e⟩:=walls hr j t v.hL s
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,i,j,l,t,v,f,rfl,b,e,m,s⟩
end E612.Port
