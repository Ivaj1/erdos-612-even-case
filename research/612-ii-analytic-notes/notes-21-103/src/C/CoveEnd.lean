import CoveExample
namespace E612.Cove
open Sea Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


open Reef HalfCore Harbor
def escape (r : Int) : Prop :=
    ∃ A B X Y h N y z R p q w, 1≤A ∧ 1≤B ∧ sector r A B ∧
    Below r A B X Y h N h ∧ Window r Y X y z R p q w ∧ p+q+w≤26 ∧
    ¬target r X Y (2*h-tag r A B) ∧ ¬funded r X Y (2*h-tag r A B)

theorem coverAll (h : ¬escape r) : everyPeak r := by
  intro A B i j k X Y a N y z R p q w t u v
  apply Or.inr;apply Or.inr
  by_cases b : target r X Y (2*a-tag r A B)
  · exact cover b
  by_cases g : funded r X Y (2*a-tag r A B)
  · exact g
  exact False.elim (h ⟨_,_,_,_,_,_,_,_,_,_,_,_,i,j,k,t,u,v,b,g⟩)

variable {n : Nat} {a u : Harbor.Seq}

theorem residual (hr : 26≤r) (pos : 0<n) (pa : per n a) (pu : per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : Checks r a u) (d : HalfCore.total a 0 n<r*9*n) : escape r := by
  by_cases f : escape r
  · exact f
  have :=assembly hr pos pa pu ha hu tr cc (coverAll f)
  omega
end E612.Cove
