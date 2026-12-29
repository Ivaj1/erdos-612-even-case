import SillBands
namespace E612.Sill
open Hill Bank Bridge Lake Lagoon Sea Dune
set_option maxHeartbeats 9000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

theorem sliceStep (s : Paid r ξ η α β τ p q w) (a : ι≤ξ-η) (b : α-β≤ι) :
    ∃ μ ν i, Paid r ξ η μ ν i p q w ∧ Paid r μ ν α β (τ-i) p q w ∧ μ-ν=ι := by
  let v:=((q:Rat)-w)+(q-p)
  let i:=(ξ-η-ι)/v
  have q0:=(factRat s.kind).1
  have q1:=(factRat s.kind).2.1
  have v0 : 0<v := by unfold v;grind
  have e : i*v=ξ-η-ι := Rat.div_mul_cancel (by grind)
  have f : 0≤i := by apply Rat.le_of_mul_le_mul_left _ v0;grind
  have d:=s.down;have u:=s.up;have l:=s.side
  have g : i≤τ := by apply Rat.le_of_mul_le_mul_left _ v0;unfold v at *;grind
  let X:=ξ-((q:Rat)-w)*i
  let Y:=η+((q:Rat)-p)*i
  have k : α≤X ∧ X≤ξ ∧ η≤Y ∧ Y≤β := by
    have :=Rat.mul_nonneg (Rat.le_of_lt q0) f
    have :=Rat.mul_nonneg (Rat.le_of_lt q1) f
    have :=Rat.mul_le_mul_of_nonneg_left g (Rat.le_of_lt q0)
    have :=Rat.mul_le_mul_of_nonneg_left g (Rat.le_of_lt q1)
    unfold X Y;grind
  obtain ⟨L,x,y,z,R,m,j,t,x1,y1,x2,y2⟩:=s.range
  have s1 : Paid r ξ η X Y i p q w :=
    ⟨s.kind,f,by unfold X;grind,by unfold Y;grind,by grind,_,_,_,_,_,m,j,t,x1,y1,by grind,by grind⟩
  have s2 : Paid r X Y α β (τ-i) p q w :=
    ⟨s.kind,by grind,by unfold X;grind,by unfold Y;grind,l,_,_,_,_,_,m,j,t,by grind,by grind,x2,y2⟩
  have dx : ι=X-Y := by unfold X Y;unfold v at e;grind
  exact ⟨_,_,_,s1,s2,dx.symm⟩

theorem pair (d : 16≤r) (s : Paid r ξ η α β τ p q w) (t : SafeAt r ξ η ι)
    (u : 2*(ξ-η)≤r) : SafeAt r α β (ι-weight p q w*τ) := by
  by_cases a : 6*(ξ-η)≤r
  · exact first d s t a
  by_cases b : r≤6*(α-β)
  · exact second d s t b u
  have :=Rat.div_mul_cancel (a:=(r:Rat)) (b:=6) (by decide)
  obtain ⟨μ,ν,i,v,w',e⟩:=sliceStep s (ι:=(r:Rat)/6) (by grind) (by grind)
  have f:=first d w' (second d v t (by grind) u) (by grind)
  rwa [show ι-weight p q w*τ=ι-weight p q w*i-weight p q w*(τ-i) by grind]

theorem triple (d : 16≤r) (s : Paid r ξ η α β τ p q w) (t : SafeAt r ξ η ι)
    (u : 10*(ξ-η)≤9*r) : SafeAt r α β (ι-weight p q w*τ) := by
  by_cases a : 2*(ξ-η)≤r
  · exact pair d s t a
  by_cases b : r≤2*(α-β)
  · exact third d s t b u
  have :=Rat.div_mul_cancel (a:=(r:Rat)) (b:=2) (by decide)
  obtain ⟨μ,ν,i,v,w',e⟩:=sliceStep s (ι:=(r:Rat)/2) (by grind) (by grind)
  have f:=pair d w' (third d v t (by grind) u) (by grind)
  rwa [show ι-weight p q w*τ=ι-weight p q w*i-weight p q w*(τ-i) by grind]

theorem transport (d : 16≤r) (s : Paid r ξ η α β τ p q w) (t : SafeAt r ξ η ι) :
    SafeAt r α β (ι-weight p q w*τ) := by
  by_cases a : 10*(ξ-η)≤9*r
  · exact triple d s t a
  by_cases b : 9*(r:Rat)≤10*(α-β)
  · exact fourth d s t b
  have :=Rat.div_mul_cancel (a:=9*(r:Rat)) (b:=10) (by decide)
  obtain ⟨μ,ν,i,v,w',e⟩:=sliceStep s (ι:=9*(r:Rat)/10) (by grind) (by grind)
  have f:=triple d w' (fourth d v t (by grind)) (by grind)
  rwa [show ι-weight p q w*τ=ι-weight p q w*i-weight p q w*(τ-i) by grind]
end E612.Sill
