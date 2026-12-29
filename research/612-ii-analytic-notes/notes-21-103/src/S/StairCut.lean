import StairRoad
namespace E612.Stair
open Hill Bank Bridge Lake Lagoon Sea Dune
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

theorem through (s : Paid r ξ η α β τ p q w) (a : ι≤ξ-η) (b : α-β≤ι) :
    Cross r (ξ-η) (Dune.W r ξ η) (α-β) (Dune.W r α β) (weight p q w*τ) ι := by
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
  rw [dx]
  exact ⟨_,_,_,.move s1,.move s2,by grind⟩

theorem crossing (s : Road r δ μ φ ψ τ) (a : ι≤δ) (b : φ≤ι) :
    Cross r δ μ φ ψ τ ι := by
  induction s with
  | drift i j => exact ⟨_,_,_,.drift a j,.drift b (by grind),by grind⟩
  | move s => exact through s a b
  | @join δ μ ζ ν φ ψ i j s t ih jh =>
    by_cases c : ζ≤ι
    · obtain ⟨_,_,_,x,y,h⟩:=ih a c
      exact ⟨_,_,_,x,.join y t,by grind⟩
    obtain ⟨_,_,_,x,y,h⟩:=jh (by grind) b
    exact ⟨_,_,_,.join s x,y,by grind⟩
end E612.Stair
