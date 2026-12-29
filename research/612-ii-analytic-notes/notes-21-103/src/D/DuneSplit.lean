import DuneMove
namespace E612.Dune
open Hill Bank Bridge Lake Lagoon Sea
set_option maxHeartbeats 9600000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

def splitAt (r : Int) (ξ η α β κ δ : Rat) := ∃ μ ν, Walk r ξ η μ ν δ ∧ Walk r μ ν α β (κ-δ)

theorem oneSplit (s : Paid r ξ η α β τ p q w) (a : 0≤δ) (b : δ≤weight p q w*τ) :
    splitAt r ξ η α β (weight p q w*τ) δ := by
  let i:=δ/weight p q w
  have q0:=(factRat s.kind).1
  have q1:=(factRat s.kind).2.1
  have v0 : 0<weight p q w := (factRat s.kind).2.2.1
  have e : i*weight p q w=δ := Rat.div_mul_cancel (by grind)
  have f : 0≤i := by apply Rat.le_of_mul_le_mul_left _ v0;grind
  have g : i≤τ := by apply Rat.le_of_mul_le_mul_left _ v0;grind
  have d:=s.down;have u:=s.up;have l:=s.side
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
  exact ⟨_,_,castWalk (.move s1) (by grind),castWalk (.move s2) (by grind)⟩

theorem atTime (s : Walk r ξ η α β κ) (a : 0≤δ) (b : δ≤κ) :
    splitAt r ξ η α β κ δ := by
  induction s generalizing δ with
  | @drift x y u v i j t f =>
    exact ⟨_,_,castWalk (.drift i j t f) (by grind),castWalk (hold r t) (by grind)⟩
  | move u => exact oneSplit u a b
  | @join x y u v X Y i j l m ih jh =>
    by_cases c : δ≤i
    · obtain ⟨_,_,s,t⟩:=ih a c
      exact ⟨_,_,s,castWalk (.join t m) (by grind)⟩
    obtain ⟨_,_,s,t⟩:=jh (δ:=δ-i) (by grind) (by grind)
    exact ⟨_,_,castWalk (.join l s) (by grind),castWalk t (by grind)⟩

theorem halves (s : Walk r ξ η α β κ) (a : 0≤δ) (b : δ≤κ) :
    ∃ μ ν, Walk r ξ η μ ν (κ-δ) ∧ Walk r μ ν α β δ := by
  obtain ⟨_,_,i,j⟩:=atTime s (δ:=κ-δ) (by grind) (by grind)
  exact ⟨_,_,i,castWalk j (by grind)⟩
end E612.Dune
