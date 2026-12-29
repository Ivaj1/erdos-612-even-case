import SeaComplete
namespace E612.Sea
open Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ : Rat}

theorem idle (h : η≤ξ) (ρ : Rat) : Flow ρ ξ η ξ η 0 := by
  exact .free (by grind) (by grind) h

theorem upward (h : η≤ξ) (ρ : Rat) : Flow ρ ξ η ξ ξ 0 :=
  .free (by grind) (by grind) (by grind)

theorem stopAt (s : Flow ρ ξ η α β κ) : Flow ρ ξ η α α κ := by
  exact flowCast (.join s (upward (envelope s).2.2.1 ρ)) (by grind)

def crosses (ρ ξ η α β κ δ : Rat) : Prop :=
  ∃ h i j : Rat, Flow ρ ξ η δ h i ∧ Flow ρ δ h α β j ∧ i+j=κ

theorem cutArc (s : Arc ρ ξ η α β τ p q w) (a : α≤δ) (b : δ≤ξ) :
    crosses ρ ξ η α β ((27-(p:Rat)-q-w)*τ) δ := by
  have t:=motion s
  have d:=s.down;have u:=s.up
  let i:=(ξ-δ)/((q:Rat)-w)
  let h:=η+((q:Rat)-p)*i
  have q0:=(factRat s.shape).1
  have q1:=(factRat s.shape).2.1
  have e : i*((q:Rat)-w)=ξ-δ := Rat.div_mul_cancel (by grind)
  have f : 0≤i := by apply Rat.le_of_mul_le_mul_left _ q0;grind
  have g : i≤τ := by apply Rat.le_of_mul_le_mul_left _ q0;grind
  have l : η≤h := by have :=Rat.mul_nonneg (Rat.le_of_lt q1) f;unfold h;grind
  have m : h≤β := by
    have :=Rat.mul_le_mul_of_nonneg_left g (Rat.le_of_lt q1)
    unfold h;grind
  have s1 : Arc ρ ξ η δ h i p q w := by
    exact ⟨s.shape,f,s.start,smaller (reverseKind s.shape) s.finish m a,
      by grind, by unfold h;grind, by grind⟩
  have s2 : Arc ρ δ h α β (τ-i) p q w :=
    ⟨s.shape,by grind,smaller s.shape s.start b l,s.finish,by grind,by unfold h;grind,s.side⟩
  exact ⟨_,_,_,.take s1,.take s2,by grind⟩

theorem split (s : Flow ρ ξ η α β κ) (a : α≤δ) (b : δ≤ξ) :
    crosses ρ ξ η α β κ δ := by
  induction s with
  | @free x y u v i j t =>
    let h:=y+(x-δ)/10
    have e : 10*(h-y)=x-δ := by
      have :=Rat.div_mul_cancel (a:=x-δ) (b:=10) (by decide)
      unfold h;grind
    exact ⟨h,_,_,.free b (by grind) (by grind), .free a (by grind) t,by grind⟩
  | take u => exact cutArc u a b
  | @join x y u v z w i j l m ih jh =>
    by_cases c : u≤δ
    · obtain ⟨_,_,_,r,s,t⟩:=ih c b
      exact ⟨_,_,_,r,.join s m,by grind⟩
    obtain ⟨_,_,_,r,s,t⟩:=jh a (by grind)
    exact ⟨_,_,_,.join l r,s,by grind⟩
end E612.Sea
