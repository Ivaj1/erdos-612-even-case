import SoundCone
namespace E612.Sound
open Sea Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

variable {P Q : Profile}

theorem flex (z0 : Base r ξ κ θ)
    (u : Next P Q) : Improve r κ (G ξ κ P) (T κ P) (G ξ κ Q) (T κ Q) := by
  have h:=grow z0
  intro p q w i j τ a b c d e x y
  obtain ⟨i0,i1,j0,j1,t0,e0⟩:=units h c d e a b
  have hp:=Rat.intCast_le_intCast.mpr a.hp;have hw:=Rat.intCast_le_intCast.mpr a.hw
  have v:=limitBase a z0 (by grind) (by grind) (show 0≤P.G (i/κ)+10*P.T (i/κ) by
    have :=P.g _ i0 i1;have :=P.t _ i0 i1;grind)
    (show link r ξ κ p q w (11*(p:Rat)) 0 (P.G (i/κ)+10*P.T (i/κ)) by
      unfold link;unfold top G T at x;grind)
  have hn:=factRat a
  have f:=limitBase a z0 (by grind) (by grind) (P.g _ j0 j1)
    (show link r ξ κ p q w ((p:Rat)+10*w) ((q:Rat)-w) (P.G (j/κ)) by
      unfold link;unfold bottom G at y;grind)
  obtain ⟨x1,y1⟩:=u p q w _ _ _ a t0 i0 j1 e0 v f
  have :=Rat.mul_le_mul_of_nonneg_left x1 (Rat.le_of_lt h)
  have :=Rat.mul_le_mul_of_nonneg_left y1 (Rat.le_of_lt h)
  have e1:=Rat.div_mul_cancel (a:=τ) (b:=κ) (by grind)
  have :=congrArg (fun z => drift p q w*z) e1
  have :=congrArg (fun z => slope p q w*z) e1
  unfold G T;grind

theorem forecast (t : Iteration P) (z0 : Base r ξ κ θ) :
    Estimate r ξ η μ 0 κ (G ξ κ P) (T κ P) := by
  have h:=grow z0
  induction t with
  | base =>
    intro α β i j a b e
    unfold G T empty
    have :=span a;grind
  | @update P Q t u ih =>
    apply improve ih (flex z0 u)
    · unfold G
      rw [ratioZero h,Q.g0];grind
    unfold T
    rw [ratioOne h,Q.t1];grind

theorem startBound (s : Track r ξ η μ 0 κ) (z0 : Base r ξ κ θ) (t : Iteration P) :
    κ*P.T 0≤η := by
  have h:=grow z0
  have :=(check s (forecast t z0)).1
  unfold T at this
  rwa [ratioZero h] at this

end E612.Sound
