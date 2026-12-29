import SeaExtend
namespace E612.Sea
open Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ : Rat}

theorem narrow (g : Kind p q w) (a : 6*(q-p-w)<p*(2*q-27))
    (b : 6*(q-p)<p*(2*q-26)) : 15≤q ∧ q≤18 ∧ w=1 ∧ p=25-q := by
  obtain ⟨hp,hw,hq,d⟩:=g
  have t : q<19 := by
    by_cases v : 19≤q
    · have :=Int.mul_nonneg (by omega : 0≤6-p) (by omega : 0≤2*q-27)
      grind
    omega
  have z : q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 := by omega
  rcases z with rfl|rfl|rfl|rfl|rfl <;> omega

theorem directions (s : Arc ρ ξ η α β τ p q w) (r0 : 0<ρ)
    (u : 6*ρ≤α) (v : β≤ρ) (ht : 0<τ) :
    15≤q ∧ q≤18 ∧ w=1 ∧ p=25-q := by
  have t:=motion s;have g:=s.shape
  have a : ((q:Rat)-p-w)*ξ≤p*((2*(q:Rat)-27)*ρ) :=
    rectangle g s.start (smaller (reverseKind g) s.finish t.2.1 t.1)
  have f:=Rat.mul_pos (factRat g).1 ht
  have d0:=s.down
  have h : 0<(q:Rat)-p-w := by
    have :=Rat.intCast_lt_intCast.mpr (show 0<q-p-w by have :=g.hq;have :=g.loss;omega)
    grind
  have z : 6*ρ<ξ := by grind
  have b:=s.start
  unfold left at b
  apply narrow g
  · have :=Rat.mul_lt_mul_of_pos_left z h
    apply Rat.intCast_lt_intCast.mp
    apply Rat.lt_of_mul_lt_mul_left _ (Rat.le_of_lt r0)
    grind
  · have :=Rat.mul_lt_mul_of_pos_left z (factRat g).2.1
    have :=Rat.mul_le_mul_of_nonneg_left (show η≤ρ by grind)
      (show 0≤(p:Rat) by have :=Rat.intCast_le_intCast.mpr g.hp;grind)
    apply Rat.intCast_lt_intCast.mp
    apply Rat.lt_of_mul_lt_mul_left _ (Rat.le_of_lt r0)
    grind
end E612.Sea
