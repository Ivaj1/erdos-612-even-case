import SeaClosed
namespace E612.Sea
open Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ : Rat}


theorem gateEnd (h : 80≤σ) (s : Flow (σ+2) (7*σ-2) (σ/2+1) α β κ)
    (u : 6*(σ+2)≤α) (v : β≤σ+2) : κ≤gate σ := by
  have t:=(affine (scaledRange h) u v).mp s
  have :=inputs h;have :=factors σ
  unfold hurdles at t
  unfold gate;rw [Rat.min_def];grind

theorem upperBand (g : Kind p q w) (a : 6*(q-p-w)<p*(2*q-27)) :
    p+q+w=26 ∧ 13≤q-w ∧ (q-w=13 → q=15 ∧ p=9 ∧ w=2) := by
  obtain ⟨hp,hw,hq,d⟩:=g
  have t : q<19 := by
    by_cases v : 19≤q
    · have :=Int.mul_nonneg (by omega : 0≤6-p) (by omega : 0≤2*q-27)
      grind
    omega
  have z : q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 := by omega
  rcases z with rfl|rfl|rfl|rfl|rfl <;> omega

theorem farArc (s : Arc ρ ξ η α β τ p q w) (r0 : 0<ρ)
    (u : 6*ρ≤α) (ht : 0<τ) :
    p+q+w=26 ∧ 13≤q-w ∧ (27*ρ≤4*α → 14≤q-w) := by
  have t:=motion s;have g:=s.shape
  have a : ((q:Rat)-p-w)*ξ≤p*((2*(q:Rat)-27)*ρ) :=
    rectangle g s.start (smaller (reverseKind g) s.finish t.2.1 t.1)
  have f:=Rat.mul_pos (factRat g).1 ht
  have d0:=s.down
  have h : 0<(q:Rat)-p-w := by
    have :=Rat.intCast_lt_intCast.mpr (show 0<q-p-w by have :=g.hq;have :=g.loss;omega)
    grind
  have b : 6*(q-p-w)<p*(2*q-27) := by
    have :=Rat.mul_lt_mul_of_pos_left (show 6*ρ<ξ by grind) h
    apply Rat.intCast_lt_intCast.mp
    apply Rat.lt_of_mul_lt_mul_left _ (Rat.le_of_lt r0)
    grind
  obtain ⟨l,m,n⟩:=upperBand g b
  refine ⟨l,m,?_⟩
  intro e
  by_cases z : q-w=13
  · obtain ⟨rfl,rfl,rfl⟩:=n z;grind
  omega

theorem outerBound (s : Flow ρ ξ η α β κ) (r0 : 0<ρ) (u : 6*ρ≤α) :
    13*κ≤ξ-α ∧ (27*ρ≤4*α → 14*κ≤ξ-α) := by
  induction s with
  | free => grind
  | @take x y z w t p q v a =>
    have :=a.time;have :=a.down
    by_cases h : 0<t
    · obtain ⟨b,c,d⟩:=farArc a r0 u h
      have :=congrArg (fun n : Int => (n:Rat)) b
      have l : 27-(p:Rat)-q-v=1 := by grind
      rw [l]
      have :=Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr c) a.time
      refine ⟨by grind,fun g => ?_⟩
      have :=Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr (d g)) a.time
      grind
    have :=motion a;grind
  | join a b ih jh =>
    have :=envelope b;have :=ih (by grind);have :=jh u;grind

theorem outerTwo (s : Flow ρ ξ η α β κ) (r0 : 0<ρ)
    (u : 6*ρ≤α) (d : 27*ρ≤4*ξ) (b : 4*α≤27*ρ) :
    728*κ≤52*ξ+27*ρ-56*α := by
  have :=Rat.div_mul_cancel (a:=27*ρ) (b:=4) (by decide)
  obtain ⟨_,_,_,a,f,t⟩:=split s (δ:=27*ρ/4) (by grind) (by grind)
  have :=(outerBound a r0 (by grind)).2 (by grind)
  have :=(outerBound f r0 u).1
  grind

end E612.Sea
