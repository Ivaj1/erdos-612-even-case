import WispCell
namespace E612.Wisp
open Hill Bank Bridge Lake Lagoon Sea Dune
set_option maxHeartbeats 9000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

def scale (r : Int) (ξ : Rat) := ξ/r
def ground (r : Int) (ξ η : Rat) :=
    0≤η ∧ η≤ξ ∧ 2*ξ≤15*r ∧ 6912*(r:Rat)≤W r ξ η

theorem positive (d : 200≤r) : (0:Rat)<r := by have :=Rat.intCast_le_intCast.mpr d;grind
theorem clear (d : 200≤r) (ξ : Rat) : r*scale r ξ=ξ := by
  have :=Rat.div_mul_cancel (a:=ξ) (b:=(r:Rat)) (by have :=positive d;grind)
  unfold scale;grind
theorem wm (d : 200≤r) (ξ η : Rat) :
    r*W 1 (scale r ξ) (scale r η)=W r ξ η := by
  rw [←Stair.formScale (positive d),clear d,clear d]

theorem normalized (d : 200≤r) (a : ground r ξ η) : atSite (scale r ξ) (scale r η) := by
  have :=wm d ξ η;have :=clear d ξ;have :=clear d η
  unfold ground at a
  exact ⟨Rat.le_of_mul_le_mul_left (by grind) (positive d),
    Rat.le_of_mul_le_mul_left (by grind) (positive d),
    Rat.le_of_mul_le_mul_left (by grind) (positive d),
    Rat.le_of_mul_le_mul_left (by grind) (positive d)⟩

theorem cancel (d : 200≤r) (g : (r:Rat)*ξ=r*η) : ξ=η := by
  have :=Rat.le_of_mul_le_mul_left (show (r:Rat)*ξ≤r*η by grind) (positive d)
  have :=Rat.le_of_mul_le_mul_left (show (r:Rat)*η≤r*ξ by grind) (positive d)
  grind

theorem motion (d : 200≤r) (s : Paid r ξ η α β τ p q w) :
    edge (scale r ξ) (scale r η) (scale r α) (scale r β) (scale r (weight p q w*τ)) := by
  have i:=clear d ξ;have :=clear d η;have :=clear d α;have :=clear d β
  have :=clear d τ;have :=clear d (weight p q w*τ)
  have :=s.up;have :=s.down;have :=s.time;have :=details s
  right
  refine ⟨_,_,_,scale r τ,s.kind,Rat.le_of_mul_le_mul_left (by grind) (positive d),?_,?_,?_,?_,?_⟩
  · apply cancel d
    have :=congrArg (fun t=>weight p q w*t) (clear d τ);grind
  · apply cancel d
    have :=congrArg (fun t=>((q:Rat)-w)*t) (clear d τ);grind
  · apply cancel d
    have :=congrArg (fun t=>((q:Rat)-p)*t) (clear d τ);grind
  · exact projection d s (by grind) (by grind) (by grind) (by grind)
  exact projection d s (by grind) (by grind) (by grind) (by grind)

theorem path (d : 200≤r) (s : Walk r ξ η α β τ) (a : ground r ξ η) :
    Chain atSite edge (scale r ξ) (scale r η) (scale r α) (scale r β) (scale r τ) := by
  have after {ξ η α β τ : Rat} (h : Walk r ξ η α β τ) (b : ground r ξ η) : ground r α β := by
    have :=span h;unfold ground at *;grind
  induction s with
  | @drift x y u v i j t f =>
    have :=wm d x y;have :=wm d u v
    have :=clear d x;have :=clear d y;have :=clear d u;have :=clear d v
    refine .step (normalized d a) (normalized d (after (.drift i j t f) a)) (.inl ⟨?_,?_,?_,?_⟩)
    · apply Rat.le_of_mul_le_mul_left _ (positive d);grind
    · apply Rat.le_of_mul_le_mul_left _ (positive d);grind
    · apply Rat.le_of_mul_le_mul_left _ (positive d);grind
    unfold scale;grind
  | move u =>
    exact .step (normalized d a) (normalized d (after (.move u) a)) (motion d u)
  | @join x y u v h j i k s t ih jh =>
    have e : scale r (i+k)=scale r i+scale r k := by
      have :=clear d i;have :=clear d k;have :=clear d (i+k)
      apply cancel d;grind
    rw [e];exact .join (ih a) (jh (after s a))
end E612.Wisp
