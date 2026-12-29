import StairUnit
namespace E612.Stair
open Hill Bank Bridge Lake Lagoon Sea Dune
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

variable {M0 : Menu} {F0 G0 : Bound}
inductive Atlas (M0 : Menu) (κ : Rat) : Rat → Rat → Bound → Bound → Prop where
| layer {l o : Rat} {F G : Bound} (a : Tile 1 M0 F G l o κ) : Atlas M0 κ l o F G
| link {l o j : Rat} {F G H : Bound} (low : l≤j) (high : j≤o) (a : Atlas M0 κ j o F G)
    (b : Atlas M0 κ l j G H) : Atlas M0 κ l o F H

theorem expand (hr : 0<(r:Rat)) (s : Atlas M0 κ l o F0 G0) :
    Series r M0 (r*κ) (r*l) (r*o) (scale r F0) (scale r G0) := by
  induction s with
  | layer f => exact convert (tileLarge hr f)
  | link a b f g ih jh =>
    exact .link (Rat.mul_le_mul_of_nonneg_left a (Rat.le_of_lt hr))
      (Rat.mul_le_mul_of_nonneg_left b (Rat.le_of_lt hr)) ih jh

theorem withinScale (h : Within M0 F0 e μ) (hr : 0≤θ) :
    Within M0 (scale θ F0) (θ*e) (θ*μ) := by
  intro i hi
  have :=Rat.mul_le_mul_of_nonneg_left (h i hi) hr
  unfold scale;grind

def unitChart : Prop := ∃ M0 F G, Atlas M0 6912 0 (15/2) F G ∧
  Within M0 F 0 6912 ∧ Within M0 F (1/20) 8064 ∧ G 0<1479/4000

theorem universal (f : unitChart) (hr0 : 0<r) : chart r := by
  have hr : 0<(r:Rat) := by have :=Rat.intCast_lt_intCast.mpr hr0;grind
  have hn:=Rat.le_of_lt hr
  obtain ⟨M0,F,G,x,y,k,z⟩:=f
  refine ⟨M0,scale r F,scale r G,?_,?_,?_,?_⟩
  · have h:=expand hr x
    have :=Rat.div_mul_cancel (a:=15*(r:Rat)) (b:=2) (by decide)
    rwa [show (r:Rat)*6912=6912*r by grind, show (r:Rat)*0=0 by grind,
      show (r:Rat)*(15/2)=15*(r:Rat)/2 by grind] at h
  · have h:=withinScale y hn
    rwa [show (r:Rat)*0=0 by grind, show (r:Rat)*6912=6912*r by grind] at h
  · have h:=withinScale k hn
    have :=Rat.div_mul_cancel (a:=(r:Rat)) (b:=20) (by decide)
    rwa [show (r:Rat)*(1/20)=(r:Rat)/20 by grind,
      show (r:Rat)*8064=6912*r+23040*((r:Rat)/20) by grind] at h
  have :=Rat.mul_lt_mul_of_pos_left z hr
  have :=Rat.div_mul_cancel (a:=1479*(r:Rat)) (b:=4000) (by decide)
  unfold scale;grind
end E612.Stair
