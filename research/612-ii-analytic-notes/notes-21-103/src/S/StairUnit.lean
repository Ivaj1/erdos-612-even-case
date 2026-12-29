import StairScale
namespace E612.Stair
open Hill Bank Bridge Lake Lagoon Sea Dune
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

variable {M0 : Menu} {F0 G0 : Bound}
def scale (r : Rat) (F : Bound) : Bound := fun j=>r*F j
theorem testScale {m : Nat} (hr : 0≤θ)
    (a : testAt M0 F0 G0 l o m i ν) :
    testAt M0 (scale θ F0) (scale θ G0) (θ*l) (θ*o) m i (θ*ν) := by
  rcases a with ⟨j,u,v,k⟩|⟨j,u,v,k⟩
  · have :=Rat.mul_le_mul_of_nonneg_left k hr
    exact Or.inl ⟨j,u,v,by unfold scale;grind⟩
  have :=Rat.mul_le_mul_of_nonneg_left k hr
  exact Or.inr ⟨j,u,v,by unfold scale;grind⟩

theorem tileLarge (hr : 0<(r:Rat)) (s : Tile 1 M0 F0 G0 l o κ) :
    Tile r M0 (scale r F0) (scale r G0) (r*l) (r*o) (r*κ) := by
  constructor
  · intro j h
    exact Rat.mul_le_mul_of_nonneg_left (s.same j h) (Rat.le_of_lt hr)
  intro m hm p q w b c α β h g d e v t a
  let ξ:=α/r
  let η:=β/r
  have x : (r:Rat)*ξ=α := by
    have f : ξ*(r:Rat)=α := Rat.div_mul_cancel (by grind)
    grind
  have y : (r:Rat)*η=β := by
    have f : η*(r:Rat)=β := Rat.div_mul_cancel (by grind)
    grind
  have A:=formScale hr ξ η
  rw [x,y] at A
  have G:=cellScale (p:=p) (q:=q) (w:=w) (ξ:=ξ) (η:=η) hr (by rwa [x,y])
  have k : h7 1 η=beam b c 1 η := by
    have p0:=allScale r hr η
    have q0:=beamScale b c r hr η
    rw [y] at p0 q0
    apply Rat.le_antisymm
    · apply Rat.le_of_mul_le_mul_left _ hr;grind
    apply Rat.le_of_mul_le_mul_left _ hr;grind
  have C : l≤ξ-η := by apply Rat.le_of_mul_le_mul_left _ hr;grind
  have D : ξ-η≤o := by apply Rat.le_of_mul_le_mul_left _ hr;grind
  have E : κ≤Dune.W 1 ξ η := by apply Rat.le_of_mul_le_mul_left _ hr;grind
  obtain ⟨i,u0,u1,u2⟩:=s.face m hm h G C D E t k
  refine ⟨i,u0,u1,?_⟩
  rw [A]
  exact u2.imp id (testScale (Rat.le_of_lt hr))
end E612.Stair
