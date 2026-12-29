import SoundPath
namespace E612.Sound
open Sea Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


structure Base (r : Int) (ξ κ θ : Rat) : Prop where
  pos : 0<(r:Rat)
  small : 0≤θ
  unit : θ≤1
  rank : 80*θ≤(r:Rat)
  work : 12*(r:Rat)+41*θ≤ξ
  loss : (r:Rat)-9*θ≤2*κ

theorem limitBase (h : Kind p q w) (g : Base r ξ κ θ)
    (a0 : 0≤α) (b0 : 0≤β) (v : 0≤φ) (u : link r ξ κ p q w α β φ) :
    room p q w α β φ := by
  by_cases a : gap p q w*(12+φ/2)≤α*(2*(q:Rat)-27)
  · exact Or.inl a
  right
  have b : α*(2*(q:Rat)-27)≤gap p q w*(12+φ/2) := by grind
  have d:=Rat.le_of_lt (signs h).1
  have :=Rat.mul_le_mul_of_nonneg_right b (show 0≤(r:Rat)-80*θ by have :=g.rank;grind)
  have :=Rat.mul_le_mul_of_nonneg_right g.loss (Rat.mul_nonneg d v)
  have :=Rat.mul_le_mul_of_nonneg_left g.work d
  have :=Rat.mul_le_mul_of_nonneg_right g.unit (Rat.mul_nonneg d b0)
  have c : 0≤(q:Rat)-9 := by have :=Rat.intCast_le_intCast.mpr h.hq;grind
  have :=Rat.mul_le_mul_of_nonneg_right g.unit (Rat.mul_nonneg a0 c)
  have :=Rat.div_mul_cancel (a:=φ) (b:=2) (by decide)
  have :=congrArg (fun z => gap p q w*z*((r:Rat)-9*θ)) this
  unfold link rock at *
  by_cases t : 0<θ
  · apply Rat.le_of_mul_le_mul_left _ t
    grind
  have :=g.small
  have :=g.pos
  have a1 : (r:Rat)*(gap p q w*(12+φ/2))≤(r:Rat)*(α*(2*(q:Rat)-27)) := by
    have :=Rat.mul_nonneg d b0
    have :=Rat.mul_nonneg a0 c
    have :=congrArg (fun z => gap p q w*z*(9*φ)) (by grind : θ=0)
    have :=congrArg (fun z => gap p q w*z) (by grind : θ=0)
    grind
  exact False.elim (a (Rat.le_of_mul_le_mul_left a1 g.pos))

theorem grow (g : Base r ξ κ θ) : 0<κ := by obtain ⟨_,_,_,_,_,_⟩:=g;grind
end E612.Sound
