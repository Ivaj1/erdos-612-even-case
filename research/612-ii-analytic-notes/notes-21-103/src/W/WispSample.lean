import WispArrival
namespace E612.Wisp
open Hill Bank Bridge Lake Lagoon Sea Dune
set_option maxHeartbeats 9000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

theorem price7 (k : Int) (g : 100≤k) : Reef.tag (4000*k) (52649*k-12) (2702*k-1)=7 := by
  apply Rung.price (by omega) (by unfold Bridge.sector;omega) (by omega) (by omega)

theorem arrivalBudget (k : Int) (g : 100≤k) :
    let b:=2*(1478*k-1)-Reef.tag (4000*k) (52649*k-12) (2702*k-1)
    b=2956*k-9 ∧ Crest.H (4000*k) (28694*k) (2358*k)=576*48021*k ∧
    ¬Sill.test (4000*k) (28694*k) (2358*k) b ∧ ¬Stair.zone (4000*k) (28694*k) (2358*k) b ∧
    ready (4000*k) (28694*k) (2358*k) b := by
  have :=price7 k g
  have w : Crest.H (4000*k) (28694*k) (2358*k)=576*48021*k := by
    unfold Crest.H g7 g6 g5 g4 g3 g2 g1 g0 clip curve0 curve1 curve2 curve3 curve4 curve5 curve6 curve7 Lagoon.line;omega
  dsimp only
  refine ⟨by omega,w,?_,?_,by unfold ready;omega⟩
  · intro l
    rcases l with h|h
    · have a:=h.1
      rw [exactW] at a
      unfold Crest.H at w
      have :=Rat.intCast_le_intCast.mpr g
      have :=congrArg (fun z:Int=>(z:Rat)) w;grind
    unfold Sill.tail at h;omega
  unfold Stair.zone;unfold Crest.H at w;omega

theorem examplePay (t : ticket) (k : Int) (g : 100≤k) :
    funded (4000*k) (28694*k) (2358*k) (2*(1478*k-1)-Reef.tag (4000*k) (52649*k-12) (2702*k-1)) :=
  paid t (by omega) (by omega) (by omega) (arrivalBudget k g).2.2.2.2
end E612.Wisp
