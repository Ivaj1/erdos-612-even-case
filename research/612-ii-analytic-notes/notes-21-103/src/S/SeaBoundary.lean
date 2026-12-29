import SeaFront
namespace E612.Sea
open Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ : Rat}


def connector (σ η i : Rat) :=
  hurdles (σ-14) (10*(η-(σ/2+1))-(σ-14))
    (c1 (σ+2) (7*σ-2) (σ/2+1)) (c2 (σ+2) (7*σ-2) (σ/2+1))
    (c3 (σ+2) (7*σ-2) (σ/2+1)) (c4 (σ+2) (7*σ-2) (σ/2+1)) i

theorem connectorIff (h : 80≤σ) (a : η≤σ+2) :
    Flow (σ+2) (7*σ-2) (σ/2+1) (6*(σ+2)) η i ↔ connector σ η i := by
  rw [affine (scaledRange h) (by grind) a,show 7*σ-2-6*(σ+2)=σ-14 by grind]
  rfl

def lowerEnd (σ κ : Rat) := ∀ η i : Rat, η≤σ+2 → connector σ η i →
    limited (σ+2) (6*(σ+2)) η (κ-i)

theorem lowNecessary (h : 80≤σ) (a : limited (σ+2) (7*σ-2) (σ/2+1) κ) :
    lowerEnd σ κ := by
  intro η i t f U k s
  have :=a _ _ (.join ((connectorIff h t).mpr f) s)
  grind

theorem endpoints (h : 80≤σ) (a : 0≤κ) (v : lowerEnd σ κ)
    (w : limited (σ+2) (6*(σ+2)) (σ+2) (κ-(55*σ-722)/728)) :
    limited (σ+2) (7*σ-2) (σ/2+1) κ := by
  intro U k s
  have b : 0<σ+2 := by grind
  have d : 27*(σ+2)≤4*(7*σ-2) := by grind
  have :=Rat.div_mul_cancel (a:=55*σ-722) (b:=728) (by decide)
  by_cases t : U≤6*(σ+2)
  · obtain ⟨η,i,j,y,z,f⟩:=split s t (by grind)
    by_cases g : η≤σ+2
    · have := v η i g ((connectorIff h g).mp y) _ _ z;grind
    have :=outerTwo y b (by grind) d (by grind)
    have m : Flow (σ+2) (6*(σ+2)) (σ+2) (6*(σ+2)) η 0 :=
      .free (by grind) (by grind) (envelope y).2.2.1
    have :=w _ _ (.join m z);grind
  have l:=w _ _ (upward (by grind) (σ+2))
  have u:=envelope s
  by_cases j : 4*U≤27*(σ+2)
  · have :=outerTwo s b (by grind) d j;grind
  have :=(outerBound s b (by grind)).2 (by grind);grind
end E612.Sea
