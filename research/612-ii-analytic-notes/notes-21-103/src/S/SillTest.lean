import SillArrival
namespace E612.Sill
open Hill Bank Bridge Lake Lagoon Sea Dune
set_option maxHeartbeats 9000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

theorem price7 (k : Int) (g : 100≤k) : Reef.tag (1000*k) (13132*k-12) (736*k-1)=7 := by
  apply Rung.price (by omega) (by unfold Bridge.sector;omega) (by omega) (by omega)

theorem gap (k : Int) (g : 100≤k) :
    let b:=2*(310*k-1)-Reef.tag (1000*k) (13132*k-12) (736*k-1)
    ¬Quay.tested (1000*k) (6301*k) (1215*k) b ∧ ¬Sound.shielded (1000*k) (6301*k) (1215*k) b := by
  have :=price7 k g
  dsimp only
  constructor
  · unfold Quay.tested Quay.outer Quay.upper Quay.ten Quay.eight Quay.middle Cove.target Cove.ten Cove.door
    unfold Cove.live Cove.score Cove.firstCap Cove.nextCap Quay.coin Quay.cut;omega
  unfold Sound.shielded Sound.region Sea.ticket fence Sea.wall ticket3 Sea.middle Sea.wide Sea.front Sea.stock15;omega

theorem examplePay (k : Int) (g : 100≤k) :
    let b:=2*(310*k-1)-Reef.tag (1000*k) (13132*k-12) (736*k-1)
    b=620*k-9 ∧ Crest.H (1000*k) (6301*k) (1215*k)=288*27947*k ∧
    ¬Crest.zone (1000*k) (6301*k) (1215*k) ∧ ¬Stair.zone (1000*k) (6301*k) (1215*k) b ∧
    tail (1000*k) (6301*k) (1215*k) b ∧ funded (1000*k) (6301*k) (1215*k) b := by
  have :=price7 k g
  have w : Crest.H (1000*k) (6301*k) (1215*k)=288*27947*k := by
    unfold Crest.H g7 g6 g5 g4 g3 g2 g1 g0 clip curve0 curve1 curve2 curve3 curve4 curve5 curve6 curve7 Lagoon.line;omega
  dsimp only
  have f : tail (1000*k) (6301*k) (1215*k) (2*(310*k-1)-Reef.tag (1000*k) (13132*k-12) (736*k-1)) := by
    unfold tail;omega
  exact ⟨by omega,w,by unfold Crest.zone;omega,fun j=>by have :=j.1;omega,
    f,paid (by omega) (by omega) (Or.inr f)⟩
end E612.Sill
