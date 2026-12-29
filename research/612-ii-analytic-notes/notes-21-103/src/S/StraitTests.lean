import StraitArrival
namespace E612.Strait
open Hill Bank Bridge Lake Lagoon Sea
set_option maxHeartbeats 9600000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

theorem internal (k : Int) (g : 100≤k) : 0≤Reef.tag (2000*k) (26321*k-12) (1358*k-1) := by
  have b : Beam.reserve (2000*k) (26321*k-12) (1358*k-1)≤2000*(k:Rat) := by
    have :=Rat.intCast_le_intCast.mpr g
    have a : Beam.reach (2000*k) (26321*k-12) (1358*k-1)=0 := by unfold Beam.reach;omega
    unfold Beam.reserve Beam.room Beam.pledge
    rw [a];simp only [Rat.max_def,Rat.min_def];grind
  have e : -Reef.need (2000*k) (26321*k-12) (1358*k-1)≤Reef.need (2000*k) (26321*k-12) (1358*k-1) := by
    apply Rat.le_of_mul_le_mul_left _ (Reef.positive (r:=2000*k) (by omega))
    have :=Reef.form (r:=2000*k) (by omega) (26321*k-12) (1358*k-1)
    have :=Rat.intCast_le_intCast.mpr g
    grind
  have :=Rat.floor_monotone e;unfold Reef.tag Reef.twice;omega

theorem gap (k : Int) (g : 100≤k) :
    let b:=2*(740*k-1)-Reef.tag (2000*k) (26321*k-12) (1358*k-1)
    ¬Quay.tested (2000*k) (14067*k) (1222*k) b ∧ ¬Sound.shielded (2000*k) (14067*k) (1222*k) b := by
  have :=internal k g
  dsimp only
  constructor
  · unfold Quay.tested Quay.outer Quay.upper Quay.ten Quay.eight Quay.middle Cove.target Cove.ten Cove.door
    unfold Cove.live Cove.score Cove.firstCap Cove.nextCap Quay.coin Quay.cut;omega
  unfold Sound.shielded Sound.region Sea.ticket fence Sea.wall ticket3 Sea.middle Sea.wide;omega
theorem amount (k : Int) (g : 100≤k) :
    let b:=2*(740*k-1)-Reef.tag (2000*k) (26321*k-12) (1358*k-1)
    1480*k-9≤b ∧ b≤1480*k-2 ∧ 5*b<4*(2000*k) ∧
    Crest.H (2000*k) (14067*k) (1222*k)=576*24010*k ∧
    ¬Crest.ready (2000*k) (14067*k) (1222*k) b := by
  have :=internal k g
  have :=Reef.tagBound (r:=2000*k) (A:=26321*k-12) (B:=1358*k-1)
    (by omega) (by unfold Bridge.sector;omega)
  dsimp only
  unfold Crest.ready Crest.start Crest.zone Crest.bright Crest.H g7 g6 g5 g4 g3 g2 g1 g0 clip curve0 curve1 curve2 curve3 curve4 curve5 curve6 curve7 Lagoon.line
  omega
end E612.Strait
