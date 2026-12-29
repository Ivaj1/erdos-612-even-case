import CrestRun
namespace E612.Crest
open Hill Bank Bridge Lake Lagoon Sea
set_option maxHeartbeats 9600000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

theorem internal (k : Int) (g : 4≤k) : 0≤Reef.tag (1000*k) (13094*k-12) (812*k-1) := by
  have b : Beam.reserve (1000*k) (13094*k-12) (812*k-1)≤1000*(k:Rat) := by
    have :=Rat.intCast_le_intCast.mpr g
    have a : Beam.reach (1000*k) (13094*k-12) (812*k-1)=0 := by unfold Beam.reach;omega
    unfold Beam.reserve Beam.room Beam.pledge
    rw [a];simp only [Rat.max_def,Rat.min_def];grind
  have e : -Reef.need (1000*k) (13094*k-12) (812*k-1)≤Reef.need (1000*k) (13094*k-12) (812*k-1) := by
    apply Rat.le_of_mul_le_mul_left _ (Reef.positive (r:=1000*k) (by omega))
    have :=Reef.form (r:=1000*k) (by omega) (13094*k-12) (812*k-1)
    have :=Rat.intCast_le_intCast.mpr g
    grind
  have :=Rat.floor_monotone e;unfold Reef.tag Reef.twice;omega

theorem compareTests (k : Int) (g : 4≤k) :
    let b:=2*(347*k-1)-Reef.tag (1000*k) (13094*k-12) (812*k-1)
    ¬Quay.tested (1000*k) (6700*k) (1475*k) b ∧ Sea.ticket3 (1000*k) (6700*k) (1475*k) b := by
  have :=internal k g
  dsimp only
  constructor
  · unfold Quay.tested Quay.outer Quay.upper Quay.ten Quay.eight Quay.middle Cove.target Cove.ten Cove.door
    unfold Cove.live Cove.score Cove.firstCap Cove.nextCap Quay.coin Quay.cut;omega
  have :=Reef.tagBound (r:=1000*k) (A:=13094*k-12) (B:=812*k-1)
    (by omega) (by unfold Bridge.sector;omega)
  unfold ticket3 Sea.front stock15 Sea.wide;omega

def ready (r x L b : Int) :=
  start r x L b 30 ∨ start r x L b 25 ∨ (bright r x L ∧ 2*(x-L)≤19*b) ∨ (zone r x L ∧ x-L≤5*b)
theorem finance (a : ready r x L b) : funded r x L b := by
  rcases a with t|t|⟨t,i⟩|⟨t,i⟩
  · exact transport t
  · exact transport t
  · exact top t i
  exact finish10 t i

theorem examplePay (k : Int) (g : 4≤k) :
    let b:=2*(347*k-1)-Reef.tag (1000*k) (13094*k-12) (812*k-1)
    694*k-9≤b ∧ b≤694*k-2 ∧ 5*b<4*(1000*k) ∧
    ready (1000*k) (6700*k) (1475*k) b ∧
    funded (1000*k) (6700*k) (1475*k) b := by
  have :=internal k g
  have :=Reef.tagBound (r:=1000*k) (A:=13094*k-12) (B:=812*k-1)
    (by omega) (by unfold Bridge.sector;omega)
  dsimp only
  have s : start (1000*k) (6700*k) (1475*k)
      (2*(347*k-1)-Reef.tag (1000*k) (13094*k-12) (812*k-1)) 25 := by
    unfold start zone H g7 g6 g5 g4 g3 g2 g1 g0 clip curve0 curve1 curve2 curve3 curve4 curve5 curve6 curve7 Lagoon.line
    omega
  exact ⟨by omega,by omega,by omega,.inr (.inl s),transport s⟩

end E612.Crest
