import RungArrival
import StairFinal
namespace E612.Rung
open Hill Bank Bridge Lake Lagoon Sea
set_option maxHeartbeats 9600000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


theorem price (hr : 16≤r) (g : Bridge.sector r A B) (t : B+6≤2*r)
    (j : 27*r-32≤2*A+B) : Reef.tag r A B=7 := by
  have zero : Beam.reach r A B=0 := by unfold Beam.reach;omega
  have h:=Rat.intCast_le_intCast.mpr hr
  have f:=Rat.intCast_le_intCast.mpr t
  have a:=Rat.intCast_le_intCast.mpr j
  have e:=Rat.intCast_le_intCast.mpr (show 2*A+B≤27*r-9 by unfold sector at g;omega)
  have pay : Beam.reserve r A B=(r:Rat)-3-B/2 := by
    unfold Beam.reserve Beam.room Beam.pledge
    rw [zero];simp only [Rat.max_def,Rat.min_def];grind
  have d:=Reef.form hr A B
  rw [pay] at d
  have l : 3<Reef.need r A B := by
    apply Rat.lt_of_mul_lt_mul_left _ (Rat.le_of_lt (Reef.positive hr));grind
  have u : Reef.need r A B<4 := by
    apply Rat.lt_of_mul_lt_mul_left _ (Rat.le_of_lt (Reef.positive hr));grind
  have :=Rat.le_floor_iff.mpr (show ((3:Int):Rat)≤Reef.need r A B by grind)
  have :=Rat.floor_lt_iff.mpr (show Reef.need r A B<((4:Int):Rat) by grind)
  have :=Rat.le_floor_iff.mpr (show ((-4:Int):Rat)≤-Reef.need r A B by grind)
  have :=Rat.floor_lt_iff.mpr (show -Reef.need r A B<((-3:Int):Rat) by grind)
  unfold Reef.tag Reef.twice;omega

theorem internal (k : Int) (g : 100≤k) : Reef.tag (1000*k) (13133*k-12) (734*k-1)=7 := by
  apply price (by omega) (by unfold Bridge.sector;omega) (by omega) (by omega)

theorem gap (k : Int) (g : 100≤k) :
    let b:=2*(314*k-1)-Reef.tag (1000*k) (13133*k-12) (734*k-1)
    ¬Quay.tested (1000*k) (6309*k) (1300*k) b ∧ ¬Sound.shielded (1000*k) (6309*k) (1300*k) b := by
  have :=internal k g
  dsimp only
  constructor
  · unfold Quay.tested Quay.outer Quay.upper Quay.ten Quay.eight Quay.middle Cove.target Cove.ten Cove.door
    unfold Cove.live Cove.score Cove.firstCap Cove.nextCap Quay.coin Quay.cut;omega
  unfold Sound.shielded Sound.region Sea.ticket fence Sea.wall ticket3 Sea.middle Sea.wide Sea.front Sea.stock15;omega
theorem amount (k : Int) (g : 100≤k) :
    let b:=2*(314*k-1)-Reef.tag (1000*k) (13133*k-12) (734*k-1)
    628*k-9≤b ∧ b≤628*k-2 ∧ 5*b<4*(1000*k) ∧
    Crest.H (1000*k) (6309*k) (1300*k)=288*28643*k ∧
    ¬Crest.ready (1000*k) (6309*k) (1300*k) b := by
  have :=internal k g
  have :=Reef.tagBound (r:=1000*k) (A:=13133*k-12) (B:=734*k-1)
    (by omega) (by unfold Bridge.sector;omega)
  dsimp only
  unfold Crest.ready Crest.start Crest.zone Crest.bright Crest.H g7 g6 g5 g4 g3 g2 g1 g0 clip curve0 curve1 curve2 curve3 curve4 curve5 curve6 curve7 Lagoon.line
  omega

theorem compare (k : Int) (g : 100≤k) :
    let b:=2*(314*k-1)-Reef.tag (1000*k) (13133*k-12) (734*k-1)
    ¬Stair.zone (1000*k) (6309*k) (1300*k) b ∧
    19*b<12*(1000*k) ∧ high (1000*k) (6309*k) (1300*k) b ∧
    funded (1000*k) (6309*k) (1300*k) b := by
  obtain ⟨lo,hi,_,z,_⟩:=amount k g
  dsimp only
  have t : high (1000*k) (6309*k) (1300*k)
      (2*(314*k-1)-Reef.tag (1000*k) (13133*k-12) (734*k-1)) := by
    unfold high reserve Crest.zone;omega
  exact ⟨fun j=>by have :=j.1;omega,by omega,t,highPay t⟩
end E612.Rung
