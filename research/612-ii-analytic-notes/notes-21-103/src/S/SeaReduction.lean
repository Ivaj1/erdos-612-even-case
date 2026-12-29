import SeaBoundary
namespace E612.Sea
open Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ : Rat}


theorem familyCover (h : 40≤k)
    (lo : lowerEnd (2*(k:Rat)) ((k:Rat)-1-7/2))
    (hi : limited (2*(k:Rat)+2) (6*(2*(k:Rat)+2)) (2*(k:Rat)+2)
       ((k:Rat)-1-7/2-(55*(2*(k:Rat))-722)/728)) :
    okFlow (2*k) (26*k-9) (2*k-1) (14*k+1) (k+4) (k-1) := by
  have :=Rat.intCast_le_intCast.mpr h
  have :=Rat.div_mul_cancel (a:=7) (b:=2) (by decide)
  have :=Rat.div_mul_cancel (a:=2*(k:Rat)) (b:=2) (by decide)
  have e:=endpoints (by grind) (by grind) lo hi
  intro ξ κ s
  unfold level reduc at s
  rw [show ((2*k:Int):Rat)+2=2*(k:Rat)+2 by grind,
      show ((14*k+1:Int):Rat)-3=7*(2*(k:Rat))-2 by grind,
      show ((k+4:Int):Rat)-3=2*(k:Rat)/2+1 by grind] at s
  have :=e _ _ s
  have :=Rat.intCast_le_intCast.mpr (Reef.tagBound (r:=2*k) (A:=26*k-9) (B:=2*k-1)
    (by omega) (by unfold sector;omega))
  grind

theorem age (h : 80≤r) :
    gate (r:Rat)=(if 119≤r then gateB r else gateA r) := by
  have t:=switch (r:Rat)
  unfold gate;rw [Rat.min_def]
  by_cases a : 119≤r
  · have :=Rat.intCast_le_intCast.mpr a;split <;> grind
  have :=Rat.intCast_le_intCast.mpr (show r≤118 by omega)
  split <;> grind
end E612.Sea
