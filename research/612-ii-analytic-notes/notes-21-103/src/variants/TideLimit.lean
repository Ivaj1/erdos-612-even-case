import TideExample
namespace E612.Tide
open Hill Bank Bridge Lake
set_option maxHeartbeats 14000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}



theorem pricePeak (k : Int) (g : 40≤k) :
    potential (2*k) (14*k+1) (k+4)=1022820*k*k-3383640*k+3170820 := by
  unfold potential wallet pc
  rw [show units (2*k)=2*k-2 by unfold units;split <;> omega]
  rw [Int.max_eq_left (show 1*(2*k-2)-4*(14*k+1)≤0 by omega),
      Int.max_eq_left (show 1*(2*k-2)-4*(k+4)≤0 by omega)]
  rw [Int.max_eq_left (show 3*(2*k-2)-4*(14*k+1)≤0 by omega),
      Int.max_eq_right (show 0≤3*(2*k-2)-4*(k+4) by omega)]
  rw [Int.max_eq_left (show 6*(2*k-2)-4*(14*k+1)≤0 by omega),
      Int.max_eq_right (show 0≤6*(2*k-2)-4*(k+4) by omega)]
  rw [Int.max_eq_left (show 9*(2*k-2)-4*(14*k+1)≤0 by omega),
      Int.max_eq_right (show 0≤9*(2*k-2)-4*(k+4) by omega)]
  rw [Int.max_eq_left (show 13*(2*k-2)-4*(14*k+1)≤0 by omega),
      Int.max_eq_right (show 0≤13*(2*k-2)-4*(k+4) by omega)]
  rw [Int.max_eq_left (show 18*(2*k-2)-4*(14*k+1)≤0 by omega),
      Int.max_eq_right (show 0≤18*(2*k-2)-4*(k+4) by omega)]
  rw [Int.max_eq_left (show 24*(2*k-2)-4*(14*k+1)≤0 by omega),
      Int.max_eq_right (show 0≤24*(2*k-2)-4*(k+4) by omega)]
  grind

theorem initial (k : Int) (g : 40≤k) : 0≤Reef.tag (2*k) (26*k-9) (2*k-1) := by
  have b : Beam.reserve (2*k) (26*k-9) (2*k-1)≤(2*(k:Rat)-1) := by
    have :=Rat.intCast_le_intCast.mpr g
    have a : Beam.reach (2*k) (26*k-9) (2*k-1)=0 := by unfold Beam.reach;omega
    unfold Beam.reserve Beam.room Beam.pledge
    rw [a];simp only [Rat.max_def,Rat.min_def];grind
  have e : -Reef.need (2*k) (26*k-9) (2*k-1)≤Reef.need (2*k) (26*k-9) (2*k-1) := by
    apply Rat.le_of_mul_le_mul_left _ (Reef.positive (r:=2*k) (by omega))
    have :=Reef.form (r:=2*k) (by omega) (26*k-9) (2*k-1)
    have :=Rat.intCast_le_intCast.mpr g
    grind
  have :=Rat.floor_monotone e;unfold Reef.tag Reef.twice;omega

theorem obstruction (k : Int) (g : 40≤k) : ¬allEntries (2*k) := by
  intro t
  have a:=t (26*k-9) (2*k-1) (by omega) (by omega) (by unfold sector;omega)
    _ _ _ _ _ _ _ _ _ _ (arrival k g) (available k g) (by decide)
  rw [pricePeak k g,show units (2*k)=2*k-2 by unfold units;split <;> omega] at a
  have :=Int.mul_nonneg (by omega : 0≤2*k-2) (initial k g)
  have :=Int.mul_nonneg (by omega : 0≤k) (by omega : 0≤k-40)
  grind
end E612.Tide
