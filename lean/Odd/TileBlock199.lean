import Odd.TileSound
import Odd.TileRun1992

/-! One interval, all active rows, both orientations and all point contacts. -/
namespace E612.Odd.Cross.Strip.Slab.Gully.Tile
set_option Elab.async false
set_option maxHeartbeats 36000000

theorem good199 : Good s199 199 201 :=
  ⟨⟨by decide,by decide,by decide⟩,by decide +kernel,by decide +kernel⟩

theorem sharp199 : Sharp s199 199 201 := by unfold Sharp; decide +kernel

theorem plan199 : HalfPlan 199 201 rates (average (s199.rate 199 201)) :=
  plan good199 sharp199 full199

theorem block199 : Block 199 201 (average (s199.rate 199 201)) :=
  plan199.block (by decide) (by decide)

theorem claim199 {r d : ℕ} (lo : 199 ≤ r) (hi : r ≤ 201) (hd : d=9*(3*r-1)) :
    Claim r d := block199.claim (by decide) lo hi hd
end E612.Odd.Cross.Strip.Slab.Gully.Tile
