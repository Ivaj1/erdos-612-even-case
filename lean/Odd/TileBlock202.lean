import Odd.TileSound
import Odd.TileRun2022

/-! One interval, all active rows, both orientations and all point contacts. -/
namespace E612.Odd.Cross.Strip.Slab.Gully.Tile
set_option Elab.async false
set_option maxHeartbeats 36000000

theorem good202 : Good s202 202 204 :=
  ⟨⟨by decide,by decide,by decide⟩,by decide +kernel,by decide +kernel⟩

theorem sharp202 : Sharp s202 202 204 := by unfold Sharp; decide +kernel

theorem plan202 : HalfPlan 202 204 rates (average (s202.rate 202 204)) :=
  plan good202 sharp202 full202

theorem block202 : Block 202 204 (average (s202.rate 202 204)) :=
  plan202.block (by decide) (by decide)

theorem claim202 {r d : ℕ} (lo : 202 ≤ r) (hi : r ≤ 204) (hd : d=9*(3*r-1)) :
    Claim r d := block202.claim (by decide) lo hi hd
end E612.Odd.Cross.Strip.Slab.Gully.Tile
