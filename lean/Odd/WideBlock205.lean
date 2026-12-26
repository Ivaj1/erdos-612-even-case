import Odd.WideSound
import Odd.WideRun2052

/-! One interval, all active rows, both orientations and all point contacts. -/
namespace E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide
set_option Elab.async false
set_option maxHeartbeats 36000000

theorem good205 : Good s205 205 207 :=
  ⟨remaining (by decide) (by decide) (by decide),by decide +kernel,by decide +kernel⟩

theorem sharp205 : Sharp s205 205 207 := by unfold Sharp; decide +kernel

theorem plan205 : HalfPlan 205 207 rates (average (s205.rate 205 207)) :=
  plan good205 sharp205 full205

theorem block205 : Block 205 207 (average (s205.rate 205 207)) :=
  plan205.block (by decide) (by decide)

theorem claim205 {r d : ℕ} (lo : 205 ≤ r) (hi : r ≤ 207) (hd : d=9*(3*r-1)) :
    Claim r d := block205.claim (by decide) lo hi hd
end E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide
