import Odd.BeamC24T8
import Odd.BeamC24T9
import Odd.BeamC25T8
import Odd.BeamC25T9
import Odd.BeamC26T8
import Odd.BeamC26T9
import Odd.BeamC27T8
import Odd.BeamC27T9
import Odd.BeamC28T8
import Odd.BeamC28T9
import Odd.BeamC29T8
import Odd.BeamC29T9
import Odd.BeamC30T8
import Odd.BeamC30T9
import Odd.BeamC31T8
import Odd.BeamC31T9
import Odd.BeamC32T8
import Odd.BeamC32T9

/-! C11 witnesses with pointwise boundary payments. -/
namespace E612.Odd.Beam
set_option maxHeartbeats 3200000

theorem low8 {r : ℕ} (a : 24≤r) (b : r≤32) : Claim r (8*(3*r-1)) := by
  interval_cases r
  · exact Table.Flex.graph Table.Flex.checked24_8 (by decide) (by decide) rfl rfl rfl
  · exact Table.Flex.graph Table.Flex.checked25_8 (by decide) (by decide) rfl rfl rfl
  · exact Table.Flex.graph Table.Flex.checked26_8 (by decide) (by decide) rfl rfl rfl
  · exact Table.Flex.graph Table.Flex.checked27_8 (by decide) (by decide) rfl rfl rfl
  · exact Table.Flex.graph Table.Flex.checked28_8 (by decide) (by decide) rfl rfl rfl
  · exact Table.Flex.graph Table.Flex.checked29_8 (by decide) (by decide) rfl rfl rfl
  · exact Table.Flex.graph Table.Flex.checked30_8 (by decide) (by decide) rfl rfl rfl
  · exact Table.Flex.graph Table.Flex.checked31_8 (by decide) (by decide) rfl rfl rfl
  · exact Table.Flex.graph Table.Flex.checked32_8 (by decide) (by decide) rfl rfl rfl

theorem low9 {r : ℕ} (a : 24≤r) (b : r≤32) : Claim r (9*(3*r-1)) := by
  interval_cases r
  · exact Table.Flex.graph Table.Flex.checked24_9 (by decide) (by decide) rfl rfl rfl
  · exact Table.Flex.graph Table.Flex.checked25_9 (by decide) (by decide) rfl rfl rfl
  · exact Table.Flex.graph Table.Flex.checked26_9 (by decide) (by decide) rfl rfl rfl
  · exact Table.Flex.graph Table.Flex.checked27_9 (by decide) (by decide) rfl rfl rfl
  · exact Table.Flex.graph Table.Flex.checked28_9 (by decide) (by decide) rfl rfl rfl
  · exact Table.Flex.graph Table.Flex.checked29_9 (by decide) (by decide) rfl rfl rfl
  · exact Table.Flex.graph Table.Flex.checked30_9 (by decide) (by decide) rfl rfl rfl
  · exact Table.Flex.graph Table.Flex.checked31_9 (by decide) (by decide) rfl rfl rfl
  · exact Table.Flex.graph Table.Flex.checked32_9 (by decide) (by decide) rfl rfl rfl
end E612.Odd.Beam
