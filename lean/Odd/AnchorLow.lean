import Odd.AnchorC33T8
import Odd.AnchorC33T9
import Odd.AnchorC34T8
import Odd.AnchorC34T9
import Odd.AnchorC35T8
import Odd.AnchorC35T9
import Odd.AnchorC36T8
import Odd.AnchorC36T9
import Odd.AnchorC37T8
import Odd.AnchorC37T9
import Odd.AnchorC38T8
import Odd.AnchorC39T8
import Odd.AnchorC40T8
import Odd.AnchorC41T8

/-! C11 witnesses with a local bound on the table radius. -/
namespace E612.Odd.Anchor
set_option maxHeartbeats 3200000

theorem low8 {r : ℕ} (a : 33≤r) (b : r≤41) : Claim r (8*(3*r-1)) := by
  interval_cases r
  · exact Table.Flex.graph Table.Flex.checked33_8 (by decide) (by decide) rfl rfl rfl
  · exact Table.Flex.graph Table.Flex.checked34_8 (by decide) (by decide) rfl rfl rfl
  · exact Table.Flex.graph Table.Flex.checked35_8 (by decide) (by decide) rfl rfl rfl
  · exact Table.Flex.graph Table.Flex.checked36_8 (by decide) (by decide) rfl rfl rfl
  · exact Table.Flex.graph Table.Flex.checked37_8 (by decide) (by decide) rfl rfl rfl
  · exact Table.Flex.graph Table.Flex.checked38_8 (by decide) (by decide) rfl rfl rfl
  · exact Table.Flex.graph Table.Flex.checked39_8 (by decide) (by decide) rfl rfl rfl
  · exact Table.Flex.graph Table.Flex.checked40_8 (by decide) (by decide) rfl rfl rfl
  · exact Table.Box.graph Table.Box.checked41_8 (by decide) (by decide) rfl rfl rfl

theorem low9 {r : ℕ} (a : 33≤r) (b : r≤37) : Claim r (9*(3*r-1)) := by
  interval_cases r
  · exact Table.Flex.graph Table.Flex.checked33_9 (by decide) (by decide) rfl rfl rfl
  · exact Table.Flex.graph Table.Flex.checked34_9 (by decide) (by decide) rfl rfl rfl
  · exact Table.Flex.graph Table.Flex.checked35_9 (by decide) (by decide) rfl rfl rfl
  · exact Table.Box.graph Table.Box.checked36_9 (by decide) (by decide) rfl rfl rfl
  · exact Table.Box.graph Table.Box.checked37_9 (by decide) (by decide) rfl rfl rfl
end E612.Odd.Anchor
