import Odd.SlabC42T8
import Odd.SlabC43T8
import Odd.SlabC44T8
import Odd.SlabC38T9
import Odd.SlabC39T9
import Odd.SlabC40T9


/-! Six individual C11 tables above the former coordinate limit. -/
namespace E612.Odd.Slab
set_option maxHeartbeats 3200000

theorem low8 {r : ℕ} (a : 42≤r) (b : r≤44) : Claim r (8*(3*r-1)) := by
  interval_cases r
  · exact Table.Broad.graph Table.Broad.checked42_8 (by decide) (by decide) rfl rfl rfl
  · exact Table.Broad.graph Table.Broad.checked43_8 (by decide) (by decide) rfl rfl rfl
  · exact Table.Broad.graph Table.Broad.checked44_8 (by decide) (by decide) rfl rfl rfl

theorem low9 {r : ℕ} (a : 38≤r) (b : r≤40) : Claim r (9*(3*r-1)) := by
  interval_cases r
  · exact Table.Broad.graph Table.Broad.checked38_9 (by decide) (by decide) rfl rfl rfl
  · exact Table.Broad.graph Table.Broad.checked39_9 (by decide) (by decide) rfl rfl rfl
  · exact Table.Broad.graph Table.Broad.checked40_9 (by decide) (by decide) rfl rfl rfl

end E612.Odd.Slab
