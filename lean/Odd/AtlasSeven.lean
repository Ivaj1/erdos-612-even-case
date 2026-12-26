import Odd.AtlasC24
import Odd.AtlasC25
import Odd.AtlasC26
import Odd.AtlasC27
import Odd.AtlasC28
import Odd.AtlasC29
import Odd.AtlasC30
import Odd.AtlasC31
import Odd.AtlasC32
import Odd.AtlasC33
import Odd.CreditProof
/-! Genuine finite C11 witnesses for the ten cases below Short.seven_claim. -/
namespace E612.Odd.Atlas
open Table.Credit
set_option maxHeartbeats 3200000

theorem seven_gap {r : ℕ} (a : 24≤r) (b : r≤33) : Claim r (7*(3*r-1)) := by
  interval_cases r
  · exact Table.Credit.graph checked24_7 (by decide) (by decide) rfl rfl rfl
  · exact Table.Credit.graph checked25_7 (by decide) (by decide) rfl rfl rfl
  · exact Table.Credit.graph checked26_7 (by decide) (by decide) rfl rfl rfl
  · exact Table.Credit.graph checked27_7 (by decide) (by decide) rfl rfl rfl
  · exact Table.Credit.graph checked28_7 (by decide) (by decide) rfl rfl rfl
  · exact Table.Credit.graph checked29_7 (by decide) (by decide) rfl rfl rfl
  · exact Table.Credit.graph checked30_7 (by decide) (by decide) rfl rfl rfl
  · exact Table.Wide.graph checked31_7 (by decide) (by decide) rfl rfl rfl
  · exact Table.Wide.graph checked32_7 (by decide) (by decide) rfl rfl rfl
  · exact Table.Wide.graph checked33_7 (by decide) (by decide) rfl rfl rfl

end E612.Odd.Atlas
