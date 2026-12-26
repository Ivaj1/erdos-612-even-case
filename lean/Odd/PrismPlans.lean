import Odd.PrismLink
import Odd.PrismT8Vertices
import Odd.PrismT9Vertices

namespace E612.Odd.Prism
open Hex (Plan Safe)
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000

def eight : Plan := ⟨T8.cfg,1160,3562,295634,16881795109509635586⟩
def nine : Plan := ⟨T9.cfg,13200,39679,4991304,239671527452166200528⟩

theorem good8 : Good eight.s := by decide +kernel
theorem good9 : Good nine.s := by decide +kernel
theorem safe8 : Safe eight := by decide +kernel
theorem safe9 : Safe nine := by decide +kernel
theorem paid8 : Funded eight := by decide +kernel
theorem paid9 : Funded nine := by decide +kernel

end E612.Odd.Prism
