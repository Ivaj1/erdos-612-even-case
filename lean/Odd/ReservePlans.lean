import Odd.ReserveTest
import Odd.LinkIntervals

/-! Reuse only the certified height surfaces. The reserve and label
arrays must still satisfy Valid. These two implications expose that premise. -/
namespace E612.Odd.Reserve
open Hex (Plan Safe)
open Link (Codes)
set_option maxHeartbeats 18000000

def eight : Plan := ⟨Joint.T8.cfg,48,226,15655,112568266511934240⟩
def nine : Plan := ⟨Joint.T9.cfg,357,1150,139901,582937513985234496⟩

theorem safe8 : Safe eight := by decide +kernel
theorem safe9 : Safe nine := by decide +kernel
theorem paid8 : Link.Funded eight := by decide +kernel
theorem paid9 : Link.Funded nine := by decide +kernel

theorem from8 {r : ℕ} {A R : Codes} (ok : Valid eight Link.base8 A R) (hr : 15655 ≤ r) :
    Claim r (8*(3*r-1)) := graph safe8 paid8 ok hr
theorem from9 {r : ℕ} {A R : Codes} (ok : Valid nine Link.base9 A R) (hr : 139901 ≤ r) :
    Claim r (9*(3*r-1)) := graph safe9 paid9 ok hr

end E612.Odd.Reserve
