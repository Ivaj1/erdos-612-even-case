import Odd.VaryTest
import Odd.LinkIntervals

/-! Per-excess prices for two interval certificates. The geometric and
scalar obligations are closed here. Each interval implication still
requires its own local label and reserve witness. -/
namespace E612.Odd.Vary
open Hex (Plan Safe)
open Link (Codes)
set_option maxHeartbeats 18000000

def eight : Plan := ⟨⟨8,100000000,25878393710⟩,40,202,14061,78172521667134240⟩
def prices8 : Tariff :=
  ⟨fun w => ([0, 1654, 2521, 1941, 1425, 1071, 585, 261, 0, 221, 424, 358, 784, 958, 933, 1199, 1305, 1394, 1468, 1525, 1566, 1590, 1598, 1590, 1566, 1525, 1468, 1394, 1305, 1199, 1077, 938, 783, 612, 424, 221] : List ℕ)[w]?.getD 0,
   fun w => ([0, 8, 11041, 9123, 7206, 7251, 3381, 1491, 0, 27291, 26751, 21191, 25791, 25527, 23361, 24308, 23818, 23324, 22839, 22349, 21861, 21369, 20879, 20391, 19903, 19413, 18924, 18433, 17946, 17456, 16968, 16477, 15988, 15499, 15009, 14522] : List ℤ)[w]?.getD 0⟩

theorem safe8 : Safe eight := by decide +kernel
theorem paid8 : Paid eight prices8 := by decide +kernel
theorem enough8 : Enough eight prices8 := by decide +kernel
theorem from8 {r : ℕ} {A R : Codes} (ok : Valid eight prices8 Link.base8.P A R)
    (hr : 14061 ≤ r) : Claim r (8*(3*r-1)) :=
  graph Link.base8 safe8 paid8 enough8 ok hr

def nine : Plan := ⟨⟨9,100000000,37783962540⟩,260,859,103276,309194975284903488⟩
def prices9 : Tariff :=
  ⟨fun w => ([0, 288, 345, 275, 256, 191, 105, 51, 28, 0, 24, 46, 66, 210, 137, 116, 54, 28, 147, 154, 159, 163, 165, 165, 163, 159, 154, 147, 138, 127, 114, 100, 84, 66, 46, 24] : List ℕ)[w]?.getD 0,
   fun w => ([0, 5391, 10572, 9226, 11319, 9973, 5001, 1296, 2271, 0, 17871, 17481, 17091, 28986, 19197, 16051, 11519, 9876, 14881, 14517, 14148, 13808, 13461, 13107, 12749, 12386, 12043, 11696, 11343, 10987, 10628, 10283, 9935, 9583, 9228, 8871] : List ℤ)[w]?.getD 0⟩

theorem safe9 : Safe nine := by decide +kernel
theorem paid9 : Paid nine prices9 := by decide +kernel
theorem enough9 : Enough nine prices9 := by decide +kernel
end E612.Odd.Vary
