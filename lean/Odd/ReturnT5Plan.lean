import Odd.ReturnStep
import Odd.ReturnT5Table
import Odd.ReturnT5Reach
import Odd.DilateBlock

namespace E612.Odd.ReturnT5
open Mesh Mesh.Return

set_option maxHeartbeats 85000000
set_option maxRecDepth 32000
set_option Elab.async false

theorem exits : exitTest cert 3900 := by decide +kernel
theorem returns : entryTest cert 3900 := by decide +kernel

theorem tailRule {r : ℕ} (hr : 40 ≤ r) : Claim r (5*(3*r-1)) :=
  Mesh.Return.sufficient (d:=7) (Fast.sound verified (by decide +kernel) (by decide +kernel))
    exits returns (by decide +kernel) (fun _ => wide)
    (by decide +kernel) hr

theorem from18 {r : ℕ} (hr : 18 ≤ r) : Claim r (5*(3*r-1)) := by
  rcases lt_or_ge r 40 with h|h
  · exact Table.Dilate.block hr h
  · exact tailRule h

end E612.Odd.ReturnT5
