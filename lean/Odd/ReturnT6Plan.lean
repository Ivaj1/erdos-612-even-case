import Odd.ReturnStep
import Odd.ReturnT6Table
import Odd.ReturnT6Reach

namespace E612.Odd.ReturnT6
open Mesh Mesh.Return

set_option maxHeartbeats 85000000
set_option maxRecDepth 32000
set_option Elab.async false

theorem exits : exitTest cert 10062 := by decide +kernel
theorem returns : entryTest cert 10062 := by decide +kernel

theorem tailRule {r : ℕ} (hr : 81 ≤ r) : Claim r (6*(3*r-1)) :=
  Mesh.Return.sufficient (d:=9) (Fast.sound verified (by decide +kernel) (by decide +kernel))
    exits returns (by decide +kernel) (fun _ => wide)
    (by decide +kernel) hr

end E612.Odd.ReturnT6
