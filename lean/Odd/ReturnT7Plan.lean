import Odd.ReturnStep
import Odd.ReturnT7Table

namespace E612.Odd.ReturnT7
open Mesh Mesh.Return

set_option maxHeartbeats 85000000
set_option maxRecDepth 32000
set_option Elab.async false

theorem exits : exitTest cert 11200 := by decide +kernel
theorem returns : entryTest cert 11200 := by decide +kernel

theorem tailRule {r : ℕ} (hr : 279 ≤ r) : Claim r (7*(3*r-1)) :=
  Mesh.Return.sufficient (d:=19) (Fast.sound verified (by decide +kernel) (by decide +kernel))
    exits returns (by decide +kernel) (fun e => False.elim ((by decide +kernel : ¬ params.t+19 < params.cap) e))
    (by decide +kernel) hr

end E612.Odd.ReturnT7
