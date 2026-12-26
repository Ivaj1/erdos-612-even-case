import Odd.WeaveVertex9
import Odd.WeaveTransfer
import Odd.WeaveV8Data
import Odd.WeaveV9Data
import Odd.VaryPlans

/-! The rates are ordinary natural numbers on the checking side. Both
tariffs in the graph argument use signed tolls. Check their agreement. -/
namespace E612.Odd.Weave.Rated
open Vary (eight nine prices8 prices9)
set_option maxHeartbeats 15000000

theorem priced8 : Fits eight prices8 U8.cfg.fee := by decide +kernel
theorem priced9 : Fits nine prices9 U9.cfg.fee := by decide +kernel
theorem sized8 : Sound U8.cfg := by decide +kernel
theorem sized9 : Sound U9.cfg := by decide +kernel

theorem check8 (a : Chart U8.cfg Joint.T8.vals U8.data 0 60)
    (b : Slice (row U8.cfg U8.data) 0 2848) :
    Vary.Valid eight prices8 Link.base8.P (labels U8.data) (rooms U8.data) :=
  certificate (ρ:=eight) (M:=prices8) (F:=U8.cfg.fee) (T:=Link.base8.P)
    sized8 priced8 Joint.T8.anchored a b rfl

theorem check9 (a : Chart U9.cfg U9.vals U9.data 0 60)
    (b : Slice (row U9.cfg U9.data) 0 2848) :
    Vary.Valid nine prices9 (Adaptive.plane U9.vals) (labels U9.data) (rooms U9.data) :=
  certificate (ρ:=nine) (M:=prices9) (F:=U9.cfg.fee) (T:=(Adaptive.plane U9.vals))
    sized9 priced9 U9.anchored a b rfl

end E612.Odd.Weave.Rated
