import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem g36_0 : Slice (root cfg vals data 36) 0 70 :=
  geometry cfg vals data 36 0 70 (by decide +kernel)

theorem g37_0 : Slice (root cfg vals data 37) 0 67 :=
  geometry cfg vals data 37 0 67 (by decide +kernel)

theorem g38_0 : Slice (root cfg vals data 38) 0 64 :=
  geometry cfg vals data 38 0 64 (by decide +kernel)

theorem g39_0 : Slice (root cfg vals data 39) 0 61 :=
  geometry cfg vals data 39 0 61 (by decide +kernel)

theorem g40_0 : Slice (root cfg vals data 40) 0 58 :=
  geometry cfg vals data 40 0 58 (by decide +kernel)

theorem g41_0 : Slice (root cfg vals data 41) 0 55 :=
  geometry cfg vals data 41 0 55 (by decide +kernel)

theorem g42_0 : Slice (root cfg vals data 42) 0 52 :=
  geometry cfg vals data 42 0 52 (by decide +kernel)

theorem g43_0 : Slice (root cfg vals data 43) 0 49 :=
  geometry cfg vals data 43 0 49 (by decide +kernel)

theorem g44_0 : Slice (root cfg vals data 44) 0 46 :=
  geometry cfg vals data 44 0 46 (by decide +kernel)

theorem g45_0 : Slice (root cfg vals data 45) 0 43 :=
  geometry cfg vals data 45 0 43 (by decide +kernel)

theorem g46_0 : Slice (root cfg vals data 46) 0 40 :=
  geometry cfg vals data 46 0 40 (by decide +kernel)

theorem g47_0 : Slice (root cfg vals data 47) 0 37 :=
  geometry cfg vals data 47 0 37 (by decide +kernel)

theorem g48_0 : Slice (root cfg vals data 48) 0 34 :=
  geometry cfg vals data 48 0 34 (by decide +kernel)

theorem g49_0 : Slice (root cfg vals data 49) 0 31 :=
  geometry cfg vals data 49 0 31 (by decide +kernel)

theorem g50_0 : Slice (root cfg vals data 50) 0 28 :=
  geometry cfg vals data 50 0 28 (by decide +kernel)

end E612.Odd.Weave.T9
