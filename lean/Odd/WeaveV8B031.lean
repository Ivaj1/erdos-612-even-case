import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h753 : Slice (row cfg data) 753 757 :=
  horizontal cfg data 753 4 (by decide +kernel)

theorem h757 : Slice (row cfg data) 757 761 :=
  horizontal cfg data 757 4 (by decide +kernel)

theorem h761 : Slice (row cfg data) 761 765 :=
  horizontal cfg data 761 4 (by decide +kernel)

theorem h765 : Slice (row cfg data) 765 769 :=
  horizontal cfg data 765 4 (by decide +kernel)

theorem h769 : Slice (row cfg data) 769 773 :=
  horizontal cfg data 769 4 (by decide +kernel)

theorem h773 : Slice (row cfg data) 773 777 :=
  horizontal cfg data 773 4 (by decide +kernel)

theorem h777 : Slice (row cfg data) 777 782 :=
  horizontal cfg data 777 5 (by decide +kernel)

theorem h782 : Slice (row cfg data) 782 787 :=
  horizontal cfg data 782 5 (by decide +kernel)

theorem h787 : Slice (row cfg data) 787 792 :=
  horizontal cfg data 787 5 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
