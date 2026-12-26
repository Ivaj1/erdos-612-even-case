import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h681 : Slice (row cfg data) 681 685 :=
  horizontal cfg data 681 4 (by decide +kernel)

theorem h685 : Slice (row cfg data) 685 689 :=
  horizontal cfg data 685 4 (by decide +kernel)

theorem h689 : Slice (row cfg data) 689 693 :=
  horizontal cfg data 689 4 (by decide +kernel)

theorem h693 : Slice (row cfg data) 693 697 :=
  horizontal cfg data 693 4 (by decide +kernel)

theorem h697 : Slice (row cfg data) 697 701 :=
  horizontal cfg data 697 4 (by decide +kernel)

theorem h701 : Slice (row cfg data) 701 705 :=
  horizontal cfg data 701 4 (by decide +kernel)

theorem h705 : Slice (row cfg data) 705 709 :=
  horizontal cfg data 705 4 (by decide +kernel)

theorem h709 : Slice (row cfg data) 709 713 :=
  horizontal cfg data 709 4 (by decide +kernel)

theorem h713 : Slice (row cfg data) 713 717 :=
  horizontal cfg data 713 4 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
