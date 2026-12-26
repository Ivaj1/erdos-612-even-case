import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h649 : Slice (row cfg data) 649 653 :=
  horizontal cfg data 649 4 (by decide +kernel)

theorem h653 : Slice (row cfg data) 653 657 :=
  horizontal cfg data 653 4 (by decide +kernel)

theorem h657 : Slice (row cfg data) 657 661 :=
  horizontal cfg data 657 4 (by decide +kernel)

theorem h661 : Slice (row cfg data) 661 665 :=
  horizontal cfg data 661 4 (by decide +kernel)

theorem h665 : Slice (row cfg data) 665 669 :=
  horizontal cfg data 665 4 (by decide +kernel)

theorem h669 : Slice (row cfg data) 669 673 :=
  horizontal cfg data 669 4 (by decide +kernel)

theorem h673 : Slice (row cfg data) 673 677 :=
  horizontal cfg data 673 4 (by decide +kernel)

theorem h677 : Slice (row cfg data) 677 681 :=
  horizontal cfg data 677 4 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
