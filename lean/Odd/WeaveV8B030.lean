import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h717 : Slice (row cfg data) 717 721 :=
  horizontal cfg data 717 4 (by decide +kernel)

theorem h721 : Slice (row cfg data) 721 725 :=
  horizontal cfg data 721 4 (by decide +kernel)

theorem h725 : Slice (row cfg data) 725 729 :=
  horizontal cfg data 725 4 (by decide +kernel)

theorem h729 : Slice (row cfg data) 729 733 :=
  horizontal cfg data 729 4 (by decide +kernel)

theorem h733 : Slice (row cfg data) 733 737 :=
  horizontal cfg data 733 4 (by decide +kernel)

theorem h737 : Slice (row cfg data) 737 741 :=
  horizontal cfg data 737 4 (by decide +kernel)

theorem h741 : Slice (row cfg data) 741 745 :=
  horizontal cfg data 741 4 (by decide +kernel)

theorem h745 : Slice (row cfg data) 745 749 :=
  horizontal cfg data 745 4 (by decide +kernel)

theorem h749 : Slice (row cfg data) 749 753 :=
  horizontal cfg data 749 4 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
