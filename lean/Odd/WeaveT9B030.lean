import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h660 : Slice (row cfg data) 660 664 :=
  horizontal cfg data 660 4 (by decide +kernel)

theorem h664 : Slice (row cfg data) 664 668 :=
  horizontal cfg data 664 4 (by decide +kernel)

theorem h668 : Slice (row cfg data) 668 672 :=
  horizontal cfg data 668 4 (by decide +kernel)

theorem h672 : Slice (row cfg data) 672 676 :=
  horizontal cfg data 672 4 (by decide +kernel)

theorem h676 : Slice (row cfg data) 676 680 :=
  horizontal cfg data 676 4 (by decide +kernel)

theorem h680 : Slice (row cfg data) 680 684 :=
  horizontal cfg data 680 4 (by decide +kernel)

theorem h684 : Slice (row cfg data) 684 688 :=
  horizontal cfg data 684 4 (by decide +kernel)

theorem h688 : Slice (row cfg data) 688 692 :=
  horizontal cfg data 688 4 (by decide +kernel)

theorem h692 : Slice (row cfg data) 692 696 :=
  horizontal cfg data 692 4 (by decide +kernel)

end E612.Odd.Weave.T9
