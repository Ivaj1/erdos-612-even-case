import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h776 : Slice (row cfg data) 776 781 :=
  horizontal cfg data 776 5 (by decide +kernel)

theorem h781 : Slice (row cfg data) 781 786 :=
  horizontal cfg data 781 5 (by decide +kernel)

theorem h786 : Slice (row cfg data) 786 791 :=
  horizontal cfg data 786 5 (by decide +kernel)

theorem h791 : Slice (row cfg data) 791 796 :=
  horizontal cfg data 791 5 (by decide +kernel)

theorem h796 : Slice (row cfg data) 796 801 :=
  horizontal cfg data 796 5 (by decide +kernel)

theorem h801 : Slice (row cfg data) 801 806 :=
  horizontal cfg data 801 5 (by decide +kernel)

theorem h806 : Slice (row cfg data) 806 811 :=
  horizontal cfg data 806 5 (by decide +kernel)

theorem h811 : Slice (row cfg data) 811 816 :=
  horizontal cfg data 811 5 (by decide +kernel)

theorem h816 : Slice (row cfg data) 816 821 :=
  horizontal cfg data 816 5 (by decide +kernel)

end E612.Odd.Weave.T9
