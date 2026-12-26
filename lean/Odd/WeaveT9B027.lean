import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h567 : Slice (row cfg data) 567 570 :=
  horizontal cfg data 567 3 (by decide +kernel)

theorem h570 : Slice (row cfg data) 570 573 :=
  horizontal cfg data 570 3 (by decide +kernel)

theorem h573 : Slice (row cfg data) 573 576 :=
  horizontal cfg data 573 3 (by decide +kernel)

theorem h576 : Slice (row cfg data) 576 579 :=
  horizontal cfg data 576 3 (by decide +kernel)

theorem h579 : Slice (row cfg data) 579 582 :=
  horizontal cfg data 579 3 (by decide +kernel)

theorem h582 : Slice (row cfg data) 582 585 :=
  horizontal cfg data 582 3 (by decide +kernel)

theorem h585 : Slice (row cfg data) 585 588 :=
  horizontal cfg data 585 3 (by decide +kernel)

theorem h588 : Slice (row cfg data) 588 591 :=
  horizontal cfg data 588 3 (by decide +kernel)

theorem h591 : Slice (row cfg data) 591 594 :=
  horizontal cfg data 591 3 (by decide +kernel)

theorem h594 : Slice (row cfg data) 594 597 :=
  horizontal cfg data 594 3 (by decide +kernel)

end E612.Odd.Weave.T9
