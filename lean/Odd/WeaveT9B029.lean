import Odd.WeaveSegment
import Odd.WeaveT9Data
import Odd.JointT9Vertices

namespace E612.Odd.Weave.T9
open Joint.T9
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h627 : Slice (row cfg data) 627 630 :=
  horizontal cfg data 627 3 (by decide +kernel)

theorem h630 : Slice (row cfg data) 630 633 :=
  horizontal cfg data 630 3 (by decide +kernel)

theorem h633 : Slice (row cfg data) 633 636 :=
  horizontal cfg data 633 3 (by decide +kernel)

theorem h636 : Slice (row cfg data) 636 639 :=
  horizontal cfg data 636 3 (by decide +kernel)

theorem h639 : Slice (row cfg data) 639 642 :=
  horizontal cfg data 639 3 (by decide +kernel)

theorem h642 : Slice (row cfg data) 642 645 :=
  horizontal cfg data 642 3 (by decide +kernel)

theorem h645 : Slice (row cfg data) 645 648 :=
  horizontal cfg data 645 3 (by decide +kernel)

theorem h648 : Slice (row cfg data) 648 652 :=
  horizontal cfg data 648 4 (by decide +kernel)

theorem h652 : Slice (row cfg data) 652 656 :=
  horizontal cfg data 652 4 (by decide +kernel)

theorem h656 : Slice (row cfg data) 656 660 :=
  horizontal cfg data 656 4 (by decide +kernel)

end E612.Odd.Weave.T9
