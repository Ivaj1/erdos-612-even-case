import Odd.WeaveFlex
import Odd.WeaveV8Data
import Odd.JointT8Vertices

namespace E612.Odd.Weave.Rated.U8
open Joint.T8 (vals)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h613 : Slice (row cfg data) 613 616 :=
  horizontal cfg data 613 3 (by decide +kernel)

theorem h616 : Slice (row cfg data) 616 619 :=
  horizontal cfg data 616 3 (by decide +kernel)

theorem h619 : Slice (row cfg data) 619 622 :=
  horizontal cfg data 619 3 (by decide +kernel)

theorem h622 : Slice (row cfg data) 622 625 :=
  horizontal cfg data 622 3 (by decide +kernel)

theorem h625 : Slice (row cfg data) 625 629 :=
  horizontal cfg data 625 4 (by decide +kernel)

theorem h629 : Slice (row cfg data) 629 633 :=
  horizontal cfg data 629 4 (by decide +kernel)

theorem h633 : Slice (row cfg data) 633 637 :=
  horizontal cfg data 633 4 (by decide +kernel)

theorem h637 : Slice (row cfg data) 637 641 :=
  horizontal cfg data 637 4 (by decide +kernel)

theorem h641 : Slice (row cfg data) 641 645 :=
  horizontal cfg data 641 4 (by decide +kernel)

theorem h645 : Slice (row cfg data) 645 649 :=
  horizontal cfg data 645 4 (by decide +kernel)

end E612.Odd.Weave.Rated.U8
