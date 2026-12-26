import Odd.WeaveFlex
import Odd.WeaveV9Data
import Odd.WeaveVertex9

namespace E612.Odd.Weave.Rated.U9

set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h567 : Slice (row cfg data) 567 570 :=
  horizontal cfg data 567 3 (by decide +kernel)

theorem lower567 : Slice (lower data) 567 570 :=
  high data 567 3 (by decide +kernel)

theorem h570 : Slice (row cfg data) 570 573 :=
  horizontal cfg data 570 3 (by decide +kernel)

theorem lower570 : Slice (lower data) 570 573 :=
  high data 570 3 (by decide +kernel)

theorem h573 : Slice (row cfg data) 573 576 :=
  horizontal cfg data 573 3 (by decide +kernel)

theorem lower573 : Slice (lower data) 573 576 :=
  high data 573 3 (by decide +kernel)

theorem h576 : Slice (row cfg data) 576 579 :=
  horizontal cfg data 576 3 (by decide +kernel)

theorem lower576 : Slice (lower data) 576 579 :=
  high data 576 3 (by decide +kernel)

theorem h579 : Slice (row cfg data) 579 582 :=
  horizontal cfg data 579 3 (by decide +kernel)

theorem lower579 : Slice (lower data) 579 582 :=
  high data 579 3 (by decide +kernel)

theorem h582 : Slice (row cfg data) 582 585 :=
  horizontal cfg data 582 3 (by decide +kernel)

theorem lower582 : Slice (lower data) 582 585 :=
  high data 582 3 (by decide +kernel)

theorem h585 : Slice (row cfg data) 585 588 :=
  horizontal cfg data 585 3 (by decide +kernel)

theorem lower585 : Slice (lower data) 585 588 :=
  high data 585 3 (by decide +kernel)

theorem h588 : Slice (row cfg data) 588 591 :=
  horizontal cfg data 588 3 (by decide +kernel)

theorem lower588 : Slice (lower data) 588 591 :=
  high data 588 3 (by decide +kernel)

theorem h591 : Slice (row cfg data) 591 594 :=
  horizontal cfg data 591 3 (by decide +kernel)

theorem lower591 : Slice (lower data) 591 594 :=
  high data 591 3 (by decide +kernel)

theorem h594 : Slice (row cfg data) 594 597 :=
  horizontal cfg data 594 3 (by decide +kernel)

theorem lower594 : Slice (lower data) 594 597 :=
  high data 594 3 (by decide +kernel)

end E612.Odd.Weave.Rated.U9
