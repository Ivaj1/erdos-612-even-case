import Odd.WeaveFlex
import Odd.WeaveV9Data
import Odd.WeaveVertex9

namespace E612.Odd.Weave.Rated.U9

set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h627 : Slice (row cfg data) 627 630 :=
  horizontal cfg data 627 3 (by decide +kernel)

theorem lower627 : Slice (lower data) 627 630 :=
  high data 627 3 (by decide +kernel)

theorem h630 : Slice (row cfg data) 630 633 :=
  horizontal cfg data 630 3 (by decide +kernel)

theorem lower630 : Slice (lower data) 630 633 :=
  high data 630 3 (by decide +kernel)

theorem h633 : Slice (row cfg data) 633 636 :=
  horizontal cfg data 633 3 (by decide +kernel)

theorem lower633 : Slice (lower data) 633 636 :=
  high data 633 3 (by decide +kernel)

theorem h636 : Slice (row cfg data) 636 639 :=
  horizontal cfg data 636 3 (by decide +kernel)

theorem lower636 : Slice (lower data) 636 639 :=
  high data 636 3 (by decide +kernel)

theorem h639 : Slice (row cfg data) 639 642 :=
  horizontal cfg data 639 3 (by decide +kernel)

theorem lower639 : Slice (lower data) 639 642 :=
  high data 639 3 (by decide +kernel)

theorem h642 : Slice (row cfg data) 642 645 :=
  horizontal cfg data 642 3 (by decide +kernel)

theorem lower642 : Slice (lower data) 642 645 :=
  high data 642 3 (by decide +kernel)

theorem h645 : Slice (row cfg data) 645 648 :=
  horizontal cfg data 645 3 (by decide +kernel)

theorem lower645 : Slice (lower data) 645 648 :=
  high data 645 3 (by decide +kernel)

theorem h648 : Slice (row cfg data) 648 652 :=
  horizontal cfg data 648 4 (by decide +kernel)

theorem lower648 : Slice (lower data) 648 652 :=
  high data 648 4 (by decide +kernel)

theorem h652 : Slice (row cfg data) 652 656 :=
  horizontal cfg data 652 4 (by decide +kernel)

theorem lower652 : Slice (lower data) 652 656 :=
  high data 652 4 (by decide +kernel)

theorem h656 : Slice (row cfg data) 656 660 :=
  horizontal cfg data 656 4 (by decide +kernel)

theorem lower656 : Slice (lower data) 656 660 :=
  high data 656 4 (by decide +kernel)

end E612.Odd.Weave.Rated.U9
