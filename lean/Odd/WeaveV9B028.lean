import Odd.WeaveFlex
import Odd.WeaveV9Data
import Odd.WeaveVertex9

namespace E612.Odd.Weave.Rated.U9

set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h597 : Slice (row cfg data) 597 600 :=
  horizontal cfg data 597 3 (by decide +kernel)

theorem lower597 : Slice (lower data) 597 600 :=
  high data 597 3 (by decide +kernel)

theorem h600 : Slice (row cfg data) 600 603 :=
  horizontal cfg data 600 3 (by decide +kernel)

theorem lower600 : Slice (lower data) 600 603 :=
  high data 600 3 (by decide +kernel)

theorem h603 : Slice (row cfg data) 603 606 :=
  horizontal cfg data 603 3 (by decide +kernel)

theorem lower603 : Slice (lower data) 603 606 :=
  high data 603 3 (by decide +kernel)

theorem h606 : Slice (row cfg data) 606 609 :=
  horizontal cfg data 606 3 (by decide +kernel)

theorem lower606 : Slice (lower data) 606 609 :=
  high data 606 3 (by decide +kernel)

theorem h609 : Slice (row cfg data) 609 612 :=
  horizontal cfg data 609 3 (by decide +kernel)

theorem lower609 : Slice (lower data) 609 612 :=
  high data 609 3 (by decide +kernel)

theorem h612 : Slice (row cfg data) 612 615 :=
  horizontal cfg data 612 3 (by decide +kernel)

theorem lower612 : Slice (lower data) 612 615 :=
  high data 612 3 (by decide +kernel)

theorem h615 : Slice (row cfg data) 615 618 :=
  horizontal cfg data 615 3 (by decide +kernel)

theorem lower615 : Slice (lower data) 615 618 :=
  high data 615 3 (by decide +kernel)

theorem h618 : Slice (row cfg data) 618 621 :=
  horizontal cfg data 618 3 (by decide +kernel)

theorem lower618 : Slice (lower data) 618 621 :=
  high data 618 3 (by decide +kernel)

theorem h621 : Slice (row cfg data) 621 624 :=
  horizontal cfg data 621 3 (by decide +kernel)

theorem lower621 : Slice (lower data) 621 624 :=
  high data 621 3 (by decide +kernel)

theorem h624 : Slice (row cfg data) 624 627 :=
  horizontal cfg data 624 3 (by decide +kernel)

theorem lower624 : Slice (lower data) 624 627 :=
  high data 624 3 (by decide +kernel)

end E612.Odd.Weave.Rated.U9
