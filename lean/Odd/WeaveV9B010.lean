import Odd.WeaveFlex
import Odd.WeaveV9Data
import Odd.WeaveVertex9

namespace E612.Odd.Weave.Rated.U9

set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h113 : Slice (row cfg data) 113 115 :=
  horizontal cfg data 113 2 (by decide +kernel)

theorem lower113 : Slice (lower data) 113 115 :=
  high data 113 2 (by decide +kernel)

theorem h115 : Slice (row cfg data) 115 117 :=
  horizontal cfg data 115 2 (by decide +kernel)

theorem lower115 : Slice (lower data) 115 117 :=
  high data 115 2 (by decide +kernel)

theorem h117 : Slice (row cfg data) 117 119 :=
  horizontal cfg data 117 2 (by decide +kernel)

theorem lower117 : Slice (lower data) 117 119 :=
  high data 117 2 (by decide +kernel)

theorem h119 : Slice (row cfg data) 119 121 :=
  horizontal cfg data 119 2 (by decide +kernel)

theorem lower119 : Slice (lower data) 119 121 :=
  high data 119 2 (by decide +kernel)

theorem h121 : Slice (row cfg data) 121 123 :=
  horizontal cfg data 121 2 (by decide +kernel)

theorem lower121 : Slice (lower data) 121 123 :=
  high data 121 2 (by decide +kernel)

theorem h123 : Slice (row cfg data) 123 125 :=
  horizontal cfg data 123 2 (by decide +kernel)

theorem lower123 : Slice (lower data) 123 125 :=
  high data 123 2 (by decide +kernel)

theorem h125 : Slice (row cfg data) 125 127 :=
  horizontal cfg data 125 2 (by decide +kernel)

theorem lower125 : Slice (lower data) 125 127 :=
  high data 125 2 (by decide +kernel)

theorem h127 : Slice (row cfg data) 127 129 :=
  horizontal cfg data 127 2 (by decide +kernel)

theorem lower127 : Slice (lower data) 127 129 :=
  high data 127 2 (by decide +kernel)

theorem h129 : Slice (row cfg data) 129 131 :=
  horizontal cfg data 129 2 (by decide +kernel)

theorem lower129 : Slice (lower data) 129 131 :=
  high data 129 2 (by decide +kernel)

end E612.Odd.Weave.Rated.U9
