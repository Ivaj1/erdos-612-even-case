import Odd.WeaveFlex
import Odd.WeaveV9Data
import Odd.WeaveVertex9

namespace E612.Odd.Weave.Rated.U9

set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h151 : Slice (row cfg data) 151 153 :=
  horizontal cfg data 151 2 (by decide +kernel)

theorem lower151 : Slice (lower data) 151 153 :=
  high data 151 2 (by decide +kernel)

theorem h153 : Slice (row cfg data) 153 155 :=
  horizontal cfg data 153 2 (by decide +kernel)

theorem lower153 : Slice (lower data) 153 155 :=
  high data 153 2 (by decide +kernel)

theorem h155 : Slice (row cfg data) 155 157 :=
  horizontal cfg data 155 2 (by decide +kernel)

theorem lower155 : Slice (lower data) 155 157 :=
  high data 155 2 (by decide +kernel)

theorem h157 : Slice (row cfg data) 157 159 :=
  horizontal cfg data 157 2 (by decide +kernel)

theorem lower157 : Slice (lower data) 157 159 :=
  high data 157 2 (by decide +kernel)

theorem h159 : Slice (row cfg data) 159 161 :=
  horizontal cfg data 159 2 (by decide +kernel)

theorem lower159 : Slice (lower data) 159 161 :=
  high data 159 2 (by decide +kernel)

theorem h161 : Slice (row cfg data) 161 163 :=
  horizontal cfg data 161 2 (by decide +kernel)

theorem lower161 : Slice (lower data) 161 163 :=
  high data 161 2 (by decide +kernel)

theorem h163 : Slice (row cfg data) 163 165 :=
  horizontal cfg data 163 2 (by decide +kernel)

theorem lower163 : Slice (lower data) 163 165 :=
  high data 163 2 (by decide +kernel)

theorem h165 : Slice (row cfg data) 165 167 :=
  horizontal cfg data 165 2 (by decide +kernel)

theorem lower165 : Slice (lower data) 165 167 :=
  high data 165 2 (by decide +kernel)

theorem h167 : Slice (row cfg data) 167 169 :=
  horizontal cfg data 167 2 (by decide +kernel)

theorem lower167 : Slice (lower data) 167 169 :=
  high data 167 2 (by decide +kernel)

theorem h169 : Slice (row cfg data) 169 171 :=
  horizontal cfg data 169 2 (by decide +kernel)

theorem lower169 : Slice (lower data) 169 171 :=
  high data 169 2 (by decide +kernel)

theorem h171 : Slice (row cfg data) 171 173 :=
  horizontal cfg data 171 2 (by decide +kernel)

theorem lower171 : Slice (lower data) 171 173 :=
  high data 171 2 (by decide +kernel)

end E612.Odd.Weave.Rated.U9
