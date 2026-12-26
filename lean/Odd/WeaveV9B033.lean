import Odd.WeaveFlex
import Odd.WeaveV9Data
import Odd.WeaveVertex9

namespace E612.Odd.Weave.Rated.U9

set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false

theorem h776 : Slice (row cfg data) 776 781 :=
  horizontal cfg data 776 5 (by decide +kernel)

theorem lower776 : Slice (lower data) 776 781 :=
  high data 776 5 (by decide +kernel)

theorem h781 : Slice (row cfg data) 781 786 :=
  horizontal cfg data 781 5 (by decide +kernel)

theorem lower781 : Slice (lower data) 781 786 :=
  high data 781 5 (by decide +kernel)

theorem h786 : Slice (row cfg data) 786 791 :=
  horizontal cfg data 786 5 (by decide +kernel)

theorem lower786 : Slice (lower data) 786 791 :=
  high data 786 5 (by decide +kernel)

theorem h791 : Slice (row cfg data) 791 796 :=
  horizontal cfg data 791 5 (by decide +kernel)

theorem lower791 : Slice (lower data) 791 796 :=
  high data 791 5 (by decide +kernel)

theorem h796 : Slice (row cfg data) 796 801 :=
  horizontal cfg data 796 5 (by decide +kernel)

theorem lower796 : Slice (lower data) 796 801 :=
  high data 796 5 (by decide +kernel)

theorem h801 : Slice (row cfg data) 801 806 :=
  horizontal cfg data 801 5 (by decide +kernel)

theorem lower801 : Slice (lower data) 801 806 :=
  high data 801 5 (by decide +kernel)

theorem h806 : Slice (row cfg data) 806 811 :=
  horizontal cfg data 806 5 (by decide +kernel)

theorem lower806 : Slice (lower data) 806 811 :=
  high data 806 5 (by decide +kernel)

theorem h811 : Slice (row cfg data) 811 816 :=
  horizontal cfg data 811 5 (by decide +kernel)

theorem lower811 : Slice (lower data) 811 816 :=
  high data 811 5 (by decide +kernel)

theorem h816 : Slice (row cfg data) 816 821 :=
  horizontal cfg data 816 5 (by decide +kernel)

theorem lower816 : Slice (lower data) 816 821 :=
  high data 816 5 (by decide +kernel)

end E612.Odd.Weave.Rated.U9
