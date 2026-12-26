import Odd.RimPad
import Odd.VaryPlans

namespace E612.Odd.Rim
set_option maxHeartbeats 18000000

def eight := {Vary.eight with rank := 11433, offset := 145}
def nine := {Vary.nine with rank := 99981, offset := 808}
def p8 : Pad := ⟨356000,711488,34900⟩
def p9 : Pad := ⟨411500,792954,36150⟩

theorem safe8 : Safe eight := by decide +kernel
theorem safe9 : Safe nine := by decide +kernel
theorem fits8 : FitsPad eight Vary.prices8 p8 := by decide +kernel
theorem fits9 : FitsPad nine Vary.prices9 p9 := by decide +kernel

end E612.Odd.Rim
