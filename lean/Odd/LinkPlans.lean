import Odd.LinkClaim
import Odd.JointT8Vertices
import Odd.JointT9Vertices

namespace E612.Odd.Link
open Hex (Plan Safe)
set_option maxHeartbeats 18000000

def eight : Plan := ⟨Joint.T8.cfg,88,346,25255,378353193294807840⟩
def nine : Plan := ⟨Joint.T9.cfg,590,1849,227878,1592169964463926848⟩

theorem safe8 : Safe eight := by decide +kernel
theorem safe9 : Safe nine := by decide +kernel
theorem paid8 : Funded eight := by decide +kernel
theorem paid9 : Funded nine := by decide +kernel

end E612.Odd.Link
