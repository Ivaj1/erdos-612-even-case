import Odd.SlabData
namespace E612.Odd.Cross.Strip.Slab
set_option Elab.async false
set_option maxHeartbeats 4000000
theorem axes193 : g193.axes 195 = true := by decide +kernel
theorem valid193 : g193.valid 195 = true := by decide +kernel
theorem walls193 : g193.walls 193 195 = true := by decide +kernel
theorem grad193 : g193.grad 193 195 = true := by decide +kernel
end E612.Odd.Cross.Strip.Slab
