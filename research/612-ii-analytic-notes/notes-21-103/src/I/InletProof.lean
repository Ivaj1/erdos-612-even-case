import InletSum
namespace E612.Inlet
open Endpoint Harbor
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {r L x y z R i j k T p q w A D : Int}

theorem sample17 : 2*reserve 9 17 210 4<4 ∧ 4<2*directed 9 17 210 4 := by decide +kernel
theorem sample20 : 2*reserve 9 20 247 3<25 ∧ 25<2*directed 9 20 247 3 := by decide +kernel
end E612.Inlet
