import Odd.WeaveTransfer
import Odd.WeaveFixed
import Odd.PrismReach

/-! Identify the general verification with the v13 prices. -/
namespace E612.Odd.Weave
open Prism.Reach
set_option maxHeartbeats 12000000

def tariff (ρ : Hex.Plan) : Vary.Tariff := ⟨ρ.s.credit,Link.toll ρ⟩

theorem fits8 : Rated.Fits eight (tariff eight) (fee eight.s) := by decide +kernel
theorem fits9 : Rated.Fits nine (tariff nine) (fee nine.s) := by decide +kernel
theorem sound8 : Rated.Sound (fixed eight.s) := by decide +kernel
theorem sound9 : Rated.Sound (fixed nine.s) := by decide +kernel

theorem check8 {d : Data} (a : Chart Joint.T8.cfg Joint.T8.vals d 0 60)
    (b : Slice (row Joint.T8.cfg d) 0 2848) :
    Reserve.Valid eight Link.base8 (Rated.labels d) (Rated.rooms d) :=
  Rated.certificate (ρ:=eight) (M:=tariff eight) (F:=fee eight.s)
    (T:=Link.base8.P) sound8 fits8 Joint.T8.anchored
    (fixed_chart a) (fixed_rows b) rfl
theorem check9 {d : Data} (a : Chart Joint.T9.cfg Joint.T9.vals d 0 60)
    (b : Slice (row Joint.T9.cfg d) 0 2848) :
    Reserve.Valid nine Link.base9 (Rated.labels d) (Rated.rooms d) :=
  Rated.certificate (ρ:=nine) (M:=tariff nine) (F:=fee nine.s)
    (T:=Link.base9.P) sound9 fits9 Joint.T9.anchored
    (fixed_chart a) (fixed_rows b) rfl
end E612.Odd.Weave
