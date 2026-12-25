import Odd.HalfT6Table
import Odd.HalfT6Reach
import Odd.HalfEdge

namespace E612.Odd.HalfT6
open Mesh Mesh.Half
set_option maxHeartbeats 16000000
set_option maxRecDepth 10000

theorem boundary : border (reuse cert 140 19) := by decide +kernel

theorem longer : Far (reuse cert 140 19) := by
  intro r w hr hw high j l b u hj hj' hl hl' hu hu' lo hi
  have h : Sound cert := Fast.sound verified (by decide +kernel) (by decide)
  have grid : cert.GridOK := h.grid
  have ok : params.Regular := by unfold Params.Regular; decide +kernel
  have extra : (15:ℤ) ≤ (w:ℤ)-params.t := by
    change 140 ≤ r at hr
    change 9*(6:ℤ)*r+3*19 < 3*(172:ℤ)*(w-(6:ℤ)) at high
    change 15 ≤ (w:ℤ)-6
    omega
  exact (along (T:=cert) wide grid ok hj hj' hl hl' hu hu' lo hi).trans
    (mul_le_mul_of_nonneg_right extra
      ((Int.natCast_nonneg params.low).trans (grid.gradient ok j b)))

theorem reduced {r : ℕ} (hr : 140 ≤ r) : Claim r (6*(3*r-1)) :=
  earlier verified (by decide +kernel) (by decide +kernel) (r:=140) (h:=19)
    (by decide +kernel) longer (by decide) (by decide +kernel) hr boundary

end E612.Odd.HalfT6
