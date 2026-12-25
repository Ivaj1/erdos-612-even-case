import Odd.LipStep
import Odd.HalfT5Table
import Odd.HalfT6Edge
import Odd.HalfT7Table

namespace E612.Odd.Mesh.Lip
open Half
set_option maxHeartbeats 45000000
set_option maxRecDepth 16000

theorem earlier {p : Params} {T : Data p} {r h s : ℕ}
    (ok : Fast.Checked T) (orig : Half.Ready p) (fits : Fast.Fits p)
    (geo : Geometry (changeAt p r h)) (wide : Far (reuse T r h)) (pos : 0 < h)
    (ratio : p.rank*h ≤ r*p.h) (hr : r ≤ s) (bd : test (reuse T r h)) :
    Claim s (p.t*(3*s-1)) :=
  sufficient (p:=changeAt p r h) (T:=reuse T r h)
    (reuse_sound (h:=h) (r:=r) orig.1.1 (Fast.sound ok fits (by have := orig.1.2.1;omega))
    pos ratio) bd wide geo hr

open HalfT5 in
theorem five {r : ℕ} (hr : 99 ≤ r) : Claim r (5*(3*r-1)) :=
  earlier verified (by decide +kernel) (by decide +kernel) (r:=99) (h:=10)
    (by decide +kernel) (short_enough _ (by decide +kernel)) (by decide)
    (by decide +kernel) hr (by decide +kernel)

open HalfT6 in
theorem far6 : Far (reuse cert 134 13) := by
  intro r w hr hw high j l b u hj hj' hl hl' hu hu' lo hi
  have h : Sound cert := Fast.sound verified (by decide +kernel) (by decide)
  have grid : cert.GridOK := h.grid
  have ok : params.Regular := by unfold Params.Regular; decide +kernel
  have extra : (15:ℤ) ≤ (w:ℤ)-params.t := by
    change 134 ≤ r at hr
    change 9*(6:ℤ)*r+3*13 < 3*(172:ℤ)*(w-(6:ℤ)) at high
    change 15 ≤ (w:ℤ)-6
    omega
  exact (along (T:=cert) wide grid ok hj hj' hl hl' hu hu' lo hi).trans
    (mul_le_mul_of_nonneg_right extra
      ((Int.natCast_nonneg params.low).trans (grid.gradient ok j b)))

open HalfT6 in
theorem six {r : ℕ} (hr : 134 ≤ r) : Claim r (6*(3*r-1)) :=
  earlier verified (by decide +kernel) (by decide +kernel) (r:=134) (h:=13)
    (by decide +kernel) far6 (by decide) (by decide +kernel) hr (by decide +kernel)

open HalfT7 in
theorem seven {r : ℕ} (hr : 518 ≤ r) : Claim r (7*(3*r-1)) :=
  earlier verified (by decide +kernel) (by decide +kernel) (r:=518) (h:=13)
    (by decide +kernel) (short_enough _ (by decide +kernel)) (by decide)
    (by decide +kernel) hr (by decide +kernel)

end E612.Odd.Mesh.Lip
