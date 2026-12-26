import Odd.WeaveBound
import Odd.WeaveHeights
import Odd.WeaveIntervals
import Odd.WeavePrices
import Odd.WeaveV8Table
import Odd.WeaveV9Table

/-! New intervals. The modified surface for nine also needs a
separate lower bound for every slope. -/
namespace E612.Odd.Weave
open Rated (labels rooms)

theorem covered8 : Vary.Valid Vary.eight Vary.prices8 Link.base8.P
    (labels Rated.U8.data) (rooms Rated.U8.data) :=
  Rated.check8 Rated.U8.geometry_ok Rated.U8.rows_ok

theorem covered9 : Vary.Valid Vary.nine Vary.prices9 (Adaptive.plane Rated.U9.vals)
    (labels Rated.U9.data) (rooms Rated.U9.data) :=
  Rated.check9 Rated.U9.geometry_ok Rated.U9.rows_ok

theorem interval8 {r : ℕ} (hr : 14061 ≤ r) : Claim r (8*(3*r-1)) :=
  Vary.from8 covered8 hr

theorem interval9 {r : ℕ} (hr : 103276 ≤ r) : Claim r (9*(3*r-1)) :=
  Rated.graph Vary.safe9 Vary.paid9 Vary.enough9
    (F:=Rated.U9.cfg.fee) Rated.sized9 Rated.priced9 Rated.U9.anchored
    Rated.U9.geometry_ok Rated.U9.rows_ok Rated.U9.lower_ok hr

/-- Even allowing other prices, the new surface cannot certify all ranks. -/
theorem price_floor {ρ : Hex.Plan} {M : Vary.Tariff} {A R : Link.Codes}
    (ht : ρ.s.t = 9) (hp : Hex.Safe ρ) (paid : Vary.Paid ρ M) (en : Vary.Enough ρ M)
    (ok : Vary.Valid ρ M (Adaptive.plane Rated.U9.vals) A R) : 72781 ≤ ρ.rank :=
  Vary.Shift.rank_floor
    (Rated.all_slopes Rated.sized9 Rated.U9.anchored Rated.U9.geometry_ok
      Rated.U9.rows_ok Rated.U9.lower_ok) ht hp paid en ok

end E612.Odd.Weave
