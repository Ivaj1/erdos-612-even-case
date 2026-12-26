import Odd.RimClaim
import Odd.RimData8
import Odd.RimData9
import Odd.WeaveCovered

/-! Reuse the two large proofs verbatim. The data never depend on the
rank or translation offset once the new gate tests hold. -/
namespace E612.Odd.Rim
open Weave Adaptive
open Rated (labels rooms)
set_option maxHeartbeats 4000000

theorem interval8 {r : ℕ} (hr : 11433 ≤ r) : Claim r (8*(3*r-1)) := by
  have ok : Vary.Valid eight Vary.prices8 Link.base8.P (labels Rated.U8.data)
      (rooms Rated.U8.data) := covered8
  have en : Vary.Enough eight Vary.prices8 := Vary.enough8
  exact verified safe8 Vary.paid8 (Vary.replace Link.base8 en ok)
    (Vary.funded Link.base8 en ok) fits8
      (check (ρ:=eight) (by decide) rfl row8 floor8) hr

theorem interval9 {r : ℕ} (hr : 99981 ≤ r) : Claim r (9*(3*r-1)) := by
  have ok : Vary.Valid nine Vary.prices9 (plane Rated.U9.vals) (labels Rated.U9.data)
      (rooms Rated.U9.data) := covered9
  have en : Vary.Enough nine Vary.prices9 := Vary.enough9
  let T : Joint.Sheet nine.s :=
    { P := plane Rated.U9.vals
      G := Link.read nine (labels Rated.U9.data)
      P_bounds := plane_limits _
      cyclic := cycle _
      slope := Rated.all_slopes Rated.sized9 Rated.U9.anchored Rated.U9.geometry_ok
        Rated.U9.rows_ok Rated.U9.lower_ok
      G_bounds := by
        intros
        unfold Link.read
        exact ⟨by positivity, by exact_mod_cast min_le_left _ _⟩
      transfer := by
        intro j l u w hj hj' hl hl' hu hu' hw hw' adm
        have t := (Vary.active ok hj hj' hl hl' hu hu' hw hw' adm).1
        have b : nine.s.credit w ≤ Vary.prices9.credit w := en ⟨w,hw'⟩ hw
        dsimp only at t
        omega }
  exact verified safe9 Vary.paid9 (Vary.replace T en ok)
    (Vary.funded T en ok) fits9 (check (ρ:=nine) (by decide) rfl row9 floor9) hr

end E612.Odd.Rim
