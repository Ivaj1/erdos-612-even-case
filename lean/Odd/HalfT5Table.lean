import Odd.HalfT5Part0
import Odd.HalfT5Part1
import Odd.HalfBound

namespace E612.Odd.HalfT5
open Mesh
set_option maxRecDepth 8192

private theorem startRow : ∀ i : ℕ, i < 0 → Fast.row cert i = true := by omega
private theorem appendRow {n : ℕ} (a : ∀ i : ℕ, i < n → Fast.row cert i = true)
    (b : Fast.row cert n = true) : ∀ i : ℕ, i < n+1 → Fast.row cert i = true :=
  Nat.forall_lt_succ_right.mpr ⟨a,b⟩
theorem verified : Fast.Checked cert :=
  (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow startRow grid0) grid1) grid2) grid3) grid4) grid5) grid6) grid7) grid8) grid9) grid10) grid11) grid12) grid13) grid14) grid15) grid16) grid17) grid18) grid19) grid20) grid21) grid22) grid23) grid24) grid25) grid26) grid27) grid28) grid29) grid30) grid31) grid32) grid33) grid34) grid35) grid36) grid37) grid38) grid39) grid40) grid41) grid42) grid43) grid44) grid45) grid46) grid47) grid48) grid49) grid50) grid51) grid52) grid53) grid54) grid55) grid56) grid57) grid58) grid59) grid60) grid61) grid62) grid63) grid64) grid65) grid66) grid67) grid68) grid69) grid70) grid71) grid72) grid73) grid74) grid75) grid76) grid77) grid78) grid79) grid80) grid81) grid82) grid83) grid84) grid85) grid86) grid87) grid88) grid89) grid90)

theorem tail {r : ℕ} (hr : 157 ≤ r) : Claim r (5*(3*r-1)) :=
  Mesh.Half.claim verified (by decide +kernel) (by decide +kernel) hr

end E612.Odd.HalfT5
