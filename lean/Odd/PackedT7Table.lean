import Odd.PackedT7Part0
import Odd.PackedT7Part1
import Odd.PackedT7Part2
import Odd.PackedT7Part3
import Odd.PackedT7Part4
import Odd.PackedT7Part5
import Odd.PackedT7Part6
import Odd.PackedT7Part7
import Odd.PackedT7Part8
import Odd.PackedT7Part9
import Odd.PackedT7Part10
import Odd.PackedT7Part11
import Odd.MeshParallel

namespace E612.Odd.PackedT7
open Mesh
set_option maxRecDepth 8192

private theorem startRow : ∀ i : ℕ, i < 0 → Fast.row cert i = true := by omega
private theorem appendRow {n : ℕ} (a : ∀ i : ℕ, i < n → Fast.row cert i = true)
    (b : Fast.row cert n = true) : ∀ i : ℕ, i < n+1 → Fast.row cert i = true :=
  Nat.forall_lt_succ_right.mpr ⟨a,b⟩
theorem verified : Fast.Checked cert :=
  (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow startRow grid0) grid1) grid2) grid3) grid4) grid5) grid6) grid7) grid8) grid9) grid10) grid11) grid12) grid13) grid14) grid15) grid16) grid17) grid18) grid19) grid20) grid21) grid22) grid23) grid24) grid25) grid26) grid27) grid28) grid29) grid30) grid31) grid32) grid33) grid34) grid35) grid36) grid37) grid38) grid39) grid40) grid41) grid42) grid43) grid44) grid45) grid46) grid47) grid48) grid49) grid50) grid51) grid52) grid53) grid54) grid55) grid56) grid57) grid58) grid59) grid60) grid61) grid62) grid63) grid64) grid65) grid66) grid67) grid68) grid69) grid70) grid71) grid72) grid73) grid74) grid75) grid76) grid77) grid78) grid79) grid80) grid81) grid82) grid83) grid84) grid85) grid86) grid87) grid88) grid89) grid90) grid91) grid92) grid93) grid94) grid95) grid96) grid97) grid98) grid99) grid100) grid101) grid102) grid103) grid104) grid105) grid106) grid107) grid108) grid109) grid110) grid111) grid112) grid113) grid114) grid115) grid116) grid117) grid118) grid119) grid120) grid121) grid122) grid123) grid124) grid125) grid126) grid127) grid128) grid129) grid130) grid131) grid132) grid133) grid134) grid135) grid136) grid137) grid138) grid139) grid140) grid141) grid142) grid143) grid144) grid145) grid146) grid147) grid148) grid149) grid150) grid151) grid152) grid153) grid154) grid155) grid156) grid157) grid158) grid159) grid160) grid161) grid162) grid163) grid164) grid165) grid166) grid167) grid168) grid169) grid170) grid171) grid172) grid173) grid174) grid175) grid176) grid177) grid178) grid179) grid180) grid181) grid182) grid183) grid184) grid185) grid186) grid187) grid188) grid189) grid190) grid191) grid192)

theorem tail {r : ℕ} (hr : 3262 ≤ r) : Claim r (7*(3*r-1)) :=
  Mesh.Fast.claim verified (by decide +kernel) (by decide +kernel) hr

end E612.Odd.PackedT7
