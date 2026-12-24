import Odd.StillT8Part0
import Odd.StillT8Part1
import Odd.StillT8Part2
import Odd.StillT8Part3
import Odd.StillT8Part4
import Odd.StillT8Part5
import Odd.StillT8Part6
import Odd.StillT8Part7
import Odd.StillT8Part8
import Odd.StillT8Part9
import Odd.StillT8Part10
import Odd.StillT8Part11
import Odd.StillT8Part12
import Odd.StillT8Part13
import Odd.StillT8Part14
import Odd.StillT8Part15
import Odd.StillT8Part16
import Odd.StillT8Part17
import Odd.StillT8Part18
import Odd.StillT8Part19
import Odd.StillBound

namespace E612.Odd.StillT8
open Mesh
set_option maxRecDepth 8192

private theorem startRow : ∀ i : ℕ, i < 0 → Still.row cert i = true := by omega
private theorem appendRow {n : ℕ} (a : ∀ i : ℕ, i < n → Still.row cert i = true)
    (b : Still.row cert n = true) : ∀ i : ℕ, i < n+1 → Still.row cert i = true :=
  Nat.forall_lt_succ_right.mpr ⟨a,b⟩
theorem verified : Still.Checked cert :=
  (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow (appendRow startRow grid0) grid1) grid2) grid3) grid4) grid5) grid6) grid7) grid8) grid9) grid10) grid11) grid12) grid13) grid14) grid15) grid16) grid17) grid18) grid19) grid20) grid21) grid22) grid23) grid24) grid25) grid26) grid27) grid28) grid29) grid30) grid31) grid32) grid33) grid34) grid35) grid36) grid37) grid38) grid39) grid40) grid41) grid42) grid43) grid44) grid45) grid46) grid47) grid48) grid49) grid50) grid51) grid52) grid53) grid54) grid55) grid56) grid57) grid58) grid59) grid60) grid61) grid62) grid63) grid64) grid65) grid66) grid67) grid68) grid69) grid70) grid71) grid72) grid73) grid74) grid75) grid76) grid77) grid78) grid79) grid80) grid81) grid82) grid83) grid84) grid85) grid86) grid87) grid88) grid89) grid90) grid91) grid92) grid93) grid94) grid95) grid96) grid97) grid98) grid99) grid100) grid101) grid102) grid103) grid104) grid105) grid106) grid107) grid108) grid109) grid110) grid111) grid112) grid113) grid114) grid115) grid116) grid117) grid118) grid119) grid120) grid121) grid122) grid123) grid124) grid125) grid126) grid127) grid128) grid129) grid130) grid131) grid132) grid133) grid134) grid135) grid136) grid137) grid138) grid139) grid140) grid141) grid142) grid143) grid144) grid145) grid146) grid147) grid148) grid149) grid150) grid151) grid152) grid153) grid154) grid155) grid156) grid157) grid158) grid159) grid160) grid161) grid162) grid163) grid164) grid165) grid166) grid167) grid168) grid169) grid170) grid171) grid172) grid173) grid174) grid175) grid176) grid177) grid178) grid179) grid180) grid181) grid182) grid183) grid184) grid185) grid186) grid187) grid188) grid189) grid190) grid191) grid192) grid193) grid194) grid195) grid196) grid197) grid198) grid199) grid200) grid201) grid202) grid203) grid204) grid205) grid206) grid207) grid208) grid209) grid210) grid211) grid212) grid213) grid214) grid215) grid216) grid217) grid218) grid219) grid220) grid221) grid222) grid223) grid224) grid225) grid226) grid227) grid228) grid229) grid230) grid231) grid232) grid233) grid234) grid235) grid236) grid237) grid238) grid239) grid240) grid241) grid242) grid243) grid244) grid245) grid246) grid247) grid248) grid249) grid250) grid251) grid252) grid253) grid254) grid255) grid256) grid257) grid258) grid259) grid260) grid261) grid262) grid263) grid264) grid265) grid266) grid267) grid268) grid269) grid270) grid271) grid272) grid273) grid274) grid275) grid276) grid277) grid278) grid279) grid280) grid281) grid282) grid283) grid284) grid285) grid286) grid287) grid288) grid289) grid290) grid291) grid292) grid293) grid294) grid295) grid296) grid297) grid298) grid299) grid300)

theorem tail {r : ℕ} (hr : 22746249319417 ≤ r) : Claim r (8*(3*r-1)) :=
  Mesh.Still.claim verified (by decide +kernel) hr

end E612.Odd.StillT8
