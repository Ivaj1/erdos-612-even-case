import Odd.Next116
import Odd.RimeSound
import Odd.RimeData81
import Odd.RimeData85
import Odd.RimeData86
import Odd.RimeData89
import Odd.RimeData90
import Odd.RimeData94
import Odd.RimeData98
import Odd.RimeData102
import Odd.RimeData106
import Odd.RimeData110
import Odd.RimeData113
import Odd.RimePaths

/-! Apply the verified price streams. The two changes of slope have
their own complete lists of directions. -/
namespace E612.Odd.Fan
open Cross.Strip.Slab.Gully.Tile.Wide.North
open Cross.Strip.Slab.Gully.Tile.Wide.North.Relaxed

theorem rime {r d : ℕ} (lo : 81≤r) (hi : r≤116) (hd : d=9*(3*r-1)) : Claim r d := by
  interval_cases r
  · exact claim9 good81 sharp81 full81 le_rfl le_rfl hd
  · exact claim9 good82 sharp82 full82 le_rfl le_rfl hd
  · exact claim9 good83 sharp83 full83 le_rfl le_rfl hd
  · exact claim9 good84 sharp84 full84 le_rfl le_rfl hd
  · exact claim9R good85 sharp85 full85 le_rfl le_rfl hd
  · exact claim9 good86 sharp86 full86 le_rfl le_rfl hd
  · exact claim9 good87 sharp87 full87 le_rfl le_rfl hd
  · exact claim9 good88 sharp88 full88 le_rfl le_rfl hd
  · exact claim9R good89 sharp89 full89 le_rfl le_rfl hd
  · exact claim9 good90 sharp90 full90 le_rfl le_rfl hd
  · exact claim9 good91 sharp91 full91 le_rfl le_rfl hd
  · exact claim9 good92 sharp92 full92 le_rfl le_rfl hd
  · exact claim9 good93 sharp93 full93 le_rfl le_rfl hd
  · exact claim9 good94 sharp94 full94 le_rfl le_rfl hd
  · exact claim9 good95 sharp95 full95 le_rfl le_rfl hd
  · exact claim9 good96 sharp96 full96 le_rfl le_rfl hd
  · exact claim9 good97 sharp97 full97 le_rfl le_rfl hd
  · exact claim9 good98 sharp98 full98 le_rfl le_rfl hd
  · exact claim9 good99 sharp99 full99 le_rfl le_rfl hd
  · exact claim9 good100 sharp100 full100 le_rfl le_rfl hd
  · exact claim9 good101 sharp101 full101 le_rfl le_rfl hd
  · exact claim9 good102 sharp102 full102 le_rfl le_rfl hd
  · exact claim9 good103 sharp103 full103 le_rfl le_rfl hd
  · exact claim9 good104 sharp104 full104 le_rfl le_rfl hd
  · exact claim9 good105 sharp105 full105 le_rfl le_rfl hd
  · exact claim9 good106 sharp106 full106 le_rfl le_rfl hd
  · exact claim9 good107 sharp107 full107 le_rfl le_rfl hd
  · exact claim9 good108 sharp108 full108 le_rfl le_rfl hd
  · exact claim9 good109 sharp109 full109 le_rfl le_rfl hd
  · exact claim9 good110 sharp110 full110 le_rfl le_rfl hd
  · exact claim9 good111 sharp111 full111 le_rfl le_rfl hd
  · exact claim9 good112 sharp112 full112 le_rfl le_rfl hd
  · exact claim9 good113 sharp113 full113 le_rfl le_rfl hd
  · exact claim9 good114 sharp114 full114 le_rfl le_rfl hd
  · exact claim9 good115 sharp115 full115 le_rfl le_rfl hd
  · exact claim116 le_rfl le_rfl hd
end E612.Odd.Fan
