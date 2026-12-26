import Odd.SlabWalls
import Odd.SlabSound
import Odd.SlabQ7
import Odd.SlabQ8
import Odd.SlabQ9
import Odd.SlabQ10
import Odd.SlabQ11
import Odd.SlabQ12
import Odd.SlabQ13
import Odd.SlabQ14
import Odd.SlabQ15
import Odd.SlabQ16
import Odd.SlabQ17
import Odd.SlabQ18
import Odd.SlabQ19
import Odd.SlabQ20
import Odd.SlabQ21
import Odd.SlabQ22
import Odd.SlabQ23
import Odd.SlabQ24
import Odd.SlabQ25
import Odd.SlabQ26
import Odd.SlabQ27
import Odd.SlabQ28
import Odd.SlabQ29
import Odd.SlabQ30
import Odd.SlabQ31
import Odd.SlabQ32
import Odd.SlabQ33
import Odd.SlabQ34
import Odd.SlabQ35
import Odd.SlabQ36

namespace E612.Odd.Cross.Strip.Slab

theorem complete193 : Complete g193 193 195 := by
  intro q l u
  interval_cases q
  · exact q7
  · exact q8
  · exact q9
  · exact q10
  · exact q11
  · exact q12
  · exact q13
  · exact q14
  · exact q15
  · exact q16
  · exact q17
  · exact q18
  · exact q19
  · exact q20
  · exact q21
  · exact q22
  · exact q23
  · exact q24
  · exact q25
  · exact q26
  · exact q27
  · exact q28
  · exact q29
  · exact q30
  · exact q31
  · exact q32
  · exact q33
  · exact q34
  · exact q35
  · exact q36

theorem block193 : Block 193 195 (g193.rate 193 195) :=
  block ⟨⟨by decide,by decide,by decide⟩,axes193,valid193,walls193,grad193⟩ complete193

theorem solved {r d : ℕ} (l : 193≤r) (u : r≤195) (hd : d=9*(3*r-1)) : Claim r d :=
  block193.claim (by decide) l u hd

end E612.Odd.Cross.Strip.Slab
