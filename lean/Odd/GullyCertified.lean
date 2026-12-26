import Odd.GullySound
import Odd.GullyPages
import Odd.GullyQ7
import Odd.GullyQ8
import Odd.GullyQ9
import Odd.GullyQ10
import Odd.GullyQ11
import Odd.GullyQ12
import Odd.GullyQ13
import Odd.GullyQ14
import Odd.GullyQ15
import Odd.GullyQ16
import Odd.GullyQ17
import Odd.GullyQ18
import Odd.GullyQ19
import Odd.GullyQ20
import Odd.GullyQ21
import Odd.GullyQ22
import Odd.GullyQ23
import Odd.GullyQ24
import Odd.GullyQ25
import Odd.GullyQ26
import Odd.GullyQ27
import Odd.GullyQ28
import Odd.GullyQ29
import Odd.GullyQ30
import Odd.GullyQ31
import Odd.GullyQ32
import Odd.GullyQ33
import Odd.GullyQ34
import Odd.GullyQ35
import Odd.GullyQ36

namespace E612.Odd.Cross.Strip.Slab.Gully

theorem complete196 : Complete stream196 196 198 := by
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

theorem block196 : Block 196 198 (stream196.rate 196 198) :=
  block geometry196 complete196

theorem solved {r d : ℕ} (l : 196≤r) (u : r≤198) (hd : d=9*(3*r-1)) : Claim r d :=
  block196.claim (by decide) l u hd

end E612.Odd.Cross.Strip.Slab.Gully
