import Odd.RampPart0
import Odd.RampPart1
import Odd.RampPart2
import Odd.RampPart3
import Odd.RampPart4
import Odd.RampPart5
import Odd.RampPart6
import Odd.RampPart7
import Odd.RampPart8
import Odd.RampPart9
import Odd.RampPart10
import Odd.RampPart11
import Odd.RampPart12
import Odd.RampPart13
import Odd.RampPart14
import Odd.RampPart15
import Odd.RampPart16
import Odd.RampPart17
import Odd.RampPart18
import Odd.RampPart19
import Odd.RampPart20
import Odd.RampPart21
import Odd.RampPart22
import Odd.RampPart23
import Odd.RampPart24
import Odd.RampPart25
import Odd.RampPart26
import Odd.RampPart27
import Odd.RampPart28
import Odd.RampPart29

namespace E612.Odd.Ramp
set_option maxHeartbeats 180000000
set_option maxRecDepth 64000
set_option Elab.async false

theorem full : BandSet masks 13 1024 :=
  (glue (glue (glue (glue part0 (glue part1 part2)) (glue (glue part3 part4) (glue part5 part6))) (glue (glue (glue part7 part8) (glue part9 part10)) (glue (glue part11 part12) (glue part13 part14)))) (glue (glue (glue part15 (glue part16 part17)) (glue (glue part18 part19) (glue part20 part21))) (glue (glue (glue part22 part23) (glue part24 part25)) (glue (glue part26 part27) (glue part28 part29)))))

end E612.Odd.Ramp
