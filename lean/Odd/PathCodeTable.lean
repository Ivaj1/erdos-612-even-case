import Odd.PathCodePart0
import Odd.PathCodePart1
import Odd.PathCodePart2
import Odd.PathCodePart3
import Odd.PathCodePart4
import Odd.PathCodePart5
import Odd.PathCodePart6
import Odd.PathCodePart7
import Odd.PathCodePart8
import Odd.PathCodePart9
import Odd.PathCodePart10
import Odd.PathCodePart11
import Odd.PathCodePart12
import Odd.PathCodePart13
import Odd.PathCodePart14
import Odd.PathCodePart15
import Odd.PathCodePart16
import Odd.PathCodePart17
import Odd.PathCodePart18
import Odd.PathCodePart19
import Odd.PathCodePart20
import Odd.PathCodePart21
import Odd.PathCodePart22
import Odd.PathCodePart23
import Odd.PathCodePart24
import Odd.PathCodePart25
import Odd.PathCodePart26
import Odd.PathCodePart27
import Odd.PathCodePart28
import Odd.PathCodePart29
import Odd.PathCodePart30
import Odd.PathCodePart31

namespace E612.Odd.PathCode
set_option maxHeartbeats 180000000
set_option maxRecDepth 64000
set_option Elab.async false

theorem full : BandSet masks 13 1024 :=
  (glue (glue (glue (glue (glue part0 part1) (glue part2 part3)) (glue (glue part4 part5) (glue part6 part7))) (glue (glue (glue part8 part9) (glue part10 part11)) (glue (glue part12 part13) (glue part14 part15)))) (glue (glue (glue (glue part16 part17) (glue part18 part19)) (glue (glue part20 part21) (glue part22 part23))) (glue (glue (glue part24 part25) (glue part26 part27)) (glue (glue part28 part29) (glue part30 part31)))))

end E612.Odd.PathCode
