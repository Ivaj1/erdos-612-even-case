import SlateAt10
import SlateAt11
import SlateAt13
import SlateAt14
import SlateAt15
import SlateAt16
import SlateTie
namespace E612.Slate
open E612.Large E612.Reed
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
variable {x y z b c d t r i f g v : Int} {n k l : Nat}
variable {X Y Z A B C L R : Pt} {xs ys : List Pt}

theorem neighbors : Counter 10 10 ∧ Counter 11 10 ∧ Counter 13 10 ∧ Counter 14 10 ∧
    Counter 15 10 ∧ Counter 16 10 := ⟨at10,at11,at13,at14,at15,at16⟩
end E612.Slate
