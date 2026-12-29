import SlateBuild
namespace E612.Slate
open E612.Large E612.Reed
set_option maxHeartbeats 6500000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
variable {r t s a b c e m l v x y p q w z d j u n i k : Int}
variable {D H E A B G J K X Y U P Q F N W L Z : Int}

def packet16 : List Arc := [
  ⟨116,116,[⟨11,17,1⟩,⟨9,18,2⟩,⟨9,17,3⟩,⟨8,17,4⟩,⟨6,18,5⟩,
     ⟨5,18,6⟩,⟨4,17,8⟩,⟨3,17,9⟩,⟨2,18,9⟩,⟨1,17,11⟩]⟩]

theorem example16 : counts 16 packet16 79=true := by decide +kernel

theorem at16 : Counter 16 10 := (signs example16).1
end E612.Slate
