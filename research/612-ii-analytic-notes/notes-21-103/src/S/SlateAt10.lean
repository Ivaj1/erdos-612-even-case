import SlateBuild
namespace E612.Slate
open E612.Large E612.Reed
set_option maxHeartbeats 6500000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
variable {r t s a b c e m l v x y p q w z d j u n i k : Int}
variable {D H E A B G J K X Y U P Q F N W L Z : Int}

def packet10 : List Arc := [
  ⟨58,58,[⟨9,18,2⟩,⟨8,17,4⟩,⟨6,17,6⟩,⟨4,17,8⟩,⟨2,18,9⟩]⟩,
  ⟨64,64,[⟨11,17,2⟩,⟨9,17,4⟩,⟨7,17,5⟩,⟨5,17,7⟩,⟨4,17,9⟩,
     ⟨2,17,11⟩]⟩]

theorem example10 : counts 10 packet10 101=true := by decide +kernel

theorem at10 : Counter 10 10 := (signs example10).1
end E612.Slate
