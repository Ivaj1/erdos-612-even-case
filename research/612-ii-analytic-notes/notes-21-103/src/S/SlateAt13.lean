import SlateBuild
namespace E612.Slate
open E612.Large E612.Reed
set_option maxHeartbeats 6500000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
variable {r t s a b c e m l v x y p q w z d j u n i k : Int}
variable {D H E A B G J K X Y U P Q F N W L Z : Int}

def packet13 : List Arc := [
  ⟨98,101,[⟨13,16,1⟩,⟨10,18,2⟩,⟨9,17,3⟩,⟨7,18,4⟩,⟨5,18,6⟩,
     ⟨4,18,7⟩,⟨3,18,9⟩,⟨2,16,12⟩,⟨1,16,13⟩]⟩,
  ⟨97,97,[⟨13,16,1⟩,⟨11,17,2⟩,⟨9,17,3⟩,⟨7,18,4⟩,⟨6,17,6⟩,
     ⟨4,18,7⟩,⟨3,17,9⟩,⟨2,17,11⟩,⟨1,16,13⟩]⟩,
  ⟨101,100,[⟨13,16,1⟩,⟨12,16,2⟩,⟨9,18,3⟩,⟨7,18,4⟩,⟨5,19,5⟩,
     ⟨4,18,7⟩,⟨3,19,8⟩,⟨2,16,12⟩,⟨1,16,13⟩]⟩]

theorem example13 : counts 13 packet13 192=true := by decide +kernel

theorem at13 : Counter 13 10 := (signs example13).1
end E612.Slate
