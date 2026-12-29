import SlateBuild
namespace E612.Slate
open E612.Large E612.Reed
set_option maxHeartbeats 6500000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
variable {r t s a b c e m l v x y p q w z d j u n i k : Int}
variable {D H E A B G J K X Y U P Q F N W L Z : Int}

def packet15 : List Arc := [
  ⟨98,108,[⟨11,17,2⟩,⟨11,16,2⟩,⟨7,19,3⟩,⟨6,18,4⟩,⟨4,19,5⟩,
     ⟨3,18,7⟩,⟨3,17,10⟩,⟨2,16,12⟩,⟨1,16,13⟩]⟩,
  ⟨122,118,[⟨13,16,1⟩,⟨13,16,2⟩,⟨10,17,2⟩,⟨8,18,3⟩,⟨7,18,4⟩,
     ⟨6,17,6⟩,⟨5,17,7⟩,⟨3,19,7⟩,⟨2,18,9⟩,⟨2,16,12⟩,
     ⟨1,16,13⟩]⟩]

theorem example15 : counts 15 packet15 149=true := by decide +kernel

theorem at15 : Counter 15 10 := (signs example15).1
end E612.Slate
