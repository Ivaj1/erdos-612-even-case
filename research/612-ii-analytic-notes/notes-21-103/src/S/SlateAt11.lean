import SlateBuild
namespace E612.Slate
open E612.Large E612.Reed
set_option maxHeartbeats 6500000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
variable {r t s a b c e m l v x y p q w z d j u n i k : Int}
variable {D H E A B G J K X Y U P Q F N W L Z : Int}

def packet11 : List Arc := [
  ⟨57,57,[⟨10,17,2⟩,⟨8,17,4⟩,⟨5,18,5⟩,⟨4,17,8⟩,⟨2,17,10⟩]⟩,
  ⟨81,81,[⟨11,17,2⟩,⟨9,18,3⟩,⟨7,18,4⟩,⟨6,17,6⟩,⟨4,18,7⟩,
     ⟨3,18,9⟩,⟨2,17,11⟩]⟩]

theorem example11 : counts 11 packet11 110=true := by decide +kernel

theorem at11 : Counter 11 10 := (signs example11).1
end E612.Slate
