import SlateBuild
namespace E612.Slate
open E612.Large E612.Reed
set_option maxHeartbeats 6500000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
variable {r t s a b c e m l v x y p q w z d j u n i k : Int}
variable {D H E A B G J K X Y U P Q F N W L Z : Int}

def packet14 : List Arc := [
  ⟨98,98,[⟨13,16,1⟩,⟨10,17,2⟩,⟨9,17,3⟩,⟨8,17,4⟩,⟨5,19,5⟩,
     ⟨4,17,8⟩,⟨3,17,9⟩,⟨2,17,10⟩,⟨1,16,13⟩]⟩,
  ⟨88,88,[⟨13,16,2⟩,⟨10,17,2⟩,⟨8,17,3⟩,⟨6,18,4⟩,⟨4,18,6⟩,
     ⟨3,17,8⟩,⟨2,17,10⟩,⟨2,16,13⟩]⟩]

theorem example14 : counts 14 packet14 143=true := by decide +kernel

theorem at14 : Counter 14 10 := (signs example14).1
end E612.Slate
