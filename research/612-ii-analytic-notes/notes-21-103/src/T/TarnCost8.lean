import TarnLevels
namespace E612.Tarn
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r x y b p q w m u v k f g l a j z h d s t e i n o : Int}
variable {A B C D E F L R X Y Z U V I J K M N P Q W : Int}
variable {θ : Int}
open Headland


set_option maxHeartbeats 100000000
set_option maxRecDepth 32000

theorem cost8 : check (140) 140 37 = true := by decide +kernel

end E612.Tarn
