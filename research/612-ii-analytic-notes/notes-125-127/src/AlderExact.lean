import AlderScan
namespace E612.Alder
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open E612.Myrtle
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z
  D H K M N J F V W C U S I T d s t n o : Int}


set_option maxHeartbeats 500000000
set_option maxRecDepth 64000
set_option Elab.async false

def climb (i:Int) : Nat → Int
  | 0 => i
  | n+1 => next (climb i n)
theorem cell0 : climb 0 8=85641 := by decide +kernel
theorem cell1 : climb 85641 8=105128 := by decide +kernel
theorem cell2 : climb 105128 8=110787 := by decide +kernel
theorem cell3 : climb 110787 8=122712 := by decide +kernel
theorem cell4 : climb 122712 8=150097 := by decide +kernel
theorem cell5 : climb 150097 7=180027 := by decide +kernel

end E612.Alder
