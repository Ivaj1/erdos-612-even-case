import AspenScan
namespace E612.Aspen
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
theorem cell0 : climb 0 8=83710 := by decide +kernel
theorem cell1 : climb 83710 8=87703 := by decide +kernel
theorem cell2 : climb 87703 8=101140 := by decide +kernel
theorem cell3 : climb 101140 8=108806 := by decide +kernel
theorem cell4 : climb 108806 8=114400 := by decide +kernel
theorem cell5 : climb 114400 8=125111 := by decide +kernel
theorem cell6 : climb 125111 8=148576 := by decide +kernel
theorem cell7 : climb 148576 8=167489 := by decide +kernel
theorem cell8 : climb 167489 3=180903 := by decide +kernel
end E612.Aspen
