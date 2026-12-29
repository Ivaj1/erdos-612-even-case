import ReedDirect
namespace E612.Loom
open E612.Large
set_option maxHeartbeats 2800000
variable {r t s f n i j k l b : Int} {H X Y J Z U V : Pt}
open E612.Reed
def word5_15 : List Int := [
  11, 29, 180, 27, 12, 175, 48, 3, 160, 70, 3, 138,
  92, 3, 116, 114, 3, 94, 136, 3, 72, 158, 3, 50,
  174]

theorem at5_15 : Counter 5 15 := by
  apply direct (s:=word5_15)
  decide +kernel
end E612.Loom
