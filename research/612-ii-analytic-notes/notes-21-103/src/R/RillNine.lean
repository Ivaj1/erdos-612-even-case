import NessJoin
import RillJoin
import RillCost0
import RillCost1
import RillCost2
import RillCost3
import RillCost4
import RillCost5
import RillCost6
import RillCost7
import RillCost8
import RillCost9
import RillCost10
import RillCost11
import RillCost12
namespace E612.Rill
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r x y b p q w m u v k f g l a j z h d s t e i n o : Int}
variable {A B C D E F L R X Y Z U V I J K M N P Q W : Int}
variable {θ : Int}
open Ness

theorem verified : Ness.scalar :=
  descend (allSlices cost0 cost1 cost2 cost3 cost4 cost5 cost6 cost7 cost8 cost9 cost10 cost11 cost12)

theorem nineWords (hr : 2000≤r) {a u : Harbor.Seq} {n : Nat}
    (pos : 0<n) (pa : HalfCore.per n a) (pu : HalfCore.per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : HalfCore.Checks r a u) : r*9*n≤HalfCore.total a 0 n :=
  Ness.nineWords hr verified pos pa pu ha hu tr cc
end E612.Rill
