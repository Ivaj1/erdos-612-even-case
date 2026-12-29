import LoomTrim
import LoomR4T17
import LoomR5T15
import LoomR6T15
namespace E612.Loom
open E612.Large
set_option maxHeartbeats 2800000
variable {r t s f n i j k l b : Int} {H X Y J Z U V : Pt}

theorem starts : (∀ t : Int, 22≤t → Counter 3 t) ∧ Counter 4 17 ∧ Counter 5 15 ∧ Counter 6 15 :=
  ⟨fun _ h => E612.Reed.negative h,at4_17,at5_15,at6_15⟩
end E612.Loom
