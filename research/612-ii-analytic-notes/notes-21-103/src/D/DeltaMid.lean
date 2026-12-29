import DeltaScale
namespace E612.Delta
open Large Gulf
set_option maxHeartbeats 8500000
set_option linter.unusedVariables false
variable {r t n P p w b H e C D j K a h x y z m u v X Z s l q A B k F J Y M R Q : Int}


theorem line24 (d : Data r t 3 P b H C j 14 M e F) (a : 24≤r) (g : r≤25) :
    fits r 3 P b H C j 14 M e := by
  apply convert d a
  have :=d.rem;have :=d.link;have :=d.cut;have :=d.rate;have :=d.sides
  have u:=sizes d
  unfold straight;unfold scale at u
  rcases u with o|o|o|o <;> omega

theorem line26 (d : Data r t 3 P b H C j 15 M e F) (a : 26≤r) (g : r≤33) :
    fits r 3 P b H C j 15 M e := by
  apply convert d a
  have :=d.rem;have :=d.link;have :=d.cut;have :=d.rate;have :=d.sides
  have u:=sizes d
  unfold straight;unfold scale at u
  rcases u with o|o|o|o <;> omega
end E612.Delta
