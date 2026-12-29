import DeltaScale
namespace E612.Delta
open Large Gulf
set_option maxHeartbeats 8500000
set_option linter.unusedVariables false
variable {r t n P p w b H e C D j K a h x y z m u v X Z s l q A B k F J Y M R Q : Int}


theorem line34 (d : Data r t 4 P b H C j 20 M e F) (a : 34≤r) (g : r≤43) :
    fits r 4 P b H C j 20 M e := by
  apply convert d a
  have :=d.rem;have :=d.link;have :=d.cut;have :=d.rate;have :=d.sides
  have u:=sizes d
  unfold straight;unfold scale at u
  rcases u with o|o|o|o <;> omega

theorem line44 (d : Data r t 5 P b H C j 25 M e F) (a : 44≤r) (g : r≤53) :
    fits r 5 P b H C j 25 M e := by
  apply convert d a
  have :=d.rem;have :=d.link;have :=d.cut;have :=d.rate;have :=d.sides
  have u:=sizes d
  unfold straight;unfold scale at u
  rcases u with o|o|o|o <;> omega

theorem line54 (d : Data r t 6 P b H C j 30 M e F) (a : 54≤r) (g : r≤59) :
    fits r 6 P b H C j 30 M e := by
  apply convert d a
  have :=d.rem;have :=d.link;have :=d.cut;have :=d.rate;have :=d.sides
  have u:=sizes d
  unfold straight;unfold scale at u
  rcases u with o|o|o|o <;> omega
end E612.Delta
