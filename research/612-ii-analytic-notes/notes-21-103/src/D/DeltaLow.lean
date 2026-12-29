import DeltaScale
namespace E612.Delta
open Large Gulf
set_option maxHeartbeats 8500000
set_option linter.unusedVariables false
variable {r t n P p w b H e C D j K a h x y z m u v X Z s l q A B k F J Y M R Q : Int}


theorem line16 (d : Data r t 2 P b H C j 10 M e F) (a : 16≤r) (g : r≤18) :
    fits r 2 P b H C j 10 M e := by
  apply convert d a
  have :=d.rem;have :=d.link;have :=d.cut;have :=d.rate;have :=d.sides
  have :=limits d
  have u:=sizes d
  unfold straight;unfold scale at u
  rcases u with o|o|o|o
  · omega
  · omega
  · omega
  · omega

theorem line19 (d : Data r t 2 P b H C j 11 M e F) (a : 19≤r) (g : r≤23) :
    fits r 2 P b H C j 11 M e := by
  apply convert d a
  have :=d.rem;have :=d.link;have :=d.cut;have :=d.rate;have :=d.sides
  have :=limits d
  have u:=sizes d
  unfold straight;unfold scale at u
  rcases u with o|o|o|o
  · omega
  · omega
  · by_cases c : F≤9
    · omega
    by_cases v : 61≤t
    · omega
    have q : t=59 := by omega
    subst t; omega
  · omega
end E612.Delta
