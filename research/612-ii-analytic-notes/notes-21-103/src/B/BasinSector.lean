import BasinRule
namespace E612.Basin
open Hill Bank Bridge Lake
set_option maxHeartbeats 9200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}



theorem rankFloor (r t : Int) : 2*t-33*r+22≤13*idx r t := by
  unfold idx;omega

theorem reachTotal (hr : 80≤r) (g : 2557*r≤125*(t+9)) :
    25*10010*111*r<push r t := by
  have :=rankFloor r t
  unfold push tile later;omega

theorem area (hr : 80≤r) (i : 2*X+Y≤20*r)
    (z : pool r X Y≤10010*111*r) (a : 50*(k+3)≤11*r) : test r X Y k := by
  have b : 100*gross r X Y k≤40040*3589*r := by unfold gross;omega
  have f : 250*(offset r (gross r X Y k)-10)≤261*r := by
    unfold offset leftValue;omega
  have j : 2557*r≤125*(pivot r X Y k+9) := by unfold pivot;omega
  have :=reachTotal hr j
  unfold test;omega

theorem sectorShare (hr : 80≤r) (g : 1≤B) (st : sector r A B)
    (t : Below r A B X Y h N h) (i : 2*X+Y≤20*r)
    (z : pool r X Y≤10010*111*r)
    (a : 50*(effective k u v m+3)≤11*r) :
    Bank.share u v m (2*(h-k)-Reef.tag r A B) :=
  enoughShare hr g st t (area hr i z a)

theorem rectangle (hr : 80≤r) (g : 1≤B) (st : sector r A B)
    (t : Below r A B X Y h N h) (i : 4*r≤X) (j : 2*X≤15*r)
    (d : Y≤r) (e : 52*Y+8*X≤111*r)
    (a : 50*(effective k u v m+3)≤11*r) :
    Bank.share u v m (2*(h-k)-Reef.tag r A B) := by
  have f : 0≤mask r X Y := by unfold mask;omega
  have b : 0≤paid r X Y := by unfold paid;omega
  apply sectorShare hr g st t (by omega) _ a
  unfold pool line13 ceilPrice;omega
end E612.Basin
