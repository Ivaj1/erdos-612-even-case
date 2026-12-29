import LagoonSharp
namespace E612.Lagoon
open Bridge Bank Hill Reef Lake
set_option maxHeartbeats 8800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F g k a b c e i j h n u t m X Y Z U V M N I J : Int}
variable {P : Int → Int → Rat}

theorem right (s : Step r L x y z R p q w) (g : 10≤q)
    (j : w≤q) (hc : 0<c) (hd : 0<d) (lo : a*r≤c*z) (hi : d*x≤b*r) :
    a*d*(q-w)<w*(b*c+c*d*(2*q-27)) := by
  have t := congrArg (fun y=>w*y) s.triple
  have v := Int.mul_pos s.hw (show 0<q-9 by omega)
  have f : (q-w)*z<w*(x+(2*q-27)*r) := by have :=s.last;grind
  have d0:=Int.mul_pos hc hd
  have i:=Int.mul_le_mul_of_nonneg_left lo (Int.mul_nonneg (show 0≤d by omega) (show 0≤q-w by omega))
  have j:=Int.mul_le_mul_of_nonneg_left hi (Int.mul_nonneg (show 0≤c by omega) (show 0≤w by have:=s.hw;omega))
  have e:=Int.mul_lt_mul_of_pos_left f d0
  apply Int.lt_of_mul_lt_mul_right _ (show 0≤r by have:=s.hr;omega)
  grind

theorem top (s : Step r L x y z R p q w) (g : p+q+w≤27) (hc : 0<c) (lo : a*r≤c*z) :
    a*(q-p-w)<c*w*(2*q-27) := by
  have h:=lowTotal s g
  have :=s.hp;have :=s.hw;have :=s.hr;have :=s.hq
  have t:=congrArg (fun y=>(p+w)*y) s.triple
  have u:=congrArg (fun y=>w*y) s.triple
  have d : q*(x+z)≤(p+w)*(x+z+(2*q-27)*r) := by
    have :=Int.mul_nonneg (show 0≤p+w by omega) (show 0≤q-9 by omega)
    have :=s.first;have :=s.last;grind
  have b : q*z<w*(x+z+(2*q-27)*r) := by
    have :=Int.mul_pos s.hw (show 0<q-9 by omega);have :=s.last;grind
  have j :=Int.mul_le_mul_of_nonneg_left d (show 0≤w by omega)
  have k :=Int.mul_lt_mul_of_pos_left b (show 0<q-p-w by omega)
  have z0 : (q-p-w)*z<w*(2*q-27)*r := by
    apply Int.lt_of_mul_lt_mul_left _ (show 0≤q by omega);grind
  have :=Int.mul_lt_mul_of_pos_left z0 hc
  have :=Int.mul_le_mul_of_nonneg_left lo (show 0≤q-p-w by omega)
  apply Int.lt_of_mul_lt_mul_right _ (show 0≤r by omega)
  grind

end E612.Lagoon
