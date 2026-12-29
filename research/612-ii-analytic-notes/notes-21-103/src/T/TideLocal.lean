import TideAverage
namespace E612.Tide
open Hill Bank Bridge Lake
set_option maxHeartbeats 14000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}



def units (r : Int) := if 50≤r then r-2 else r-1

theorem clip (s : Step r L x y z R p q w) (g : p+q+w≤26) :
    (q-p-w)*x≤p*((2*q-27)*r+9-q) := by
  have a := (lowTotal s (by omega)).1
  have := s.hp;have := s.hw;have := s.hr
  have i :=s.first;have l :=s.last;have t :=s.triple
  have raw : (q-p-w)*(x+z)≤(p+w)*((2*q-27)*r+9-q) := by
    have := congrArg (fun n => (p+w)*n) t;grind
  have b : (q-p-w)*x≤p*((2*q-27)*r+9-q) := by
    have := Int.mul_le_mul_of_nonneg_left raw (show 0≤p by omega)
    have f : q*x≤p*(x+z+(2*q-27)*r+9-q) := by
      have := congrArg (fun n => p*n) t;grind
    have := Int.mul_le_mul_of_nonneg_left f (show 0≤q-p-w by omega)
    apply Int.le_of_mul_le_mul_left _ (show 0<q by omega)
    grind
  exact b

theorem scale (hr : 16≤r) (g : 15≤q) (b : q≤24) :
    16*((2*q-27)*r+9-q)≤(33*q-447)*units r := by
  unfold units;split
  next h =>
    have :=Int.mul_nonneg (show 0≤q-15 by omega) (show 0≤r-50 by omega);grind
  have :=Int.mul_nonneg (show 0≤q-15 by omega) (show 0≤r-16 by omega);grind

theorem upper (s : Step r L x y z R p q w) (g : p+q+w≤26) (i : 15≤q) :
    (96*(q-p-w)-p*(33*q-447))*(52500*units r)≤
       5*(48*(q-p-w)+p*(33*q-447))*rate (units r) x := by
  have :=s.hw;have :=s.hp;have :=s.hx;have :=s.hr
  have z:=Int.mul_le_mul_of_nonneg_left (scale s.hr i (by omega)) (show 0≤p by omega)
  have :=clip s g
  apply raised (by unfold units;split <;> omega) (by omega) (by omega)
  grind

theorem base14 (s : Step r L x y z R p q w) (g : p+q+w≤26) (i : q=14) :
    (13*(q-p-w)-2*p)*(52500*units r)≤28*(q-w)*rate (units r) x := by
  subst q
  have :=s.hw;have :=s.hp;have :=s.hx;have :=s.hr
  have hn : 0<units r := by unfold units;split <;> omega
  have e : (14-p-w)*x≤p*units r := by
    have :=clip s g
    have :=Int.mul_nonneg (show 0≤p by omega) (show 0≤units r-(r-5) by unfold units;split <;> omega)
    grind
  have v : 2*x≤11*units r := by
    have :=Int.mul_nonneg (show 0≤14-p-w-2 by omega) (show 0≤x by omega)
    have :=Int.mul_nonneg (show 0≤11-p by omega) (show 0≤units r by omega)
    grind
  have :=Int.mul_le_mul_of_nonneg_left (fourteen hn (by omega) v) (show 0≤14-p-w by omega)
  have :=Int.mul_le_mul_of_nonneg_right e
    (show 0≤28*rate (units r) x+2*(52500*units r) by have :=posRate (units r) x;omega)
  apply Int.le_of_mul_le_mul_left _ hn;grind

theorem step (s : Step r L x y z R p q w) (g : p+q+w≤26) :
    (27-p-q-w)*(52500*units r)≤(q-w)*rate (units r) x+(q-p)*rate (units r) z := by
  have :=s.hw;have :=s.hp;have :=s.hr;have i:=(lowTotal s (by omega)).1
  by_cases a : q=14
  · have :=base14 s g a
    have :=base14 (flip s) (by omega) a
    subst q;grind
  have b:=upper s g (by omega)
  have c:=upper (flip s) (by omega) (by omega)
  rw [show q-w-p=q-p-w by omega] at c
  exact total s.hp s.hw (d:=q-p-w) (by omega) (by omega) (by omega) (by omega)
    rfl (by unfold units;split <;> omega) b c
end E612.Tide
