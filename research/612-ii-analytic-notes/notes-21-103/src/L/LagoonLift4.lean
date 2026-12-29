import LagoonEdges
namespace E612.Lagoon
open Bridge Bank Hill Reef Lake
set_option maxHeartbeats 8800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F g k a b c e i j h n u t m X Y Z U V M N I J : Int}
variable {P : Int → Int → Rat}

theorem lift4a (s : Step r L x y z R p q w) (a : L≤x)
    (g : 2*x≤15*r) (d : 1*r≤1*z) (l : 0*r<1*x) (t : 1*x≤5*r) :
    2*(q-w)-8*(q-p)≤10*(p+q+w-27) := by
  have :=s.hp;have :=s.hw;have :=s.hr
  by_cases neg : p+q+w≤27
  · have :=lowTotal s neg
    have :=top s neg (by omega) d
    have :=right s (by omega) (by omega) (by omega) (by omega) d t
    have extra : p+q+w≤26 → 0*(q-p-w)<1*p*(2*q-27) := fun h => level s h _ _ (by omega) l
    rcases (show q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ q=19 ∨ q=20 ∨ q=21 ∨ 22≤q by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|zq <;> first | omega | (rcases (show w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ 5≤w by omega) with rfl|rfl|rfl|rfl|wq <;> omega)
  have := Hill.low s
  by_cases e : w≤q
  · have large:=lowQ s g e
    have :=right s large e (by omega) (by omega) d t
    have edge : q≤13 → 1*p*(27-2*q)<5*(p+w-q) := fun f => line s large f e (by omega) t
    rcases (show q=10 ∨ q=11 ∨ q=12 ∨ q=13 ∨ q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ 19≤q by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|zq <;> first | omega | (rcases (show w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ 5≤w by omega) with rfl|rfl|rfl|rfl|wq <;> omega)
  have :=cliff s a
  rcases (show q=7 ∨ q=8 ∨ q=9 ∨ 10≤q by omega) with rfl|rfl|rfl|lq <;> omega

theorem lift4b (s : Step r L x y z R p q w) (a : L≤x)
    (g : 2*x≤15*r) (d : 1*r≤1*z) (l : 5*r<1*x) (t : 2*x≤13*r) :
    2*(q-w)-8*(q-p)≤15*(p+q+w-27) := by
  have :=s.hp;have :=s.hw;have :=s.hr
  by_cases neg : p+q+w≤27
  · have :=lowTotal s neg
    have :=top s neg (by omega) d
    have :=right s (by omega) (by omega) (by omega) (by omega) d t
    have extra : p+q+w≤26 → 5*(q-p-w)<1*p*(2*q-27) := fun h => level s h _ _ (by omega) l
    rcases (show q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ q=19 ∨ q=20 ∨ q=21 ∨ 22≤q by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|zq <;> first | omega | (rcases (show w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ 5≤w by omega) with rfl|rfl|rfl|rfl|wq <;> omega)
  have := Hill.low s
  by_cases e : w≤q
  · have large:=lowQ s g e
    have :=right s large e (by omega) (by omega) d t
    have edge : q≤13 → 2*p*(27-2*q)<13*(p+w-q) := fun f => line s large f e (by omega) t
    rcases (show q=10 ∨ q=11 ∨ q=12 ∨ q=13 ∨ q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ 19≤q by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|zq <;> first | omega | (rcases (show w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ 5≤w by omega) with rfl|rfl|rfl|rfl|wq <;> omega)
  have :=cliff s a
  rcases (show q=7 ∨ q=8 ∨ q=9 ∨ 10≤q by omega) with rfl|rfl|rfl|lq <;> omega

theorem lift4c (s : Step r L x y z R p q w) (a : L≤x)
    (g : 2*x≤15*r) (d : 1*r≤1*z) (l : 13*r<2*x) (t : 2*x≤15*r) :
    2*(q-w)-8*(q-p)≤22*(p+q+w-27) := by
  have :=s.hp;have :=s.hw;have :=s.hr
  by_cases neg : p+q+w≤27
  · have :=lowTotal s neg
    have :=top s neg (by omega) d
    have :=right s (by omega) (by omega) (by omega) (by omega) d t
    have extra : p+q+w≤26 → 13*(q-p-w)<2*p*(2*q-27) := fun h => level s h _ _ (by omega) l
    rcases (show q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ q=19 ∨ q=20 ∨ q=21 ∨ 22≤q by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|zq <;> first | omega | (rcases (show w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ 5≤w by omega) with rfl|rfl|rfl|rfl|wq <;> omega)
  have := Hill.low s
  by_cases e : w≤q
  · have large:=lowQ s g e
    have :=right s large e (by omega) (by omega) d t
    have edge : q≤13 → 2*p*(27-2*q)<15*(p+w-q) := fun f => line s large f e (by omega) t
    rcases (show q=10 ∨ q=11 ∨ q=12 ∨ q=13 ∨ q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ 19≤q by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|zq <;> first | omega | (rcases (show w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ 5≤w by omega) with rfl|rfl|rfl|rfl|wq <;> omega)
  have :=cliff s a
  rcases (show q=7 ∨ q=8 ∨ q=9 ∨ 10≤q by omega) with rfl|rfl|rfl|lq <;> omega

def rate4 (r x : Int) : Int := if 1*x≤5*r then 10 else if 2*x≤13*r then 15 else 22

theorem lift4 (s : Step r L x y z R p q w) (a : L≤x)
    (g : 2*x≤15*r) (d : 1*r≤1*z) :
    2*(q-w)-8*(q-p)≤rate4 r x*(p+q+w-27) := by
  have :=s.hr;have :=s.hx
  unfold rate4
  split
  · apply lift4a s a g d <;> omega
  split
  · apply lift4b s a g d <;> omega
  apply lift4c s a g d <;> omega
end E612.Lagoon
