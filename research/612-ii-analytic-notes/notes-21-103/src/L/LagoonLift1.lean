import LagoonEdges
namespace E612.Lagoon
open Bridge Bank Hill Reef Lake
set_option maxHeartbeats 8800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F g k a b c e i j h n u t m X Y Z U V M N I J : Int}
variable {P : Int → Int → Rat}

theorem lift1a (s : Step r L x y z R p q w) (a : L≤x)
    (g : 2*x≤15*r) (d : 1*r≤2*z) (l : 0*r<1*x) (t : 1*x≤3*r) :
    2*(q-w)-13*(q-p)≤17*(p+q+w-27) := by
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
    have edge : q≤13 → 1*p*(27-2*q)<3*(p+w-q) := fun f => line s large f e (by omega) t
    rcases (show q=10 ∨ q=11 ∨ q=12 ∨ q=13 ∨ q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ 19≤q by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|zq <;> first | omega | (rcases (show w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ 5≤w by omega) with rfl|rfl|rfl|rfl|wq <;> omega)
  have :=cliff s a
  rcases (show q=7 ∨ q=8 ∨ q=9 ∨ 10≤q by omega) with rfl|rfl|rfl|lq <;> omega

theorem lift1b (s : Step r L x y z R p q w) (a : L≤x)
    (g : 2*x≤15*r) (d : 1*r≤2*z) (l : 3*r<1*x) (t : 3*x≤10*r) :
    2*(q-w)-13*(q-p)≤21*(p+q+w-27) := by
  have :=s.hp;have :=s.hw;have :=s.hr
  by_cases neg : p+q+w≤27
  · have :=lowTotal s neg
    have :=top s neg (by omega) d
    have :=right s (by omega) (by omega) (by omega) (by omega) d t
    have extra : p+q+w≤26 → 3*(q-p-w)<1*p*(2*q-27) := fun h => level s h _ _ (by omega) l
    rcases (show q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ q=19 ∨ q=20 ∨ q=21 ∨ 22≤q by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|zq <;> first | omega | (rcases (show w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ 5≤w by omega) with rfl|rfl|rfl|rfl|wq <;> omega)
  have := Hill.low s
  by_cases e : w≤q
  · have large:=lowQ s g e
    have :=right s large e (by omega) (by omega) d t
    have edge : q≤13 → 3*p*(27-2*q)<10*(p+w-q) := fun f => line s large f e (by omega) t
    rcases (show q=10 ∨ q=11 ∨ q=12 ∨ q=13 ∨ q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ 19≤q by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|zq <;> first | omega | (rcases (show w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ 5≤w by omega) with rfl|rfl|rfl|rfl|wq <;> omega)
  have :=cliff s a
  rcases (show q=7 ∨ q=8 ∨ q=9 ∨ 10≤q by omega) with rfl|rfl|rfl|lq <;> omega

theorem lift1c (s : Step r L x y z R p q w) (a : L≤x)
    (g : 2*x≤15*r) (d : 1*r≤2*z) (l : 10*r<3*x) (t : 2*x≤11*r) :
    2*(q-w)-13*(q-p)≤25*(p+q+w-27) := by
  have :=s.hp;have :=s.hw;have :=s.hr
  by_cases neg : p+q+w≤27
  · have :=lowTotal s neg
    have :=top s neg (by omega) d
    have :=right s (by omega) (by omega) (by omega) (by omega) d t
    have extra : p+q+w≤26 → 10*(q-p-w)<3*p*(2*q-27) := fun h => level s h _ _ (by omega) l
    rcases (show q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ q=19 ∨ q=20 ∨ q=21 ∨ 22≤q by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|zq <;> first | omega | (rcases (show w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ 5≤w by omega) with rfl|rfl|rfl|rfl|wq <;> omega)
  have := Hill.low s
  by_cases e : w≤q
  · have large:=lowQ s g e
    have :=right s large e (by omega) (by omega) d t
    have edge : q≤13 → 2*p*(27-2*q)<11*(p+w-q) := fun f => line s large f e (by omega) t
    rcases (show q=10 ∨ q=11 ∨ q=12 ∨ q=13 ∨ q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ 19≤q by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|zq <;> first | omega | (rcases (show w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ 5≤w by omega) with rfl|rfl|rfl|rfl|wq <;> omega)
  have :=cliff s a
  rcases (show q=7 ∨ q=8 ∨ q=9 ∨ 10≤q by omega) with rfl|rfl|rfl|lq <;> omega

theorem lift1d (s : Step r L x y z R p q w) (a : L≤x)
    (g : 2*x≤15*r) (d : 1*r≤2*z) (l : 11*r<2*x) (t : 2*x≤15*r) :
    2*(q-w)-13*(q-p)≤37*(p+q+w-27) := by
  have :=s.hp;have :=s.hw;have :=s.hr
  by_cases neg : p+q+w≤27
  · have :=lowTotal s neg
    have :=top s neg (by omega) d
    have :=right s (by omega) (by omega) (by omega) (by omega) d t
    have extra : p+q+w≤26 → 11*(q-p-w)<2*p*(2*q-27) := fun h => level s h _ _ (by omega) l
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

def rate1 (r x : Int) : Int := if 1*x≤3*r then 17 else if 3*x≤10*r then 21 else if 2*x≤11*r then 25 else 37

theorem lift1 (s : Step r L x y z R p q w) (a : L≤x)
    (g : 2*x≤15*r) (d : 1*r≤2*z) :
    2*(q-w)-13*(q-p)≤rate1 r x*(p+q+w-27) := by
  have :=s.hr;have :=s.hx
  unfold rate1
  split
  · apply lift1a s a g d <;> omega
  split
  · apply lift1b s a g d <;> omega
  split
  · apply lift1c s a g d <;> omega
  apply lift1d s a g d <;> omega
end E612.Lagoon
