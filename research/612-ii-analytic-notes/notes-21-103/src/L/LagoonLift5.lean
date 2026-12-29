import LagoonEdges
namespace E612.Lagoon
open Bridge Bank Hill Reef Lake
set_option maxHeartbeats 8800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F g k a b c e i j h n u t m X Y Z U V M N I J : Int}
variable {P : Int → Int → Rat}

theorem lift5a (s : Step r L x y z R p q w) (a : L≤x)
    (g : 2*x≤15*r) (d : 3*r≤2*z) (l : 0*r<1*x) (t : 1*x≤5*r) :
    4*(q-w)-11*(q-p)≤14*(p+q+w-27) := by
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

theorem lift5b (s : Step r L x y z R p q w) (a : L≤x)
    (g : 2*x≤15*r) (d : 3*r≤2*z) (l : 5*r<1*x) (t : 1*x≤6*r) :
    4*(q-w)-11*(q-p)≤20*(p+q+w-27) := by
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
    have edge : q≤13 → 1*p*(27-2*q)<6*(p+w-q) := fun f => line s large f e (by omega) t
    rcases (show q=10 ∨ q=11 ∨ q=12 ∨ q=13 ∨ q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ 19≤q by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|zq <;> first | omega | (rcases (show w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ 5≤w by omega) with rfl|rfl|rfl|rfl|wq <;> omega)
  have :=cliff s a
  rcases (show q=7 ∨ q=8 ∨ q=9 ∨ 10≤q by omega) with rfl|rfl|rfl|lq <;> omega

theorem lift5c (s : Step r L x y z R p q w) (a : L≤x)
    (g : 2*x≤15*r) (d : 3*r≤2*z) (l : 6*r<1*x) (t : 2*x≤15*r) :
    4*(q-w)-11*(q-p)≤29*(p+q+w-27) := by
  have :=s.hp;have :=s.hw;have :=s.hr
  by_cases neg : p+q+w≤27
  · have :=lowTotal s neg
    have :=top s neg (by omega) d
    have :=right s (by omega) (by omega) (by omega) (by omega) d t
    have extra : p+q+w≤26 → 6*(q-p-w)<1*p*(2*q-27) := fun h => level s h _ _ (by omega) l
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

def rate5 (r x : Int) : Int := if 1*x≤5*r then 14 else if 1*x≤6*r then 20 else 29

theorem lift5 (s : Step r L x y z R p q w) (a : L≤x)
    (g : 2*x≤15*r) (d : 3*r≤2*z) :
    4*(q-w)-11*(q-p)≤rate5 r x*(p+q+w-27) := by
  have :=s.hr;have :=s.hx
  unfold rate5
  split
  · apply lift5a s a g d <;> omega
  split
  · apply lift5b s a g d <;> omega
  apply lift5c s a g d <;> omega
end E612.Lagoon
