import LagoonLoss
namespace E612.Lagoon
open Bridge Bank Hill Reef Lake
set_option maxHeartbeats 8800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F g k a b c e i j h n u t m X Y Z U V M N I J : Int}
variable {P : Int → Int → Rat}

theorem bands (s : Step r L x y z R p q w) (g : 2*x≤15*r) (d : L≤x) :
    wall r R z ≤ wall r x L + 48*(p+q+w-27) ∧
    arch r R z ≤ arch r x L + 16*(p+q+w-27) := by
  have:=horizontal s d;have:=s.left;have:=s.right;have:=s.hp;have:=s.hw;have:=low s
  unfold wall arch
  by_cases c : w≤q
  · have l:=lowQ s g c
    rcases (show q=10 ∨ q=11 ∨ 12≤q by omega) with rfl|rfl|e
    · have :=line s (by omega) (by omega) c (by omega) g;omega
    · have :=line s (by omega) (by omega) c (by omega) g;omega
    omega
  omega

def area (u h : Int) : Int := max 0 (u+48*h)-max 0 u
def credit (r x L h : Int) : Int :=
  48*102*h+
  9*area (48*(x-r)) h+
  7*area (48*(x-(8*r)/5)) h+
  8*area (48*(x-(9*r)/4)) h+
  24*area (wall r x L) h+
  24*area (3*arch r x L) h+
  96*area (48*(x-(11*r)/2)) h

theorem clear (r x L : Int) : credit r x L 0=0 := by simp [credit,area]
theorem stepArea (g : 0≤h) (u : m≤h) (v : B≤A+48*m) :
    area B (h-m)≤area A h - 48*(if 0<A then m else 0) := by
  unfold area;split <;> omega
theorem lower (g : 0≤h) (r x L : Int) : 48*102*h≤credit r x L h := by
  have v (t : Int) : 0≤area t h := by unfold area;omega
  unfold credit
  have :=v (48*(x-r));have :=v (48*(x-(8*r)/5));have :=v (48*(x-(9*r)/4))
  have :=v (wall r x L);have :=v (3*arch r x L);have :=v (48*(x-(11*r)/2))
  omega

theorem shift (hr : 16≤r) (l : 1≤L) (d : R≤x+m)
    (w1 : wall r R z ≤ wall r x L + 48*m)
    (w2 : arch r R z ≤ arch r x L + 16*m) (g : 0≤h) (u : m≤h) :
    credit r R z (h-m)≤credit r x L h-48*(slope r x L*m) := by
  have base (i : Int) : area (48*(R-i)) (h-m)≤area (48*(x-i)) h-48*((if i<x then (1:Int) else 0)*m) := by
    have :=stepArea (A:=48*(x-i)) (B:=48*(R-i)) g u (by omega)
    split <;> split at this <;> omega
  have a:=base r;have b:=base (8*r/5);have c:=base (9*r/4);have f:=base (11*r/2)
  have e:=stepArea g u w1
  have t:=stepArea (A:=3*arch r x L) (B:=3*arch r R z) g u (by omega)
  rw [independent hr l]
  unfold credit
  have j : 0<3*arch r x L ↔ 0<arch r x L := by omega
  have k : 8*r/5<x ↔ 8*r<5*x := by omega
  have n : 9*r/4<x ↔ 9*r<4*x := by omega
  have v : 11*r/2<x ↔ 11*r<2*x := by omega
  simp only [j,k,n,v] at a b c e f t ⊢
  grind

theorem price (s : Step r L x y z R p q w) (g : 2*x≤15*r) (d : L≤x) :
    due p q w≤slope r x L*(p+q+w-27) := by
  by_cases t : p+q+w≤26
  · exact lose s t
  exact receive s d g (by omega)
end E612.Lagoon
