import BasinSum
namespace E612.Basin
open Hill Bank Bridge Lake
set_option maxHeartbeats 9200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}


theorem edge (s : Step r L x y z R p q w) (g : p+q+w≤27) :
    (2*q-26)*x≤(26-q)*((2*q-27)*r+q-17+L) := by
  have e := (lowTotal s g).1;have h :=s.hp;have i:=s.hw;have j:=s.hr;have b:=s.hL
  have l:=s.left;have a:=s.first;have t:=s.triple;have hx:=s.hx
  have m : (q-p)*x≤p*((2*q-27)*r+9-p+L) := by
    have :=congrArg (fun u => p*u) l;have :=congrArg (fun u => p*u) t;grind
  have v := Int.mul_nonneg (show 0≤2*q-28 by omega) (show 0≤r by omega)
  have := Int.mul_nonneg (show 0≤26-q-p by omega)
    (show 0≤x+(2*q-27)*r+9-(26-q)-p+L by grind)
  grind

def front (r t : Int) := min (t-12*r+36) (min (2*t-33*r+22) (3*t-50*r+10))

theorem face (s : Step r L x y z R p q w) (g : p+q+w≤27) :
    front r (2*x+L)≤13*L := by
  have e := (lowTotal s g).1;have h :=s.hp;have i:=s.hw;have j:=s.hr;have b:=s.hL
  have a:=edge s g
  unfold front
  rcases (show q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ q=19 ∨ q=20 ∨ q=21 ∨ q=22 ∨ q=23 ∨ q=24 ∨ q=25 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem broad (s : Window r L x y z R p q w) (g : p+q+w≤27)
    (f : 12*r+1<x+L) :
    (x≤11*(r-1)) ∨ (x+L≤13*r-39 ∧ x≤6*(r-3+L)) := by
  have c := (Shore.capExact s g).1
  have e := (lowTotal s.toStep g).1;have h :=s.hp;have i:=s.hw;have j:=s.hr
  have v :=(Shore.bounds s.hx s.hp).2.2
  have u :=(Shore.bounds s.hz s.hw).2.2
  have a:=s.left
  by_cases b : p≤11
  · have :=Int.mul_le_mul_of_nonneg_right (show Shore.cl x p≤r-1 by omega) (show 0≤p by omega)
    have :=Int.mul_le_mul_of_nonneg_left b (show 0≤r-1 by omega)
    left;grind
  have eq : p=12 ∧ q=14 ∧ w=1 := by omega
  obtain ⟨rfl,rfl,rfl⟩:=eq
  have :=edge s.toStep g
  right;omega

theorem cap (s : Window r L x y z R p q w) (g : p+q+w≤27)
    (f : 12*r+1<x+L) :
    -300*r+12000≤7*(25*(2*x+13*L)-37*(2*x+L))-300*paid r x L := by
  have :=broad s g f;have :=s.hr
  unfold paid;omega
end E612.Basin
