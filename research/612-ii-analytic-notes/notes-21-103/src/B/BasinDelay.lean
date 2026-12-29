import BasinCover
namespace E612.Basin
open Hill Bank Bridge Lake
set_option maxHeartbeats 9200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}


def late (r t : Int) := min (t-12*r+36) (min (2*t-33*r+48) (3*t-50*r+10))
def charge (r t : Int) := min (36960*(25*late r t-13*t)) (5720*(12000-300*r))
def barrier (r t : Int) := charge r t + 40040*37*t

theorem advance (h : u≤v) : barrier r u+40040*37*(v-u)≤barrier r v := by
  have : charge r u≤charge r v := by unfold charge late;omega
  unfold barrier;omega

theorem not11 (s : Step r L x y z R p q w) (g : p+q+w≤27) (k : q≠15 ∨ p≠11) :
    13*mask r x L≤48*(13*L-late r (2*x+L)) := by
  have e := (lowTotal s g).1;have h :=s.hp;have i:=s.hw;have j:=s.hr;have b:=s.hL
  have m : mask r x L≤10*r := by unfold mask;omega
  have u :=edge s g
  have d : mask r x L≤0 ∨ 5*r+8<15*L := by
    have :=s.hx;unfold mask;omega
  unfold late
  by_cases v : 17≤q
  · rcases (show q=17 ∨ q=18 ∨ q=19 ∨ q=20 ∨ q=21 ∨ q=22 ∨ q=23 ∨ q=24 ∨ q=25 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  by_cases a : q=15
  · subst q
    have :=s.left;have :=s.first;have :=s.triple;have :=s.hx
    have yz : y≤30*r := by
      have :=Int.mul_pos s.hq s.hx
      have t:=s.first
      by_cases vv : 30*r<y
      · have :=Int.mul_lt_mul_of_pos_left vv s.hp;grind
      omega
    have :=Int.mul_nonneg (show 0≤10-p by omega) (show 0≤30*r-y by omega)
    have : 15*x+10*y≤300*r := by grind
    omega
  by_cases c : w=1
  · have :=single s g (by omega) c
    rcases (show q=14 ∨ q=16 by omega) with rfl|rfl <;> omega
  have :=nextEdge s g (by omega)
  rcases (show q=14 ∨ q=16 by omega) with rfl|rfl <;> omega

theorem eleven (s : Window r L x y z R 11 15 1) :
    barrier r (2*x+L)≤25*pool r R z := by
  have a:=s.left;have b:=s.right;have c:=s.first;have e:=s.triple;have hr:=s.hr
  have i:= (Shore.capExact s (by decide)).1
  have :=(Shore.bounds s.hx s.hp).2.2
  have :=(Shore.bounds s.hz s.hw).2.2
  have u:=single s.toStep (by decide) (by decide) rfl
  have v : 880*R≤ceilPrice r R+440*87*r := by unfold ceilPrice;omega
  have z0 : paid r R z=0 := by unfold paid;omega
  have f : late r (2*x+L)≤2*(2*x+L)-33*r+48 := by unfold late;omega
  unfold barrier charge pool line13;omega

theorem contactPrice (s : Window r L x y z R p q w) (a : L≤x) (g : p+q+w≤27) :
    barrier r (2*x+L)≤25*(pool r R z+40040*37*(p+q+w-27)) := by
  have u:=poolStep s.toStep a
  by_cases k : q=15 ∧ p=11
  · obtain ⟨rfl,rfl⟩:=k
    have h : w=1 := by have :=s.hw;omega
    subst w;have :=eleven s;omega
  suffices v : barrier r (2*x+L)≤25*pool r x L by omega
  have v : 880*x≤ceilPrice r x+440*87*r := by
    have :=s.hr;unfold ceilPrice;omega
  unfold barrier charge pool line13
  by_cases f : 12*r+1<x+L
  · have :=shieldWide s g f;omega
  have : paid r x L=0 := by unfold paid;omega
  have :=not11 s.toStep g (by omega);omega
end E612.Basin
