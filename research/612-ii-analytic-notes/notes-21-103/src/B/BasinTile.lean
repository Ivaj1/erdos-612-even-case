import BasinDelay
namespace E612.Basin
open Hill Bank Bridge Lake
set_option maxHeartbeats 9200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}


def later (r t : Int) := min (t-12*r+36) (min (2*t-33*r+60) (3*t-50*r+10))
def threshold (r k : Int) := 22*((3*r-3+k)/4)+k-1
def tile (r k t : Int) :=
  min (36960*(25*later r t-13*t))
    (min (5720*(12000-300*r)) (40040*(732+222*k-198*r))) + 40040*37*t

theorem jump (h : u≤v) : tile r k u+40040*37*(v-u)≤tile r k v := by
  unfold tile later;omega

theorem avoid (s : Step r L x y z R p q w) (g : p+q+w≤27) (k : q≠15 ∨ p≠11) :
    13*mask r x L≤48*(13*L-later r (2*x+L)) := by
  have e := (lowTotal s g).1;have h :=s.hp;have i:=s.hw;have j:=s.hr;have b:=s.hL
  have m : mask r x L≤10*r := by unfold mask;omega
  have u :=edge s g
  have d : mask r x L≤0 ∨ 5*r+8<15*L := by
    have :=s.hx;unfold mask;omega
  unfold later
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

theorem delay11 (s : Window r L x y z R 11 15 1)
    (cut : threshold r k<2*x+L) :
    tile r k (2*x+L)≤25*pool r R z := by
  have a:=s.left;have b:=s.right;have c:=s.first;have e:=s.triple;have hr:=s.hr
  have i:= (Shore.capExact s (by decide)).1
  have :=(Shore.bounds s.hx s.hp).2.2
  have :=(Shore.bounds s.hz s.hw).2.2
  have u:=single s.toStep (by decide) (by decide) rfl
  have v : 880*R≤ceilPrice r R+440*87*r := by unfold ceilPrice;omega
  have z0 : paid r R z=0 := by unfold paid;omega
  have p :=(Shore.own s).2
  unfold Shore.H at p
  have g : k≤L := by
    by_cases h : L<k
    · have d : Shore.cl x 11≤(3*r-3+k)/4 := by omega
      unfold threshold at cut;omega
    omega
  unfold tile pool line13;omega

theorem tiled (s : Window r L x y z R p q w) (a : L≤x) (g : p+q+w≤27) (cut : threshold r k<2*x+L) :
    tile r k (2*x+L)≤25*(pool r R z+40040*37*(p+q+w-27)) := by
  have u:=poolStep s.toStep a
  by_cases kk : q=15 ∧ p=11
  · obtain ⟨rfl,rfl⟩:=kk
    have h : w=1 := by have :=s.hw;omega
    subst w;have :=delay11 s cut;omega
  suffices v : tile r k (2*x+L)≤25*pool r x L by omega
  have v : 880*x≤ceilPrice r x+440*87*r := by
    have :=s.hr;unfold ceilPrice;omega
  unfold tile pool line13
  by_cases f : 12*r+1<x+L
  · have :=shieldWide s g f;omega
  have : paid r x L=0 := by unfold paid;omega
  have :=avoid s.toStep g (by omega);omega

theorem refined (t : Below r A B X Y M N h) (cut : threshold r k<2*A+B-25*h) :
    (2*A+B-25*h≤2*X+Y ∧ N=0) ∨
    tile r k (2*A+B-25*h)≤25*(pool r X Y-40040*37*(h-M)) := by
  induction t with
  | stop a b => left;omega
  | @move L x y z R p q w C D M N h a b s t ih =>
    by_cases v : p+q+w≤27
    · have l:=tiled s a v (k:=k) (by omega)
      have g:=jump (r:=r) (k:=k) (by omega : 2*x+L-25*h≤2*x+L)
      have :=flow (forget t)
      right;omega
    have d:2*x+L-25*h≤2*R+z-25*(h-(p+q+w-27)) := by
      have :=s.hw;have :=s.left;have :=s.right;omega
    rcases ih (by omega) with c|c
    · left;omega
    have :=jump (r:=r) (k:=k) d
    right;omega

end E612.Basin
