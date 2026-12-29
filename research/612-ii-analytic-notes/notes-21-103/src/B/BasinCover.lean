import BasinMotion
namespace E612.Basin
open Hill Bank Bridge Lake
set_option maxHeartbeats 9200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}


theorem nextEdge (s : Step r L x y z R p q w) (g : p+q+w≤27) (c : 2≤w) :
    (2*q-25)*x≤(25-q)*((2*q-27)*r+q-16+L) := by
  have e := (lowTotal s g).1;have h :=s.hp;have i:=s.hw;have j:=s.hr;have b:=s.hL
  have l:=s.left;have a:=s.first;have t:=s.triple;have hx:=s.hx
  have m : (q-p)*x≤p*((2*q-27)*r+9-p+L) := by
    have :=congrArg (fun u => p*u) l;have :=congrArg (fun u => p*u) t;grind
  have v := Int.mul_nonneg (show 0≤2*q-28 by omega) (show 0≤r by omega)
  have := Int.mul_nonneg (show 0≤25-q-p by omega)
    (show 0≤x+(2*q-27)*r+9-(25-q)-p+L by grind)
  grind

theorem shield (s : Step r L x y z R p q w) (g : p+q+w≤27) :
    13*mask r x L≤48*(13*L-front r (2*x+L)) := by
  have e := (lowTotal s g).1;have h :=s.hp;have i:=s.hw;have j:=s.hr;have b:=s.hL
  by_cases u : mask r x L≤0
  · have :=face s g;omega
  have d : mask r x L≤10*r ∧ 5*r+8<15*L := by
    have :=s.hx;unfold mask at *;omega
  by_cases f : 17≤q
  · have :=edge s g
    unfold front
    rcases (show q=17 ∨ q=18 ∨ q=19 ∨ q=20 ∨ q=21 ∨ q=22 ∨ q=23 ∨ q=24 ∨ q=25 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  by_cases c : w=1
  · have :=single s g (by omega) c;omega
  have :=nextEdge s g (by omega)
  unfold front
  rcases (show q=14 ∨ q=15 ∨ q=16 by omega) with rfl|rfl|rfl <;> omega

theorem shieldWide (s : Window r L x y z R p q w) (g : p+q+w≤27)
    (f : 12*r+1<x+L) :
    4*(-300*r+12000)+175*mask r x L≤
      28*(25*(2*x+13*L)-37*(2*x+L))-1200*paid r x L := by
  have j:=s.hr
  have b : mask r x L≤10*r := by unfold mask;omega
  by_cases h : x≤11*(r-1)
  · unfold paid;omega
  have c := (Shore.capExact s g).1
  have e := (lowTotal s.toStep g).1;have hp :=s.hp;have i:=s.hw
  have v :=(Shore.bounds s.hx s.hp).2.2
  have d : 12≤p := by
    by_cases u : p≤11
    · have :=Int.mul_le_mul_of_nonneg_right (show Shore.cl x p≤r-1 by omega) (show 0≤p by omega)
      have :=Int.mul_le_mul_of_nonneg_left u (show 0≤r-1 by omega)
      exfalso;apply h;grind
    omega
  have :=single s.toStep g (by omega) (by omega)
  have :=cap s g f;omega

theorem poolOpen (s : Window r L x y z R p q w) (g : p+q+w≤27) :
    wall r (2*x+L)≤25*pool r x L := by
  have v : 880*x≤ceilPrice r x+440*87*r := by
    have :=s.hr;unfold ceilPrice;omega
  unfold wall bound pool line13
  by_cases f : 12*r+1<x+L
  · have :=shieldWide s g f;omega
  have : paid r x L=0 := by unfold paid;omega
  have :=shield s.toStep g;omega

theorem firstPool (t : Below r A B X Y M N h) :
    (2*A+B-25*h≤2*X+Y ∧ N=0) ∨
    wall r (2*A+B-25*h)≤25*(pool r X Y-40040*37*(h-M)) := by
  induction t with
  | stop a b => left;omega
  | @move L x y z R p q w C D M N h a b s t ih =>
    by_cases v : p+q+w≤27
    · have l:=poolOpen s v
      have g:=slopeMin (r:=r) (by omega : 2*x+L-25*h≤2*x+L)
      have :=poolStep s.toStep a;have :=flow (forget t)
      right;omega
    have d:2*x+L-25*h≤2*R+z-25*(h-(p+q+w-27)) := by
      have :=s.hw;have :=s.left;have :=s.right;omega
    rcases ih with c|c
    · left;omega
    have :=slopeMin (r:=r) d
    right;omega

theorem glue (t : Below r A B X Y h N h)
    (s : Window r Y X y z R p q w) (g : p+q+w≤27) :
    wall r (2*A+B-25*h)≤25*pool r X Y := by
  rcases firstPool t with v|v
  · have :=slopeMin (r:=r) v.1;have :=poolOpen s g;omega
  omega


end E612.Basin
