import AspenTrade
namespace E612.Aspen
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open E612.Myrtle
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z
  D H K M N J F V W C U S I T d s t n o : Int}

theorem piece0 (a : 0≤j) (b : j<378369) :
    5625≤rate 150 12900000 j := by
  have v : View 150 12900000 j 3 ((-4)*j+9037500) 3 15 3 := by
    have e : budget 3 15 3=180750 := by decide
    have f : budget 3 15 3=180750 := by decide
    constructor <;> first | decide | unfold speed;decide | rw [e];omega | rw [f];omega | unfold bend;omega | omega
  have x:=(least 150 12900000 j).1.2.2.2 _ _ _ _ _ v
  have y : tilt 150 j=13 := by unfold tilt;split <;> first |omega|split <;>omega
  unfold Pay at x;rw [y] at x;unfold speed bill at x;omega

theorem piece1 (a : 378369≤j) (b : j<1193371) :
    6429≤rate 150 12900000 j := by
  have v : View 150 12900000 j 6520008 ((-2999207)*j+16821625905990) 4 14 3 := by
    have e : budget 4 14 3=160800 := by decide
    have f : budget 3 14 4=120750 := by decide
    constructor <;> first | decide | unfold speed;decide | rw [e];omega | rw [f];omega | unfold bend;omega | omega
  have x:=(least 150 12900000 j).1.2.2.2 _ _ _ _ _ v
  have y : tilt 150 j=13 := by unfold tilt;split <;> first |omega|split <;>omega
  unfold Pay at x;rw [y] at x;unfold speed bill at x;omega

theorem piece2 (a : 1193371≤j) (b : j<1227679) :
    5000≤rate 150 12900000 j := by
  have v : View 150 12900000 j 10 ((-13)*j+36112500) 3 16 2 := by
    have e : budget 3 16 2=240750 := by decide
    have f : budget 2 16 3=160600 := by decide
    constructor <;> first | decide | unfold speed;decide | rw [e];omega | rw [f];omega | unfold bend;omega | omega
  have x:=(least 150 12900000 j).1.2.2.2 _ _ _ _ _ v
  have y : tilt 150 j=13 := by unfold tilt;split <;> first |omega|split <;>omega
  unfold Pay at x;rw [y] at x;unfold speed bill at x;omega

theorem piece3 (a : 1227679≤j) (b : j<1438505) :
    4650≤rate 150 12900000 j := by
  have v : View 150 12900000 j 8 ((3)*j+18112500) 5 14 3 := by
    have e : budget 5 14 3=200750 := by decide
    have f : budget 3 14 5=120750 := by decide
    constructor <;> first | decide | unfold speed;decide | rw [e];omega | rw [f];omega | unfold bend;omega | omega
  have x:=(least 150 12900000 j).1.2.2.2 _ _ _ _ _ v
  have y : tilt 150 j=13 := by unfold tilt;split <;> first |omega|split <;>omega
  unfold Pay at x;rw [y] at x;unfold speed bill at x;omega

theorem piece4 (a : 1438505≤j) (b : j<2077273) :
    6018≤rate 150 12900000 j := by
  have v : View 150 12900000 j 7 ((3)*j+9112500) 6 13 3 := by
    have e : budget 6 13 3=120600 := by decide
    have f : budget 3 13 6=60750 := by decide
    constructor <;> first | decide | unfold speed;decide | rw [e];omega | rw [f];omega | unfold bend;omega | omega
  have x:=(least 150 12900000 j).1.2.2.2 _ _ _ _ _ v
  have y : tilt 150 j=13 := by unfold tilt;split <;> first |omega|split <;>omega
  unfold Pay at x;rw [y] at x;unfold speed bill at x;omega

theorem piece5 (a : 2077273≤j) (b : j<2100000) :
    6900≤rate 150 12900000 j := by
  have v : View 150 12900000 j 5 ((1)*j+6045000) 5 14 2 := by
    have e : budget 5 14 2=200750 := by decide
    have f : budget 2 14 5=80600 := by decide
    constructor <;> first | decide | unfold speed;decide | rw [e];omega | rw [f];omega | unfold bend;omega | omega
  have x:=(least 150 12900000 j).1.2.2.2 _ _ _ _ _ v
  have y : tilt 150 j=13 := by unfold tilt;split <;> first |omega|split <;>omega
  unfold Pay at x;rw [y] at x;unfold speed bill at x;omega

theorem piece6 (a : 2100000≤j) (b : j<2742771) :
    6429≤rate 150 12900000 j := by
  have v : View 150 12900000 j 257108 ((-108843)*j+647399232000) 5 14 2 := by
    have e : budget 5 14 2=200750 := by decide
    have f : budget 2 14 5=80600 := by decide
    constructor <;> first | decide | unfold speed;decide | rw [e];omega | rw [f];omega | unfold bend;omega | omega
  have x:=(least 150 12900000 j).1.2.2.2 _ _ _ _ _ v
  have y : tilt 150 j=10 := by unfold tilt;split <;> first |omega|split <;>omega
  unfold Pay at x;rw [y] at x;unfold speed bill at x;omega

theorem piece7 (a : 2742771≤j) (b : j<2856429) :
    4500≤rate 150 12900000 j := by
  have v : View 150 12900000 j 5 ((1)*j+6045000) 6 14 2 := by
    have e : budget 6 14 2=240600 := by decide
    have f : budget 2 14 6=80600 := by decide
    constructor <;> first | decide | unfold speed;decide | rw [e];omega | rw [f];omega | unfold bend;omega | omega
  have x:=(least 150 12900000 j).1.2.2.2 _ _ _ _ _ v
  have y : tilt 150 j=10 := by unfold tilt;split <;> first |omega|split <;>omega
  unfold Pay at x;rw [y] at x;unfold speed bill at x;omega

theorem piece8 (a : 2856429≤j) (b : j<3760818) :
    6000≤rate 150 12900000 j := by
  have v : View 150 12900000 j 9 ((2)*j+6090000) 7 13 2 := by
    have e : budget 7 13 2=140350 := by decide
    have f : budget 2 13 7=40600 := by decide
    constructor <;> first | decide | unfold speed;decide | rw [e];omega | rw [f];omega | unfold bend;omega | omega
  have x:=(least 150 12900000 j).1.2.2.2 _ _ _ _ _ v
  have y : tilt 150 j=10 := by unfold tilt;split <;> first |omega|split <;>omega
  unfold Pay at x;rw [y] at x;unfold speed bill at x;omega

theorem piece9 (a : 3760818≤j) (b : j<4033707) :
    5625≤rate 150 12900000 j := by
  have v : View 150 12900000 j 1773772 ((-198587)*j+2495149925358) 5 15 1 := by
    have e : budget 5 15 1=300750 := by decide
    have f : budget 1 15 5=60350 := by decide
    constructor <;> first | decide | unfold speed;decide | rw [e];omega | rw [f];omega | unfold bend;omega | omega
  have x:=(least 150 12900000 j).1.2.2.2 _ _ _ _ _ v
  have y : tilt 150 j=10 := by unfold tilt;split <;> first |omega|split <;>omega
  unfold Pay at x;rw [y] at x;unfold speed bill at x;omega

theorem piece10 (a : 4033707≤j) (b : j<4200000) :
    6715≤rate 150 12900000 j := by
  have v : View 150 12900000 j 12 ((1)*j+6052500) 6 14 1 := by
    have e : budget 6 14 1=240600 := by decide
    have f : budget 1 14 6=40350 := by decide
    constructor <;> first | decide | unfold speed;decide | rw [e];omega | rw [f];omega | unfold bend;omega | omega
  have x:=(least 150 12900000 j).1.2.2.2 _ _ _ _ _ v
  have y : tilt 150 j=10 := by unfold tilt;split <;> first |omega|split <;>omega
  unfold Pay at x;rw [y] at x;unfold speed bill at x;omega

theorem piece11 (a : 4200000≤j) (b : j<4327990) :
    6429≤rate 150 12900000 j := by
  have v : View 150 12900000 j 127989 ((-121331)*j+618940801875) 6 14 1 := by
    have e : budget 6 14 1=240600 := by decide
    have f : budget 1 14 6=40350 := by decide
    constructor <;> first | decide | unfold speed;decide | rw [e];omega | rw [f];omega | unfold bend;omega | omega
  have x:=(least 150 12900000 j).1.2.2.2 _ _ _ _ _ v
  have y : tilt 150 j=6 := by unfold tilt;split <;> first |omega|split <;>omega
  unfold Pay at x;rw [y] at x;unfold speed bill at x;omega

theorem piece12 (a : 4327990≤j) (b : j<4479093) :
    4500≤rate 150 12900000 j := by
  have v : View 150 12900000 j 12 ((1)*j+6052500) 7 14 1 := by
    have e : budget 7 14 1=280350 := by decide
    have f : budget 1 14 7=40350 := by decide
    constructor <;> first | decide | unfold speed;decide | rw [e];omega | rw [f];omega | unfold bend;omega | omega
  have x:=(least 150 12900000 j).1.2.2.2 _ _ _ _ _ v
  have y : tilt 150 j=6 := by unfold tilt;split <;> first |omega|split <;>omega
  unfold Pay at x;rw [y] at x;unfold speed bill at x;omega

theorem piece13 (a : 4479093≤j) (b : j<5253029) :
    5683≤rate 150 12900000 j := by
  have v : View 150 12900000 j 11 ((1)*j+3052500) 8 13 1 := by
    have e : budget 8 13 1=160000 := by decide
    have f : budget 1 13 8=20350 := by decide
    constructor <;> first | decide | unfold speed;decide | rw [e];omega | rw [f];omega | unfold bend;omega | omega
  have x:=(least 150 12900000 j).1.2.2.2 _ _ _ _ _ v
  have y : tilt 150 j=6 := by unfold tilt;split <;> first |omega|split <;>omega
  unfold Pay at x;rw [y] at x;unfold speed bill at x;omega

theorem piece14 (a : 5253029≤j) (b : j<6007501) :
    4500≤rate 150 12900000 j := by
  have v : View 150 12900000 j 12 ((1)*j+6052500) 7 14 1 := by
    have e : budget 7 14 1=280350 := by decide
    have f : budget 1 14 7=40350 := by decide
    constructor <;> first | decide | unfold speed;decide | rw [e];omega | rw [f];omega | unfold bend;omega | omega
  have x:=(least 150 12900000 j).1.2.2.2 _ _ _ _ _ v
  have y : tilt 150 j=6 := by unfold tilt;split <;> first |omega|split <;>omega
  unfold Pay at x;rw [y] at x;unfold speed bill at x;omega

theorem piece15 (a : 6007501≤j) (b : j<8006731) :
    3863≤rate 150 12900000 j := by
  have v : View 150 12900000 j 11 ((1)*j+3052500) 9 13 1 := by
    have e : budget 9 13 1=180000 := by decide
    have f : budget 1 13 9=20350 := by decide
    constructor <;> first | decide | unfold speed;decide | rw [e];omega | rw [f];omega | unfold bend;omega | omega
  have x:=(least 150 12900000 j).1.2.2.2 _ _ _ _ _ v
  have y : tilt 150 j=6 := by unfold tilt;split <;> first |omega|split <;>omega
  unfold Pay at x;rw [y] at x;unfold speed bill at x;omega

theorem piece16 (a : 8006731≤j) (b : j<8400000) :
    2432≤rate 150 12900000 j := by
  have v : View 150 12900000 j 12 ((1)*j+6052500) 8 14 1 := by
    have e : budget 8 14 1=320000 := by decide
    have f : budget 1 14 8=40350 := by decide
    constructor <;> first | decide | unfold speed;decide | rw [e];omega | rw [f];omega | unfold bend;omega | omega
  have x:=(least 150 12900000 j).1.2.2.2 _ _ _ _ _ v
  have y : tilt 150 j=6 := by unfold tilt;split <;> first |omega|split <;>omega
  unfold Pay at x;rw [y] at x;unfold speed bill at x;omega

theorem piece17 (a : 8400000≤j) (b : j<10610000) :
    1800≤rate 150 12900000 j := by
  exact (least 150 12900000 j).1.2.1 (by omega)

end E612.Aspen
