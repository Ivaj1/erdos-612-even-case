import CoralSlope
import LakePair
namespace E612.Coral
open Bridge Bank Hill Reef
set_option maxHeartbeats 8800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F g k a b c e i j h n u t m X Y Z U V : Int}
variable {P : Int → Int → Rat}

def one (c X : Int) := min (25*X) (13*X+12*c)
def two (b c X : Int) := max (25*one b X) (one (25*c) (min (25*X) (21*X+4*b)))
def three (a b c X : Int) :=
  max (625*one a X) (max
    (two (25*b) (25*c) (min (25*X) (19*X+6*a)))
    (25*one (25*c) (min (25*X) (17*X+8*a))))

theorem hom1 : one (25*c) (25*X)=25*one c X := by unfold one;omega
theorem hom2 : two (25*b) (25*c) (25*X)=25*two b c X := by unfold two one;omega

theorem mono1 (g : X≤Y) : one c X≤one c Y := by unfold one;omega
theorem mono2 (g : X≤Y) : two b c X≤two b c Y := by unfold two one;omega

theorem drop1 (c X Y : Int) : one c X-one c Y≤max 0 (25*(X-Y)) := by
  unfold one;omega
theorem drop2 (b c X Y : Int) : two b c X-two b c Y≤max 0 (625*(X-Y)) := by
  have :=drop1 b X Y
  have :=drop1 (25*c) (min (25*X) (21*X+4*b)) (min (25*Y) (21*Y+4*b))
  unfold two;omega
theorem drop3 (a b c X Y : Int) : three a b c X-three a b c Y≤max 0 (15625*(X-Y)) := by
  have :=drop1 a X Y
  have :=drop1 (25*c) (min (25*X) (17*X+8*a)) (min (25*Y) (17*Y+8*a))
  have :=drop2 (25*b) (25*c) (min (25*X) (19*X+6*a)) (min (25*Y) (19*Y+6*a))
  unfold three;omega

theorem outer1 (X : Int) (s : c≤Y) : one c X-one c Y≤max 0 (13*(X-Y)) := by
  unfold one;omega
theorem outer2 (X : Int) (s : b≤Y) (f : 25*c≤21*Y+4*b) :
    two b c X-two b c Y≤max 0 (325*(X-Y)) := by
  have :=outer1 X s
  have :=outer1 (min (25*X) (21*X+4*b)) f
  unfold two;rw [show min (25*Y) (21*Y+4*b)=21*Y+4*b by omega];omega
theorem outer3 (X : Int) (s : a≤Y) (f : 25*b≤19*Y+6*a)
    (d : 25*c≤17*Y+8*a) (e : 625*c≤399*Y+126*a+100*b) :
    three a b c X-three a b c Y≤max 0 (8125*(X-Y)) := by
  have :=outer1 X s
  have :=outer1 (min (25*X) (17*X+8*a)) d
  have :=outer2 (c:=25*c) (min (25*X) (19*X+6*a)) f (by omega)
  unfold three
  rw [show min (25*Y) (19*Y+6*a)=19*Y+6*a by omega,
      show min (25*Y) (17*Y+8*a)=17*Y+8*a by omega]
  omega
end E612.Coral
