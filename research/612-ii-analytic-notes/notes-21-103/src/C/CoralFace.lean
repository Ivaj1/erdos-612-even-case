import CoralLines
namespace E612.Coral
open Bridge Bank Hill Reef
set_option maxHeartbeats 8800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F g k a b c e i j h n u t m X Y Z U V : Int}
variable {P : Int → Int → Rat}

def X1 (x L : Int) := 12*x+30*L
def X2 (x L : Int) := 12*x+42*L
def X3 (x L : Int) := 12*x+78*L
def f1 (r : Int) := 100*r-20
def f2 (r : Int) := 99*r-66
def f3 (r : Int) := 72*r-216
def base (x L : Int) := 15625*(12*x+6*L)
def V1 (r x L : Int) := 625*one (f1 r) (X1 x L)
def V2 (r x L : Int) := 25*two (f2 r) (f1 r) (X2 x L)
def V3 (r x L : Int) := three (f3 r) (f2 r) (f1 r) (X3 x L)
def shell (r x L : Int) := max (base x L) (max (V1 r x L) (max (V2 r x L) (V3 r x L)))

theorem face1 (l : 0≤L) (h : 3*x≤25*r+5*L-5) : base x L≤V1 r x L := by
  unfold base V1 one f1 X1;omega
theorem face2 (l : 0≤L) (h : 4*x≤33*r+11*L-22) :
    base x L≤V2 r x L ∧ V1 r x L≤V2 r x L := by
  have t : 25*X1 x L≤min (25*X2 x L) (21*X2 x L+4*f2 r) := by unfold X1 X2 f2;omega
  have z:=mono1 (c:=25*f1 r) t
  rw [hom1] at z
  have d : base x L≤625*one (f2 r) (X2 x L) := by unfold base one X2 f2;omega
  unfold V1 V2 two;omega
theorem face3 (l : 0≤L) (h : x≤6*r+6*L-18) : shell r x L=V3 r x L := by
  have t : 25*X1 x L≤min (25*X3 x L) (17*X3 x L+8*f3 r) := by unfold X1 X3 f3;omega
  have u : 25*X2 x L≤min (25*X3 x L) (19*X3 x L+6*f3 r) := by unfold X2 X3 f3;omega
  have z:=mono1 (c:=25*f1 r) t
  have w:=mono2 (b:=25*f2 r) (c:=25*f1 r) u
  rw [hom1] at z;rw [hom2] at w
  have d : base x L≤625*one (f3 r) (X3 x L) := by unfold base one X3 f3;omega
  unfold shell V1 V2 V3 three;omega

theorem inactive (h : 6*r+6*L-18≤x) :
    V3 r x L≤max (base x L) (max (V1 r x L) (V2 r x L)) := by
  have t : min (25*X3 x L) (17*X3 x L+8*f3 r)≤25*X1 x L := by unfold X1 X3 f3;omega
  have u : min (25*X3 x L) (19*X3 x L+6*f3 r)≤25*X2 x L := by unfold X2 X3 f3;omega
  have z:=mono1 (c:=25*f1 r) t
  have w:=mono2 (b:=25*f2 r) (c:=25*f1 r) u
  rw [hom1] at z;rw [hom2] at w
  have d : 625*one (f3 r) (X3 x L)≤base x L := by unfold base one X3 f3;omega
  unfold V1 V2 V3 three;omega
end E612.Coral
