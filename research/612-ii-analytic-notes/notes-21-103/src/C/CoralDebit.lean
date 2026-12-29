import CoralCharge
namespace E612.Coral
open Bridge Bank Hill Reef
set_option maxHeartbeats 8800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F g k a b c e i j h n u t m X Y Z U V : Int}
variable {P : Int → Int → Rat}

theorem climb1 (c : Int) (g : X≤Y) :
    13*(Y-X)≤one c Y-one c X := by unfold one;omega

theorem climb2 (b c : Int) (g : X≤Y) :
    273*(Y-X)≤two b c Y-two b c X := by
  have :=climb1 b g
  have :=climb1 (25*c) (X:=min (25*X) (21*X+4*b))
    (Y:=min (25*Y) (21*Y+4*b)) (by omega)
  unfold two;omega

theorem climb3 (a b c : Int) (g : X≤Y) :
    5187*(Y-X)≤three a b c Y-three a b c X := by
  have :=climb1 a g
  have :=climb1 (25*c) (X:=min (25*X) (17*X+8*a))
    (Y:=min (25*Y) (17*Y+8*a)) (by omega)
  have :=climb2 (25*b) (25*c) (X:=min (25*X) (19*X+6*a))
    (Y:=min (25*Y) (19*Y+6*a)) (by omega)
  unfold three;omega

theorem below (s : Step r L x y z R p q w) (m : p+q+w≤26) (q0 : 15≤q) :
    4*x≤33*r+11*L-22 := by
  have h:=lowTotal s (by omega);have :=s.hp;have :=s.hw;have :=s.hL;have :=s.hr
  have z:=frontMax (k:=25-q) s (by omega) h.1 (by omega)
  rcases (show q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ q=19 ∨ q=20 ∨ q=21 ∨ q=22 ∨ q=23 ∨ q=24 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem debit (s : Step r L x y z R p q w) (m : p+q+w≤26) :
    286650*(27-p-q-w)≤shell r R z-shell r x L := by
  have h:=lowTotal s (by omega);have :=s.hw;have :=s.hL
  have :=s.left;have :=s.right
  have d3 : 404586*(27-p-q-w)≤V3 r R z-V3 r x L := by
    have d : 78*(27-p-q-w)≤X3 R z-X3 x L := by unfold X3;omega
    have :=climb3 (f3 r) (f2 r) (f1 r) (X:=X3 x L) (Y:=X3 R z) (by omega)
    unfold V3;omega
  by_cases u : q=14
  · have a : x≤6*r+6*L-18 := by
      have :=quietLocation s (by omega);omega
    rw [face3 (by omega) a]
    unfold shell;omega
  have u0 : 15≤q := by omega
  have :=face2 (by omega) (below s m u0)
  have d2 : 286650*(27-p-q-w)≤V2 r R z-V2 r x L := by
    have d : 42*(27-p-q-w)≤X2 R z-X2 x L := by unfold X2;omega
    have :=climb2 (f2 r) (f1 r) (X:=X2 x L) (Y:=X2 R z) (by omega)
    unfold V2;omega
  unfold shell;omega

theorem priceWindow (s : Window r L x y z R p q w) :
    shell r x L-shell r R z ≤
    2343750*(p+q+w-27)+2057100*max 0 (27-p-q-w) := by
  by_cases a : 27≤p+q+w
  · have :=gain s.toStep a;omega
  have :=debit s.toStep (by omega);omega

theorem priceRoad {U : Region} (t : Road r U x L A B i j) :
    shell r x L-shell r A B≤2343750*i+2057100*j := by
  induction t with
  | stop v => omega
  | move v s t ih => have :=priceWindow s;omega

theorem pricePacked (hr : 16≤r) (g : Packed r x L A B i j) :
    shell r x L-shell r A B≤2343750*i+2057100*j :=
  priceRoad (restore hr g)

end E612.Coral
