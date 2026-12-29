import LagoonSheets
namespace E612.Lagoon
open Bridge Bank Hill Reef Lake
set_option maxHeartbeats 8800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F g k a b c e i j h n u t m X Y Z U V M N I J : Int}
variable {P : Int → Int → Rat}

theorem ordered (hr : 16≤r) (g : 0≤h) (x L : Int) :
    pay1 r x L h≤credit r x L h ∧ pay2 r x L h≤pay1 r x L h ∧ pay3 r x L h≤pay2 r x L h ∧
    pay4 r x L h≤pay3 r x L h ∧ pay5 r x L h≤pay4 r x L h ∧
    pay6 r x L h≤pay5 r x L h ∧ pay7 r x L h≤pay6 r x L h := by
  have b1:=areaMono (A:=48*x-144*r) (B:=48*(x-r)) g (by omega)
  have b2:=areaMono (A:=48*x-144*r) (B:=48*(x-(8*r)/5)) g (by omega)
  have b3:=areaMono (A:=48*x-144*r) (B:=48*(x-(9*r)/4)) g (by omega)
  have b4:=areaMono (A:=48*x-160*r) (B:=wall r x L) g (by unfold wall;omega)
  have b5:=areaMono (A:=48*x-264*r) (B:=48*(x-(11*r)/2)) g (by omega)
  have b6:=areaBounds g (3*arch r x L)
  have i0:=areaBounds g (48*x-144*r)
  have i1:=areaBounds g (48*x-160*r)
  have i2:=areaBounds g (48*x-240*r)
  have i3:=areaBounds g (48*x-264*r)
  have i4:=areaBounds g (48*x-288*r)
  have i5:=areaBounds g (48*x-312*r)
  have j0:=areaMono (A:=48*x-240*r) (B:=48*x-144*r) g (by omega)
  have j1:=areaMono (A:=48*x-240*r) (B:=48*x-160*r) g (by omega)
  have j2:=areaMono (A:=48*x-312*r) (B:=48*x-240*r) g (by omega)
  have j3:=areaMono (A:=48*x-288*r) (B:=48*x-240*r) g (by omega)
  unfold pay1 pay2 pay3 pay4 pay5 pay6 pay7 credit
  omega


theorem change1 : Trigger field0 field1 trigger1 := by
  intro r x L h hr h0 v
  have :=ordered hr h0 x L
  unfold field0 field1 plane at v
  unfold trigger1
  omega

theorem change2 : Trigger field1 field2 trigger2 := by
  intro r x L h hr h0 v
  have :=ordered hr h0 x L
  unfold field1 field2 plane at v
  unfold trigger2
  omega

theorem change3 : Trigger field2 field3 trigger3 := by
  intro r x L h hr h0 v
  have :=ordered hr h0 x L
  unfold field2 field3 plane at v
  unfold trigger3
  omega

theorem change4 : Trigger field3 field4 trigger4 := by
  intro r x L h hr h0 v
  have :=ordered hr h0 x L
  unfold field3 field4 plane at v
  unfold trigger4
  omega

theorem change5 : Trigger field4 field5 trigger5 := by
  intro r x L h hr h0 v
  have :=ordered hr h0 x L
  unfold field4 field5 plane at v
  unfold trigger5
  omega

theorem change6 : Trigger field5 field6 trigger6 := by
  intro r x L h hr h0 v
  have :=ordered hr h0 x L
  unfold field5 field6 plane at v
  unfold trigger6
  omega

theorem change7 : Trigger field6 field7 trigger7 := by
  intro r x L h hr h0 v
  have :=ordered hr h0 x L
  unfold field6 field7 plane at v
  unfold trigger7
  omega

def acc0 := field0
def g0 := curve0
theorem ok0 : Safe plain acc0 g0 := safe0

def acc1 := meet acc0 field1
def g1 := clip g0 curve1
theorem ok1 : Safe plain acc1 g1 :=
  mix ok0 safe1 change1

def acc2 := meet acc1 field2
def g2 := clip g1 curve2
theorem ok2 : Safe plain acc2 g2 :=
  mix ok1 safe2 (nextOn change2)

def acc3 := meet acc2 field3
def g3 := clip g2 curve3
theorem ok3 : Safe plain acc3 g3 :=
  mix ok2 safe3 (nextOn change3)

def acc4 := meet acc3 field4
def g4 := clip g3 curve4
theorem ok4 : Safe plain acc4 g4 :=
  mix ok3 safe4 (nextOn change4)

def acc5 := meet acc4 field5
def g5 := clip g4 curve5
theorem ok5 : Safe plain acc5 g5 :=
  mix ok4 safe5 (nextOn change5)

def acc6 := meet acc5 field6
def g6 := clip g5 curve6
theorem ok6 : Safe plain acc6 g6 :=
  mix ok5 safe6 (nextOn change6)

def acc7 := meet acc6 field7
def g7 := clip g6 curve7
theorem ok7 : Safe plain acc7 g7 :=
  mix ok6 safe7 (nextOn change7)
end E612.Lagoon
