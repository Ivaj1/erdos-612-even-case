import LagoonGlide
import LagoonLift1
import LagoonLift2
import LagoonLift3
import LagoonLift4
import LagoonLift5
import LagoonLift6
import LagoonLift7
namespace E612.Lagoon
open Bridge Bank Hill Reef Lake
set_option maxHeartbeats 8800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F g k a b c e i j h n u t m X Y Z U V M N I J : Int}


def field0 := plane 4896 0 credit
def curve0 := line 4896 0
theorem safe0 : Safe plain field0 curve0 := payPlane initial 0

def pay1 (r x _L h : Int) := 48*102*h+24*area (48*x-144*r) h+24*area (48*x-160*r) h+72*area (48*x-264*r) h
def trigger1 (r z : Int) := 1*r≤2*z
def field1 := plane 3744 576 pay1
def curve1 := line 3744 576
theorem safe1 : Safe trigger1 field1 curve1 := by
  have gd : Glide pay1 (fun r x=>48*102 + (if 144*r<48*x then 48*24 else 0) + (if 160*r<48*x then 48*24 else 0) + (if 264*r<48*x then 48*72 else 0)) :=
    add (add (add (fixed 102) 24 (by decide) (fun r => 144*r)) 24 (by decide) (fun r => 160*r)) 72 (by decide) (fun r => 264*r)
  refine payPlane (hinge gd (by intros;simp [pay1,area]) ?_) _
  intro r L x y z R p q w s d g h
  have t:=lift1 s d g h
  have :=s.hr
  have e : (48*102 + (if 144*r<48*x then 48*24 else 0) + (if 160*r<48*x then 48*24 else 0) + (if 264*r<48*x then 48*72 else 0):Int)=288*rate1 r x := by
    unfold rate1
    (repeat' split) <;> omega
  try dsimp only
  rw [e];grind


def pay2 (r x _L h : Int) := 48*72*h+24*area (48*x-144*r) h+36*area (48*x-240*r) h
def trigger2 (r z : Int) := 2*r≤3*z
def field2 := plane 2880 1152 pay2
def curve2 := line 2880 1152
theorem safe2 : Safe trigger2 field2 curve2 := by
  have gd : Glide pay2 (fun r x=>48*72 + (if 144*r<48*x then 48*24 else 0) + (if 240*r<48*x then 48*36 else 0)) :=
    add (add (fixed 72) 24 (by decide) (fun r => 144*r)) 36 (by decide) (fun r => 240*r)
  refine payPlane (hinge gd (by intros;simp [pay2,area]) ?_) _
  intro r L x y z R p q w s d g h
  have t:=lift2 s d g h
  have :=s.hr
  have e : (48*72 + (if 144*r<48*x then 48*24 else 0) + (if 240*r<48*x then 48*36 else 0):Int)=576*rate2 r x := by
    unfold rate2
    (repeat' split) <;> omega
  try dsimp only
  rw [e];grind


def pay3 (r x _L h : Int) := 48*60*h+72*area (48*x-240*r) h
def trigger3 (r z : Int) := 3*r≤4*z
def field3 := plane 2448 1476 pay3
def curve3 := line 2448 1476
theorem safe3 : Safe trigger3 field3 curve3 := by
  have gd : Glide pay3 (fun r x=>48*60 + (if 240*r<48*x then 48*72 else 0)) :=
    add (fixed 60) 72 (by decide) (fun r => 240*r)
  refine payPlane (hinge gd (by intros;simp [pay3,area]) ?_) _
  intro r L x y z R p q w s d g h
  have t:=lift3 s d g h
  have :=s.hr
  have e : (48*60 + (if 240*r<48*x then 48*72 else 0):Int)=144*rate3 r x := by
    unfold rate3
    (repeat' split) <;> omega
  try dsimp only
  rw [e];grind


def pay4 (r x _L h : Int) := 48*60*h+30*area (48*x-240*r) h+42*area (48*x-312*r) h
def trigger4 (r z : Int) := 1*r≤1*z
def field4 := plane 2304 1620 pay4
def curve4 := line 2304 1620
theorem safe4 : Safe trigger4 field4 curve4 := by
  have gd : Glide pay4 (fun r x=>48*60 + (if 240*r<48*x then 48*30 else 0) + (if 312*r<48*x then 48*42 else 0)) :=
    add (add (fixed 60) 30 (by decide) (fun r => 240*r)) 42 (by decide) (fun r => 312*r)
  refine payPlane (hinge gd (by intros;simp [pay4,area]) ?_) _
  intro r L x y z R p q w s d g h
  have t:=lift4 s d g h
  have :=s.hr
  have e : (48*60 + (if 240*r<48*x then 48*30 else 0) + (if 312*r<48*x then 48*42 else 0):Int)=288*rate4 r x := by
    unfold rate4
    (repeat' split) <;> omega
  try dsimp only
  rw [e];grind


def pay5 (r x _L h : Int) := 48*42*h+18*area (48*x-240*r) h+27*area (48*x-288*r) h
def trigger5 (r z : Int) := 3*r≤2*z
def field5 := plane 1584 2700 pay5
def curve5 := line 1584 2700
theorem safe5 : Safe trigger5 field5 curve5 := by
  have gd : Glide pay5 (fun r x=>48*42 + (if 240*r<48*x then 48*18 else 0) + (if 288*r<48*x then 48*27 else 0)) :=
    add (add (fixed 42) 18 (by decide) (fun r => 240*r)) 27 (by decide) (fun r => 288*r)
  refine payPlane (hinge gd (by intros;simp [pay5,area]) ?_) _
  intro r L x y z R p q w s d g h
  have t:=lift5 s d g h
  have :=s.hr
  have e : (48*42 + (if 240*r<48*x then 48*18 else 0) + (if 288*r<48*x then 48*27 else 0):Int)=144*rate5 r x := by
    unfold rate5
    (repeat' split) <;> omega
  try dsimp only
  rw [e];grind


def pay6 (r x _L h : Int) := 48*42*h+18*area (48*x-240*r) h
def trigger6 (r z : Int) := 7*r≤3*z
def field6 := plane 1152 3708 pay6
def curve6 := line 1152 3708
theorem safe6 : Safe trigger6 field6 curve6 := by
  have gd : Glide pay6 (fun r x=>48*42 + (if 240*r<48*x then 48*18 else 0)) :=
    add (fixed 42) 18 (by decide) (fun r => 240*r)
  refine payPlane (hinge gd (by intros;simp [pay6,area]) ?_) _
  intro r L x y z R p q w s d g h
  have t:=lift6 s d g h
  have :=s.hr
  have e : (48*42 + (if 240*r<48*x then 48*18 else 0):Int)=288*rate6 r x := by
    unfold rate6
    (repeat' split) <;> omega
  try dsimp only
  rw [e];grind


def pay7 (r x _L h : Int) := 48*42*h
def trigger7 (r z : Int) := 4*r≤1*z
def field7 := plane 864 4860 pay7
def curve7 := line 864 4860
theorem safe7 : Safe trigger7 field7 curve7 := by
  have gd : Glide pay7 (fun r x=>48*42) :=
    fixed 42
  refine payPlane (hinge gd (by intros;simp [pay7,area]) ?_) _
  intro r L x y z R p q w s d g h
  have t:=lift7 s d g h
  have :=s.hr
  have e : (48*42:Int)=288*rate7 r x := by
    unfold rate7
    decide
  try dsimp only
  rw [e];grind
end E612.Lagoon
