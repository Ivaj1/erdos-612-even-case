import TideStart
namespace E612.Tide
set_option maxHeartbeats 48000000
set_option maxRecDepth 9000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B i j c m : Int}

def curve (r A : Int) := (min (min (min (2544*A+0*r) (min (1848*A+348*r) (1446*A+750*r))) (min (1092*A+1281*r) (min (858*A+1749*r) (666*A+2229*r)))) (min (min (462*A+2841*r) (min (390*A+3081*r) (276*A+3537*r))) (min (150*A+4104*r) (min (66*A+4524*r) (0*A+4887*r)))))
def wall (r B : Int) :=
  min (min (130*B) (80*B+50*(r-5))) (min (55*B+100*(r-5)) (min (40*B+145*(r-5)) (32*B+177*(r-5))))
def T (r A B : Int) := 11832*r-32100-600*A-30*wall r B
def H (r A B : Int) := 135*r-187-10*(A+B)
def shade (r A B : Int) := min (curve r A-curve r B) (max 0 (T r A B))
def face (r A B : Int) := 6000*(A-B)+(3*r-1)*shade r A B
def reserve (r A B : Int) := 450*(r-1)*max 0 (H r A B)
def wedge (r A B : Int) := min (face r A B) (reserve r A B)
def tent (r A B : Int) := if B≤A then wedge r A B else -wedge r B A

theorem gains (hr : 16≤r) (h : R≤x) :
    0≤curve r x-curve r R ∧
    (2*x≤1*r → 2544*(x-R)≤curve r x-curve r R) ∧
    (1*x≤1*r → 1848*(x-R)≤curve r x-curve r R) ∧
    (2*x≤3*r → 1446*(x-R)≤curve r x-curve r R) ∧
    (1*x≤2*r → 1092*(x-R)≤curve r x-curve r R) ∧
    (2*x≤5*r → 858*(x-R)≤curve r x-curve r R) ∧
    (1*x≤3*r → 666*(x-R)≤curve r x-curve r R) ∧
    (3*x≤10*r → 462*(x-R)≤curve r x-curve r R) ∧
    (1*x≤4*r → 390*(x-R)≤curve r x-curve r R) ∧
    (2*x≤9*r → 276*(x-R)≤curve r x-curve r R) ∧
    (1*x≤5*r → 150*(x-R)≤curve r x-curve r R) ∧
    (2*x≤11*r → 66*(x-R)≤curve r x-curve r R) := by
  unfold curve;grind (branches := 8000)

theorem lips (r A B : Int) : curve r A-curve r B≤2544*max 0 (A-B) := by
  unfold curve;grind (branches := 8000)

theorem slopes (r A B : Int) :
    wall r A-wall r B≤max (32*(A-B)) (130*(A-B)) := by unfold wall;grind

end E612.Tide
