import DockBounds
namespace E612.Dock
set_option maxHeartbeats 18000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}


def curve (r A : Int) := (min (min (min (min (171531360*A) (98017920*A+49008960*(r-2))) (67387320*A+89849760*(r-2))) (42882840*A+138858720*(r-2))) (18378360*A+200119920*(r-2)))
def plane (r A B : Int) := 55692000*((if r≤12 then 9*r-23 else 9*r-21)-A-3*B)
def tilt (r : Int) := if r≤9 then 1654052400 else 1531530000
def base (r A B : Int) := 229729500*(r-3)*(A+B)+tilt r*B+612612000*(A-B)
def capital (r : Int) := max (base r (7*r-14) (r-5)) (base r (4*r-8) (4*r-14))
def room (r A B : Int) := capital r-229729500*(r-3)*(A+B)-tilt r*B
def reserve (r A B : Int) := max 0 (room r A B)
theorem lips (r A B : Int) : curve r A-curve r B≤232792560*max 0 (A-B) := by
  unfold curve; grind (branches := 2500)

def shade (r A B : Int) := min (curve r A-curve r B) (max 0 (plane r A B))
def face (r A B : Int) := 612612000*(A-B)+(3*r-1)*shade r A B
def wedge (r A B : Int) := min (face r A B) (reserve r A B)
def tent (r A B : Int) := if B≤A then wedge r A B else -wedge r B A

theorem arms (hr : 3≤r ∧ r≤15) (b : B≤A) :
    0≤wedge r A B ∧ wedge r A B≤(232792560*(3*r-1)+612612000)*(A-B) ∧
      wedge r A B≤reserve r A B := by
  have := lips r B A;have := lips r A B
  have := Int.mul_nonneg (show 0≤3*r-1 by omega) (show 0≤shade r A B by unfold shade;omega)
  have := Int.mul_nonneg (show 0≤3*r-1 by omega)
    (show 0≤232792560*(A-B)-shade r A B by unfold shade;omega)
  have : 0≤reserve r A B := by unfold reserve;omega
  unfold wedge face;grind


theorem symm (hr : 3≤r ∧ r≤15) (A B : Int) : tent r A B= -tent r B A := by
  have := arms hr (show A≤A by omega)
  unfold tent
  split <;> split
  · have : A=B := by omega
    subst B;omega
  all_goals omega
end E612.Dock
