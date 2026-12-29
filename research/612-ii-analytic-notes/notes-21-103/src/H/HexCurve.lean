import HexBounds
namespace E612.Hex
set_option maxHeartbeats 18000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}

def firstCurve (r A : Int) := (min (min (min (232792560*A+0*r-0) (170306136*A+15621606*r-31243212)) (min (147639492*A+26954928*r-53909856) (108108000*A+53309256*r-106618512))) (min (min (72072000*A+101357256*r-202714512) (38288250*A+168924756*r-337849512)) (min (9009000*A+242122881*r-484245762) (0*A+272152881*r-544305762))))
def lastCurve (r A : Int) := (min (min (min (204204000*A+0*r-0) (192535200*A+2917200*r-5834400)) (min (169197600*A+14586000*r-29172000) (122522400*A+45702800*r-91405600))) (min (min (87516000*A+92378000*r-184756000) (61261200*A+134385680*r-237265600)) (min (38288250*A+180331580*r-329157400) (min (35006400*A+188536205*r-345566650) (0*A+281886605*r-532267450)))))
def curve (r A : Int) := if r≤20 then firstCurve r A else lastCurve r A
def plane (r A B : Int) := if r≤20 then 551350800*r-1978736760-55692000*A-167076000*B
  else 490089600*r-1586665080-47124000*A-141372000*B

theorem lips (r A B : Int) : curve r A-curve r B≤232792560*max 0 (A-B) := by
  unfold curve;split
  · unfold firstCurve;grind (branches := 2000)
  unfold lastCurve;grind (branches := 2000)

theorem plate (s : Step r L x y z R p q w) (d : p+q+w<18) :
    (L≤2*r-4 ∨ x≤2*r-4 ∨ 5*L≤12*r-55 ∨ 5*x≤12*r-55) ∧ (20≤r ∨ x≤4*r-6) ∧ 4*x≤16*r-20 ∧ 5*(x+L)≤24*r-60 ∧ (L≤2*r-8 ∨ 5*(x+L)≤24*r-70) ∧
    (6*x-5*L≤20*r+5 ∨ 2*x-3*L≤6*r) := by
  have hr := s.hr;have hp := s.hp;have hw := s.hw;have := s.hL;have := s.left
  have t := s.triple;have c := s.first;have f := s.last
  have q0 := (low s).2.2.2 (by omega)
  obtain ⟨a,b⟩ := caps s (by omega)
  have j : p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 := by omega
  have k : w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ w=5 ∨ w=6 := by omega
  rcases (show q=10 ∨ q=11 ∨ q=12 ∨ q=13 ∨ q=14 ∨ q=15 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl <;> grind (branches := 4000)

end E612.Hex
