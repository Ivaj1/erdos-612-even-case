import ShoreBounds
namespace E612.Shore
set_option maxHeartbeats 32000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}

def curve (n A : Int) := let r := n-1; (min (min (min (56000*A+0*r) (min (47600*A+1050*r) (43960*A+2870*r))) (min (36680*A+7238*r) (min (31780*A+10913*r) (27580*A+15113*r)))) (min (min (23380*A+20513*r) (min (18200*A+28283*r) (15120*A+35213*r))) (min (8820*A+50963*r) (min (1540*A+72803*r) (0*A+78578*r)))))

def fee (r A B : Int) := 1330*max 0 (2*(A-B)-7*(r-1))
def lining (r A B : Int) := curve r A-curve r B-fee r A B
def bend (r A B : Int) := lining r A B+fee r B A

theorem mirror (r A B : Int) : bend r A B= -bend r B A := by unfold bend lining;omega

theorem gains (hr : 1≤r) (h : R≤x) :
    0≤curve r x-curve r R ∧
    (8*x≤1*(r-1) → 56000*(x-R)≤curve r x-curve r R) ∧
    (2*x≤1*(r-1) → 47600*(x-R)≤curve r x-curve r R) ∧
    (5*x≤3*(r-1) → 43960*(x-R)≤curve r x-curve r R) ∧
    (4*x≤3*(r-1) → 36680*(x-R)≤curve r x-curve r R) ∧
    (1*x≤1*(r-1) → 31780*(x-R)≤curve r x-curve r R) ∧
    (7*x≤9*(r-1) → 27580*(x-R)≤curve r x-curve r R) ∧
    (2*x≤3*(r-1) → 23380*(x-R)≤curve r x-curve r R) ∧
    (4*x≤9*(r-1) → 18200*(x-R)≤curve r x-curve r R) ∧
    (2*x≤5*(r-1) → 15120*(x-R)≤curve r x-curve r R) ∧
    (1*x≤3*(r-1) → 8820*(x-R)≤curve r x-curve r R) ∧
    (4*x≤15*(r-1) → 1540*(x-R)≤curve r x-curve r R) := by
  unfold curve;grind (branches := 8000)

theorem lips (r A B : Int) : curve r A-curve r B≤56000*max 0 (A-B) := by
  unfold curve;grind (branches := 8000)

theorem steep (hr : 1≤r) (h : r-1≤2*B) : curve r A-curve r B≤43960*max 0 (A-B) := by
  unfold curve;grind (branches := 8000)

theorem plain (s : Step r L x y z R p q w) (d : p+q+w<21) :
    140000*(21-p-q-w)≤curve r x-curve r R+(curve r z-curve r L) := by
  have hr := s.hr;have hp := s.hp;have hw := s.hw
  have l := s.left;have e := s.right
  have q0 := (low s).2.2.2 (by omega)
  have f := gains (r:=r) (x:=x) (R:=R) (by omega) (by omega)
  have g := gains (r:=r) (x:=z) (R:=L) (by omega) (by omega)
  obtain ⟨a,b⟩ := caps s (by omega)
  have j : p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 ∨ p=7 ∨ p=8 := by omega
  have k : w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ w=5 ∨ w=6 ∨ w=7 ∨ w=8 := by omega
  rcases (show q=11 ∨ q=12 ∨ q=13 ∨ q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> grind (branches := 9000)
end E612.Shore
