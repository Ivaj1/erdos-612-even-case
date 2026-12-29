import MesaRed
namespace E612.Mesa
set_option maxHeartbeats 55000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}

def direction (r A B : Int) :=
  min (max (20*A+100*B) (26*A+73*B-27*(r-1))) (min (20*A+60*B+40*(r-1)) (20*A+80*B+20*(r-1)))

def hood (r i : Int) := max 0
  (max (min (13823040*(r-1)) (141862875*(r-1)-490875*i))
   (min (max (129551730*(r-1)-490875*i) (114219600*(r-1)-374000*i)) (131485200*(r-1)-462000*i)))
def roof (r A B : Int) := hood r (direction r A B)
def bank (r A B : Int) := max 0 (max (6120000*(75*r-21-7*(A+B)))
    (6732000*(75*r-21-7*(A+B))-4284000*(r-4)))
def wall (r A B : Int) := (r-3)*bank r A B
def boost (r A B : Int) := 8267368*(21*r-7-2*A-B-90)+826736*max 0 (21*r-6-2*A-22*B)
def wing (r A B : Int) := max 0 (157080000*(A-B)+(3*r-1)*boost r A B)
def reserve (r A B : Int) := min (wall r A B) (wing r A B)
def shade (r A B : Int) := min (1122*max 0 (lining r A B)) (roof r A B)
def face (r A B : Int) := 157080000*(A-B)+(3*r-1)*shade r A B
def wedge (r A B : Int) := min (face r A B) (reserve r A B)
def tent (r A B : Int) := if B≤A then wedge r A B else -wedge r B A

theorem nonneg (r A B : Int) : 0≤roof r A B ∧ 0≤bank r A B := by
  unfold roof hood bank;omega

theorem cover (hr : 65≤r) (hb : 1≤B) (ha : A≤9*r-36) (h : A+B≤10*r-40)
    (u : 2*A≤9*(r-2+B) ∨ A≤6*r-2+2*B) :
    roof r A B≤boost r A B ∧
    3*roof r A B+1200000000≤bank r A B ∧
    194*roof r A B+157080000*(A-B)≤62*bank r A B+1200000000*(r-65) := by
  unfold roof direction hood bank boost
  grind (branches := 9000)

theorem clear (hr : 65≤r) (hb : 1≤B) (ha : 0≤A ∧ A≤9*r-36) (h : A+B≤10*r-40)
    (u : 2*A≤9*(r-2+B) ∨ A≤6*r-2+2*B) : wedge r A B=face r A B := by
  have d : shade r A B≤roof r A B := by unfold shade;omega
  obtain ⟨c1,c2,c3⟩ := cover hr hb ha.2 h u
  unfold wedge;apply Int.min_eq_left
  have := Int.mul_nonneg (show 0≤r-65 by omega)
      (show 0≤bank r A B-3*roof r A B-1200000000 by omega)
  have := Int.mul_nonneg (show 0≤3*r-1 by omega) (show 0≤roof r A B-shade r A B by omega)
  have := (nonneg r A B).1
  have := Int.mul_le_mul_of_nonneg_left c1 (show 0≤3*r-1 by omega)
  unfold face reserve wall wing;grind

theorem arms (hr : 65≤r) (b : B≤A) :
    0≤wedge r A B ∧ wedge r A B≤(62832000*(3*r-1)+157080000)*(A-B) ∧
      wedge r A B≤reserve r A B := by
  have := lips r B A;have := lips r A B
  have := nonneg r A B
  have := Int.mul_nonneg (show 0≤3*r-1 by omega) (show 0≤shade r A B by unfold shade lining fee;omega)
  have := Int.mul_nonneg (show 0≤3*r-1 by omega) (show 0≤62832000*(A-B)-shade r A B by unfold shade lining fee;omega)
  have := Int.mul_nonneg (show 0≤r-3 by omega) (show 0≤bank r A B by omega)
  unfold wedge face reserve wall wing;grind

theorem slope (hr : 65≤r) (h : B≤A) (l : 1≤B)
    (c : 4*A≤21*r-35) (f : A+B≤6*r-10) (g : 7*A≤30*r+6*B+6 ∨ 5*A≤21*r+7*B) :
    1122*lining r A B≤roof r A B ∧ 0≤lining r A B := by
  constructor
  · have ca : curve r A≤78578*(r-1) := by dsimp only [curve];omega
    suffices 1122*(78578*(r-1)-curve r B-fee r A B)≤roof r A B by unfold lining;omega
    clear ca
    unfold fee roof hood direction;dsimp only [curve];grind (branches := 6000) (liaSteps := 48000)
  have m := lips r B A
  by_cases b : 2*(A-B)≤7*(r-1)
  · unfold lining fee;omega
  have ca : 74000*(r-1)≤curve r A := by dsimp only [curve];omega
  have cb : curve r B≤56000*(r-1) := by dsimp only [curve];omega
  unfold lining fee;omega

end E612.Mesa
