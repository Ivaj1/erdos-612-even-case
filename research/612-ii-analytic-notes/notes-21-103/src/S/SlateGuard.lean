import SlateStay
namespace E612.Slate
open E612.Large E612.Reed
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
variable {x y z b c d t r i f g v : Int} {n k l : Nat}
variable {X Y Z A B C L R : Pt} {xs ys : List Pt}

def outer (x : Int) := solid x (x+355)
def wall (x : Int) (A : Pt) : Pt := ⟨700,350+x+A.a,if 350≤x+A.a then 1 else 2⟩
theorem rimEnd (h : 160≤x) (l : x≤186) : endOk (outer x) :=
  ⟨full (by omega) (by omega) (by omega),by simp [outer,solid]⟩

theorem three (h : 160≤x) (l : x≤186) (a : Good 12 10 A) (d : Good 12 10 X) :
    Check 12 10 H (outer x) (wall x A) ∧
    Check 12 10 (outer x) (wall x A) (expand A X) ∧
    Check 12 10 (wall x A) (expand A X) X := by
  have f:=a.1;have u:=a.2.1;have j:=d.1
  have k : Good 12 10 (expand A X) :=full f u (by omega)
  have w : Good 12 10 (wall x A) :=by
    unfold Good wall
    split <;> simp only [Int.one_mul,Int.zero_mul,Int.sub_self] <;> omega
  have wk : (wall x A).k≤2 := by simp only [wall];split <;> omega
  have m :=(rimEnd h l).1
  have t : Good 12 10 H := by unfold Good;simp [H]
  have z : Check 12 10 H (outer x) (wall x A) :=
    exactEdge m t w (by simp only [solid,H,outer];omega) (by simp only [solid,outer];omega)
      (by simp only [H,outer,wall,solid];omega)
  have o : Check 12 10 (outer x) (wall x A) (expand A X) :=
    exactEdge w m k (by simp only [solid,outer];omega) (by simp only [solid,expand];omega)
      (by simp only [outer,wall,expand,solid];omega)
  refine ⟨z,o,k,by simp only [wall,expand,solid];omega,?_⟩
  rw [Good.zero w (by simp only [solid,expand];omega)]
  have q:=d.2.2.1
  unfold Large.tax
  simp only [expand,solid,Int.one_mul]
  have g : (0:Int)≤(2*12-1)*X.u := Int.mul_nonneg (by decide) (by omega)
  omega
end E612.Slate
