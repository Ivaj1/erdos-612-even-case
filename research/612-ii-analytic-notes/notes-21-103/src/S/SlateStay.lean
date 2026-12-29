import SlateReach
namespace E612.Slate
open E612.Large E612.Reed
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
variable {x y z b c d t r i f g v : Int} {n k l : Nat}
variable {X Y Z A B C L R : Pt} {xs ys : List Pt}

def grows (A B : Pt) := A.a=B.a ∧ A.u≤B.u

theorem shrinkTax (h : grows A B) (g : Good 12 10 X) : Large.tax 12 X B≤Large.tax 12 X A := by
  have k:=g.2.2.2.2.1
  have :=Int.mul_le_mul_of_nonneg_left h.2 (show 0≤2*12-X.k by omega)
  unfold Large.tax;have :=h.1;omega

theorem newLeft (h : grows A B) (g : Check 12 10 A X Y) : Check 12 10 B X Y := by
  have :=shrinkTax h g.1;have :=h.1
  exact ⟨g.1,by have :=g.2.1;omega,by have :=g.2.2;omega⟩

theorem newStart (h : grows A B) (g : Scan 12 10 A X xs Z R) (a : xs≠[]) :
    Scan 12 10 B X xs Z R := by
  cases xs with
  | nil => contradiction
  | cons =>
    rw [Scan] at g
    obtain ⟨f,K,q,u⟩:=g
    exact ⟨f,K,newLeft h q,u⟩

theorem newEnd (h : grows A B) (g : Scan 12 10 L X xs Z A) (a : xs≠[]) :
    Scan 12 10 L X xs Z B := by
  induction xs generalizing L X with
  | nil => contradiction
  | cons K xs ih =>
    rw [Scan] at g
    obtain ⟨rfl,Y,f,u⟩:=g
    by_cases q : xs=[]
    · subst xs;rw [Scan] at u;obtain ⟨rfl,rfl⟩:=u
      exact ⟨rfl,B,(newLeft h f.rev).rev,rfl,rfl⟩
    exact ⟨rfl,Y,f,ih u q⟩

def expand (A X : Pt) := solid A.a (350+A.a+X.a)
theorem enlarge (e : Good 12 10 L) (g : Check 12 10 L A X) : grows A (expand A X) := by
  refine ⟨rfl,?_⟩
  have := e.2.1;have :=g.2.1
  simp only [expand,solid];omega
end E612.Slate
