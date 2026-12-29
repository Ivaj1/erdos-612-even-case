import BriarDrift
namespace E612.Briar
open HalfCore Large
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r d t x y z u v w p q h f g s b c : Int} {i k n j m : Nat}
variable {H L A X : Seq}

def Lineup (H L : Seq) (b : Int) (i m : Nat) :=
  ∀ j : Nat, j≤m → b≤H (i+3*j)-L (i+3*j)-L (i+3*j+1)

theorem lower (a : Fit r d H L A X k) (len : i+(3*(n+1)+1)≤k)
    (bb : 1≤b) (l : Lineup H L b i (n+1)) :
    2≤L i ∧ r+b+3+n*(2*b+5)≤X i := by
  induction n generalizing i with
  | zero =>
    have e:=l 0 (by omega)
    have f:=l 1 (by omega)
    simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_one,show i+3+1=i+4 by omega] at e f
    have z:=leaps a (i:=i) (by omega) (b:=b) (by omega) e f
    rw [Int.natCast_zero,Int.zero_mul];omega
  | succ j ih =>
    have e:=l 0 (by omega)
    have f:=l 1 (by omega)
    simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_one,show i+3+1=i+4 by omega] at e f
    have z:=leaps a (i:=i) (by omega) (b:=b) (by omega) e f

    have v:=ih (i:=i+3) (by omega) (by
      intro g hg;have y:=l (g+1) (by omega)
      rw [show i+3*(g+1)=i+3+3*g by omega] at y;exact y)
    rw [Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul];omega

theorem frame (a : Fit r d H L A X k) (len : i+(3*(n+2)+1)≤k)
    (bb : 1≤b) (l : Lineup H L b i (n+2)) :
    ∃ q x : Int, b+4≤q ∧ 2*(r+b+3)+n*(2*b+5)≤x ∧
      x+2≤r*(q-b) ∧ x+(r-1)*q+1≤d := by
  have e:=l 0 (by omega)
  have f:=l 1 (by omega)
  simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_one,show i+3+1=i+4 by omega] at e f
  have z:=leaps a (i:=i) (by omega) (b:=b) (by omega) e f
  have v:=lower a (i:=i+3) (n:=n) (by omega) bb (by
    intro g hg;have y:=l (g+1) (by omega)
    rw [show i+3*(g+1)=i+3+3*g by omega] at y;exact y)
  refine ⟨H (i+3),X (i+3)+X (i+4),by omega,by omega,?_,?_⟩
  · have m:=Int.mul_le_mul_of_nonneg_left
        (show L (i+3)+L (i+4)≤H (i+3)-b by omega) (show 0≤r by have :=a.rank;omega)
    rw [Int.mul_add] at m
    have :=a.neg (i+3) (by omega);have :=a.neg (i+4) (by omega);omega
  · have y:=a.odd (i+3) (by omega)
    rw [show i+3+1=i+4 by omega] at y
    have :=a.pos (i+3) (by omega)
    rw [Int.sub_mul,Int.one_mul];omega

end E612.Briar
