import TideBank
namespace E612.Tide
open Hill Bank Bridge Lake
set_option maxHeartbeats 14000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}



def potential (r A B : Int) := wallet (units r) A-wallet (units r) B

theorem stage (s : Stage r A B C D p q w k N) :
    420000*units r*k≤potential r A B-potential r C D := by
  have b:=Lake.first s
  have a:=Lake.order s
  have g:=Lake.ratio s
  unfold potential
  by_cases d : k=0
  · have :=asc (by omega : C≤A) (units r)
    have :=asc (by omega : B≤D) (units r)
    rw [d];omega
  obtain ⟨y,z,R,u,_⟩:=s.step
  have t:=u.left;have e:=u.right;have c:=lowTotal u.toStep (by omega)
  have f:=Int.mul_le_mul_of_nonneg_left (step u.toStep (by omega)) (show 0≤8*k by omega)
  have xx:=Int.mul_le_mul_of_nonneg_right g.1 (posRate (units r) A)
  have q0:=Int.mul_le_mul_of_nonneg_left (upperF (n:=units r) (show C≤A by omega))
    (show 0≤27-p-q-w by omega)
  have h : (z-B)*k≤(D-B)*(27-p-q-w) := by rw [show z-B=q-p by omega];exact g.2
  have zz:=fraction (units r) (by omega : B≤D) (by omega : B≤z) (by omega : 0≤k)
    (by omega : k≤27-p-q-w) h
  rw [show z-B=q-p by omega] at zz
  apply Int.le_of_mul_le_mul_left _ (show 0<27-p-q-w by omega)
  grind

theorem allStages {i : Nat} (s : Descent r A B C D k N i) :
    420000*units r*k≤potential r A B-potential r C D := by
  induction s with
  | stop => omega
  | move a b ih =>
    have :=stage a
    rw [Int.mul_add];omega

theorem cap {i : Nat} (hr : 16≤r) (g : 0≤A) (b : 0≤B)
    (s : Descent r A B C D k N i) :
    28000*k≤22287*units r := by
  have e:=allStages s
  have d : D≤C := (Bank.ends (forget (descent s).1)).2.1
  have m:=asc d (units r)
  have u : 0<units r := by unfold units;split <;> omega
  have :=rangeF u g;have :=rangeF u b
  unfold potential at e
  apply Int.le_of_mul_le_mul_left _ (show 0<15*units r by omega)
  grind
end E612.Tide
