import TideBalance
namespace E612.Tide
open Hill Bank Bridge Lake
set_option maxHeartbeats 14000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}



theorem portionUp (h : y≤x) (b : Int) :
    pc b x-pc b y≤8*(x-y)*max 0 (b-4*y) := by
  have t:=Int.mul_le_mul_of_nonneg_right
    (show max 0 (b-4*y)-max 0 (b-4*x)≤4*(x-y) by omega)
    (show 0≤max 0 (b-4*y)+max 0 (b-4*x) by omega)
  have :=Int.mul_le_mul_of_nonneg_left
    (show max 0 (b-4*y)+max 0 (b-4*x)≤2*max 0 (b-4*y) by omega)
    (show 0≤4*(x-y) by omega)
  unfold pc;grind

theorem lowerF (h : y≤x) : wallet n x-wallet n y≤8*(x-y)*rate n y := by
  have :=portionUp h (1*n)
  have :=portionUp h (3*n)
  have :=portionUp h (6*n)
  have :=portionUp h (9*n)
  have :=portionUp h (13*n)
  have :=portionUp h (18*n)
  have :=portionUp h (24*n)
  unfold wallet rate;grind

theorem lip (hr : 16≤r) (g : 0≤y) (h : y≤x) :
    0≤potential r x y ∧ 2*potential r x y≤420000*units r*(x-y) := by
  have t : 0<units r := by unfold units;split <;> omega
  have b : rate (units r) y≤24375*units r := by
    have :=decr g (units r)
    have f : rate (units r) 0=24375*units r := by unfold rate;omega
    omega
  have :=lowerF (n:=units r) h
  have :=Int.mul_le_mul_of_nonneg_left b (by omega : 0≤8*(x-y))
  have :=Int.mul_nonneg (by omega : 0≤units r) (by omega : 0≤x-y)
  have :=asc h (units r)
  unfold potential;grind

theorem crossing (s : Step r L x y z R p q w) (g : p+q+w≤26) :
    420000*units r*(27-p-q-w)≤potential r x L+potential r z R := by
  have :=s.left;have :=s.right;have :=s.hp;have :=s.hw
  have :=lowTotal s (by omega)
  have a:=upperF (n:=units r) (by omega : R≤x)
  have b:=upperF (n:=units r) (by omega : L≤z)
  rw [show x-R=q-w by omega] at a
  rw [show z-L=q-p by omega] at b
  have f:=step s g
  unfold potential;grind

end E612.Tide
