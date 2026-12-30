import IbisSums
namespace E612.Ibis
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z
  D H K M N J F V W C U S I T d s t n o : Int}

theorem faces (a : Gate r L x y z R p q w) :
    (q-p)*(x-L)+(q-2*p)*L+p*(p-8)≤r*p*(2*q-24) ∧
    (q-p)*(R-z)+(q-2*p)*z+p*(q-8)+(q-w)*(q-p)≤r*p*(2*q-24) ∧
    -w*(x-L)+(q-2*w)*L+w*(q-8)+(q-w)*(q-p)≤r*w*(2*q-24) ∧
    -w*(R-z)+(q-2*w)*z+w*(w-8)≤r*w*(2*q-24) := by
  have b:=a.e;have c:=a.f
  rw [a.lo, a.hi]
  have t : y = 24*r-8+q-x-z := by have :=a.t;omega
  rw [t] at b c
  grind

theorem limit (hr : 92≤r) :
    0≤roof r x L ∧ 10*roof r x L≤396*(r-1)*max 0 (slot r x L) := by
  have c:=(cap (x:=x) (L:=L) hr).1
  have :=Int.mul_le_mul_of_nonneg_left c (show 0≤r-4 by omega)
  have f : 0≤max 0 (slot r x L) := by omega
  have :=Int.mul_nonneg (show 0≤r-4 by omega) (show 0≤shell r x L by unfold shell;omega)
  have :=Int.mul_nonneg (show 0≤6*r+1164 by omega) f
  unfold roof;grind

theorem safe (s : Gate r L x y z R p q w) (i : p+q+w≤24) :
    132*(x-L)≤roof r x L := by
  have a:=(extent s i).1;have b:=(extent s i).2.1;have h:=s.hr;have :=s.hl
  have c : 33*(r-14)≤shell r x L := by
    have :=(cap (x:=x) (L:=L) h).2
    unfold slot at *;omega
  have :=Int.mul_le_mul_of_nonneg_left c (show 0≤r-4 by omega)
  have :=Int.mul_nonneg (show 0≤r-92 by omega) (show 0≤r-14 by omega)
  unfold roof;grind
end E612.Ibis
