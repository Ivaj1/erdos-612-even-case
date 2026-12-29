import DeltaTail
namespace E612.Delta
open Large Gulf
set_option maxHeartbeats 8500000
set_option linter.unusedVariables false
variable {r t n P p w b H e C D j K a h x y z m u v X Z s l q A B k F J Y M R Q : Int}


def scale (r t P e : Int) : Prop :=
  (2*P-3*t=1 ∧ t+2*e=2*r-1) ∨ (2*P-3*t=2 ∧ t+2*e=2*(2*r-1)) ∨
  (2*P-3*t=3 ∧ t+2*e=3*(2*r-1)) ∨ (4≤2*P-3*t ∧ 4*(2*r-1)≤t+2*e)

theorem sizes (d : Data r t n P b H C j K M e F) : scale r t P e := by
  have :=d.count.range;have :=d.rem
  have :=limits d
  have id:=(limits d).2.2.2.2.2.2.2.2.2.2.2.2
  unfold scale
  rcases (show 2*P-3*t=1 ∨ 2*P-3*t=2 ∨ 2*P-3*t=3 ∨ 4≤2*P-3*t by omega) with z|z|z|z
  · rw [z] at id;grind
  · rw [z] at id;grind
  · rw [z] at id;grind
  have :=Int.mul_le_mul_of_nonneg_left z (by omega : 0≤2*r-1)
  exact Or.inr (Or.inr (Or.inr ⟨z,by grind⟩))

def straight (r n P b H C j K M e l : Int) :=
  2*H+2*n*P+C+P+j+K≤2*K*b ∧
  0≤P+e+C+2*H+(2*l-K)*(b+j)+(2*n-K)*P-(2*n-1)*M+2*(n-1)*b+30*(r-l)

theorem convert (d : Data r t n P b H C j K M e F) (a : l≤r)
    (g : straight r n P b H C j K M e l) : fits r n P b H C j K M e := by
  have :=limits d
  have :=Int.mul_nonneg (by omega : 0≤r-l) (by omega : 0≤b+j-15)
  unfold straight at g; unfold fits cost;grind
end E612.Delta
