import DeltaData
namespace E612.Delta
open Large Gulf
set_option maxHeartbeats 8500000
set_option linter.unusedVariables false
variable {r t n P p w b H e C D j K a h x y z m u v X Z s l q A B k F J Y M R Q : Int}


def cost (r n P b H C j K M e : Int) :=
  P+e+C+2*H+(2*r-K)*(b+j)+(2*n-K)*P-(2*n-1)*M+2*(n-1)*b

def fits (r n P b H C j K M e : Int) :=
  2*H+2*n*P+C+P+j+K≤2*K*b ∧ 0≤cost r n P b H C j K M e

theorem limits (d : Data r t n P b H C j K M e F) :
    0≤F ∧ F≤11 ∧ -3≤j ∧ j≤4 ∧ 3*t+1≤2*P ∧ 3*P≤5*t ∧
    88≤P ∧ 18≤b ∧ b≤P+j ∧ -2*n-5≤C ∧ C≤r-2*n ∧
    C+2*H≤2*r-2*n-2*n*F ∧ (2*r-1)*(2*P-3*t)=t+2*e := by
  have :=d.count.range;have :=d.cut;have :=d.rem;have :=d.link;have :=d.rate
  have f : 0≤F ∧ F≤11 := by
    constructor
    · apply Classical.byContradiction; intro v
      have :=Int.mul_nonneg (show 0≤4*n by omega) (show 0≤ -(F+1) by omega)
      grind
    apply Classical.byContradiction; intro v
    have :=Int.mul_nonneg (show 0≤4*n by omega) (show 0≤F-12 by omega)
    grind
  have q : -3≤j ∧ j≤4 := by
    constructor
    · apply Classical.byContradiction; intro v
      have :=Int.mul_nonneg (show 0≤2*n by omega) (show 0≤ -(j+4) by omega)
      grind
    apply Classical.byContradiction; intro v
    have :=Int.mul_nonneg (show 0≤2*n by omega) (show 0≤j-5 by omega)
    grind
  have id : (2*r-1)*(2*P-3*t)=t+2*e := by grind
  have :=Int.lt_of_mul_lt_mul_left
    (show (2*r-1)*0<(2*r-1)*(2*P-3*t) by rw [id,Int.mul_zero];omega)
    (by omega : 0≤2*r-1)
  have g : 3*P≤5*t := by
    apply Classical.byContradiction; intro v
    have :=Int.mul_nonneg (show 0≤2*r-1 by omega) (show 0≤3*P-5*t by omega)
    have :=Int.mul_nonneg (show 0≤2*r-4 by omega) (show 0≤t-10 by omega)
    grind
  grind

theorem finish (d : Data r t n P b H C j K M e F) (z : fits r n P b H C j K M e) :
    Counter r t := by
  have :=d.count.range;have :=d.rem;have :=d.link;have :=d.cut;have :=d.rate;have :=d.sides
  have :=limits d
  unfold fits cost at z
  have b0 : M<2*b := by
    apply Classical.byContradiction; intro a
    have :=Int.mul_le_mul_of_nonneg_left (show 2*b≤M by omega) (by omega : 0≤K)
    grind
  have :=Int.mul_nonneg (show 0≤2*r-2*n-2 by omega) (show 0≤P-4 by omega)
  have :=Int.mul_nonneg (show 0≤2*n+1-H by omega) (show 0≤P-4 by omega)
  have :=Int.mul_nonneg (show 0≤n-1 by omega) (show 0≤P by omega)
  have top : 2*H+2*n*P+C+P≤t*(3*r-1) := by grind
  have u : Spec r t n P b H C j K M :=
    ⟨by grind,by grind,by grind,by grind,by grind⟩
  have a : Seat.Setup r t P H (t*(3*r-1)+1-H) := by constructor <;> grind
  have :=congrArg (fun x => n*x) d.cut.2.2
  apply cycle (k:=2*r-1-4*n) u a (by omega) (by grind) (by grind)
  grind
end E612.Delta
