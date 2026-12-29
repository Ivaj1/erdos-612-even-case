import DeltaCost
namespace E612.Delta
open Large Gulf
set_option maxHeartbeats 8500000
set_option linter.unusedVariables false
variable {r t n P p w b H e C D j K a h x y z m u v X Z s l q A B k F J Y M R Q : Int}


theorem tailNumbers (d : Data r t n P b H C j (5*n) M e F)
    (a : 6≤n) (l : 10*n≤r) (g : r≤10*n+9) :
    0≤8*P-10*t-8*F-26 ∧
    P+j≤6*(8*P-10*t-8*F-26) ∧
    0≤ -3*P-2*M-2+2*F+17*b+15*j := by
  have :=d.count.range;have :=d.rem;have :=d.link;have :=d.cut;have :=d.rate;have :=d.sides
  have id:=(limits d).2.2.2.2.2.2.2.2.2.2.2.2
  have :=limits d
  have i : 5*M≤2*P+14 := by
    apply Classical.byContradiction;intro v
    have :=Int.mul_nonneg (show 0≤n by omega) (show 0≤5*M-2*P-15 by omega)
    grind
  by_cases z : 100≤t
  · omega
  have sm : 2*P-3*t≤2 := by
    apply Classical.byContradiction;intro v
    have :=Int.mul_nonneg (show 0≤2*r-1 by omega) (show 0≤2*P-3*t-3 by omega)
    grind
  have j0 : -1≤j := by
    have z0 : e≤2*r-30 := by
      have :=Int.mul_nonneg (show 0≤2*r-1 by omega) (show 0≤2-(2*P-3*t) by omega)
      grind
    apply Classical.byContradiction;intro v
    have :=Int.mul_nonneg (show 0≤2*n by omega) (show 0≤ -2-j by omega)
    grind
  by_cases dt : 2*P-3*t=1
  · rw [dt,Int.mul_one] at id
    have : F≤9 := by
      apply Classical.byContradiction;intro v
      have :=Int.mul_nonneg (show 0≤4*n by omega) (show 0≤F-10 by omega)
      grind
    omega
  rw [show 2*P-3*t=2 by omega,Int.mul_comm (2*r-1)] at id
  have : F≤10 := by
    apply Classical.byContradiction;intro v
    have :=Int.mul_nonneg (show 0≤4*n by omega) (show 0≤F-11 by omega)
    grind
  have : 5*M≤2*P+8 := by
    apply Classical.byContradiction;intro v
    have :=Int.mul_nonneg (show 0≤n by omega) (show 0≤5*M-2*P-9 by omega)
    grind
  omega

theorem wide (d : Data r t n P b H C j (5*n) M e F)
    (a : 6≤n) (l : 10*n≤r) (g : r≤10*n+9) : fits r n P b H C j (5*n) M e := by
  obtain ⟨i,u,v⟩:=tailNumbers d a l g
  have :=d.count.range;have :=d.rem;have :=d.link;have :=d.cut;have :=d.rate;have :=d.sides
  have :=limits d
  have :=congrArg (fun z => n*z) d.cut.2.2
  unfold fits cost
  constructor
  · have :=Int.mul_nonneg (by omega : 0≤n-6) i
    grind
  have :=Int.mul_nonneg (by omega : 0≤n) v
  have :=Int.mul_nonneg (by omega : 0≤r-10*n) (by omega : 0≤b+j)
  grind
end E612.Delta
