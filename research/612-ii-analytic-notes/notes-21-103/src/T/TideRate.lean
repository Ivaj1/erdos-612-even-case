import LakeReport
namespace E612.Tide
open Hill Bank Bridge Lake
set_option maxHeartbeats 14000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}



def rate (n x : Int) := 3600*max 0 (1*n-4*x)+
    625*max 0 (3*n-4*x)+
    400*max 0 (6*n-4*x)+
    280*max 0 (9*n-4*x)+
    216*max 0 (13*n-4*x)+
    154*max 0 (18*n-4*x)+
    350*max 0 (24*n-4*x)
theorem posRate (n x : Int) : 0≤rate n x := by unfold rate;omega

theorem part15_0 (hn : 0<n) (hx : 0*n≤4*x) (hy : 4*x≤1*n) :
    52500*n*(6*n-x)≤5*(3*n+x)*rate n x := by
  have f : 24375*n-22500*x≤rate n x := by unfold rate;omega
  have :=Int.mul_le_mul_of_nonneg_left f (show 0≤3*n+x by omega)
  have :=Int.mul_nonneg (show 0≤4*x-0*n by omega) (show 0≤1*n-4*x by omega)
  have :=Int.mul_nonneg (show 0≤n by omega) (show 0≤1*n-4*x by omega)
  have :=Int.mul_nonneg (show 0≤n by omega) (show 0≤4*x-0*n by omega)
  grind

theorem part15_1 (hn : 0<n) (hx : 1*n≤4*x) (hy : 4*x≤3*n) :
    52500*n*(6*n-x)≤5*(3*n+x)*rate n x := by
  have f : 20775*n-8100*x≤rate n x := by unfold rate;omega
  have :=Int.mul_le_mul_of_nonneg_left f (show 0≤3*n+x by omega)
  have :=Int.mul_nonneg (show 0≤4*x-1*n by omega) (show 0≤3*n-4*x by omega)
  have :=Int.mul_nonneg (show 0≤n by omega) (show 0≤3*n-4*x by omega)
  have :=Int.mul_nonneg (show 0≤n by omega) (show 0≤4*x-1*n by omega)
  grind

theorem part15_2 (hn : 0<n) (hx : 3*n≤4*x) (hy : 4*x≤6*n) :
    52500*n*(6*n-x)≤5*(3*n+x)*rate n x := by
  have f : 18900*n-5600*x≤rate n x := by unfold rate;omega
  have :=Int.mul_le_mul_of_nonneg_left f (show 0≤3*n+x by omega)
  have :=Int.mul_nonneg (show 0≤4*x-3*n by omega) (show 0≤6*n-4*x by omega)
  have :=Int.mul_nonneg (show 0≤n by omega) (show 0≤6*n-4*x by omega)
  have :=Int.mul_nonneg (show 0≤n by omega) (show 0≤4*x-3*n by omega)
  grind

theorem part15_3 (hn : 0<n) (hx : 6*n≤4*x) (hy : 4*x≤9*n) :
    52500*n*(6*n-x)≤5*(3*n+x)*rate n x := by
  have f : 16500*n-4000*x≤rate n x := by unfold rate;omega
  have :=Int.mul_le_mul_of_nonneg_left f (show 0≤3*n+x by omega)
  have :=Int.mul_nonneg (show 0≤4*x-6*n by omega) (show 0≤9*n-4*x by omega)
  have :=Int.mul_nonneg (show 0≤n by omega) (show 0≤9*n-4*x by omega)
  have :=Int.mul_nonneg (show 0≤n by omega) (show 0≤4*x-6*n by omega)
  grind

theorem part15_4 (hn : 0<n) (hx : 9*n≤4*x) (hy : 4*x≤13*n) :
    52500*n*(6*n-x)≤5*(3*n+x)*rate n x := by
  have f : 13980*n-2880*x≤rate n x := by unfold rate;omega
  have :=Int.mul_le_mul_of_nonneg_left f (show 0≤3*n+x by omega)
  have :=Int.mul_nonneg (show 0≤4*x-9*n by omega) (show 0≤13*n-4*x by omega)
  have :=Int.mul_nonneg (show 0≤n by omega) (show 0≤13*n-4*x by omega)
  have :=Int.mul_nonneg (show 0≤n by omega) (show 0≤4*x-9*n by omega)
  grind

theorem part15_5 (hn : 0<n) (hx : 13*n≤4*x) (hy : 4*x≤18*n) :
    52500*n*(6*n-x)≤5*(3*n+x)*rate n x := by
  have f : 11172*n-2016*x≤rate n x := by unfold rate;omega
  have :=Int.mul_le_mul_of_nonneg_left f (show 0≤3*n+x by omega)
  have :=Int.mul_nonneg (show 0≤4*x-13*n by omega) (show 0≤18*n-4*x by omega)
  have :=Int.mul_nonneg (show 0≤n by omega) (show 0≤18*n-4*x by omega)
  have :=Int.mul_nonneg (show 0≤n by omega) (show 0≤4*x-13*n by omega)
  grind

theorem part15_6 (hn : 0<n) (hx : 18*n≤4*x) (hy : 4*x≤24*n) :
    52500*n*(6*n-x)≤5*(3*n+x)*rate n x := by
  have f : 8400*n-1400*x≤rate n x := by unfold rate;omega
  have :=Int.mul_le_mul_of_nonneg_left f (show 0≤3*n+x by omega)
  have :=Int.mul_nonneg (show 0≤4*x-18*n by omega) (show 0≤24*n-4*x by omega)
  have :=Int.mul_nonneg (show 0≤n by omega) (show 0≤24*n-4*x by omega)
  have :=Int.mul_nonneg (show 0≤n by omega) (show 0≤4*x-18*n by omega)
  grind

theorem part14_0 (hn : 0<n) (hx : 0*n≤4*x) (hy : 4*x≤1*n) :
    52500*n*(13*n-2*x)≤28*(n+x)*rate n x := by
  have f : 24375*n-22500*x≤rate n x := by unfold rate;omega
  have :=Int.mul_le_mul_of_nonneg_left f (show 0≤n+x by omega)
  have :=Int.mul_nonneg (show 0≤4*x-0*n by omega) (show 0≤1*n-4*x by omega)
  have :=Int.mul_nonneg (show 0≤n by omega) (show 0≤1*n-4*x by omega)
  have :=Int.mul_nonneg (show 0≤n by omega) (show 0≤4*x-0*n by omega)
  grind

theorem part14_1 (hn : 0<n) (hx : 1*n≤4*x) (hy : 4*x≤3*n) :
    52500*n*(13*n-2*x)≤28*(n+x)*rate n x := by
  have f : 20775*n-8100*x≤rate n x := by unfold rate;omega
  have :=Int.mul_le_mul_of_nonneg_left f (show 0≤n+x by omega)
  have :=Int.mul_nonneg (show 0≤4*x-1*n by omega) (show 0≤3*n-4*x by omega)
  have :=Int.mul_nonneg (show 0≤n by omega) (show 0≤3*n-4*x by omega)
  have :=Int.mul_nonneg (show 0≤n by omega) (show 0≤4*x-1*n by omega)
  grind

theorem fifteen (hn : 0<n) (hx : 0≤x) :
    52500*n*(6*n-x)≤5*(3*n+x)*rate n x := by
  by_cases b0 : 4*x≤1*n
  · exact part15_0 hn (by omega) b0
  by_cases b1 : 4*x≤3*n
  · exact part15_1 hn (by omega) b1
  by_cases b2 : 4*x≤6*n
  · exact part15_2 hn (by omega) b2
  by_cases b3 : 4*x≤9*n
  · exact part15_3 hn (by omega) b3
  by_cases b4 : 4*x≤13*n
  · exact part15_4 hn (by omega) b4
  by_cases b5 : 4*x≤18*n
  · exact part15_5 hn (by omega) b5
  by_cases b6 : 4*x≤24*n
  · exact part15_6 hn (by omega) b6
  have :=Int.mul_nonneg (show 0≤n by omega) (show 0≤x-6*n by omega)
  have :=Int.mul_nonneg (show 0≤3*n+x by omega) (posRate n x)
  grind

theorem fourteen (hn : 0<n) (hx : 0≤x) (i : 2*x≤11*n) :
    52500*n*(13*n-2*x)≤28*(n+x)*rate n x := by
  by_cases h : 4*x≤n
  · exact part14_0 hn (by omega) (by omega)
  by_cases g : 4*x≤3*n
  · exact part14_1 hn (by omega) g
  have f :=Int.mul_le_mul_of_nonneg_left (fifteen hn hx) (show 0≤28*(n+x) by omega)
  have k : 6*x*x-35*n*x+9*n*n≤0 := by
    have :=Int.mul_nonneg (show 0≤2*x-n by omega) (show 0≤11*n-2*x by omega)
    have :=Int.mul_nonneg (show 0≤n by omega) (show 0≤15*n-2*x by omega)
    grind
  have := Int.mul_le_mul_of_nonneg_left k (show 0≤n by omega)
  apply Int.le_of_mul_le_mul_left _ (show 0<5*(3*n+x) by omega)
  grind
end E612.Tide
