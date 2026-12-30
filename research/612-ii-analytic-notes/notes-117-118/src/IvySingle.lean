import IvyDesign
namespace E612.Ivy
open Large HalfCore Ash Oak
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {T Q a v u h H M g s f e j' l' D C : Int}
variable {D0 E0 K0 L0 S0 S1 a0 b0 U0 V0 W0 R0 P0 i0 j0 : Int}
variable {I J K N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

theorem payOne (k : Design r t Q M D0 U0 V0 W0)
    (x0 : 1≤x) (y0 : 1≤y) (xh : x≤D0) (yh : y≤D0)
    (z0 : t*(3*r-1)+1≤x+y+z) :
    amount M V0 W0 x y ≤ 3*U0*(y-t*r) + amount M V0 W0 y z := by
  let d:=t*(3*r-1)
  have b:=k.thick;have j:=k.limit;have w:=k.w;have a:=k.u;have v:=k.v
  have n:=k.oneG
  have zg : M-y≤z := by
    have :=k.ident;have :=k.bound
    have :=Int.mul_nonneg (show 0≤2*r-1 by have :=k.hr;omega)
      (show 0≤Q-2 by have :=k.big;omega)
    grind
  have l:=Int.mul_le_mul_of_nonneg_left
    (floorPhi (a:=y) (h:=M-x) (by omega) (by omega)) (show 0≤W0 by omega)
  have p:=Int.mul_le_mul_of_nonneg_right (k.oneH) (show 0≤D0-x by omega)
  have q:=Int.mul_le_mul_of_nonneg_right n (show 0≤D0-y by omega)
  have z1:=Int.mul_le_mul_of_nonneg_left z0 (show 0≤U0 by omega)
  have z2:=Int.mul_le_mul_of_nonneg_left
    (show t*(3*r-1)+1-3*D0≤z-y by omega) (show 0≤V0-U0 by omega)
  have i:=Int.mul_nonneg
    (Int.mul_nonneg (show 0≤W0 by omega) (show 0≤M-x by omega)) (show 0≤D0-y by omega)
  have e:=Int.mul_nonneg
    (Int.mul_nonneg (show 0≤W0 by omega) (show 0≤M-y by omega))
      (show 0≤2*z-(M-y)-(2*(t*(3*r-1)+1-2*D0)-(M-1)) by omega)
  have u:=k.singles
  unfold amount
  rw [full zg]
  grind
end E612.Ivy
