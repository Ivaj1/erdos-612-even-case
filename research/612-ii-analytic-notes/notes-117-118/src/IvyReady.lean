import IvySingle
import IvyParity
namespace E612.Ivy
open Large HalfCore Ash Oak
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {T Q a v u h H M g s f e j' l' D C : Int}
variable {D0 E0 K0 L0 S0 S1 a0 b0 U0 V0 W0 R0 P0 i0 j0 : Int}
variable {I J K N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

theorem high (k : Design r t Q M D0 U0 V0 W0)
    (e : Check r t A X B) (a : A.a≤D0) (b : B.a≤D0) : Q≤X.u := by
  have :=e.2.1;have :=k.bigWidth;have r0:=k.hr
  have x:=e.1.2.2.2.2.1;have z:=e.1.2.2.2.2.2.2
  have :=Int.mul_le_mul_of_nonneg_right x (show 0≤X.u by have :=e.1.2.2.1;omega)
  by_cases s : X.u≤Q-1
  · have :=Int.mul_le_mul_of_nonneg_right s (show 0≤2*r-1 by omega)
    grind
  omega

theorem startTwo (k : Design r t Q M D0 U0 V0 W0)
    (x0 : 1≤x) (xh : x≤D0)
    (e : Q≤p) (ha : 1≤a)
    (upper : a≤t*(3*r-1)+p) (s : 2*D0+1-t*(3*r-1)+x≤D0+1-a+v-1) :
    amount M V0 W0 x a ≤ 3*U0*(t*r-x+p-t)+V0*(D0+1)+V0*(v-1) := by
  have l:=k.limit;have j:=k.ht;have b:=k.big;have u:=k.u;have w:=k.w;have y:=k.v
  have m:=Int.mul_le_mul_of_nonneg_left
    (floorPhi (a:=a) (h:=M-x) (by omega) (by omega)) (show 0≤W0 by omega)
  have z:=Int.mul_nonneg
    (Int.mul_nonneg (show 0≤W0 by omega) (show 0≤M-x by omega))
    (show 0≤t*(3*r-1)+p-a by omega)
  have g:=Int.mul_nonneg (show 0≤U0-W0*(t*(3*r-1)) by have :=k.large;omega)
    (show 0≤M-x by omega)
  have n:=Int.mul_nonneg (Int.mul_nonneg (show 0≤W0 by omega) (show 0≤p by omega))
    (show 0≤x by omega)
  have f:=Int.mul_le_mul_of_nonneg_left s (show 0≤V0 by omega)
  have :=Int.mul_nonneg (show 0≤V0-U0 by omega) (show 0≤2*D0+1+x by have :=k.cut;omega)
  have :=Int.mul_le_mul_of_nonneg_left e (show 0≤U0 by omega)
  unfold amount
  rcases k.intake with ⟨a0,b0⟩|⟨a0,b0⟩
  · have :=Int.mul_le_mul_of_nonneg_right a0 (show 0≤p by omega)
    grind
  have :=Int.mul_le_mul_of_nonneg_right a0 (show 0≤p-Q by omega)
  grind
end E612.Ivy
