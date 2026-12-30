import CanopySlope
namespace E612.Canopy
open Large HalfCore Ash Ivy
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {T Q a v u h H M g s f e j' l' D C : Int}
variable {lev : Nat → Int}
variable {D0 E0 K0 L0 S0 S1 a0 b0 U0 V0 W0 R0 P0 i0 j0 : Int}
variable {I J K N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

theorem single (hr : 16≤r)
    (x0 : 1≤x) (y0 : 1≤y) (xh : x≤r-6) (yh : y≤r-6)
    (z0 : 9*(3*r-1)+1≤x+y+z) :
    value r x y+rate r ≤ 3*weight r*(y-9*r) + value r y z := by
  have :=floorPhi (a:=y) (h:=r+4-x) (by omega) (by omega)
  have : phi z (r+4-y)≤(r+4-y)*(r+4-y)-2*z*(r+4-y):=cap
  have :=Int.mul_nonneg (show 0≤r-6-y by omega) (show 0≤r+4-x by omega)
  have :=Int.mul_nonneg (show 0≤2*z-(r+4-y)-(49*r-3) by omega) (show 0≤r+4-y by omega)
  have :=Int.mul_nonneg (show 0≤r-6-x by omega) (show 0≤50*r+4 by omega)
  have :=Int.mul_nonneg (show 0≤r-6-y by omega) (show 0≤44*r+14 by omega)
  have :=Int.mul_nonneg (show 0≤2*r-1 by omega) (show 0≤x+y+z-9*(3*r-1)-1 by omega)
  have :=rates hr
  unfold value amount weight;grind

theorem double (hr : 16≤r)
    (x0 : 1≤x) (xh : x≤r-6)
    (e : 13≤p) (ha : 1≤a)
    (upper : a≤9*(3*r-1)+p) (s : 2*(r-6)+1-9*(3*r-1)+x≤r-6+1-a+v-1) :
    value r x a + 2*rate r ≤
      3*weight r*(9*r-x+p-9)+weight r*(r-6+1)+weight r*(v-1) := by
  have :=floorPhi (a:=a) (h:=r+4-x) (by omega) (by omega)
  have :=Int.mul_nonneg (show 0≤r+4-x by omega) (show 0≤9*(3*r-1)+p-a by omega)
  have :=Int.mul_nonneg (show 0≤p by omega) (show 0≤x by omega)
  have :=Int.mul_nonneg (show 0≤r-6-x by omega) (show 0≤2*r-12 by omega)
  have :=Int.mul_nonneg (show 0≤p-13 by omega) (show 0≤r-16 by omega)
  have :=Int.mul_le_mul_of_nonneg_left s (show 0≤2*r-1 by omega)
  have :=rates hr
  unfold value amount weight;grind
end E612.Canopy
