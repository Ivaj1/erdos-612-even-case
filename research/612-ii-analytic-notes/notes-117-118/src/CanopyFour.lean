import CanopyGaps
namespace E612.Canopy
open Large HalfCore Ash Ivy
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {T Q a v u h H M g s f e j' l' D C : Int}
variable {lev : Nat → Int}
variable {D0 E0 K0 L0 S0 S1 a0 b0 U0 V0 W0 R0 P0 i0 j0 : Int}
variable {I J K N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

theorem jump (hr : 16≤r)
    (e : Jump r 9 (r-6) x a b z y f p q s v) :
    value r x a + 4*rate r + 28*(2*r-1)*(v-1) ≤
      3*(28*(2*r-1))*(q+y-9-9*r) + value r y f := by
  have x0:=e.pos;have k0:=e.extra;have y0:=e.sides
  have k:=belowNine hr e;have top:=e.top
  have h:=e.last;have j:=e.left;have l:=e.right
  have i:=floorPhi (a:=a) (h:=r+4-x) (by omega) (by omega)
  have u:=Int.mul_nonneg (show 0≤28*r-14 by omega) (show 0≤p+q+s-19 by omega)
  have :=congrArg (fun n=>r*n) (show f-a=v+p+s-2*q-x-2*y+9*(3*r-1) by omega)
  have :=rates hr
  unfold value amount weight
  by_cases q0 : q≤10*r
  · have m : phi f (r+4-y)≤(r+4-y)*(r+4-y)-2*f*(r+4-y):=cap
    have d : 2*f-(r+4-y)≥50*r-2*q := by omega
    have a0 : 0≤28*r-14-2*a-(r-4):=by omega
    have f0 : 0≤2*f-(r+4-y)-(28*r-14)+(r-4):=by omega
    have :=Int.mul_nonneg a0 (show 0≤r+4-x-10 by omega)
    have :=Int.mul_nonneg f0 (show 0≤r+4-y-10 by omega)
    have :=Int.mul_nonneg (show 0≤28*r-54 by omega) (show 0≤p+q+s-19 by omega)
    grind
  have m:=nonpos (a:=f) (h:=r+4-y) (by omega) (by omega)
  have :=Int.mul_nonneg (show 0≤28*r-14 by omega) (show 0≤p+s-2 by omega)
  have :=Int.mul_nonneg (show 0≤28*r-14 by omega) (show 0≤q-10*r by omega)
  have :=Int.mul_nonneg (show 0≤28*r-14 by omega) (show 0≤r-6-x by omega)
  have :=Int.mul_nonneg (show 0≤28*r-14 by omega) (show 0≤y-1 by omega)
  have :=Int.mul_nonneg (show 0≤54*r-a by omega) (show 0≤r+4-x by omega)
  have :=Int.mul_nonneg (show 0≤r by omega) (show 0≤x-1 by omega)
  have :=Int.mul_nonneg (show 0≤r-4 by omega) (show 0≤r-6-y by omega)
  have :=Int.mul_nonneg (show 0≤r-4 by omega) (show 0≤x-1 by omega)
  have :=Int.mul_nonneg (show 0≤r-16 by omega) (show 0≤r by omega)
  grind
end E612.Canopy
