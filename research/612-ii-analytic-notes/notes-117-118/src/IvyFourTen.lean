import IvyFourNine
namespace E612.Ivy
open Large HalfCore Ash Oak
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {T Q a v u h H M g s f e j' l' D C : Int}
variable {lev : Nat → Int}
variable {D0 E0 K0 L0 S0 S1 a0 b0 U0 V0 W0 R0 P0 i0 j0 : Int}
variable {I J K N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

theorem jumpTwelve (e : Jump 12 10 5 x a b z y f p q s v) :
    amount 5 11040 27 x a + 11040*(v-1) ≤
      3*10304*(q+y-10-10*12) + amount 5 11040 27 y f := by
  have x0:=e.pos;have k0:=e.extra;have y0:=e.sides
  have k:=belowTen e;have top:=e.top
  have h:=e.last;have j:=e.left;have l:=e.right
  have i:=floorPhi (a:=a) (h:=5-x) (by omega) (by omega)
  unfold amount
  by_cases q0 : q≤40
  · have m : phi f (5-y)≤(5-y)*(5-y)-2*f*(5-y):=cap
    have :=Int.mul_nonneg (show 0≤10304-54*a by omega) (show 0≤5-x by omega)
    have :=Int.mul_nonneg (show 0≤54*f-27*(5-y)-10304 by omega) (show 0≤5-y by omega)
    grind
  have m:=nonpos (a:=f) (h:=5-y) (by omega) (by omega)
  have :=Int.mul_nonneg (show 0≤700-a by omega) (show 0≤5-x by omega)
  grind
end E612.Ivy
