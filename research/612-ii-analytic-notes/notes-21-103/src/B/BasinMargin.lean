import BasinReserve
namespace E612.Basin
open Hill Bank Bridge Lake
set_option maxHeartbeats 9200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}


open Endpoint
def edgeCost (r d : Int) := 40040*(27*r-9+11*(d-9))-34320*max 0 (3*r-11)-
    5005*max 0 (32*(d-9)-37*r-7)
def minimum (r d : Int) := min (20020*75*r) (edgeCost r d)

theorem remote (hr : 80≤r) (g : 1≤B) (v : sector r A B) (o : 0≤u)
    (j : 2*(-u)≤Reef.tag r A B) :
    27*r-2*(A+B)≤75+9*u := by
  have x:=Reef.reserveTag (by omega : 16≤r) j
  have y:=water (A:=A) (by omega : 16≤r) g
  have e:=Rat.intCast_le_intCast.mpr hr
  have f:=Rat.intCast_le_intCast.mpr o
  have b:=Rat.intCast_le_intCast.mpr g
  by_cases a : 27*r-2*(A+B)≤75+9*u
  · exact a
  have l:=Rat.intCast_le_intCast.mpr (show 75+9*u≤27*r-2*(A+B) by omega)
  have :=nn (show 0≤(r:Rat)-1 by grind) (show 0≤27*(r:Rat)-2*(A+B)-75-9*u by grind)
  have :=nn (show 0≤(r:Rat)-80 by grind) (show 0≤(u:Rat) by grind)
  grind

theorem nearPrice (hr : 80≤r) (g : 1≤B) (c : 63≤d) (v : 2*A+B≤27*r-d)
    (j : 0≤Reef.tag r A B) :
    minimum r d≤pool r A B := by
  have f:=floorPool (x:=A) (L:=B) (by omega : 16≤r)
  have l : 13*r≤A+B := by
    by_cases h : A+B≤13*r
    · have :=deep hr g h;omega
    omega
  by_cases a : 2*(A+B)≤27*r-10
  · have u : 5*r<4*B := by
      by_cases m : 4*B≤5*r
      · have :=belowZero hr l a m (by omega) g;omega
      omega
    unfold minimum;omega
  unfold minimum edgeCost;omega

theorem farPrice (hr : 80≤r) (g : 1≤B) (st : sector r A B) (v : 2*A+B≤27*r-d-25*(u+3))
    (o : 1≤u) (j : 2*(-u)≤Reef.tag r A B) :
    edgeCost r d≤pool r A B := by
  have l:=remote hr g st (by omega : 0≤u) j
  have f:=floorPool (x:=A) (L:=B) (by omega : 16≤r)
  unfold edgeCost;omega

theorem member (hr : 80≤r) (g : 1≤B) (st : sector r A B)
    (j : 2*(h-k)≤Reef.tag r A B) (c : 63≤d) (v : 2*A+B-25*h≤27*r-d-25*(k+3)) :
    minimum r d≤pool r A B ∧ h≤k+3 := by
  have u :=Reef.tagBound (by omega : 16≤r) st
  refine ⟨?_,by omega⟩
  by_cases a : k≤h
  · exact nearPrice hr g c (by omega) (by omega)
  have :=farPrice hr g st (by omega : 2*A+B≤27*r-d-25*(k-h+3)) (by omega) (by omega)
  unfold minimum;omega
end E612.Basin
