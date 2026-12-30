import CanopyRoll
namespace E612.Canopy
open Large HalfCore Ash Ivy
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {T Q a v u h H M g s f e j' l' D C : Int}
variable {lev : Nat → Int}
variable {D0 E0 K0 L0 S0 S1 a0 b0 U0 V0 W0 R0 P0 i0 j0 : Int}
variable {I J K N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

theorem top (hr : 16≤r) (hx : 1≤x) (xm : x≤r-6) (ha : 1≤a)
    (hp : 1≤p) (h : a≤9*(3*r-1)+p-2) :
    value r x a ≤ weight r*(a+2*(r+4-x)+p-1) := by
  have :=floorPhi (a:=a) (h:=r+4-x) (by omega) (by omega)
  have :=Int.mul_nonneg (show 0≤9*(3*r-1)+p-1-a by omega) (show 0≤r+4-x by omega)
  have :=Int.mul_nonneg (show 0≤p-1 by omega) (show 0≤weight r-4*(r+4-x) by unfold weight;omega)
  have :=Int.mul_nonneg (show 0≤weight r-2*(9*(3*r-1))-(r-4) by unfold weight;omega)
    (show 0≤r+4-x by omega)
  unfold value amount;grind


variable (g0 : Track r w lev)
include g0

theorem finish (h : hit r w (m+3)) (y : ¬hit r w (m+2))
    (f : b≤bal r w lev (m+3)+weight r*((w (m+3)).a-(w (m+3)).u)) :
    ready r w lev b (m+3) := by
  have hr:=g0.hr;have u:=rates hr
  have w0 : 5*rate r≤weight r:=by unfold rate weight;omega
  have :=Int.mul_le_mul_of_nonneg_left (g0.good (m+3)).2.2.1 (show 0≤weight r by omega)
  have d:=g0.check (m+2)
  unfold bal at f
  constructor
  · have :=valLow hr (g0.good (m+4)).1 h
    unfold passes;simp only [Nat.add_assoc,Nat.reduceAdd] at *
    grind
  intro p
  have t0:=high (nineWide hr) (g0.check (m+3)) h p
  have l:=pairSum g0 (m+3)
  have s:=d.2.1
  unfold hit mark at y h
  simp only [Nat.add_assoc,Nat.reduceAdd] at *
  have :=Int.mul_le_mul_of_nonneg_left (show
    (w (m+4)).a-(w (m+3)).u+1 ≤ 3*(9*r-(w (m+3)).a+(w (m+4)).u-9)+(r-6+1)
    by omega) (show 0≤weight r by omega)
  grind
end E612.Canopy
