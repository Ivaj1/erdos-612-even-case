import CanopyForce
namespace E612.Canopy
open Large HalfCore Ash Ivy
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {T Q a v u h H M g s f e j' l' D C : Int}
variable {lev : Nat → Int}
variable {D0 E0 K0 L0 S0 S1 a0 b0 U0 V0 W0 R0 P0 i0 j0 : Int}
variable {I J K N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

def weight (r : Int) := 28*(2*r-1)
def rate (r : Int) := (2*r-8)/3

theorem rates (hr : 16≤r) :
    0<rate r ∧ 3*rate r≤2*(r-4) ∧ weight r≤120*rate r ∧ rate r≤r ∧ 0<weight r := by
  unfold rate weight;omega

theorem tilt (hr : 16≤r) (hh : h≤r+3) (gg : 10≤g)
    (u : Pair (2*r-1) 13 a b h g p q) (hv : 1≤v)
    (hz : 0≤z) (z0 : a+v-q=z) :
    phi z g-phi a h+(r-4)*(1+h-g) ≤ weight r*(q-13) := by
  rw [show weight r=2*coeff (2*r-1) 13 by unfold weight coeff;grind]
  have i:=u.ph;have e:=u.turn;have a0:=u.ax
  by_cases j : h<g
  · have :=Int.mul_nonpos_of_nonneg_of_nonpos (show 0≤r-4 by omega) (show 1+h-g≤0 by omega)
    have :=transport u hv hz z0
    have :=(ceilingLoss u).1;omega
  have l : 13<q:=by
    by_cases d0 : q≤13
    · have :=(threshold u d0).1;omega
    omega
  by_cases x0 : a≤h
  · exact lowBound hr hh u l (diagonal (by omega) (by omega) u.tail x0 (by omega)
      (by omega) (by omega))
  by_cases p0 : p≤13
  · exact start hr u (by omega) hv z0 l p0
  exact above hr hh u hv z0 (by omega) (by omega) (by omega)

def value (r x a : Int) := amount (r+4) (weight r) 2 x a + 2*(r-4)*(r-6-x)

theorem valLow (hr : 16≤r) (da : 1≤a) (xh : x≤r-6) :
    weight r*a≤value r x a := by
  have :=amountLow (nineWide hr) (a:=a) (by omega) xh
  have :=Int.mul_nonneg (show 0≤2*(r-4) by omega) (show 0≤r-6-x by omega)
  unfold value weight;omega
end E612.Canopy
