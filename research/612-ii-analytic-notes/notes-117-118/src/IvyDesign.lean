import IvyPlate
namespace E612.Ivy
open Large HalfCore Ash Oak
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {T Q a v u h H M g s f e j' l' D C : Int}
variable {D0 E0 K0 L0 S0 S1 a0 b0 U0 V0 W0 R0 P0 i0 j0 : Int}
variable {I J K N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

structure Design (r t Q M D0 U0 V0 W0 : Int)  : Prop extends Band r t Q M where
  cut : 1≤D0
  limit : D0≤M
  thick : 3*D0≤t*(3*r-1)
  bigWidth : (Q-1)*(2*r-1)<t*(3*r-1)-2*D0
  u : 1≤U0
  v : U0≤V0
  w : 1≤W0
  three : W0*scale r Q=3*U0-V0
  quota : (3*U0-V0)*Q+V0≥3*U0*t
  large : U0≥W0*(t*(3*r-1))
  intake : (4*W0*M≤U0 ∧ U0*(5*Q-4*t-4*(M-D0)+2)≥2*(V0-U0)*(t*(3*r-1))) ∨
    (2*W0*M≤3*U0 ∧ U0*(3*Q-2*t-2*(M-D0)+1)≥(V0-U0)*(t*(3*r-1))+2*W0*M*Q)
  oneH : 0≤U0-2*W0*D0
  oneG : 0≤W0*(2*(t*(3*r-1)+1-2*D0)-(M-1))-U0
  singles : U0*(t-1)≤(V0-U0)*(t*(3*r-1)+1-3*D0)
      + (W0*(2*(t*(3*r-1)+1-3*D0)-(M-1)))*(M-D0)

def amount (M V0 W0 x a : Int) := V0*a-W0*phi a (M-x)

theorem amountLow (k : Design r t Q M D0 U0 V0 W0)
    (xa : 0≤a) (xs : x≤D0) :
    V0*a ≤ amount M V0 W0 x a := by
  have :=k.w;have :=k.limit
  have :=Int.mul_nonpos_of_nonneg_of_nonpos (show 0≤W0 by omega)
    (nonpos xa (show 0≤M-x by omega))
  unfold amount;omega

theorem payThree (k : Design r t Q M D0 U0 V0 W0)
    (e : Pair (2*r-1) Q a b (M-x) (M-y) p q)
    (v0 : 1≤v) (z1 : 0≤z) (z0 : a+v-q=z) :
    amount M V0 W0 x a + V0*(v-1) ≤ 3*U0*(q-t) + amount M V0 W0 y z := by
  have sl : phi z (M-y)-phi a (M-x) ≤ scale r Q*(q-Q) := by
    have :=transport e v0 z1 z0
    have :=(ceilingLoss e).1;unfold scale;omega
  have :=Int.mul_le_mul_of_nonneg_left sl (show 0≤W0 by have :=k.w;omega)
  have s : (W0*scale r Q)*(q-Q)=(3*U0-V0)*(q-Q):=by rw [k.three]
  have :=k.quota
  unfold amount
  rw [←z0] at *
  grind
end E612.Ivy
