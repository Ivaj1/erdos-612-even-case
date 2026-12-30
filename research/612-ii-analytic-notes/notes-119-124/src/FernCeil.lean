import FernFree
namespace E612.Fern
open Large HalfCore Ash Ivy
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {T Q a v u h H M g s f j' l' D C : Int}
variable {M0 r0 v0 z0 b1 b2 h0 h1 Y0 : Int}
variable {lev : Nat → Int}
variable {D0 E0 K0 L0 S0 S1 a0 b0 U0 V0 W0 R0 P0 i0 j0 : Int}
variable {I J K N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

def base (r T : Int) := T*(132*r)
def roof (r T x : Int) := T*(132*r+360*(9*r-x))
def value (r x a u : Int) :=
  let T:=2*r-1
  min (roof r T x) (max (base r T) (raw T (r+4-x) a u))

theorem bottom (hr : 16≤r) (s : x≤9*r) : (2*r-1)*(132*r) ≤ value r x a u := by
  have :=Int.mul_nonneg (show 0≤2*r-1 by omega) (show 0≤9*r-x by omega)
  have p : (2*r-1)*(132*r)≤roof r (2*r-1) x:=by unfold roof;grind
  unfold value base;dsimp;omega

theorem ceiling : value r x a u ≤ (2*r-1)*(132*r+360*(9*r-x)) := by
  unfold value roof;dsimp;omega

theorem bound (hr : 16≤r) (ht : T=2*r-1)
    (hh : -T≤6*h) (hx : h≤r+3) (a0 : 1≤a) (u0 : 1≤u) :
    T*(118*a-6*r-32*(u-1)) ≤ raw T h a u ∧ raw T h a u ≤ T*(131*a+15*(r+3)) := by
  have ht0 : 1≤T:=by omega
  have :=coins (g:=h) ht0 u0
  have hu:=Int.mul_le_mul_of_nonneg_left hx (show 0≤T by omega)
  have hs:=Int.mul_nonneg (show 0≤T+6*h by omega) (show 0≤T by omega)
  have hw:=Int.mul_nonneg (show 0≤T by omega) (show 0≤T by omega)
  have hz:=Int.mul_nonneg (show 0≤T by omega) (show 0≤a by omega)
  unfold raw
  by_cases l : 0≤h
  · have :=nonpos (a:=a) (by omega) l
    have :=floorPhi (a:=a) (by omega) l
    have :=Int.mul_nonneg (show 0≤10*T-16*h by omega) (show 0≤a by omega)
    have :=Int.mul_nonneg (show 0≤r by omega) (show 0≤T by omega)
    have :=Int.mul_nonneg (show 0≤T by omega) l
    constructor <;> grind
  rw [full (show h≤a by omega)]
  have :=sqr h
  have :=Int.mul_nonneg (show 0≤ -h by omega) (show 0≤a by omega)
  have :=Int.mul_nonneg (show 0≤T+6*h by omega) (show 0≤a by omega)
  have :=Int.mul_nonneg (show 0≤T+6*h by omega) (show 0≤T-6*h by omega)
  have :=Int.mul_nonneg (show 0≤T by omega) (show 0≤2*r-T by omega)
  constructor <;> grind
end E612.Fern
