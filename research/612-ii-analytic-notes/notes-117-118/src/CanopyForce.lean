import IvyFinal
namespace E612.Canopy
open Large HalfCore Ash Ivy
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {T Q a v u h H M g s f e j' l' D C : Int}
variable {lev : Nat → Int}
variable {D0 E0 K0 L0 S0 S1 a0 b0 U0 V0 W0 R0 P0 i0 j0 : Int}
variable {I J K N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

theorem above (hr : 16≤r) (hh0 : h≤r+3) (u : Pair (2*r-1) 13 a b h g p q) (hv : 1≤v)
    (z0 : a+v-q=z) (h0 : h≤a) (pq : p≤q) (k0 : 13<p) :
    phi z g-phi a h+(r-4)*(1+h-g) ≤ 2*coeff (2*r-1) 13*(q-13) := by
  have v0:=u.turn;have v1:=u.widths
  have id : 2*coeff (2*r-1) 13*(q-13) - ((g*g-2*z*g)-(h*h-2*a*h))
    = 2*(coeff (2*r-1) 13*(p-13)-(p-1)*h) + 2*(b-1)*(h-g)
        + 2*(v-1)*g + (h-g)*(2*(2*r-1)-h-g) := by
    rw [←z0, show a=(2*r-1)*13+q+g-b by omega, show q=p+h-g by omega]
    unfold coeff;grind
  have t0:=u.base;have x:=u.key;have hh:=u.maxh; have gg:=u.maxg
  have a0 : p-1≤13*(p-13) := by
    have :=Int.mul_le_mul_of_nonneg_right (show 1≤p-13 by omega) (show 0≤13-1 by omega)
    grind
  have f : (2*r-1)≤coeff (2*r-1) 13*(p-13)-(p-1)*h := by
    have :=Int.mul_le_mul_of_nonneg_left a0 (show 0≤(2*r-1) by omega)
    have :=Int.mul_le_mul_of_nonneg_left hh (show 0≤p-1 by omega)
    have :=Int.mul_le_mul_of_nonneg_left (show 1≤p-13 by omega) (show 0≤(2*r-1) by omega)
    unfold coeff;grind
  have :=Int.mul_nonneg (show 0≤b-1 by have :=u.by';omega) (show 0≤h-g by omega)
  have :=Int.mul_nonneg (show 0≤v-1 by omega) u.tail
  have :=Int.mul_nonneg (show 0≤h-g by omega) (show 0≤2*(2*r-1)-h-g by omega)
  have :=Int.mul_nonneg (show 0≤h-g by omega) (show 0≤2*(2*r-1)-h-g-(r-4) by omega)
  have : phi z g≤g*g-2*z*g:=cap
  rw [full h0]
  grind


theorem lowBound (hr : 16≤r) (hh : h≤r+3)
    (u : Pair (2*r-1) 13 a b h g p q) (key : 13<q)
    (e : phi z g-phi a h ≤ 2*(q-1)*h) :
    phi z g-phi a h+(r-4)*(1+h-g) ≤ 2*coeff (2*r-1) 13*(q-13) := by
  have :=u.turn;have :=u.ph
  have :=Int.mul_le_mul_of_nonneg_left hh (show 0≤q-1 by omega)
  have :=Int.mul_le_mul_of_nonneg_left (show 1+h-g≤q by omega) (show 0≤r-4 by omega)
  have :=Int.mul_nonneg (show 0≤q-14 by omega) (show 0≤r-16 by omega)
  unfold coeff;grind

theorem start (hr : 16≤r)
    (u : Pair (2*r-1) 13 a b h g p q)
    (k : h≤a) (hv : 1≤v) (z0 : a+v-q=z) (d0 : 13<q) (p0 : p≤13) :
    phi z g-phi a h+(r-4)*(1+h-g) ≤ 2*coeff (2*r-1) 13*(q-13) := by
  have l:=contactFormula u z0
  have s:=u.touch;have t:=u.turn
  have :=congrArg (fun x=>r*x) t
  have :=Int.mul_nonneg (show 0≤v by omega) u.tail
  have :=sqr (h-g)
  have :=Int.mul_nonneg (show 0≤r-4 by omega) (show 0≤h-g-1 by omega)
  have :=Int.mul_nonneg (show 0≤2*r-1 by omega)
    (Int.mul_nonneg (show 0≤13-p by omega) (show 0≤q-14 by omega))
  have :=Int.mul_nonneg (show 0≤r+3 by omega) (show 0≤h-g by omega)
  have : phi z g≤g*g-2*z*g:=cap
  rw [full k];unfold coeff;grind
end E612.Canopy
