import FernFloor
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

variable (e : Spin r T h g a b z p q u v)
include e

theorem backRate (q0 : 14≤q) (pq : q≤p) :
    raw T h a u ≤ 360*T*(q-9) + raw T g z v := by
  have t:=e.ht;have r0:=e.hr;have j:=e.hv;have l:=e.next;have d:=e.side
  have :=e.oh;have h0:=e.lh
  have g0:=antiH (a:=z) (show h≤g by omega)
  have f : phi z g-phi a h≤2*(q-1)*T+T*(v-1) := by
    have a0:=e.ha;have z1:=e.hz
    have s:=Int.mul_nonneg (show 0≤T by omega) (show 0≤v-1 by omega)
    by_cases k : 0≤h
    · have :=horizontal (a:=a) (b:=z) (j:=q-1) (by omega) (by omega) k (by omega) (by omega)
      have :=Int.mul_le_mul_of_nonneg_left (show h≤T by omega) (show 0≤q-1 by omega)
      grind
    rw [full (show h≤a by omega)]
    rw [full (show h≤z by omega)] at g0
    have :=Int.mul_nonneg (show 0≤ -h by omega) (show 0≤q-1 by omega)
    have :=Int.mul_nonneg (show 0≤T by omega) (show 0≤q-1 by omega)
    have :=Int.mul_nonneg (show 0≤T+2*h by omega) (show 0≤v-1 by omega)
    rw [show z=a+v-q by omega] at g0
    grind
  have :=(coins (g:=h) (by omega : 1≤T) e.hu).1
  have :=(coins (g:=g) (by omega : 1≤T) e.hv).2
  have :=Int.mul_nonneg (show 0≤T by omega) (show 0≤v-1 by omega)
  have :=Int.mul_nonneg (show 0≤T by omega) (show 0≤q-14 by omega)
  have :=Int.mul_nonneg (show 0≤T by omega) (show 0≤g-h by omega)
  have :=Int.mul_le_mul_of_nonneg_left (Int.le_of_eq l) (show 0≤T by omega)
  unfold raw;grind

theorem frontRate (p0 : 15≤p) (pq : p≤q) :
    raw T h a u ≤ 360*T*(q-9) + raw T g z v := by
  have t:=e.ht;have r0:=e.hr;have hv:=e.hv;have j:=e.side;have d:=e.sum;have l:=e.next
  have x:=e.oh;have y:=e.og;have b0:=e.hb;have g0:=e.lg
  have eq : 28*T*(q-13)-((g*g-2*z*g)-(h*h-2*a*h)) =
      2*(14*T*(p-13)-(p-1)*h)+2*(b-1)*(h-g)+2*(v-1)*g+(h-g)*(2*T-h-g) := by
    rw [show z=a+v-q by omega,show a=13*T+q+g-b by omega,show q=p+h-g by omega]
    grind
  have :=wedge e
  have :=(coins (g:=h) (by omega : 1≤T) e.hu).1
  have :=(coins (g:=g) (by omega : 1≤T) e.hv).2
  have :=Int.mul_nonneg (show 0≤T by omega) (show 0≤v-1 by omega)
  have :=Int.mul_nonneg (show 0≤T+6*g by omega) (show 0≤v-1 by omega)
  have :=Int.mul_nonneg (show 0≤T by omega) (show 0≤p-15 by omega)
  have :=Int.mul_nonneg (show 0≤T-h by omega) (show 0≤p-1 by omega)
  have :=Int.mul_nonneg (show 0≤b-1 by omega) (show 0≤h-g by omega)
  have :=Int.mul_nonneg (show 0≤2*T-h-g by omega) (show 0≤h-g by omega)
  have :=Int.mul_le_mul_of_nonneg_left (Int.le_of_eq j) (show 0≤T by omega)
  have :=Int.mul_le_mul_of_nonneg_left (Int.le_of_eq l) (show 0≤T by omega)
  unfold raw;grind

theorem rotate : raw T h a u ≤ 360*T*(q-9) + raw T g z v := by
  have t:=e.ht;have r0:=e.hr;have hv:=e.hv
  by_cases s : q≤13 ∧ p≤13
  · exact shortPay e s.1 s.2
  by_cases y : 14≤q ∧ q≤p
  · exact backRate e y.1 y.2
  by_cases z : 15≤p ∧ p≤q
  · exact frontRate e z.1 z.2
  have b0 : 0≤(14-p)*(16*(q-14)+1) := by
    by_cases l : 14≤q
    · exact Int.mul_nonneg (by omega) (by omega)
    exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have n:=Int.mul_nonneg (show 0≤T by omega)
     (show 0≤(14-p)*(16*(q-14)+1)+70*(v-1) by omega)
  have :=compare e
  have :=(coins (g:=h) (by omega : 1≤T) e.hu).1
  omega
end E612.Fern
