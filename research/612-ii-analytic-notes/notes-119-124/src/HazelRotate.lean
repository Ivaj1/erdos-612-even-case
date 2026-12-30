import HazelEdge
namespace E612.Hazel
open Large HalfCore Ash Ivy
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {T Q a v u h H M g s f j' l' D C : Int}
variable {M0 r0 v0 z0 b1 b2 h0 h1 Y0 : Int}
variable {lev : Nat → Int}
variable {D0 E0 K0 L0 S0 S1 a0 b0 U0 V0 W0 R0 P0 i0 j0 : Int}
variable {I J K N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

variable (e : Spin h g a b z p q u v)
include e

theorem highLeft (l : 16≤q) (s : q≤p) :
    raw h a u ≤30912*(q-10)+raw g z v := by
  have d:=e.side;have j:=e.next;have i:=e.hv;have r:=e.lh;have t:=e.oh
  have k:=(coins (g:=h) e.hu).1;have k1:=(coins (g:=g) e.hv).2
  have a2:=e.ha;have z2:=e.hz
  have a1:=antiH (a:=z) (show h≤g by omega)
  by_cases x : 0≤h
  · have :=horizontal (a:=a) (b:=z) (j:=q-1) (by omega) (by omega) x (by omega) (by omega)
    have :=Int.mul_nonneg (show 0≤q-1 by omega) (show 0≤4-h by omega)
    unfold raw;grind
  have :=Int.mul_nonneg (show 0≤v-1 by omega) (show 0≤15+h by omega)
  have :=Int.mul_nonneg (show 0≤q-1 by omega) (show 0≤ -h by omega)
  rw [full (show h≤z by omega), show z=a+v-q by omega] at a1
  unfold raw;rw [full (show h≤a by omega),show z=a+v-q by omega]
  grind

theorem highRight (l : 16≤p) (s : p≤q) :
    raw h a u ≤30912*(q-10)+raw g z v := by
  have j:=e.side;have d:=e.sum;have v1:=e.next;have b0:=e.hb
  have hv:=e.hv;have g0:=e.lg;have x:=e.oh;have y:=e.og
  have id : 736*(q-15)-((g*g-2*z*g)-(h*h-2*a*h)) =
      2*(368*(p-15)-(p-1)*h)+2*b*(h-g)+2*(v-1)*g+(h-g)*(46-h-g-2) := by
    rw [show z=a+v-q by omega,show a=345+q+g-b by omega,show q=p+h-g by omega]
    grind
  have :=wedge e
  have :=(coins (g:=h) e.hu).1;have :=(coins (g:=g) e.hv).2
  have :=Int.mul_nonneg (show 0≤v-1 by omega) (show 0≤g+15 by omega)
  have :=Int.mul_nonneg (show 0≤p-1 by omega) (show 0≤4-h by omega)
  have :=Int.mul_nonneg (show 0≤h-g by omega) (show 0≤b by omega)
  have :=Int.mul_nonneg (show 0≤h-g by omega) (show 0≤8-h-g by omega)
  unfold raw;grind

theorem rotate : raw h a u ≤30912*(q-10)+raw g z v := by
  have i:=e.hv
  have j:=compare e
  have k:=(coins (g:=h) e.hu).1
  rcases Int.lt_trichotomy q 15 with l|l|l
  · by_cases s : 16≤p
    · have :=Int.mul_nonneg (show 0≤p-16 by omega) (show 0≤15-q by omega)
      grind
    have o:=below e (by omega) (by omega)
    have p0 : p=15:=by omega
    have z1:=edgeLeft e (by omega) p0
    rw [coin,ite_eq_left z1.1] at j
    subst p;grind
  · by_cases s : 15≤p
    · exact middle e l s
    have :=edgeRight e l (by omega)
    subst q;grind
  by_cases s : p≤15
  · have :=Int.mul_nonneg (show 0≤15-p by omega) (show 0≤q-16 by omega)
    grind
  rcases Int.le_total p q with a|a
  · exact highRight e (by omega) a
  exact highLeft e (by omega) a
end E612.Hazel
