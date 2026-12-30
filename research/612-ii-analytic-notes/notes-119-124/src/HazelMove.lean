import IvyFinal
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

def coin (h u : Int) := if h<0 then 1890*(u-1) else 0
def raw (h a u : Int) := 11040*a-27*phi a h+405*h-coin h u
def roof (x : Int) := 132480+30912*(120-x)
def value (x a u : Int) := min (roof x) (max 132480 (raw (5-x) a u))

structure Spin (h g a b z p q u v : Int) : Prop where
  ha : 1≤a
  hb : 1≤b
  hz : 1≤z
  hp : 1≤p
  hq : 1≤q
  hu : 1≤u
  hv : 1≤v
  oh : h≤4
  og : g≤4
  lh : -15≤h
  lg : -15≤g
  side : h-g=q-p
  sum : a+b=345+q+g
  next : a+v-q=z
  join : q*a+p*b≤24*p*q
  west : (5-h)*p+u*a≤24*u*p
  east : (5-g)*q+v*b≤24*v*q

theorem coins (sv : 1≤v) : 0≤coin g v ∧ coin g v≤1890*(v-1) := by
  unfold coin;split <;> omega

variable (e : Spin h g a b z p q u v)
include e

theorem reach :
    a*(q-p)≤p*(23*(q-15)-g) ∧ b*(p-q)≤q*(23*(p-15)-h) := by
  have i:=e.join;have h1:=e.side;have h2:=e.sum
  rw [show b=345+q+g-a by omega] at i ⊢
  rw [show h=q-p+g by omega]
  constructor <;> grind

theorem wedge :
    phi z g-phi a h ≤ (g*g-2*z*g)-(h*h-2*a*h)+8*(v-1) := by
  have hh:=e.oh;have vx:=e.hv
  have a0:=e.ha;have f:=e.side;have j:=e.next;have p0:=e.hp
  let c:=max (h-a) 0
  let d:=max (g-z) 0
  have eq (s b : Int) : phi b s=s*s-2*b*s-max (s-b) 0 * max (s-b) 0 := by
    unfold phi
    rcases Int.le_total b s with h|h
    · rw [Int.max_eq_left (show 0≤s-b by omega),Int.max_eq_right (show b-s≤0 by omega)]
      grind
    rw [Int.max_eq_right (show s-b≤0 by omega),Int.max_eq_left (show 0≤b-s by omega)]
    grind
  have l : c*c-d*d≤8*(v-1) := by
    have l0 : 0≤c ∧ c≤4 ∧ c-d≤v-1 := by unfold c d;omega
    have :=sqr (c-d)
    have :=Int.mul_le_mul_of_nonneg_left l0.2.2 l0.1
    have :=Int.mul_le_mul_of_nonneg_right l0.2.1 (show 0≤v-1 by omega)
    grind
  rw [eq,eq];unfold c d at l;omega


theorem compare :
  27*(46*(16-p)*(q-15)+15*(p-q)-30+300*(v-1))+coin h u ≤
  30912*(q-10) + raw g z v - raw h a u := by
  have a1:=wedge e
  have a2:=e.join
  have a3:=sqr (h-g)
  have f:=e.side;have l:=e.sum;have j:=e.next
  have a4 : (g*g-2*z*g)-(h*h-2*a*h) =
    46*p*(q-15)-2*v*g-(h-g)*(h-g)-2*(24*p*q-q*a-p*b) := by
    rw [show z=a+v-q by omega,show b=345+q+g-a by omega,show h=q-p+g by omega]
    grind
  rw [a4] at a1
  have hv:=e.hv
  have := Int.mul_le_mul_of_nonneg_left e.lg (show 0≤v by omega)
  have :=(coins (g:=g) e.hv).2
  unfold raw;grind
end E612.Hazel
