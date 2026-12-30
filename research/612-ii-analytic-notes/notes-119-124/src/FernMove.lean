import IvyFinal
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

def broad (r x : Int) := -(2*r-1) ≤ 6*(r+4-x)
def coin (T h u : Int) := if h≤0 then 32*T*(u-1) else 0
def raw (T h a u : Int) := 121*T*a-8*phi a h+15*T*h-coin T h u

structure Spin (r T h g a b z p q u v : Int) : Prop where
  hr : 16≤r
  ht : T=2*r-1
  ha : 1≤a
  hb : 1≤b
  hz : 1≤z
  hp : 1≤p
  hq : 1≤q
  hu : 1≤u
  hv : 1≤v
  oh : h≤r+3
  og : g≤r+3
  lh : -T≤6*h
  lg : -T≤6*g
  side : h-g=q-p
  sum : a+b=13*T+q+g
  next : a+v-q=z
  join : q*a+p*b≤(T+1)*p*q
  west : (r+4-h)*p+u*a≤(T+1)*u*p
  east : (r+4-g)*q+v*b≤(T+1)*v*q

theorem coins (t0 : 1≤T) (sv : 1≤v) : 0≤coin T g v ∧ coin T g v≤32*T*(v-1) := by
  have :=Int.mul_nonneg (show 0≤32*T by omega) (show 0≤v-1 by omega)
  unfold coin;split <;> omega

variable (e : Spin r T h g a b z p q u v)
include e
theorem reach :
    a*(q-p)≤p*(T*(q-13)-g) ∧ b*(p-q)≤q*(T*(p-13)-h) := by
  have i:=e.join;have h1:=e.side;have h2:=e.sum
  rw [show b=13*T+q+g-a by omega] at i ⊢
  rw [show h=q-p+g by omega]
  constructor <;> grind

theorem wedge :
    phi z g-phi a h ≤ (g*g-2*z*g)-(h*h-2*a*h)+2*T*(v-1) := by
  have t:=e.ht;have r0:=e.hr;have hh:=e.oh;have vx:=e.hv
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
  have l : c*c-d*d≤2*T*(v-1) := by
    have l0 : 0≤c ∧ c≤T ∧ c-d≤v-1 := by unfold c d;omega
    have :=sqr (c-d)
    have :=Int.mul_le_mul_of_nonneg_left l0.2.2 l0.1
    have :=Int.mul_le_mul_of_nonneg_right l0.2.1 (show 0≤v-1 by omega)
    grind
  rw [eq,eq];unfold c d at l;omega

theorem contact :
    phi z g-phi a h≤2*T*p*(q-13)-2*v*g+2*T*(v-1) := by
  have a1:=wedge e
  have a2:=e.join
  have a3:=sqr (h-g)
  have f:=e.side;have l:=e.sum;have j:=e.next
  have az : z=a+v-q:=by omega
  have bz : b=13*T+q+g-a:=by omega
  have hh : h=q-p+g:=by omega
  have a4 : (g*g-2*z*g)-(h*h-2*a*h) =
    2*T*p*(q-13)-2*v*g-(h-g)*(h-g)-2*((T+1)*p*q-q*a-p*b) := by
    rw [az,bz,hh]
    grind
  rw [a4] at a1; omega
end E612.Fern
