import FernClip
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

def highCharge (r s : Int) := 121*s+10*max 0 (s-r)

theorem lead (hr : 16≤r) (ht : T=2*r-1)
    (xy : 10≤h ∧ h≤r+3 ∧ 10≤g ∧ g≤r+3) (h0 : 0≤s)
    (a0 : 1≤a) (aa : a≤r+4-g+s) :
    raw T h a u ≤ T*(121*(r+4-g)+33*h+highCharge r s) := by
  have i:=floorPhi (a:=a) (h:=h) (by omega) (by omega)
  have j:=Int.mul_le_mul_of_nonneg_right (show 16*a≤18*T+16*max 0 (s-r) by omega)
    (show 0≤h by omega)
  have :=Int.mul_le_mul_of_nonneg_right (show 16*h≤10*T by omega)
    (show 0≤max 0 (s-r) by omega)
  have :=Int.mul_le_mul_of_nonneg_left aa (show 0≤T by omega)
  unfold raw coin highCharge
  rw [ite_eq_right (by omega : ¬h≤0)]
  grind

theorem land (hr : 16≤r) (ht : T=2*r-1)
    (xy : 10≤h ∧ h≤r+3 ∧ 10≤g ∧ g≤r+3) (h0 : 0≤s)
    (ff : 25*r-16+h+g-s≤f) :
    T*(145*r-496+121*h-34*g-highCharge r s)
       ≤ raw T g f v - 360*T*(9*r-(r+4-g)) := by
  have i : phi f g≤g*g-2*f*g:=cap
  have j:=Int.mul_le_mul_of_nonneg_right
    (show 190*T-16*max 0 (s-r) ≤ 8*(2*f-g) by omega) (show 0≤g by omega)
  have :=Int.mul_le_mul_of_nonneg_right (show 16*g≤10*T by omega)
    (show 0≤max 0 (s-r) by omega)
  have :=Int.mul_le_mul_of_nonneg_left ff (show 0≤T by omega)
  unfold raw coin highCharge
  rw [ite_eq_right (by omega : ¬g≤0)]
  grind

def gate (r x a : Int) := x≤r-6 ∧ (10*x≤7*r-60 ∨ r-5≤a)
def gateS (r x a s : Int) := gate r x a ∨ (x≤r-6 ∧ s=0 ∧ 10*a≥7*r-60)
def toll (r s d : Int) :=
  0≤s ∧ 0≤d ∧ 165*s≤d+11*r+400 ∧ 2*highCharge r s≤d+24*r+760

theorem cross (hr : 16≤r) (x0 : 1≤x) (y0 : 1≤y) (aa : 1≤a)
    (xa : gateS r x a s) (yz : gateS r y z s)
    (left : a≤y+s) (right : z≤x+s)
    (ff : 27*r-8≤y+z+f) (bd : toll r s d) :
    value r x a u ≤ (2*r-1)*(d-360*(9*r-y))+value r y f v := by
  unfold gateS gate at xa yz
  obtain ⟨s0,d0,b1,b2⟩:=bd
  let h:=r+4-x
  let g:=r+4-y
  have hg : 10≤h ∧ h≤r+3 ∧ 10≤g ∧ g≤r+3 := by unfold h g;omega
  let T:=2*r-1
  have ht : 0≤T:=by unfold T;omega
  have ui:=lead (u:=u) hr (T:=T) rfl hg s0 aa (by unfold g;omega)
  have uj:=land (v:=v) (f:=f) hr (T:=T) rfl hg s0 (by unfold g h;omega)
  have yj : y=r+4-g:=by unfold g;omega
  have yc : highCharge r s≤131*s:=by unfold highCharge;omega
  have l1 : 132*r≤d+145*r-496+121*h-34*g-highCharge r s := by
    unfold h g at *
    omega
  have l2 : 121*(r+4-g)+33*h+highCharge r s≤d+132*r := by
    unfold h g at *
    omega
  have l3 : 121*(r+4-g)+33*h+highCharge r s≤d+145*r-496+121*h-34*g-highCharge r s:=by omega
  have k1:=Int.mul_le_mul_of_nonneg_left l1 ht
  have k2:=Int.mul_le_mul_of_nonneg_left l2 ht
  have k3:=Int.mul_le_mul_of_nonneg_left l3 ht
  have k4:=Int.mul_nonneg ht d0
  rw [←yj] at uj
  have z1 : max (base r T) (raw T h a u) ≤ T*(d-360*(9*r-y))+roof r T y := by
    unfold roof base
    cases Int.le_total (T*(132*r)) (raw T h a u) <;> grind
  have z2 : max (base r T) (raw T h a u) ≤ T*(d-360*(9*r-y))+raw T g f v := by
    unfold base
    cases Int.le_total (T*(132*r)) (raw T h a u) <;> grind
  change min (roof r T x) (max (base r T) (raw T h a u)) ≤ T*(d-360*(9*r-y))+
    min (roof r T y) (max (base r T) (raw T g f v))
  omega
end E612.Fern
