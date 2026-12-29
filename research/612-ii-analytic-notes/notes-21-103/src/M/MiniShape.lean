import MiniUp
import MiniSlope
namespace E612.Mini
set_option maxHeartbeats 5000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}

open Endpoint

structure Window (r L x y z R p q w : Int) : Prop where
  hr : 4≤r
  ru : r≤8
  hL : 1≤L
  hR : 1≤R
  hx : 1≤x
  hy : 1≤y
  hz : 1≤z
  hp : 1≤p
  hq : 1≤q
  hw : 1≤w
  triple : x+y+z=15*r-5+q
  left : L+q=z+p
  right : R+q=x+w
  first : q*x+p*y≤2*r*p*q
  last : q*z+w*y≤2*r*q*w
  mark : lit r R z
  stop : ¬lit r x L

def eps (r : Int) := (r:Rat)⁻¹
def X (r x : Int) := (x:Rat)*eps r
def g (r x p : Int) := 1-X r x/(p:Rat)
def half (r x p y : Int) :=
  (p:Rat)*g r x p*g r x p+(2*(X r x+X r y)-15+5*eps r)*g r x p
def edge (r x p y q : Int) := half r x p y+half r y q x
def U (r x p : Int) := 2*(1+eps r)*((p:Rat)-X r x)
def rate (r : Int) := (1+eps r)*eps r/48
abbrev Price := Int → Int → Rat
def limit (r : Int) (f : Price) : Prop :=
  ∀ A B, 1≤A → 1≤B → lit r A B → -(reserve r A B:Rat)≤f A B ∧ f A B≤(reserve r B A:Rat)
def V (f : Price) (r A B : Int) := rate r*f A B
variable {f : Price}


theorem pos (h : 1≤p) : 0<(p:Rat) := by have := Rat.intCast_le_intCast.mpr h; grind
theorem scaling (hr : 4≤r) : 0<eps r ∧ (r:Rat)*eps r=1 ∧ 0≤rate r := by
  have v := pos (show 1≤r by omega)
  have k : 0<eps r := Rat.inv_pos.mpr v
  have e : (r:Rat)*eps r=1 := Rat.mul_inv_cancel _ (by grind)
  have := sq (eps r)
  unfold rate; grind
theorem gap (r x : Int) (hp : 1≤p) : (p:Rat)*g r x p=p-X r x := by
  have := pos hp
  have b := Rat.div_mul_cancel (a:=X r x) (b:=(p:Rat)) (by grind)
  unfold g; grind

theorem mass (ht : L+x+y=15*r-5+p) (hr : 4≤r) (hp : 1≤p) :
    half r x p L+half r x p y=U r x p := by
  have k : X r L+X r x+X r y=15-5*eps r+(p:Rat)*eps r := by
    have := congrArg (fun i : Int => (i:Rat)*eps r) ht
    have := (scaling hr).2.1
    unfold X; grind
  have := congrArg (fun i => i*g r x p) k
  have := gap r x hp
  have := congrArg (fun i => i*g r x p) (gap r x hp)
  have := congrArg (fun i => i*eps r) (gap r x hp)
  unfold half U; grind

theorem unmarked (hr : 4≤r) (hp : 1≤p) (hq : 1≤q) (b : ¬lit r y x)
    (a : q*x+p*y≤2*r*p*q) (hx : 1≤x) (hy : 1≤y) : 0≤edge r x p y q := by
  have h : 15*r-5≤2*(x+y) := by unfold lit at b; omega
  obtain ⟨e,eq,_⟩ := scaling hr
  have hh : 0≤2*(X r x+X r y)-15+5*eps r := by
    have := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h) (Rat.le_of_lt e)
    unfold X; grind
  have l := gap r x hp
  have u := gap r y hq
  have t := Rat.intCast_le_intCast.mpr a
  have k := scaledPair r x y p q (eps r) (X r x) (X r y) (g r x p) (-(g r y q))
    (pos hp) (pos hq) (Rat.le_of_lt e) eq rfl rfl l (by grind) (by grind)
  have := nn hh (show 0≤g r x p+g r y q by grind)
  have := nn (Rat.le_of_lt (pos hp)) (sq (g r x p))
  have := nn (Rat.le_of_lt (pos hq)) (sq (g r y q))
  unfold edge half; grind

def single (r x y z p q w : Int) :=
  edge r x p y q/2+half r y q z+U r z w



theorem enough (a : Window r L x y z R p q w) : 4≤q ∧ 16≤p+q+w := by
  have hr := a.hr;have hp := a.hp;have hw := a.hw;have hq := a.hq
  have ht := a.triple;have hx := a.hx;have f := a.first;have g := a.last
  have l := a.left;have h := a.right;have m := a.mark;have b := a.stop
  unfold lit at m b
  have u : 0≤2*r*q-y := by
    by_cases k : 2*r*q<y
    · have := Int.mul_pos hp (show 0<y-2*r*q by omega)
      have := Int.mul_pos hq hx;grind
    omega
  have v : 4≤q := by
    by_cases k : q≤3
    · have := Int.mul_le_mul_of_nonneg_left k (show 0≤2*r by omega);omega
    omega
  refine ⟨v,?_⟩
  by_cases d : p+q+w≤15
  · have e : q*(x+z)≤(15-q)*(2*r*q-y) := by
      have := Int.mul_nonneg (show 0≤15-q-p-w by omega) u;grind
    rcases (show q=4 ∨ q=5 ∨ q=6 ∨ q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 ∨ q=12 ∨ q=13 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  omega

def slopeX (r : Int) : Rat := (ax r:Rat)/32
def slopeZ (r : Int) : Rat := (byy r:Rat)/32
def fee (r : Int) (e : Rat) := if r≤5 then (1:Rat) else (2+e)*(2+e)
def tip (r : Int) (e : Rat) := 6+3*e+4*(1+e)*slopeX r
def intercept (r : Int) (e : Rat) :=
  4*(1+e)*(3+slopeX r*(15-4*e)-(top r:Rat)*e)+15*e-fee r e

theorem settings (lo : 4≤r) (hi : r≤8) {e : Rat} (hr : (r:Rat)*e=1) :
    ((slopeX r=1 ∧ slopeZ r=4 ∧ fee r e=1) ∨
     (slopeX r=3/2 ∧ slopeZ r=3 ∧ fee r e=(2+e)*(2+e))) ∧
    45-15*e≤4*tip r e ∧ tip r e*e≤3 ∧
    (intercept r e-tip r e*(15/2+25*e/2)-(45-15*e)*(1+e))*
    (intercept r e-tip r e*(15/2+25*e/2)-(45-15*e)*(1+e))≤
    4*(6+tip r e*e)*(45-15*e)*(15/2+25*e/2) := by
  have ee : e=1/(r:Rat) := by
    have := Rat.div_mul_cancel (a:=1) (b:=(r:Rat)) (by have := pos (show 1≤r by omega);grind)
    apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_left _ (pos (show 1≤r by omega)) <;> grind
  subst e
  rcases (show r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 by omega) with rfl|rfl|rfl|rfl|rfl
  all_goals unfold intercept tip fee slopeX slopeZ top ax byy; grind
end E612.Mini
