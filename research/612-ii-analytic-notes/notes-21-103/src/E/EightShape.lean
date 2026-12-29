import EightBase
import EightPrice
namespace E612.Eight
set_option maxHeartbeats 5000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}

open Endpoint

structure Window (r L x y z R p q w : Int) : Prop where
  hr : 3000≤r
  hL : 1≤L
  hR : 1≤R
  hx : 1≤x
  hy : 1≤y
  hz : 1≤z
  hp : 1≤p
  hq : 1≤q
  hw : 1≤w
  triple : x+y+z=24*r-8+q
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
  (p:Rat)*g r x p*g r x p+(2*(X r x+X r y)-24+8*eps r)*g r x p
def edge (r x p y q : Int) := half r x p y+half r y q x
def U (r x p : Int) := 2*(1+eps r)*((p:Rat)-X r x)
def rate (r : Int) := (1+eps r)*eps r*2
abbrev Price := Int → Int → Rat
def limit (r : Int) (f : Price) : Prop :=
  ∀ A B, 1≤A → 1≤B → lit r A B → -(reserve r A B:Rat)≤f A B ∧ f A B≤(reserve r B A:Rat)
def V (f : Price) (r A B : Int) := rate r*f A B
variable {f : Price}


theorem pos (h : 1≤p) : 0<(p:Rat) := by have := Rat.intCast_le_intCast.mpr h; grind
theorem scaling (hr : 3000≤r) : 0<eps r ∧ (r:Rat)*eps r=1 ∧ 0≤rate r := by
  have v := pos (show 1≤r by omega)
  have k : 0<eps r := Rat.inv_pos.mpr v
  have e : (r:Rat)*eps r=1 := Rat.mul_inv_cancel _ (by grind)
  have := sq (eps r)
  unfold rate; grind
theorem gap (r x : Int) (hp : 1≤p) : (p:Rat)*g r x p=p-X r x := by
  have := pos hp
  have b := Rat.div_mul_cancel (a:=X r x) (b:=(p:Rat)) (by grind)
  unfold g; grind

theorem mass (ht : L+x+y=24*r-8+p) (hr : 3000≤r) (hp : 1≤p) :
    half r x p L+half r x p y=U r x p := by
  have k : X r L+X r x+X r y=24-8*eps r+(p:Rat)*eps r := by
    have := congrArg (fun i : Int => (i:Rat)*eps r) ht
    have := (scaling hr).2.1
    unfold X; grind
  have := congrArg (fun i => i*g r x p) k
  have := gap r x hp
  have := congrArg (fun i => i*g r x p) (gap r x hp)
  have := congrArg (fun i => i*eps r) (gap r x hp)
  unfold half U; grind

theorem unmarked (hr : 3000≤r) (hp : 1≤p) (hq : 1≤q) (b : ¬lit r y x)
    (a : q*x+p*y≤2*r*p*q) (hx : 1≤x) (hy : 1≤y) : 0≤edge r x p y q := by
  have h : 24*r-8≤2*(x+y) := by unfold lit at b; omega
  obtain ⟨e,eq,_⟩ := scaling hr
  have hh : 0≤2*(X r x+X r y)-24+8*eps r := by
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


theorem normalized (a : Window r L x y z R p q w) (e X Y Z g h B v : Rat)
    (he : 0<e) (hr : (r:Rat)*e=1) (xe : (x:Rat)*e=X) (ye : (y:Rat)*e=Y) (ze : (z:Rat)*e=Z)
    (pg : (p:Rat)*g=p-X) (qh : Y=(q:Rat)*(1+h)) (wB : (w:Rat)*B=w-Z)
    (vd : v=Y-24/2+8*e/2) :
    0≤price p q w X g h B v e ∧ ((p:Rat)-16)/5≤price p q w X g h B v e := by
  have sc {i j : Int} (t : i≤j) : (i:Rat)*e≤(j:Rat)*e :=
    Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr t) (Rat.le_of_lt he)
  have e0 := Rat.le_of_lt he
  have h0 := Rat.intCast_le_intCast.mpr a.hp
  have h1 := Rat.intCast_le_intCast.mpr a.hq
  have h2 := Rat.intCast_le_intCast.mpr a.hw
  have e4 := sc a.hr
  have hg := scaledPair r x y p q e X Y g h (pos a.hp) (pos a.hq) e0 hr xe ye pg qh
    (by have := Rat.intCast_le_intCast.mpr a.first; grind)
  have hb := scaledPair r z y w q e Z Y B h (pos a.hw) (pos a.hq) e0 hr ze ye wB qh
    (by have := Rat.intCast_le_intCast.mpr a.last; grind)
  have x0 := sc a.hx
  have y0 := sc a.hy
  have ht := a.triple; have hx := a.hx;have hz := a.hz
  have o := a.mark; have i := a.stop;unfold lit at o i
  have l := a.left; have f := a.right
  have j := sc (show x+y≤24*r+q-9 by omega)
  have k := sc (show y≤24*r+q-10 by omega)
  have b := sc (show 2*w+24*r≤2*y+8 by omega)
  have u := sc (show 2*y+8≤24*r+2*p by omega)
  have q5 : 6≤q := by
    have hy := a.hy;have hw := a.hw;have hp := a.hp;have hq := a.hq
    have hrr := a.hr;have k0 := a.first
    by_cases q0 : q≤5
    · have := Int.mul_le_mul_of_nonneg_left q0 (show 0≤2*r by omega)
      have := Int.mul_pos hp (show 0<y-2*r*q by omega)
      have := Int.mul_pos hq hx
      grind
    omega
  have := Rat.intCast_le_intCast.mpr q5
  refine bound (Y:=Y) (by grind) (by grind) (by grind) he (by grind) pg qh
    (by grind) (Rat.le_of_mul_le_mul_left (c:=(q:Rat)) (by grind) (pos a.hq))
    (Rat.le_trans hg (Rat.le_of_mul_le_mul_left (c:=(p:Rat)) (by grind) (pos a.hp)))
    hg hb (by grind) vd (by grind) (by grind) ?_ ?_
  · have := congrArg (fun i : Int => (i:Rat)*e) ht
    grind
  by_cases bq : q=12
  · have u : 13≤p+w := by
      by_cases ap : 13≤p+w
      · exact ap
      have f1:=a.first;have f2:=a.last;have hpa:=a.hp;have hqa:=a.hq
      have g := Int.mul_pos hqa hx
      subst q
      have yz : 0≤24*r-y := by
        by_cases c : 24*r<y
        · have := Int.mul_pos hpa (show 0<y-24*r by omega);grind
        omega
      have := Int.mul_nonneg (show 0≤12-p-w by omega) yz
      grind
    have := Rat.intCast_le_intCast.mpr u;subst q;grind
  rcases (show q≤11 ∨ 13≤q by omega) with k|k
  all_goals have := Rat.intCast_le_intCast.mpr k;grind
end E612.Eight
