import TriBounds
import MiniPrice
namespace E612.TriCase
set_option maxHeartbeats 5000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}

open Endpoint

structure Window (r L x y z R p q w : Int) : Prop where
  hr : 3≤r
  ru : r≤3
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
theorem scaling (hr : 3≤r) : 0<eps r ∧ (r:Rat)*eps r=1 ∧ 0≤rate r := by
  have v := pos (show 1≤r by omega)
  have k : 0<eps r := Rat.inv_pos.mpr v
  have e : (r:Rat)*eps r=1 := Rat.mul_inv_cancel _ (by grind)
  have := sq (eps r)
  unfold rate; grind
theorem gap (r x : Int) (hp : 1≤p) : (p:Rat)*g r x p=p-X r x := by
  have := pos hp
  have b := Rat.div_mul_cancel (a:=X r x) (b:=(p:Rat)) (by grind)
  unfold g; grind

theorem mass (ht : L+x+y=15*r-5+p) (hr : 3≤r) (hp : 1≤p) :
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

theorem unmarked (hr : 3≤r) (hp : 1≤p) (hq : 1≤q) (b : ¬lit r y x)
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


theorem kick (a : Window r L x y z R p q w) (k : 8≤q) (b : r*q<y) : 9≤p+w := by
  have hr := a.hr;have ru := a.ru
  have h : r=3 := by omega
  subst r
  have := a.triple;have := a.left;have := a.first;have := a.last;have := a.hw;have := a.hz
  have := a.stop;unfold lit at this
  have := (enough a).2
  by_cases cw : p+w≤8
  · rcases (show q=8 by omega) with rfl
    rcases (show w=1 ∨ w=2 ∨ w=3 by omega) with rfl|rfl|rfl <;> grind
  omega

theorem sqInt (x : Int) : 0≤x*x := by
  by_cases t : 0≤x
  · exact Int.mul_nonneg t t
  have := Int.mul_nonneg (show 0≤-x by omega) (show 0≤-x by omega)
  grind

theorem outer (a : Window r L x y z R p q w) :
    0≤q*(54*p+162*q-1480+292*w)+(240-46*q)*y+(20*q-18*y)*z := by
  have hr := a.hr;have ru := a.ru
  have h : r=3 := by omega
  subst r
  have := a.triple;have := a.left;have := a.right
  have := a.first;have := a.last;have := a.hw;have := a.hz
  have i := a.stop;have j := a.mark;unfold lit at i j
  obtain ⟨hq,sum⟩ := enough a
  have c : (18*y-20*q)*z≤108*q*w := by
    by_cases l : 18*y≤20*q
    · have := Int.mul_nonneg (show 0≤20*q-18*y by omega) (show 0≤z by omega)
      have := Int.mul_nonneg (show 0≤q by omega) (show 0≤w by omega)
      grind
    apply Int.le_of_mul_le_mul_left (a:=q) _ (by omega)
    have := Int.mul_le_mul_of_nonneg_left a.last (show 0≤18*y-20*q by omega)
    have := Int.mul_nonneg (show 0≤w by omega) (sqInt (9*y-32*q))
    have := Int.mul_nonneg (show 0≤w by omega) (sqInt q)
    grind
  by_cases small : q≤5
  · rcases (show q=4 ∨ q=5 by omega) with rfl|rfl <;> grind
  have s : q*(54*p+162*q-1480+292*w)+(240-46*q)*y+(20*q-18*y)*z ≥
      154*q*q-2336*q+8400+130*q*(w-1) := by
    have := Int.mul_nonneg (show 0≤240+8*q by omega) (show 0≤p+w+q-16 by omega)
    have := Int.mul_nonneg (show 0≤46*q-240 by omega) (show 0≤p+w-1+20-y by omega)
    grind
  by_cases l : 10≤q
  · have := sqInt (q-10)
    have := Int.mul_nonneg (show 0≤q by omega) (show 0≤w-1 by omega);grind
  have t : q=6 ∨ q=7 ∨ q=8 ∨ q=9 := by omega
  by_cases v : w=1
  · subst w
    have k : p=6 ∨ p=7 ∨ p=8 ∨ 9≤p := by omega
    rcases t with rfl|rfl|rfl|rfl
    all_goals rcases (show z=1 ∨ z=2 ∨ z=3 by omega) with rfl|rfl|rfl
    all_goals grind
  rcases t with rfl|rfl|rfl|rfl <;> omega
end E612.TriCase
