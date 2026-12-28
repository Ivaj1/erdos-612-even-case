import Envelope
import Directional
/-!
Scaled half-edge identities. The scale on vertex weights is 1/r^2.
The scale on the integer continuation price is (1+1/r)/(6r).
-/
namespace E612.Charges
open Seams Envelope Mixed Endpoint
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

def eps (r : Int) := (r:Rat)⁻¹
def X (r x : Int) := (x:Rat)*eps r
def g (r x p : Int) := 1-X r x/(p:Rat)
def half (r x p y : Int) :=
  (p:Rat)*g r x p*g r x p+(2*(X r x+X r y)-27+9*eps r)*g r x p
def edge (r x p y q : Int) := half r x p y+half r y q x
def U (r x p : Int) := 2*(1+eps r)*((p:Rat)-X r x)
def rate (r : Int) := (1+eps r)*eps r/6
abbrev Price := Int → Int → Rat
def limit (r : Int) (f : Price) : Prop :=
  ∀ A B, 1≤A → 1≤B → lit r A B → -(reserve r A B:Rat)≤f A B ∧ f A B≤(reserve r B A:Rat)
def V (f : Price) (r A B : Int) := rate r*f A B
variable {f : Price}
variable {r L x y z R p q w : Int}

theorem pos (h : 1≤p) : 0<(p:Rat) := by have := Rat.intCast_le_intCast.mpr h; grind
theorem scaling (hr : 16≤r) : 0<eps r ∧ (r:Rat)*eps r=1 ∧ 0≤rate r := by
  have v := pos (show 1≤r by omega)
  have k : 0<eps r := Rat.inv_pos.mpr v
  have e : (r:Rat)*eps r=1 := Rat.mul_inv_cancel _ (by grind)
  have := sq (eps r)
  unfold rate; grind
theorem gap (r x : Int) (hp : 1≤p) : (p:Rat)*g r x p=p-X r x := by
  have := pos hp
  have b := Rat.div_mul_cancel (a:=X r x) (b:=(p:Rat)) (by grind)
  unfold g; grind

theorem mass (ht : L+x+y=27*r-9+p) (hr : 16≤r) (hp : 1≤p) :
    half r x p L+half r x p y=U r x p := by
  have k : X r L+X r x+X r y=27-9*eps r+(p:Rat)*eps r := by
    have := congrArg (fun i : Int => (i:Rat)*eps r) ht
    have := (scaling hr).2.1
    unfold X; grind
  have := congrArg (fun i => i*g r x p) k
  have := gap r x hp
  have := congrArg (fun i => i*g r x p) (gap r x hp)
  have := congrArg (fun i => i*eps r) (gap r x hp)
  unfold half U; grind

theorem unmarked (hr : 16≤r) (hp : 1≤p) (hq : 1≤q) (b : ¬lit r y x)
    (a : q*x+p*y≤2*r*p*q) (hx : 1≤x) (hy : 1≤y) : 0≤edge r x p y q := by
  have h : 27*r-9≤2*(x+y) := by unfold lit at b; omega
  obtain ⟨e,eq,_⟩ := scaling hr
  have hh : 0≤2*(X r x+X r y)-27+9*eps r := by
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

theorem spare (a : Window r L x y z R p q w) :
    rate r*(reserve r R z:Rat)≤single r x y z p q w := by
  let e := eps r
  let v := X r y-27/2+9*e/2
  let l := (room2 r R z:Rat)/2
  obtain ⟨he,hr,_⟩ := scaling a.hr
  have i := gap r x a.hp
  have j := gap r y a.hq
  have u := gap r z a.hw
  have j' : X r y=(q:Rat)*(1+ -g r y q) := by grind
  have l1 : l≤14*(r:Rat)-9-R-z := by
    have := Rat.intCast_le_intCast.mpr (show room2 r R z≤2*(14*r-9-R-z) by unfold room2; omega)
    unfold l; grind
  have l2 : 2*l≤27*(r:Rat)-9-2*R-z := by
    have := Rat.intCast_le_intCast.mpr (show room2 r R z≤27*r-9-2*R-z by unfold room2; omega)
    unfold l; grind
  have l3 : 2*l≤27*(r:Rat)-9-R-2*z := by
    have := Rat.intCast_le_intCast.mpr (show room2 r R z≤27*r-9-R-2*z by unfold room2; omega)
    unfold l; grind
  have att : l=14*(r:Rat)-9-R-z ∨ 2*l=27*(r:Rat)-9-2*R-z ∨ 2*l=27*(r:Rat)-9-R-2*z := by
    have h : room2 r R z=2*(14*r-9-R-z) ∨ room2 r R z=27*r-9-2*R-z ∨
         room2 r R z=27*r-9-R-2*z := by unfold room2; omega
    unfold l
    rcases h with h|h|h <;> have := congrArg (fun i : Int => (i:Rat)) h <;> grind
  have k := bound a e (X r x) (X r y) (X r z) (g r x p) (-g r y q) (g r z w)
    v l he hr rfl rfl rfl i j' u rfl l1 l2 l3
  have b := directionalBound a e (X r x) (X r y) (X r z) (g r x p) (-g r y q)
    (g r z w) v l he hr rfl rfl rfl i j' u rfl l1 l2 l3 att
  have eq : single r x y z p q w=Endpoint.price p q w (X r x) (g r x p)
      (-g r y q) (g r z w) v e := by
    rw [← identity p q w (X r x) (X r z) (g r x p) (-g r y q)
      (g r z w) v e (by grind)]
    unfold single edge half U v e
    grind
  rw [eq]
  have t : reserve r R z=0 ∨ reserve r R z=r*(room2 r R z-30) ∨ reserve r R z=11*r-12*z := by
    unfold reserve
    have h : max 0 (room2 r R z-30)=0 ∨ max 0 (room2 r R z-30)=room2 r R z-30 := by omega
    rcases h with a|a <;> rw [a] <;> try simp only [Int.mul_zero]
    all_goals omega
  have := congrArg (fun i => i*e) hr
  have := congrArg (fun i => i*l) hr
  have := congrArg (fun i => i*l*e) hr
  change _≤Endpoint.price _ _ _ _ _ _ _ _ _
  unfold rate
  rcases t with t|t|t <;> rw [t] <;> unfold l e X at * <;> grind

theorem enter (b : limit r f) (a : Window r L x y z R p q w) :
    -(V f r R z)≤single r x y z p q w := by
  have t := (b R z a.hR a.hz a.mark).1
  have := Rat.mul_le_mul_of_nonneg_left t (scaling a.hr).2.2
  have := spare a
  unfold V; grind

theorem leave (b : limit r f) (a : Window r R z y x L w q p) :
    V f r x L≤single r z y x w q p := by
  have h : lit r x L := by have := a.mark; unfold lit; omega
  have t := (b x L a.hz a.hR h).2
  have := Rat.mul_le_mul_of_nonneg_left t (scaling a.hr).2.2
  have := spare a
  unfold V; grind

theorem double (a : Step r L x y z R p q w) (j : f x L-f R z≤12*(cost r p q w:Rat)) :
    V f r x L-V f r R z≤U r x p+U r y q+U r z w := by
  have := Rat.mul_le_mul_of_nonneg_left j
    (scaling a.hr).2.2
  have h := congrArg (fun i : Int => (i:Rat)*eps r) a.triple
  have b := (scaling a.hr).2.1
  have := congrArg (fun t => t*eps r) h
  have := congrArg (fun t => t*((p:Rat)+q+w-27)) b
  have := congrArg (fun t => t*((p:Rat)+q+w-27)*eps r) b
  unfold V U X
  unfold cost rate at *
  grind
end E612.Charges

