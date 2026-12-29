import HarborCharge
namespace E612.Harbor
set_option maxHeartbeats 5500000
set_option linter.unusedVariables false
variable {T r L x y z R p q w A B : Int}
open Endpoint

def cost (T r p q w : Int) := r*(p+q+w-3*T)+T-q
def eps (r : Int) := (r:Rat)⁻¹
def X (r x : Int) := (x:Rat)*eps r
def g (r x p : Int) := 1-X r x/(p:Rat)
def half (T r x p y : Int) :=
  (p:Rat)*g r x p*g r x p+(2*(X r x+X r y)-3*T+T*eps r)*g r x p
def edge (T r x p y q : Int) := half T r x p y+half T r y q x
def U (r x p : Int) := 2*(1+eps r)*((p:Rat)-X r x)
def rate (r : Int) := (1+eps r)*eps r*2
abbrev Price := Int → Int → Rat
def limit (T r : Int) (f : Price) : Prop :=
  ∀ A B, 1≤A → 1≤B → lit T r A B → -(reserve T r A B:Rat)≤f A B ∧ f A B≤(reserve T r B A:Rat)
def V (f : Price) (r A B : Int) := rate r*f A B
variable {f : Price}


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

theorem mass (ht : L+x+y=3*T*r-T+p) (hr : 16≤r) (hp : 1≤p) :
    half T r x p L+half T r x p y=U r x p := by
  have k : X r L+X r x+X r y=3*(T:Rat)-T*eps r+(p:Rat)*eps r := by
    have := congrArg (fun i : Int => (i:Rat)*eps r) ht
    have := congrArg (fun n => n*(T:Rat)) (scaling hr).2.1
    unfold X; grind
  have := congrArg (fun i => i*g r x p) k
  have := gap r x hp
  have := congrArg (fun i => i*g r x p) (gap r x hp)
  have := congrArg (fun i => i*eps r) (gap r x hp)
  unfold half U; grind

theorem unmarked (hr : 16≤r) (hp : 1≤p) (hq : 1≤q) (b : ¬lit T r y x)
    (a : q*x+p*y≤2*r*p*q) (hx : 1≤x) (hy : 1≤y) : 0≤edge T r x p y q := by
  have h : 3*T*r-T≤2*(x+y) := by unfold lit at b; omega
  obtain ⟨e,eq,_⟩ := scaling hr
  have hh : 0≤2*(X r x+X r y)-3*T+T*eps r := by
    have := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h) (Rat.le_of_lt e)
    have := congrArg (fun n => n*(T:Rat)) eq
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

def single (T r x y z p q w : Int) :=
  edge T r x p y q/2+half T r y q z+U r z w



variable {f : Price}

theorem spare (a : Window T r L x y z R p q w) :
    rate r*(reserve T r R z:Rat)≤single T r x y z p q w := by
  let e := eps r
  let v := X r y-3*(T:Rat)/2+T*e/2
  obtain ⟨he,hr,_⟩ := scaling a.hr
  have i := gap r x a.hp
  have j := gap r y a.hq
  have u := gap r z a.hw
  have j' : X r y=(q:Rat)*(1+ -g r y q) := by grind
  have k := normalized a e (X r x) (X r y) (X r z) (g r x p) (-g r y q) (g r z w)
    v he hr rfl rfl rfl i j' u rfl
  have eq : single T r x y z p q w=Endpoint.price p q w (X r x) (g r x p)
      (-g r y q) (g r z w) v e := by
    rw [← identity p q w (X r x) (X r z) (g r x p) (-g r y q)
      (g r z w) v e (by grind)]
    unfold single edge half U v e
    grind
  rw [eq]
  have := reserveCost a k he hr
  unfold rate;grind

theorem enter (b : limit T r f) (a : Window T r L x y z R p q w) :
    -(V f r R z)≤single T r x y z p q w := by
  have t := (b R z a.hR a.hz a.mark).1
  have := Rat.mul_le_mul_of_nonneg_left t (scaling a.hr).2.2
  have := spare a
  unfold V; grind

theorem leave (b : limit T r f) (a : Window T r R z y x L w q p) :
    V f r x L≤single T r z y x w q p := by
  have h : lit T r x L := by have := a.mark; unfold lit at *; omega
  have t := (b x L a.hz a.hR h).2
  have := Rat.mul_le_mul_of_nonneg_left t (scaling a.hr).2.2
  have := spare a
  unfold V; grind

theorem double (a : x+y+z=3*T*r-T+q) (hr : 16≤r) (j : f x L-f R z≤(cost T r p q w:Rat)) :
    V f r x L-V f r R z≤U r x p+U r y q+U r z w := by
  have := Rat.mul_le_mul_of_nonneg_left j
    (scaling hr).2.2
  have h := congrArg (fun i : Int => (i:Rat)*eps r) a
  have b := (scaling hr).2.1
  have := congrArg (fun t => t*eps r) h
  have := congrArg (fun t => t*((p:Rat)+q+w-3*T)) b
  have := congrArg (fun t => t*((p:Rat)+q+w-3*T)*eps r) b
  have := congrArg (fun n => n*(T:Rat)) b
  have := congrArg (fun n => n*(T:Rat)*eps r) b
  unfold V U X
  unfold cost rate at *
  grind
end E612.Harbor
