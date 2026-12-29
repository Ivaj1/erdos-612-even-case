import BridgeGate
namespace E612.Bridge
open Harbor Endpoint Pilot Inlet
open E612.Cycle
open scoped Classical
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {T r L x y z R p q w : Int} {a u : Harbor.Seq} {M : Nat → Prop} {n : Nat} {A B i j k : Int}


def budget (T r A B P : Int) := bestBill T P (eps r) (X r (3*T*r-T+1-A-B)) (X r B)
def provision (T r A B P : Int) := ((r:Rat)-1)/4*max 0 (budget T r A B P)
def stock (r A B : Int) :=
  if 2*(A+B)<27*r-9 then max (Pilot.top 9 r A B) (provision 9 r A B (gate r A B)) else 0

theorem takeUp (a : Window T r L x y z R p q w) (P : Int) (pl : P≤p+w-1+max 0 (q-19)) :
    rate r*provision T r R z P≤single T r x y z p q w := by
  let e := eps r
  let v := X r y-3*(T:Rat)/2+T*e/2
  obtain ⟨he,hr,_⟩ := scaling a.hr
  have i := gap r x a.hp
  have j := gap r y a.hq
  have u := gap r z a.hw
  have j' : X r y=(q:Rat)*(1+ -g r y q) := by grind
  have k := normalized a e (X r x) (X r y) (X r z) (g r x p) (-g r y q) (g r z w)
    v he hr rfl rfl rfl i j' u rfl

  have b := deeper a P pl e (X r x) (X r y) (X r z) (g r x p) (-g r y q) (g r z w)
    v he hr rfl rfl rfl i j' u rfl
  have eq : single T r x y z p q w=Endpoint.price p q w (X r x) (g r x p)
      (-g r y q) (g r z w) v e := by
    rw [← Endpoint.identity p q w (X r x) (X r z) (g r x p) (-g r y q)
      (g r z w) v e (by grind)]
    unfold single edge half U v e
    grind

  have val : budget T r R z P≤2*Endpoint.price p q w (X r x) (g r x p) (-g r y q) (g r z w) v e := b
  have h := clean (K:=4) (Z:=0) (Y:=budget T r R z P+1) (V0:=budget T r R z P)
        he hr (by decide +kernel) k.1 (by grind) (by grind)
  rw [eq];unfold rate provision;grind



theorem payment9 (hr : 16≤r) (hL : 1≤L) (hR : 1≤R)
    (hx : 1≤x) (hy : 1≤y) (hz : 1≤z) (hp : 1≤p) (hq : 1≤q) (hw : 1≤w)
    (tr : x+y+z=27*r-9+q) (l : L+q=z+p) (b : R+q=x+w)
    (first : q*x+p*y≤2*r*p*q) (last : q*z+w*y≤2*r*q*w)
    (hs : sector r R z) (out : ¬sector r x L) :
    rate r * stock r R z ≤ single 9 r x y z p q w := by
  unfold stock
  split
  next mark =>
    have a : Window 9 r L x y z R p q w :=
      ⟨Or.inr (Or.inr rfl),hr,hL,hR,hx,hy,hz,hp,hq,hw,by omega,l,b,first,last,
       by unfold lit;omega,by unfold sector at out;unfold lit;omega⟩
    have := Pilot.together a
    have := takeUp a (gate r R z) (bound a out)
    simp only [Rat.max_def];grind
  next m =>
    unfold sector at hs
    have := outer hr hp hq hw (R:=R) (by omega) (by omega) hR (by omega) first last hx hy (by omega) (by omega)
    grind

theorem benefit :
    stock 32 392 24 > Pilot.top 9 32 392 24 ∧
    stock 32 392 24 * 2 - 87 ≥ 0 := by decide +kernel

end E612.Bridge
