import PilotEntry
namespace E612.Pilot
open Endpoint Harbor Inlet
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {r L x y z R i j k T p q w A D : Int}

theorem liquid (a : Window T r L x y z R p q w) :
    rate r*supply T r R z≤single T r x y z p q w := by
  let e := eps r
  let v := X r y-3*(T:Rat)/2+T*e/2
  obtain ⟨he,hr,_⟩ := scaling a.hr
  have i := gap r x a.hp
  have j := gap r y a.hq
  have u := gap r z a.hw
  have j' : X r y=(q:Rat)*(1+ -g r y q) := by grind
  have k := normalized a e (X r x) (X r y) (X r z) (g r x p) (-g r y q) (g r z w)
    v he hr rfl rfl rfl i j' u rfl

  have b := wide a e (X r x) (X r y) (X r z) (g r x p) (-g r y q) (g r z w)
    v he hr rfl rfl rfl i j' u rfl
  have eq : single T r x y z p q w=Endpoint.price p q w (X r x) (g r x p)
      (-g r y q) (g r z w) v e := by
    rw [← Endpoint.identity p q w (X r x) (X r z) (g r x p) (-g r y q)
      (g r z w) v e (by grind)]
    unfold single edge half U v e
    grind

  have val : level T r R z≤2*Endpoint.price p q w (X r x) (g r x p) (-g r y q) (g r z w) v e := b
  have h := clean (K:=4) (Z:=0) (Y:=level T r R z+1) (V0:=level T r R z)
        he hr (by decide +kernel) k.1 (by grind) (by grind)
  rw [eq];unfold rate supply;grind
end E612.Pilot
